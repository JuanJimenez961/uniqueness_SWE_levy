"""Check each PLC statement, status and row against the reviewed mapping."""

from collections import Counter
from hashlib import sha256
import json
from pathlib import Path
import re
import subprocess
import tempfile

import yaml


ROOT = Path(__file__).resolve().parent.parent
MARK = re.compile(r"\\LeanMark(Display)?\{([^}]+)\}\{([^}]+)\}")
ROW = re.compile(r"^\\Lean(?:Row\{(\w+)\}|(Display)Row)\{([^}]+)\}", re.M)
NAME = re.compile(r"\\LeanDecl\{([\w.]+)\}")
STATEMENT = re.compile(
    r"\\begin\{(principal|property|theorem|lemma|remark|equation)\}[^\n]*?\\label\{([^}]+)\}"
)
KIND = {"principal": "Theorem", "property": "Remark", "theorem": "Theorem",
        "lemma": "Lemma", "remark": "Remark", "equation": "Display"}



def digest(content: str) -> str:
    return sha256(content.encode("utf-8")).hexdigest()


def manifest() -> tuple[dict, list[dict], str]:
    record = yaml.safe_load((ROOT / "stamps.yaml").read_text(encoding="utf-8"))
    if record["schema"] != "wave-plc-stamps/2":
        raise SystemExit("Unexpected stamp schema.")
    claims = yaml.safe_load((ROOT / "claims.yaml").read_text(encoding="utf-8"))["claims"]
    ids = {c["id"]: c["decl"] for c in claims}
    rows = record["rows"]
    if len(ids) != len(claims) or len(set(ids.values())) != len(claims):
        raise SystemExit("Duplicate claim ID or declaration.")
    if len({r["label"] for r in rows}) != len(rows):
        raise SystemExit("Duplicate reviewed label.")
    seen = set()
    for r in rows:
        keys = ["wave-plc/" + k for k in r["claims"]]
        if len(keys) != len(set(keys)) or not set(keys) <= ids.keys():
            raise SystemExit("Duplicate or unknown claim in " + r["label"])
        if r["status"] not in {"Covered", "Partial", "Not covered"} or (
                bool(keys) != (r["status"] != "Not covered")):
            raise SystemExit("Inconsistent scope in " + r["label"])
        if not re.fullmatch("[0-9a-f]{64}", r["statement_sha256"]):
            raise SystemExit("Missing or invalid SHA-256 for " + r["label"])
        r["decls"] = [ids[k] for k in keys]
        seen.update(keys)
    if seen != ids.keys():
        raise SystemExit("The reviewed rows must use every claim.")
    receipt, = (ROOT / ".lean-receipts").glob("*.json")
    revision = json.loads(receipt.read_text(encoding="utf-8"))["commit"]
    return record, claims, revision


def check_notes(tex: str, record: dict, revision: str) -> tuple[int, int]:
    path = "PLC.tex"
    expected = {r["label"]: r for r in record["rows"]}
    src = tex.split(r"\begin{document}", 1)[1]
    if r"\texttt{" + revision[:12] + "}" not in src:
        raise SystemExit(f"{path}: stale proof revision in Appendix B.")
    if src.count(r"\begin{LeanTable}") != 1 or src.count(r"\end{LeanTable}") != 1:
        raise SystemExit(f"{path}: expected one coverage table.")
    end_table = r"\end{LeanTable}"
    table = src.split(r"\begin{LeanTable}")[1].split(end_table)[0]
    rows = list(ROW.finditer(table))
    marks = list(MARK.finditer(src))
    labels = Counter(re.findall(r"\\label\{([^}]+)\}", src))
    if Counter(m[2] for m in marks) != Counter(expected.keys()):
        raise SystemExit(f"{path}: stamps differ from the reviewed labels.")
    if Counter(m[3] for m in rows) != Counter(expected.keys()):
        raise SystemExit(f"{path}: rows differ from the reviewed labels.")
    statements = {m[2]: m for m in STATEMENT.finditer(src)}
    for k, env in statements.items():
        if env[1] != "equation" and k not in expected:
            raise SystemExit(f"{path}: missing stamp on {k}.")
    for mark in marks:
        key = mark[2]
        ref = expected[key]
        if key not in statements or labels[key] != 1:
            raise SystemExit(f"{path}: no unique statement for {key}.")
        st = statements[key]
        if mark[3] != ref["status"]:
            raise SystemExit(f"{path}: incorrect status for {key}.")
        if KIND[st[1]] != ref["kind"] or bool(mark[1]) != (st[1] == "equation"):
            raise SystemExit(f"{path}: wrong kind of statement or mark at {key}.")
        if mark[1]:
            adjacent = src[:mark.start()].rstrip(" \t\n%").endswith(st[0])
        else:
            adjacent = mark.end() <= st.start() and not src[mark.end():st.start()].strip()
        if not adjacent:
            raise SystemExit(f"{path}: misplaced stamp at {key}.")
        close = r"\end{" + st[1] + "}"
        end = src.index(close, st.end()) + len(close)
        if digest(src[st.start():end]) != ref["statement_sha256"]:
            raise SystemExit(f"{path}: statement changed at {key}. Review the correspondence.")
    listed = set()
    for i, row in enumerate(rows):
        key = row[3]
        end = rows[i+1].start() if i+1 < len(rows) else len(table)
        names = ["WavePLC." + s for s in NAME.findall(table[row.end():end])]
        if (row[1] or row[2]) != expected[key]["kind"] or names != expected[key]["decls"]:
            raise SystemExit(f"{path}: incorrect table entry at {key}.")
        listed.update(names)
    # Protect unstamped assumptions, explanatory qualifications and the macro definitions too.
    through_table = tex[:tex.index(end_table) + len(end_table)]
    if digest(through_table) != record["through_table_sha256"]:
        raise SystemExit(f"{path}: source through Appendix B.1 changed. Review before updating.")
    return len(expected), len(listed)


def check_declarations(claims: list[dict]) -> None:
    # Ask Lean for the kind and defining module, including namespace prefixes.
    items = []
    for c in claims:
        owner = c["file"].removesuffix(".lean").replace("/", ".")
        if c["kind"] != "theorem" or not all(
            re.fullmatch(r"WavePLC(?:\.[A-Za-z_]\w*)+", name)
            for name in [c["decl"], owner]
        ):
            raise SystemExit(f"Unexpected theorem name or module in {c['id']}.")
        items.append(f'(`{c["decl"]}, `{owner})')
    source = """import WavePLC
import Lean.Elab.Command
open Lean in
run_cmd do
  let env ← getEnv
  let entries : List (Name × Name) := [""" + ",\n    ".join(items) + """]
  for (n, mod) in entries do
    let some (.thmInfo _) := env.find? n | throwError "Expected a theorem at {n}"
    let some i := env.getModuleIdxFor? n | throwError "Missing module for {n}"
    unless env.header.moduleNames[i.toNat]! == mod do
      throwError "{n} does not belong to {mod}"
  logInfo m!"Checked {entries.length} theorem names and defining modules in Lean."
"""
    with tempfile.TemporaryDirectory(prefix="wave-plc-names-") as tmp:
        path = Path(tmp) / "Check.lean"
        path.write_text(source, encoding="utf-8")
        subprocess.run(["lake", "env", "lean", str(path)], check=True, cwd=ROOT)


if __name__ == "__main__":
    record, claims, revision = manifest()
    tex = (ROOT / "PLC.tex").read_text(encoding="utf-8")
    count, names = check_notes(tex, record, revision)
    print(f"PLC.tex: {count} reviewed stamps and rows, {names} distinct theorems.", flush=True)
    check_declarations(claims)
