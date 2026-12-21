"""Reproduce the blinded inputs that belong to the illustrated edition."""

import argparse
from hashlib import sha256
from pathlib import Path
import re


ROOT = Path(__file__).resolve().parent.parent
ROLE_FILES = {
    "probability": {"text"},
    "formal": {"lean"},
    "comparison": {"lean", "text"},
}


def source_text(path: Path) -> str:
    src = path.read_text(encoding="utf-8")
    first = r"\section*{Introduction"
    body = src[src.index(first):src.index(r"\section{Scope of the formal verification}")]
    macros = src[src.index(r"\newcommand{\R}"):src.index(r"\newcommand{\doiSPA}")]
    refs = src[src.index(r"\bibitem{Balan}"):src.index(r"\end{thebibliography}")]
    body = re.sub(r"\\begin\{tikzpicture\}.*?\\end\{tikzpicture\}", "[diagram]", body, flags=re.S)
    body = re.sub(r"\\noindent\{\\small\\textbf\{Formal verification\..*?\\endgroup", "", body, flags=re.S)
    body = re.sub(r"^\s*(?:\\LeanMark|%|\\pdfbookmark).*?$", "", body, flags=re.M)
    body = re.sub(r"\n\s*\n\s*\n+", "\n\n", body)
    return (macros + "\n" + body + "\n" + refs).replace("Jimenez", "Source")


def inputs(full: Path):
    yield "text", Path("full.txt"), source_text(full)
    for base, stem in [(ROOT, "WavePLC"), (ROOT / ".lake/packages/LevyIntegration", "LevyIntegration")]:
        files = [base / (stem + ".lean"), *sorted((base / stem).rglob("*.lean"))]
        for f in files:
            text = f.read_text(encoding="utf-8")
            text = text.replace("Jiménez (2024)", "the source").replace("Balan and Jiménez", "the authors")
            yield "lean", f.relative_to(base), text


def main() -> None:
    opts = argparse.ArgumentParser(description=__doc__)
    opts.add_argument("directory", type=Path, help="new, empty output path")
    opts.add_argument("--full", type=Path, default=ROOT / "PLC.tex")
    args = opts.parse_args()
    args.directory.mkdir(parents=True, exist_ok=False)
    digests = {name: [] for name in ROLE_FILES}
    for kind, file, text in inputs(args.full):
        if re.search(r"Jim[ée]nez|Juan|/Users/|@gmail|104479|LeanMark|LeanDecl|Astra|sec:formal", text, re.I):
            raise SystemExit(f"Check identifying material in {file}")
        encoded = text.encode("utf-8")
        for name, included in ROLE_FILES.items():
            if kind in included:
                path = args.directory / name / file
                path.parent.mkdir(exist_ok=True, parents=True)
                path.write_bytes(encoded)
                digests[name].append(f"{sha256(encoded).hexdigest()}  {file.as_posix()}\n")
    for name, entries in digests.items():
        index = "".join(sorted(entries, key=lambda line: line[66:])).encode("utf-8")
        (args.directory / (name + ".sha256")).write_bytes(index)
        print(f"{sha256(index).hexdigest()}  {name}.sha256  ({len(entries)} files)")


if __name__ == "__main__":
    main()
