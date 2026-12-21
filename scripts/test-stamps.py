"""Negative controls for the illustrated notes. Work on strings, leaving the notes intact."""

from pathlib import Path
import runpy

checker = runpy.run_path(str(Path(__file__).with_name("check-stamps.py")))
record, _, revision = checker["manifest"]()
check = checker["check_notes"]


def swap(source: str, one: str, other: str) -> str:
    assert one in source and other in source
    return source.replace(one, "@@first@@").replace(other, one).replace("@@first@@", other)


def reject(edited: str, reason: str) -> None:
    try:
        check(edited, record, revision)
    except SystemExit as exc:
        if reason in str(exc):
            return
        raise
    raise SystemExit(f"PLC.tex: accepted a simulated error ({reason}).")


tex = (checker["ROOT"] / "PLC.tex").read_text(encoding="utf-8")
check(tex, record, revision)
reject(swap(tex, "SPA.theorem_3_1a", "SPA.theorem_3_3_one"), "incorrect table entry")
reject(tex.replace("{eq:factorial}{Partial}", "{eq:factorial}{Covered}"), "incorrect status")
reject(tex.replace("{eq:bdg}{Not covered}", "{eq:bdg}{Covered}"), "incorrect status")
reject(tex.replace(r"\LeanDecl{Appendix.stopped_mean_limit}", ""), "incorrect table entry")
reject(tex.replace(r"\label{thm:plc}", r"\label{thm:plc}X"), "statement changed")
reject(tex.replace(r"\label{eq:wave}", r"\label{eq:wave}X"), "source through")
reject(tex.replace(r"\LeanMark{lem:stop}{Covered}", ""), "stamps differ")
reject(tex.replace(revision[:12], "000000000000"), "stale proof revision")
print("PLC.tex: rejected all eight modified copies.")
