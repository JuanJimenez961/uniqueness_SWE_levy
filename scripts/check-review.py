"""Match the published notes and Lean sources to the four original review records."""

from pathlib import Path
import subprocess
import sys
import tempfile


ROOT = Path(__file__).resolve().parent.parent
REVIEW = ROOT / "review"


def verify(folder: Path, name: str, record: str, *, historical: bool) -> None:
    produced = (folder / f"{name}.sha256").read_bytes()
    rows = (REVIEW / f"{record}.sha256").read_bytes().splitlines(keepends=True)
    # The first readers also saw a separate draft. Its checksum stays in
    # the historical records. This release has only PLC.tex and PLC.pdf.
    if historical and name != "formal":
        extra = [row for row in rows if row.endswith(b"  short.txt\n")]
        if len(extra) != 1:
            raise SystemExit(f"Unexpected historical file list for {record}.")
        rows.remove(extra[0])
    if b"".join(rows) != produced:
        raise SystemExit(f"The published files differ from the {record} review inputs.")


if __name__ == "__main__":
    with tempfile.TemporaryDirectory(prefix="plc-review-") as tmp:
        dest = Path(tmp) / "sources"
        subprocess.run([sys.executable, str(ROOT / "scripts/blind-inputs.py"), str(dest)],
                       check=True, cwd=ROOT, stdout=subprocess.DEVNULL)
        verify(dest, "comparison", "current", historical=False)
        for record in ("probability", "formal", "comparison", "recheck"):
            verify(dest, "comparison" if record == "recheck" else record, record, historical=True)
        print("Matched the illustrated notes and Lean inputs to all applicable review records.")
