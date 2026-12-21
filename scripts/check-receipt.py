"""Check the local proof snapshot without touching the reader's Git checkout."""

import hashlib
import json
import os
from pathlib import Path
import shutil
import subprocess
import tempfile


ROOT = Path(__file__).resolve().parent.parent
EVIDENCE = ROOT / ".lean-receipts"
INPUTS = (
    ".gitignore", "Audit.lean", "Guide.lean", "WavePLC.lean", "WavePLC",
    "claims.yaml", "coverage.yaml", "stamps.yaml", "lakefile.toml", "lake-manifest.json",
    "lean-toolchain", "scripts", "review",
)


def check_snapshot(directory: Path) -> None:
    # Recreate the original source tree and its commit object from the exact
    # files and recorded metadata. All Git writes go inside TemporaryDirectory.
    env = {k: v for k, v in os.environ.items() if not k.startswith("GIT_")}
    env.update(GIT_CONFIG_NOSYSTEM="1", GIT_CONFIG_GLOBAL=os.devnull)

    def git(*args: str, data: bytes | None = None) -> str:
        return subprocess.check_output(
            ["git", *args], input=data, cwd=directory, env=env
        ).decode().strip()

    receipts = list(EVIDENCE.glob("*.json"))
    if len(receipts) != 1:
        raise SystemExit("Expected one local build receipt in .lean-receipts.")
    record = json.loads(receipts[0].read_text(encoding="utf-8"))
    report = receipts[0].with_name(receipts[0].stem + "-verify.redacted.log")
    if hashlib.sha256(report.read_bytes()).hexdigest() != record["report_sha256"]:
        raise SystemExit("The build transcript does not match its receipt.")
    commit = (EVIDENCE / "source.commit").read_bytes()
    git("init", "-q", "--object-format=sha1", "-b", "main")
    for rel in INPUTS:
        src, dst = ROOT / rel, directory / rel
        dst.parent.mkdir(parents=True, exist_ok=True)
        if src.is_dir():
            shutil.copytree(src, dst)
        else:
            shutil.copy2(src, dst)
    git("add", "--", *INPUTS)
    if commit.splitlines()[0] != ("tree " + git("write-tree")).encode():
        raise SystemExit("Proof inputs differ from the recorded build. Run sh scripts/verify.sh "
                         "to check the current proofs independently.")
    rev = git("hash-object", "-w", "-t", "commit", "--stdin", data=commit)
    if rev != record["commit"]:
        raise SystemExit("The source commit does not match the receipt.")
    git("update-ref", "refs/heads/main", rev)

    # lean-pkg expects the receipt on a descendant of the proof revision.
    # This local commit contains only the evidence, never a source change.
    shutil.copytree(EVIDENCE, directory / ".lean-receipts")
    git("add", "-f", "--", ".lean-receipts")
    git("-c", "user.name=WavePLC source check", "-c", "user.email=waveplc@example.invalid",
        "commit", "-qm", "Attach local verification evidence")
    print(f"Reconstructed proof snapshot {rev} in a temporary directory.", flush=True)
    subprocess.run([
        "lean-pkg", "receipt", "check", "--repo", str(directory), "--commit", rev,
        "--name", "wave-plc", "--evidence-only",
    ], cwd=directory, env=env, check=True)


if __name__ == "__main__":
    with tempfile.TemporaryDirectory(prefix="wave-plc-check-") as tmp:
        check_snapshot(Path(tmp))
