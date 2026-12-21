#!/bin/sh
# Replay the same proof terms in three checkers. No network calls after the build.
set -eu
cd "$(dirname "$0")/.."
sh scripts/verify.sh

proofs=$(mktemp .lake/wave-proofs.XXXXXXXX)
trap 'rm -f "$proofs"' EXIT
trap 'exit 1' HUP INT TERM
lake env lean --run scripts/Export.lean > "$proofs"
lake env leanchecker --from-export "$proofs"
lake env nanoda_bin scripts/nanoda.json < "$proofs"
lake env con-leche --verified --jobs=2 "$proofs"
