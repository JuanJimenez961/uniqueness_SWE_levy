#!/bin/sh
# The full local protocol in PLC, Appendix B. For Lean alone use verify.sh.
set -eu
cd "$(dirname "$0")/.."
if ! command -v lean-pkg >/dev/null 2>&1; then
    echo 'Install lean-pkg==0.33.0 in a Python 3.11+ environment. See README.md.' >&2
    exit 1
fi
lean-pkg --version
lean-pkg claims check --file claims.yaml
lean-pkg coverage check --file coverage.yaml --claims claims.yaml
python3 scripts/check-receipt.py
sh scripts/verify.sh
python3 scripts/check-stamps.py
python3 scripts/test-stamps.py
python3 scripts/check-review.py
