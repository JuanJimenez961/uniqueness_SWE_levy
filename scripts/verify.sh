#!/bin/sh
set -eu
cd "$(dirname "$0")/.."

lake build WavePLC
lake env lean Audit.lean
lake env lean Guide.lean
