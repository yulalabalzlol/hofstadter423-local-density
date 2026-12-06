#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")/.."
sha256sum -c SHA256SUMS
lake env lean --version
mkdir -p .lake/build/lib/lean
lake env lean -o .lake/build/lib/lean/Hofstadter423_V9_WindowRepair.olean lean/Hofstadter423_V9_WindowRepair.lean 2>&1 | tee lean-audit.log
python3 scripts/check_audit.py lean-audit.log
