#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")/.."
out=$(mktemp -d)
trap 'rm -rf "$out"' EXIT
sha256sum -c SHA256SUMS
compiler=(lake env lean)
if [[ ${1:-} == "--local" ]]; then
  : "${LEAN_PATH:?Provide the matching Mathlib olean directories}"
  compiler=(lean)
fi
"${compiler[@]}" --version | grep -F 'version 4.24.0,'
"${compiler[@]}" -j2 -DwarningAsError=true -o "$out/Hofstadter423_v2.olean" Hofstadter423_v2.lean > "$out/build.log" 2>&1 || { cat "$out/build.log"; exit 1; }
python3 scripts/audit.py "$out/build.log"
LEAN_PATH="$out:${LEAN_PATH:-}" "${compiler[@]}" -DwarningAsError=true review/Signature.lean > "$out/signature.log" 2>&1 || { cat "$out/signature.log"; exit 1; }
diff -u review/signature.txt "$out/signature.log"
python3 check.py | tee "$out/tests.txt"
diff -u review/tests.txt "$out/tests.txt"
