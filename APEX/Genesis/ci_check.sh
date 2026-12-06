#!/usr/bin/env bash
# Independent replay of the exact assembled Observable Reality proof source.
set -euo pipefail
export LC_ALL=C
here="$(cd "$(dirname "$0")" && pwd)"
root="$(cd "$here/../.." && pwd)"
lean_dir="$root/APEX/Lean"
module="$lean_dir/APEX/Observability/GenesisBase.lean"
report="$(mktemp)"
trap 'rm -f "$report"' EXIT
(cd "$root" && sha256sum -c APEX/Genesis/SHA256SUMS.txt)
(cd "$lean_dir" && lake env lean -DwarningAsError=true "$module") > "$report" 2>&1 || { cat "$report"; exit 1; }
cat "$report"
python3 -I "$root/APEX/cert_check.py" "$report" "$here/ACCEPTED_THEOREMS.txt" "$module" "$lean_dir/APEX/Observability"
echo "GENESIS_COMBINED_REPLAY_PASS_10_OF_10"
