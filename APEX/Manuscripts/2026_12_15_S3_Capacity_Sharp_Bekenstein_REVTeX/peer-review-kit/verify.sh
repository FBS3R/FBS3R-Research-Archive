#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
export LC_ALL=C
python3 - <<'PY'
import hashlib, pathlib
for name, expected in {
 "BergerCapacity.lean":"6598d83c87502258cc17f909a1bd0c7c5c74e8b7",
 "FockBekenstein.lean":"6397e1e74bf02b1086dcaea03d7b6f2083feadd8",
}.items():
    raw=(pathlib.Path("proofs")/name).read_bytes()
    actual=hashlib.sha1(b"blob "+str(len(raw)).encode()+b"\0"+raw).hexdigest()
    if actual!=expected: raise SystemExit("source mismatch: "+name)
    print("SOURCE PASS:",name,actual)
PY
python3 independent_check.py
if grep -nE '\b(sorry|admit|axiom|native_decide|unsafe)\b' proofs/*.lean; then
    echo "Forbidden proof marker found" >&2; exit 1
fi
if ! command -v lean >/dev/null; then echo "Install Lean via elan, toolchain leanprover/lean4:v4.36.0" >&2; exit 1; fi
lean --version | tee lean-version.txt
grep -Eq 'version 4\.36\.0([, )]|$)' lean-version.txt
tmp=$(mktemp -d)
trap 'rm -rf "$tmp"' EXIT
cat proofs/BergerCapacity.lean > "$tmp/Berger.lean"
cat >> "$tmp/Berger.lean" <<'LEAN'
#print axioms BergerCapacity.capK_stable
#print axioms BergerCapacity.cap_antitone
#print axioms BergerCapacity.cap_round
#print axioms BergerCapacity.cap_collapse
#print axioms BergerCapacity.cap_sandwich
LEAN
cat proofs/FockBekenstein.lean > "$tmp/Fock.lean"
cat >> "$tmp/Fock.lean" <<'LEAN'
#print axioms FockBekenstein.fock_le_step_high
#print axioms FockBekenstein.fock_prod_bound
#print axioms FockBekenstein.fock_conformal_le
#print axioms FockBekenstein.fock_sharp
#print axioms FockBekenstein.fock_four
#print axioms FockBekenstein.bits_le_twice_energy
#print axioms FockBekenstein.compRow_correct
#print axioms FockBekenstein.fock_append_big
LEAN
{ lean "$tmp/Berger.lean"; lean "$tmp/Fock.lean"; } 2>&1 | tee lean-kernel.log
python3 - <<'PY'
import re,pathlib
s=pathlib.Path("lean-kernel.log").read_text()
names="capK_stable cap_antitone cap_round cap_collapse cap_sandwich fock_le_step_high fock_prod_bound fock_conformal_le fock_sharp fock_four bits_le_twice_energy compRow_correct fock_append_big".split()
allowed={"propext","Quot.sound","Classical.choice"}
for name in names:
    m=re.search(r"'\w+\."+re.escape(name)+r"'\s+(?:depends on axioms:\s*\[([^\]]*)\]|does not depend on any axioms)",s)
    if not m: raise SystemExit("missing axiom report: "+name)
    axioms={a.strip() for a in (m.group(1) or "").split(",") if a.strip()}
    if not axioms<=allowed: raise SystemExit("unexpected axioms: "+repr(axioms-allowed))
if re.search(r"\b(?:sorryAx|warning:|error:)\b",s): raise SystemExit("review diagnostics")
print("PASS: all 13 axiom reports match the allowlist")
PY
echo "LEAN KERNEL REPLAY PASS"
