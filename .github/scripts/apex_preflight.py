"""Fast pre-build checks for the APEX Lean gate (stdlib only, no Lean needed).

Reuses the exact functions of APEX/cert_check.py, so it can only fail earlier, never pass something
the post-build gate would reject:
  1. forbidden constructs in comment-stripped Lean sources (sorry, native_decide, axiom, ...);
  2. the `#print axioms` targets in scripts/Axioms.lean equal the accepted-theorem registry.
The authoritative check (actual kernel axioms) still runs after `lake build` in APEX/ci_check.sh.
"""
import runpy
import sys
from pathlib import Path

root = Path(sys.argv[1]) if len(sys.argv) > 1 else Path.cwd()
gate = runpy.run_path(str(root / "APEX/cert_check.py"))
lean = root / "APEX/Lean"
errs = gate["check_sources"](lean / "APEX")
expected = gate["read_registry"](root / "APEX/Audit/ACCEPTED_THEOREMS.txt")
targets = gate["targets_in_script"](lean / "scripts/Axioms.lean")
if sorted(targets) != sorted(expected):
    errs.append("Axioms.lean targets differ from registry: "
                f"missing {sorted(set(expected) - set(targets))}, extra {sorted(set(targets) - set(expected))}")
for e in errs:
    print("FAIL:", e)
if errs:
    sys.exit(1)
print(f"PREFLIGHT OK: {len(expected)} registered targets, sources clean")
