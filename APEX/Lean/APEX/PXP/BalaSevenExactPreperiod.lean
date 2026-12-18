import APEX.PXP.BalaSevenCanonicalMoment
import APEX.PXP.BalaSevenProjection

namespace APEX.PXP.SevenExactPreperiod
open APEX.PXP.SevenProjection APEX.PXP.BalaExactPeriod
/-- The actual Bala sequence A131454 has exactly floor((s+1)/4)
preperiod terms modulo 7^(s+1). -/
theorem seven_tower_least_preperiod (s : ℕ) :
    leastPreperiod (7^(s+1)) = (s+1)/4 :=
  seven_tower_least_preperiod_of_nonzero s canonical_moment_nonzero

#print axioms seven_tower_least_preperiod
end APEX.PXP.SevenExactPreperiod
