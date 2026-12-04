import pickle,itertools
n,num,den,cert=pickle.load(open('cert5.pkl','rb'))
cfgs=list(itertools.product(range(3),repeat=5))
def var(i): return "y "+" ".join(map(str,cfgs[i]))
def lin(v):
  s=""
  for i,x in v:
    t=f"{abs(x)} * {var(i)}" if abs(x)!=1 else var(i)
    s = (("-" if x<0 else "")+t) if s=="" else s+(" - " if x<0 else " + ")+t
  return s
def nm(c): return "".join(map(str,c))
Y="(y : Fin 3 → Fin 3 → Fin 3 → Fin 3 → Fin 3 → ℝ)"
def sector_thm(s):
  cs=[c for c in cfgs if sum(c)==s]
  lhs1=" + ".join(f"G5 y {' '.join(map(str,c))} ^ 2" for c in cs)
  lhs2=" + ".join(f"y {' '.join(map(str,c))} * G5 y {' '.join(map(str,c))}" for c in cs)
  terms=[]
  for ss,v,co in cert:
    if ss!=s: continue
    q=f"({co.numerator}/{co.denominator} : ℝ)" if co.denominator!=1 else f"({co.numerator} : ℝ)"
    terms.append(f"{q} * ({lin(v)}) ^ 2")
  lem=", ".join("G5_"+nm(c) for c in cs)
  return (f"set_option maxHeartbeats 0 in\n/-- Sector `Σσ = {s}` of the certificate. -/\ntheorem sec5_{s} {Y} :\n    0 ≤ 5 * ({lhs1}) -\n      12 * ({lhs2}) := by\n"
    f"  have e : 5 * ({lhs1}) -\n      12 * ({lhs2}) =\n    " + " +\n    ".join(terms) +
    f" := by\n    simp only [{lem}]\n    ring\n  rw [e]; positivity\n")
head="""import {imp}

namespace APEX.AKLT.Gap
open APEX.AKLT.Chain APEX.AKLT.GroundSpace BigOperators

"""
a=head.format(imp="APEX.AKLT.GapLocal")+"""/-- `6 h₅` acting on a 5-site wave function `y`. -/
noncomputable def G5 (y : Fin 3 → Fin 3 → Fin 3 → Fin 3 → Fin 3 → ℝ) (a b c d e : Fin 3) : ℝ :=
  ∑ p, ∑ q, ((tab a b p q : ℝ) * y p q c d e + (tab b c p q : ℝ) * y a p q d e +
    (tab c d p q : ℝ) * y a b p q e + (tab d e p q : ℝ) * y a b c p q)

"""+open('g5lemmas.txt').read()+"\n\n"+"\n".join(sector_thm(s) for s in [0,1,2,3,7,8,9,10])+"\nend APEX.AKLT.Gap\n"
open('/home/claude/work/APEX-Lean/APEX/AKLT/GapSOS5a.lean','w').write(a)
for s,suf in [(4,'b'),(5,'c'),(6,'d')]:
  open(f'/home/claude/work/APEX-Lean/APEX/AKLT/GapSOS5{suf}.lean','w').write(head.format(imp="APEX.AKLT.GapSOS5a")+sector_thm(s)+"\nend APEX.AKLT.Gap\n")
