import itertools, numpy as np, math, pickle, sys
from fractions import Fraction as F
tab=[[[[6,0,0],[0,0,0],[0,0,0]],[[0,3,0],[3,0,0],[0,0,0]],[[0,0,1],[0,2,0],[1,0,0]]],
 [[[0,3,0],[3,0,0],[0,0,0]],[[0,0,2],[0,4,0],[2,0,0]],[[0,0,0],[0,0,3],[0,3,0]]],
 [[[0,0,1],[0,2,0],[1,0,0]],[[0,0,0],[0,0,3],[0,3,0]],[[0,0,0],[0,0,0],[0,0,6]]]]
N=int(sys.argv[1]); name=sys.argv[2]
cfgs=list(itertools.product(range(3),repeat=N)); idx={c:i for i,c in enumerate(cfgs)}
D=len(cfgs); M=np.zeros((D,D),dtype=object)
for c in cfgs:
  for k in range(N):
    k2=(k+1)%N
    for p in range(3):
      for q in range(3):
        t=tab[c[k]][c[k2]][p][q]
        if t: c2=list(c); c2[k]=p; c2[k2]=q; M[idx[c],idx[tuple(c2)]]+=t
Q=5*M.dot(M)-6*M
sec={}
for i,c in enumerate(cfgs): sec.setdefault(sum(c),[]).append(i)
cert=[]
for s,ids in sorted(sec.items()):
  A=[[F(int(Q[i,j])) for j in ids] for i in ids]; m=len(ids); rem=list(range(m))
  while rem:
    cand=[r for r in rem if A[r][r]!=0]
    if not cand: assert all(A[r][t]==0 for r in rem for t in rem); break
    p=min(cand,key=lambda r:(sum(1 for t in rem if A[r][t]!=0), -A[r][r]))
    d=A[p][p]; assert d>0; v=[A[p][t] for t in range(m)]
    for r in rem:
      for t in rem: A[r][t]-=v[r]*v[t]/d
    rem.remove(p)
    dd=1
    for x in v: dd=dd*x.denominator//math.gcd(dd,x.denominator)
    iv=[int(x*dd) for x in v]; g=0
    for x in iv: g=math.gcd(g,x)
    iv=[x//g for x in iv]; scale=F(dd,g)
    cert.append((s,[(ids[t],iv[t]) for t in range(m) if iv[t]!=0],1/(d*scale*scale)))
print(len(cert), sum(len(c[1])**2 for c in cert))
args=" ".join("abcde"[:N]); Y="(y : "+" → ".join(["Fin 3"]*N)+" → ℝ)"
def var(i): return "y "+" ".join(map(str,cfgs[i]))
def lin(v):
  s=""
  for i,x in v:
    t=f"{abs(x)} * {var(i)}" if abs(x)!=1 else var(i)
    s = (("-" if x<0 else "")+t) if s=="" else s+(" - " if x<0 else " + ")+t
  return s
out=[]
for c in cfgs:
  row={}
  for j in range(D):
    if M[idx[c],j]: row[j]=M[idx[c],j]
  v=sorted(row.items())
  out.append(f"lemma {name}_{''.join(map(str,c))} {Y} :\n    {name} y {' '.join(map(str,c))} = {lin(v)} := by\n  simp [{name}, Fin.sum_univ_three]; ring")
terms=[]
for s,v,co in cert:
  q=f"({co.numerator}/{co.denominator} : ℝ)" if co.denominator!=1 else f"({co.numerator} : ℝ)"
  terms.append(f"{q} * ({lin(v)}) ^ 2")
sums=lambda body: "".join(f"∑ {x}, " for x in "abcde"[:N])+body
thm=(f"set_option maxHeartbeats 0 in\n/-- Exact certificate: `5 (6H)² − 6 (6H) = 180 (H² − H/5)` is a sum of squares. -/\n"
 f"theorem sos_{name} {Y} :\n    0 ≤ 5 * ({sums(name+' y '+args+' ^ 2')}) - 6 * ({sums('y '+args+' * '+name+' y '+args)}) := by\n"
 f"  have e : 5 * ({sums(name+' y '+args+' ^ 2')}) - 6 * ({sums('y '+args+' * '+name+' y '+args)}) =\n    "
 + " +\n    ".join(terms) + f" := by\n    simp only [Fin.sum_univ_three, {', '.join(name+'_'+''.join(map(str,c)) for c in cfgs)}]\n    ring\n  rw [e]; positivity\n")
open(f'{name}.txt','w').write("\n".join(out)+"\n\n"+thm)
