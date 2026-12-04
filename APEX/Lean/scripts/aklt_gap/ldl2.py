import itertools, numpy as np, math, random, pickle
from fractions import Fraction as F
M=np.load('M.npy'); cfgs=list(itertools.product(range(3),repeat=4))
Q=5*M@M-12*M
sec={}
for i,c in enumerate(cfgs): sec.setdefault(4-sum(c),[]).append(i)
def run(strategy):
  cert=[]
  for s,ids in sorted(sec.items()):
    A=[[F(int(Q[i,j])) for j in ids] for i in ids]
    n=len(ids); rem=list(range(n))
    while rem:
      cand=[r for r in rem if A[r][r]!=0]
      if not cand:
        assert all(A[r][t]==0 for r in rem for t in rem); break
      p=strategy(A,cand,rem)
      d=A[p][p]; v=[A[p][t] for t in range(n)]
      for r in rem:
        for t in rem: A[r][t]-=v[r]*v[t]/d
      rem.remove(p)
      den=1
      for x in v: den=den*x.denominator//math.gcd(den,x.denominator)
      iv=[int(x*den) for x in v]; g=0
      for x in iv: g=math.gcd(g,x)
      iv=[x//g for x in iv]; scale=F(den,g)
      cert.append((s,[(ids[t],iv[t]) for t in range(n) if iv[t]!=0],1/(d*scale*scale)))
  return cert
def size(cert): return sum(len(str(x)) for c in cert for _,x in c[1])+sum(len(str(c[2])) for c in cert), sum(len(c[1])**2 for c in cert)
mk=lambda A,cand,rem: min(cand,key=lambda r:(sum(1 for t in rem if A[r][t]!=0), -A[r][r]))
mk2=lambda A,cand,rem: min(cand,key=lambda r:(sum(len(str(A[r][t])) for t in rem if A[r][t]!=0)))
for name,st in [('mark',mk),('digits',mk2)]:
  c=run(st); print(name,len(c),size(c)); pickle.dump(c,open(f'cert_{name}.pkl','wb'))
