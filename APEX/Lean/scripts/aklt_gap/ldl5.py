import itertools, numpy as np, math, pickle, sys, time
from fractions import Fraction as F
n=int(sys.argv[1]); num,den=int(sys.argv[2]),int(sys.argv[3])  # Delta=num/den
tab=[[[[6,0,0],[0,0,0],[0,0,0]],[[0,3,0],[3,0,0],[0,0,0]],[[0,0,1],[0,2,0],[1,0,0]]],
 [[[0,3,0],[3,0,0],[0,0,0]],[[0,0,2],[0,4,0],[2,0,0]],[[0,0,0],[0,0,3],[0,3,0]]],
 [[[0,0,1],[0,2,0],[1,0,0]],[[0,0,0],[0,0,3],[0,3,0]],[[0,0,0],[0,0,0],[0,0,6]]]]
cfgs=list(itertools.product(range(3),repeat=n)); idx={c:i for i,c in enumerate(cfgs)}
D=len(cfgs); M=np.zeros((D,D),dtype=object)
for c in cfgs:
  for k in range(n-1):
    for p in range(3):
      for q in range(3):
        t=tab[c[k]][c[k+1]][p][q]
        if t:
          c2=list(c); c2[k]=p; c2[k+1]=q; M[idx[c],idx[tuple(c2)]]+=t
print(sorted(set(np.round(np.linalg.eigvalsh(M.astype(float)/6),5)))[:4])
# Q = den*M^2 - 6*num*M  (h^2 - Δh scaled by 36*den)
Q=den*M.dot(M)-6*num*M
sec={}
for i,c in enumerate(cfgs): sec.setdefault(sum(c),[]).append(i)
cert=[]; t0=time.time()
for s,ids in sorted(sec.items()):
  A=[[F(int(Q[i,j])) for j in ids] for i in ids]
  m=len(ids); rem=list(range(m))
  while rem:
    cand=[r for r in rem if A[r][r]!=0]
    if not cand:
      assert all(A[r][t]==0 for r in rem for t in rem); break
    p=min(cand,key=lambda r:(sum(1 for t in rem if A[r][t]!=0), -A[r][r]))
    d=A[p][p]; assert d>0; v=[A[p][t] for t in range(m)]
    for r in rem:
      if v[r]!=0:
        for t in rem: 
          if v[t]!=0: A[r][t]-=v[r]*v[t]/d
    rem.remove(p)
    dd=1
    for x in v: dd=dd*x.denominator//math.gcd(dd,x.denominator)
    iv=[int(x*dd) for x in v]; g=0
    for x in iv: g=math.gcd(g,x)
    iv=[x//g for x in iv]; scale=F(dd,g)
    cert.append((s,[(ids[t],iv[t]) for t in range(m) if iv[t]!=0],1/(d*scale*scale)))
print(len(cert), sum(len(c[1]) for c in cert), sum(len(c[1])**2 for c in cert),
  sum(len(str(x)) for c in cert for _,x in c[1])+sum(len(str(c[2])) for c in cert), time.time()-t0)
pickle.dump((n,num,den,cert),open(f'cert{n}.pkl','wb'))
