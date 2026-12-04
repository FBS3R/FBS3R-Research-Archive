import itertools, numpy as np
from fractions import Fraction as F
tab=[[[[6,0,0],[0,0,0],[0,0,0]],[[0,3,0],[3,0,0],[0,0,0]],[[0,0,1],[0,2,0],[1,0,0]]],
 [[[0,3,0],[3,0,0],[0,0,0]],[[0,0,2],[0,4,0],[2,0,0]],[[0,0,0],[0,0,3],[0,3,0]]],
 [[[0,0,1],[0,2,0],[1,0,0]],[[0,0,0],[0,0,3],[0,3,0]],[[0,0,0],[0,0,0],[0,0,6]]]]
cfgs=list(itertools.product(range(3),repeat=4))
idx={c:i for i,c in enumerate(cfgs)}
M=np.zeros((81,81),dtype=np.int64)
for c in cfgs:
  a,b,cc,d=c
  for p in range(3):
    for q in range(3):
      M[idx[c],idx[(p,q,cc,d)]]+=tab[a][b][p][q]
      M[idx[c],idx[(a,p,q,d)]]+=tab[b][cc][p][q]
      M[idx[c],idx[(a,b,p,q)]]+=tab[cc][d][p][q]
print((M==M.T).all())
ev=np.linalg.eigvalsh(M/6.0); print(sorted(set(np.round(ev,6))))
np.save('M.npy',M)
