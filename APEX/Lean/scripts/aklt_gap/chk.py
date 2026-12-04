import pickle,itertools,numpy as np
from fractions import Fraction as F
M=np.load('M.npy'); Q=5*M@M-12*M
c=pickle.load(open('cert_mark.pkl','rb'))
R=[[F(0)]*81 for _ in range(81)]
for s,v,co in c:
  for i,x in v:
    for j,z in v: R[i][j]+=co*x*z
print(all(R[i][j]==Q[i,j] for i in range(81) for j in range(81)))
print(max(len(str(co)) for _,_,co in c), max(len(str(x)) for _,v,_ in c for _,x in v))
