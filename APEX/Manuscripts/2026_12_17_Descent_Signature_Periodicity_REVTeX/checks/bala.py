from math import comb
import sys
N=int(sys.argv[1]) if len(sys.argv)>1 else 400
a=[1]
for n in range(1,N):
    a.append(1+sum(2*(-4)**(j-1)*comb(4*n+3,4*j)*a[n-j] for j in range(1,n+1)))
print(a[:5])
def minper(seq,m):
    s=[x%m for x in seq]; L=len(s)
    best=None
    for T in range(1,L//3):
        for N0 in range(0,L//3):
            if all(s[n+T]==s[n] for n in range(N0,L-T)):
                return T,N0
    return None
for m in [2,4,8,16,32,64,128,256,1000,3,9,27,5,25,7,49,11,13,17,19,23,29,31,37,41,43,125]:
    print(m,minper(a,m))
