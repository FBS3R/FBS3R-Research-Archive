"""Independent exact modular scan; minimality conditional on analytic upper bound.
Requires NumPy and SymPy. All integer arithmetic fits int64 for these cases.
"""
import numpy as np
from sympy import primerange, divisors

def residues(m,N):
    row=np.zeros(4*N+4,dtype=np.int64); row[0]=1
    a=np.zeros(N+1,dtype=np.int64)
    w=np.array([0]+[2*pow(-4,j-1,m)%m for j in range(1,N+1)],dtype=np.int64)
    for k in range(1,4*N+4):
        row[1:k+1]=(row[1:k+1]+row[:k])%m
        if k%4==3:
            n=k//4
            a[n]=(1+np.sum((w[1:n+1]*row[4:4*n+1:4]%m)*a[n-1::-1]) if n else 1)%m
    return a

def scan():
    cases=[(int(p),1) for p in primerange(3,102)]+[(3,r) for r in range(2,8)]+[(5,r) for r in range(2,6)]+[(7,2),(7,3),(11,2),(13,2),(17,2),(19,2),(29,2),(37,2)]
    for p,r in cases:
        m=p**r
        T=p**(r-1)*((p-1) if p%4==1 else p*p-1)//4
        N=r//4
        a=residues(m,2*T+N+8)
        assert np.array_equal(a[N:N+T],a[N+T:N+2*T]),(p,r,T)
        d=next(int(d) for d in divisors(T) if np.array_equal(a[N:N+T],a[N+d:N+d+T]))
        s=max((j+1 for j in range(N) if a[j]!=a[j+d]),default=0)
        print(p,r,m,T,d,N,s,flush=True)
        assert d==T and s==N,(p,r,d,s)
    print("PASS",len(cases),"odd prime-power windows")

if __name__=="__main__":
    scan()
