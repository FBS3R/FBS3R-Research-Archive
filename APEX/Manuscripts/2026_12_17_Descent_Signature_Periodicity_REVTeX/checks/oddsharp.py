import numpy as np, sys
from sympy import primerange, divisors
def qseq(m, Nmax):
    # q_n with hmul D q = V over Z/m ; return a(n)=q_{4n+3}
    D=np.zeros(Nmax+1,dtype=np.int64)
    D[0]=1
    for k in range(4,Nmax+1,4): D[k]=(-2*pow(-4,k//4-1,m))%m
    q=np.zeros(Nmax+1,dtype=np.int64)
    row=np.zeros(Nmax+2,dtype=np.int64); row[0]=1
    ks=np.arange(4,Nmax+1,4)
    for n in range(Nmax+1):
        if n>0:
            row[1:n+1]=(row[1:n+1]+row[0:n])%m
        V=1 if n%4==3 else 0
        kk=ks[ks<=n]
        s=int(((row[kk]*D[kk])%m*q[n-kk]%m).sum()%m) if len(kk) else 0
        q[n]=(V-s)%m
    return [int(q[4*i+3]) for i in range((Nmax-3)//4+1)]
out=[]
for p in primerange(3,int(sys.argv[1])):
    T=(p*p-1)//4 if p%4==3 else (p-1)//4
    a=qseq(p,4*(2*T+5)+3)
    assert all(a[n+T]==a[n] for n in range(len(a)-T)), p
    # minimal: test T/l for primes l
    mins=T
    ok=True
    for d in divisors(T):
        if all(a[n+d]==a[n] for n in range(len(a)-d)):
            mins=d;break
    print(p,p%4,T,mins,flush=True)
