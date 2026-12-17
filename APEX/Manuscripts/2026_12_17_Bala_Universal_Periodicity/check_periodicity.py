"""Finite exact-integer regression checks, not a proof of universal periodicity."""
def residues(m, N):
    row = [1] + [0]*(4*N+3)
    a = []
    w = [0]+[2*pow(-4,j-1,m)%m for j in range(1,N+1)]
    for k in range(1,4*N+4):
        for j in range(k,0,-1):
            row[j]=(row[j]+row[j-1])%m
        if k%4==3:
            n=k//4
            a.append((1+sum(w[j]*row[4*j]*a[n-j] for j in range(1,n+1)))%m)
    return a

def bound(p,r):
    if p==2:
        return 2**(r-1),0
    return p**(r-1)*((p-1) if p%4==1 else (p*p-1))//4, max(0,r//4)

if __name__=='__main__':
    cases=[(2,r) for r in range(1,11)]+[(3,r) for r in range(1,5)]+[(5,r) for r in range(1,5)]+[(7,r) for r in range(1,3)]+[(11,1),(13,1),(17,1)]
    for p,r in cases:
        m=p**r
        T,N=bound(p,r)
        a=residues(m,2*T+N+8)
        assert a[N:-T]==a[N+T:],(m,T,N)
        if p==2 and r>=2:
            assert a[T//2]==(1+2**(r-1))%m
        print(f'{m:4} T={T:4} N={N} checks={len(a)-N-T}')
    a=residues(1000,250)
    assert all(x==(1+70*n+200*n*(n-1))%1000 for n,x in enumerate(a))
    print('PASS: 23 prime powers; mod 1000 polynomial on 251 terms')
