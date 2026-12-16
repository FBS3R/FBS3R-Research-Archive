"""Reproduce the exact finite-window checks of VERIFICATION_RECEIPT.
Global minimality is conditional on the separately stated analytic upper bounds.
Run from this directory: python3 check_sharp_periods.py
"""
from check_periodicity import residues, bound

CASES = (
    [(2,r) for r in range(1,11)] + [(3,r) for r in range(1,5)]
    + [(5,r) for r in range(1,5)] + [(7,r) for r in range(1,3)]
    + [(11,1),(13,1),(17,1)]
)

def check():
    print("m,bound,threshold,least_period,preperiod")
    for p,r in CASES:
        m = p**r
        T,N = bound(p,r)
        a = residues(m,2*T+N+8)
        assert all(a[n] == a[n+T] for n in range(N,N+T))
        d = next(d for d in range(1,T+1)
                 if T%d==0 and all(a[n]==a[n+d] for n in range(N,N+T)))
        s = max((n+1 for n in range(N) if a[n]!=a[n+d]),default=0)
        if p==2:
            b = [(n+1)*v%m for n,v in enumerate(a)]
            assert all(b[n]==b[n+2*T] for n in range(9))
            assert all((b[n+T]-b[n])%m==T for n in range(T))
        print(f"{m},{T},{N},{d},{s}")
    a = residues(1000,510)
    c = [4*(n+1)*v%1000 for n,v in enumerate(a)]
    assert c[:250]==c[250:500]
    assert len(set(c[:250]))==250 and set(c[:250])==set(range(0,1000,4))
    print("PASS: all 23 finite windows; spectral cycle modulo 1000")

if __name__=="__main__":
    check()
