"""Finite checks for the analytical descent-signature theorem (standard Python).
Run: python3 check_descent_signatures.py
"""
from collections import Counter
from itertools import permutations
from math import comb

def signed_counts(nmax, L, S):
    f = [0]*(nmax+1)
    for n in range(1,nmax+1):
        f[n] = 1-sum(comb(n,k)*f[k] for k in range(1,n) if k%L in S)
    return f

def check():
    counts = {}
    for n in range(1,8):
        counts[n] = Counter(sum(1<<j for j in range(n-1) if p[j]>p[j+1])
                            for p in permutations(range(n)))
    checks = 0
    for L in range(1,5):
        for mask in range(1<<L):
            S = {r for r in range(L) if mask>>r&1}
            f = signed_counts(7,L,S)
            for n in range(1,8):
                des = [k for k in range(1,n) if k%L in S]
                a = (-1)**len(des)*f[n]
                pattern = sum(1<<(k-1) for k in des)
                assert a == counts[n][pattern], (L,S,n,a,counts[n][pattern])
                checks += 1
    print("PASS", checks, "(pattern,length) cases; 30 templates, lengths 1..7")
    f = signed_counts(19,4,{0,3})
    a = []
    for n in range(5):
        a.append(1+sum(2*(-4)**(j-1)*comb(4*n+3,4*j)*a[n-j]
                       for j in range(1,n+1)))
        assert a[-1]==f[4*n+3]
    print("A131454:",a)

if __name__=="__main__":
    check()
