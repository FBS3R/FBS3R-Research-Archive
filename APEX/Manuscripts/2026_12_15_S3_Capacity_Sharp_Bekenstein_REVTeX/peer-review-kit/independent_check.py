#!/usr/bin/env python3
"""Independent exact arithmetic certificate, not a Lean replay."""
from itertools import accumulate
from fractions import Fraction
from math import isqrt, log, pi

def require(test, label):
    if not test:
        raise RuntimeError(label)

def fock(N, n):
    a = [1] + [0]*n
    for k in range(1, min(N,n)+1):
        for _ in range(k*k):
            for e in range(k,n+1):
                a[e] += a[e-k]
    return list(accumulate(a))

expected = [1,2,7,21,61,162,428,1077,2670,6435,15248,35416,81065,182656,406310,892356,1937897,4163064,8855485,18660219]
require(fock(19,19)==expected, "small exact count")
for N in range(21):
    row=fock(N,19)
    require(all(v**4 <= 61**n for n,v in enumerate(row)), "finite sharp bound")
    if N>=4: require(row[4]==61, "equality")
# For all larger N, modes k>n cannot contribute; no extrapolation needed.
# Universal analytic tail certificate: sum_{k=21}^infty k^2 / 2^k = 486/2^20.
# Recurrence plus tail yields F_N(n) <= C*2^n for every n.
c=Fraction(1)
for k in range(1,21):
    c *= Fraction(2**k, 2**k-1)**(k*k)
require(c <= Fraction(6471,10), "low product")
tail=Fraction(486,2**20)
require(tail <= Fraction(1,1000), "tail")
C=Fraction(6471000,9990)
require(Fraction(6471,10)+C/1000 <= C, "inductive majorant")
require(6471000**4*16**20 <= 9990**4*61**20 and 16<61, "all n>=20")
# The arithmetic certificate supports the analytic induction in the manuscript.
def berger(d,a,L):
    return sum(k+1 for k in range(isqrt(L//d+1)) for j in range(k+1)
               if d*k*(k+2)+a*(k-2*j)**2<=L)
for d in range(1,5):
    for L in range(65):
        M=isqrt(L//d+1)
        P=1
        while 4*d*P*(P+1)<=L: P+=1
        old=berger(d,0,L)
        require(6*old==M*(M+1)*(2*M+1), "round")
        for a in range(L+2):
            new=berger(d,a,L)
            require(P*P<=new<=old, "sandwich/monotonicity")
            require((new==P*P)==(L<3*d+a), "exact collapse threshold")
            old=new
require(berger(1,99,10000)==33122, "published example")
require(berger(1,10001,10000)==2500, "base example")
print("PASS: exact finite counts, universal-tail inequalities and sampled Berger identities")
print("F(0..19) =",expected)
print("ln(61)/4 =",log(61)/4, "relative coefficient =",log(61)/(8*pi))
print("energy budget per bit =",4*log(2)/log(61), "bits per energy unit =",log(61)/(4*log(2)))
print("This is an arithmetic cross-check, not an independent Lean kernel run.")
