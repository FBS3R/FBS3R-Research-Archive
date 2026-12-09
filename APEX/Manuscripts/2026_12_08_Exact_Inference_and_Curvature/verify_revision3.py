#!/usr/bin/env python3
"""Exact revision-3 arithmetic certificates. No new Lean runs or simulations."""
from fractions import Fraction as F
from verify_exact import interval, rows, feasible, W, score, polynomial, curvature

J, support = interval(rows(F(1,10000)))
assert J == (F(55765085149163266390000,57318770483268400473361),
             F(931794254542201692010000,425478420581162214761701))
assert sorted(support) == [1,2,3,4,5,6]
assert J[0] < 1 < 2 < J[1]
assert all(feasible(rows(F(1,10000)),b) for b in J)
for i,(b,_,_) in enumerate(W,1):
    D=rows(F(1,10000))
    assert not feasible(D,b) and feasible([r for r in D if r[0]!=i],b)
print('I: exact interval',J,'and all six deletion witnesses PASS')

cA=tuple(F(n,31) for n in (132,676,988,444))
cB=tuple(map(F,(8,48,88,48)))
LA,UA=F(14334611827,26290028544),F(3584172725,6572507136)
LB,UB=F(123928637,303562752),F(61975031,151781376)
assert polynomial(cA,LA)>0>polynomial(cA,UA)
assert polynomial(cB,LB)>0>polynomial(cB,UB)
y0=F(85287,50000)
lever=lambda t:(1+3*t)/(1+t)
assert lever(LA)<y0<lever(UA)
def objective(y):
    t=(y-1)/(3-y)
    return min(F(62,1221)*score(cA,t),F(1,8)*score(cB,t))
a,b,c=map(objective,(F(5,3),F(775,446),y0))
assert (a,b,c)==(F(961,628815),F(185227,121123200),F(1797272771,1173940757904))
assert c>F(10017,10000)*a and c>F(10011,10000)*b
print('II: both branch brackets and exact gain fractions PASS',a,b,c)
S=F(4); u=F(3,2); d=S-2*u
assert -1/S+d*d/(4*S*u*u)==curvature(u,u,S)==F(-2,9)
print('III: sharp positive-gap example',curvature(u,u,S),'PASS')
print('All revision-3 exact arithmetic checks passed; no new Lean run or simulation.')
