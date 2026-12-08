#!/usr/bin/env python3
"""Deterministic rational certificates for the accompanying draft manuscripts.
No sampling, simulation, model calls, floating-point decision or external dependency.
This reproduces arithmetic, not Lean kernel verification or the general proofs.
"""
from fractions import Fraction as F
from itertools import product
from collections import defaultdict

# Manuscript I: rows are (label, lower lever, upper lever, lower raw band, upper raw band).
def constraints(rows):
    """Return (a,c,support) for affine a*b+c >= 0, or a failed constant."""
    lowers, uppers = [], []
    caps, ans = {}, []
    for i,l,h,v,u in rows:
        assert 0 < l <= h and v <= u
        B=h**3*u
        if B<=0: ans.append((F(0),F(-1),{i}))
        caps[i]=(B/h,h)
    for (i,l,_,v,_),(j,_,h,_,u) in product(rows,repeat=2):
        C=h**3*u-l**3*v
        if h==l:
            if C<0: ans.append((F(0),F(-1),{i,j}))
            continue
        c=C/(h-l)
        if h>l:
            if c<=0: ans.append((F(0),F(-1),{i,j}))
            else: uppers.append((i,j,l,h,c))
        elif c>0: lowers.append((i,j,l,h,c))
    by_lower,by_upper=defaultdict(list),defaultdict(list)
    for row in uppers:
        by_lower[row[0]].append(row)
        by_upper[row[1]].append(row)
    for i,j,l,h,c in lowers:
        cap,hj=caps[j]
        ans.append((-c*l,cap-c,{i,j}))
        for k,m,ll,hh,cc in by_lower[i]:
            ans.append((cc*hh-c*h,cc-c,{i,j,m}))
        for k,m,ll,hh,cc in by_upper[j]:
            ans.append((cc*ll-c*l,cc-c,{i,j,k}))
    return ans

def interval(rows):
    lo,hi=F(0),None
    ls,hs=set(),set()
    for a,c,I in constraints(rows):
        if a==0:
            if c<0: return None,I
        elif a>0:
            r=-c/a
            if r>lo: lo,ls=r,I
        else:
            r=-c/a
            if hi is None or r<hi: hi,hs=r,I
    if hi is not None and (hi<=0 or hi<lo):return None,ls|hs
    return (lo,hi),ls|hs

def feasible(rows,b):
    """Independent fixed-b full Q elimination, with all crossed constraints."""
    if b<=0: return False
    if not rows:return True
    hi=min(h*h*u*(1+h*b) for i,l,h,v,u in rows)
    low=F(0)
    for (i,l,_,v,_),(j,_,h,_,u) in product(rows,repeat=2):
        t=(h**3*u-l**3*v)*(1+l*b)*(1+h*b)
        if l==h and t<0:return False
        if l<h:hi=min(hi,t/(h-l))
        if l>h:low=max(low,t/(h-l))
    return hi>0 and hi>=low

B=[(F(0),F(5,2)),(F(205,77),F(11,3)),(F(11,4),F(2022,539)),
   (F(0),F(647,231)),(F(0),F(17,6)),(F(2857,1001),F(27,7))]
W=[(F(1,2),F(73,24),F(35,48)),(F(5,2),F(8923,3003),F(512,273)),
   (F(7,8),F(253,84),F(215,224)),(F(5,2),F(193,65),F(9216,5005)),
   (F(31,32),F(745,248),F(7875,7936)),(F(5,2),F(3427,1155),F(64,35))]

def rows(eps):return [(r,F(r)-eps,F(r)+eps,L/r**3,U/r**3) for r,(L,U) in enumerate(B,1)]
def reading(r,b,d,q):return d-q/(1+r*b)

def check_sharpness():
    for b,d,q in [(F(1),F(3),F(1)),(F(2),F(229,77),F(120,77))]:
        assert 0<q<d and all(L<=reading(r,b,d,q)<=U for r,(L,U) in enumerate(B,1))
    for i,(b,d,q) in enumerate(W,1):
        assert b>0 and 0<q<d
        assert [r for r,(L,U) in enumerate(B,1) if not L<=reading(r,b,d,q)<=U]==[i]
    for eps in (F(0),F(1,10000)):
        D=rows(eps)
        J,S=interval(D)
        assert J is not None and len(S)<=6
        assert J[0]<=1 and (J[1] is None or J[1]>=2)
        if eps==0:assert J==(F(1),F(2))
        for i,(b,_,_) in enumerate(W,1):
            reduced=[r for r in D if r[0]!=i]
            assert not feasible(D,b) and feasible(reduced,b)
            Jr,_=interval(reduced)
            assert not (J[0]<=b and (J[1] is None or b<=J[1]))
            assert Jr[0]<=b and (Jr[1] is None or b<=Jr[1])
        print('I: width',2*eps,'feasible interval',J,'support',sorted(S),'; all six deletion witnesses PASS')
    D=rows(F(1,10000))
    def pair(b,i,j):
        _,l,_,v,_=D[i-1]; _,_,h,_,u=D[j-1]
        return (h**3*u-l**3*v)*(1+l*b)*(1+h*b)/(h-l)
    for b,i,j,k,m in [(F(1,2),2,1,3,5),(F(5,2),6,4,2,4),(F(7,8),3,1,3,5),(F(31,32),3,1,3,5)]:
        assert D[j-1][2]<D[i-1][1] and D[m-1][2]>D[k-1][1]
        assert pair(b,i,j)>pair(b,k,m)
    print('I: all four strict-width pair conflicts PASS')

# Manuscript II: weighted Emax design, R29/R30/R32.
def polynomial(c,t):
    p,q,r,s=c
    return p+2*p*t+(q-r)*t*t-2*s*t**3-s*t**4

def score(c,t):
    p,q,r,s=c
    return (t+t*t)/(p+q*t+r*t*t+s*t**3)

def check_design():
    x,z,A,B=F(1),F(3),F(2,31),F(1)
    y_normal=(x+z+2*B*x*z)/(2+B*(x+z))
    y_cross=(1-x*z*A*B)/(A*B*((x+z)+x*z*(A+B)))
    assert y_normal==F(5,3) and y_cross==F(775,446)
    # equal-error crossing lies strictly between the two odds peaks
    t=(y_cross-x)/(z-y_cross)
    assert (1+B*x)**2/(1+B*z)**2 < t*t < ((1+A*x)*(1+B*x))/((1+A*z)*(1+B*z))
    cA=(F(132,31),F(676,31),F(988,31),F(444,31))
    cB=tuple(map(F,(8,48,88,48)))
    L,U=F(14334611827,26290028544),F(3584172725,6572507136)
    assert polynomial(cA,L)>0>polynomial(cA,U)
    CA,CB=F(62,1221),F(1,8)
    assert all(CA*score(cA,t)<=CB*score(cB,t) for t in (L,U))
    y=lambda t:(x+z*t)/(1+t)
    assert y(L)==F(69293864025,40624640371) and y(U)==F(17325025311,10156679861)
    print('II: normalized optimum',y_normal,'equal-error optimum',y_cross,'weighted interval',(y(L),y(U)),'PASS')

# Manuscript III: exact examples, not a cosmological fit.
def curvature(A,B,S):return ((S-A-B)**2/(4*A*B)-1)/S

def check_flrw():
    S,B=F(4),F(1)
    assert [curvature(F(A),B,S) for A in (2,3,4)]==[F(-7,32),F(-1,4),F(-15,64)]
    # A and B both vary; extrema follow the analytic theorem in the draft.
    lA,uA,lB,uB=F(2),F(4),F(1),F(2)
    assert lA+lB<S<uA+uB
    L=(max(lA,lB-S),max(lB,lA-S)); U=(min(uA,uB+S),min(uB,uA+S))
    a=max(lA,S-uB);b=S-a
    assert lA<=a<=uA and lB<=b<=uB and curvature(a,b,S)==-1/S
    print('III: joint example extrema',(-1/S,max(curvature(*L,S),curvature(*U,S))),'; witness',(a,b),'PASS')

if __name__=='__main__':
    check_sharpness();check_design();check_flrw()
    print('All exact arithmetic checks passed. No new Lean runs or simulations.')
