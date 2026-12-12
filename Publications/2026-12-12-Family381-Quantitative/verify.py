from fractions import Fraction as Q
from math import factorial
from random import Random

def val(c,x):
    return sum((a*x**i for i,a in enumerate(c)),Q(0))
def diff(v):
    while len(v)>1: v=[b-a for a,b in zip(v,v[1:])]
    return v[0]
r=Random(381); count=0
for d in range(1,13):
    for _ in range(100):
        c=[Q(r.randint(-8,8),r.randint(1,8)) for i in range(d)]+[Q(r.choice([-3,-2,-1,1,2,3]),r.randint(1,8))]
        n,m=r.sample(range(50),2)
        x=[val(c,n+j) for j in range(d)];y=[val(c,m+j) for j in range(d)]
        A=factorial(d)*c[-1]
        assert diff(x)-diff(y)==A*(n-m)
        eps=max(abs(a-b) for a,b in zip(x,y))
        assert abs(A*(n-m))<=2**(d-1)*eps
        assert x!=y
        e=[Q((-1)**(d-1-j),7) for j in range(d)]
        assert diff(e)==Q(2**(d-1),7)
        count+=1
print(f'PASS: {count} exact rational polynomial pairs (degrees 1–12), finite-window identity, bound and alternating-noise sharpness.')
for _ in range(1200):
    C=Q(r.randint(1,30),r.randint(1,8));d=r.randint(0,8)
    A,B,M,T,U=[Q(r.randint(0,40),r.randint(1,8)) for i in range(5)]
    S=Q(32,3)*(12*C+4*C*d+A+B/2+M+T/8+U/24)
    eps=S-128*C
    assert S>=128*C+Q(128,3)*C*d
    assert S>=Q(512,3)*C or d==0
    assert 4*C*d<=3*eps/32 and A<=3*eps/32 and B<=3*eps/16 and M<=3*eps/32 and T<=3*eps/4 and U<=9*eps/4
print('PASS: 1200 exact rational scalar-defect fixtures; gap, isolation and all six controls.')
