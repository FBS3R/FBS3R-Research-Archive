import sys
sys.argv=['x','3']
exec(open('oddsharp.py').read().split('out=[]')[0])
for p,r in [(3,2),(3,3),(3,4),(5,2),(5,3),(7,2),(11,2),(13,2),(17,2),(19,2)]:
    m=p**r; Tp=(p*p-1)//4 if p%4==3 else (p-1)//4; T=p**(r-1)*Tp
    a=qseq(m,4*(2*T+r+5)+3)
    ok=all(a[n+T]==a[n] for n in range(5,len(a)-T))
    mins=next(d for d in divisors(T) if all(a[n+d]==a[n] for n in range(5,len(a)-d)))
    pre=max([n+1 for n in range(len(a)-mins) if a[n+mins]!=a[n]] or [0])
    print(p,r,T,ok,mins,"preperiod",pre,flush=True)
