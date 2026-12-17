import itertools, random
from math import comb
def brute(Dfun,n):
    req={k for k in range(1,n) if Dfun(k)}
    c=0
    for p in itertools.permutations(range(n)):
        if {k for k in range(1,n) if p[k-1]>p[k]}==req: c+=1
    return c
def viarec(Dfun,N):
    B=[0]*(N+1); A=[1]+[0]*N
    for n in range(1,N+1):
        B[n]=1-sum(comb(n,k)*B[k] for k in range(1,n) if Dfun(k))
        s=sum(1 for k in range(1,n) if Dfun(k))
        A[n]=(-1)**s*B[n]
    return A
random.seed(1); bad=0; cases=0
for trial in range(60):
    L=random.randint(1,5); K=random.randint(1,4)
    pat=[random.random()<.5 for _ in range(L)]; pre=[random.random()<.5 for _ in range(K)]
    Df=lambda k,pat=pat,pre=pre,K=K,L=L: pre[k-1] if k<=K else pat[k%L]
    A=viarec(Df,8)
    for n in range(1,9):
        cases+=1
        if brute(Df,n)!=A[n]: bad+=1
print("cases",cases,"bad",bad)
# eventual periodicity check mod m for some patterns, n up to 600
def per(s):
    L=len(s)
    for T in range(1,L//3):
        for N0 in range(L//3):
            if all(s[i+T]==s[i] for i in range(N0,L-T)): return T,N0
for name,Df in [("alt",lambda k:k%2==0),("uudd",lambda k:k%4 in(0,3)),("uud",lambda k:k%3==0),("u5d",lambda k:k%6==0),("pre",lambda k:k in(1,2) or k%3==1)]:
    A=viarec(Df,500)
    print(name,[ (m,per([x%m for x in A])) for m in (2,3,4,5,7,8,9,16,25,27)])
