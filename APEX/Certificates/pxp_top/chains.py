import sys
from collections import defaultdict
def count(m):
    k=2*m
    trajs=[]  # (flipmask, occmask)
    for a in range(k):
        for b in range(a+1,k):
            occ=sum(1<<t for t in range(a+1,b+1))
            fl=(1<<a)|(1<<b)
            trajs.append((fl,occ)); trajs.append((fl,((1<<k)-1)^occ))
    f=defaultdict(int)
    for i,(fl,o) in enumerate(trajs): f[(fl,i)]+=1
    for step in range(m-1):
        g=defaultdict(int)
        for (used,i),c in f.items():
            o=trajs[i][1]
            for j,(fl2,o2) in enumerate(trajs):
                if fl2&used==0 and o&o2==0: g[(used|fl2,j)]+=c
        f=g
    return sum(f.values())
for m in range(int(sys.argv[2]) if len(sys.argv)>2 else 1,int(sys.argv[1])+1): print(m,count(m),flush=True)
