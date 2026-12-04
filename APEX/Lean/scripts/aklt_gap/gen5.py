import pickle,itertools,sys
n,num,den,cert=pickle.load(open('cert5.pkl','rb'))
tab=[[[[6,0,0],[0,0,0],[0,0,0]],[[0,3,0],[3,0,0],[0,0,0]],[[0,0,1],[0,2,0],[1,0,0]]],
 [[[0,3,0],[3,0,0],[0,0,0]],[[0,0,2],[0,4,0],[2,0,0]],[[0,0,0],[0,0,3],[0,3,0]]],
 [[[0,0,1],[0,2,0],[1,0,0]],[[0,0,0],[0,0,3],[0,3,0]],[[0,0,0],[0,0,0],[0,0,6]]]]
cfgs=list(itertools.product(range(3),repeat=5)); idx={x:i for i,x in enumerate(cfgs)}
def var(i): return "y "+" ".join(map(str,cfgs[i]))
def lin(v):
  s=""
  for i,x in v:
    t=f"{abs(x)} * {var(i)}" if abs(x)!=1 else var(i)
    s = (("-" if x<0 else "")+t) if s=="" else s+(" - " if x<0 else " + ")+t
  return s if s else "0"
out=[]
for c in cfgs:
  row={}
  for k in range(4):
    for p in range(3):
      for q in range(3):
        t=tab[c[k]][c[k+1]][p][q]
        if t:
          c2=list(c); c2[k]=p; c2[k+1]=q; j=idx[tuple(c2)]; row[j]=row.get(j,0)+t
  v=[(j,x) for j,x in sorted(row.items()) if x!=0]
  nm="".join(map(str,c))
  out.append(f"lemma G5_{nm} (y : Fin 3 → Fin 3 → Fin 3 → Fin 3 → Fin 3 → ℝ) :\n    G5 y {' '.join(map(str,c))} = {lin(v)} := by\n  simp [G5, Fin.sum_univ_three]; ring")
open('g5lemmas.txt','w').write("\n".join(out))
open('g5names.txt','w').write(", ".join("G5_"+"".join(map(str,c)) for c in cfgs))
terms=[]
for s,v,co in cert:
  cs=f"({co.numerator}/{co.denominator} : ℝ)" if co.denominator!=1 else f"({co.numerator} : ℝ)"
  terms.append(f"{cs} * ({lin(v)}) ^ 2")
open('rhs5.txt','w').write("    " + " +\n    ".join(terms))
