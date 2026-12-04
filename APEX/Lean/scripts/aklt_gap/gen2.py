import pickle,itertools,sys
tab=[[[[6,0,0],[0,0,0],[0,0,0]],[[0,3,0],[3,0,0],[0,0,0]],[[0,0,1],[0,2,0],[1,0,0]]],
 [[[0,3,0],[3,0,0],[0,0,0]],[[0,0,2],[0,4,0],[2,0,0]],[[0,0,0],[0,0,3],[0,3,0]]],
 [[[0,0,1],[0,2,0],[1,0,0]],[[0,0,0],[0,0,3],[0,3,0]],[[0,0,0],[0,0,0],[0,0,6]]]]
c=pickle.load(open(sys.argv[1],'rb'))
cfgs=list(itertools.product(range(3),repeat=4))
idx={x:i for i,x in enumerate(cfgs)}
def var(i): a,b,cc,d=cfgs[i]; return f"y {a} {b} {cc} {d}"
def lin(v):
  s=""
  for i,x in v:
    t=f"{abs(x)} * {var(i)}" if abs(x)!=1 else var(i)
    if s=="": s = ("-" if x<0 else "")+t
    else: s += (" - " if x<0 else " + ")+t
  return s if s else "0"
out=[]
out.append("/-! ### Entries of the bond table -/\n")
for a,b,p,q in itertools.product(range(3),repeat=4):
  out.append(f"@[simp] lemma tab_{a}{b}{p}{q} : tab {a} {b} {p} {q} = {tab[a][b][p][q]} := rfl")
out.append("\n/-! ### Explicit form of `6 h₄` -/\n")
for (a,b,cc,d) in cfgs:
  row={}
  for p in range(3):
    for q in range(3):
      for j,co in [(idx[(p,q,cc,d)],tab[a][b][p][q]),(idx[(a,p,q,d)],tab[b][cc][p][q]),(idx[(a,b,p,q)],tab[cc][d][p][q])]:
        row[j]=row.get(j,0)+co
  v=[(j,x) for j,x in sorted(row.items()) if x!=0]
  out.append(f"lemma G4_{a}{b}{cc}{d} (y : Fin 3 → Fin 3 → Fin 3 → Fin 3 → ℝ) :\n    G4 y {a} {b} {cc} {d} = {lin(v)} := by\n  simp only [G4, Fin.sum_univ_three, tab_lemmas]; push_cast; ring")
open('g4lemmas.txt','w').write("\n".join(out))
terms=[]
for s,v,co in c:
  cs=f"({co.numerator}/{co.denominator} : ℝ)" if co.denominator!=1 else f"({co.numerator} : ℝ)"
  terms.append(f"{cs} * ({lin(v)}) ^ 2")
open('rhs.txt','w').write("    " + " +\n    ".join(terms))
names=" ".join(f"G4_{a}{b}{cc}{d}" for (a,b,cc,d) in cfgs)
open('g4names.txt','w').write(names)
tl=", ".join(f"tab_{a}{b}{p}{q}" for a,b,p,q in itertools.product(range(3),repeat=4))
s=open('g4lemmas.txt').read().replace("tab_lemmas",tl); open('g4lemmas.txt','w').write(s)
