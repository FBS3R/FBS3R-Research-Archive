import sympy as sp, itertools
tab=[[[[6,0,0],[0,0,0],[0,0,0]],[[0,3,0],[3,0,0],[0,0,0]],[[0,0,1],[0,2,0],[1,0,0]]],
 [[[0,3,0],[3,0,0],[0,0,0]],[[0,0,2],[0,4,0],[2,0,0]],[[0,0,0],[0,0,3],[0,3,0]]],
 [[[0,0,1],[0,2,0],[1,0,0]],[[0,0,0],[0,0,3],[0,3,0]],[[0,0,0],[0,0,0],[0,0,6]]]]
A=[sp.Matrix([[0,1],[0,0]]),sp.Matrix([[-1,0],[0,1]]),sp.Matrix([[0,0],[-2,0]])]
p,q,r,t=sp.symbols('p q r t'); B=sp.Matrix([[p,q],[r,t]])
eqs=[]
for a in range(3):
 for b in range(3):
  K=sp.zeros(2)
  for z1 in range(3):
   for z2 in range(3): K+=tab[a][b][z1][z2]*A[z1]*B*A[z2]
  for e in K:
   if e!=0: eqs.append((a,b,sp.expand(e)))
for e in eqs: print(e)
print(sp.solve([e[2] for e in eqs],[p,q,r,t]))
# N=3: tr(K_ab * A_c)=0
eq3=[]
for a in range(3):
 for b in range(3):
  K=sp.zeros(2)
  for z1 in range(3):
   for z2 in range(3): K+=tab[a][b][z1][z2]*A[z1]*B*A[z2]
  for c in range(3): eq3.append(sp.expand((K*A[c]).trace()))
print(sp.solve(eq3,[p,q,r,t]))
