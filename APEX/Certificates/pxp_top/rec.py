import sympy as sp
s=sp.symbols('s'); a=s/2
Dn=sp.cosh(a)*sp.cos(a)-sp.sinh(a)*sp.sin(a); Nn=4*a*sp.sinh(a)*sp.cos(a)
N=14
dser=sp.series(Dn,s,0,2*N+2).removeO(); nser=sp.series(Nn,s,0,2*N+2).removeO()
d=[sp.factorial(2*n)*dser.coeff(s,2*n) for n in range(N+1)]
e=[sp.factorial(2*n)*nser.coeff(s,2*n) for n in range(N+1)]
print("odd coeffs zero:",all(dser.coeff(s,2*n+1)==0 and nser.coeff(s,2*n+1)==0 for n in range(N)))
print("d:",d); print("e:",e)
c=[0]
for m in range(1,N+1):
    c.append(e[m]-sum(sp.binomial(2*m,2*j)*d[m-j]*c[j] for j in range(1,m)))
print(c[1:])
