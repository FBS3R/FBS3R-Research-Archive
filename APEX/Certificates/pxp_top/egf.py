import sympy as sp
s=sp.symbols('s'); a=s/2
F=4*a*sp.sinh(a)*sp.cos(a)/(sp.cosh(a)*sp.cos(a)-sp.sinh(a)*sp.sin(a))
N=13
ser=sp.series(F,s,0,2*N+1).removeO()
c=[2,4,36,568,14560,546492,28289184,1930982576,168054225408,18162775533620,2386566000479232,374681088289208424]
out=[sp.factorial(2*m)*ser.coeff(s,2*m) for m in range(1,N+1)]
print(out)
print([o==ci for o,ci in zip(out,c)])
r=sp.nsolve(sp.tan(s)*sp.tanh(s)-1,s,0.9); print("a=",r," lambda=1/(4a^2)=",1/(4*r**2))
