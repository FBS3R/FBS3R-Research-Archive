# Hermite trigonometric interpolant f of degree N-1 with f(2pi k/N)=2pi k/N, f'(2pi k/N)=1 (k>=1).
# Checks numerically that f(x) <= x on [0,4pi] and max f < 2pi (so f(x) <= x for all x >= 0),
# i.e. f is a dual certificate for tau*<E> >= pi(N-1)/N (APEX-QI-8 conjecture). Numerics only.
import numpy as np
def interp(N):
    xs=[2*np.pi*k/N for k in range(N)]
    # unknowns c0, a1..a_{N-1}, b1..b_{N-1}
    rows=[];rhs=[]
    for k,x in enumerate(xs):
        rows.append([1]+[np.cos(j*x) for j in range(1,N)]+[np.sin(j*x) for j in range(1,N)]); rhs.append(x)
    for k,x in enumerate(xs[1:]):
        rows.append([0]+[-j*np.sin(j*x) for j in range(1,N)]+[j*np.cos(j*x) for j in range(1,N)]); rhs.append(1)
    c=np.linalg.solve(np.array(rows),np.array(rhs))
    return c
for N in range(2,13):
    c=interp(N)
    f=lambda x: c[0]+sum(c[j]*np.cos(j*x)+c[N-1+j]*np.sin(j*x) for j in range(1,N))
    x=np.linspace(0,4*np.pi,400001)
    g=x-f(x)
    print(N, round(c[0],6), round(np.pi*(N-1)/N,6), "min(x-f)=",g.min(), "argmin",x[g.argmin()], "maxf", f(x).max())
