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

# Closed form (Vaaler 1985 minorant of the sawtooth, degree N-1):
#   cos coeff a_j = -2 pi (N-j)/N^2,  sin coeff b_j = -2 J(j/N)/j,  J(u) = pi u (1-u) cot(pi u) + u.
J = lambda u: np.pi*u*(1-u)/np.tan(np.pi*u) + u
print("closed form vs interpolant / min(x - V_N) on [0,2pi):")
for N in range(2, 16):
    cos_c = [-2*np.pi*(N-j)/N**2 for j in range(1, N)]
    sin_c = [-2*J(j/N)/j for j in range(1, N)]
    err = None
    if N <= 12:
        c = interp(N)
        err = max(abs(np.array(cos_c)-c[1:N]).max(), abs(np.array(sin_c)-c[N:]).max())
    x = np.linspace(0, 2*np.pi, 2000001)[:-1]
    f = np.pi*(N-1)/N + sum(cos_c[j-1]*np.cos(j*x) + sin_c[j-1]*np.sin(j*x) for j in range(1, N))
    print(N, "coef err", err, "min(x-V)", (x-f).min())
