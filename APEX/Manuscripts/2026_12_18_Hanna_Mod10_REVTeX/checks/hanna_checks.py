"""Numerical checks for the paper (not part of the proof).
Computes A185071 via the Hurwitz ODE f g' = s g and A227051 via the Hurwitz inverse,
checks the mod-10 statements, and prints least periods/preperiods of A185071 mod m.
Usage: python3 hanna_checks.py [N]   (N = number of e.g.f. coefficients, default 400)"""
import sys
from math import comb
N = int(sys.argv[1]) if len(sys.argv) > 1 else 400

def fco(j):
    if j % 2: return 0
    k = j // 4
    return (-4) ** k if j % 4 == 0 else -2 * (-4) ** k

def fB(j):
    if j % 4 == 0: return 1
    if j % 4 == 2: return -1 - 2 * (-4) ** (j // 4)
    return 0

f = [fco(j) for j in range(N + 2)]
s = [-f[j + 1] // 2 for j in range(N + 1)]
g = [1] + [0] * (N + 1)
for n in range(N):
    g[n + 1] = sum(comb(n, k) * s[k] * g[n - k] for k in range(n + 1)) \
        - sum(comb(n, k) * f[k] * g[n + 1 - k] for k in range(1, n + 1))
a = [g[2 * n] for n in range(N // 2)]
gb = [1]
for n in range(N):
    gb.append(-sum(comb(n + 1, k + 1) * fB(k + 1) * gb[n - k] for k in range(n + 1)))
b = [gb[2 * n] for n in range(N // 2)]
assert a[:8] == [1, 1, 11, 311, 17401, 1605121, 221150291, 42544269431]
assert b[:6] == [1, 3, 53, 2333, 191673, 25307913]
assert all(x % 10 == 1 for x in a) and all(x % 10 == 3 for x in b[1:])
print(f"A185071 == 1 mod 10 and A227051 == 3 mod 10 checked for n < {N // 2}")

def perpre(r):
    L = len(r)
    for pre in range(40):
        for P in range(1, (L - pre) // 3):
            if all(r[i] == r[i + P] for i in range(pre, L - P)):
                return pre, P
    return None

for m in [2, 4, 8, 16, 32, 64, 128, 3, 9, 27, 5, 25, 125, 7, 49, 11, 13, 17, 19, 29, 37, 41, 53, 61]:
    print(m, "(preperiod, least period) =", perpre([x % m for x in a]))
