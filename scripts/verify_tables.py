#!/usr/bin/env python3
"""Checks of the numbers printed in the paper. Standard library + mpmath.

1. Table 1 (exact counts, logarithms, residuals).
2. Table 3 (exact factorisation at n = 13, 15), in rational arithmetic.
3. The ledger, Proposition 2.2: (N)_m * a_I * P_I(d*) * E_G[col] against the main
   formula, using the three asymptotic inputs without any Stirling expansion.
4. Exact rational checks of c_2 and numerical checks of the derivatives of f and g
   and the endpoint limit of g after subtracting log(1-Q).
These are finite and numerical checks. They do not verify asymptotic statements.
"""
from fractions import Fraction as Fr
from mpmath import mp, mpf, log, pi, loggamma, exp, sqrt
mp.dps = 60

S = {7: 30, 9: 840, 13: 1197504000, 15: 60281712691200,
     19: 1348410350618155344199680000,
     21: 755952181048907354964715609522176000}
c = mpf(1)/12 + log(2)/2
C0 = mpf(19)/72 + log(mpf(3)/2)/2
print("c  =", mp.nstr(c, 12), " C0 =", mp.nstr(C0, 12))
for n, s in S.items():
    Ln = mpf(n*(n-1))/6*(log(n)-2)
    r = log(s)-Ln-c*n
    print(n, s, *(mp.nstr(x, 9) for x in (log(s), Ln+c*n, r, exp(r-C0))))

# --- Table 3
T = {13: dict(N=10, I=11, inj=720, a=339696000, pin=750960, colsum=1512000,
              G=171430, C=291900),
     15: dict(N=12, I=17, inj=1320, a=38034283795200, pin=17675703360,
              colsum=42155043840, G=91379295, C=208047420)}
for n, t in T.items():
    good = Fr(n-3, n-2)
    P = Fr(t['pin'], t['a'])
    Ep = Fr(t['colsum'], t['pin'])
    Eg = Fr(t['C'], t['G'])
    total = t['inj']*t['a']*P*Ep/good
    assert total == S[n], (n, total)
    print("n=%d P=%s E_I=%s E_G=%s R=%s=%.6f product/pattern=%d"
          % (n, P, Ep, Eg, Ep/Eg, float(Ep/Eg), total))

# --- ledger
def lf(x):
    return loggamma(mpf(x)+1)
def f(Q):
    return (Q-log(1+Q))/2 - Q**2/12
def g(Q):
    return (Q**4/4+5*Q**3/6-9*Q**2/2+15*Q/2+mpf(27)/2*(1/(1+Q)-1)
            - 2*(1/(1+Q)**3-1))/6 + log(1-Q**2)
def ldf(s):                       # log (s-1)!!, s even
    return lf(s) - (s//2)*log(2) - lf(s//2)
def ledger(N, H):
    n, m, L = N+H, H*(H-1)//2, N-H+1
    D = H*L
    assert L % 2 == 0 and n % 6 in (1, 3) and (N*(N-1)-D) % 6 == 0
    I = (N*(N-1)-D)//6
    B = mpf(N*(N-1))/6
    Q = mpf(I)/B
    a = (I*log(mpf(N)*(N-1)*(N-2)/6) - lf(I)
         + 3*(lf(B)-lf(B-I)-I*log(B)) + (N+1)*f(Q)+g(Q))
    P0 = (N-1)*log(2)+lf(D)-D*log(N)-(N-m)*lf(H)-m*lf(H-2)
    col = ((N-m)*lf(H)+m*lf(H-2)+H*ldf(L)-ldf(D)+mpf(H-1)/4)
    U = lf(N)-lf(N-m)+a+P0+mpf(H+1)/4+col
    return U-(mpf(n*(n-1))/6*(log(n)-2)+c*n+C0)
for N0, H, d in ((10**20, 10, 130), (10**30, 1000, 200), (10**60, 10**4, 280)):
    mp.dps = d
    c = mpf(1)/12 + log(2)/2
    C0 = mpf(19)/72 + log(mpf(3)/2)/2
    N = N0
    while (N+H) % 6 not in (1, 3):
        N += 1
    print("N~%s H=%d  log U_H - log(formula) = %s   H^3/N=%s"
          % (mp.nstr(mpf(N), 3), H, mp.nstr(ledger(N, H), 5), mp.nstr(mpf(H)**3/N, 3)))

# --- c1, c2 and their primitives
mp.dps = 60
def c1(q): return q*(2-q)/(1+q)
def c2(q): return -q*(2*q**7+11*q**6+q**5-33*q**4+17*q**3+94*q**2+64*q+36)/(2*(1-q)*(1+q)**4)
def c2pf(q): return (q**3+Fr(5,2)*q**2-9*q+Fr(15,2)+6/(1+q)-Fr(27,2)/(1+q)**2+6/(1+q)**4-6/(1-q))
for i in range(1, 40):
    q = Fr(i, 41)
    assert c2(q) == c2pf(q)
    x = mpf(i)/41
    assert abs(6*mp.diff(f, x)-c1(x)) < mpf(10)**-20 and abs(6*mp.diff(g, x)-c2(x)) < mpf(10)**-20
e = mpf(10)**-25
print("g(1-e)-log e - (log 2 - 11/72) =", mp.nstr(g(1-e)-log(e)-log(2)+mpf(11)/72, 3))
print("ALL CHECKS PASSED")
