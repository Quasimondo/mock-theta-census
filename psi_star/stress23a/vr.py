"""Round 23a core (own code): the exact left side and the prediction Pi(a, X) at q = e^{2 pi i/X}.

Y(a, X) = F(z; zeta) for even X (a finite sum: (-zeta; zeta)_n = 0 for n >= X/2 + 1... the factor 1 + zeta^{X/2} = 0),
          S_X(z) = sum_{n<X} z^n zeta^{n(n+1)/2} (-zeta; zeta)_n for odd X;  z = e^{2 pi i a}, zeta = e^{2 pi i/X}.
Pi = (1 + W) W^{1/2} (pi/(t(1 + 2W)))^{1/2} e^{(V(w0) + pi^2/12)/t},  t = -2 pi i/X,
W the root of W^2 + W = 1/z with Im W > 0, w0 = Log W (principal), W^{1/2} = e^{w0/2}, principal square root,
V(w) = -w^2/2 - 2 pi i (a - 1) w + Li2(-e^w) with the principal Li2 (mpmath polylog). (zfamily-theorems-v1 §0.1.)
Vol = -Im V(w0); kappa = X Vol/(2 pi); W1 = -1 - W.
"""
import mpmath as mp
from mpmath import mpf, mpc

I = mpc(0, 1); PI = mp.pi
PHI = (1 + mp.sqrt(5)) / 2


def Y(a, X, dps=None):
    a = mpf(a)
    with mp.workdps(dps or (40 + X // 10)):
        z = mp.exp(2 * PI * I * a); zeta = mp.exp(2 * PI * I / X)
        s = mpc(0); poch = mpc(1); zp = mpc(1); qp = mpc(1)   # qp = zeta^{n(n+1)/2}
        N = X if X % 2 else X // 2 + 1
        for n in range(N):
            if n:
                poch *= 1 + zeta ** n
                zp *= z
                qp *= zeta ** n
            s += zp * qp * poch
        return +s


def saddle(a):
    a = mpf(a)
    z = mp.exp(2 * PI * I * a)
    r = mp.sqrt(1 + 4 / z)
    W = (-1 + r) / 2
    if mp.im(W) <= 0:
        W = (-1 - r) / 2
    return z, W


def V(a, w):
    return -w * w / 2 - 2 * PI * I * (mpf(a) - 1) * w + mp.polylog(2, -mp.exp(w))


def Pi(a, X):
    z, W = saddle(a)
    t = -2 * PI * I / X
    w0 = mp.log(W)
    return (1 + W) * mp.exp(w0 / 2) * mp.sqrt(PI / (t * (1 + 2 * W))) * mp.exp((V(a, w0) + PI ** 2 / 12) / t)


def Vol(a):
    z, W = saddle(a)
    return -mp.im(V(a, mp.log(W)))


def bound_terms(a, X):
    z, W = saddle(a)
    k = X * Vol(a) / (2 * PI)
    return 1 / mpf(X), abs(W) * mp.exp(-2 * k), mp.exp(-k) / mp.sqrt(X), k


def trivial(a, X):
    z = mp.exp(2 * PI * I * mpf(a))
    return 1 / (1 - 2 * z) if X % 2 == 0 else (1 - 2 * z ** X) / (1 - 2 * z)
