# 26c: the objects of Theorems 2.4, 2.5 (main.tex Section 2), mpmath, written new.
import math, cmath
import mpmath as mp

def shape(a):
    """W (Im W > 0), W1 = -1 - W, w0 = Log W, w1 = Log W1, Vol(z)"""
    z = mp.exp(2j * mp.pi * a)
    r = mp.sqrt(1 + 4 / z)
    Wa, Wb = (-1 + r) / 2, (-1 - r) / 2
    W = Wa if mp.im(Wa) > 0 else Wb
    W1 = -1 - W
    xi = -W
    D = mp.im(mp.polylog(2, xi)) + mp.arg(1 - xi) * mp.log(abs(xi))
    return W, W1, mp.log(W), mp.log(W1), abs(D)

def Vk(w, a, k): return -w * w / 2 - 2j * mp.pi * (a + k) * w + mp.polylog(2, -mp.exp(w))

def Pi_val(a, X):
    t = -2j * mp.pi / X
    W, W1, w0, w1, vol = shape(a)
    return (1 + W) * mp.exp(w0 / 2) * mp.sqrt(mp.pi / (t * (1 + 2 * W))) * mp.exp((Vk(w0, a, -1) + mp.pi**2 / 12) / t)

def P_val(X):
    x = mp.mpf(1) / X; t = -2j * mp.pi * x
    return mp.exp(mp.pi**2 / (12 * t) + t / 6) / (mp.sqrt(2) * mp.sqrt(x))

def F_root(a, X):
    """sum_{n < X/2} z^n q0^{n(n+1)/2} (-q0; q0)_n, q0 = e^{2 pi i/X}"""
    with mp.workdps(40 + X // 3):
        z = mp.exp(2j * mp.pi * mp.mpf(a)); q0 = mp.exp(2j * mp.pi / X)
        s = mp.mpc(0); pc = mp.mpc(1)
        for n in range(X // 2):
            s += z**n * q0**(n * (n + 1) // 2) * pc
            pc *= 1 + q0**(n + 1)
        return +s
