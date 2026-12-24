# 26a: the Bessel series M_J(n), W_J(n) of v210-v212 and the arc integrals M*(n), W*(n) from exact coefficients.
#   B_j(A, n) = (A/n)^{(j+1)/2} I_{j+1}(2 sqrt(A n)),   A0 = pi^2/20,  A1 = i V/2,  V = Cl_2(pi/3)
#   M_J(n) = (2/sqrt5)^{1/2} sum_{j<J} a_j B_j(A0, n),   W_J(n) = Re[(1+i)(2/sqrt3)^{1/2} sum_{j<J} b_j B_j(A1, n)]
#   M*(n) = (1/2 pi i) int_{t(1-i lam)}^{t(1+i lam)} g_1(tau) e^{n tau} d tau = sum_k OE(k) e^{(n-k)t} sin((n-k) lam t)/(pi (n-k)),
#   W*(n) = Re[(1+i) J(n)], J(n) the same with the coefficients R_k + i I_k of g_i;  t = t_n = (V/(4n))^{1/2}, lam = sqrt 15.
import math, pickle
import mpmath as mp

def consts():
    V = mp.clsin(2, mp.pi / 3)
    return V, mp.pi**2 / 20, 1j * V / 2

def load_coeffs():
    out = {}
    for pt in ('a', 'b'):
        d = pickle.load(open("coeffs_%s.pkl" % pt, "rb"))
        out[pt] = d
    return out

def coeff_values(C, pt, J):
    r, s = C[pt]['r'], C[pt]['s']
    root = mp.sqrt(5) if pt == 'a' else 1j * mp.sqrt(3)
    return [mp.mpf(int(r[j].p)) / int(r[j].q) + mp.mpf(int(s[j].p)) / int(s[j].q) * root for j in range(J)]

def Bj_list(A, n, J):
    z = mp.sqrt(A * n)
    return [(z / n)**(j + 1) * mp.besseli(j + 1, 2 * z) for j in range(J)]

def M_series(avals, n, J):
    V, A0, A1 = consts()
    B = Bj_list(A0, n, J)
    return mp.sqrt(2 / mp.sqrt(5)) * mp.fsum(avals[j] * B[j] for j in range(J))

def W_series(bvals, n, J):
    V, A0, A1 = consts()
    B = Bj_list(mp.mpc(A1), n, J)
    return mp.re((1 + 1j) * mp.sqrt(2 / mp.sqrt(3)) * mp.fsum(bvals[j] * B[j] for j in range(J)))

def arc(coef, n, kmax=None):
    """(1/2 pi i) int over the segment of sum_k coef_k e^{-k tau} e^{n tau}; coef a list of ints or (re, im) pairs"""
    V, A0, A1 = consts()
    t = mp.sqrt(V / (4 * n)); lam = mp.sqrt(15)
    kmax = kmax or len(coef)
    s = mp.mpc(0)
    eu = mp.exp(t); rot = mp.expjpi(lam * t / mp.pi)          # e^{i lam t}
    # term(k) = coef_k * Im(e^{(n-k)(t + i lam t)}) / (pi (n-k))
    base = mp.exp((n - 0) * t) * mp.expjpi((n - 0) * lam * t / mp.pi)   # e^{(n-k)(t+i lam t)} at k = 0
    step = 1 / (eu * rot)
    cur = base
    for k in range(kmax):
        if k == n:
            val = lam * t / mp.pi
        else:
            val = mp.im(cur) / (mp.pi * (n - k))
        c = coef[k]
        if isinstance(c, tuple):
            s += mp.mpc(c[0], c[1]) * val          # (exact ints; a Python complex here would round them to doubles)
        else:
            s += c * val
        cur *= step
    return s
