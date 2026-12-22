"""Exploration for docs/addendum-v264.md (Claude Fable 5.2, 22 Dec 2026): F(z; e^{2 pi i x}) for x -> 0 at an angle,
x = |x| e^{i eps}, 0 < eps < 90 degrees, z = e^{2 pi i a}.

By Theorem Z (v18) with the dual series replaced by 1 (its nome p = e^{-pi i/x} is exponentially small at an angle):
    F  ~  T_grow + T_dec + 1/(1 - 2z),
    T_grow = (1+W0) W0^{1/2} (pi/(t(1+2W0)))^{1/2} exp((V_{a-1}(w0) + pi^2/12)/t),        w0 = Log W0, Im W0 > 0   (v22 Theorem 13)
    T_dec  = i P e^{-pi i a} e^{4 pi^2 (a-1)/t} (2 pi b)^{-1} (2 pi t (1+W1)/(1+2W1))^{1/2} exp(V_a(w1)/t), w1 = Log W1, Im W1 < 0  (v26 Theorem 7')
A second candidate, found with this script: the same saddle of I(a/b) WITHOUT the factor e^{4 pi^2 (a-1)/t} = p T,
    T_ker  = i P e^{-pi i a} (2 pi b)^{-1} (2 pi t (1+W1)/(1+2W1))^{1/2} exp(V_a(w1)/t),
which is what the kernel integral J contains when J = (J - I) + I and J - I is the endpoint term (v262).
res2 is res with T_ker in place of T_dec.
with V_alpha(w) = -w^2/2 - 2 pi i alpha w + Li_2(-e^w), t = -2 pi i x, b = x^{1/2}.
The script computes F from its series at high precision and prints, for each (a, eps):
    rate = 2 pi |x| log|F|,   the predicted rates r_g, r_d of the two saddle terms (0 for the trivial value),
    res  = |F - T_grow - T_dec - 1/(1-2z)| / (|t| (|T_grow| + |T_dec| + 1)).
res of order 1 or below means the three-term form holds there with these two saddles.
Run: python3 angle_map.py [N]      (|x| = 1/N, default 60; about 1 minute)
"""
import sys, mpmath as mp
N = int(sys.argv[1]) if len(sys.argv) > 1 else 60
def F_series(a, x):
    q = mp.expjpi(2*x); z = mp.expjpi(2*a); s = mp.mpc(0); term = mp.mpc(1); poch = mp.mpc(1); n = 0; qn = mp.mpc(1); zq = mp.mpc(1)
    big = mp.mpf(0)
    while True:
        tn = zq*poch; s += tn; big = max(big, abs(tn))
        n += 1; qn *= q; poch *= 1 + qn; zq *= z*qn
        if n > 50 and abs(zq*poch) < mp.mpf(10)**(-mp.mp.dps + 8)*max(abs(s), 1) and abs(qn) < 0.5: break
        if n > 200000: raise RuntimeError("no convergence")
    return s, big
def roots(a):
    c = mp.expjpi(-2*a); d = mp.sqrt(1 + 4*c); W1 = (-1 + d)/2; W2 = (-1 - d)/2
    return (W1, W2) if W1.imag > 0 else (W2, W1)
def V(w, alpha): return -w*w/2 - 2j*mp.pi*alpha*w + mp.polylog(2, -mp.exp(w))
def terms(a, x):
    t = -2j*mp.pi*x; b = mp.sqrt(x); P = mp.exp(mp.pi**2/(12*t) + t/6)/(mp.sqrt(2)*b)
    W0, W1 = roots(a); w0 = mp.log(W0); w1 = mp.log(W1)
    eg = (V(w0, a - 1) + mp.pi**2/12)/t
    Tg = (1 + W0)*mp.exp(w0/2)*mp.sqrt(mp.pi/(t*(1 + 2*W0)))*mp.exp(eg)
    ed = mp.pi**2/(12*t) + t/6 + 4*mp.pi**2*(a - 1)/t + V(w1, a)/t
    Td = 1j*mp.exp(-1j*mp.pi*a)/(mp.sqrt(2)*b)/(2*mp.pi*b)*mp.sqrt(2*mp.pi*t*(1 + W1)/(1 + 2*W1))*mp.exp(ed)
    ek = mp.pi**2/(12*t) + t/6 + V(w1, a)/t
    Tk = 1j*mp.exp(-1j*mp.pi*a)/(mp.sqrt(2)*b)/(2*mp.pi*b)*mp.sqrt(2*mp.pi*t*(1 + W1)/(1 + 2*W1))*mp.exp(ek)
    return Tg, Td, eg.real, ed.real, t, Tk, ek.real
print("|x| = 1/%d.  columns: a | eps | rate(F) | r_g | r_d | r_k | res | res2 | largest of T_grow, T_ker, 1/(1-2z)" % N)
for a in (0.03, 0.05, 0.08, 0.1, 0.12, 0.15, 0.2, 0.35, 0.5, 0.65, 0.8, 0.9, 0.95):
    for deg in (5, 15, 30, 45, 60, 75, 85):
        eps = mp.radians(deg); mp.mp.dps = 40 + int(0.07*N/mp.sin(eps))
        x = mp.mpf(1)/N*mp.expj(eps)
        Fv, big = F_series(a, x); Tg, Td, rg, rd, t, Tk, rk = terms(a, x); c0 = 1/(1 - 2*mp.expjpi(2*a))
        sc = 2*mp.pi/N
        res = abs(Fv - Tg - Td - c0)/(abs(t)*(abs(Tg) + abs(Td) + 1))
        res2 = abs(Fv - Tg - Tk - c0)/(abs(t)*(abs(Tg) + abs(Tk) + 1))
        lead = max((abs(Tg), "grow"), (abs(Tk), "kernel saddle"), (abs(c0), "trivial"))[1]
        print("  %.2f  %2d  %+8.4f  %+8.4f  %+8.4f  %+8.4f  %9.2e  %9.2e  %s" % (a, deg, float(sc*mp.log(abs(Fv))), float(sc*rg), float(sc*rd), float(sc*rk), float(res), float(res2), lead), flush=True)
