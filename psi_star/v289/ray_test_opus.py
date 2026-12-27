"""v289 Lemma P411 (1): which ray continues H_W2 across arg z = pi/2?  (Claude Opus 5.5, check of v289)
Computes I_theta(z) = (2 sqrt2 z/pi) int_{Gamma_theta} [r_{-z}(w), u(w)] for theta = pi/2, pi/3, 2pi/3 and
compares with the left side f(-1/2z) + sqrt2 z f(-z) of the Fricke identity, which is holomorphic in z in H."""
import mpmath as mp
src = open('check_v289_opus.py').read().split('# ---------------- Lemma P410 (2), (3)')[0]
exec(src)
mp.mp.dps = 20
Tl = list(T.items())

def series_uderiv(w):           # u, u_tau, u_taubar at w (Im w moderate), from the K0 series
    x, y = mp.re(w), mp.im(w)
    u = ux = uy = mp.mpc(0)
    for n, c in Tl:
        al = mp.pi * abs(n) / 12
        if al * y > 60: continue
        e = mp.exp(1j * mp.pi * n * x / 12)
        k0 = mp.besselk(0, al * y); k1 = mp.besselk(1, al * y)
        u += c * mp.sqrt(y) * k0 * e
        ux += c * mp.sqrt(y) * k0 * (1j * mp.pi * n / 12) * e
        uy += c * e * (k0 / (2 * mp.sqrt(y)) - al * mp.sqrt(y) * k1)
    return u, (ux - 1j * uy) / 2, (ux + 1j * uy) / 2

def uderiv(w):
    if mp.im(w) >= 0.45:
        return series_uderiv(w)
    W = -1 / (2 * w)               # u(w) = conj u(W w);  u_wbar(w) = conj(u_tau(W w) W'(w)), W' = 1/(2w^2)
    u, ut, utb = series_uderiv(W)
    Wp = 1 / (2 * w * w)
    return mp.conj(u), mp.conj(utb * Wp), mp.conj(ut * Wp)

def sq_cut(x, d):                 # sqrt with its cut along the ray d*R_+
    return mp.sqrt(-d) * mp.sqrt(x / (-d))

def r_and_rw(w, z):              # r_{-z}(w) with the text's cuts (vertical rays below the singular points), and d/dw
    a = w + z; b = mp.conj(w) + z
    # (w - z')^(-1/2), z' = -z: singular at w = -z, cut downward: w + z in -iR_+
    # (wbar - z')^(-1/2): singular at w = -zbar, cut downward in w: wbar + z in +iR_+
    r = mp.sqrt(mp.im(w)) / (sq_cut(a, -1j) * sq_cut(b, 1j))
    ref_w = -mp.conj(z) + 10j
    ref = mp.sqrt(mp.im(ref_w)) / (sq_cut(ref_w + z, -1j) * sq_cut(mp.conj(ref_w) + z, 1j))
    sgn = 1 if mp.re(ref) > 0 else -1
    r *= sgn
    rw = r * (1 / (4j * mp.im(w)) - 1 / (2 * a))
    return r, rw

def I_theta(z, th):
    d = mp.exp(1j * th)
    def g(s):
        w = s * d
        r, rw = r_and_rw(w, z)
        u, ut, utb = uderiv(w)
        return rw * u * d + r * utb * mp.conj(d)
    return 2 * mp.sqrt(2) * z / mp.pi * mp.quad(g, [0, 0.2, 0.5, 1, 2, 5, mp.inf])

for z in (mp.mpc(1.0, 0.5), mp.mpc(0.3, 1.2), mp.mpc(0, 1.5)):
    lhs = f(-1 / (2 * z)) + mp.sqrt(2) * z * f(-z)
    out = [f"arg z = {float(mp.arg(z)*180/mp.pi):.1f} deg"]
    for th, nm in ((mp.pi / 2, "pi/2"), (mp.pi / 3, "pi/3"), (2 * mp.pi / 3, "2pi/3")):
        if nm == "pi/2" and mp.re(z) == 0: continue
        out.append(f"|I_{nm} - lhs| = {mp.nstr(abs(I_theta(z, th) - lhs), 3)}")
    print("; ".join(out), flush=True)
