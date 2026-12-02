"""Priority 1 (e): v59 Theorem 40 (the kernel integrals of the sign twist below the axis in closed form) and Lemma P13 (the
Mordell integral mu(1/2; tau) through McIntosh's second-order functions), with my own series and integrals.
N to compare with: round 4's quadrature (h_block.NM, through stress6b) and my Theorems 37, 38 (stress6b sign.NM37).
mu(1/2; tau) = int_0^inf e^{-pi i tau s^2}/cosh(pi s) ds by quadrature on a rotated ray.
Notation of v59: Im tau < 0, R = e^{-pi i tau}, P = e^{pi i/tau}, R^a = e^{-pi i a tau}, P^a = e^{pi i a/tau}, c = e^{pi i/4} tau^{-1/2},
nu b = i R^{-1/24} P^{1/24}."""
import os
import sys
import time
HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, os.path.join(HERE, "..", "stress6b"))
from core import *            # noqa: F401,F403  (mp, I, PI, NM, poch, mu2, A2, ctau, mnorm, ...)
import sign                   # noqa: E402

T0 = time.time()


def el():
    return "[%d s]" % (time.time() - T0)


def Rp(tau, a):
    return mp.exp(-PI * I * a * tau)


def Pp(tau, a):
    return mp.exp(PI * I * a / tau)


def pz(t, n):
    """(t^2; t^2)_n"""
    return poch(t * t, t * t, n)


def frakN(t, v):
    s, j, den = mp.mpc(0), 0, mp.mpc(1)
    while True:
        term = (-1) ** j * t ** (2 * j * j) * v ** j / den
        s += term
        if j > 6 and abs(term) < tol():
            return s
        j += 1
        den *= 1 - t ** (2 * j)


def wsum(t, e_of_j, g):
    """sum_j (-1)^j t^{e(j)} g(j)/(t^2;t^2)_j, g(j) may grow like |t|^{-j^2}: stop on the term size"""
    s, j, den = mp.mpc(0), 0, mp.mpc(1)
    while True:
        term = (-1) ** j * t ** e_of_j(j) * g(j) / den
        s += term
        if j > 8 and abs(term) < tol():
            return s
        j += 1
        den *= 1 - t ** (2 * j)


def psi_j(t, j):
    return sum((-1) ** n * t ** (-n * (n + 1)) for n in range(0, j + 1)) if j >= 0 else mp.mpc(0)


def theta_j(t, j):
    return sum(t ** (-n * n) for n in range(-j, j + 1))


def S_op(t, g):
    """S[g] = sum_k (-1)^k t^{2k^2+3k+1} g_k / ((t^2;t^2)_k (1 + t^{2k+1}))"""
    s, k, den = mp.mpc(0), 0, mp.mpc(1)
    while True:
        term = (-1) ** k * t ** (2 * k * k + 3 * k + 1) * g(k) / (den * (1 + t ** (2 * k + 1)))
        s += term
        if k > 8 and abs(term) < tol():
            return s
        k += 1
        den *= 1 - t ** (2 * k)


def mordell_half(tau):
    """mu(1/2; tau) = int_0^inf e^{-pi i tau s^2}/cosh(pi s) ds, Im tau < 0, on the ray s = r e^{-i phi}, phi = (arg tau + pi/2)/2"""
    phi = (mp.arg(tau) + PI / 2) / 2
    u = mp.exp(-I * phi)
    f = lambda r: mp.exp(-PI * I * tau * (u * r) ** 2) / mp.cosh(PI * u * r) * u
    # scale: the Gaussian width
    sc = 1 / mp.sqrt(abs(tau))
    return mp.quad(f, [0, sc, 4 * sc, 12 * sc, 40 * sc, mp.inf])


def B2(q):
    """McIntosh B(q) = sum q^{n(n+1)} (-q^2;q^2)_n / (q;q^2)_{n+1}^2"""
    s, n = mp.mpc(0), 0
    while True:
        term = q ** (n * (n + 1)) * poch(-q * q, q * q, n) / poch(q, q * q, n + 1) ** 2
        s += term
        if n > 6 and abs(term) < tol():
            return s
        n += 1


def H0(tau):
    """1/8 R^{-1/4} [mu(R^2) - 4 A(-R^2) - 4 R B_o(R)], B(x) = B_e(x^2) + x B_o(x^2) -> B_o(R) = (B(R^{1/2}) - B(-R^{1/2}))/(2 R^{1/2})"""
    R = Rp(tau, 1)
    h = Rp(tau, mp.mpf(1) / 2)
    Bo = (B2(h) - B2(-h)) / (2 * h)
    return Rp(tau, -mp.mpf(1) / 4) * (mu2(R * R) - 4 * A2(-R * R) - 4 * R * Bo) / 8


def thm40(tau):
    R, P = Rp(tau, 1), Pp(tau, 1)
    c = ctau(tau)
    nub = I * Rp(tau, -mp.mpf(1) / 24) * Pp(tau, mp.mpf(1) / 24)
    nvec = mp.matrix([frakN(R, R), -R ** 2 * frakN(R, R ** 3)])
    q0 = mp.matrix([-wsum(R, lambda j: 2 * j * j + j, lambda j: psi_j(R, j - 1)),
                    R ** 2 * wsum(R, lambda j: 2 * j * j + 3 * j, lambda j: psi_j(R, j))])
    q1 = mp.matrix([wsum(R, lambda j: 2 * j * j + j, lambda j: theta_j(R, j) - 1),
                    -R ** 2 * wsum(R, lambda j: 2 * j * j + 3 * j, lambda j: theta_j(R, j + 1) - 1)]) / 2
    P2 = poch(P * P, P * P)
    SP1 = S_op(P, lambda k: 1)
    SPth = S_op(P, lambda k: theta_j(P, k))
    CP = -I * Pp(tau, -mp.mpf(1) / 4) * SP1 / P2
    muh = mordell_half(tau)
    mP = poch(-P, P * P)
    Lam = -I * Rp(tau, mp.mpf(1) / 4) * muh / mP + Rp(tau, mp.mpf(1) / 4) * Pp(tau, -mp.mpf(1) / 4) * (SP1 - c * SPth) / (2 * P2)
    N = nub * (Lam * nvec - I * q0 / mP + I * Rp(tau, mp.mpf(1) / 4) * CP * q1)
    return N, muh


def main(which):
    mp.mp.dps = int(sys.argv[2]) if len(sys.argv) > 2 else 24
    print("Theorem 40 (v59) against N of the sign twist from (i) round 4's quadrature and (ii) my Theorems 37, 38; Lemma P13 against")
    print("mu(1/2; tau) by quadrature; %d digits. Columns: |R|, |P|; |N40 - N|/|N| for (i) and (ii); |mu - H0(tau) + i c H0(-1/tau)|/|mu|" % mp.mp.dps)
    pts = {"a": [0.3 - 0.6j, -0.2 - 0.5j, 0.7 - 0.9j, 1.7 - 0.4j, -1.6 - 0.5j, -3.2 - 0.8j, 2.5 - 0.3j],
           "b": [0.5 - 0.05j, -0.5 - 0.1j, 1.5 - 0.06j, -2 - 0.15j],
           "c": [12 - 0.5j, -12 - 0.4j, 15 - 0.3j, -20 - 0.5j, 8 - 1j, 11 - 0.15j]}[which]
    for tau in pts:
        tau = mp.mpc(tau)
        t0 = time.time()
        N40, muh = thm40(tau)
        out = []
        for name, f in (("quad", NM), ("thm37/38", sign.NM37)):
            if name == "quad" and abs(tau) > 5:
                out.append("quad: (skipped, |tau| > 5)")
                continue
            try:
                Nref, _ = f(tau)
                out.append("%s: %s" % (name, mp.nstr(mnorm(N40 - Nref) / mnorm(Nref), 3)))
            except Exception as ex:
                out.append("%s: %s" % (name, str(ex)[:40]))
        c = ctau(tau)
        p13 = muh - H0(tau) + I * c * H0(-1 / tau)
        R, P = Rp(tau, 1), Pp(tau, 1)
        print("   tau = %-14s |R| %.3f |P| %.3f: Theorem 40: %s; Lemma P13: %s (|mu| %.2e) [%.0f s]" %
              (mp.nstr(tau, 4), float(abs(R)), float(abs(P)), ", ".join(out), mp.nstr(abs(p13) / abs(muh), 3), float(abs(muh)), time.time() - t0))
        sys.stdout.flush()


if __name__ == "__main__":
    main(sys.argv[1])
