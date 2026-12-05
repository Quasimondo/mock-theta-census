"""Round 15a, block 2: Theorem 92 (Observation M7; v90) and Lemmas P64, P65, numerically (mpmath, 30 digits).

Own code from the definitions quoted in v89 §0 and v90 (notation there; base Q = B, |Q| < 1):
  j(t; q) = (t;q)(q/t;q)(q;q), theta1(x) = j(-x; Q), J = (Q;Q), lambda(t) = t d/dt log j(t; Q),
  r = Q^{1/2}, lambda_r for j(.; r); m(x, q, z) = j(z;q)^{-1} sum_n (-1)^n q^{n(n-1)/2} z^n/(1 - q^{n-1} x z);
  K(z; mu, E) = z^{-1} sum_n phihat_E(mu Q^{-n})/theta1(mu Q^{-n} z),
  phihat_E(xi) = -sum_j Q^{j(j+1)/2} E^j/((Q;Q)_j (1 - xi Q^{j-1})); R_mu = K(z; mu, -1)/J, K1 = d/dE K |_{E=-1}/J;
  Hi, Tt of v85; Theta_d(zeta) = m(-zeta Q^{-1/4}, Q^{1/2}, d); G_d = 1/2[Hi(-z) T_d(z) + Hi(z) T_d(-z)], T_d = J Theta_d - Tt.
 a  Theorem 92: G_d(z) = K1 - (z d/dz + lambda(-mu z) - lambda_r(d) + 1) R_mu, mu = d^2 r, at four Q, three d, two z;
    control: lambda_r(-d) in place of lambda_r(d) (the other pairing of the direction)
 b  Lemma P64: R_mu = -mu Psi(mu, mu z)/(theta1(mu z)(mu;Q)_inf)
 c  Lemma P65: R_{Q^{1/2}}(z) = 1/2 J [Hi(-zeta)/j_r(-zeta Q^{-1/4}) + Hi(zeta)/j_r(zeta Q^{-1/4})]
"""
import time
import mpmath as mp
from mpmath import mpf, mpc

mp.mp.dps = 30
T0 = time.time()


def qp(a, q, n=None):
    if n is not None:
        r = mpc(1)
        for k in range(n):
            r *= 1 - a * q ** k
        return r
    return mp.qp(a, q)


def jt(t, q):
    return mp.qp(t, q) * mp.qp(q / t, q) * mp.qp(q, q)


def lam(t, q):
    return t * mp.diff(lambda s: mp.log(jt(s, q)), t)


def m_HM(x, q, z, N=60):
    s = mpc(0)
    for n in range(-N, N + 1):
        s += (-1) ** n * q ** (n * (n - 1) // 2) * z ** n / (1 - q ** (n - 1) * x * z)
    return s / jt(z, q)


def Hi(zeta, Q, q4):
    s = mpc(0); n = 0; p = mpc(1)
    while True:
        t = (-zeta) ** n * q4 ** (n * n + 2 * n) / p
        s += t
        if n > 10 and abs(t) < mpf(10) ** -40:
            break
        n += 1
        p *= 1 - Q ** n
    return s


def tk_list(Q, K):
    # t_k = sum_{j>k} (-1)^j Q^{j(j+1)/2}/(Q)_j
    terms = []
    p = mpc(1)
    for j in range(0, K + 60):
        if j:
            p *= 1 - Q ** j
        terms.append((-1) ** j * Q ** (j * (j + 1) // 2) / p)
    tails = [sum(terms[j] for j in range(k + 1, len(terms))) for k in range(K)]
    return tails


def Tt(zeta, Q, q4, tks):
    s = mpc(0)
    for k, t in enumerate(tks):
        s += zeta ** k * q4 ** (-(k * (k + 2))) * t
    return s


def phihat(xi, E, Q, deriv=False):
    s = mpc(0); p = mpc(1)
    for j in range(0, 80):
        if j:
            p *= 1 - Q ** j
        num = Q ** (j * (j + 1) // 2) / (p * (1 - xi * Q ** (j - 1)))
        if deriv:
            if j:
                s += j * E ** (j - 1) * num
        else:
            s += E ** j * num
    return -s


def Kfun(z, mu, Q, E, deriv=False, N=40):
    s = mpc(0)
    for n in range(-N, N + 1):
        s += phihat(mu * Q ** (-n), E, Q, deriv) / jt(mu * Q ** (-n) * z * (-1), Q)
    return s / z


def main():
    print("== 15a.2 Theorem 92, Lemmas P64, P65 ==")
    pts = [mpc("0.3", "0.25"), mpc("-0.45", "0.1"), mpc("0.1", "-0.55"), 0.6 * mp.exp(2j)]
    ds = [mpc("0.83", "0.31"), mpc("-1.2", "0.5"), mpc("0.4", "-0.9")]
    zs = [mpc("0.7", "-0.4"), mpc("-1.3", "0.2")]
    worst = mpf(0); ctlmin = mpf(10) ** 9; w64 = mpf(0); w65 = mpf(0)
    for Q in pts:
        q4 = mp.exp(mp.log(Q) / 4)
        r = q4 ** 2
        J = mp.qp(Q, Q)
        tks = tk_list(Q, 60)
        for z in zs:
            zeta = mp.sqrt(-z)
            for d in ds:
                mu = d * d * r
                def T_d(zt):
                    return J * m_HM(-zt / q4, r, d) - Tt(zt, Q, q4, tks)
                G = (Hi(-zeta, Q, q4) * T_d(zeta) + Hi(zeta, Q, q4) * T_d(-zeta)) / 2
                R = lambda zz: Kfun(zz, mu, Q, -1) / J
                K1 = Kfun(z, mu, Q, -1, deriv=True) / J
                Rz = R(z)
                dR = z * mp.diff(R, z)
                rhs = K1 - (dR + (lam(-mu * z, Q) - lam(d, r) + 1) * Rz)
                ctl = K1 - (dR + (lam(-mu * z, Q) - lam(-d, r) + 1) * Rz)
                worst = max(worst, abs(G - rhs) / max(abs(G), 1))
                ctlmin = min(ctlmin, abs(G - ctl) / max(abs(G), 1))
                # Lemma P64
                Psi = mp.nsum(lambda m: qpoch_m(mu, Q, int(m)) * Q ** (m * (m + 1) / 2) * (mu * z) ** m, [-mp.inf, mp.inf])
                R64 = -mu * Psi / (jt(-mu * z, Q) * mp.qp(mu, Q))
                w64 = max(w64, abs(R64 - Rz) / abs(Rz))
            # Lemma P65
            R65 = Kfun(z, r, Q, -1) / J
            rhs65 = J / 2 * (Hi(-zeta, Q, q4) / jt(-zeta / q4, r) + Hi(zeta, Q, q4) / jt(zeta / q4, r))
            w65 = max(w65, abs(R65 - rhs65) / abs(R65))
        print(f"  Q = {mp.nstr(Q, 4)} done [{time.time() - T0:.0f}s]")
    print(f"  Theorem 92 (24 cases): max rel. residual {mp.nstr(worst, 3)}; control (lambda_r(-d)) min rel. difference {mp.nstr(ctlmin, 3)}")
    print(f"  Lemma P64: {mp.nstr(w64, 3)};  Lemma P65 (8 cases): {mp.nstr(w65, 3)}")
    ok = worst < mpf(10) ** -20 and ctlmin > mpf(10) ** -5 and w64 < mpf(10) ** -20 and w65 < mpf(10) ** -20
    print("15a.2 results:", ok)


def qpoch_m(mu, Q, m):
    if m >= 0:
        return qp(mu, Q, m)
    return 1 / qp(mu * Q ** m, Q, -m)


if __name__ == "__main__":
    main()
