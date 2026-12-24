# 24e, Priority 1: v102 Theorem 110 (a), (b) numerically; (c) for k = 2: the integral of the
# kernel against the multiple sum R_{2,l} of v101 built from the lattice values u_j.
# Own code from the text of v102 (Lemma P80 for u_j, theta(x) = (x;Q)(Q/x;Q)).
import mpmath as mp
mp.mp.dps = 40

def poch(a, Q, n=None):
    # (a;Q)_n, n=None -> infinite
    p = mp.mpc(1); k = 0
    while True:
        if n is not None and k >= n: break
        term = a * Q**k
        if n is None and abs(term) < mp.mpf(10)**(-mp.mp.dps - 5): break
        p *= (1 - term); k += 1
    return p

def theta(x, Q):
    return poch(x, Q) * poch(Q / x, Q)

def qfac(Q, n, cache={}):
    key = (Q, n)
    if key not in cache:
        cache[key] = poch(Q, Q, n) if n >= 0 else None
    return cache[key]

def u_P80(k, Q, M=90):
    # u_k = 1/2 Q^-k (Q)inf [sum_{a,B>=1} - sum_{a,B<=0}] Q^{aB}/(Q)_{a+B-k-1}, 1/(Q)_n = 0 for n < 0
    s = mp.mpc(0)
    for a in range(1, M):
        for B in range(1, M):
            if a * B > 8 * mp.mp.dps: break
            n = a + B - k - 1
            if n < 0: continue
            s += Q**(a * B) / qfac(Q, n)
    for a in range(0, -abs(k) - 3, -1):
        for B in range(0, -abs(k) - 3, -1):
            n = a + B - k - 1
            if n < 0: continue
            s -= Q**(a * B) / qfac(Q, n)
    return Q**(-k) * poch(Q, Q) * s / 2

def circle(f, r, N=512, c=0):
    s = mp.mpc(0)
    for i in range(N):
        e = mp.expjpi(2 * mp.mpf(i) / N)
        t = c + r * e
        s += f(t) * r * e
    return s / N   # = (1/2 pi i) * oint f dt

def Phi(j, Q):
    Qi = poch(Q, Q)
    return lambda t: -Q**(-j) * Qi**3 * t**j * theta(t * t, Q) / (2 * theta(t, Q)**2 * poch(t, Q))

def qbin(c, j, Q):
    return qfac(Q, c) / (qfac(Q, j) * qfac(Q, c - j))

if __name__ == "__main__":
    for Q in [mp.mpc(0.25, 0.15), mp.mpc(-0.3, 0.2)]:
        print("== Q =", mp.nstr(Q, 4), " |Q| =", mp.nstr(abs(Q), 4), "==")
        U = {j: u_P80(j, Q) for j in range(-8, 5)}
        # three-term relation u_j = 1 - Q^{j-1} u_{j-1} + Q^{j-2} u_{j-2} (v101 notation) as a check of my u
        rel = max(abs(U[j] - (1 - Q**(j - 1) * U[j - 1] + Q**(j - 2) * U[j - 2])) for j in range(-6, 5))
        print("  three-term relation on the P80 values, j = -6..4: max residual", mp.nstr(rel, 3))
        # (a): the contour integral at two radii
        for r in [0.45, 0.7]:
            err = max(abs(circle(Phi(j, Q), r) - U[j]) for j in range(-4, 5))
            print("  (a) r = %.2f: max over j = -4..4 of |integral - u_j| = %s" % (r, mp.nstr(err, 3)))
        # radius inside |Q|: the integral changes by the residue at t = Q
        r_in = abs(Q) * 0.6
        j = 0
        d = circle(Phi(j, Q), 0.45) - circle(Phi(j, Q), r_in)
        print("  r = 0.45 minus r = %.3f (encloses only t = Q): %s; residue formula n = 0: 1" % (r_in, mp.nstr(d, 12)))
        # residues at t = Q^{n+1}
        mx = 0
        for jj in [-2, 0, 3]:
            for n in range(0, 4):
                p = Q**(n + 1)
                res = circle(Phi(jj, Q), abs(p) * min(0.3, abs(1 - Q) * 0.5), N=256, c=p)
                pred = Q**(jj * n) * Q**(-n * (n + 1)) * qfac(Q, n)
                mx = max(mx, abs(res / pred - 1))
        print("  (a) residues at Q^{n+1}, n = 0..3, j = -2, 0, 3: max relative error", mp.nstr(mx, 3))
        # (b): the two displayed identities, small c, m
        Qi = poch(Q, Q)
        def L_of(g, r=0.6):
            # L[g] = -(Q)inf^2 (1/2 pi i) oint theta(t^2)/theta(t)^2 g dt  (Lemma P81)
            return -Qi**2 * circle(lambda t: theta(t * t, Q) / theta(t, Q)**2 * g(t), r)
        e1 = e2 = 0
        for c in range(0, 4):
            for m in range(0, c + 1):
                lhs = sum((-1)**j * qbin(c, j, Q) * Q**(j * (j - 1) // 2 + (1 - m) * j) * U[j - c] for j in range(c + 1)) / qfac(Q, c)
                rhs = Qi / 2 * Q**c / qfac(Q, c) * L_of(lambda t: t**(-c) * poch(t * Q**(-m), Q, m) / poch(t * Q**(c - m), Q))
                e1 = max(e1, abs(lhs - rhs))
            for m in range(0, c + 2):
                lhs = sum((-1)**j * qbin(c, j, Q) * Q**(j * (j - 1) // 2 + (1 - m) * j + j - c - 1) * U[j - c - 1] for j in range(c + 1)) / qfac(Q, c)
                rhs = Qi / 2 / qfac(Q, c) * L_of(lambda t: t**(-c - 1) * poch(t * Q**(1 - m), Q, c) / poch(t, Q))
                e2 = max(e2, abs(lhs - rhs))
        print("  (b) first identity, 0 <= m <= c <= 3: max |lhs - rhs| =", mp.nstr(e1, 3))
        print("  (b) second identity, 0 <= m <= c + 1, c <= 3: max |lhs - rhs| =", mp.nstr(e2, 3))
        # (c) k = 2: R_{2,l} from v101 (u_j) against -1/2 (Q)^3 oint theta(t^2)/theta^2 K_{2,l}
        for l in [1, 2]:
            chi = l - 1
            M = 10
            Uext = {jj: u_P80(jj, Q) for jj in range(-(2 * M + chi) - 1, 1)}
            R = mp.mpc(0)
            for m in range(M):
                c = 2 * m + chi
                R += Q**(m * m + (chi - 1) * m) / qfac(Q, c) * sum((-1)**j * qbin(c, j, Q) * Q**(j * (j - 1) // 2 + (1 - m) * j) * Uext[j - c] for j in range(c + 1))
            def K(t):
                return sum((-1)**m * Q**(m * (m + 1) // 2 + chi * (m + 1)) * t**(-m - chi) * poch(Q / t, Q, m)
                           / (qfac(Q, 2 * m + chi) * poch(t * Q**(m + chi), Q)) for m in range(M + 6))
            I = -Qi**3 / 2 * circle(lambda t: theta(t * t, Q) / theta(t, Q)**2 * K(t), 0.6)
            print("  (c) k = 2, l = %d: R (v101, u_j, m < %d) = %s, kernel integral = %s, |diff| = %s"
                  % (l, M, mp.nstr(R, 15), mp.nstr(I, 15), mp.nstr(abs(R - I), 3)))
