"""The two classical inputs of Theorem 119 (v108), Claude Opus 5.5, 6 Dec 2026. Own code; nothing from exact.py.
 1. Poisson for theta_c(z) = sum_{M = c mod 140} e(z M^2/280): theta_c(-1/z) = sqrt(z/i) 140^(-1/2) sum_k e(-ck/140) theta_k(z),
    and the derived law for vartheta_a = theta_a - theta_(a+70) with S_ak = (2/sqrt 35) cos(pi a k/70), at three points, 40 digits.
 2. eta as a unary theta series: (Q)_inf Q^(1/24) = sum_n chi12(n) Q^(n^2/24) (Euler), the Gauss sum
    sum_(c mod 12) chi12(c) e(-ck/12) = sqrt(12) chi12(k), and so eta(-1/z) = sqrt(z/i) eta(z) by the same Poisson step; numerically 40 digits.
 3. Independence of vartheta_1, ..., vartheta_33: the classes +-a mod 70 are disjoint for different odd a in [1, 33], none is empty.
Controls: e(+ck) with a wrong sign of sqrt fails; S with cos(pi a k/35) fails."""
from mpmath import mp, mpf, mpc, exp, pi, sqrt, cos, qp, nsum, inf
mp.dps = 50
e = lambda x: exp(2j*pi*x)
def theta(c, N, z, D):                                  # sum_{M = c mod N} e(z M^2/D)
    s = mpc(0); n0 = 0
    for n in range(-400, 401):
        M = N*n + c; t = e(z*M*M/D); s += t
    return s
ok_all = True
def report(name, ok):
    global ok_all; ok_all &= ok; print(('ok   ' if ok else 'FAIL ') + name, flush=True)
pts = [mpc('0.31', '0.62'), mpc('-0.45', '0.9'), mpc('0.05', '1.3')]
tol = mpf(10)**-40
ok = True; ctl = True
for z in pts:
    w = -1/z; r = sqrt(z/1j)
    T = [theta(k, 140, z, 280) for k in range(140)]
    for c in (1, 3, 17, 70, 139):
        lhs = theta(c, 140, w, 280)
        rhs = r/sqrt(140)*sum(e(-mpf(c*k)/140)*T[k] for k in range(140))
        ok &= abs(lhs - rhs) < tol
        ctl &= abs(lhs + rhs) < tol
report('1. Poisson for theta_c mod 140, three points, 40 digits', ok)
report('   control: the other branch of sqrt fails', not ctl)
vt = lambda a, z: theta(a, 140, z, 280) - theta(a + 70, 140, z, 280)
ok = True; ctl = True
for z in pts:
    V = {k: vt(k, z) for k in range(1, 34, 2)}
    for a in range(1, 34, 2):
        lhs = vt(a, -1/z)
        rhs = sqrt(z/1j)*sum(2/sqrt(35)*cos(pi*a*k/70)*V[k] for k in V)
        bad = sqrt(z/1j)*sum(2/sqrt(35)*cos(pi*a*k/35)*V[k] for k in V)
        ok &= abs(lhs - rhs) < tol; ctl &= abs(lhs - bad) < tol
report('   the derived law vartheta_a(-1/z) = sqrt(z/i) sum_k S_ak vartheta_k(z), 17 x 3 cases', ok)
report('   control: cos(pi a k/35) fails', not ctl)
chi = lambda n: {1: 1, 11: 1, 5: -1, 7: -1}.get(n % 12, 0)
ok = all(abs(sum(chi(c)*e(-mpf(c*k)/12) for c in range(12)) - sqrt(12)*chi(k)) < tol for k in range(12))
report('2. Gauss sum of chi12: sum_c chi12(c) e(-ck/12) = sqrt(12) chi12(k)', ok)
ok = True
for z in pts:
    Q = e(z); eta = e(z/24)*qp(Q)
    ser = sum(chi(n)*e(z*n*n/24) for n in range(-300, 301))/2
    ok &= abs(eta - ser) < tol
    etaw = e(-1/z/24)*qp(e(-1/z))
    ok &= abs(etaw - sqrt(z/1j)*eta) < tol
report('   eta = (1/2) sum_n chi12(n) e(n^2 z/24) and eta(-1/z) = sqrt(z/i) eta(z), three points', ok)
cls = {a: {m for m in range(140) if m % 70 in (a % 70, (-a) % 70)} for a in range(1, 34, 2)}
ok = all(cls[a] for a in cls) and all(not (cls[a] & cls[b]) for a in cls for b in cls if a < b)
report('3. classes +-a mod 70 disjoint and nonempty for odd a <= 33 (squares M^2 = M\'^2 only for M\' = +-M)', ok)
print('ALL OK' if ok_all else 'SOME CHECK FAILED')
