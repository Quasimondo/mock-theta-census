# Garoufalidis-Kashaev, Evaluation of state integrals at rational points (arXiv:1411.6062v2).
# Checks Theorem 1.9 ((21) general, (22) M=1, (23) M=N=1), (24), and (2)/(19)/Cor. 1.3: I_{1,2}(1) = e^{pi i/6}/sqrt3 (e^{V/2pi} - e^{-V/2pi}).
# Phi_b from Faddeev's integral (independent of the paper), cross-checked against the product formula at complex b.
from mpmath import mp, mpf, mpc, quad, exp, sinh, sqrt, pi, polylog, log, inf, im, clsin
import sys
PART = sys.argv[1] if len(sys.argv) > 1 else 'all'
mp.dps = 15; I = mpc(0, 1)
def Phi_int(z, b):
    h = mpf('0.4')*min(pi*abs(b), pi/abs(b)) if True else 0
    f = lambda t: exp(-2*I*z*(t+I*h))/(4*sinh((t+I*h)*b)*sinh((t+I*h)/b)*(t+I*h))
    return exp(quad(f, [-inf, -1, 0, 1, inf]))
def Phi_any(z, b):
    cb = (b+1/b).real/2
    if im(z) < -0.6*cb: return (1+exp(2*pi*b*(z+I*b/2)))*Phi_any(z+I*b, b)
    if im(z) > 0.6*cb: return Phi_any(z-I*b, b)/(1+exp(2*pi*b*(z-I*b/2)))
    return Phi_int(z, b)
def Phi_prod(z, b, K=400):
    q = exp(2*pi*I*b*b); qt = exp(-2*pi*I/(b*b)); u = exp(2*pi*b*z); v = exp(2*pi*z/b)
    num = 1; den = 1
    for k in range(K):
        num *= 1 + exp(pi*I*b*b)*q**k*u; den *= 1 + exp(-pi*I/(b*b))*qt**k*v
    return num/den
res = []
def rep(name, a, c): e = abs(a-c)/max(1, abs(a)); res.append(e); print("%-52s rel err %.1e" % (name, e), flush=True)
if PART in ('A', 'all'):
    bc = mpc(0.9, 0.25); z0 = mpc(0.13, -0.07)
    rep("Faddeev integral vs product (b = 0.9+0.25i)", Phi_int(z0, bc), Phi_prod(z0, bc))
    rep("continuation vs product, Im z = -1.1", Phi_any(mpc(0.13, -1.1), bc), Phi_prod(mpc(0.13, -1.1), bc))
    def D(N, x, q):  # cyclic dilogarithm (9), principal branches of the k/N powers
        p = 1
        for k in range(1, N): p *= exp(mpf(k)/N*log(1 - q**k*x))
        return p
    def rhs21(zz, M, N):
        b = sqrt(mpf(M)/N); s = sqrt(mpf(M*N)); qp = exp(2*pi*I*M/N); qm = exp(2*pi*I*N/M)
        return exp(I/(2*pi*s*s)*polylog(2, exp(zz)))*exp((1+I*zz/(2*pi*s*s))*log(1-exp(zz)))/(D(N, exp(zz/N), qp)*D(M, exp(zz/M), qm))
    for (M, N) in [(1, 1), (1, 2), (1, 3), (2, 3), (1, 4)]:
        b = sqrt(mpf(M)/N); s = sqrt(mpf(M*N)); cb = I*(b+1/b)/2
        for zz in [mpc(-0.7, 0.4), mpc(-1.3, -0.9)]:
            rep("(21) M=%d N=%d z=%s" % (M, N, zz), Phi_any(zz/(2*pi*s) - cb, b), rhs21(zz, M, N))
    # (24)
    M, N = 1, 3; b = sqrt(mpf(M)/N); s = sqrt(mpf(M*N)); cb = I*(b+1/b)/2; zz = mpc(-0.5, 0.3)
    rep("(24) M=1 N=3", Phi_any(zz/(2*pi*s)-cb, b)/Phi_any(zz/(2*pi*s)+cb, b), (1-exp(zz/N))*(1-exp(zz/M)))
# (2): I_{1,2}(1) = int_{R+i eps} Phi_1(x)^2 e^{-pi i x^2} dx, with Phi_1 from (23) checked above
V = 2*im(polylog(2, exp(pi*I/3)))
if PART in ('B', 'all'):
    V = 2*im(polylog(2, exp(pi*I/3)))
    def Phi1(x): return exp(I/(2*pi)*(polylog(2, exp(2*pi*x)) + 2*pi*x*log(1-exp(2*pi*x))))
    eps = mpf('0.25')
    # check (23) on the contour line itself
    for t0 in (-2, 0.3, 1.7): rep("(23) on R+0.25i at Re x=%s" % t0, Phi_int(mpc(t0, 0.25), mpf(1)), Phi1(mpc(t0, 0.25)))
    Ival = quad(lambda t: Phi1(mpc(t, eps))**2*exp(-pi*I*mpc(t, eps)**2), list(range(-60, 61, 2)))  # |integrand| ~ e^{-pi|t|/2}: 1e-41 at |t| = 60
    rep("(2) I_{1,2}(1) (with (23) for Phi_1)", Ival, exp(pi*I/6)/sqrt(3)*(exp(V/(2*pi))-exp(-V/(2*pi))))
print("part", PART, "V =", V, " ALL PASS" if max(res) < 1e-9 else " FAIL max %.1e" % max(res))
