"""Round 14a, block 5: numerical checks of single steps met while reading Theorems 122, 123.

 a  Th122 Step 1: the poles of Phi_b in w = 2 pi b y are iπ(2n+1) - t(m + 1/2)
 b  Th122 Step 2 / Th123 Step 5: V(w*), V''(w*), V(v-), V''(v-); the two roots 2 pi kappa b, -2 pi i kappa b
 c  Th123 Step 2: the functional equation Phi_b(v + 2 pi i) = Phi_b(v)/(1 + xi(v)^2), and the modulus of xi^2:
    v120 writes |xi|^2 = exp(-2 pi (Re v cos e + (Im v + pi) sin e)/|t|); the sign is tested
 d  Th123 Step 1: the prefactor -i e^{i pi c - 11 pi^2/(12 t) - t(1/48 + c/2)} against its definition
"""
import mpmath as mp
from mpmath import mpf, mpc
from core14a import Setup, I, PI, KAPPA, CL2, x_from

mp.mp.dps = 30


def V(w):
    return -w * w / 4 - mp.polylog(2, -mp.exp(w))


def main():
    x = x_from(mpf("0.7"), 15.0)
    S = Setup(x)
    t = S.t
    # a
    worst = mpf(0)
    for m in range(3):
        for n in range(3):
            w = I * PI * (2 * n + 1) - t * (m + mpf(1) / 2)
            y = w / (2 * PI * S.b)
            worst = max(worst, abs(y - (S.cb + I * (m * S.b + n / S.b))))
    print("== 14a.5a poles in w: max |y(w) - (c_b + i(mb + n/b))| =", mp.nstr(worst, 3))
    # b
    ws = 2 * PI * I / 3
    print("== 14a.5b V(w*) - (pi^2/12 + i Cl2) =", mp.nstr(abs(V(ws) - (PI ** 2 / 12 + I * CL2())), 3),
          "; V''(w*) - i sqrt3/2 =", mp.nstr(abs(mp.diff(V, ws, 2) - I * mp.sqrt(3) / 2), 3),
          "; V(v-) - (pi^2/12 - i Cl2) =", mp.nstr(abs(V(-ws) - (PI ** 2 / 12 - I * CL2())), 3))
    r1 = mp.sqrt(2 * PI * t / (-mp.diff(V, ws, 2)))
    r2 = mp.sqrt(2 * PI * t / (-mp.diff(V, -ws, 2)))
    print("   root at w*: ", mp.nstr(r1 / (2 * PI * KAPPA * S.b), 10), "(should be 1, principal root)")
    print("   root at v-: +-", mp.nstr(r2 / (-2 * PI * I * KAPPA * S.b), 10), "(the root with Re(root/(-i)) > 0 is -2 pi i kappa b)")
    # c
    eps = mp.arg(x)
    at = abs(t)
    out = []
    for v in (mpc("-0.5", "-2.5"), mpc("0.3", "-3.0"), mpc("1.2", "-1.0"), mpc("-2.0", "0.5")):
        y1 = (v + 2 * PI * I) / (2 * PI * S.b)
        y0 = v / (2 * PI * S.b)
        xi2 = mp.exp(-2 * PI * I * (v + I * PI) / t)
        fe = abs(S.phib(y1) - S.phib(y0) / (1 + xi2)) / abs(S.phib(y1))
        lhs = abs(xi2)
        plus = mp.exp(2 * PI * (mp.re(v) * mp.cos(eps) + (mp.im(v) + PI) * mp.sin(eps)) / at)
        minus = mp.exp(-2 * PI * (mp.re(v) * mp.cos(eps) + (mp.im(v) + PI) * mp.sin(eps)) / at)
        out.append((mp.nstr(fe, 3), mp.nstr(lhs / plus, 6), mp.nstr(lhs / minus, 6)))
    print("== 14a.5c functional eq. rel. error; |xi^2|/exp(+...); |xi^2|/exp(-...) at four v:", out)
    # d
    c = mpf("0.3")
    u = (c * t + I * PI) / (2 * PI * S.b)
    pref = -I * S.b * mp.exp(-PI * I * S.cb ** 2 / 2 + 2 * PI * I * u * S.cb) * S.eta_ratio
    claim = -I * mp.exp(I * PI * c - 11 * PI ** 2 / (12 * t) - t * (mpf(1) / 48 + c / 2))
    print("== 14a.5d Th123 Step 1 prefactor: rel. diff", mp.nstr(abs(pref / claim - 1), 3))
    # also Th122 / P99 (ii) prefactor
    u0 = c * t / (2 * PI * S.b)
    pref0 = -I * S.b * mp.exp(-PI * I * S.cb ** 2 / 2 + 2 * PI * I * u0 * S.cb) * S.eta_ratio
    claim0 = mp.exp(PI ** 2 / (12 * t) + I * PI * c - t * (mpf(1) / 48 + c / 2))
    print("   Lemma P99 (ii) prefactor: rel. diff", mp.nstr(abs(pref0 / claim0 - 1), 3))


if __name__ == "__main__":
    main()
