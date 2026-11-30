# T1 of docs/related-tmin.md: the map between the state integral I(u) of the z-family and the three-sphere partition
# function of T_min, formula (3.12) of arXiv:2103.09283 with the quantum dilogarithm psi_hbar of its Appendix D (as read).
#   Z(B, m, nu) = int dZ/sqrt(2 pi hbar) exp(-[Z^2 + 2 Z (m + (i pi + hbar/2) nu)]/(2 hbar)) psi_hbar(Z),  hbar = 2 pi i B^2,
#   psi_hbar(Z) = prod_{r>=1} (1 - q^r e^{-Z})/(1 - qt^{-r+1} e^{-Z/B^2})        (|q| < 1),
#               = prod_{r>=1} (1 - qt^r e^{-Z/B^2})/(1 - q^{-r+1} e^{-Z})        (|q| > 1),   q = e^{2 pi i B^2}, qt = e^{2 pi i/B^2}.
# Claim:  Z(conj b, m, nu) = e^{-i pi/4} e^{i pi c^2 (1 + 2 nu) + i m c/B} conj( I_b(u) ),   B = conj b, c = i (B + 1/B)/2,
#         u = (1 + nu)(b + 1/b)/2 + i m/(2 pi b)   (m, nu real),   I_b(u) = int e^{-pi i y^2 + 2 pi u y}/Phi_b(y) dy  (v12).
# So z = e^{2 pi i u b} = e^{-m} (-q^{1/2})^{1 + nu}:  nu = -1: z = 1;  nu = +1: z = q;  nu = 0: z = -q^{1/2}.
from mpmath import *
mp.dps = 25
def pinf(a, q):                      # prod_{k>=0} (1 + a q^k), |q| < 1
    s = mpc(1); x = mpc(a)
    while abs(x) > mpf(10)**(-mp.dps - 6):
        s *= 1 + x; x *= q
    return s
def Phi(y, b):                       # Faddeev's dilogarithm, Im b^2 > 0 (the form used in v12, v24)
    q = exp(2j*pi*b*b); p = exp(-1j*pi/(b*b))
    return pinf(exp(1j*pi*b*b)*exp(2*pi*b*y), q)/pinf(p*exp(2*pi*y/b), p*p)
def I_family(u, b):
    delta = (pi/2 - arg(b))/2 if arg(b) > mpf(1)/100 else mpf(1)/4
    e = exp(-1j*delta)
    return quad(lambda t: exp(-1j*pi*(t*e)**2 + 2*pi*u*t*e)/Phi(t*e, b)*e, linspace(-9, 9, 37))
def psi_hbar(Z, B):                  # Appendix D of arXiv:2103.09283, as read
    q = exp(2j*pi*B*B); qt = exp(2j*pi/(B*B)); Zt = Z/(B*B)
    if abs(q) < 1:
        num = pinf(-q*exp(-Z), q); den = pinf(-exp(-Zt), 1/qt)
    else:
        num = pinf(-qt*exp(-Zt), qt); den = pinf(-exp(-Z), 1/q)
    return num/den
def Z_tmin(B, m, nu):
    hb = 2j*pi*B*B; c = 1j*(B + 1/B)/2
    delta = mpf(1)/4; e = exp(1j*delta)          # contour Z = -2 pi B (y - c), y = t e^{i delta}
    f = lambda t: (lambda Z: exp(-(Z*Z + 2*Z*(m + (1j*pi + hb/2)*nu))/(2*hb))*psi_hbar(Z, B))(-2*pi*B*(t*e - c))*2*pi*B*e
    return quad(f, linspace(-9, 9, 37))/(2*pi*B*exp(1j*pi/4))
print("1. psi_hbar(Z) = Phi_B(y) at Z = -2 pi B (y - c_B)  (both for Im B^2 > 0)")
for B, y in ((mpc(1.1, 0.25), mpc(0.3, -0.2)), (mpc(0.8, 0.3), mpc(-0.7, 0.4))):
    c = 1j*(B + 1/B)/2
    print(f"  B = {nstr(B, 3)}, y = {nstr(y, 3)}:  |psi/Phi - 1| = {nstr(abs(psi_hbar(-2*pi*B*(y - c), B)/Phi(y, B) - 1), 3)}")
print("2. Z(conj b, m, nu) against e^{-i pi/4} e^{i pi c^2 (1 + 2 nu) + i m c/B} conj(I_b(u)),  u = (1 + nu)(b + 1/b)/2 + i m/(2 pi b)")
for b, m, nu in ((mpc(1.05, 0.12), mpf(0), mpf(0)), (mpc(1.05, 0.12), mpf("0.4"), mpf("0.3")), (mpc(0.85, 0.15), mpf("-0.5"), mpf("-0.6")),
                 (mpc(1.2, 0.2), mpf("0.2"), mpf("0.8"))):
    B = conj(b); c = 1j*(B + 1/B)/2
    u = (1 + nu)*(b + 1/b)/2 + 1j*m/(2*pi*b)
    lhs = Z_tmin(B, m, nu); rhs = exp(-1j*pi/4)*exp(1j*pi*c*c*(1 + 2*nu) + 1j*m*c/B)*conj(I_family(u, b))
    print(f"  b = {nstr(b, 3)}, m = {nstr(m, 2)}, nu = {nstr(nu, 2)}:  Z = {nstr(lhs, 10)},  |Z - rhs| = {nstr(abs(lhs - rhs), 3)}")
print("3. the special points, b -> real (b = 1 + 0.02i ... ): |I(0)|, |I(b + 1/b)| -> 0.850651 (nu = -1, +1);  |I((b + 1/b)/2)| at b -> 1 -> 0.525731 = e^{-F}, F = 0.642965 (nu = 0)")
s1 = sin(pi/5); s2 = sin(2*pi/5)
for b in (mpc(1, 0.05), mpc(1, 0.02)):
    Q = b + 1/b
    print(f"  b = {nstr(b, 3)}:  |I(0)| = {nstr(abs(I_family(0, b)), 8)},  |I(Q)| = {nstr(abs(I_family(Q, b)), 8)},  |I(Q/2)| = {nstr(abs(I_family(Q/2, b)), 8)};"
          f"   (2/sqrt 5) s2 = {nstr(2/sqrt(5)*s2, 8)}, (2/sqrt 5) s1 = {nstr(2/sqrt(5)*s1, 8)}")
print("4. I(Q/2) at other b (the superconformal point nu = 0, m = 0): the value and -log|I|")
for b in (mpc(0.7, 0.02), mpc(0.85, 0.02), mpc(1, 0.02), mpc(1.3, 0.02), mpc(1.6, 0.02)):
    v = I_family((b + 1/b)/2, b)
    print(f"  b = {nstr(b, 3)}:  I(Q/2) = {nstr(v, 10)},  |I| = {nstr(abs(v), 8)},  -log|I| = {nstr(-log(abs(v)), 8)}")
