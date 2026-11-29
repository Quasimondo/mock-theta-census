"""Addendum v39: the sign twist at the fixed point; the S-law, its doubling, and what it determines on both sides of the real axis.
   Notation: N = N(tau), M = M(tau), N' = N(-1/tau), M' = M(-1/tau), E = M M', E' = M' M.
   (a) above the axis: the law  w(r) = N + M w(rt);  E: trace and determinant;  the homogeneous solution D_+ = M D_+';
       the doubled law (1 - E) w = N + M N';  the solvability condition (1 + E)(N + M N') = 0;
       the solution w_c = (3 N + E N)/4 + M N'/2 of the law;  the scalar f with w = w_c + f D_+ (from both components) and f at -1/tau
   (b) below the axis: E: trace and determinant;  the solvability condition;  w_c solves the continued law;
       the homogeneous direction:  M V(Rt) = rho V(R),  rho = e^(3 pi i/4) tau^(-1/2) R^(1/6) Rt^(-1/6),  R = e^(-pi i tau), Rt = e^(pi i/tau)
Usage: python3 s1_twist.py [a b] [digits]"""
import sys
from mpmath import mp, mpf, mpc, exp, pi, sqrt, nstr, matrix, det
from twist import *
args = sys.argv[1:]
mp.dps = int(args[-1]) if args and args[-1].isdigit() else 20
parts = [s for s in args if not s.isdigit()] or ["a", "b"]
one = matrix([[1, 0], [0, 1]])
res = lambda v: max(abs(x) for x in v)
print(f"{mp.dps} digits")

def pack(tau):
    N, M = NM(tau); N2, M2 = NM(-1/tau)
    return N, M, N2, M2, M*M2, M2*M

if "a" in parts:
    print("(a) above the axis")
    for tau in (mpc("0.3", "0.8"), mpc("-0.4", "0.6"), mpc("0.9", "0.5")):
        N, M, N2, M2, E, E2 = pack(tau)
        r = exp(pi*I*tau); rt = exp(-pi*I/tau); w = uv(r); wt = uv(rt); D = Dplus(tau); Dt = Dplus(-1/tau)
        wc = (3*N + E*N)/4 + M*N2/2; wc2 = (3*N2 + E2*N2)/4 + M2*N/2
        f = [(w - wc)[i]/D[i] for i in range(2)]; f2 = (wt - wc2)[0]/Dt[0]
        print(f"   tau = {nstr(tau, 3)}: law {nstr(res(w - N - M*wt), 3)};  trace E {nstr(abs(E[0, 0] + E[1, 1]), 3)}, det E + 1 {nstr(abs(det(E) + 1), 3)};  |D_+ - M D_+'| {nstr(res(D - M*Dt), 3)} (|D_+| {nstr(res(D), 3)});")
        print(f"      |(1 - E) w - (N + M N')| {nstr(res(w - E*w - N - M*N2), 3)};  |(1 + E)(N + M N')| {nstr(res((one + E)*(N + M*N2)), 3)};  |w_c - N - M w_c'| {nstr(res(wc - N - M*wc2), 3)};")
        print(f"      f = {nstr(f[0], 13)} and {nstr(f[1], 13)} from the two components;  f(-1/tau) = {nstr(f2, 13)}")

if "b" in parts:
    print("(b) below the axis")
    for tau in (mpc("0.6", "-0.7"), mpc("1.1", "-0.5"), mpc("-0.3", "-0.9")):
        N, M, N2, M2, E, E2 = pack(tau)
        R = exp(-pi*I*tau); Rt = exp(pi*I/tau); V = Vlow(R); MV = M*Vlow(Rt)
        rho = exp(3*pi*I/4)/sqrt(tau)*exp(-pi*I*tau/6)*exp(-pi*I/(6*tau))
        wc = (3*N + E*N)/4 + M*N2/2; wc2 = (3*N2 + E2*N2)/4 + M2*N/2
        print(f"   tau = {nstr(tau, 3)}: trace E {nstr(abs(E[0, 0] + E[1, 1]), 3)}, det E + 1 {nstr(abs(det(E) + 1), 3)};  |(1 + E)(N + M N')| {nstr(res((one + E)*(N + M*N2)), 3)};  |w_c - N - M w_c'| {nstr(res(wc - N - M*wc2), 3)};")
        print(f"      |M V(Rt) - rho V(R)| {nstr(res(MV - rho*V), 3)}  (|V| {nstr(res(V), 3)}, |rho| {nstr(abs(rho), 3)});  w_c = ({nstr(wc[0], 10)}, {nstr(wc[1], 10)})")
