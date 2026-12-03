"""Addendum v106, a numerical test of the two outside inputs of Theorems 116, 117 (added 3 Dec 2026).

The theta series of the cosets: for the lattice Z^2 with Q_L = A1 m^2 + A2 s^2 and gamma = (c1/(2 A1), c2/(2 A2)),
    theta_gamma(tau) = u(c1, 2 A1; tau) u(c2, 2 A2; tau),    u(c, N1; tau) = sum_{M = c mod N1} exp(2 pi i tau M^2/(2 N1)).
Lattices: (A1, A2) = (15, 35) (level 420, left sides) and (6, 70) (level 840, right sides).

 (a) Invariance under Gamma(840): for random A = (a b; c d) in Gamma(840) (a = 1 mod 840, 840 | b, 840 | c; not only products of
     conjugates of T^840) and random cosets:  theta_gamma(A tau) = (c tau + d) theta_gamma(tau).
 (c) Control: matrices of Gamma(420) outside Gamma(840) leave the series of the first lattice (level 420) invariant and
     not those of the second (level 840); matrices of Gamma(210) leave neither invariant.
 (b) The other elements of SL_2(Z): theta_gamma(tau + 1) = e(Q_L(gamma)) theta_gamma(tau) (termwise) and
     theta_gamma(-1/tau) = (tau/i) |L'/L|^{-1/2} sum_delta e(-B(gamma, delta)) theta_delta(tau)   (Poisson summation),
     so every SL_2(Z)-translate of a theta_gamma is a combination of the theta_delta, which have non-negative exponents.

python3 modularity_test.py [number of matrices]      (default 12; a minute; needs mpmath)
"""
import sys, random
from math import gcd
import mpmath as mp
mp.mp.dps = 40
NT = int(sys.argv[1]) if len(sys.argv) > 1 else 12
random.seed(20261203)
def u(c, N1, tau):
    """sum over M = c mod N1 of exp(2 pi i tau M^2/(2 N1)), to about 45 digits"""
    y = mp.im(tau)
    lim = int(mp.sqrt(2*N1*110/(2*mp.pi*y))) + N1 + 2
    tot = mp.mpc(0)
    f = 2j*mp.pi*tau/(2*N1)
    c = c % N1
    M = c
    while M <= lim:
        tot += mp.exp(f*M*M); M += N1
    M = c - N1
    while -M <= lim:
        tot += mp.exp(f*M*M); M -= N1
    return tot
def theta(lat, c1, c2, tau):
    A1, A2 = lat
    return u(c1, 2*A1, tau)*u(c2, 2*A2, tau)
def rand_gamma(N, size):
    while True:
        a = 1 + N*random.randint(-size, size); c = N*random.randint(1, size)
        if gcd(a, c) == 1: break
    # b0, d0 with a d0 - b0 c = 1
    g, x, y = egcd(a, c)             # a x + c y = 1
    d0, b0 = x, -y
    t = (-b0) % N                    # b = b0 + a t = 0 mod N since a = 1 mod N
    b, d = b0 + a*t, d0 + c*t
    assert a*d - b*c == 1 and a % N == 1 and d % N == 1 and b % N == 0 and c % N == 0
    return a, b, c, d
def egcd(a, b):
    if b == 0: return (abs(a), 1 if a > 0 else -1, 0)
    g, x, y = egcd(b, a % b)
    return g, y, x - (a//b)*y
print("(a) invariance under Gamma(840), weight 1. Per matrix, over 6 random cosets of each lattice:")
print("    largest |theta(A tau) - (c tau + d) theta(tau)|, and largest |theta(tau)| (the terms of the series have modulus <= 1)")
worst = mp.mpf(0); smallest_scale = mp.mpf(10)
for it in range(NT):
    a, b, c, d = rand_gamma(840, 3 + it)
    tau = mp.mpf(-d)/c + mp.mpc(0.3*(it % 3) - 0.3, 1)/c        # c tau + d = i + small real part: |c tau + d| about 1
    At = (a*tau + b)/(c*tau + d)
    err = mp.mpf(0); scale = mp.mpf(0)
    for lat in ((15, 35), (6, 70)):
        for _ in range(6):
            c1 = random.randrange(2*lat[0]); c2 = random.randrange(2*lat[1])
            t0 = theta(lat, c1, c2, tau)
            err = max(err, abs(theta(lat, c1, c2, At) - (c*tau + d)*t0)); scale = max(scale, abs(t0))
    worst = max(worst, err); smallest_scale = min(smallest_scale, scale)
    print("   A = (%d %d; %d %d): error %s, size %s" % (a, b, c, d, mp.nstr(err, 3), mp.nstr(scale, 3)))
print("   worst error: %s; smallest size: %s" % (mp.nstr(worst, 3), mp.nstr(smallest_scale, 3)))
print("(b) tau -> -1/tau at tau = 0.13 + 0.8 i, all cosets with 0 <= c1 < 6, 0 <= c2 < 6 of each lattice: largest error and smallest |theta(-1/tau)|")
tau = mp.mpc(0.13, 0.8)
e = lambda x: mp.exp(2j*mp.pi*x)
worst_b = mp.mpf(0); small_b = mp.mpf(10)
for lat in ((15, 35), (6, 70)):
    N1, N2 = 2*lat[0], 2*lat[1]
    u1 = [u(cc, N1, tau) for cc in range(N1)]; u2 = [u(cc, N2, tau) for cc in range(N2)]
    for c1 in range(6):
        for c2 in range(6):
            lhs = theta(lat, c1, c2, -1/tau)
            s1 = sum(e(-mp.mpf(c1*k)/N1)*u1[k] for k in range(N1)); s2 = sum(e(-mp.mpf(c2*k)/N2)*u2[k] for k in range(N2))
            rhs = (tau/1j)/mp.sqrt(N1*N2)*s1*s2
            worst_b = max(worst_b, abs(lhs - rhs)); small_b = min(small_b, abs(lhs))
print("   worst error: %s; smallest size: %s" % (mp.nstr(worst_b, 3), mp.nstr(small_b, 3)))
print("(c) control: the same test with matrices of Gamma(420) and of Gamma(210) (largest error over 6 cosets and 4 matrices)")
ctrl = {}
for Nc in (420, 210):
    for lat in ((15, 35), (6, 70)):
        errc = mp.mpf(0)
        for it in range(4):
            while True:
                a, b, c, d = rand_gamma(Nc, 6)
                if not (a % 840 == 1 and b % 840 == 0 and c % 840 == 0): break
            tau = mp.mpf(-d)/c + mp.mpc(0.1, 1)/c
            At = (a*tau + b)/(c*tau + d)
            for _ in range(6):
                c1 = random.randrange(2*lat[0]); c2 = random.randrange(2*lat[1])
                errc = max(errc, abs(theta(lat, c1, c2, At) - (c*tau + d)*theta(lat, c1, c2, tau)))
        ctrl[Nc, lat] = errc
        print("   Gamma(%d), not in Gamma(840), lattice %d m^2 + %d s^2: %s" % (Nc, lat[0], lat[1], mp.nstr(errc, 3)))
print("both tests pass" if worst < mp.mpf(10)**(-25) and worst_b < mp.mpf(10)**(-30) and smallest_scale > mp.mpf(10)**(-6) else "FAILURE")
