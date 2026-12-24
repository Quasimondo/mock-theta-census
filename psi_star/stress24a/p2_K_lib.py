"""Direct sums of G(s; q) and of the even/odd parts of the dual series (used by p2_K.py and p3_borel.py)."""
import mpmath as mp


def Gser(s, q, shift=1):
    """sum_m s^m q^{m(m+shift)/2} / (q^2; q^2)_m"""
    tot = mp.mpc(0); poch = mp.mpc(1); q2 = q * q; q2m = mp.mpc(1); m = 0; big = mp.mpf(0)
    while True:
        term = s ** m * q ** (mp.mpf(m * (m + shift)) / 2) / poch
        tot += term
        a = abs(term)
        big = max(big, a)
        if m > 5 and a < big * mp.mpf(10) ** (-150):
            break
        m += 1
        q2m *= q2
        poch *= (1 - q2m)
        if m > 200000:
            raise RuntimeError("no convergence")
    return tot, m


def evenodd(s, p, shift):
    e = mp.mpc(0); o = mp.mpc(0); poch = mp.mpc(1); p2 = p * p; p2m = mp.mpc(1); n = 0
    while True:
        term = s ** n * p ** (mp.mpf(n * (n + shift)) / 2) / poch
        if n % 2 == 0:
            e += term
        else:
            o += term
        if n > 3 and abs(term) < mp.mpf(10) ** (-150):
            break
        n += 1
        p2m *= p2
        poch *= (1 - p2m)
    return e, o


