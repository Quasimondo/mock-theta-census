# S20: the values H_{a,5}(l) = sum_{t = a mod 5} H(4l - t^2) for primes l, as quoted in Bringmann-Kane arXiv:1305.0112 p. 2
# (from Brown et al. 2008) and in Bringmann-Kane-Pujahari arXiv:2109.07325 p. 2; Hurwitz class numbers from reduced forms.
from fractions import Fraction as F
from sympy import primerange


def H(N):
    """Hurwitz class number H(N), with H(0) = -1/12 and H(N) = 0 for N < 0 or N = 1, 2 mod 4."""
    if N == 0:
        return F(-1, 12)
    if N < 0 or N % 4 in (1, 2):
        return F(0)
    D = -N
    s = F(0)
    a = 1
    while 3 * a * a <= N:
        for b in range(-a + 1, a + 1):
            if (b * b - D) % (4 * a):
                continue
            c = (b * b - D) // (4 * a)
            if c < a or (c == a and b < 0):
                continue
            if a == b == c:
                s += F(1, 3)          # form equivalent to a(x^2 + xy + y^2)
            elif b == 0 and a == c:
                s += F(1, 2)          # form equivalent to a(x^2 + y^2)
            else:
                s += 1
        a += 1
    return s


def Ha5(a, l):
    r = int((4 * l) ** 0.5) + 1
    return sum(H(4 * l - t * t) for t in range(-r, r + 1) if (t - a) % 5 == 0 and t * t <= 4 * l)


def main():
    bad = n = 0
    for l in primerange(7, 1500):
        r = l % 5
        n += 1
        cases = []
        if r == 4:
            cases += [(0, F(l - 3, 2)), (1, F(5 * (l + 1), 12))]
        if r == 3:
            cases += [(1, F(l - 1, 2))]
        if r == 2:
            cases += [(2, F(l - 1, 2)), (1, F(l + 1, 3))]
        if r == 1:
            cases += [(1, F(l + 1, 3))]
        for a, v in cases:
            got = Ha5(a, l)
            if got != v:
                bad += 1
                print('MISMATCH', a, l, got, v)
    print(f'{n} primes 7 <= l < 1500: {bad} mismatches (BK p. 2: a = 0, l = 4; a = 1, l = 3; a = 2, l = 2 mod 5; '
          f'BKP p. 2: a = 1, l = 1, 2, 3, 4 mod 5)')


if __name__ == '__main__':
    main()
