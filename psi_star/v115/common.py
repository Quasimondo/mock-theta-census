"""Addendum v115: the double sums G'(1), G'(-1) of v114 as exact power series in p (python-flint), from form (b) of Lemma P96:
   G'(eps) = (1-p) sum_{n,s>=0} (-eps)^(n+1) p^(n + s n + s(s+3)/2) (p;p^2)_n / (p^2;p^2)_s
"""
from flint import fmpz_series, ctx
def setup(N):
    ctx.cap = N
    p = fmpz_series([0, 1], N); one = fmpz_series([1], N); zero = fmpz_series([0], N)
    return p, one, zero
def Gprime_series(N):
    p, one, zero = setup(N)
    P = lambda e, c=1: c*p**e if 0 <= e < N else zero
    oddp = [one]
    for n in range(N): oddp.append(oddp[-1]*(one - p**(2*n + 1)) if 2*n + 1 < N else oddp[-1])
    out = {}
    for eps in (1, -1):
        tot = zero; inv = one; s = 0
        while s*(s + 3)//2 < N:
            if s > 0 and 2*s < N: inv = inv/(one - p**(2*s))
            inner = zero; n = 0
            while n + s*n + s*(s + 3)//2 < N:
                inner += (-eps)**(n + 1)*P(n + s*n + s*(s + 3)//2)*oddp[n]; n += 1
            tot += inner*inv; s += 1
        out[eps] = (one - p)*tot
    return out
def eta(d, N):
    p, one, zero = setup(N)
    r = one; k = 1
    while d*k < N: r = r*(one - p**(d*k)); k += 1
    return r
