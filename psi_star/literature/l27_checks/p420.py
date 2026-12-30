# L27: is Lemma P420 (v294) Lovejoy's Lemma 2.4 (Baileyindef, p. 8; base Q = q^2, a = 1, b = q)
# applied to the pair beta_n = 1/(Q;Q)_n, alpha_n = (-1)^n Q^{n(3n-1)/2}(1+Q^n) (n>=1), alpha_0 = 1, relative to 1?
# Finite-n identities checked at two values of q with mpmath (40 digits).
from mpmath import mp, mpf
mp.dps = 40
def poch(a, base, n):
    r = mpf(1)
    for k in range(n): r *= 1 - a*base**k
    return r
for q in (mpf('0.37'), mpf('-0.61')):
    Q = q*q
    alpha420 = lambda n: (-1)**n*q**(n*n)*(1+q**(2*n+1))*sum(q**(j*(j+1)//2) for j in range(2*n+1))/(1-q**2)
    beta420 = lambda n: 1/(poch(Q, Q, n)*(1-q**(2*n+1)))
    eul = lambda r: mpf(1) if r == 0 else (-1)**r*Q**(r*(3*r-1)//2)*(1+Q**r)
    m1 = max(abs(beta420(n) - sum(alpha420(k)/(poch(Q, Q, n-k)*poch(Q*Q, Q, n+k)) for k in range(n+1))) for n in range(9))
    m2 = max(abs(1/poch(Q, Q, n) - sum(eul(k)/(poch(Q, Q, n-k)*poch(Q, Q, n+k)) for k in range(n+1))) for n in range(9))
    b = q
    def a24(n):
        pref = (1-Q**(2*n+1))*poch(Q/b, Q, n)*(-b)**n*Q**(n*(n-1)//2)/((1-Q)*poch(b*Q, Q, n))
        return pref*sum(poch(b, Q, r)/poch(Q/b, Q, r)*(-b)**(-r)*Q**(-r*(r-1)//2)*eul(r) for r in range(n+1))
    m3 = max(abs(a24(n) - (1-q)*alpha420(n)) for n in range(9))
    m4 = max(abs(poch(b, Q, n)/poch(b*Q, Q, n)/poch(Q, Q, n) - (1-q)*beta420(n)) for n in range(9))
    print('q =', q, ' P420 is a Bailey pair (1.1):', mp.nstr(m1, 3), ' Euler pair rel 1:', mp.nstr(m2, 3),
          ' Lemma 2.4 alpha = (1-q) alpha_P420:', mp.nstr(m3, 3), ' beta likewise:', mp.nstr(m4, 3))
