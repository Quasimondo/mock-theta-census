# Agarwal-Andrews-Bressoud, The Bailey lattice, J. Indian Math. Soc. 51 (1987): Lemma 1.1 (1.7), (1.8) and Lemma 1.2,
# tested with a random beta, at random numerical q, a, rho, sigma (mpmath, 40 digits).
from mpmath import mp, mpf, mpc, qp
import random
mp.dps = 40; random.seed(1)
q, a, rho, sig = mpf('0.31'), mpf('0.57'), mpf('2.3'), mpf('-1.7')
P = lambda x, n: qp(x, q, n)
N = 8
beta = [mpf(random.uniform(-1, 1)) for _ in range(N)]
def alpha_of(beta, a):            # invert beta_n = sum_r alpha_r/((q)_{n-r}(aq)_{n+r})
    al = []
    for n in range(N):
        s = beta[n] - sum(al[r]/(P(q, n-r)*P(a*q, n+r)) for r in range(n))
        al.append(s*P(a*q, 2*n))
    return al
def is_pair(al, be, a): return max(abs(be[n] - sum(al[r]/(P(q, n-r)*P(a*q, n+r)) for r in range(n+1))) for n in range(N))
al = alpha_of(beta, a)
# Lemma 1.2 as printed: (alpha', beta') relative to a/q
def lat(c_beta):                   # c_beta = factor (a/rho sigma) or (aq/rho sigma) in (.)_{n-k}
    al2 = [al[0]] + [(1-a)*(a/(rho*sig))**n*P(rho, n)*P(sig, n)/(P(a/rho, n)*P(a/sig, n))*(al[n]/(1-a*q**(2*n)) - a*q**(2*n-2)*al[n-1]/(1-a*q**(2*n-2))) for n in range(1, N)]
    be2 = [sum(P(rho, k)*P(sig, k)*(a/(rho*sig))**k*P(c_beta, n-k)*beta[k]/(P(q, n-k)*P(a/rho, n)*P(a/sig, n)) for k in range(n+1)) for n in range(N)]
    return is_pair(al2, be2, a/q)
print('Lemma 1.2 as printed (a/rho sigma)_{n-k}:', mp.nstr(lat(a/(rho*sig)), 3))
print('with (aq/rho sigma)_{n-k}, as in (6.2) of Ding-Sun:', mp.nstr(lat(a*q/(rho*sig)), 3))
# Lemma 1.1 (Bailey chain): (1.7) printed with (ab/sigma)_n, and with (aq/sigma)_n
def chain(den):
    al2 = [P(rho, n)*P(sig, n)*(a*q/(rho*sig))**n*al[n]/(P(a*q/rho, n)*den(n)) for n in range(N)]
    be2 = [sum(P(a*q/(rho*sig), n-k)*P(rho, k)*P(sig, k)*(a*q/(rho*sig))**k*beta[k]/(P(q, n-k)*P(a*q/rho, n)*P(a*q/sig, n)) for k in range(n+1)) for n in range(N)]
    return is_pair(al2, be2, a)
print('Lemma 1.1 with (aq/sigma)_n:', mp.nstr(chain(lambda n: P(a*q/sig, n)), 3))
print('Lemma 1.1 with (ab/sigma)_n, b = 0.9 (as printed):', mp.nstr(chain(lambda n: P(a*mpf('0.9')/sig, n)), 3))
