"""Two identities of Shi-Wang, arXiv:2607.23257v3 (read in full, 6 Dec 2026, Claude Opus), exactly below q^N, as a spot check of the paper:
  (3.146)  M^(2)(q) = sum_{i,j,k>=0} q^(i^2+2j^2+2k^2-2ij-2jk+2i-2j)/((q^4;q^4)_i (q^4;q^4)_j (q^4;q^4)_k) = 3 J2 J3 J6^2/(J1 J4^3)
  (1.28)   sum q^(4i^2+3j^2+2k^2+4ij-2jk-2j)/((q^4;q^4)_i(q^4;q^4)_j(q^4;q^4)_k) = J4 J24 J_{12,24}/(J2 J8 J_{6,24}) + 2q J8 J24/J4^2
"""
from flint import fmpz_poly
N = 200
def mono(e): return fmpz_poly([0]*e + [1])
def tr(p): c = p.coeffs()[:N]; return fmpz_poly(c) if c else fmpz_poly(0)
def inv(p):
    c = p.coeffs(); out = [0]*N; out[0] = c[0]
    for n in range(1, N): out[n] = -c[0]*sum(c[k]*out[n - k] for k in range(1, min(n, len(c) - 1) + 1))
    return fmpz_poly(out)
def poch(a, step, n):                                   # (q^a; q^step)_n
    p = fmpz_poly([1])
    for i in range(n): p = tr(p*(1 - mono(a + step*i)))
    return p
def J(m): return poch(m, m, N//m + 1)
def Jam(a, m): return tr(poch(a, m, N//m + 1)*poch(m - a, m, N//m + 1)*J(m))
IQ4 = [inv(poch(4, 4, n)) for n in range(N//4 + 2)]
def triple(Qf):
    acc = fmpz_poly(0); R = int(N**0.5) + 15
    for i in range(0, 3*R):
        for j in range(0, 3*R):
            for k in range(0, 3*R):
                e = Qf(i, j, k)
                if e < 0: raise ValueError
                if e >= N: continue
                acc += tr(mono(e)*IQ4[i]*IQ4[j]*IQ4[k]) if max(i, j, k) < len(IQ4) else 0
    return tr(acc)
M2 = triple(lambda i, j, k: i*i + 2*j*j + 2*k*k - 2*i*j - 2*j*k + 2*i - 2*j)
rhs = tr(3*J(2)*J(3)*J(6)*J(6)*inv(tr(J(1)*J(4)*J(4)*J(4))))
print(('ok   ' if M2 == rhs else 'FAIL ') + '(3.146) below q^%d' % N)
T = triple(lambda i, j, k: 4*i*i + 3*j*j + 2*k*k + 4*i*j - 2*j*k - 2*j)
rhs = tr(J(4)*J(24)*Jam(12, 24)*inv(tr(J(2)*J(8)*Jam(6, 24))) + 2*mono(1)*J(8)*J(24)*inv(tr(J(4)*J(4))))
print(('ok   ' if T == rhs else 'FAIL ') + '(1.28) below q^%d' % N)
