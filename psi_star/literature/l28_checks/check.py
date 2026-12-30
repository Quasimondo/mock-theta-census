# L28: compare our S_k, T_k (recursion and the sums of Lemma 9.3) with printed forms. Exact polynomials (sympy).
import sympy as sp
q = sp.symbols('q')
def qbin(n, m):
    if m < 0 or m > n or n < 0: return sp.Integer(0)
    num = sp.Integer(1); den = sp.Integer(1)
    for i in range(m):
        num *= 1 - q**(n - i); den *= 1 - q**(i + 1)
    return sp.cancel(num / den)
K = 30
S = [sp.Integer(1), sp.Integer(1)]; T = [sp.Integer(0), sp.Integer(1)]
for k in range(2, K + 1):
    S.append(sp.expand(S[-1] + q**(k - 1) * S[-2])); T.append(sp.expand(T[-1] + q**(k - 1) * T[-2]))
def ssum(k, f, top, low):
    return sp.expand(sum((-1)**n * q**f(n) * qbin(top(k), low(k, n)) for n in range(-k - 2, k + 3)))
ok = {}
ok['S_k ours'] = all(sp.expand(ssum(k, lambda n: n*(5*n+1)//2, lambda k: k, lambda k, n: (k - 5*n)//2) - S[k]) == 0 for k in range(K + 1))
ok['T_k ours'] = all(sp.expand(ssum(k, lambda n: n*(5*n-3)//2, lambda k: k, lambda k, n: (k - 5*n)//2 + 1) - T[k]) == 0 for k in range(K + 1))
# Sills (4.14): D_n = sum_j (-1)^j q^{j(5j+1)/2} [n; floor((n+5j+1)/2)]; D_n = S_n
ok['Sills 4.14 = S_n'] = all(sp.expand(ssum(n, lambda j: j*(5*j+1)//2, lambda n: n, lambda n, j: (n + 5*j + 1)//2) - S[n]) == 0 for n in range(K + 1))
# Sills (4.16): E_n = sum_j (-1)^j q^{j(5j+3)/2} [n; floor((n+5j+3)/2)]; E_n = E_{n-1} + q^n E_{n-2}; claim T_k = E_{k-1}
E = [sp.Integer(1), sp.Integer(1)]
for n in range(2, K + 1): E.append(sp.expand(E[-1] + q**n * E[-2]))
ok['T_k = E_{k-1} (recursions)'] = all(sp.expand(T[k] - E[k - 1]) == 0 for k in range(1, K + 1))
ok['Sills 4.16 = E_n'] = all(sp.expand(ssum(n, lambda j: j*(5*j+3)//2, lambda n: n, lambda n, j: (n + 5*j + 3)//2) - E[n]) == 0 for n in range(K + 1))
for k, v in ok.items(): print(k, v)
# Re-read on the image (Sills p. 123): the top in (4.16) is n + 1, not n.
ok2 = all(sp.expand(ssum(n, lambda j: j*(5*j+3)//2, lambda n: n + 1, lambda n, j: (n + 5*j + 3)//2) - E[n]) == 0 for n in range(K + 1))
print('Sills 4.16 (top n+1) = E_n', ok2)
fer = all(sp.expand(sum(q**(j*(j+1)) * qbin(n - j, j) for j in range(n//2 + 1)) - E[n]) == 0 for n in range(K + 1))
print('Sills 4.16 left side = E_n', fer)
# Sills (4.18), (4.19) with q-trinomial (( n ; k ))_q  (Andrews' definition, as in Sills (1.?)) not checked here.
# Andrews-Knopfmacher-Paule, Adv. Appl. Math. 25 (2000), p. 4 (3) and p. 5 (4), read on images; m >= 1:
#   d_m = sum_k (-1)^k q^{k(5k-3)/2} [m-1; floor((m+1-5k)/2)],  e_m = sum_k (-1)^k q^{k(5k+1)/2} [m-1; floor((m-1-5k)/2)]
# claim: e_m = S_{m-1}, d_m = T_{m-1}
okd = all(sp.expand(ssum(m, lambda k: k*(5*k-3)//2, lambda m: m - 1, lambda m, k: (m + 1 - 5*k)//2) - T[m - 1]) == 0 for m in range(1, K + 2))
oke = all(sp.expand(ssum(m, lambda k: k*(5*k+1)//2, lambda m: m - 1, lambda m, k: (m - 1 - 5*k)//2) - S[m - 1]) == 0 for m in range(1, K + 2))
print('AKP (3) d_m = T_{m-1}, m=1..31:', okd); print('AKP (4) e_m = S_{m-1}, m=1..31:', oke)
# their listed values d_0..d_6, e_0..e_6 vs ours (d_0 = 1, e_0 = 0 are initial values by convention)
print('d_1..d_6 =', [T[m-1] for m in range(1, 7)]); print('e_1..e_6 =', [S[m-1] for m in range(1, 7)])
