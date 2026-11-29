"""Mod-4 test suggested by the scan (congruences.py): for a prime p >= 7 with p || D(n) and (D(n)/p | p) = -1,
is c(n) = 0 mod 4?  D(n) = 60n - 1 (psi0, f0 at odd n), 60n + 11 (psi1, f1 at even n), as in Wang's parity
theorems (arXiv:2007.03664, Thms 5.1, 5.3, 5.4). Counts hits and failures for n <= N, mod 2, 4, 8."""
import sys
from sympy import primerange, legendre_symbol
N = int(sys.argv[1]) if len(sys.argv) > 1 else 20000
PMAX = sys.argv[2] if len(sys.argv) > 2 else "60"
sys.argv = ["congruences.py", str(N), "2", "2", PMAX]
exec(open('congruences.py').read().split("def scan")[0])
cases = [('psi0', lambda n: 60*n - 1, lambda n: n >= 1), ('psi1', lambda n: 60*n + 11, lambda n: True),
         ('psi0* (z = -1)', lambda n: 60*n - 1, lambda n: n >= 1), ('psi1* (z = -1)', lambda n: 60*n + 11, lambda n: True),
         ('f0 [known 5th order]', lambda n: 60*n - 1, lambda n: n % 2 == 1), ('f1 [known 5th order]', lambda n: 60*n + 11, lambda n: n % 2 == 0),
         ('f1* (z = -1)', lambda n: 60*n + 11, lambda n: n % 2 == 0)]
for name, D, ok in cases:
    a = S[name]; line = []
    for p in primerange(7, int(PMAX)):
        if p == 11 and '11' in name: pass
        sel = [n for n in range(N + 1) if ok(n) and D(n) % p == 0 and D(n) % (p*p) != 0 and legendre_symbol((D(n)//p) % p, p) == -1]
        if len(sel) < 20: continue
        v2 = min((len(bin(a[n] & -a[n])) - 3) if a[n] else 99 for n in sel)   # min 2-adic valuation
        line.append(f'p={p}: {len(sel)} n, min v2 = {v2 if v2 < 99 else "all 0"}')
    four = [l.split(':')[0] for l in line if 'min v2 = 2' in l or 'all 0' in l]
    print(f'{name:22s}', '; '.join(line))
    print('    0 mod 4 at', ', '.join(four), ' (p mod 60:', sorted(set(int(x[2:]) % 60 for x in four)), ')')
# control: residue cofactor (should NOT be 0 mod 4 in general)
a = S['psi0']; p = 7
sel = [n for n in range(1, N + 1) if (60*n - 1) % 7 == 0 and (60*n - 1) % 49 and legendre_symbol(((60*n - 1)//7) % 7, 7) == 1]
print('control psi0, p = 7, residue cofactor:', len(sel), 'n; values mod 4:', sorted(set(a[n] % 4 for n in sel)))
