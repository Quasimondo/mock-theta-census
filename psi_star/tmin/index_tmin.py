# The superconformal index of the minimal theory T_min = U(1)_{-3/2} + one chiral, from formula (3.7) of
# Gang-Kim-Lee-Shim-Yamazaki, arXiv:2103.09283 (as read), expanded exactly; control: the terms printed there.
# Usage: python3 index_tmin.py [order in q, default 6]
import sys
from fractions import Fraction as Fr
from collections import defaultdict
ORD = Fr(int(sys.argv[1]) if len(sys.argv) > 1 else 6)

def qpoch_inv(n):            # 1/(q;q)_n as a dict {power: coeff} up to ORD
    out = {0: 1}
    for k in range(1, n + 1):
        new = defaultdict(int)
        for e, c in out.items():
            f = e
            while f <= ORD:
                new[f] += c; f += k
        out = dict(new)
    return out
INV = {}
def inv(n):
    if n not in INV: INV[n] = qpoch_inv(n)
    return INV[n]

def index(nu):
    """returns {(power of q, power of eta): coeff}"""
    res = defaultdict(int)
    M = 0
    while True:
        any_term = False
        for m in ([0] if M == 0 else [M, -M]):
            mu = Fr(abs(m), 2)
            e = -2*m if m >= 0 else abs(m)            # exponent of a in front
            sign = 1 if m >= 0 else (-1)**abs(m)
            pre = Fr(abs(m), 6) - nu*Fr(m, 2)         # q^{|m|/6} (eta q^{nu/2})^{-m}
            # PE = prod_r (1 - q^{5/6+mu+r}/a)/(1 - q^{1/6+mu+r} a) = sum_{i,j} (-1)^j q^{(5/6+mu) j + j(j-1)/2}/(q)_j a^{-j} * q^{(1/6+mu) i}/(q)_i a^i
            # constant term in a of a^e * PE:  i - j + e = 0
            j = max(0, e)
            while True:
                i = j - e
                base = pre + (Fr(5, 6) + mu)*j + Fr(j*(j - 1), 2) + (Fr(1, 6) + mu)*i
                if base > ORD:
                    if j > max(0, e) + 2: break
                    j += 1; continue
                any_term = True
                for e1, c1 in inv(i).items():
                    for e2, c2 in inv(j).items():
                        p = base + e1 + e2
                        if p <= ORD: res[(p, -m)] += sign*(-1)**j*c1*c2
                j += 1
        if not any_term and M > 2*ORD + 4: break
        M += 1
    return {k: v for k, v in res.items() if v}

def show(res, label):
    byq = defaultdict(dict)
    for (p, h), c in res.items(): byq[p][h] = c
    print(label)
    for p in sorted(byq):
        print(f"  q^{p}: " + "  ".join(f"{c:+d}*eta^{h}" for h, c in sorted(byq[p].items())))

show(index(Fr(0)), "nu = 0 (printed in the paper: 1 - q + (eta + 1/eta) q^(3/2) - 2 q^2 + (eta + 1/eta) q^(5/2) - 2 q^3)")
show(index(Fr(1)), "nu = 1 (printed: 1 + (-1 + 1/eta) q + (-2 + eta + 1/eta) q^2 + (-2 + eta + 1/eta) q^3)")
show(index(Fr(-1)), "nu = -1 (printed: 1 + (-1 + eta) q + ...)")

# control 2: the eta^0 part at nu = 0 against G0 = sum (-1)^n q^{n(n+1)/2}/(q;q)_n^2 (the first series of the 4_1 knot,
# = I_Delta(0,0)); Gang-Yamazaki: index = sum_e I_Delta(e,e) u^e.
N = int(ORD)
g0 = defaultdict(int); n = 0
while n*(n + 1)//2 <= N:
    a = inv(n)
    for e1, c1 in a.items():
        for e2, c2 in a.items():
            p = n*(n + 1)//2 + e1 + e2
            if p <= N: g0[p] += (-1)**n*c1*c2
    n += 1
res = index(Fr(0)); neutral = {p: c for (p, h), c in res.items() if h == 0}
ok = all(neutral.get(Fr(p), 0) == g0.get(p, 0) for p in range(N + 1))
print(f"eta^0 part of the index at nu = 0 equals G0 up to q^{N}: {ok};  G0 = " + " ".join(f"{g0.get(p, 0):+d}q^{p}" for p in range(min(N, 10) + 1)))

# control 3: the constant term in eta of (index at nu = 0)^2 against the index of the figure-eight knot at (0,0),
# 1 - 2q - 3q^2 + 2q^3 + 8q^4 + 18q^5 + 18q^6 + 14q^7 - 12q^8 - 52q^9 - 106q^10 (Dimofte-Gaiotto-Gukov, as quoted in psi_star/knot/README.md)
sq = defaultdict(int)
items = list(res.items())
for (p1, h1), c1 in items:
    for (p2, h2), c2 in items:
        if h1 + h2 == 0 and p1 + p2 <= ORD: sq[p1 + p2] += c1*c2
dgg = [1, -2, -3, 2, 8, 18, 18, 14, -12, -52, -106]
print("constant term of the square: " + " ".join(f"{sq.get(Fr(p), 0):+d}q^{p}" for p in range(min(N, 10) + 1)) + f";  equals the 4_1 index up to q^{min(N, 10)}: {all(sq.get(Fr(p), 0) == dgg[p] for p in range(min(N, 10) + 1))}")
print("half-integer powers in the square vanish: ", all(v == 0 for p, v in sq.items() if p.denominator != 1))
