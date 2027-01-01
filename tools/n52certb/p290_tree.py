"""Generator of the box tree for v227 Lemma P290 (b) (MockTheta/N52CBP290Ball.lean).

The claim: F(phi, lam) > 0 on [pi/12, pi/2] x [-20, 20], where (Y = lam sin phi,
X = 5pi/3 + lam cos phi)
  F = cos(phi)(2e^Y + e^-Y) - 3 cos(phi) cos(X) - sin(phi) sin(X)
      - (6/5) e^{-|lam|} ((e^Y + e^-Y)/2 - cos X),
where on a box the first cos(phi) is replaced by max(0, lower end of its ball) (a lower bound
of the exact F, as cos(phi) >= 0 on [0, pi/2]). Boxes: phi = pi r, r in [A, B]/(12*2^20),
lam in [A', B']/2^20.
This script emulates the integer ball arithmetic of QSeries.Ball exactly (same operations, same
rounding), bisects until the kernel check passes, and prints the tree as a list of base-4
digit chunks (1 = leaf, 2 = split in phi, 3 = split in lambda; preorder, least significant
digit first). The root rectangle is cut into the eight boxes ROOTS (one Lean file each, written
by p290_emit.py).
"""
from fractions import Fraction as Fr
import math, sys

S = 2 ** 64

def nab(n): return abs(n)
def add(x, y): return (x[0] + y[0], x[1] + y[1], x[2] + y[2])
def neg(x): return (-x[0], -x[1], x[2])
def mulOld(x, y):
    kx = nab(x[0]) + nab(x[1]); ky = nab(y[0]) + nab(y[1])
    return ((x[0] * y[0] - x[1] * y[1]) // S, (x[0] * y[1] + x[1] * y[0]) // S,
            (kx * y[2] + ky * x[2] + x[2] * y[2]) // S + 3)
def nrm(x):
    a = max(abs(x[0]), abs(x[1])); b = min(abs(x[0]), abs(x[1]))
    return a + (b * b) // (2 * a) + 1 if a > 0 else 1
def mul(x, y):
    kx = nrm(x); ky = nrm(y)
    return ((x[0] * y[0] - x[1] * y[1]) // S, (x[0] * y[1] + x[1] * y[0]) // S,
            (kx * y[2] + ky * x[2] + x[2] * y[2]) // S + 3)
def divInt(x, d): return (x[0] // d, x[1] // d, x[2] // d + 3)
def mulI(x): return (-x[1], x[0], x[2])
ONE = (S, 0, 0); ZERO = (0, 0, 0)
def ofRat(p, q): return (p * S // q, 0, 1)
PIB = (57952155664616982739, 0, 2)
def floorQ(q): return q.numerator // q.denominator
def ratBall(a, b): return (floorQ((a + b) / 2 * S), 0, floorQ((b - a) / 2 * S) + 2)
def reB(x): return (x[0], 0, x[2])
def imB(x): return (x[1], 0, x[2])
NT = 12
def expT(x, m):
    p = (ONE, ZERO)
    for j in range(m):
        p = (divInt(mul(p[0], x), j + 1), add(p[1], p[0]))
    return p
def expS(x):
    s = expT(x, NT)[1]
    return (s[0], s[1], s[2] + 1)
def sqI(j, e):
    for _ in range(j): e = mul(e, e)
    return e
def expOK(x, k):
    y = divInt(x, 2 ** k)
    return 8 * (nab(y[0]) + nab(y[1]) + y[2]) <= S
def expK(x, k): return sqI(k, expS(divInt(x, 2 ** k)))
FIVE3PI = mul(PIB, ofRat(5, 3))

DP = 12 * 2 ** 20
DL = 2 ** 20
def ivB(A, B, D): return ((A + B) * S // (2 * D), 0, (B - A) * S // (2 * D) + 2)
def boxOK(Ap, Bp, Al, Bl):
    if not (Ap <= Bp and Al <= Bl and 0 <= Ap and Bp <= 6 * 2 ** 20): return False
    if Al >= 0: s = True
    elif Bl <= 0: s = False
    else: return False
    P = mul(PIB, ivB(Ap, Bp, DP)); L = ivB(Al, Bl, DL)
    Lm = neg(L) if s else L
    if not expOK(mulI(P), 4): return False
    E1 = expK(mulI(P), 4); cphi = reB(E1); sphi = imB(E1)
    Y = mul(L, sphi); X = add(FIVE3PI, mul(L, cphi))
    for z in [Y, neg(Y), mulI(X), Lm]:
        if not expOK(z, 8): return False
    eY = expK(Y, 8); emY = expK(neg(Y), 8); EX = expK(mulI(X), 8); cX = reB(EX); sX = imB(EX)
    el = expK(Lm, 8); cb = (max(cphi[0] - cphi[2], 0), 0, 0)
    G = add(add(eY, eY), emY)
    t1 = mul(cb, G)
    t2 = mul(ofRat(3, 1), mul(cphi, cX))
    t3 = mul(sphi, sX)
    ch = divInt(add(eY, emY), 2)
    t4 = mul(ofRat(6, 5), mul(el, add(ch, neg(cX))))
    F = add(add(t1, neg(t2)), add(neg(t3), neg(t4)))
    return F[2] < F[0]

digits = []
leaves = 0
maxdepth = 0
def rec(ra, rb, la, lb, d):
    global leaves, maxdepth
    maxdepth = max(maxdepth, d)
    if (la < 0 < lb):
        digits.append(3)
        m = (la + lb) // 2
        rec(ra, rb, la, m, d + 1); rec(ra, rb, m, lb, d + 1); return
    if boxOK(ra, rb, la, lb):
        digits.append(1); leaves += 1; return
    if d > 60: raise SystemExit("too deep")
    # split the side with the larger relative effect (phi side measured in units of 1/20)
    if (rb - ra) * 20 * math.pi / DP > (lb - la) / DL:
        digits.append(2); m = (ra + rb) // 2
        rec(ra, m, la, lb, d + 1); rec(m, rb, la, lb, d + 1)
    else:
        digits.append(3); m = (la + lb) // 2
        rec(ra, rb, la, m, d + 1); rec(ra, rb, m, lb, d + 1)

def tree(box):
    """The base-4 chunks of the tree for one root box."""
    global digits, leaves
    digits = []; leaves = 0
    rec(*box, 0)
    chunks = []
    for i in range(0, len(digits), 60):
        v = 0
        for dgt in reversed(digits[i:i + 60]): v = v * 4 + dgt
        chunks.append(v)
    return leaves, chunks

# the eight root boxes: r in [1/12, 7/24], [7/24, 1/2]; lambda in [-20,-10], [-10,0], [0,10],
# [10,20] (units 1/(12*2^20) and 2^-20)
U = 2 ** 20
ROOTS = [(pa, pb, la, lb) for (pa, pb) in [(U, 7 * U // 2), (7 * U // 2, 6 * U)]
         for (la, lb) in [(-20 * U, -10 * U), (-10 * U, 0), (0, 10 * U), (10 * U, 20 * U)]]
if __name__ == "__main__":
    tot = 0
    for b in ROOTS:
        lv, ch = tree(b)
        tot += lv
        print("ROOT", *b, lv)
        print(" ".join(map(str, ch)))
    print("total leaves", tot, file=sys.stderr)
