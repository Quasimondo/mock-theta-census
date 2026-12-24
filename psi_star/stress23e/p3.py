"""Round 23e, Priority 3 (part): v245 Lemma P332 (Choi's double sums) against the definitions of phi10, psi10 to q^5000,
in both forms of the lemma (the double sum and the norm cone). Exact integers. Own code (p1.py series)."""
import time, math
import p1

T0 = time.time()


def pr(s):
    print(s, flush=True)


def main(N=5001):
    ph, ps = p1.phi10_psi10(N)
    th4 = p1.theta4(N)
    L1 = p1.mul(th4, ph, N); L2 = p1.mul(th4, ps, N)
    # double sums: (sum_{a,b>=0} - sum_{a,b<0}) (-1)^{a+b} q^{a^2+3ab+b^2+a+b}  (and q * ... with 2a+2b)
    D1 = [0] * N; D2 = [0] * N
    for a in range(0, 200):
        for b in range(0, 200):
            e1 = a * a + 3 * a * b + b * b + a + b
            e2 = a * a + 3 * a * b + b * b + 2 * a + 2 * b + 1
            s = (-1) ** (a + b)
            if e1 < N:
                D1[e1] += s
            if e2 < N:
                D2[e2] += s
    for a in range(-1, -200, -1):
        for b in range(-1, -200, -1):
            e1 = a * a + 3 * a * b + b * b + a + b
            e2 = a * a + 3 * a * b + b * b + 2 * a + 2 * b + 1
            s = (-1) ** (a + b)
            if 0 <= e1 < N:
                D1[e1] -= s
            if 0 <= e2 < N:
                D2[e2] -= s
    # norm cones: x^2 - 5y^2 = 4(5n +- 1), x > 0, |5y| < x
    C1 = [0] * N; C2 = [0] * N
    for x in range(1, 2 * math.isqrt(20 * N) + 10):
        ymax = (x - 1) // 5
        for y in range(-ymax, ymax + 1):
            v = x * x - 5 * y * y
            if v % 4 == 0:
                m = v // 4
                if (m - 1) % 5 == 0 and (m - 1) // 5 < N:
                    C1[(m - 1) // 5] += (-1) ** (x // 5)
                if (m + 1) % 5 == 0 and 0 <= (m + 1) // 5 < N:
                    C2[(m + 1) // 5] += (-1) ** (x // 5)
    f = lambda A, B: next((i for i in range(N) if A[i] != B[i]), None)
    pr("  v245 Lemma P332 (to q^%d): theta4 phi10 = double sum: %s; = norm cone: %s; theta4 psi10 = double sum: %s; = norm cone: %s   [%.0f s]" % (
        N - 1, f(L1, D1), f(L1, C1), f(L2, D2), f(L2, C2), time.time() - T0))
    pr("   (None = no difference; the double sums use |a|, |b| < 200, enough for exponents < %d)" % N)


if __name__ == "__main__":
    pr("== 23e.3 Lemma P332 ==")
    main()


def p331(Dmax=1000000):
    H12 = p1.H12_table(Dmax)
    bad = 0; cnt = 0; nonint = 0
    for D in range(11, Dmax + 1):
        if D % 60 not in (11, 59):
            continue
        y = 1
        while 15 * y * y < D:
            h = H12[D - 15 * y * y]
            cnt += 1
            if h % 12:
                nonint += 1
            elif (h // 12) % 2:
                bad += 1
            y += 2
    pr("  v244 Lemma P331: H(D - 15y^2) even for D = 11, 59 mod 60, odd y, D <= %d: %d cases, %d odd, %d non-integral   [%.0f s]" % (
        Dmax, cnt, bad, nonint, time.time() - T0))


if __name__ == "__main__":
    p331()
