"""Addendum v114: the second solution of the recurrence of v113 and the remainder in that normalisation (python-flint, exact power series in p to p^200).

   F(y)  = sum_{r>=0} y^r p^(r^2+r)/(p^3;p^2)_r                      (v113; entire in y)
   Ft(y) = -(1-p) sum_{k>=1} y^(-k) p^(k(k-1)) / (-p/y; p^2)_k       (power series in 1/y; the second solution)
 1. Ft satisfies the recurrence Ft(y) = (1-p) + p(1+yp) Ft(yp^2) (at y = +-p^(-s-2), s = 0, 1, 2)
 2. Ft(1) = -(1-p) nu(p),  Ft(1/p) = -(1-p)(phi(p) - 1)             (third order mock theta functions nu, phi)
 3. Lemma P95: F - Ft = (1-p) j(-y p^2; p^2) / ((p;p^2)_inf (-p/y;p^2)_inf) at y = 1, 1/p, -1, -1/p, that is
       nu(p) + nu(-p) = 2 (-p^2;p^2)^2 (p^2;p^2) / (p^2;p^4),      phi(p) + 2 psi(p) = (-p;p^2)^2 (p^2;p^2) / ((p;p^2)(-p^2;p^2)),
       F(-1) = Ft(-1),      F(-1/p) - Ft(-1/p) = (1-p)(p;p^2)_inf
 4. G(eps) = alpha_eps H(eps) + beta_eps H(eps/p) + G'(eps),  H = F - Ft,  G'(eps) = sum_s w_s Ft(eps p^(-s))
 5. the new remainders G'(1), G'(-1): first coefficients (not identified)

python3 second.py        (about a minute)
"""
from flint import fmpz_series, ctx
N = 200
ctx.cap = N
p = fmpz_series([0, 1], N); one = fmpz_series([1], N); zero = fmpz_series([0], N)
def P(e, c=1): return c*p**e if 0 <= e < N else zero
def geo(e): return one/(one - p**e) if e < N else one
def eq(a, b): return all(a[i] == b[i] for i in range(N))
inv_s = [one]
for s in range(1, 80): inv_s.append(inv_s[-1]*geo(2*s))
inv_r = [one]
for r in range(1, 40): inv_r.append(inv_r[-1]*geo(2*r + 1))
w = [P(s*(s + 1)//2)*inv_s[s] for s in range(80)]
def F(eps, k): return sum((P(r*r + r + k*r, eps**r)*inv_r[r] for r in range(40)), zero)                 # F(eps p^k), k >= -1
def invpoch(sg, base, step, n):                                                                          # 1/prod_{i<n} (1 + sg p^(base + step i))
    r = one
    for i in range(n):
        if base + step*i < N: r = r/(one + sg*p**(base + step*i))
    return r
def Ft(eps, s):                                                                                          # Ft(eps p^(-s)), s >= 0
    return -(one - p)*sum((P(s*k + k*(k - 1), eps**k)*invpoch(eps, s + 1, 2, k) for k in range(1, 40)), zero)
def qinf(sg, base, step):                                                                                # prod_{i>=0} (1 + sg p^(base + step i))
    r = one; e = base
    while e < N: r = r*(one + sg*p**e); e += step
    return r
ok = True
def report(name, good):
    global ok
    ok = ok and good; print("   %-88s %s" % (name, "holds" if good else "FAILS"))
print("1. the recurrence for Ft")
report("p^s Ft(eps p^(-s-2)) = p^s (1-p) + (p^(s+1) + eps) Ft(eps p^(-s)),  eps = +-1, s = 0, 1, 2",
       all(eq(P(s)*Ft(eps, s + 2), P(s)*(one - p) + (P(s + 1) + eps*one)*Ft(eps, s)) for eps in (1, -1) for s in (0, 1, 2)))
print("2. the values")
nu_pos = sum((P(n*(n + 1))*invpoch(1, 1, 2, n + 1) for n in range(20)), zero); nu_neg = sum((P(n*(n + 1))*geo(1)*inv_r[n] for n in range(20)), zero)
phi3 = sum((P(n*n)*invpoch(1, 2, 2, n) for n in range(20)), zero); psi3 = sum((P(n*n)*geo(1)*inv_r[n - 1] for n in range(1, 20)), zero)
report("Ft(1) = -(1-p) nu(p)", eq(Ft(1, 0), -(one - p)*nu_pos)); report("Ft(1/p) = -(1-p)(phi(p) - 1)", eq(Ft(1, 1), -(one - p)*(phi3 - one)))
print("3. Lemma P95")
pp2, pp1 = qinf(-1, 2, 2), qinf(-1, 1, 2)
H1 = (one - p)*2*qinf(1, 2, 2)**2*pp2/(pp1*qinf(1, 1, 2)); Hp = (one - p)*qinf(1, 1, 2)**2*pp2/(pp1*qinf(1, 2, 2))
report("F(1) - Ft(1) = (1-p) 2 (-p^2;p^2)^2 (p^2;p^2)/((p;p^2)(-p;p^2))", eq(F(1, 0) - Ft(1, 0), H1))
report("nu(p) + nu(-p) = 2 (-p^2;p^2)^2 (p^2;p^2)/(p^2;p^4)", eq((one - p)*(nu_pos + nu_neg), H1))
report("F(1/p) - Ft(1/p) = (1-p) (-p;p^2)^2 (p^2;p^2)/((p;p^2)(-p^2;p^2))", eq(F(1, -1) - Ft(1, 1), Hp))
report("phi(p) + 2 psi(p) = (-p;p^2)^2 (p^2;p^2)/((p;p^2)(-p^2;p^2))", eq((one - p)*(phi3 + 2*psi3), Hp))
report("F(-1) = Ft(-1)", eq(F(-1, 0), Ft(-1, 0))); report("F(-1/p) - Ft(-1/p) = (1-p)(p;p^2)_inf", eq(F(-1, -1) - Ft(-1, 1), (one - p)*pp1))
print("4. the decomposition")
rem = {}
for eps in (1, -1):
    Gfull = zero
    for r in range(40):
        for s in range(80):
            e = r*r + r - r*s + s*(s + 1)//2
            if 0 <= e < N: Gfull += eps**r*P(e)*inv_r[r]*inv_s[s]
    Gp = sum((w[s]*Ft(eps, s) for s in range(0, 40)), zero); rem[eps] = Gp
    alpha = sum((P(l*l + 2*l, eps**l)*qinf(eps, 1, 2)/qinf(eps, 2*l + 1, 2)*inv_s[2*l] for l in range(20)), zero)
    beta = sum((P(l*l + 3*l + 1, eps**l)*qinf(eps, 2, 2)/qinf(eps, 2*l + 2, 2)*inv_s[2*l + 1] for l in range(20)), zero)
    H0, Hm = (H1, Hp) if eps == 1 else (zero, (one - p)*pp1)
    report("eps = %2d: G(eps) = alpha H(eps) + beta H(eps/p) + G'(eps)" % eps, eq(Gfull, alpha*H0 + beta*Hm + Gp))
print("5. the new remainders")
print("   G'(1) :", [int(rem[1][i]) for i in range(44)])
print("   G'(-1):", [int(rem[-1][i]) for i in range(44)])
print("all hold" if ok else "FAILURE")
