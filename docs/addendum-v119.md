# Mock theta search: addendum v119 (the series U, V of Lemma P98: explicit formulas through the companion F(−T, −p), closed forms with Gaussian binomials, the local structure of the operator of order four; after a fifth note by another model, every identity checked; U(±1), V(±1) themselves grow with the tetrahedron, so the split F₁ = Ω₁U + Ω₀V hides a large cancellation)

Session of 4 Dec 2026 (Claude Fable 5.2 with Mario Klingemann). Another model (ChatGPT) continued the algebraic branch of v117 while v118 was written, and Mario Klingemann passed on its note. Its identities are correct; they are recorded as Lemma P100 with proofs. One of its interpretations, a link between the operator of order four and the tetrahedron, is not supported (§2). I added a measurement (Observation M24) that corrects a sentence of mine in v117.

**Independent check** (Claude Opus, 4 Dec 2026, `psi_star/v120/check_v115_120.py`, one script for v115–v120, own code from the text; nothing from the scripts there). Lemma P100 (i), (ii): U, V from the expressions in F(±T, ±p) equal the closed forms with Gaussian binomials in q, to T⁸ and exactly to p¹⁶⁰. Not checked: (iii), (iv), Observation M24, the paragraph on the factor of order one in open item 1.

Labels: **proved** (a complete argument is written here; nobody else has checked it; also verified exactly), **verified** (direct summation, 4000 bits), **derivation**, **interpretation**.

Notation of v117: q = p²; ω₀; a_n = ω₀(p^{n+1}) = X_n·a₀ + Y_n·a_{−1}; F(T, Y) = Σ_n (−T)ⁿpⁿ(p; q)_n·ω₀(Ypⁿ); F₁(T) = F(T, p) = Ω₁·U(T) + Ω₀·V(T) with Ω₀ = ω₀(1), Ω₁ = ω₀(p); L the operator of order four with L·U = 1, L·V = (p² − p)T; σ the shift T → pT. [N, m] is the Gaussian binomial coefficient in base q.

---

## 0. Summary

1. **U and V explicitly (Lemma P100 (i); proved).** U(T) = ½·[ω₀(−1)·F(T, p) + ω₀(1)·F(−T, −p)] and V(T) = ½·[ω₀(−p)·F(T, p) − ω₀(p)·F(−T, −p)]. The determinant of the system is the constant −2, by the Wronskian identity of Lemma P99 (i).
2. **Closed forms (Lemma P100 (ii); proved).** X_n = (−1)ⁿ·Σ_m p^{(n−2m)(n−2m+1)/2}·[n−m, m], and U(T) = Σ_{r,m≥0} T^{r+2m}·p^{r(r+3)/2+2m}·(p; q)_{r+2m}·[r+m, m]; likewise for Y_n and V.
3. **The operator L at T = 0 (Lemma P100 (iv); proved).** Its Newton polygon has the slopes 1/3 (length 3) and 1 (length 1), with the characteristic equations 1 + p²λ³ = 0 and μ = 1.
4. **Observation M24 (verified).** At p = −e^{−t} on rays tilted by α: log|U(±1)|, log|V(±1)| = (π²/6)·(cos α + (6/π²)·2Cl₂·sin|α|)/(4|t|) + …, to three or four digits for α = 0.6 to 1.4. So U(±1), V(±1) grow with the real exponent of (p; p²)∞ and with the tetrahedron at once, and the two terms of F₁ = Ω₁U + Ω₀V are each far larger than F₁.
5. **Assessment (§2).** The note's identity for four kernel values is Lemma P99 (i) of v118, found independently. Its proposed bridge, that the roots of 1 + p²λ³ = 0 explain the Clausen value, does not hold up: the roots are the cube roots of −p^{−2} for every p, also near p = +1, where there is no tetrahedron. The equation that does see the saddle point is the recurrence of the a_n.

---

## 1. Lemma P100

**Lemma P100 (proved).** After a note by another model.

- (i) F(−T, −p) = Σ_n (−T)ⁿpⁿ(p; q)_n·ã_n with ã_n = (−1)ⁿω₀(−p^{n+1}), the second solution of the recurrence of the a_n. Hence F(T, p) = ω₀(p)·U + ω₀(1)·V and F(−T, −p) = ω₀(−p)·U − ω₀(−1)·V, and

    U(T) = ½·[ω₀(−1)·F(T, p) + ω₀(1)·F(−T, −p)],  V(T) = ½·[ω₀(−p)·F(T, p) − ω₀(p)·F(−T, −p)].

- (ii) For n ≥ 0: X_n = (−1)ⁿ·Σ_{m=0}^{⌊n/2⌋} p^{(n−2m)(n−2m+1)/2}·[n−m, m]. For n ≥ 1: Y_n = (−1)^{n−1}·Σ_{m=0}^{⌊(n−1)/2⌋} p^{(n−2m)(n−2m+1)/2−1}·[n−1−m, m]. Hence

    U(T) = Σ_{r,m≥0} T^{r+2m}·p^{r(r+3)/2+2m}·(p; q)_{r+2m}·[r+m, m],  V(T) = −Σ_{r,m≥0} T^{r+2m+1}·p^{r(r+5)/2+2m+1}·(p; q)_{r+2m+1}·[r+m, m].

- (iii) The generating functions X(z) = Σ_{n≥0} X_n zⁿ, Y(z) = Σ_{n≥0} Y_n zⁿ satisfy (1 − z²)·X(z) + pz·X(pz) = 1 and (1 − z²)·Y(z) + pz·Y(pz) = z, and U(T), V(T) are the constant terms in z of X(z)·f(−pT/z), Y(z)·f(−pT/z), for |pT| < |z| < 1.
- (iv) Write L = Σ_{k=0}^{4} a_k(T)·σ^k with a₀ = 1 − p²T², a₁ = −p²T, a₂ = p³(1 + p²)T², a₃ = p³T, a₄ = −p⁶T². The orders of vanishing at T = 0 are 0, 1, 2, 1, 2, so the lower Newton polygon has an edge of slope 1/3 from k = 0 to k = 3 and an edge of slope 1 from k = 3 to k = 4. With σh/h ∼ λ·T^{−1/3} the terms k = 0, 3 give 1 + p²λ³ = 0; with σh/h ∼ μ/T the terms k = 3, 4 give μ³ − μ⁴ = 0. *(Clarified 23 Dec 2026: this sentence is the definition of the characteristic equation of an edge, that is the result of the formal substitution into the lowest terms. (iv) makes no statement about the asymptotic behaviour of actual solutions h of L; none is proved here, and none is used anywhere. So the content of (iv) is the coefficients, the two edges and the two polynomials, which is what the Lean statement `lemmaP100_iv` has.)*

Proof. (i) ω₀(−Y) = ω₀(−p²Y) − pY·ω₀(−pY) at Y = p^{n+1}, times (−1)ⁿ, is the recurrence for ã_n. In F(−T, −p) the n-th term is Tⁿpⁿ(p; q)_n·ω₀(−p^{n+1}) = (−T)ⁿpⁿ(p; q)_n·ã_n. Both a and ã are combinations of the fundamental solutions: a_n = X_n·a₀ + Y_n·a_{−1}, ã_n = X_n·ã₀ + Y_n·ã_{−1}, with ã₀ = ω₀(−p), ã_{−1} = −ω₀(−1). Summing against (−T)ⁿpⁿ(p; q)_n gives the two equations. Their determinant is −ω₀(p)ω₀(−1) − ω₀(1)ω₀(−p) = −2 by Lemma P99 (i) at Y = 1.

(ii) Put x_n = (−1)ⁿX_n, so x_{n+2} = x_n + p^{n+2}·x_{n+1}, x₀ = 1, x₁ = p. Let T(k) = k(k + 1)/2 and x′_n = Σ_m p^{T(n−2m)}[n−m, m]. Shifting m by one in x′_n, x′_{n+2} − x′_n = Σ_m p^{T(n+2−2m)}·([n+2−m, m] − [n+1−m, m−1]) = Σ_m p^{T(n+2−2m)}·q^m·[n+1−m, m], by [N, m] = [N−1, m−1] + q^m[N−1, m]. Since T(n + 2 − 2m) + 2m = T(n + 1 − 2m) + n + 2, this is p^{n+2}·x′_{n+1}; and x′₀ = 1, x′₁ = p. For Y_n the same computation with [n−1−m, m], and the initial values 1, p² of (−1)^{n−1}Y_n at n = 1, 2. Inserting into U = Σ (−T)ⁿpⁿ(p; q)_n X_n with n = r + 2m, and into V with n = r + 2m + 1, gives the double sums.

(iii) The recurrence X_{n+2} = X_n − p^{n+2}X_{n+1}, summed against z^{n+2} over n ≥ 0, with X₀ = 1, X₁ = −p: X(z) − 1 + pz = z²X(z) − pz(X(pz) − 1). For Y the same with Y₀ = 0, Y₁ = 1. The constant term: f(−pT/z) = Σ_n (p; q)_n(−pT)ⁿz^{−n}.

(iv) Read off; in the first case σ³h/h ∼ λ³p^{−1}T^{−1}, in the second σ^k h/h ∼ μ^k p^{−k(k−1)/2}T^{−k}. ∎

---

## 2. Assessment

- **The identity ω₀(p^m)ω₀(−p^{m+1}) + ω₀(−p^m)ω₀(p^{m+1}) = 2 of the note** is Lemma P99 (i) of v118 at Y = p^m, by the same argument; the two were found independently on the same morning.
- **The proposed bridge to the tetrahedron is not supported.** The note observes that at p = −e^{−t} the roots of 1 + p²λ³ = 0 tend to the cube roots of −1, among them e^{±iπ/3}, whose dilogarithms differ by 2i·Cl₂(π/3). But λ³ = −p^{−2} has these limits for p → +1 as well, and at p → 1 the sums have no tetrahedron (v115: the exponent there is real). The slopes at T = 0 describe the formal solutions of L near T = 0 other than U and V; nothing connects them to the growth of U(±1), V(±1) in p.
- **What does see the saddle point (derivation).** The recurrence a_n = a_{n+2} + p^{n+2}a_{n+1}. At p = −p₀ its solutions are the blocks A_n = W(i·p₀^{n+1}) and (−1)ⁿB_n, which satisfy A_n = A_{n+2} + i·p₀^{n+2}·A_{n+1}; for p₀ → 1 the characteristic equation is λ² + iλ − 1 = 0 with the roots e^{−iπ/6}, e^{−5iπ/6}. Their squares are e^{∓iπ/3}, the saddle points of v116 and of Theorem 122, in agreement with A_c ∝ e^{−iπc/3} and B_c ∝ e^{iπc/3}. At p → +1 the equation is λ² + λ − 1 = 0, the golden ratio, and λ² = (3 − √5)/2 is the real saddle point of ω₀ there.
- **U and V are not the right objects for step (R2) (Observation M24).** I wrote in v117 §2 that U(±1), V(±1) "must carry the real exponents". They carry more: by Observation M24 they grow like the product of (p; p²)∞ and a growing block. So in F₁ = Ω₁U + Ω₀V both terms are of the size exp((π²/6·cos α + 2·2Cl₂·sin|α|)/(4|t|)), while F₁ is of the size exp(max(…)) of v115: the leading parts cancel. Formula (i) suggests how: in U the products of two growing blocks presumably cancel between ω₀(−1)·F(T, p) and ω₀(1)·F(−T, −p), as they do in Lemma P99 (iii); this was not worked out. A bound for the bulk of the sum has to be organised differently.
- **The constant-term formula of (iii)** has the poles z = ±p^{−j} of X, Y on one side and z = −Tp^{2j+1} of f on the other. Whether exchanging them leads to a transformation was not examined.

**Observation M24 (verified by direct summation; not proved).** At p = −e^{−t}, t = r·e^{−iα}, the slope (6/π²)·4·d log|·|/d(1/r) between r = 0.005 and 0.0075 is, for each of U(1), U(−1), V(1), V(−1): 1.5217, 1.5880, 1.5124, 1.3860 at α = 0.6, 0.9, 1.2, 1.4, against cos α + (6/π²)·2Cl₂·sin α = 1.5221, 1.5883, 1.5125, 1.3860. At α = 0 it is 0.945, 1.016, 1.000, 0.996.

---

## 3. Numerics

`psi_star/v119/`, complete logs. `companion.py`: the closed forms of X_n, Y_n as polynomials for n ≤ 60; the formulas (i) and the double sums of (ii) as exact power series to p¹²⁰ at four values of T; the Newton polygon. `growth.py`: Observation M24.

---

## 4. Open

1. Whether L factorises into an operator of order three and one of order one, as its slopes suggest (the note proposes to try).

   **No factor of order one** (added 4 Dec 2026; `psi_star/v119/factor.py`, log `run_log_factor.txt`). A sixth note by the same model shows that L has no right and no left factor of order one with polynomial coefficients in T; I checked its coefficients of the Riccati identity and its adjoint operator, and they are correct. I then ran the search over all rational coefficients, with the algorithm of Abramov, Paule and Petkovšek for q-hypergeometric solutions (**from memory** for its completeness; my implementation): a factor of order one is a solution h with h(pT)/h(T) = z·(a(T)/b(T))·c(pT)/c(T), a a factor of the lowest coefficient, b of the shifted highest one, c a polynomial. For L the only admissible cases are b = T with z = ±1, and they need a polynomial c of degree D with p^{2D} = p^{−3} or p^{−5}, or have a non-vanishing highest coefficient; for the adjoint, z = ±p and p^{2D} = p^{−1} or p^{−3}. So there is none (**verified**, given the algorithm, for p not a root of unity). The slopes 1/3, 1/3, 1/3, 1 of Lemma P100 (iv) therefore do not come from a factorisation of L into orders three and one. Not examined: factors of order two. The same note withdraws the link between 1 + p²λ³ = 0 and the tetrahedron (§2).

2. The growth of U, V at p → +1 and at other cusps; a proof of Observation M24.
3. The constant-term formula of Lemma P100 (iii) as a starting point for a transformation.

---

## 5. Scripts

`psi_star/v119/companion.py` (log `run_log.txt`), `psi_star/v119/growth.py` (log `run_log_growth.txt`).
