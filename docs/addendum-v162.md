# Mock theta search: addendum v162 (d1243, the second generator of the class of d1151, by the diagonal method: (1 − q)·d1243 = Θ·f + 4R with f the third-order mock theta function, R a sum of tails, and Θ a sum over a cone of pairs of triangular numbers, not a theta function; so d1243 is of another kind than d1151 = θ₄·f + 4R)

Session of 7 Dec 2026 (Claude Fable 5.2 with Mario Klingemann). After `addendum-v161.md`. Task: open item 2 of v161: what is d1243, by the method of `docs/d1151-identity.md`.

**Independent check** (Claude Opus, 7 Dec 2026, `psi_star/v162/check_v162.py`, own code; nothing from `d1243.py`; exact series below q²²⁰; 2 seconds). (A), (B), (U); S_d = (−1)^d(f − 2P_d) for d ≤ 10; **Theorem 153** (a), (b) for d ≤ 6 with the formula for g, (c), (d), each against d1243 computed as the double sum (identified in `census2/cands2.json`). Θ: the first terms, largest coefficient 8 below q²⁰⁰, and 12 for Θ − 4ψϑ_p, as stated. Remark 5: ChatGPT's (7) holds (r ≤ 4, s ≤ 3); its (8) fails as printed at every tested (r, s) and holds with −2/(−q)_{r−1} (r ≥ 1), −4 (r = 0). The proof was read line by line: (a) through m = n + d; (A), (B), (U); the iteration in (b); the difference that gives (c); the regrouping of the cone in (d). No gap. **Proof read by ChatGPT (7 Dec 2026, passed on by Mario Klingemann):** the written argument of Theorem 153, line by line: (A), (B), (U), parts (a) to (d), the indices and boundary rows d = 0, 1 of the cone sum, the formula for R, and the justification in ℤ[[q]]; no error and no missing step found. It did not run `d1243.py`, so this is a check of the proof and not of the numerics. An earlier note of ChatGPT of the same day (passed on by Mario Klingemann, written in parallel) has the diagonal form (a) and two relations of the sums T_d(j); it is checked in §2, Remark 5: one relation is correct, the other has a wrong boundary term. The note stops before T_d(1); part (b) of the theorem is the step it asks for.

**Stress test (round 21)** (Gemini Neon (high), 11 Dec 2026; `docs/psi-star-stress-test-v21_neon.md`, standalone script `psi_star/v175/stress_v21_neon.py`): nothing violated, no gap in the proof. **Theorem 153** (a)–(d), `(A)`, `(B)`, `(U)`, `S_d = (−1)^d(f − 2P_d)` (`d ≤ 14`), the `g` formula, and Remark 5 (ChatGPT (7) and corrected (8)) verified as exact `flint.fmpz_series` to `q³⁵⁰`, confirming `max|Θ| < 200 = 8` and `max|Θ − 4ψϑ_p| < 200 = 12`.

Labels: **proved** (a complete argument is written here), **proved, given …**, **verified** (exactly, to the stated order), **interpretation**.

Notation: (−q)_n = (−q; q)_n. X = d1243 = Σ_{m,n≥0} q^{m²−mn+n²+m+n}/((−q)_m(−q)_n) (= 𝔉(2, 2) of v161). For d, j ≥ 0

    T_d(j) = Σ_{n≥0} q^{n²+(d+j)n}/((−q)_n (−q)_{n+d}),      S_d = T_d(0),   f = S₀,   g = T₀(1),   h = T₀(2).

f = Σ q^{n²}/(−q)_n² is Ramanujan's third-order mock theta function. P_d = Σ_{k=0}^{d−1} (−1)^k/(−q)_k, and S_d = (−1)^d·(f − 2P_d) (`docs/d1151-identity.md`, steps 2 and 3). t_j = j(j + 1)/2; ϑ_p = Σ_{j≥0} (−1)^j q^{t_j} (a partial theta function); ψ(q) = Σ_{j≥0} q^{t_j}.

---

## 0. Summary

**Theorem 153 (proved, given S_d = (−1)^d(f − 2P_d) of `docs/d1151-identity.md`; §1).**

(a) X = T₀(2) + 2·Σ_{d≥1} q^{d²+d}·T_d(2).

(b) T_d(1) = Σ_{i>d} q^{(i−d−1)(i+d)/2}·S_i for every d ≥ 0. In particular g = Σ q^{n²+n}/(−q)_n² = −ϑ_p·f − 2·Σ_{i≥1} (−1)^i q^{i(i−1)/2}·P_i.

(c) (1 − q)·X = 4 − f − 2g + 4·Σ_{d≥1} q^{d²}/(−q)_{d−1} − 2·Σ_{d≥1} q^{d²}·(T_{d−1}(1) + T_d(1)).

(d) (1 − q)·X = Θ·f + 4R, with

    Θ = −1 + 2·Σ_{j,d≥0} ([j > d] + [j ≥ d − 1])·(−1)^j·q^{t_j+t_d} = 1 − 2q − 2q² + 4q³ + 2q⁴ − 2q⁶ − 4q⁷ − …,
    R = 1 + b₀ + Σ_{d≥1} q^{d²}·(1/(−q)_{d−1} + b_{d−1} + b_d),      b_d = Σ_{i>d} (−1)^i q^{(i−d−1)(i+d)/2}·P_i.

**What it says.** d1151 = θ₄·f + 4R₁₁₅₁: every diagonal is ±f plus a finite sum, and the signs add up to the theta function θ₄. For d1243 every diagonal is again a combination of f and finite sums, but the coefficients add up to Θ, a sum over a cone in the lattice of pairs (j, d), with coefficients up to 8 below q²⁰⁰. This is a series of false theta type and not the theta function of a lattice (interpretation; nothing about its modular behaviour is proved). So the second generator of the class is f times a series of false theta type, plus tails: it is not of the mixed mock modular form of d1151.

**By-product.** g = Σ q^{n²+n}/(−q)_n², the companion of f under the shift of the linear term, is the partial theta function ϑ_p times −f, plus tails.

---

## 1. Proof

**The relations of the diagonal sums (proved).** For d, j ≥ 0:

    (A)  T_d(j + 1) + T_d(j) = 2/(−q)_d + q^{1+d+j}·T_{d+1}(j + 1),
    (B)  q^d·T_d(j + 1) + T_d(j) = T_{d−1}(j + 1)        (d ≥ 1),
    (U)  f + 2g + (1 − q)·h = 4.

*Proof.* (A): the left side is the sum with the extra factor 1 + qⁿ; (1 + qⁿ)/(−q)_n = 1/(−q)_{n−1} for n ≥ 1 and 2 for n = 0; then n → n + 1. (B): the left side is the sum with the extra factor 1 + q^{n+d}, and (1 + q^{n+d})/(−q)_{n+d} = 1/(−q)_{n+d−1}. (U): Σ q^{n²}(1 + qⁿ)²/(−q)_n² = 4 + Σ_{n≥1} q^{n²}/(−q)_{n−1}² = 4 + q·h. ∎

*Proof of the theorem.* (a) Put m = n + d: m² − mn + n² + m + n = n² + (d + 2)n + d² + d; the terms with m > n and with m < n are equal.

(b) By (B) with j = 0, T_{d−1}(1) = S_d + q^d·T_d(1). Iterating, T_d(1) = Σ_{i=d+1}^{I} q^{e(i)}S_i + q^{e(I+1)}T_I(1) with e(i) = (d + 1) + … + (i − 1) = (i − d − 1)(i + d)/2, and e(I + 1) → ∞. For d = 0 and S_i = (−1)^i(f − 2P_i): Σ_{i≥1} (−1)^i q^{i(i−1)/2} = −ϑ_p.

(c) By (B) with j = 1 at d and (A) with j = 1 at d − 1: T_{d−1}(2) = q^dT_d(2) + T_d(1) and T_{d−1}(2) + T_{d−1}(1) = 2/(−q)_{d−1} + q^{d+1}T_d(2). The difference is q^d(1 − q)·T_d(2) = 2/(−q)_{d−1} − T_{d−1}(1) − T_d(1) for d ≥ 1. With (a) and (1 − q)h = 4 − f − 2g from (U) this is (c).

(d) By (b), T_d(1) = a_d·f − 2b_d with a_d = Σ_{i>d} (−1)^i q^{(i−d−1)(i+d)/2}. So the coefficient of f in (c) is −1 − 2a₀ − 2Σ_{d≥1} q^{d²}(a_{d−1} + a_d), and the rest is 4(1 + b₀ + Σ_{d≥1} q^{d²}(1/(−q)_{d−1} + b_{d−1} + b_d)). Now q^{d²}a_d = Σ_{i>d} (−1)^i q^{t_{i−1}+t_{d−1}} and q^{d²}a_{d−1} = Σ_{i≥d} (−1)^i q^{t_{i−1}+t_d}. With j = i − 1 the three contributions are 2Σ_{j≥0} (−1)^j q^{t_j} (from a₀; this is d = 0 with j ≥ 0), 2Σ_{d'≥0} Σ_{j>d'} (−1)^j q^{t_j+t_{d'}} (from q^{d²}a_d, d' = d − 1) and 2Σ_{d≥1} Σ_{j≥d−1} (−1)^j q^{t_j+t_d}; the first and the third together are 2Σ_{d≥0} Σ_{j≥d−1, j≥0}. ∎

Verified exactly to q²⁰⁰ (`psi_star/v162/d1243.py`): (A), (B), (U), S_d = (−1)^d(f − 2P_d) for d ≤ 8, and (a) to (d) each separately.

---

## 2. Remarks

1. **What did not work.**

   | # | What was tried | Test and outcome | What it means |
   | --- | --- | --- | --- |
   | (i) | A form of d1243 like that of d1151: a theta function times f, plus tails. | The coefficient of f is the cone sum Θ; its coefficients reach 8 below q²⁰⁰ and it has the shape 4ψ(q)·ϑ_p − 1 plus partial sums. | In the basis f, tails the answer is a series of false theta type. |
   | (ii) | Keeping g as a second basic function: (1 − q)X = −4ψ(q)·g + Θ′·f + tails, by the recursion of (b) run backwards. | The coefficient of g is the theta function −4ψ(q), but Θ′ = Θ − 4ψ(q)ϑ_p is no simpler (coefficients up to 12 below q²⁰⁰). | No choice between f and g makes both coefficients theta functions. |

2. **Why the two generators differ (interpretation).** For d1151 the diagonal exponent is n² + dn, and S_d + S_{d+1} = 2/(−q)_d closes on itself: all diagonals are ±f plus finite sums. For d1243 the exponent is n² + (d + 2)n. The relations (A), (B) reduce it to the sums T_d(1), and these are infinite combinations of the S_i (part (b)). The infinite combinations are where the cone comes from.

3. **The census verdict.** d1243 is of R type with the exponent 1/24 at the roots of orders 2 and 4 (v160). The exponent is that of f, as the formula shows. A statement about the exact law of (1 − q)X would need the behaviour of Θ at these roots, which is not studied here.

4. With Corollary 32 of v161, every census member of the class of d1151 is now written by f (third order), f₀, f₁ (fifth order), the theta function θ₄, the cone sum Θ, and sums of tails.

5. **The first note of ChatGPT (7 Dec), checked.** Its (6) is part (a). Its (7), T_r(s) + T_{r+1}(s) = 2/(−q)_r − (1 − q^s)·q^{r+1}·T_{r+1}(s + 1), is correct (verified to q²⁰⁰ for r ≤ 4, s ≤ 3; it follows from (A) and (B)). Its (8), (q^{r+s−1} − q^r)·T_r(s) = T_r(s − 2) − 1 + (1 + q^r)·T_r(s − 1), is not correct: the term −1 must be −2/(−q)_{r−1} for r ≥ 1 (and −4 for r = 0); the two agree only in the constant term for r = 1. With this correction and (B), its (9) is the relation used in the proof of (c). The note names T_r(1) as the object to attack and does not have (b).

6. **A suggestion from ChatGPT's proof reading.** The difference between d1151 and d1243 is one of closure: the recurrence of the diagonals of d1151 closes after two steps, that of d1243 needs an infinite iteration, and the cone is what the iteration leaves. It proposes to look at this closure first in the other classes without saddle volume.

---

## 3. Open

1. A check of this addendum by the second instance.
2. Is there a combination of X, D and the fifth-order pieces whose coefficient of f is a theta function? (A search over the module of v161 was not made.)
3. The behaviour of Θ and of R near roots of unity; is Θ a false theta function in a known family (a sum over a cone of a binary form)?
4. The other three classes without saddle volume (v161, open item 3).
5. No search of the literature was made, in particular for the formula for g.

## Scripts

`psi_star/v162/d1243.py` with `run_log.txt`; `psi_star/v162/README.md`.
