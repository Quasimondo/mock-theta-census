# Mock theta search: addendum v100 (a first search for a q-hypergeometric form of the negative halves at k = 2: not found here, found in v101 by another rule; the recipe that gives the double sum at k = 1 from the Bailey pair of the paper fails at k = 2)

Session of 2 Dec 2026 (Claude Fable 5.2 with Mario Klingemann). Task: open item 1 of `addendum-v99.md`: generalise the double sum of v92, which is the negative half for k = 1 (Theorem 103 of v96), to k = 2. No formula was found. This addendum records the target series, one recipe that reproduces the case k = 1 exactly and fails for k = 2, and two repairs of it that were tested and fail. Scripts and output are in `psi_star/v100/`.

**Independent check** (Claude Opus, 2 Dec 2026, `psi_star/v103/check_v98_103.py`, one script for v98–v103, own code from the text; nothing from the scripts of v98–v103). The targets T₂,₁, T₂,₂ of §0 item 1, from my own cone sums, begin as printed. The negative searches were not repeated.

Labels: **proved**, **verified** (exact power series to the stated order), **derivation** (formal manipulation of divergent series), **not found**.

Notation of v99. T_{k,ℓ}(Q) = −Q^{Q(a)}·N_a^−(Q) for the component (α, β) = (2k + 1, 2k − 2ℓ + 1): by Corollary 6 of v99 it tends to F₁(k, ℓ; 1/ζ) at every root of unity, and T_{1,1} = −P₁ = ½(Q;Q)∞·Σ_{a,b≥1} Q^{ab}/(Q;Q)_{a+b−1}. p′ = 2k + 1.

---

## 0. Summary

1. **The targets (verified, from the cone sums).** T_{2,1} = Q − Q³ + ½Q⁴ + Q⁶ + ½Q⁸ + Q⁹ + ½Q¹⁰ − Q¹³ − Q¹⁵ − ½Q¹⁶ − Q¹⁷ + 2Q¹⁸ − …, and T_{2,2} = −½Q + (3/2)Q³ + Q⁵ + Q⁸ − Q⁹ + Q¹⁰ − Q¹¹ + Q¹² + …. T_{2,1}/(Q;Q)∞ has no negative coefficient up to Q⁴⁶ (as T_{1,1}/(Q;Q)∞, which is Σ′Q^{ab}/(Q;Q)_{a+b−1}); T_{2,2}/(Q;Q)∞ begins with −½Q − ½Q².
2. **The formal series (derivation).** Inserting the Bailey pair of Bringmann, Lovejoy and Rolen (their Lemma 3.1) at the base 1/Q:

     F₁(k, ℓ; 1/Q) "=" Σ_{r≥0} Q^{−kr²−(k+1)r}·(1 − Q^{2r+1})·θ_r(Q)·c_r(Q),

   with θ_r = Σ_{|ν|≤r} (−1)^ν Q^{(p′ν² + (2k−2ℓ+1)ν)/2}, the partial sums of a theta series, and c_r = Σ_{n≥r} Qⁿ(Q;Q)ₙ/((Q;Q)_{n−r}(Q;Q)_{n+r+1}), a convergent series that does not depend on k or ℓ. The sum over r diverges.
3. **k = 1 (verified to Q⁴⁶; it follows from Theorem 95 (i) of v92 and a finite identity that is verified, not proved).** Replacing θ_r by minus its tail τ_r = Σ_{|ν|>r} gives twice the negative half:

     T_{1,1} = −½·Σ_{r≥0} Q^{−r²−2r}·(1 − Q^{2r+1})·c_r(Q)·τ_r(Q).

   This is Theorem 95 (i) of v92 in another form.
4. **k = 2 (not found).** The same expression, cand_{2,ℓ} = −Σ_r Q^{−2r²−3r}(1 − Q^{2r+1})c_rτ_r, is not a multiple of T_{2,ℓ}: its coefficients are positive and grow (1, 1, 0, 2, 0, 3, 0, 3, 2, 4, …), those of T are bounded. Two repairs fail as well: (a) T − cand is not the full theta series times a factor independent of ℓ, although the two quotients are close; (b) no weights depending only on the offset |ν| − r and the sign of ν reproduce T (least squares over 20 such pieces: residual 3.5, against 10⁻¹² for k = 1). Found in v101 by a different rule (Observation M11 there).
5. **What remains as a guide.** Corollary 6 of v99 is a sharp test for any candidate, and for the vector the period relation has only one solution (Lemma P70 of v93 with W₂), so a candidate that passes the test at all orders is the negative half.

---

## 1. The formal series

Lemma 3.1 of the paper: (α_n, β_n) is a Bailey pair relative to q with β_n = H_n(k, ℓ; 0; q) and α_n = ((1 − q^{2n+1})/(1 − q))·q^{(k+1)n²+kn}·Σ_{|ν|≤n} (−1)^ν q^{−(p′ν² + (2k−2ℓ+1)ν)/2}. So for every n, H_n = (1 − q)·Σ_{r≤n} α_r/((q)_{n−r}(q)_{n+r+1}), an identity of rational functions, which may be read at q = 1/Q. With (1/Q; 1/Q)_m = (−1)^m Q^{−m(m+1)/2}(Q;Q)_m:

  H_n(k, ℓ; 0; 1/Q) = Q⁻¹·Σ_{r=0}^{n} Q^{(n+1)² − kr² − (k+1)r}·(1 − Q^{2r+1})·θ_r(Q)/((Q)_{n−r}(Q)_{n+r+1})  (proved, given Lemma 3.1 of the paper; checked at Q = 0.37 for k = 2, ℓ = 1, 2, n ≤ 4 to 10⁻³⁰ in the session).

Since F₁(k, ℓ; 1/Q) = Σ_n Q^{−n(n+1)}(Q)ₙ·H_n(k, ℓ; 0; 1/Q) termwise (a divergent series; in the sense of v98 it is the expansion of T at every root of unity), exchanging the sums gives the series of §0 item 2. The inner sum over n converges; the outer one does not, because θ_r tends to the full theta series θ_∞ = (Q;Q)∞·(a Rogers–Ramanujan-type product for the modulus p′) and Q^{−kr²} grows.

**k = 1.** Here H_n = 1 and θ_∞ = (Q;Q)∞. Writing θ_r = θ_∞ − τ_r in the finite identity: 1 = (Q)∞·κ_n − Σ_r K(n, r)τ_r with K(n, r) = Q^{(n+1)²−(r+1)²}(1 − Q^{2r+1})/((Q)_{n−r}(Q)_{n+r+1}) and κ_n = Σ_{r≤n} K(n, r). The finite identity (Q)ₙ·κ_n = Σ_{N≤n} Q^{(n+1)N}/(Q)_N (verified for n ≤ 8 to Q⁴⁶; not proved here) turns Theorem 95 (i) of v92, 2T_{1,1} = Σ_n Q^{−n(n+1)}[(Q)ₙ − (Q)∞Σ_{N≤n} Q^{(n+1)N}/(Q)_N], into

  2T_{1,1} = Σ_n Q^{−n(n+1)}(Q)ₙ·[1 − (Q)∞κ_n] = −Σ_n Q^{−n(n+1)}(Q)ₙ·Σ_{r≤n} K(n, r)·τ_r = −Σ_r Q^{−r²−2r}(1 − Q^{2r+1})·c_r·τ_r.

So at k = 1 the rule is: in the formal series, replace the partial theta sums by minus their tails, and halve. The factor ½ is the same as in ½·Σ_{a,b≥1}: the convergent part gives twice the value.

---

## 2. k = 2

With the same rule, cand_{2,ℓ} = −Σ_r Q^{−2r²−3r}(1 − Q^{2r+1})·c_r·τ_r, where now τ_r are the tails of Σ_ν (−1)^ν Q^{(5ν²+3ν)/2} = (Q)∞·H(Q) for ℓ = 1 and of Σ_ν (−1)^ν Q^{(5ν²+ν)/2} = (Q)∞·G(Q) for ℓ = 2 (G, H the Rogers–Ramanujan functions). The series converge (the exponents grow like r²/2).

- **Not proportional.** cand_{2,1} = Q + Q² + 2Q⁴ + 3Q⁶ + 3Q⁸ + 2Q⁹ + 4Q¹⁰ + …; among the non-zero coefficients up to Q⁴⁶ the quotient cand/T takes 25 different values (22 for ℓ = 2).
- **Repair (a): a multiple of the full theta series.** Formally F₁ = θ_∞·Σ_r w_rc_r + cand with a divergent sum that does not depend on ℓ. If T = θ_∞·U + cand with a regularised U, then (T − cand)/θ_∞ would be the same for ℓ = 1 and ℓ = 2. The two series are 0, 0, −1, −2, −3.5, −3.5, −6.5, −8.5, −14.5, −18, −26, −32, −49, … and 0, −½, −1, −1, −3.5, −3, −7.5, −8.5, −13.5, −19, −25.5, −34.5, −49, …: close (in the first 16 coefficients the difference stays below 3 while the terms reach 100), not equal.
- **Repair (b): weights by offset.** Let P_{d,s} be the part of the triple sum with ν = s·(r + d), s = ±1. For k = 1, T = −½·Σ_{d≥1,s} P_{d,s}, and a least-squares fit over −3 ≤ d ≤ 6 returns exactly these weights (residual 2·10⁻¹²). For k = 2 the same fit has residual 3.5 (ℓ = 1) and 4.0 (ℓ = 2). A fit of the difference of the two quotients of (a) by such pieces also fails (in the session).

*What this suggests.* At k = 1 the second quadratic form of the lattice is trivial (p′ = 3: θ_∞ = (Q)∞ and the Andrews–Gordon vector for the modulus 3 has one component). At k = 2 it is not, and the near-equality in (a) says that most of T − cand is the full theta series times one function, with a remainder of the size of a theta function. So the right rule probably has a boundary term, as the closed form of v85 had (a theta function of weight ½ from the boundary of the cone), and a regularised value of the divergent sum Σ_r Q^{−2r²−3r}(1 − Q^{2r+1})c_r. I have no candidate for either.

---

## 3. Numerics

`psi_star/v100/search.py`, about one minute; exact rational power series to Q⁴⁶.

| | statement | result |
|---|---|---|
| A | T_{1,1}, T_{2,1}, T_{2,2} and their quotients by (Q;Q)∞ | §0 item 1 |
| B | cand_{1,1} = 2T_{1,1} | holds to Q⁴⁶ |
| B | cand_{2,ℓ} against T_{2,ℓ} | not proportional (25 and 22 different quotients) |
| C | (Q)ₙκ_n = Σ_{N≤n} Q^{(n+1)N}/(Q)_N, n ≤ 8 | holds to Q⁴⁶ |
| D | (T − cand)/θ_∞ for ℓ = 1, 2 | §2 (a) |
| E | least squares by offset pieces | k = 1: weights −½ for d ≥ 1, residual 2·10⁻¹²; k = 2: residual 3.5, 4.0 |

---

## 4. Open

1. The negative halves for k ≥ 2 in q-hypergeometric form. Ideas not tried: (i) a z-family around F₁(2, ℓ; q) (deform the two summation variables of the double sum Σ(−1)ⁿq^{n(n+1)/2}(q)ₙ·Σ_m q^{m²+m}[n+m; n−m]) and its system of q-difference equations at 1/q, with the rule of v85; (ii) the forms (iv), (v) of Theorem 95 of v92 (partial sums of the Rogers–Ramanujan series at 1/Q, weighted), which may generalise to partial sums of the Andrews–Gordon series for the modulus 2k + 3 at 1/Q with weights from the modulus 2k + 1. Found in v101 (Observation M11 there), by a different rule. The divergent variable is n, not the index r of the Bailey pair: summing over n first and using the lattice values u_j of the case k = 1 gives the negative halves for k = 2, 3 exactly to Q⁶⁰⁰.
2. A proof of the finite identity of §1. By v101, the agreement of the recipe at k = 1 is this finite identity.
3. σ and σ\* (F₂, F₄), where the answer is known and the same recipe can be tested. Tested in v101: the recipe of this addendum fails for σ too.

---

## 5. Scripts

`psi_star/v100/search.py` (parts A to E), `run_log.txt`, `README.md`.
