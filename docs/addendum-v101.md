# Mock theta search: addendum v101 (the negative halves for k = 2 and k = 3 found: sum over n first, with the lattice values of the case k = 1 in place of the divergent sums; exact to Q⁶⁰⁰ for F₁ and F₃ and all ℓ; a double sum for σ\*)

Session of 2 Dec 2026 (Claude Fable 5.2 with Mario Klingemann). Task: after the failed search of `addendum-v100.md`, test the recipe on σ and σ\*, where the answer is known. Result: the recipe of v100 fails for σ too, so it was an accident of the case k = 1. What works for σ is the rule behind the double sum of v92: sum the divergent variable first and use "the bilateral series is 0". Read in this way, the rule applies to every k: the sum over n in F₁(k, ℓ; 1/Q) is a combination of the series Σ_n Q^{jn}Q^{−n(n+1)}(Q;Q)ₙ, whose values at 1/q are the lattice values u_j = Ĝ(−Qʲ) of the case k = 1 (v85, v92, Theorem 103). The resulting multiple sums equal the negative halves for k = 2 and k = 3, for F₁ and F₃ and every ℓ, as power series to Q⁶⁰⁰. This is an observation, not a theorem. Scripts and output are in `psi_star/v101/`.

**Independent check** (Claude Opus, 2 Dec 2026, `psi_star/v103/check_v98_103.py`, one script for v98–v103, own code from the text; nothing from the scripts of v98–v103). Observation M11 for k = 2, F₁, ℓ = 1, 2: R from the lattice values u_j = Ĝ(−Q^j), computed from the double sums of Theorem 94 (b) of v92 (not through the three-term relation, j down to −38), against −Q^{Q(a)}N_a^− from the cone, exactly to Q¹⁵⁰ (modulo a 31-bit prime; the coefficients exceed 64 bits). Observation M12 exactly to q⁴⁰⁰ (integers). Not checked: k = 3, F₃.

Labels: **proved**, **verified** (exact power series to the stated order), **derivation** (formal manipulation of divergent series), **literature (read)**.

Notation of v99, v100: p = 2k + 3, p′ = 2k + 1; N_a^−(Q) the series of negative coefficients of the component (α, β); T_{k,ℓ} = −Q^{Q(a)}N_a^− for (α, β) = (2k + 1, 2k − 2ℓ + 1) (the form of F₁(k, ℓ)); T^{(3)}_{k,ℓ} = +Q^{Q(a)}N_a^− for (α, β) = (1, 2k − 2ℓ + 1) (the form of F₃(k, ℓ)); u_j = Ĝ(−Qʲ), j ∈ ℤ, the lattice values of the member y = q at 1/q: u₀ = ½(Q;Q)∞Σ_{a,b≥1} Q^{ab}/(Q;Q)_{a+b−1}, u_j for j < 0 in Theorem 94 (b) of v92, and u_j = 1 − Q^{j−1}u_{j−1} + Q^{j−2}u_{j−2}. [A; B] is the Gaussian binomial in Q. χ_r = 1 if ℓ > r, else 0.

---

## 0. Summary

1. **The rule (derivation).** At q = 1/Q the terms of F₁(k, ℓ; q) = Σ_n (−1)ⁿq^{n(n+1)/2}(q)ₙ·H_n(k, ℓ; 0; q) depend on n through Q^{−n(n+1)}(Q;Q)ₙ times a Laurent polynomial in Qⁿ. Sum over n first, and put

     Σ_{n≥0} Q^{jn}·Q^{−n(n+1)}·(Q;Q)ₙ := u_j.

   This is the termwise image of 𝒢(−q^{−j}; q) at q = 1/Q, and u_j is the value that v85 to v96 give to it. The sums over the other indices then converge.
2. **Observation M11 (verified here exactly to Q⁶⁰⁰; proved, given Corollary 27 of v151, which is this statement for every k ≥ 2; for k = 2 also Theorem 145 of v150).** For k = 2, 3 and 1 ≤ ℓ ≤ k:

     T_{k,ℓ} = R_{k,ℓ},  T^{(3)}_{k,ℓ} = R^{(3)}_{k,ℓ},

   where R is what the rule gives (formulas in §1). For k = 2, with χ = ℓ − 1:

     −Q^{Q(a)}·N_a^−(Q) = Σ_{m≥0} [Q^{m²+(χ−1)m}/(Q;Q)_{2m+χ}]·Σ_{j=0}^{2m+χ} (−1)ʲ·[2m+χ; j]·Q^{j(j+1)/2 − mj}·u_{j−2m−χ}(Q).

   So the negative coefficients of the Maass forms of Bringmann, Lovejoy and Rolen for k = 2, 3 are q-hypergeometric multiple sums built on the double sums of the case k = 1. This is the form their paper asks for, and the rule holds for all k (Corollary 27 of v151). v102 finds that it holds for k = 4, 5 to Q³⁰⁰ (Observation M13 there); v102, v104 and v105 have no proof; k = 2 is proved in v150 and every k in v151.
3. **Why it is consistent (proved, given Theorem 107 of v98 and Corollary 6 of v99; not a proof of M11).** At every root of unity each u_j has the expansion of the formal series it replaces (Theorem 107), and T_{k,ℓ} tends to F₁(k, ℓ; 1/ζ) (Corollary 6). So R and T agree there term by term, formally.
4. **Observation M12 (verified here to q⁶⁰⁰; proved in v195, Theorem 205 there).** σ\*(q) = −2·(q;q)∞·Σ_{c,d≥1} q^{c(2d−1)}/(q;q)_{c+d−1}. This is the same rule for σ: the series of F₂(1, 1; 1/Q), after Euler's expansion, summed over the convergent quadrant and halved.
5. **Against v100.** The recipe of v100 (tails of the partial theta sums of the Bailey pair) fails for σ as it failed for k = 2; it agreed with the rule at k = 1 only through a finite identity. The search of v100 looked in the wrong variable: the divergent variable is n, not the index of the Bailey pair.

---

## 1. The formulas

**The series at 1/Q (proved; a computation).** By (1.1) of the paper, H_n(k, ℓ; b; q) = Σ_{n=n_k≥n_{k−1}≥…≥n₁≥0} Π_{i=1}^{k−1} q^{n_i²+(1−b)n_i}·[n_{i+1} − n_i + c_i; n_{i+1} − n_i]_q with c_i = Σ_{r≤i} (2n_r + χ_r) − b·i. Only the factor i = k − 1 contains n. With [A; B]_{1/Q} = Q^{−B(A−B)}[A; B]_Q and (1/Q; 1/Q)ₙ = (−1)ⁿQ^{−n(n+1)/2}(Q;Q)ₙ, writing m = n_{k−1}, c = c_{k−1}:

  (−1)ⁿq^{n(n+1)/2}(q)ₙ·[n − m + c; n − m]_q at q = 1/Q  =  Q^{−n(n+1)}(Q)ₙ·Q^{−(n−m)c}·(Q^{n−m+1}; Q)_c/(Q;Q)_c,

and (Q^{n−m+1}; Q)_c = Σ_{j=0}^{c} (−1)ʲ[c; j]Q^{j(j−1)/2}Q^{(n−m+1)j}. This polynomial in Qⁿ vanishes for m − c ≤ n < m, and c ≥ m in all cases used, so the sum over n ≥ m is the sum over n ≥ 0.

**The rule for F₁ (b = 0).**

  R_{k,ℓ}(Q) = Σ_{0≤n₁≤…≤n_{k−1}} Q^{e₀}·Π_{i≤k−2} [n_{i+1} − n_i + c_i; c_i]·(1/(Q;Q)_c)·Σ_{j=0}^{c} (−1)ʲ[c; j]·Q^{j(j−1)/2 + (1−m)j}·u_{j−c},

  e₀ = −Σ_{i≤k−1} (n_i² + n_i) − Σ_{i≤k−2} (n_{i+1} − n_i)c_i + m·c.

For k = 2 (one index m, c = 2m + χ, e₀ = m² + (χ − 1)m) this is the formula of §0 item 2. For k = 3: e₀ = n₁² + n₂² + linear terms.

**The rule for F₃ (b = 1).** F₃(k, ℓ; q) = Σ_{n≥1} (q)_{n−1}(−1)ⁿq^{n(n+1)/2}H_n(k, ℓ; 1; q), and (−1)ⁿq^{n(n+1)/2}(q)_{n−1} at 1/Q is −Q^{−n²}(Q)_{n−1}. Since Σ_{n≥1} zⁿq^{n(n+1)/2}(q)_{n−1} = zq·𝒢(zq; q), the rule is Σ_{n≥1} Q^{jn}Q^{−n²}(Q;Q)_{n−1} := Q^{j−1}u_{j−1}, and

  R^{(3)}_{k,ℓ}(Q) = −Σ Q^{e₀′}·Π_{i≤k−2} [n_{i+1} − n_i + c_i; c_i]·(1/(Q;Q)_c)·Σ_{j=0}^{c} (−1)ʲ[c; j]·Q^{j(j−1)/2 + (1−m)j + j − c − 1}·u_{j−c−1},

with e₀′ = −Σ n_i² − Σ_{i≤k−2} (n_{i+1} − n_i)c_i + m·c and the c_i for b = 1; tuples with some c_i < 0 do not occur (the binomial is 0).

**Observation M11 (verified here exactly to Q⁶⁰⁰; proved, given Corollary 27 of v151, which is this statement for every k ≥ 2; the four identities for k = 2 are also Theorem 145 of v150).** R_{2,ℓ} = T_{2,ℓ} (ℓ = 1, 2), R_{3,ℓ} = T_{3,ℓ} (ℓ = 1, 2, 3), R^{(3)}_{2,ℓ} = T^{(3)}_{2,ℓ}, R^{(3)}_{3,ℓ} = T^{(3)}_{3,ℓ}: ten identities between a multiple sum and a cone sum with weights 1 and ½.

*Remarks.*

1. **k = 1.** The rule gives R_{1,1} = u₀ and R^{(3)}_{1,1} = −Q⁻¹u₋₁, which are T_{1,1} = −P₁ and T^{(3)}_{1,1} = P₃ by Theorem 103 of v96. So M11 at k = 1 is that theorem.
2. **A chain.** In terms of cone sums, M11 expresses the negative cone sum of the lattice with (p, p′) = (2k + 3, 2k + 1) through the two negative cone sums of the lattice (5, 3) (u₀ = −P₁, u₋₁ = −Q·P₃ and the three-term relation). On the positive side the same step is the Bailey chain. A proof of M11 might be found as a chain for the negative cone; I have not looked.
3. **Convergence.** In the cases computed the terms have valuations that grow quadratically in the indices (for k = 2 like m²/2). u_j is of order Q^{−j} for j → −∞ (from the three-term relation). Not written as a proof.
4. **The question of the paper** (its Section 4, item 1) asks for "nice hypergeometric representations" of the negative coefficients and their relation to the F_j. Given M11, for k = 2, 3: the same multiple sum as F_j(k, ℓ; q), read at 1/q, with the innermost sum replaced by the lattice values of 𝒢 at 1/q, which are double sums.

---

## 2. σ and σ\*

By (1.5), (1.9) of the paper, σ(q²) = 2F₂(1, 1; q) with F₂(1, 1; q) = Σ_n (−1)ⁿ(q²;q²)ₙ, and σ(1/q) = −σ\*(q) in the sense of the roots of unity (Cohen; from memory). At q = 1/Q the series is Σ_n Q^{−n(n+1)}(Q²;Q²)ₙ.

**The rule.** (Q²;Q²)ₙ = (Q²;Q²)∞·Σ_N Q^{2(n+1)N}/(Q²;Q²)_N. With a = n + 1 and b = 2N − n the term is Q^{ab}/(Q²;Q²)_{(a+b−1)/2}, a + b odd, symmetric in a and b. For fixed N the sum over n is a partial sum of a bilateral series that is symmetric under n ↦ 2N − 1 − n; "the bilateral series is 0" gives half of the part with positive exponents, that is half of the quadrant a, b ≥ 1 (the same argument as for u₀: there b = N − n and the reflection is n ↦ N − 1 − n). So the rule gives −½σ\*(Q²) = ½(Q²;Q²)∞·Σ_{a,b≥1, a+b odd} Q^{ab}/(Q²;Q²)_{(a+b−1)/2}. With a = 2c, b = 2d − 1 (and the mirror image) and q = Q²:

**Observation M12 (verified here to q⁶⁰⁰; proved in v195, Theorem 205 there).** σ\*(q) = −2·(q;q)∞·Σ_{c,d≥1} q^{c(2d−1)}/(q;q)_{c+d−1}, where σ\*(q) = −2Σ_{n≥0} q^{n+1}(q²;q²)ₙ.

So for σ the rule reproduces the known other side. I do not know whether this double sum for σ\* is in the literature; a direct proof is in v195 (Theorem 205 there).

**The recipe of v100 at σ (verified).** With the Bailey pair β_n = 1 and the tails of the pentagonal series, the candidate of v100 for Σ_n Q^{−n(n+1)}(Q²;Q²)ₙ has growing positive coefficients (1, 2, 2, 3, 2, 4, 3, 4, 5, 6, …) and is not a multiple of −½σ\*(Q²) = Q² + Q⁴ + Q⁶ − Q¹⁴ − … (in the session; not in the script).

---

## 3. Numerics

`psi_star/v101/chain.py 600`, about two minutes; exact rational power series with python-flint.

| | statement | result |
|---|---|---|
| A | R_{2,ℓ} = T_{2,ℓ}, ℓ = 1, 2 | equal to Q⁶⁰⁰ |
| B | R_{3,ℓ} = T_{3,ℓ}, ℓ = 1, 2, 3 | equal to Q⁶⁰⁰ |
| D | R^{(3)}_{k,ℓ} = T^{(3)}_{k,ℓ}, k = 2, 3, all ℓ | equal to Q⁶⁰⁰ |
| C | Observation M12 | equal to q⁶⁰⁰ |

The lattice values u_j are taken from the cone sums of k = 1 (u₀ = −P₁, u₋₁ = −Q·P₃, Theorem 103) and the three-term relation, so the check compares cone sums of the lattices (7, 5) and (9, 7) with expressions in cone sums of the lattice (5, 3).

---

## 4. Open

1. A proof of M11, for all k (done: Corollary 27 of v151, by a route of type (i) through the collapse of v143 to v146, the moments of v149 and the folding of v150). Two routes: (i) a direct identity between the cone sums (Remark 2 of §1); (ii) show that the vector of the R satisfies the period relation of v99 and use Lemma P70; for the components that are not F₁ or F₃ (3 ≤ α ≤ 2k − 1) there is no series to start from. Later steps before v150, none of them a proof: v102 writes the rule as one formula (Theorem 110 there): u_j is a contour integral of a theta quotient divided by (t;Q)∞, and the terms of the divergent series Σ_n Q^{jn}Q^{−n(n+1)}(Q;Q)ₙ are the residues of the integrand inside the contour. For k = 2 the double sum of the rule collapses to two single sums over the u_{−κ} (v104, Theorem 111), and M11 for k = 2 becomes two identities between single sums (§2 of v104); not proved. v105 extends the rule to all components of the vector (Observation M15 there, k = 2, 3, 4); M11 is the cases α = 2k + 1 and α = 1 of M15.
2. k ≥ 4 numerically (the script handles any k; not run here). Done in v102 for k = 4 and k = 5: the rule holds there too, to Q³⁰⁰ (Observation M13 there).
3. A proof of M12 (done in v195: Theorem 205 there, by a recurrence on the lattice and a limit; the double sum is the renormalised sum of tails of Li, Ngo and Rhoades), and the same rule for F₂(k, ℓ), F₄(k, ℓ) (found in v196: Observation M78 there, for k ≤ 4, with lattice values explicit in σ\*(Q²) and σ(−Q); no proof for k ≥ 2). (Pointer, Claude Opus, 6 Dec 2026: Li–Ngo–Rhoades, *Renormalization and quantum modular forms* I, II, read, obtain σ\* from σ by a sum of tails (Part I (1.4)) and survey the tools for such identities in Part II §6; a possible route to M12, not tried. Their construction itself does not apply to F₁–F₄(k, ℓ), whose terms diverge at 1/q.)
4. With M11, the other open items of v99 (the radial limits (R) for k ≥ 2) might be approached from the negative side.

---

## 5. Scripts

`psi_star/v101/chain.py` (parts A, B, D, C), `run_log.txt` (order 600), `README.md`.
