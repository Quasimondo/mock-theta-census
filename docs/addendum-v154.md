# Mock theta search: addendum v154 (Observation M33 proved for every κ, and with it Observation M34 (b): the q-Hermite moments of Θ·E·S are 2u_{−κ} + π_κ, and Π(z) = E(z)·(S(z) + L(sz) + L(s/z)); the moments of each term of S satisfy a two-term relation in κ, which gives the moments in closed form, Q^κ·Σ_l (Q)_l Q^{l+1} H_{κ+l}(1); the two starting values are the double sums of Lemma P80 of v102)

Session of 6 Dec 2026 (Claude Fable 5.2 with Mario Klingemann). After `addendum-v153.md`. Task: a proof of Observation M33 of v147, which was an open item of v147 to v153.

**Independent check** (Claude Opus, 6 Dec 2026, `psi_star/v154/check_v154.py`, own code from the text; nothing from `moments.py`; 41 seconds). The moments are computed by a second method: at fixed Q (0.3 and 0.15) as integrals over |z| = 1 by the trapezoid rule (512 points, double precision; the integrands are analytic on an annulus around the circle), not as Laurent series in z. From the definition of the moments: y^{(−1)}_κ = Q^κ; **Lemma P145** (i), (ii), (iii) and the case n = 0 for n ≤ 5, κ ≤ 11; **Theorem 149** (the moments of ½Θ·E·S against 2u_{−κ} + π_κ, with the lattice values from the cone sums of k = 1 and the three-term relation) for κ ≤ 11; Theorem 144 and **Corollary 29 (a)** in the moment form for κ ≤ 11, and (a) pointwise at four points of |z| = 1 at Q = 0.05, where the series of Π converges (error 3·10⁻¹²). Exactly, as series below Q³⁰⁰: (H1) to (H4); the Rogers–Szegő solution of the homogeneous (R2) in Step C for n ≤ 6 (for n = 0 it is η); **Lemma P146** (ii) for the closed form v_κ, κ ≤ 40; the double sums of Lemma P80 against the cone sums; **Lemma P147**; Theorem 149 in the closed form v_κ = 2u_{−κ} + π_κ for κ ≤ 40; Corollary 29 (b). Pointwise: the simple fractions of §6 Remark 4 (w_i computed with 400 digits, since they are small differences times Q^{−i(i+1)}) and the q-Gauss form of Remark 3 for n ≤ 4. Controls (each fails as it should): ρ_n with one power of (Q)_n; π_κ with h_κ in place of 1 + h_κ; u in place of 2u; w_i without the −1. The proofs were read line by line: P145 (i); the substitution of Step A (checked through the moments, not symbolically); Step B; Step C, including the order argument for n ≥ 1 (ord x^{(n)}_κ ≥ κ from (F2) against ord δ_κ = (1 − n)κ) and the constant c₀ = −(Q)∞ for n = 0 from κ → ∞; the Euler sum in P146 (i); the summation by parts in P146 (ii); the q-binomial step and the reindexing in P147; the recurrence in the proof of Theorem 149; Corollary 29 (a) through the moments and v148 §1. No gap found. Two slips of my own, both in the numerics: computed in double precision, the w_i of Remark 4 overflow; and the first full run was killed because the cached Gaussian binomials were not truncated.

**Stress test (round 20)** (Gemini Neon (high), 10 Dec 2026; report `docs/psi-star-stress-test-v20_neon.md`, script `psi_star/v158/stress_v20_neon.py`): **nothing violated; no gap in the proofs read** (all 5 results read line by line and tested independently via both exact Laurent series and 50-dps contour quadrature). `Lemma P145` (i)–(iii) & `n = 0`; `Lemma P146` (i), (ii); `Lemma P147` extended to **`Q⁴⁵⁰`**; `Theorem 149` (closed form `v_κ = 2u_{−κ} + π_κ` extended to **`κ ≤ 50` below `Q³⁰⁰`**, plus 180-node contour quadrature on `|z| = 1` at `Q = 0.25` to max err **`1.77 × 10⁻⁵⁴`**); `Corollary 29` ((a) pointwise at 4 points of `|z| = 1`, `Q = 0.05`, to max err **`7.74 × 10⁻⁴⁰`**; (b) exact to `Q³⁰⁰`).

Labels: **proved** (a complete argument is written here), **proved, given …**, **classical**, **verified**, **derivation** (a computation that uses a formula quoted from memory or from an excerpt), **literature (excerpt)**, **interpretation**.

Notation of `docs/blr-components-theorems-v1.md` §0.2 and of v147 to v149: u_j the lattice values of k = 1 (u₀ = −P₁, u₋₁ = −Q·P₃ with the negative cone sums P₁ = 𝒩⁻_{(3,1)}, P₃ = 𝒩⁻_{(1,1)} of k = 1; u_{−κ−2} = Q^{κ+2}(u_{−κ} − 1) + Q·u_{−κ−1}); [A; B] the Gaussian binomial coefficient; s = Q^{1/2}; H_κ(z) = Σ_m [κ; m]z^{κ−2m}, with (z + z⁻¹)H_κ = H_{κ+1} + (1 − Q^κ)H_{κ−1}; Θ(z) = (Q)∞(z²; Q)∞(z⁻²; Q)∞, CT[½Θ·H_κ·H_λ] = δ_{κλ}(Q)_κ; E(z) = 1/((sz; Q)∞(s/z; Q)∞) = Σ_κ s^κH_κ(z)/(Q)_κ; L(x) = Σ_{n≥1} γ_n xⁿ; S(z) = Σ_{n≥0} (Q)_n·Q^{n+1}/((sz; Q)_{n+1}(s/z; Q)_{n+1}); u′_{−κ} = Q^{κ/2}·CT[½Θ(z)E(z)S(z)H_κ(z)]; h_κ = Σ_m [κ; m]Qᵐ; the polynomials π_κ (π₀ = 0, π₁ = Q, π_{κ+2} = Q^{κ+2}π_κ + Q·π_{κ+1} + Q^{κ+2}(1 + h_κ)); Π(z) = Σ_κ H_κ(z)·Q^{−κ/2}π_κ/(Q)_κ. New here:

- H_m = H_m(1) = Σ_j [m; j] (H₀ = 1, H₁ = 2, H₂ = 3 + Q), and η_κ = Q^κ·H_κ.
- For n ≥ −1:   𝓔_n(z) = E(z)/((sz; Q)_{n+1}(s/z; Q)_{n+1}), so 𝓔₋₁ = E and E·S = Σ_{n≥0} (Q)_nQ^{n+1}·𝓔_n;   y^{(n)}_κ = Q^{κ/2}·CT[½Θ·𝓔_n·H_κ];   x^{(n)}_κ = Qⁿ·y^{(n)}_{κ+1} − y^{(n)}_κ.
- ρ_n = (Q)∞/(Q)_n² for n ≥ 0.
- v_κ = Q^κ·Σ_{l≥0} (Q)_l·Q^{l+1}·H_{κ+l}.

---

## 0. Summary

1. **Theorem 149 (proved, given Lemma P80 of v102; §4).** For every κ ≥ 0

       Q^{κ/2}·CT[½·Θ(z)·E(z)·S(z)·H_κ(z)] = 2u_{−κ} + π_κ.

   This is Observation M33 of v147 for every κ. Lemma P80 of v102 is used for the two starting values only (it is proved in v102, with Theorem 103 of v96 for u₀ = −P₁ and u₋₁ = −Q·P₃, and gives the lattice values u₀ and u₋₁ as double sums with a factor (Q)∞).
2. **Corollary 29 (proved, given Theorem 149 and Theorem 144 of v149; §4).** Π(z) = E(z)·(S(z) + L(sz) + L(s/z)). This is Observation M34 (b) of v148. Also, for every κ ≥ 0,

       2u_{−κ} = Q^κ·Σ_{l≥0} (Q)_l·Q^{l+1}·H_{κ+l}(1) − π_κ,

   and E(z)·S(z) = Σ_κ H_κ(z)·s^κ/(Q)_κ·Σ_l (Q)_lQ^{l+1}H_{κ+l}(1).
3. **Lemma P145 (proved; §1, §2).** The moments of the single terms of S. For n ≥ 0 and κ ≥ 0: (i) y^{(n−1)}_κ = (1 + Q^{2n+1})y^{(n)}_κ − Q^{n+1}(1 − Q^κ)y^{(n)}_{κ−1} − Qⁿy^{(n)}_{κ+1}; (ii) Qⁿ·y^{(n)}_{κ+1} − y^{(n)}_κ = −((Q)∞/(Q)_n²)·Q^κ·H_κ(1); (iii) y^{(n)}_κ = ((Q)∞/(Q)_n²)·Q^κ·Σ_{l≥0} Q^{(n+1)l}·H_{κ+l}(1).
4. **Lemma P146 (proved; §3).** u′_{−κ} = v_κ = Q^κ·Σ_l (Q)_lQ^{l+1}H_{κ+l}(1), and v_{κ+2} = Q^{κ+2}(v_κ + h_κ − 1) + Q·v_{κ+1}.
5. **Lemma P147 (proved, given Lemma P80 of v102; §3).** v₀ = 2u₀ and v₁ = 2u₋₁ + Q.
6. **What happens (interpretation; §6 Remark 2).** S came from the divergent series that solves the three-term relation formally (v147 §2). Each term of it stands for a sequence Q^{−nκ}, which would satisfy Qⁿy_{κ+1} − y_κ = 0. The true moments of the term satisfy this relation with a right side, a multiple of Q^κH_κ(1); so one two-term relation per term replaces the three-term relation, and the sum over the terms can be carried out. The correction polynomials π_κ come from these right sides: the source h_κ − 1 of the recurrence of the moments is the sum of them.
7. **Remarks with partial status (§6).** Lemma P145 (iii) is, through Carlitz's extension of the q-Mehler formula, the q-Gauss sum (derivation; Remark 3). S is a sum of simple fractions whose coefficients contain the partial sums of the pentagonal series (Remark 4; proved as Lemma P154 of v158). What did not work is in Remark 1.

What this changes: the line v147 to v149 has no open observation left about the moments. The lattice values of k = 1 at the indices −κ are the q-Hermite moments of −½·E·(L(sz) + L(s/z)) (Theorem 144), the moments of ½·E·S are 2u_{−κ} + π_κ (Theorem 149), and the generating function of the π_κ is E·(S + L(sz) + L(s/z)) (Corollary 29).

---

## 1. The terms of S and their moments

*Facts used (classical, or from v148, v149).*

- (F1) 𝓔_n is a power series in s; the coefficient of s^m is a symmetric Laurent polynomial in z with exponents ≡ m mod 2 and of absolute value ≤ m (every factor is 1/(1 − sQⁱz^{±1})).
- (F2) CT[Θ·z^N·H_κ] = 0 if |N| < κ or N ≢ κ mod 2 (Lemma P126 of v149). With (F1): y^{(n)}_κ is a power series in Q, and ord y^{(n)}_κ ≥ κ.
- (F3) y^{(−1)}_κ = Q^κ (E = Σ_κ s^κH_κ/(Q)_κ and the orthogonality).
- (F4) E·S = Σ_{n≥0} (Q)_nQ^{n+1}𝓔_n converges coefficientwise in s, so u′_{−κ} = Σ_{n≥0} (Q)_nQ^{n+1}·y^{(n)}_κ.
- (H1) H_{m+1} = 2H_m − (1 − Q^m)H_{m−1} (the three-term relation of the H_κ(z) at z = 1).
- (H2) H_{m+1} − H_m = h_m, and (H3) h_{m+1} − h_m = Q^{m+1}·H_m (the two forms of the q-Pascal rule, [m+1; j] = [m; j−1] + Qʲ[m; j] = [m; j] + Q^{m+1−j}[m; j−1], summed over j, the second one with the weight Qʲ).
- (H4) h_m ≡ 1/(Q)∞ modulo Q^{m+1}: [m; j] ≡ 1/(Q)_j modulo Q^{m−j+1} and Σ_j Qʲ/(Q)_j = 1/(Q)∞ (Euler).

**Lemma P145 (proved).** Let n ≥ 0 and κ ≥ 0.

(i) y^{(n−1)}_κ = (1 + Q^{2n+1})·y^{(n)}_κ − Q^{n+1}(1 − Q^κ)·y^{(n)}_{κ−1} − Qⁿ·y^{(n)}_{κ+1} (for κ = 0 the middle term is absent).

(ii) x^{(n)}_κ = Qⁿ·y^{(n)}_{κ+1} − y^{(n)}_κ = −ρ_n·η_κ = −((Q)∞/(Q)_n²)·Q^κ·H_κ(1).

(iii) y^{(n)}_κ = ρ_n·Q^κ·Σ_{l≥0} Q^{(n+1)l}·H_{κ+l}(1).

For n = 0: y^{(0)}_κ = Q⁻¹·(1 − (Q)∞·h_κ).

*Proof of (i).* (1 − sQⁿz)(1 − sQⁿ/z)·𝓔_n = 𝓔_{n−1}, that is 𝓔_{n−1} = (1 + Q^{2n+1})𝓔_n − sQⁿ(z + z⁻¹)𝓔_n. Multiply by ½Θ·H_κ and take the constant term; (z + z⁻¹)H_κ = H_{κ+1} + (1 − Q^κ)H_{κ−1} gives s^κ·CT[½Θ𝓔_n·sQⁿ(z + z⁻¹)H_κ] = Qⁿ·y^{(n)}_{κ+1} + Q^{n+1}(1 − Q^κ)·y^{(n)}_{κ−1}. ∎

The proof of (ii) is in §2. *Proof of (iii), given (ii).* By (ii), Q^{n(κ+1)}y^{(n)}_{κ+1} − Q^{nκ}y^{(n)}_κ = −ρ_n·Q^{(n+1)κ}H_κ. Sum this from κ to K − 1 and let K → ∞: Q^{nK}y^{(n)}_K has the order ≥ (n + 1)K by (F2), so Q^{nκ}y^{(n)}_κ = ρ_n·Σ_{j≥κ} Q^{(n+1)j}H_j. For n = 0: y^{(0)}_κ = (Q)∞·Σ_{j≥κ} QʲH_j = (Q)∞·Q⁻¹·Σ_{j≥κ} (h_{j+1} − h_j) by (H3), and this is Q⁻¹(1 − (Q)∞h_κ) by (H4). ∎

---

## 2. The two-term relation

Write y_κ for y^{(n)}_κ and x_κ for x^{(n)}_κ. By (F3), x^{(−1)}_κ = Q⁻¹·Q^{κ+1} − Q^κ = 0.

**Step A: the relation (R2).** For n ≥ 0 and κ ≥ 0:

    (R2)   Q^{n−1}·x^{(n)}_{κ+1} = (1 + Q^{2n})·x^{(n)}_κ − Q^{n+1}(1 − Q^κ)·x^{(n)}_{κ−1} − x^{(n−1)}_κ.

By the definition of x: y_{κ+1} = Q^{−n}(x_κ + y_κ), y_{κ+2} = Q^{−n}x_{κ+1} + Q^{−2n}(x_κ + y_κ), y_{κ−1} = Qⁿy_κ − x_{κ−1}. Put this into (i) at κ + 1 and at κ:

    Q^{n−1}·y^{(n−1)}_{κ+1} = Q^{2n}·x_κ − Q^{n−1}·x_{κ+1} + Q^{2n+κ+1}·y_κ,
    y^{(n−1)}_κ = −x_κ + Q^{n+1}(1 − Q^κ)·x_{κ−1} + Q^{2n+κ+1}·y_κ.

(First line: Q^{n−1}[(1 + Q^{2n+1})Q^{−n}(x_κ + y_κ) − Q^{n+1}(1 − Q^{κ+1})y_κ − Qⁿ(Q^{−n}x_{κ+1} + Q^{−2n}(x_κ + y_κ))]; the terms Q⁻¹(x_κ + y_κ) cancel. Second line: (1 + Q^{2n+1})y_κ − Q^{n+1}(1 − Q^κ)(Qⁿy_κ − x_{κ−1}) − (x_κ + y_κ).) The difference of the two lines is x^{(n−1)}_κ, and y_κ drops out. This is (R2).

**Step B: η solves (R2) with the factor (1 − Qⁿ)².** By (H1), η_{κ+1} = 2Q·η_κ − Q²(1 − Q^κ)·η_{κ−1}. Hence

    (1 + Q^{2n})·η_κ − Q^{n+1}(1 − Q^κ)·η_{κ−1} − Q^{n−1}·η_{κ+1} = (1 + Q^{2n} − 2Qⁿ)·η_κ = (1 − Qⁿ)²·η_κ.

So if x^{(n−1)}_κ = −ρ_{n−1}η_κ for every κ, then −ρ_nη_κ with ρ_n = ρ_{n−1}/(1 − Qⁿ)² satisfies (R2).

**Step C: the solutions of the homogeneous relation.** (R2) determines x^{(n)}_{κ+1} from x^{(n)}_κ, x^{(n)}_{κ−1} and x^{(n−1)}_κ, so two solutions for the same x^{(n−1)} differ by c·δ_κ, where c does not depend on κ and δ is the solution of Q^{n−1}δ_{κ+1} = (1 + Q^{2n})δ_κ − Q^{n+1}(1 − Q^κ)δ_{κ−1} with δ₀ = 1. This is δ_κ = Q^{(1−n)κ}·Σ_j [κ; j]·Q^{2n(κ−j)}: the Rogers–Szegő polynomials D_κ = Σ_j [κ; j]tʲu^{κ−j} satisfy D_{κ+1} = (t + u)D_κ − tu(1 − Q^κ)D_{κ−1} (classical; Lemma P128 of v149), here with t = 1, u = Q^{2n}. For n ≥ 1 the lowest term of δ_κ is Q^{(1−n)κ}, with the coefficient 1 (the term j = κ).

**n ≥ 1, by induction on n.** Suppose x^{(n−1)} = −ρ_{n−1}η (for n = 1 this is the case n = 0 below). By Steps B and C, x^{(n)}_κ = −ρ_nη_κ + c·δ_κ for a Laurent series c in Q. The orders of x^{(n)}_κ and of η_κ are ≥ κ ((F2); η_κ = Q^κH_κ), and the order of c·δ_κ is ord c + (1 − n)κ. So ord c ≥ nκ for every κ, and c = 0.

**n = 0.** Here x^{(−1)} = 0 and (R2) is the homogeneous relation itself, with δ = η (Step B with n = 0). So x^{(0)}_κ = c₀·η_κ, and the order argument gives nothing. The constant comes from (i): for n = 0 and κ ≥ 1, with y_{κ+1} = y_κ + x_κ,

    Q^κ = (1 + Q)y_κ − Q(1 − Q^κ)y_{κ−1} − y_{κ+1} = Q·x_{κ−1} − x_κ + Q^{κ+1}·y_{κ−1} = c₀·(Q·η_{κ−1} − η_κ) + Q^{κ+1}·y_{κ−1},

and Q·η_{κ−1} − η_κ = Q^κ(H_{κ−1} − H_κ) = −Q^κ·h_{κ−1} by (H2). So 1 = −c₀·h_{κ−1} + Q·y^{(0)}_{κ−1} for every κ ≥ 1. For κ → ∞ the last term tends to 0 (F2) and h_{κ−1} tends to 1/(Q)∞ (H4): c₀ = −(Q)∞ = −ρ₀. ∎

---

## 3. The moments of S, their recurrence and the starting values

**Lemma P146 (proved).** (i) For every κ ≥ 0, u′_{−κ} = v_κ = Q^κ·Σ_{l≥0} (Q)_l·Q^{l+1}·H_{κ+l}(1).

(ii) v_{κ+2} = Q^{κ+2}·(v_κ + h_κ − 1) + Q·v_{κ+1} for every κ ≥ 0.

*Proof.* (i) By (F4) and Lemma P145 (iii), u′_{−κ} = Q^κ·Σ_l H_{κ+l}·Σ_n (Q)_nQ^{n+1}ρ_nQ^{(n+1)l}, and Σ_n (Q)_nρ_n·Q^{(n+1)(l+1)} = (Q)∞Q^{l+1}·Σ_n Q^{n(l+1)}/(Q)_n = (Q)∞Q^{l+1}/(Q^{l+1}; Q)∞ = Q^{l+1}(Q)_l (Euler). All terms have the order ≥ κ + (n + 1)(l + 1), so the order of summation is free.

(ii) With a_l = (Q)_lQ^{l+1} = (Q)_l − (Q)_{l+1}: v_{κ+2} − Q·v_{κ+1} − Q^{κ+2}·v_κ = Q^{κ+2}·Σ_l a_l·(H_{κ+l+2} − H_{κ+l+1} − Q^κH_{κ+l}). By (H1) and (H2), H_{m+2} − H_{m+1} = H_{m+1} − (1 − Q^{m+1})H_m = h_m + Q^{m+1}H_m, so the bracket is h_{κ+l} − Q^κ(1 − Q^{l+1})·H_{κ+l}. Summation by parts with (H3):

    Σ_{l=0}^{L−1} ((Q)_l − (Q)_{l+1})·h_{κ+l} = h_κ + Σ_{l=1}^{L−1} (Q)_l·Q^{κ+l}·H_{κ+l−1} − (Q)_L·h_{κ+L−1},

and (Q)_L·h_{κ+L−1} → 1 by (H4). The other part is Q^κ·Σ_l (Q)_{l+1}Q^{l+1}H_{κ+l} = Σ_{l≥1} (Q)_lQ^{κ+l}H_{κ+l−1}. The two sums cancel and h_κ − 1 remains. ∎

**Lemma P147 (proved, given Lemma P80 of v102).** v₀ = 2u₀ and v₁ = 2u₋₁ + Q.

*Proof.* Lemma P80 of v102 at k = 0 and k = −1 (v102 §2 Remark 2): 2u₀ = (Q)∞·Σ_{a,B≥1} Q^{aB}/(Q)_{a+B−1} and 2u₋₁ = Q(Q)∞·[Σ_{a,B≥1} Q^{aB}/(Q)_{a+B} − 1]. (The lemma is stated for the lattice values u_k = Ĝ(−Qᵏ) of v102; these have u₀ = −P₁, u₋₁ = −Q·P₃ by Theorem 103 of v96 and satisfy the three-term relation, so they are the u_j of this addendum. Corollary 25 of v149 uses the lemma in the same way.) In v_κ write (Q)_l = (Q)∞·Σ_{m≥0} Q^{(l+1)m}/(Q)_m (Euler) and H_{κ+l} = Σ_{i+j=κ+l} (Q)_{i+j}/((Q)_i(Q)_j):

    v_κ = Q^κ(Q)∞·Σ_{m≥0} (1/(Q)_m)·Σ_{i,j≥0, i+j≥κ} Q^{(i+j−κ+1)(m+1)}·(Q)_{i+j}/((Q)_i(Q)_j).

By the q-binomial theorem (classical), Σ_{i≥0} Q^{i(m+1)}·(Q^{j+1}; Q)_i/(Q)_i = (Q^{j+m+2}; Q)∞/(Q^{m+1}; Q)∞ = (Q)_m/(Q)_{m+j+1}, and (Q)_{i+j}/((Q)_i(Q)_j) = (Q^{j+1}; Q)_i/(Q)_i.

κ = 0: the sum over i gives v₀ = (Q)∞·Σ_{m,j≥0} Q^{(j+1)(m+1)}/(Q)_{m+j+1}; with a = m + 1, B = j + 1 this is 2u₀.

κ = 1: the pair (i, j) = (0, 0) is excluded. For j ≥ 1 the sum over i ≥ 0 gives Q^{j(m+1)}(Q)_m/(Q)_{m+j+1}. For j = 0 the sum over i ≥ 1 is Q^{m+1}/(1 − Q^{m+1}), and Σ_m Q^{m+1}/((Q)_m(1 − Q^{m+1})) = Σ_m Q^{m+1}/(Q)_{m+1} = 1/(Q)∞ − 1. So, with a = m + 1 and B = j,

    v₁ = Q(Q)∞·[Σ_{a,B≥1} Q^{aB}/(Q)_{a+B} + 1/(Q)∞ − 1] = 2u₋₁ + Q.

All sums converge absolutely (the order of a term is at least (j + 1)(m + 1), resp. j(m + 1) + 1). ∎

---

## 4. The theorem

**Theorem 149 (proved, given Lemma P80 of v102).** For every κ ≥ 0, u′_{−κ} = Q^{κ/2}·CT[½Θ(z)E(z)S(z)H_κ(z)] = 2u_{−κ} + π_κ.

*Proof.* Let w_κ = 2u_{−κ} + π_κ. From the three-term relation of the lattice values and the recurrence of the π_κ: w_{κ+2} = Q^{κ+2}·w_κ + Q·w_{κ+1} + Q^{κ+2}(−2 + 1 + h_κ), the recurrence of Lemma P146 (ii). The starting values agree: w₀ = 2u₀ = v₀ and w₁ = 2u₋₁ + Q = v₁ by Lemma P147. So w_κ = v_κ for every κ, and v_κ = u′_{−κ} by Lemma P146 (i). ∎

**Corollary 29 (proved, given Theorem 149 and Theorem 144 of v149).** (a) Π(z) = E(z)·(S(z) + L(sz) + L(s/z)).

(b) For every κ ≥ 0, 2u_{−κ} = Q^κ·Σ_{l≥0} (Q)_lQ^{l+1}H_{κ+l}(1) − π_κ. In particular −2P₁ = Σ_{i,j≥0} (Q)_{i+j}²·Q^{i+j+1}/((Q)_i(Q)_j) and 1 − 2P₃ = Σ_{l≥0} (Q)_lQ^{l+1}H_{l+1}(1).

(c) E(z)·S(z) = Σ_κ H_κ(z)·s^κ/(Q)_κ·Σ_{l≥0} (Q)_lQ^{l+1}H_{κ+l}(1).

*Proof.* (a) The right side is a symmetric series in z. Its moments are CT[½Θ·E·(S + L(sz) + L(s/z))·H_κ] = s^{−κ}(u′_{−κ} − 2u_{−κ}) = s^{−κ}π_κ by Theorem 149 and Theorem 144 (the moments of L(sz) and of L(s/z) are equal). Π has the same moments by the orthogonality, and a symmetric series whose moments all vanish is zero (v148 §1). (b) is Theorem 149 with Lemma P146 (i); for κ = 0, 1 use π₀ = 0, π₁ = Q, u₀ = −P₁, u₋₁ = −Q·P₃ and H_l = Σ_{i+j=l} (Q)_l/((Q)_i(Q)_j). (c) is Lemma P146 (i) and the orthogonality. ∎

The two formulas of (b) for P₁ and P₃ are Lemma P80 of v102 at k = 0, −1 in another form (the proof of Lemma P147 read backwards); they are not new information about the cone sums.

---

## 5. Numerics

`psi_star/v154/moments.py` (python-flint, exact; 3 seconds; `python3 moments.py 16 80 8 60 400`, 14 seconds, `run_log_16_80.txt`). The series 𝓔_n, E·S and S are built from their definitions as Laurent series in z with coefficients in ℤ[[s]], and the moments are taken against the coefficients of Θ·H_κ; nothing of the lemmas enters the left sides.

| Part | What | Range (second run) |
| --- | --- | --- |
| 0 | y^{(−1)}_κ = Q^κ | κ ≤ 11 (17) |
| 1 | Lemma P145 (i), from the definition | n ≤ 5, κ ≤ 10, below Q⁴⁰ (n ≤ 8, κ ≤ 16, below Q⁸⁰) |
| 2 | Lemma P145 (ii), from the definition; (R2); δ_κ and its lowest term; (H1) to (H4) | the same; δ: n ≤ 6, κ ≤ 12; (H1) to (H3): m ≤ 14, as polynomials |
| 3 | Lemma P145 (iii), from the definition | the same |
| 4 | Lemma P146 (i): the moments of Θ·E·S from the definition against the closed form; (ii) | κ ≤ 10 below Q⁴⁰ (κ ≤ 16 below Q⁸⁰); (ii): κ ≤ 40 below Q³⁰⁰ (κ ≤ 60 below Q⁴⁰⁰) |
| 5 | Lemma P147: v₀, v₁ against the double sums of Lemma P80 and against the cone sums | below Q³⁰⁰ (Q⁴⁰⁰) |
| 6 | Theorem 149: the closed form against 2u_{−κ} + π_κ, lattice values from the cone sums; the moments from the definition against the same | κ ≤ 40 below Q³⁰⁰ (κ ≤ 60 below Q⁴⁰⁰); κ ≤ 10 below Q⁴⁰ (κ ≤ 16 below Q⁸⁰) |
| 7 | Corollary 29 (a): the moments of Θ·E·(S + L(sz) + L(s/z)) from the definitions against π_κ; the part of L alone against −2u_{−κ} | κ ≤ 10 below Q⁴⁰ (κ ≤ 16 below Q⁸⁰) |
| 8 | Remark 4: the coefficients of z^N in S against the simple fractions | N ≤ 8, below Q⁴⁰ (Q⁸⁰) |
| 9 | Remark 3: the formula of Carlitz at a = b = 1, (u, v) = (z, z⁻¹), t = s, through the moments of the right side | l ≤ 3, κ ≤ 10, below Q⁴⁰ (κ ≤ 16, below Q⁸⁰) |

Observation M33 had been verified for κ ≤ 12 below Q³⁶ (v147).

---

## 6. Remarks

1. **What did not work.**

   | # | What was tried | Test and outcome | What it means |
   | --- | --- | --- | --- |
   | (i) | The three-term relation applied to E·S term by term: with (i) of Lemma P145 the relation for u′ becomes a sum over n in which the terms with y^{(n)}_{κ+1} and y^{(n−1)}_{κ+1} were collected by shifting n. | The result was Σ_n (Q)_n(Q^{2n+1}y^{(n)}_{κ+1} − Q^{n+1}y^{(n)}_κ) = Q^{κ+1}h_κ. By the two-term relation the left side is a multiple of Q^κH_κ(1) for every κ, which Q^{κ+1}h_κ is not (κ = 1: 2Q² against Q² + Q³). | The shift is not allowed: y^{(n)}_κ does not tend to 0 for n → ∞ (it tends to the moment of E², which is Q^κH_κ(1)/(Q)∞), and the weights (Q)_nQ^{n+1}·Q^{−n} do not either. The boundary term at n = ∞ is Q(Q)∞·lim y^{(n)}_{κ+1} = Q^{κ+2}H_{κ+1}(1). With it the relation is correct. In §3 the recurrence is proved from the closed form instead, where no such sum occurs. |
   | (ii) | The moments of E/((1 − cz)(1 − c/z)), c = sQⁱ, as a finite sum Σ_{j≤i+1} p_j(sQ^{−j})^κ plus a constant times H_κ(c), the constant fixed by the lowest power. | For i = 0 the constant came out as −Q⁻¹, which gives the moment 0 at κ = 0; the moment is 1 + Q + … . | The constant is not a Laurent polynomial. It is −Q⁻¹(Q)∞, fixed by the limit κ → ∞ ((H4)); this is the case n = 0 of §2. For i ≥ 1 the finite sums were not pursued: the sums over i of the two parts diverge separately, so the terms must be kept together, n by n. |
   | (iii) | A table of the polynomials Σ_n (Q)_n[i−1; n][j−1; n] for small i, j, to see a pattern in the coefficients of S. | No pattern seen; not pursued. | Nothing. |

2. **The formal solution and its defect (interpretation).** As a meromorphic function, 𝓔_n(z) = Q^{−(n+1)²}/((tz; Q)∞(t/z; Q)∞) with t = s⁻¹Q^{−n}; for |t| < 1 such a product has the moments t^κ. Formally the moments of 𝓔_n would be Q^{−(n+1)²}·Q^{−nκ}, which satisfy Qⁿy_{κ+1} − y_κ = 0, and with the weights (Q)_nQ^{n+1} this is the divergent series Σ_n (Q)_nQ^{−n(n+1)}Q^{−nκ} of v147 §2. Lemma P145 (ii) says by how much the true moments miss this relation: by ρ_n times η_κ = Q^κH_κ(1), and Σ_κ H_κ(z)·s^κH_κ(1)/(Q)_κ = (Q)∞·E(z)² (Lemma P128 (i) of v149 at t = u = s). So the defect of every term is a multiple of the moments of E² = lim 𝓔_n.

3. **Lemma P145 (iii) and the q-Gauss sum (derivation; the formula of Carlitz is quoted from an excerpt).** Carlitz's extension of the q-Mehler formula, in the form of Theorem 5.1 of arXiv:1805.02132 (literature (excerpt)), at a = b = 1, (u, v) = (z, z⁻¹), t = s reads Σ_κ H_{κ+l}(1)·H_κ(z)·s^κ/(Q)_κ = (Q)∞·E(z)²·Σ_{j=0}^{l} [l; j]·(sz; Q)_j(s/z; Q)_j/(Q)_j. With it, Lemma P145 (iii) is equivalent to

       1/((sz; Q)_{n+1}(s/z; Q)_{n+1}) = ((Q)∞²/((Q)_n(Q)_{n+1}))·E(z)·Σ_{j≥0} (sz; Q)_j(s/z; Q)_j·Q^{(n+1)j}/((Q)_j(Q^{n+2}; Q)_j)

   (the sum over l ≥ j of Q^{(n+1)l}[l; j] is Q^{(n+1)j}/(Q^{n+1}; Q)_{j+1}), and this is the q-Gauss sum for ₂φ₁(sz, s/z; Q^{n+2}; Q, Q^{n+1}) (classical, from memory). So the lemma has a second proof from two classical formulas, and its content is not new; the route of §1, §2 uses neither. In the same way E·S = (Q)∞E²·Σ_l (Q)_lQ^{l+1}·Σ_{j≤l} [l; j](sz)_j(s/z)_j/(Q)_j. The formula of Carlitz at these arguments was checked for l ≤ 3 (part 9).

4. **S as a sum of simple fractions (derivation; verified, part 8).**

       S(z) = Σ_{i≥0} w_i·(1 − Q^{2i+1})/((1 − sQⁱz)(1 − sQⁱ/z)),   w_i = Q^{−i(i+1)}·(𝒫_i/(Q)∞ − 1),   𝒫_i = Σ_{|m|≤i} (−1)^m Q^{m(3m−1)/2},

   so the coefficient of z^N in S is s^{|N|}·Σ_i w_iQ^{i|N|}. This is proved as Lemma P154 of v158, by a telescoping sum and without Heine's transformation. The derivation made here: partial fractions give 1/((sz)_{n+1}(s/z)_{n+1}) = Σ_{i≤n} A_{n,i}(1 − Q^{2i+1})/((1 − sQⁱz)(1 − sQⁱ/z)) with A_{n,i} = (−1)ⁱQ^{i(i+1)/2}/((Q)_{n−i}(Q)_{n+i+1}); the sum σ_i = Σ_{n≥i} (Q)_nQ^{n+1}/((Q)_{n−i}(Q)_{n+i+1}) is Q^{i+1}φ_i/(Q)∞ with φ_i = Σ_m (Q^{i+1}; Q)_m Q^{(i+1)m} by Heine's transformation (classical, from memory); and the two contiguous relations of Σ_m (x; Q)_m tᵐ give φ_i = Q^{−3i−1}(1 + Qⁱ − φ_{i−1}), φ₀ = (1 − (Q)∞)/Q. In L(x) = Σ_j Q^{j²}x^{2j+1}(1 + Qʲx)/(1 − Qʲx) (from L(x) = x²L(Qx) + x(1 + x)/(1 − x), Lemma P124 of v148) the fraction 1/(1 − sQⁱz) has the value 2Q^{−i(i+1)} of its numerator at the pole. So in S + L(sz) + L(s/z) the pole at sQⁱz = 1 carries Q^{−i(i+1)}·(𝒫_i/(Q)∞ + 1) (interpretation; the sums over i of the two parts diverge separately). The partial sums 𝒫_i are those of Observation M35 of v148 for the dual sequence of π̃.

5. **What becomes unconditional.** v147 §3 Remark 2 (Φ_u = ½(E·S − Π)) and the statements of v148 that were given Observation M33.

---

## 7. Open

1. A check of this addendum by the second instance: done the same day (note at the top).
2. A search of the literature. *Partial search, 6 Dec 2026 (two web searches by Claude Fable 5.2; titles, abstracts and excerpts only).* Found: Carlitz's extension of the q-Mehler formula with a shifted index (quoted in arXiv:1805.02132, Theorem 5.1), which with the q-Gauss sum gives Lemma P145 (iii) (Remark 3); so Lemmas P145 and P146 (i) are consequences of classical formulas and are not marked as new. Not found: the series S, or an identity between its moments and a Hecke-type or cone sum; the search terms were those of the partial theta identities of Andrews and Warnaar, where sums with the denominators (a; Q)_{n+1}(Q/a; Q)_{n+1} occur. Status: open.
3. For κ < 0 (the lattice values at positive indices) the moments are not defined; whether the closed form v_κ, which makes sense for every integer κ, is related to the u_j with j > 0 was not looked at.
4. The same for k ≥ 2: the row sums 𝔑_{r,ρ} of v143 as moments of one series (v147 §3 Remark 2). Looked at in v155, with a negative result: the row sums with the moments of S differ from the negative cone sums by a series that is not a polynomial for 2 ≤ k ≤ 5 (Observation M37).

## Scripts

`psi_star/v154/moments.py` with `run_log.txt` and `run_log_16_80.txt`; `psi_star/v154/README.md`.
