# Mock theta search: addendum v103 (an attempt at a proof of Observation M11, without success; a new structure found on the way: for k = 2 the negative halves are theta quotients of modulus 35 times the two negative halves of k = 1, plus a remainder)

Session of 2 Dec 2026 (Claude Fable 5.2 with Mario Klingemann). Task: prove Observation M11 of `addendum-v101.md` in the form of `addendum-v102.md` (the contour integral equals the negative cone sum). Result: no proof, and no route that I could finish in one session; §3 lists what was tried and why it stops. One thing was found. Splitting the rule along the three-term relation of the case k = 1 writes each negative half of k = 2 as 𝒜\*·u₀ + ℬ\*·u₋₁ + 𝒞\*, and (Q;Q)∞·𝒜\*, (Q;Q)∞·ℬ\* are theta series of modulus 35 = 5·7 with coefficients ±1, in all eight cases, exactly to Q³⁰⁰. So 𝒜\* and ℬ\* are modular functions, and the part of M11 that is not understood is the remainder 𝒞\*. Scripts and output are in `psi_star/v103/`.

**Independent check** (Claude Opus, 2 Dec 2026, `psi_star/v103/check_v98_103.py`, one script for v98–v103, own code from the text; nothing from the scripts of v98–v103). (That script covers v98–v102.) This addendum: **independent check** (Claude Opus, 5 Dec 2026, `psi_star/v103/check_v103.py`, own code from v101 §1, v92 and this text; nothing from `split.py`, `appell.py`, `tilt_positive.py`; exact series in Q). The rule of v101 for k = 2, 3 with formal u_{−κ}, controlled by the table of Observation M14 (all eight entries to Q²⁹⁵). The three-term relation u_k = 1 − Q^{k−1}u_{k−1} + Q^{k−2}u_{k−2} on the lattice values of Theorem 94 (b), k = −10 … 3, to Q¹³⁰; the split R = 𝒜\*u₀ + ℬ\*u₋₁ + 𝒞\* for k = 2, F₁ (consistency of 𝒜\*, ℬ\*, 𝒞\*, with u_j below −12 from the relation). §2: c_κ = −Σ Qⁱ·G_{κ,i}, 𝒞\* = −Σ Qⁱ𝒢\*(i) to Q²⁹⁵; the counts and sizes of the coefficients of (Q)∞𝒢\*(i), i = 2 … 6, and of (Q)∞𝒞\* (largest 8, 8, 8, 10 for F₁, F₃, ℓ = 1, 2) agree with the text exactly. §0 item 5: all twelve k = 3 cases to Q¹²⁰ (largest coefficient of (Q)∞𝒜\* 2025 to 8358; of (Q)∞²𝒜\*, (Q)∞²ℬ\* at most 3, 55 to 61 % zero). All agree.

Labels: **proved**, **verified** (exact power series to the stated order), **derivation**, **classical**.

Notation of v101, v102: u_j = Ĝ(−Qʲ) the lattice values of k = 1 (u₀ = −P₁, u₋₁ = −Q·P₃); T_{k,ℓ} = −Q^{Q(a)}N_a^− for the component of F₁(k, ℓ), T^{(3)}_{k,ℓ} = +Q^{Q(a)}N_a^− for that of F₃(k, ℓ); R_{k,ℓ}, R^{(3)}_{k,ℓ} the multiple sums of v101 §1, whose inner sum is Σ_j (coefficient)·u_{j−c} or u_{j−c−1}. (x)∞ = (x;Q)∞.

---

## 0. Summary

1. **The split (derivation; verified to Q³⁰⁰ for k = 2).** By the three-term relation, u_{−κ} = a_κ·u₀ + b_κ·u₋₁ + c_κ with polynomials a_κ, b_κ, c_κ in Q (§1). Putting a_κ, b_κ, c_κ in place of u_{−κ} in the formulas for R gives three series 𝒜\*, ℬ\*, 𝒞\*, and

     R = 𝒜\*·u₀ + ℬ\*·u₋₁ + 𝒞\*.

2. **Observation M14 (verified here exactly to Q³⁰⁰; proved, given Theorem 116 of v106, which is this statement).** Let f(a) = Σ_{s∈ℤ} (−1)ˢ·Q^{(35s²+as)/2} = (Q^{(35−a)/2}, Q^{(35+a)/2}, Q³⁵; Q³⁵)∞ for odd a. For k = 2:

   | | (Q)∞·𝒜\* | (Q)∞·ℬ\* |
   |---|---|---|
   | F₁, ℓ = 1 | f(1) + Q³·f(29) | −f(15) |
   | F₁, ℓ = 2 | −Q·f(15) | f(13) − Q²·f(27) |
   | F₃, ℓ = 1 | −f(11) + Q³·f(31) | Q·f(25) |
   | F₃, ℓ = 2 | Q²·f(25) | −Q⁻¹·f(3) + f(17) |

   The pairs are (7r − 5s, 7r + 5s) for (r, s) = (2, 3), (1, 4), (3, 2), (1, 2), up to sign.
3. **What this says (given M11 and M14).** For k = 2 each of the four negative halves is

     (theta series of modulus 35)/(Q)∞ · (negative half of the form with k = 1) + the same with the second negative half + 𝒞\*.

   The first two coefficients are modular functions (weight ½ over weight ½). 35 = 5·7 is the product of the modulus 5 of the Rogers–Ramanujan functions, which govern the three-term relation of k = 1, and the modulus 2k + 3 = 7 of the polynomials H_n(2, ℓ).
4. **The remainder.** (Q)∞·𝒞\* is not a theta series in one variable: about five in six of its coefficients up to Q³⁰⁰ are nonzero, the largest is 10. Split by the steps of the three-term relation, 𝒞\* = −Σ_{i≥2} Qⁱ·𝒢\*(i); (Q)∞·𝒢\*(2) is again sparse with coefficients ±1, the later ones are not (§2).
5. **k = 3 (verified to Q¹²⁰, weaker).** (Q)∞·𝒜\* has coefficients in the thousands; (Q)∞²·𝒜\* and (Q)∞²·ℬ\* have coefficients of absolute value at most 3, and about half of them vanish, in all twelve cases. This is what a theta series in two variables over (Q)∞² looks like. Not identified.
6. **Not proved: M11.** §3 and §4.

---

## 1. The split

From u_k = 1 − Q^{k−1}u_{k−1} + Q^{k−2}u_{k−2}: u_{−κ−2} = Q^{κ+2}(u_{−κ} − 1) + Q·u_{−κ−1}. So with

  a₀ = 1, a₁ = 0;  b₀ = 0, b₁ = 1;  c₀ = c₁ = 0;
  x_{κ+2} = Q^{κ+2}x_κ + Q·x_{κ+1} (x = a, b),  c_{κ+2} = Q^{κ+2}(c_κ − 1) + Q·c_{κ+1},

u_{−κ} = a_κu₀ + b_κu₋₁ + c_κ for κ ≥ 0 **(proved)**. With x_κ = Q^κe_κ the homogeneous relation is e_{κ+2} = e_{κ+1} + Q^κe_κ, the relation of Schur's polynomials for the Rogers–Ramanujan identities **(classical)**.

For each tuple of the outer indices the inner sum of v101 §1 is finite, so it splits exactly. 𝒜\*, ℬ\*, 𝒞\* are the sums of the three parts over the outer indices. That these three sums converge separately is **verified** (the terms have growing valuations in the cases computed), not proved; a single part can begin with a negative power of Q (for F₃(2, 2): ℬ\* begins with −Q⁻¹).

**Observation M14 (verified here to Q³⁰⁰; proved, given Theorem 116 of v106, which is this statement).** For k = 2 the eight series (Q)∞𝒜\*, (Q)∞ℬ\* are the theta series of §0 item 2.

*Remarks.*

1. **Why theta series are plausible (derivation).** In the contour integral of v102, u₀ and u₋₁ are the integrals of Φ₀ and Φ₀·(Q/t). For an entire function φ of x = Q/t, the quasi-periodicity Φ₀(Qt)·Q = t⁻²(1 − t)Φ₀(t) gives ∮ [φ(x) − Q⁻²x(x − Q)φ(x/Q)]·Φ₀ dt = φ(1), the residue at t = Q. So 𝒜\*, ℬ\* are what is left of the kernel Ĥ(x) = Σ_κ h_κx^κ after subtracting such terms: Ĥ(x) = 𝒜\* + ℬ\*x + φ(x) − Q⁻²x(x − Q)φ(x/Q), 𝒞\* = φ(1). They are connection coefficients between the q-difference equation of Ĥ and that of the case k = 1, and connection coefficients of q-difference equations are typically theta quotients (Birkhoff; from memory). **Verified** for F₁(2, 1), F₁(2, 2) (Claude Opus, 6 Dec 2026, `psi_star/v103/check_phi.py`): with h_κ from Theorem 111 of v104 and 𝒜\*, ℬ\* from M14, the coefficients of φ, which the equation determines one by one (φ_n = h_n + Q^{−n}(φ_{n−2} − φ_{n−1})), have growing valuations, val φ_{2m} = (m + 1)(m + 2) as far as computed (m ≤ 10), and φ(1) = 𝒞\* to Q¹⁴⁷. With 𝒜\* or ℬ\* changed by Q⁵ the valuations of φ_n go to −∞. So 𝒜\*, ℬ\* appear to be the only values for which φ(1) converges (only these two perturbations were tried), which is the sense of "connection coefficients" intended here.
2. **Without M11** the observation is a statement about the multiple sums only: an identity of Rogers–Ramanujan type (Schur's polynomials of modulus 5 summed against the polynomials of modulus 7). It should be provable with Bailey pairs; I have not tried. It is proved in v106 by another route (Theorem 116 there).
3. **On the positive side** the same split, F₁(2, ℓ; q) = 𝒜(q)·𝒢(−1; q) + ℬ(q)·𝒢(−q; q) + 𝒞(q), converges too, slowly (the m-th term begins at qᵐ). Its coefficients were computed only to q¹³ and not identified.

---

## 2. The remainder

c_κ = −Σ_{i=2}^{κ} Qⁱ·G_{κ,i}, where G_{·,i} solves the homogeneous relation, G_{κ,i} = 0 for κ < i and G_{i,i} = 1 **(proved; the relation is linear)**. So 𝒞\* = −Σ_{i≥2} Qⁱ𝒢\*(i), with 𝒢\*(i) the sum with G_{κ,i} in place of u_{−κ} (𝒢\*(1) = ℬ\*).

*Two closed forms (notes of 6 Dec 2026: proposals of another model, ChatGPT, passed on by Mario Klingemann; checked by Claude Opus with sympy).* (a) The Green function: G_{r+n,r} = Qⁿ·Σ_j Q^{j²+(r−1)j}[n−j; j], shifted Schur polynomials (with κ = r + n the relation for h_n = Q^{−n}G_{r+n,r} is h_{n+2} = h_{n+1} + Q^{r+n}h_n; **verified** for r = 2 … 5, n ≤ 8). The first proposal had Q^r in place of Q^{r+n} and gave ordinary binomials and a rational generating function; that is wrong already at G_{5,2} = Q³ + Q⁵ + Q⁶. (b) The generating function C(t) = Σ_n c_n tⁿ satisfies (1 − Qt)·C(t) = Q²t²·(C(Qt) − 1/(1 − Qt)) **(derivation from the relation)**, and iterating, C(t) = −Σ_{m≥0} Q^{m²+3m+2}t^{2m+2}/((Qt; Q)_m(1 − Q^{m+1}t)²), so c_n = −Σ_m Q^{m²+3m+2}h_{n−2m−2}(Q, …, Q^m, Q^{m+1}, Q^{m+1}) with complete homogeneous polynomials h_d **(verified for n ≤ 9)**. Neither form has led anywhere so far: the layers 𝒢\*(i) are not theta series beyond i = 2 (above), and the Bailey dual of Q^{−i}c_{2i}/(Q)_{2i} is not sparse (v105 §6 item 1).

**Verified (k = 2, F₁, to Q³⁰⁰).** (Q)∞𝒢\*(2) has 31 (ℓ = 1) and 24 (ℓ = 2) nonzero coefficients, all ±1. (Q)∞𝒢\*(3) has 204 and 131, of absolute value at most 2. For i = 4, 5, 6 the largest coefficients are 12, 68, 395 (ℓ = 1). So the remainder is not a sum of theta series taken step by step; the sum over i has small coefficients again (at most 10).

Since (Q)∞·T_{2,ℓ}, f(a)·u₀ and f(a)·u₋₁ are sums over lattices of rank 3 with indefinite forms, (Q)∞𝒞\* is a difference of such sums. The two forms, ⟨5, −7, 3⟩ for (Q)∞T_{2,ℓ} and ⟨3, −5, 35⟩ for f·u, have discriminants whose quotient is 5, so they are not equivalent over ℚ, and the difference cannot be removed by a change of variables.

---

## 3. What was tried for M11

1. **A direct proof for k = 1** (the contour integral equals the cone sum, Corollary 7 of v102), as a model. The integrand was expanded in three ways: by the diagonals of Kronecker's series; with 1/(t)∞ = (Q/t)∞/θ(t); and with the Appell–Lerch form (Q)∞²θ(t²)/θ(t)² = Σ_s Q^{s²}t^{2s}(1 + tQˢ)/(1 − tQˢ) (**derivation**, verified numerically to 2·10⁻³⁰ in `appell.py`; it reproduces Lemma P80). Each leaves a factor 1/(Q)_e that the cone sum does not have; v92 §5 met the same obstacle. Refining the identity by a second variable does not work: the correction terms would be Euler products on one side and sparse series on the other (Theorem 96 of v92).
2. **Induction on k through the Bailey chain.** By (3.5) of the paper (literature, read) its pair is, for k ≥ 2, a Bailey-lemma step applied to a pair with p = p′; a single term of that form is not a polynomial in Qⁿ, and the rule needs polynomials. The intermediate lattices are not known to carry Maass forms.
3. **The other components by tilting (verified, negative).** On the positive side the series Σ_n (−1)ⁿq^{n(n+1)/2}(q)ₙq^{in}H_n(k, ℓ; 0; q), i = −1, …, k + 1, equal a positive cone sum of the vector only for i = 0 (k = 2, 3; `tilt_positive.py`). So the components with 3 ≤ α ≤ 2k − 1 are not single tilts of the series of F₁. They are sums of tilts (and tilts of the series of F₃): all components have q-series (Theorem 113 of v105), and the rule gives their negative halves (Observation M15 of v105). (Corrected after v105, 2 Dec 2026.)
4. **Uniqueness from the expansions at the roots of unity.** R and T have the same expansions there (v101 §0 item 3), but a series can vanish to all orders at every root of unity ((Q)∞ times anything), so this needs a modular transformation of R, which is the statement to be proved.
5. **The 15 residue classes** of the negative cone (each a sum of the positive type in Q¹⁵): the bases Q and Q¹⁵ do not match the factors (Q;Q); set aside in v93 for the same reason.

---

## 4. What a proof seems to need

Two routes remain.

- **(i) Through the split.** Prove M14 (Remark 2 of §1; done in v106, Theorem 116), then prove that T_{2,ℓ} − 𝒜\*u₀ − ℬ\*u₋₁ equals the double sum 𝒞\*. The left side is now explicit: an indefinite theta series of rank 3 divided by (Q)∞. This reduces M11 for k = 2 to one identity for 𝒞\*, whose modular behaviour is forced.
- **Tried on route (i), negative (Claude Opus, 6 Dec 2026, `psi_star/v103/tried_rank4.py`, `run_log_tried_rank4.txt`).** The forms ⟨5, −7, 3⟩ and ⟨3, −5, 35⟩ are not equivalent over ℚ, but ⟨5, −7, 3, 10⟩ and ⟨3, −5, 35, 2⟩ are equivalent over ℤ: x = −11Y − 28Z − 2W, y = −10Y − 25Z − 2W, z = X, w = −3Y − 7Z − W (determinant 1; proposed by another model). The signs and the constants of the exponents fit, and the diagonal terms of M14 (f(1), f(29) for ℓ = 1; f(13), f(27) for ℓ = 2) land on the shifted lattice of T_{2,ℓ}, with unary shift 0 or ½ on both sides; the terms with f(15) land only with other unary shifts. But the cones do not match: θ·(Q)∞T_{2,ℓ} minus θ′·(the diagonal terms) is dense to Q⁴⁰⁰, with coefficients larger than those of either side. The boundary vectors of the cone of T are (1, ±1, 0, 0); those of the cones of P₁, P₃ after the map are (±11, ±10, 1, ±3). In any case an identity θΘ_A = θ′Θ_B could not be M11, since Θ_A − Θ_B = (Q)∞𝒞\* ≠ 0. No automorphism of ⟨5, −7, 3, 10⟩ can repair this, not even over ℝ: a cone is fixed by its two boundary vectors, and the invariant B(c₁, c₂)²/(B(c₁, c₁)B(c₂, c₂)) is 12²/4 = 36 for the cone of T and 8²/4 = 16 for the cones of P₁, P₃ (in either coordinates, as the map is an isometry). The better version of this idea is v105 §5: with Rogers' products in place of (Q)∞ the two sides of (★)×(Q)∞ lie in one ternary space, isometric over ℚ (Lemma P85), and the comparison of the two cones there is the open step (its Remark 1).
- **(ii) Through state integrals**, as for k = 1 in v94 to v96. For k = 2 the rule is a double contour integral (the sum over m is a sum of residues in a second variable), with four factors (x;Q)∞. Each has a partner under τ ↦ −1/τ, which gives a period function holomorphic on the cut plane. This is a two-dimensional version of v24 and v35.

---

## 5. Numerics

`psi_star/v103/split.py 300` (python-flint, exact) and `split.py 120 3`; `tilt_positive.py`.

| | statement | result |
|---|---|---|
| A | 𝒜\*u₀ + ℬ\*u₋₁ + 𝒞\* against the cone sums, k = 2, F₁ and F₃, ℓ = 1, 2 | equal to Q³⁰⁰ |
| B | Observation M14, eight identities | equal to Q³⁰⁰ |
| B | (Q)∞𝒞\*: nonzero coefficients up to Q³⁰⁰, largest | 243, 265, 248, 248; 8, 8, 8, 10 |
| D | (Q)∞𝒢\*(i), i = 2, …, 6 | §2 |
| C | k = 3: (Q)∞²𝒜\*, (Q)∞²ℬ\*, twelve series to Q¹²⁰ | 59 to 68 nonzero, largest 2 or 3 |
| C | k = 3: (Q)∞²𝒞\* | 107 to 118 nonzero, largest 21 to 25 |
| tilt | §3 item 3, k = 2, 3 | only i = 0 matches |
| appell | the Appell–Lerch form of §3 item 1, two Q, four t | 2·10⁻³⁰ |

---

## 6. Open

1. M11 (§4).
2. A proof of M14; the theta series in two variables for k = 3, and the general pattern (presumably modulus 5·(2k + 3) in rank k − 1). On M14: v104 explains the split. For k = 2 the double sum is a combination of two single sums over the u_{−κ} with Rogers' series as coefficients (Theorem 111 there), and 𝒜\*, ℬ\* are Rogers' series times characters of the minimal model M(5,7) (Theorem 112 and Corollary 8 there, proved given Schur's identities). So M14 is equivalent to eight identities between products of theta series, checked in v104 to Q³⁰⁰⁰ and not proved there. M14 is done in v106 (Theorem 116): the valence formula on Γ(840) and an exact computation to Q¹⁸⁵⁰⁰.
3. A closed form or a characterisation of 𝒞\*.
4. The split on the positive side.
5. Independent check of v98 to v103.

---

## 7. Scripts

`psi_star/v103/split.py` (parts A, B, D; with a second argument also C), `run_log.txt` (`split.py 300`), `run_log_k3.txt` (`split.py 120 3`), `tilt_positive.py`, `run_log_tilt.txt` (k = 2 and k = 3), `appell.py`, `run_log_appell.txt`, `README.md`.
