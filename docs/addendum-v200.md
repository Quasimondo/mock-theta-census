# Mock theta search: addendum v200 (the rule for the second family of Bringmann, Lovejoy and Rolen is proved for every k: the constant terms of v198 at large κ fix the two starting values; Observation M79 of v198 and Observation M78 of v196 are theorems; two Hecke-type formulas for σ(−Q) and σ\*(Q²) with the form 4Y² − 3X²)

Session of 9 Dec 2026 (Claude Fable 5.2 with Mario Klingemann). After `addendum-v199.md`. Task: a proof of Observation M78 of v196; here the last step, (H) of v198 and v199.

**Independent check** (Claude Opus, 9 Dec 2026, `psi_star/v200/check_v200.py`, own code; Θ, E, H_κ, the constant terms, the lattice sums and the cone sums of my check of v198; nothing from the scripts of v200; exact, series in Q^{1/2} below Q³⁰; one second). The proofs were read: Lemma P214 (the coefficients of E, the parts j = 0 and j ≥ 1 of φ(N), the cancellation by Σ_d Q^dS(d), ψ(N) = L̃(Q) + O(Q^{N+2}), and the bijection of (iv), which is Sylvester's theorem), Lemma P215, Theorem 210, and Theorem 211 (the homogeneous solutions Π(1 + Q^{2i}), Π(1 + Q^{2i+1}) have a nonzero constant term, so a difference of order → ∞ is 0); Corollaries 62, 63. No gap. Numerically: Lemma P214 (i) for |i| ≤ 14; (ii) and (iii) for N ≤ 14 (orders N and N + 2 attained); (iv), Σ_i [1 − (Qⁱ)∞] = 𝔇(Q) and Lemma P215 (b); Lemma P215 (a) for κ ≤ 12, with ỹ_κ from the constant terms; Theorem 210 for κ ≤ 12 (order κ attained); the sizes of a_κ = −𝒜_{−κ} from the definition; Theorem 211 for 0 ≤ κ ≤ 12, below Q²⁸; Corollary 62 below Q¹⁰⁰. With my checks of v196, v198, v199 (the rule for k ≤ 4 against the cone sums; Theorem 208 for k ≤ 4 with V from the definition) this confirms the chain to Corollary 63, Observation M78 of v196 for every k, given Corollary 21 of v144 and Lemmas P135, P136 of v151 as stated. *15 Dec 2026:* the shorter proof of Lemma P214 (ii), (iii) by the termwise cancellation (`docs/lean-proof-notes-v201.md`, note 7: ρ_{n+1} = Qⁿγ̃_n, so the difference of the two sums times Q^d is O(Q^N)) was read; no gap. φ(N) − N − R has order exactly N and ψ(N) − R order N + 3 for N ≤ 11 (`psi_star/v201/check_lean_notes_6_7.py`).

**Stress test (round 18)** (Gemini Neon (high), 10 Dec 2026; report `docs/psi-star-stress-test-v18_neon.md`, script `psi_star/v204/stress_v18_neon.py`): nothing violated, no logical gap in line-by-line readings of Lemmas P214–P215, Theorems 210–211, and Corollaries 62–63. Independently verified Lemma P214 (i)–(iv) (`0 ≤ i ≤ 20`, `1 ≤ N ≤ 24`, `Q^{36}`), Lemma P215 (a)–(b) (`Q^{200}`), Theorem 210 (`1 ≤ κ ≤ 16`, exact valuation `κ` attained at every `κ`), Theorem 211 (direct CT vs double sums `0 ≤ κ ≤ 16`, `Q^{36}`), Corollary 62 (explicit `(H1), (H2)` vs `σ(−Q), σ*(Q²)` below `Q^{300}`), and Corollary 63 (BLR Prop. 3.2 positive cone for `σ*(−q)` below `Q^{300}`).

Labels: **proved** (a complete argument is written here), **proved, given …**, **classical**.

Notation of v198, v199 and v149. s = Q^{1/2}; Θ, E, H_κ, CT, e_{m,j} as there; γ̃_n = Σ_{b=0}^{n−1} Q^{b(2n−1−b)/2}, L̃(x) = Σ_{n≥1} γ̃_n xⁿ, ỹ_κ = Q^{κ/2}·CT[Θ·E·H_κ·L̃(sz)]. 𝒜_j and V_j = ½Q^{−j}𝒜_j are the lattice values of the second family (v196), 𝔇(Q) = Σ_{n≥1} Qⁿ/(1 − Qⁿ). O(Q^m) stands for a power series in Q divisible by Q^m. New here:

    f(z) = E(z)·L̃(sz) = Σ_N f_N·z^N,      E(z) = Σ_i E_i·zⁱ,      S(i) = Σ_{j≥0} (−1)ʲ·Q^{j(j+1)/2 + ji},      R = Σ_{i≥1} Q^{i(i+1)/2}/(1 − Qⁱ),
    φ(N) = (Q)∞²·s^{−N}·f_N  (N ≥ 1),      ψ(N) = (Q)∞²·s^{−N}·f_{−N}  (N ≥ 0),      η_κ = Q^{−κ}·ỹ_κ.

---

## 0. Summary

1. **Theorem 210 (proved; §2).** For every κ ≥ 1: Q^{−κ}·ỹ_κ = κ − 2𝔇(Q²) + O(Q^κ).
2. **Theorem 211 (proved; §3).** ỹ_κ = −2·V_{−κ} for every κ ≥ 0, that is

       V_{−κ} = −½·Q^{κ/2}·CT[Θ(z)·E(z)·H_κ(z)·L̃(sz)].

   This is Observation M79 of v198.
3. **Corollary 62 (proved; §3).** (H) holds: for (p, P) = (4, 3), 𝒩⁻_{(2,1)} = σ\*(Q²) and 𝒩⁻_{(0,1)} = σ(−Q). In explicit form

       σ(−Q) = Σ_{|8n| < |6ν+1|} (−1)^{ν+n}·Q^{ν(3ν+1)/2 − 2n²},        σ*(Q²) = Σ_{|8n+2| < |6ν+1|} (−1)^{ν+n}·Q^{ν(3ν+1)/2 − n(2n+1)}

   (sums over all integers ν, n in the range shown).
4. **Corollary 63 (proved, given Corollary 21 of v144 and Lemmas P135, P136 of v151; §3).** For every k ≥ 1, 1 ≤ ℓ ≤ k and β = 2k + 1 − 2ℓ, with the cone sums of (2k + 2, 2k + 1):

       rule(F₂(k, ℓ)) = −½·𝒩⁻_{(2k,β)},        rule(F₄(k, ℓ)) = 𝒩⁻_{(0,β)}.

   This is Observation M78 of v196 for every k. More generally Σ_ρ C_{ℓ,ρ}·𝔑_{r,ρ}[V] = −½·Q^{(r−1)/2}·𝒩⁻_{(2k+2−2r,β)} for 1 ≤ r ≤ k + 1 (Theorem 208 of v198 without its hypothesis).
5. **How.** By v199 the sequences ỹ_κ and −2V_{−κ} satisfy the same recurrence with step two, so they agree if their first two terms agree. Both are κ·Q^κ to leading order, and the term next to κ decides: on the side of the constant terms it is 2R − 2𝔇(Q) (Lemmas P214, P215), on the side of the lattice values −2𝔇(Q²) (v195, v196), and R = 𝔇(Q) − 𝔇(Q²) is Sylvester's theorem that a number is a sum of consecutive positive integers in as many ways as it has odd divisors (classical). No Bailey pair and no arithmetic of Q(√3) is used.

---

## 1. The Laurent coefficients of E(z)·L̃(sz)

**Lemma P214 (proved).**

- (i) E_i = E_{−i} = s^{|i|}·S(|i|)/(Q)∞².
- (ii) φ(N) = N + R + O(Q^N) for N ≥ 1.
- (iii) ψ(N) = R + O(Q^{N+2}) for N ≥ 0.
- (iv) (classical) R = 𝔇(Q) − 𝔇(Q²) = Σ_{n≥1} Qⁿ/(1 − Q^{2n}).

*Proof.* (i) E(z) = 1/((sz)∞(s/z)∞) = Σ_{a,b≥0} s^{a+b}z^{a−b}/((Q)_a(Q)_b), so for i ≥ 0: E_i = E_{−i} = sⁱ·Σ_b Q^b/((Q)_b(Q)_{b+i}). With 1/(Q)_{b+i} = (Q^{b+i+1})∞/(Q)∞ and (x)∞ = Σ_j (−1)ʲQ^{j(j−1)/2}xʲ/(Q)_j:

    Σ_b Q^b/((Q)_b(Q)_{b+i}) = (1/(Q)∞)·Σ_j ((−1)ʲQ^{j(j−1)/2 + j(i+1)}/(Q)_j)·Σ_b Q^{b(j+1)}/(Q)_b,

and Σ_b Q^{b(j+1)}/(Q)_b = 1/(Q^{j+1})∞ = (Q)_j/(Q)∞.

(ii) f_N = Σ_{n≥1} γ̃_n sⁿ·E_{N−n}, and sⁿ·s^{|N−n|} is s^N for n ≤ N and s^N·Q^{n−N} for n > N. So

    φ(N) = Σ_{n=1}^{N} γ̃_n·S(N − n) + Σ_{d≥1} γ̃_{N+d}·Q^d·S(d).

Write γ̃_n = 1 + ρ_n; ρ_n = Σ_{b=1}^{n−1} Q^{b(2n−1−b)/2} = O(Q^{n−1}), ρ₁ = 0, and Σ_{n≥1} ρ_n = Σ_{b≥1} Σ_{n>b} Q^{b(2n−1−b)/2} = Σ_{b≥1} Q^{b(b+1)/2}/(1 − Q^b) = R. In the first sum, by the definition of S, the part with j = 0 is Σ_{n=1}^{N} γ̃_n = N + R − Σ_{n>N} ρ_n = N + R + O(Q^N). The part with a fixed j ≥ 1 is (−1)ʲQ^{j(j+1)/2}·Σ_{d=0}^{N−1} (1 + ρ_{N−d})Q^{jd}, and Σ_{d=0}^{N−1} Q^{jd} = 1/(1 − Qʲ) + O(Q^N), ρ_{N−d}Q^{jd} = O(Q^{N−1}); with the factor Q^{j(j+1)/2}: (−1)ʲQ^{j(j+1)/2}/(1 − Qʲ) + O(Q^N). The second sum is Σ_{d≥1} Q^d·S(d) + O(Q^{N+1}), and

    Σ_{d≥1} Q^d·S(d) = Σ_{j≥0} (−1)ʲQ^{j(j+1)/2}·Q^{j+1}/(1 − Q^{j+1}) = −Σ_{i≥1} (−1)ⁱQ^{i(i+1)/2}/(1 − Qⁱ)      (i = j + 1),

which cancels the parts with j ≥ 1 of the first sum.

(iii) f_{−N} = Σ_n γ̃_n sⁿ·E_{N+n}, so ψ(N) = Σ_{n≥1} γ̃_n·Qⁿ·S(N + n), and S(i) = 1 + O(Q^{i+1}): ψ(N) = L̃(Q) + O(Q^{N+2}). L̃(Q) = Σ_n γ̃_n Qⁿ = Σ_{a,b≥0} Q^{ab+b(b+1)/2+a+b+1} = Σ_{b≥0} Q^{(b+1)(b+2)/2}/(1 − Q^{b+1}) = R.

(iv) R = Σ_{i≥1, m≥0} Q^{i(i+1+2m)/2} and Σ_n Qⁿ/(1 − Q^{2n}) = Σ_{n≥1, k≥1 odd} Q^{nk}. For odd i put k = i, n = (i + 1 + 2m)/2; for even i put n = i/2, k = i + 1 + 2m. This is a bijection of the pairs (i, m) with the pairs (n, k): the first case gives the pairs with k < 2n, the second those with k > 2n. And Qⁿ/(1 − Q^{2n}) = Qⁿ/(1 − Qⁿ) − Q^{2n}/(1 − Q^{2n}). ∎

## 2. The constant terms at large κ

**Lemma P215 (proved).** (a) For κ ≥ 1: (Q)∞²·η_κ = Σ_{j≥0} (−1)ʲ·Q^{j(j+1)/2}·e_{κ,j}·(φ(κ + 2j) + ψ(κ + 2j)).

(b) Σ_{j≥0} (−1)ʲQ^{j(j+1)/2}/(Q)_j = (Q)∞ and Σ_{j≥0} (−1)ʲ·j·Q^{j(j+1)/2}/(Q)_j = −(Q)∞·𝔇(Q).

*Proof.* (a) ỹ_κ = Q^{κ/2}·Σ_N f_N·CT[Θ·H_κ·z^N] (every power of s in f is a Laurent polynomial in z). By Lemma P126 (ii) of v149 and the symmetry of Θ and H_κ under z → 1/z, CT[Θ·H_κ·z^N] is (−1)ʲQ^{j(j−1)/2}e_{κ,j} for N = ±(κ + 2j) with j ≥ 0 and 0 otherwise; for κ ≥ 1 the two signs are different N. So η_κ = s^{−κ}·Σ_j (−1)ʲQ^{j(j−1)/2}e_{κ,j}·(f_{κ+2j} + f_{−κ−2j}), and s^{−κ}·s^{κ+2j} = Qʲ.

(b) (x)∞ = Σ_j (−1)ʲQ^{j(j−1)/2}xʲ/(Q)_j at x = Q; and x·d/dx of both sides, x·(d/dx)(x)∞ = −(x)∞·Σ_{i≥0} xQⁱ/(1 − xQⁱ), at x = Q. ∎

**Theorem 210 (proved).** η_κ = κ − 2𝔇(Q²) + O(Q^κ) for every κ ≥ 1.

*Proof.* For κ ≥ 1 and j ≥ 0: e_{κ,j} = (1 − Q^{κ+2j})(Q)_{κ+j−1}/(Q)_j = ((Q)∞/(Q)_j)·(1 + O(Q^κ)), and by Lemma P214 (ii), (iii) φ(κ + 2j) + ψ(κ + 2j) = κ + 2j + 2R + O(Q^κ). By Lemma P215 (a), then (b),

    (Q)∞·η_κ = Σ_j (−1)ʲQ^{j(j+1)/2}·(κ + 2j + 2R)/(Q)_j + O(Q^κ) = (Q)∞·(κ + 2R − 2𝔇(Q)) + O(Q^κ),

and 2R − 2𝔇(Q) = −2𝔇(Q²) by Lemma P214 (iv). ∎

## 3. The starting values, and the consequences

**Theorem 211 (proved).** ỹ_κ = −Q^κ·𝒜_{−κ} = −2·V_{−κ} for every κ ≥ 0.

*Proof.* Let a_κ = −𝒜_{−κ} and d_κ = η_κ − a_κ (κ ≥ 0); these are power series (ord ỹ_κ ≥ κ, v199 §3; 𝒜_{−κ} by Corollary 57 (a) of v196).

*The recurrences.* η_{κ+2} = (1 + Q^κ)·η_κ + 2 (Theorem 209 of v199) and a_{κ+2} = (1 + Q^κ)·a_κ + 2 (Lemma P209 (i) of v196 at j = −κ − 2). So d_{κ+2} = (1 + Q^κ)·d_κ, and

    d_{2m} = d₀·Π_{i=0}^{m−1} (1 + Q^{2i}),        d_{2m+1} = d₁·Π_{i=0}^{m−1} (1 + Q^{2i+1}).

*The sizes.* a_κ = κ − 2𝔇(Q²) + O(Q^{κ−1}) for κ ≥ 1: for odd κ this is Lemma P209 of v196 (𝒜_{−2m−1} = −2m − 1 + 2𝔇(Q²) + O(Q^{2m})); for κ = 2m ≥ 2, 𝒜_{−2m} is A_{−m} of v195 in base Q² (Lemma P209), and A_{−m} = −2m + 2·Σ_{i≥1} [1 − (Qⁱ)∞] + O(Q^m) (Lemma P204 of v195) with Σ_{i≥1} [1 − (Qⁱ)∞] = 𝔇(Q) (classical, as noted there). With Theorem 210: d_κ = O(Q^{κ−1}) for κ ≥ 1.

*The conclusion.* The two products are power series with constant term 2 (for m ≥ 1) and 1. If d₀ ≠ 0 then d_{2m} has the order of d₀ for every m ≥ 1, against d_{2m} = O(Q^{2m−1}). So d₀ = 0, in the same way d₁ = 0, and then every d_κ is 0. ∎

**Corollary 62 (proved).** The statement of §0 item 3.

*Proof.* ỹ₀ = 𝒩⁻_{(2,1)} and ỹ₁ = Q·𝒩⁻_{(0,1)} (Corollary 59 of v198, from Lemma P211 there). By Theorem 211, ỹ₀ = −𝒜₀ = σ\*(Q²) and ỹ₁ = −Q·𝒜₋₁ = Q·σ(−Q) (Corollary 57 (a) of v196). The explicit forms are those of v199 §3: X = 8n + α, Y = 6ν + 1. ∎

**Corollary 63 (proved, given Corollary 21 of v144 and Lemmas P135, P136 of v151).** The statement of §0 item 4.

*Proof.* Theorem 208 of v198 and Theorem 211. ∎

The chain for Observation M78, in order: the lattice values at j ≤ 0 (v195, v196); the collapse of the rule to row sums (Corollary 21 of v144 with Theorems 141, 143 of v145, v146), which uses of the lattice values only their orders; the constant-term form of the lattice values (Theorem 211; the recurrence in v199, the starting values here); the row sums against the theta function (Lemmas P135, P136 of v151); the folding onto the cone (Lemma P211 of v198).

## 4. Numerics

`psi_star/v200/limit.py`, 1 second; exact.

| | statement | result |
|---|---|---|
| 1 | Lemma P214 (i), i ≤ 10 | exact below Q⁶⁰ |
| 2 | Lemma P214 (ii), N ≤ 24, and (iii), N ≤ 24 | the differences have order ≥ N and ≥ N + 2; the first bound is attained |
| 3 | Lemma P214 (iv); Σ_i [1 − (Qⁱ)∞] = 𝔇(Q); Lemma P215 (b) | exact below Q⁶⁰ |
| 4 | Lemma P215 (a), κ ≤ 12, ỹ_κ from the constant terms | exact below Q⁴⁸ |
| 5 | Theorem 210, κ ≤ 12 | the difference has order ≥ κ; attained |
| 6 | a_κ = κ − 2𝔇(Q²) + O(Q^{κ−1}), κ ≤ 12, 𝒜 from its definition | order ≥ κ in all cases |
| 7 | Theorem 211, κ ≤ 12, 𝒜 from its definition | exact below Q⁴⁸ |
| 8 | Corollary 62, σ and σ\* from their q-series | exact below Q⁶⁰ |

Corollary 63: v196 (the rule against the cone sums, k ≤ 4) and `psi_star/v198/rows.py` (all rows, k ≤ 5).

## 5. Remarks

1. **Why the size at large κ is enough.** The recurrence has step two and is of first order in each parity, so each parity has one free constant, and the solution of the homogeneous equation, Π (1 + Q^{2i}) or Π (1 + Q^{2i+1}), does not tend to 0. A difference of the two sequences that does tend to 0 is therefore 0. On the side of the constant terms the growth κ comes from Σ_{n≤N} γ̃_n, that is from the double pole of E(z)·L̃(sz) at z = 1/s (interpretation); the proof uses the coefficients only.
2. **The identities of Corollary 62.** They express σ(−Q) and σ\*(Q²) through the form 4Y² − 3X², that is through Q(√3). For the lattice of the first identity, the sum over a region where the form has the other sign is in the paper of Bringmann, Lovejoy and Rolen (Proposition 3.2 at k = 1: it is σ\*(−q); v199 §3). v196 called the two identities Cohen's theorem written on these lattices; that was said without the change of coordinates, and v199 §5 shows that the change is not a single linear map. Whether they follow from the theorem of Andrews, Dyson, Hickerson and Cohen by a known argument, or stand in the literature in this form, was not checked.
3. **What did not work, or was not used.**

| what was tried | test and outcome | what it means |
|---|---|---|
| the same limit through the G̃_i of v199: lim (η_κ − κ) = 1 − 2𝔇(Q) + Σ_i (Q^{−i}G̃_i − (Q)∞)/(Q)_i | derivation only, not checked; the sum over i is not simpler than (H) | the Laurent coefficients of E·L̃ are the right objects: there the growth is one explicit sum |
| the limit from the singularities of U(w) = CT[Θ·E·L̃(sz)·K_w(z)] at w = ±1/Q | derivation only: three poles pinch at z = 1/s, with a zero of Θ; not carried out | replaced by §1, §2 |
| the starting values from the convergence of Q^{−i}G̃_i alone (no term (−1)ⁱ) | the three-term relation of Lemma P213 of v199 with this condition leaves one free constant (derivation) | one more condition is needed; the limit of η_κ gives both |

4. **The first family.** Theorem 103 of v96 plays for the first family the part that Corollary 62 plays here, and its proof goes through the period relations of the Maass forms. The lattice values of the first family have the constant-term form of Theorem 144 of v149 and the sizes of Lemma P207 of v195. Their recurrence has three terms, so the argument of §3 does not carry over as it stands; whether the sizes fix both constants there was not examined. They do not; v201 finds the second condition and proves Theorem 103 in this way (Theorem 213 there).

## 6. Open

1. The check by the second instance.
2. Theorem 103 of v96 by the method of this addendum (Remark 4): done in v201.
3. The literature on the identities of Corollary 62 (Remark 2).
4. From v198: the series of the second family that belong to the rows 2 ≤ r ≤ k. A first look (derivation; one case checked by hand): Bailey's lemma with ρ₁ = q^{1+j}, ρ₂ = −q^{1+j} on the pairs of the paper would give the series Σ_n (−1)ⁿ(q²; q²)_n·ψ(q^{2n})·H_n(k, ℓ; 0; q) with Laurent polynomials ψ in q^{2n} for the cosets α ≡ 2k mod 4, as in v105 §1; but its argument aq/(ρ₁ρ₂) is −q^{−2j}, so for j ≥ 1 the lemma does not apply and the series diverge for |q| < 1. At q = 1/Q the rule can still be applied to them. For k = 1 and the first such ψ (ψ = −q⁻¹ + q⁻³(1 + q)(1 + q²)·q^{−2n}, coset α = −2) it gives −Q·V₀ + (1 + Q)(1 + Q²)·V₂ = V₀ + 1 + Q = −½𝒩⁻_{(2,1)} + ½(1 + Q + Q + 1), the pattern of Observation M15 of v105. So the middle rows have series at 1/Q, and no convergent series of this type at q. Done for every k and every row in v202 (Theorem 214 there: rule(B²_r) = −½𝒩⁻_{(2k+2−2r,β)} + γ̃_{r−ℓ}).

## Scripts

`psi_star/v200/limit.py` with `run_log.txt` (8 checks, 1 second); `psi_star/v200/README.md`.
