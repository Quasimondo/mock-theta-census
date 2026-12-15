# Mock theta search: addendum v201 (Theorem 103 of v96 without the period relations: the negative cone sums of the first family at k = 1 are the double sums, by the recurrence, the size at large κ, and one vanishing sum that follows from Kronecker's formula)

Session of 9 Dec 2026 (Claude Fable 5.2 with Mario Klingemann). After `addendum-v200.md`. Task: Theorem 103 of v96 by the method of v200.

**Independent check** (Claude Opus, 9 Dec 2026, `psi_star/v201/check_v201.py`, own code; Θ, E, H_κ, the constant terms, the lattice sums and the cone sums of my check of v198; nothing from the scripts of v201; exact, series in Q^{1/2} below Q³⁰; one second). The proofs were read: Lemma P216 (Kronecker's formula at x = y = t, the two halves of L(t) − L(Q/t), Θ = (Q)∞(1 − t²/Q)ϑ(t²)), Lemma P217 (a) (the constant terms of (z⁻¹ − z)L(sz)² and of the symmetric L(sz)L(s/z)) and (b) (c_K = S(K)/(Q)∞², resp. Q^rS(r)/(Q)∞², and Ω′(r) = Q^rγ_r, Ω′(−r) = −γ_r), Lemma P218, Theorem 212 and Theorem 213 (δ_{κ+2} = δ_{κ+1} + Q^κδ_κ, the two conditions, the determinant with constant term −1); Corollary 64. No gap. Numerically: Lemma P216 for the coefficients of z^N, |N| ≤ 16; Lemma P217 (a) with every y_κ (κ < 30) from the constant terms and (b) with every A′_{−κ} from the definition, both 0 below Q³⁰ (control: at w = −1 the second sum is 2Q − 2Q² + …, not 0, as Remark 3 says); Lemma P218 for N ≤ 14; Theorem 212 and the size of −A′_{−κ} for κ ≤ 12; H·g\* − G·h\* = −1 below Q³⁰ (Remark 2, verified); the recurrence of the y_κ used in the proof for κ ≤ 12; Theorem 213 for κ ≤ 14; y₀ = 2P₁, y₁ = 2Q·P₃ with the cone sums, so Theorem 103 of v96 once more. So Theorem 103 now has a proof in which every step is an identity of power series, as the addendum says; the proof of v96 through the period relations stands beside it. *Added later the same day:* Lemma P219, which was added to the addendum after this check, was read (F(x) − F(xQ) = xQ·F(xQ²), the recessive solution r_κ = (−1)^κQ^{κ(κ−1)/2}F(Q^κ) = G·h_κ − H·g_κ, Euler and the Durfee square identity) and checked: r_κ = G·h_κ − H·g_κ for κ ≤ 13, (Q)∞·Σ Q^{n²}/(Q)_n² = 1 and G·h\* − H·g\* = 1 below Q³⁰ (`check_v201.py`, part 7). *15 Dec 2026:* the three shorter proofs from the Lean formalisation (Lemma P217 (b) by the antisymmetry of F(κ, N), Lemma P218 by S(i) = 1 − Q^{i+1}S(i + 1), the order step of Theorem 213 by the recurrence) were read; no gap (each step also holds as stated in the earlier proofs, which this check covered). *15 Dec 2026, later:* the formal proof of Lemma P216 found by the Lean instance (`docs/lean-proof-notes-v201.md`, note 5: Θ₀E = Στ(M)z^M by Lemma P123 of v148, the coordinates x_N = s^{−N}[z^N], the recurrences of ε, u, w, φ, Σu_M = 2(Q)∞ by the pentagonal number theorem, and the antisymmetry d_{−N} = −Q^N·d_N) was read step by step, with d₁ = 0 from the recurrence at N = −1 and the two halves of Σu_M checked by hand; no gap. Every identity of the note and Lemma P216 itself hold exactly in ℤ[z, z⁻¹][[s]] below s⁴⁴ (`psi_star/v201/check_v201_note5.py`).

**Stress test (round 18)** (Gemini Neon (high), 10 Dec 2026; report `docs/psi-star-stress-test-v18_neon.md`, script `psi_star/v204/stress_v18_neon.py`): nothing violated, no logical gap in line-by-line readings of Lemmas P216–P219, Theorems 212–213, and Corollary 64. Independently verified Lemma P216 (`|N| ≤ 24`, `s^{72}`), Lemma P218 (`1 ≤ N ≤ 21`, `Q^{36}`), Theorem 212 (`1 ≤ κ ≤ 16`, exact attained order `2` at `κ = 1` and `κ − 1` for `κ ≥ 2`), Theorem 213 (direct CT `y_κ = −Q^κ A′_{−κ}` for `0 ≤ κ ≤ 16`, `Q^{36}`), Lemma P217 (a) (`Q^{36}`), (b) (`Q^{70}`) plus Remark 3's `w = −1` `ℚ(√2)` Hecke control (`Q^{70}`), Lemma P219 (`r_κ = G h_κ − H g_κ` for `κ ≤ 17`, Durfee square, `H g* − G h* = −1` below `Q^{150}`), and Corollary 64 (`Q^{300}`).

Labels: **proved** (a complete argument is written here), **classical**.

Notation of v149, v195 and v200. s = Q^{1/2}; Θ(z) = (Q)∞(z²)∞(z⁻²)∞, E(z) = 1/((sz)∞(s/z)∞), H_κ, CT, e_{m,j}; γ_n = Σ_{b=0}^{n−1} Q^{b(n−1−b)}, L(x) = Σ_{n≥1} γ_n xⁿ = Σ_{a,b≥0} Q^{ab}x^{a+b+1}; S(i) = Σ_{j≥0} (−1)ʲQ^{j(j+1)/2+ji}; 𝔇 = Σ_{n≥1} Qⁿ/(1 − Qⁿ). The constant terms of the first family (ỹ_κ in v149; written y_κ here, because v198 to v200 use ỹ_κ for the second family):

    y_κ = Q^{κ/2}·CT[Θ(z)·E(z)·H_κ(z)·L(sz)].

The double sums (v195): Ω′(K) = Σ_{a=1}^{K} Q^{a(K+1−a)} (oriented for K < 0), A′_j = Σ_{N≥0} (Q^{N+1})∞·Ω′(N + j); so A′₀ = (Q)∞·Σ_{a,b≥1} Q^{ab}/(Q)_{a+b−1}. P₁, P₃ are the negative cone sums of (p, p′) = (5, 3) with (α, β) = (3, 1) and (1, 1) (weight ½ on the edge). g_κ, h_κ are the polynomials with x_{κ+2} = x_{κ+1} + Q^κx_κ, (g₀, g₁) = (0, 1), (h₀, h₁) = (1, 0); G, H are the Rogers–Ramanujan series, the limits of g_κ, h_κ (classical; v195 §5). O(Q^m) is a power series divisible by Q^m.

---

## 0. Summary

1. **Theorem 213 (proved; §4).** y_κ = −Q^κ·A′_{−κ} for every κ ≥ 0. For κ = 0, 1, with Lemma P130 of v149:

       P₁ = −½·A′₀,        P₃ = −½·A′₋₁.

   This is Theorem 103 of v96. The proof uses the recurrence of the y_κ (v149), the three-term relation of the A′_j (v195), Lemmas P216 to P218 and Theorem 212 below, and two classical facts: Kronecker's formula and the limits of Schur's polynomials. It does not use the period relations of the Maass forms (Theorems 99 to 102 of v93 to v96 and what they rest on).
2. **Lemma P216 (proved, from Kronecker's formula, classical; §1).** Θ(z)·E(z)² = (z⁻¹ − z)·(L(sz) − L(s/z))/(s·(Q)∞).
3. **Lemma P217 (proved; §2).** Σ_{κ≥0} y_κ/(Q)_κ = 0 and Σ_{κ≥0} Q^κ·A′_{−κ}/(Q)_κ = 0.
4. **Theorem 212 (proved; §3).** Q^{−κ}·y_κ = 2κ − 1 − 2𝔇 + O(Q^{κ−1}) for κ ≥ 1. The lattice values have the same size: −A′_{−κ} = 2κ − 1 − 2𝔇 + O(Q^{κ−1}) (Lemma P207 of v195).
5. **How.** The two sequences satisfy the same recurrence with three terms, so their difference has two free constants. The size at large κ gives one linear condition on them (as foreseen in v195 §5), the vanishing sums of Lemma P217 a second one, and the determinant of the two conditions is −1 + O(Q).
6. **Corollary 64 (proved; §4).** H·P₁ + G·P₃ = ½ − 𝔇 − 𝔭 (Corollary 56 of v195, there given Theorem 103), and the statements of v97 to v197 that are labelled "given Theorem 103" have with Theorem 213 a basis in which every step is an identity of power series.

---

## 1. The weight Θ·E² as a Lambert series

**Lemma P216 (proved, from Kronecker's formula, classical).** In ℚ[z, z⁻¹][[s]]:

    Θ(z)·E(z)² = (z⁻¹ − z)·(L(sz) − L(s/z)) / (s·(Q)∞).

*Proof.* Kronecker's formula (classical; the case a = y, b = yQ of Ramanujan's ₁ψ₁ sum): for |Q| < |x| < 1,

    Σ_{n∈ℤ} xⁿ/(1 − y·Qⁿ) = (Q)∞²·(xy)∞(Q/(xy))∞ / ((x)∞(Q/x)∞(y)∞(Q/y)∞).

Put x = y = t with |Q| < |t| < 1, and ϑ(x) = (x)∞(Q/x)∞. For n ≥ 0, tⁿ/(1 − tQⁿ) = Σ_{a≥0} Q^{na}t^{n+a}; for n = −c < 0, t^{−c}/(1 − tQ^{−c}) = −Σ_{a≥0} Q^{c(a+1)}t^{−c−a−1}. So t·Σ_n tⁿ/(1 − tQⁿ) = Σ_{n,a≥0} Q^{na}t^{n+a+1} − Σ_{c,a′≥1} Q^{ca′}t^{1−c−a′} = L(t) − L(Q/t), that is

    L(t) − L(Q/t) = t·(Q)∞²·ϑ(t²)/ϑ(t)².

With t = sz: E(z) = 1/ϑ(t) and Θ(z) = (Q)∞(t²/Q)∞(Q/t²)∞ = (Q)∞(1 − t²/Q)·ϑ(t²). So Θ·E² = (Q)∞(1 − t²/Q)·ϑ(t²)/ϑ(t)² = (1/t − t/Q)·(L(t) − L(Q/t))/(Q)∞, and 1/t − t/Q = (z⁻¹ − z)/s. Both sides are analytic in |s| < |z| < 1/|s|, so their Laurent coefficients in z agree, as functions of s and hence as power series. ∎

## 2. Two sums that vanish

**Lemma P217 (proved).** (a) Σ_{κ≥0} y_κ/(Q)_κ = 0. (b) Σ_{κ≥0} Q^κ·A′_{−κ}/(Q)_κ = 0.

*Proof.* (a) Σ_κ s^κH_κ(z)/(Q)_κ = E(z) (the generating function of the H_κ; the q-binomial series twice). So Σ_κ y_κ/(Q)_κ = CT[Θ·E²·L(sz)], which by Lemma P216 is

    (1/(s(Q)∞))·CT[(z⁻¹ − z)·L(sz)²] − (1/(s(Q)∞))·CT[(z⁻¹ − z)·L(sz)·L(s/z)].

L(sz)² contains only the powers z², z³, …, so the first constant term is 0. L(sz)·L(s/z) is symmetric under z → 1/z, so its coefficients of z and z⁻¹ are equal and the second constant term is 0.

(b) (Q^{N+1})∞ = (Q)∞/(Q)_N, so A′_{−κ} = (Q)∞·Σ_{K≥−κ} Ω′(K)/(Q)_{K+κ}, and with N = K + κ

    Σ_κ Q^κA′_{−κ}/(Q)_κ = (Q)∞·Σ_{κ,N≥0} F(κ, N),        F(κ, N) = Q^κ·Ω′(N − κ)/((Q)_κ(Q)_N).

Ω′(0) = 0, and for r ≥ 1: Ω′(r) = Q^r·γ_r (a = b + 1: (b + 1)(r − b) = r + b(r − 1 − b)) and Ω′(−r) = −γ_r (the oriented sum; a = −b: (−b)(1 − r + b) = b(r − 1 − b)). So F(κ, N) has order at least max(κ, N) (for a fixed power of Q only finitely many pairs contribute, and the double sum may be rearranged), and F is antisymmetric: F(κ, κ) = 0, and for N = κ + r, r ≥ 1: Q^κ·Ω′(N − κ) = Q^κ·Q^rγ_r = Q^Nγ_r = −Q^N·Ω′(κ − N), with the same denominator, so F(κ, N) = −F(N, κ). The sum over all pairs is therefore 0. ∎

*On this proof of (b).* It is the one found by the Lean instance while formalising the lemma (`MockTheta.ZS.lemmaP217_b` with `Ωp_anti`, `hasSum_F217` in `lean/MockTheta/LemmaP217.lean`; `docs/lean-proof-notes-v201.md`, note 1) and it is checked in Lean. The proof written here before (in the release 2.0.0, and the one read by the second instance and in the stress tests) summed over K first, with c_K = Σ_κ Q^κ/((Q)_κ(Q)_{K+κ}) evaluated by Lemma P214 (i) of v200 as S(K)/(Q)∞² and Q^rS(r)/(Q)∞²; the cancellation Q^rγ_r·S(r) − γ_r·Q^rS(r) is the same one, but the inner sums need not be evaluated, and Lemma P214 (i) is not used.

*Remark.* (b) is the symmetry of 1/((t)∞(Q/t)∞) under t → Q/t against the antisymmetry of Σ_K Ω′(K)t^{−K} = L(Q/t) − L(t). By Lemma P216 the same function L(t) − L(Q/t) is the theta quotient on the other side.

## 3. The size of the constant terms

**Lemma P218 (proved).** Let φ_L(N) = (Q)∞²·s^{−N}·[z^N](E(z)L(sz)) for N ≥ 1 and ψ_L(N) = (Q)∞²·s^{−N}·[z^{−N}](E(z)L(sz)) for N ≥ 0. Then φ_L(N) = 2N − 1 + 𝔇 + O(Q^{N−1}) and ψ_L(N) = 𝔇 + O(Q^{N+2}).

*Proof.* As in Lemma P214 (ii), (iii) of v200, with γ in place of γ̃: φ_L(N) = Σ_{n=1}^{N} γ_n·S(N − n) + Σ_{d≥1} γ_{N+d}·Q^d·S(d) and ψ_L(N) = Σ_{n≥1} γ_n·Qⁿ·S(N + n). Here γ₁ = 1 and γ_n = 2 + ρ_n for n ≥ 2 with ρ_n = Σ_{b=1}^{n−2} Q^{b(n−1−b)} = O(Q^{n−2}), and Σ_{n≥2} ρ_n = Σ_{b,c≥1} Q^{bc} = 𝔇.

*The identity S(i) = 1 − Q^{i+1}·S(i + 1) for i ≥ 0.* In S(i) = Σ_{j≥0} (−1)ʲQ^{j(j+1)/2+ij} the term j = 0 is 1, and with j = j′ + 1: (j′ + 1)(j′ + 2)/2 + i(j′ + 1) = (i + 1) + j′(j′ + 1)/2 + (i + 1)j′. In particular S(i) = 1 + O(Q^{i+1}).

*φ_L.* Apply the identity to every S(N − n) of the first sum and put d = N − n + 1:

    φ_L(N) = Σ_{n=1}^{N} γ_n + Σ_{d≥1} (γ_{N+d} − [d ≤ N]·γ_{N+1−d})·Q^d·S(d).

Every term of the second sum is O(Q^{N−1}): for d ≤ N − 1 both indices are at least 2 and γ_{N+d} − γ_{N+1−d} = ρ_{N+d} − ρ_{N+1−d} = O(Q^{N−1−d}), which the factor Q^d brings to O(Q^{N−1}); for d ≥ N the factor Q^d is enough. And Σ_{n=1}^{N} γ_n = 1 + 2(N − 1) + Σ_{n=2}^{N} ρ_n = 2N − 1 + 𝔇 + O(Q^{N−1}).

*ψ_L.* ψ_L(N) = Σ_{n≥1} γ_nQⁿ·(1 + O(Q^{N+n+1})) = L(Q) + O(Q^{N+3}), and L(Q) = Σ_{a,b≥0} Q^{(a+1)(b+1)} = 𝔇. (One order better than stated; the statement is kept.) ∎

*On this proof.* The termwise cancellation through S(i) = 1 − Q^{i+1}S(i + 1) was found by the Lean instance (`Sth_rec` in `lean/MockTheta/Theorem212.lean`, `MockTheta.ZS.lemmaP218` in `lean/MockTheta/LemmaP215a.lean`; `docs/lean-proof-notes-v201.md`, note 2; there with the recurrence γ_{m+2} = Q^mγ_m + 2 in the place of the ρ_n) and is checked in Lean. The proof written here before (in the release 2.0.0, read by the second instance and in the stress tests) expanded S over j, summed 2·(−1)ʲQ^{j(j+1)/2}/(1 − Qʲ) for the first sum, evaluated 2·Σ_{d≥1} Q^dS(d) for the second, and cancelled the two. The same shortening applies to Lemma P214 (ii) of v200 (there γ̃_n = 1 + ρ_n with ρ_n = O(Q^{n−1}), and the terms of the second sum are O(Q^N)); the text of v200 is left as it is.

**Theorem 212 (proved).** Q^{−κ}·y_κ = 2κ − 1 − 2𝔇 + O(Q^{κ−1}) for every κ ≥ 1.

*Proof.* Lemma P215 (a) of v200 holds with L in place of L̃ (its proof does not use L̃): (Q)∞²·Q^{−κ}y_κ = Σ_j (−1)ʲQ^{j(j+1)/2}·e_{κ,j}·(φ_L(κ + 2j) + ψ_L(κ + 2j)). With e_{κ,j} = ((Q)∞/(Q)_j)(1 + O(Q^κ)), Lemma P218 and Lemma P215 (b) of v200:

    (Q)∞·Q^{−κ}y_κ = Σ_j (−1)ʲQ^{j(j+1)/2}·(2κ + 4j − 1 + 2𝔇)/(Q)_j + O(Q^{κ−1}) = (Q)∞·(2κ − 1 + 2𝔇 − 4𝔇) + O(Q^{κ−1}). ∎

## 4. The proof of Theorem 103

**Theorem 213 (proved).** y_κ = −Q^κ·A′_{−κ} for every κ ≥ 0; in particular P₁ = −½A′₀ and P₃ = −½A′₋₁.

*Proof.* *The recurrences.* y_{κ+2} = Q^{κ+2}·(y_κ + 2) + Q·y_{κ+1} for κ ≥ 0: this is part (γ) of the proof of Theorem 144 of v149 (Lemmas P126 to P129 there; it does not involve the cone sums). The sequence a_κ = −Q^κA′_{−κ} satisfies the same: Lemma P207 (ii) of v195 at j = −κ − 1 is A′_{−κ−2} = A′_{−κ−1} + Q^κA′_{−κ} − 2.

The difference d_κ = y_κ − a_κ satisfies d_{κ+2} = Q^{κ+2}·d_κ + Q·d_{κ+1}, and Q divides d₁ = 2Q·P₃ + Q·A′₋₁ (y₁ = 2Q·P₃ by Lemma P130 of v149). If Q^κ divides d_κ and Q^{κ+1} divides d_{κ+1}, then Q^{κ+2} divides d_{κ+2}; so by induction Q^κ divides d_κ for every κ, δ_κ = Q^{−κ}·d_κ is a power series, and δ_{κ+2} = δ_{κ+1} + Q^κ·δ_κ. (This step is from the Lean formalisation, `theorem213_of` in `lean/MockTheta/Theorem213.lean`; before, the order of y_κ was taken from Lemma P215 (a) of v200, which is now used only through Theorem 212.) Hence δ_κ = δ₀·h_κ + δ₁·g_κ.

*First condition.* By Theorem 212 and Lemma P207 (iii) of v195, δ_κ = O(Q^{κ−1}) for κ ≥ 1. Since h_κ → H and g_κ → G: H·δ₀ + G·δ₁ = 0.

*Second condition.* By Lemma P217, Σ_κ Q^κδ_κ/(Q)_κ = Σ_κ (y_κ − a_κ)/(Q)_κ = 0, that is h\*·δ₀ + g\*·δ₁ = 0 with h\* = Σ_κ Q^κh_κ/(Q)_κ and g\* = Σ_κ Q^κg_κ/(Q)_κ.

*The determinant.* H·g\* − G·h\* is a power series with constant term −1: H and G have constant term 1, g\* has constant term g₀ = 0 and h\* has constant term h₀ = 1. So it is a unit, and δ₀ = δ₁ = 0. Then δ_κ = 0 for every κ.

*The cone sums.* y₀ = 2P₁ and y₁ = 2Q·P₃ (Lemma P130 of v149). ∎

In the form of v96: −½A′₀ = −½(Q)∞·Σ_{a,b≥1} Q^{ab}/(Q)_{a+b−1}, the first identity of Theorem 103; the second is its companion with A′₋₁. In the language of v101, v102: the lattice values u_{−κ} of v145 to v153, defined there from the cone sums, are the values Ĝ(−Q^{−κ}) = ½Q^κA′_{−κ} of the double sums (Lemma P80 of v102).

**Corollary 64 (proved).** H·P₁ + G·P₃ = ½ − 𝔇 − 𝔭, with 𝔭 as in Corollary 56 of v195.

*Proof.* Corollary 56 of v195 and Theorem 213. (Without Theorem 213 it is the first condition above, δ₀H + δ₁G = 0, together with Corollary 56.) ∎

**What changes.** Theorem 103 was proved in v96 from the period relations (Theorem 102 there, Theorem 99 of v95, and through them Theorem Y′ of v35 and Proposition M of v24). Theorem 213 is a second proof whose steps are identities between power series in Q: Lemmas P123 to P130 of v148, v149 (constant terms, moments, the folding onto the cone), Lemma P207 of v195 (the double sums), Lemmas P214, P215 of v200, and this addendum. The statements labelled "given Theorem 103" keep their labels; they no longer need the analytic chain. The period relations themselves are not touched by this.

## 5. Numerics

`psi_star/v201/first.py`, 1 second; exact.

| | statement | result |
|---|---|---|
| 1 | Lemma P216, the coefficients of z^N for \|N\| ≤ 14 | exact below s⁹⁰ |
| 2 | Lemma P217 (a); y_κ from the constant terms for κ ≤ 12, by the recurrence beyond | 0 below Q⁶⁰ |
| 3 | Lemma P217 (b); A′_{−κ} from the definition for κ ≤ 12, by the recurrence beyond | 0 below Q⁶⁰ |
| 4 | Lemma P218 (N ≤ 24) and Theorem 212 (κ ≤ 12) | the orders of the differences are at least the bounds; the bounds of φ_L and of Theorem 212 are attained |
| 5 | −A′_{−κ} = 2κ − 1 − 2𝔇 + O(Q^{κ−1}), κ ≤ 12 | attained |
| 6 | H·g\* − G·h\* (Lemma P219, Remark 2) | equal to −1 below Q⁶⁰ |
| 7 | Theorem 213, κ ≤ 12, both sides from their definitions | exact below Q⁶⁰ |
| 8 | 2P₁ = −A′₀, 2P₃ = −A′₋₁, cone sums against double sums | exact below Q⁶⁰ |

## 6. Remarks

1. **The second condition.** v195 §5 found that the limit gives one relation and that a second was missing. It is the value of the generating function Σ_κ y_κ w^κ/(Q)_κ at w = 1: there the kernel of the q-Hermite polynomials is E itself, the weight becomes Θ·E², and this weight is (z⁻¹ − z) times the antisymmetric part of L. On the side of the double sums the same point w = 1 is where 1/((t)∞(Qw/t)∞) becomes symmetric under t → Q/t.
2. **Lemma P219 (proved).** H·g\* − G·h\* = −1 exactly. (Only the constant term is used in §4. This lemma was added after the check recorded at the top.) Let F(x) = Σ_{n≥0} xⁿQ^{n²}/(Q)_n and r_κ = (−1)^κ·Q^{κ(κ−1)/2}·F(Q^κ). From F(x) − F(xQ) = Σ_{n≥1} xⁿQ^{n²}/(Q)_{n−1} = xQ·F(xQ²): F(Q^κ) = F(Q^{κ+1}) + Q^{κ+1}F(Q^{κ+2}), hence r_{κ+2} = r_{κ+1} + Q^κ·r_κ. With r₀ = F(1) = G and r₁ = −F(Q) = −H: r_κ = G·h_κ − H·g_κ, the recessive solution. Then Σ_κ Q^κr_κ/(Q)_κ = Σ_n (Q^{n²}/(Q)_n)·Σ_κ (−1)^κQ^{κ(κ−1)/2}Q^{(n+1)κ}/(Q)_κ = Σ_n Q^{n²}·(Q^{n+1})∞/(Q)_n = (Q)∞·Σ_n Q^{n²}/(Q)_n² = 1 (the Durfee square identity, classical). So G·h\* − H·g\* = 1.
3. **What did not work.**

| what was tried | test and outcome | what it means |
|---|---|---|
| the argument of v200 as it stands | the homogeneous relation δ_{κ+2} = δ_{κ+1} + Q^κδ_κ has a recessive solution of order κ(κ − 1)/2, which the size at large κ does not see | one condition only (v195 §5) |
| excluding the recessive solution because both sequences are κ·F₁(Q^κ) + F₀(Q^κ) with power series F₀, F₁ | the double sums contain Σ_{b=1}^{κ−1} Q^{b(κ−b)}/(1 − Q^b), with terms of order κ²/4 that are no power series in Q^κ (derivation) | no |
| the value at w = −1 | Θ·E·K₋₁ = (Q)∞(z²; Q²)∞(z⁻²; Q²)∞, so Σ_κ (−1)^κy_κ/(Q)_κ = (1/(−Q)∞)·Σ_{m≥1} (−1)^m Q^{m²}(1 + Q^{2m})γ_{2m} (checked below Q⁵⁰), a sum of Hecke type for Q(√2); the other side, Σ_κ (−Q)^κA′_{−κ}/(Q)_κ, is not 0 (2Q − 2Q² + 2Q³ − 6Q⁴ + …) | a true identity, but no easier than Theorem 103; w = 1 is the point where both sides vanish |
| a family in a variable x (γ_n(x) = Σ_b x^bQ^{b(n−1−b)}) with a trivial case x = 0 | at x = 0 the lowest terms of the two sides are −Q² and −Q (by hand) | the identity is not a member of that family |

4. **The second family.** The proof of v200 did not need a second condition, because there the recurrence has step two. The identity of Lemma P216 is not used there.

## 7. Open

1. The check by the second instance.
2. The same for the general member: whether the families of v85 to v96 (other z) have constant-term forms to which this applies. Not examined.
3. From v200: the literature on the formulas of Corollary 62 there.

## Scripts

`psi_star/v201/first.py` with `run_log.txt` (8 checks, 1 second); `psi_star/v201/README.md`.
