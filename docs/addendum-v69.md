# Mock theta search: addendum v69 (a law on the theta group with a 2×2 matrix: all solutions of the law of (φ₀, φ₁), and the one of slowest growth)

Session of 30 Nov 2026 (Claude Fable 5.2 with Mario Klingemann). Task: open item 2 of `addendum-v68.md` §4, for the pair (φ₀, φ₁) of v36. Result: the solutions of its law form a free module with two explicit generators over the entire functions of Z (Theorem 57), and (φ₀, φ₁) is the only solution below an explicit growth rate (Theorem 58). The generators are built from the Rogers–Ramanujan functions and Weber's functions. Scripts and output are in `psi_star/v69/`.

**Independent check** (Claude Opus, 30 Nov 2026, `psi_star/v69/check_v67_69.py`, own code: Weber's functions, θ₃, η, the Rogers–Ramanujan functions, the Lambert series of 𝔪 and the generators implemented from the text, with r^a = e^{πiaτ}; exact power series for leading coefficients; nothing from `psi_star/v57`–`v69`; a spot check, 35 digits). At τ = 0.3 + 0.8i, −1.4 + 0.6i, 2.3 + 0.9i: (RR), the S-law and 𝔤D𝔥 − 𝔥D𝔤 = η⁴/5 (D by numerical differentiation); (H) for v⁽⁰⁾, v⁽¹⁾, u, ũ and Z·ũ (≤ 3·10⁻³⁴); det(v⁽⁰⁾, v⁽¹⁾) = θ₃^{−2}χ₀𝔣¹⁸η⁴/5. At τ = 9i the leading coefficients 12, 24 of u and 21/2, 3/2 of Z·ũ. Theorem 58 (a) at ϱ = 0.5, 0.9, 0.99 (holds; 5.4·10⁴ against 2.9·10⁶ at 0.99). Read: Theorem 57 (invariance of A, B, holomorphy at i through the eigenline of 𝒮, E_B(0) = 60E_A(0)), Theorem 58 (b); no gap found. Not checked: Lemma P30 numerically.

*Further check (Claude Opus, 9 Dec 2026, `psi_star/v69/check_further_v67_69.py`, the modular functions of my `check_v67_69.py` taken by name, the rest typed in from the text; 30 digits):* **Lemma P29** (b), the leading coefficients a₁(0) = 1, a₂(0) = −1, b₁(0) = 11/60, b₂(0) = 1/60, at τ = 9i (to 10⁻¹⁰; (a) and (c) were in the first check). **Lemma P30**: at τ = 1 − 1/w, w = 3i, 0.4 + 4i, −0.3 + 5i, 𝒰⁻¹u/κ̂ and 𝒰⁻¹ũ/κ̂ against (−18q_w^{11/60}, −6q_w^{−1/60}) and (−24q_w^{11/60}, O(q_w^{59/60})): the relative errors are 8.0·|q_w| and the second component of ũ is 168·|q_w^{59/60}|, the same constants at all three w; |v⁽⁰⁾|, |v⁽¹⁾| ≤ 5.7·|w|^{1/2}e^{πY/30} and |det| ≥ 3.2·|w|e^{−πY/3} for Y = 2 … 10. The proofs of Lemmas P29, P30 were read; no gap. My slip: the first run asked for those two constants to be below 50 and 100, an arbitrary threshold (168 is the constant of the O-term); the test now asks that they do not change with w.

Labels: **proved** (a complete argument is written here; it has not been checked by anyone else), **proved, given …**, **verified**, **classical** (a textbook fact, quoted from memory and checked numerically here).

Notation of v36, v67, v68. Im τ > 0, r = e^{πiτ}, q = r²; r^a = e^{πiaτ}; ε = log(1/|r|); ps(r) a power series converging for |r| < 1. s_j = sin(jπ/5), 𝒮 = (2/√5)·[s₂, s₁; s₁, −s₂] (𝒮² = 1, det 𝒮 = −1). The fifth-order functions φ₀(r) = Σ r^{n²}(−r;r²)ₙ, φ₁(r) = Σ r^{(n+1)²}(−r;r²)ₙ and Φ̃ = (r^{−1/120}φ₀(r), r^{−49/120}φ₁(r))ᵀ; Theorem 28 (i) of v36: Φ̃(τ) = (−iτ)^{−1/2}·𝒮·Φ̃(−1/τ) + N(τ). Weber's 𝔣, 𝔣₁, 𝔣₂, θ₃ = φ(r) = Σ r^{n²}, χ₀ = (𝔣₁⁸ − 𝔣₂⁸)/𝔣⁸, Z = 𝔣^{−24} = r/(−r;r²)²⁴∞, η(τ) = q^{1/24}(q;q)∞. The Rogers–Ramanujan functions G(q) = 1/((q;q⁵)∞(q⁴;q⁵)∞), H(q) = 1/((q²;q⁵)∞(q³;q⁵)∞),

  𝔤 = q^{−1/60}G(q),  𝔥 = q^{11/60}H(q),  g̃ = (𝔥, −𝔤)ᵀ,  D = (1/2πi)·d/dτ.

A pair v = (v₁, v₂)ᵀ has the shape of Φ̃ if v₁ = r^{−1/120}·ps(r) and v₂ = r^{71/120}·ps(r). The homogeneous law is (H): v(τ) = (−iτ)^{−1/2}·𝒮·v(−1/τ).

---

## 0. Summary

1. **Theorem 57 (proved; classical facts).** Let

     v⁽⁰⁾ = θ₃·χ₀·𝔣⁹·g̃,  v⁽¹⁾ = θ₃^{−3}·𝔣⁹·D g̃,  u = v⁽⁰⁾ + 60v⁽¹⁾,  ũ = −½v⁽⁰⁾ + 60v⁽¹⁾.

   The pairs of the shape of Φ̃ that satisfy (H) are exactly E₁(Z)·u + E₂(Z)·Z·ũ with E₁, E₂ entire. Here u = (12r^{−1/120}(1 + …), 24r^{71/120}(1 + …)) and Z·ũ = ((21/2)·r^{119/120}(1 + …), (3/2)·r^{71/120}(1 + …)).
2. **Theorem 58 (proved; the existence of the solution Φ̃ given Theorem 28 (i) of v36).** |φ₀(r)| and |φ₁(r)/r| are at most (1 + √(π/ε))·e^{(log 2)²/(4ε)}. A solution of (H) of the shape of Φ̃ with |r^{1/120}v₁| + |r^{−71/120}v₂| ≤ C·e^{κ/ε}, κ ≤ π²/30, is 0. So Φ̃ is the only solution of the law of Theorem 28 of its shape below the rate π²/30 = 0.329; the bound for Φ̃ has the rate (log 2)²/4 = 0.120. The exact rate of φ₀, φ₁ at r → +1 is π²/120 (Theorem 62 (e) of v71); at r = −1 there is no growth (v70, Theorem 61).
3. **How the generators arise.** The pair (𝔥, −𝔤) has the matrix −𝒮 under τ → −1/τ, and the exponents of r that Φ̃ needs after multiplication with 𝔣⁹. The scalar factors θ₃χ₀𝔣⁹ (weight ½, sign −) and θ₃^{−3}𝔣⁹ (weight −3/2, for the derivative, of weight 2) are of the kind of Theorem 55. The determinant of the two vectors is θ₃^{−2}χ₀𝔣¹⁸η⁴/5, which vanishes only at the elliptic points, where every solution lies on one line; so every solution is a combination with coefficients that are functions of Z.
4. **At the cusp 1** (τ = 1 − 1/w) u has the size 6√2·|w|^{1/2}e^{π·Im w/30} and ũ the size 24√2·|w|^{1/2}e^{−11π·Im w/30}, in two different directions. So the smallest growth of a non-zero solution of the right shape is that of u, and Z·ũ grows like e^{49π·Im w/30}.

---

## 1. The generators

**(RR) (Rogers–Ramanujan; classical).** (𝔤, 𝔥)ᵀ(−1/τ) = 𝒮·(𝔤, 𝔥)ᵀ(τ); (𝔤, 𝔥)ᵀ(τ + 1) = diag(e^{−2πi/60}, e^{22πi/60})·(𝔤, 𝔥)ᵀ(τ); 𝔤·D𝔥 − 𝔥·D𝔤 = η⁴/5.

Consequences: g̃(−1/τ) = −𝒮·g̃(τ); (D g̃)(−1/τ) = −τ²·𝒮·(D g̃)(τ) (differentiate); det(g̃, D g̃) = η⁴/5.

**Lemma P29 (proved, given (RR), (W)).**

- (a) v⁽⁰⁾ and v⁽¹⁾ satisfy (H).
- (b) v⁽⁰⁾ = (r^{−1/120}a₁, r^{−49/120}a₂), v⁽¹⁾ = (r^{−1/120}b₁, r^{−49/120}b₂) with power series a_j, b_j in r, a₁(0) = 1, a₂(0) = −1, b₁(0) = 11/60, b₂(0) = 1/60.
- (c) det(v⁽⁰⁾, v⁽¹⁾) = θ₃^{−2}·χ₀·𝔣¹⁸·η⁴/5. It vanishes exactly at the points of Γ_θ·i, to first order.

*Proof.* (a) α = θ₃χ₀𝔣⁹ satisfies α(−1/τ) = −(−iτ)^{1/2}α(τ), and β = θ₃^{−3}𝔣⁹ satisfies β(−1/τ) = (−iτ)^{−3/2}β(τ) (by (W): 𝔣(−1/τ) = 𝔣(τ), 𝔣₁(−1/τ) = 𝔣₂(τ), so χ₀(−1/τ) = −χ₀(τ); and θ₃(−1/τ) = (−iτ)^{1/2}θ₃(τ)). So v⁽⁰⁾(−1/τ) = (−iτ)^{1/2}𝒮v⁽⁰⁾(τ), and v⁽¹⁾(−1/τ) = −τ²(−iτ)^{−3/2}𝒮v⁽¹⁾(τ) = (−iτ)^{1/2}𝒮v⁽¹⁾(τ) since −τ² = (−iτ)². With 𝒮² = 1 this is (H). (b) 𝔣⁹ = r^{−3/8}(−r;r²)⁹∞, 𝔥 = r^{11/30}H(r²), 𝔤 = r^{−1/30}G(r²), and −3/8 + 11/30 = −1/120, −3/8 − 1/30 = −49/120; θ₃, χ₀ are power series with constant term 1; D𝔥 = (11/60)𝔥(1 + O(q)), D𝔤 = −(1/60)𝔤(1 + O(q)). (c) det(αg̃, βDg̃) = αβ·det(g̃, Dg̃); η, θ₃, 𝔣 have no zeros, χ₀ has simple zeros on Γ_θ·i (Lemma P26 of v67). ∎

**Theorem 57 (proved, given (RR), (W), (Γ), Lemma P25).** A pair v of the shape of Φ̃ satisfies (H) if and only if v = E₁(Z)·u + E₂(Z)·Z·ũ with entire functions E₁, E₂.

*Proof.* The pairs E₁(Z)u + E₂(Z)Zũ satisfy (H), because Z is invariant. Their shape: by Lemma P29 (b), u = (r^{−1/120}(12 + O(r)), r^{−49/120}·O(r)) and ũ = (r^{−1/120}(21/2 + O(r)), r^{−49/120}(3/2 + O(r))), and Z = r(1 + O(r)).

Conversely let v have the shape and satisfy (H). Put A = det(v, v⁽¹⁾)/det(v⁽⁰⁾, v⁽¹⁾), B = det(v⁽⁰⁾, v)/det(v⁽⁰⁾, v⁽¹⁾), so that v = A·v⁽⁰⁾ + B·v⁽¹⁾. For solutions x, y of (H), det(x, y)(−1/τ) = (−iτ)·det 𝒮·det(x, y)(τ), and det(x, y) is r^{−50/120} times a function of r; so A and B are invariant under Γ_θ. They are meromorphic with at most simple poles, on Γ_θ·i. At τ = i, (H) reads x(i) = 𝒮x(i): every solution has its value in the eigenspace of 𝒮 for the eigenvalue 1, which is a line. So det(v, v⁽¹⁾) and det(v⁽⁰⁾, v) vanish at i, A and B are holomorphic at i and hence on the half-plane, and A = E_A(Z), B = E_B(Z) with E_A, E_B holomorphic for Z ≠ 0 (Lemma P25). Near r = 0, with v = (r^{−1/120}c₁, r^{71/120}c₂):

  A = (c₁b₂ − r·c₂b₁)/(a₁b₂ − a₂b₁),  B = (r·a₁c₂ − a₂c₁)/(a₁b₂ − a₂b₁),  (a₁b₂ − a₂b₁)(0) = 1/5,

so E_A, E_B are entire, with E_A(0) = c₁(0)/12 and E_B(0) = 5c₁(0) = 60·E_A(0). Finally v⁽⁰⁾ = ⅔(u − ũ) and v⁽¹⁾ = (u + 2ũ)/180, so v = E₁u + Fũ with E₁ = ⅔E_A + E_B/180 and F = −⅔E_A + E_B/90; F(0) = 0, so F = Z·E₂. ∎

## 2. Growth

**Lemma P30 (proved, given (RR), (W)).** Let τ = 1 − 1/w, Im w = Y ≥ 1, q_w = e^{2πiw}, κ̂ = e^{−3πi/8}(−iw)^{1/2}√2, and 𝒰 = −diag(e^{22πi/60}, e^{−2πi/60})·𝒮 (a unitary matrix). Then

  u = κ̂·𝒰·(−18q_w^{11/60}(1 + O(q_w)), −6q_w^{−1/60}(1 + O(q_w)))ᵀ,  ũ = κ̂·𝒰·(−24q_w^{11/60}(1 + O(q_w)), O(q_w^{59/60}))ᵀ,

|v⁽⁰⁾|, |v⁽¹⁾| ≤ C·|w|^{1/2}e^{πY/30}, and |det(v⁽⁰⁾, v⁽¹⁾)| ≥ c·|w|·e^{−πY/3}.

*Proof.* g̃(τ) = g̃(1 + (−1/w)) = 𝒰·g̃(w) by (RR), and (D g̃)(τ) = w²·𝒰·(D g̃)(w) (dw/dτ = w²). By (W), as in Theorem 55 (c): α(τ) = e^{−3πi/8}(−iw)^{1/2}·θ₂(w)[𝔣(w)⁸ + 𝔣₁(w)⁸]𝔣₂(w) = 4κ̂(1 + O(q_w)) and β(τ)·w² = −e^{−3πi/8}(−iw)^{1/2}·𝔣₂(w)⁹/θ₂(w)³ = −2κ̂(1 + O(q_w)) (w² = −(−iw)²). With g̃(w) = (q_w^{11/60}(1 + O(q_w)), −q_w^{−1/60}(1 + O(q_w))) and (D g̃)(w) = ((11/60)q_w^{11/60}(1 + O(q_w)), (1/60)q_w^{−1/60}(1 + O(q_w))): u = 𝒰·[α·g̃(w) + 60βw²·(Dg̃)(w)] has the coordinates (4 − 22)κ̂q_w^{11/60} and (−4 − 2)κ̂q_w^{−1/60}; ũ = 𝒰·[−½α·g̃(w) + 60βw²·(Dg̃)(w)] has (−2 − 22)κ̂q_w^{11/60} and (2 − 2)κ̂q_w^{−1/60}. The determinant is α·βw²·det 𝒰·η(w)⁴/5, |det 𝒰| = 1, and |η(w)|⁴ = e^{−πY/3}(1 + O(q_w)). ∎

**Theorem 58.**

- (a) (proved) For |r| < 1: |φ₀(r)| ≤ (1 + √(π/ε))·e^{(log 2)²/(4ε)} and |φ₁(r)/r| ≤ the same.
- (b) (proved, given (RR), (W), (Γ)) Let v be a solution of (H) of the shape of Φ̃ with |r^{1/120}v₁| + |r^{−71/120}v₂| ≤ C·e^{κ/ε} for all |r| < 1, where κ ≤ π²/30. Then v = 0.
- (c) (proved, given Theorem 28 (i) of v36) Φ̃ is the only pair of its shape that satisfies the law of Theorem 28 and the bound of (b) with some κ ≤ π²/30.

*Proof.* (a) The coefficients of φ₀ are non-negative, so |φ₀(r)| ≤ φ₀(ϱ), ϱ = |r|, and φ₀(ϱ) ≤ Σ ϱ^{n²}2ⁿ = Σ e^{−εn² + n·log 2} ≤ e^{(log 2)²/(4ε)}·(1 + √(π/ε)): the terms rise and then fall, so the sum is at most the largest value of e^{−εx² + x·log 2} plus its integral over the line. For φ₁(r)/r the exponents are (n + 1)² − 1 ≥ n².

(b) Take |Re w| ≤ ½, Y ≥ 1. As in Theorem 54 (b), 1/ε ≤ (Y + 1/(4Y))/π, and |r^a| is bounded above and below, so |v(τ)| ≤ C′·e^{κY/π} ≤ C′·e^{πY/30}. In the proof of Theorem 57, |E_A(Z)| ≤ 2|v||v⁽¹⁾|/|det(v⁽⁰⁾, v⁽¹⁾)| and |E_B(Z)| ≤ 2|v⁽⁰⁾||v|/|det(v⁽⁰⁾, v⁽¹⁾)|; by Lemma P30 both are at most C″·|w|^{−1/2}·e^{(1/30 + 1/30 + 1/3)πY} = C″·|w|^{−1/2}e^{2πY/5}. Here Z = −𝔣₂(w)^{−24} (Lemma P28 of v67), |Z| = 2^{−12}e^{2πY}(1 + O(q_w)), and the strip covers a punctured neighbourhood of Z = ∞; so E_A, E_B are O(|Z|^{1/5}). So E_A, E_B are constant, E_B = 60E_A, and v = E_A·u. By Lemma P30, |u| ≥ 5√2·|w|^{1/2}e^{πY/30} for large Y, which is not O(e^{πY/30}). So E_A = 0.

(c) The difference of two solutions of the law of the shape of Φ̃ satisfies (H); (a) with (log 2)²/4 < π²/30, then (b). ∎

*Remarks.* (1) The bound of (a) is used with any κ > (log 2)²/4 = 0.120; the threshold is π²/30 = 0.329. (2) Without the condition on the shape there is a solution that decays at the cusp 1: ũ, of the size e^{−11πY/30}. Its second component starts with (3/2)r^{−49/120}, one power of r below what the shape allows. (3) For the laws of Theorem 16 of v24, which relate a vector at q to a different vector at p, the same analysis is not done here; it is done in v70 (open item 2 of §4). (4) The bound of (b) is only used near the cusp 1, on |Re w| ≤ ½, Im w ≥ 1.

## 3. Numerics

`psi_star/v69/pair_law.py`, 30 digits.

| statement | result |
|---|---|
| (RR): the S-law; 𝔤D𝔥 − 𝔥D𝔤 = η⁴/5, at two τ | below 2·10⁻³¹ |
| (H) for v⁽⁰⁾, v⁽¹⁾, u, Z·ũ at three τ | below 10⁻²⁷ |
| det(v⁽⁰⁾, v⁽¹⁾) = θ₃^{−2}χ₀𝔣¹⁸η⁴/5 | below 3·10⁻³¹ |
| leading coefficients at τ = 9i: u: 12, 24; Z·ũ: 21/2, 3/2; second component of v⁽⁰⁾: −1 | to 10 digits (the size of r there) |
| Lemma P30 at w = 3i, 0.3 + 5i, −0.5 + 7i: u: −18, −6; ũ: −24, 0 | to 7 digits (Y = 3) and more |
| bound (a) at ϱ = 0.5, 0.9, 0.97, 0.99 | holds (ϱ = 0.99: 5.4·10⁴ and 3.3·10⁴ against 2.9·10⁶) |
| (H) for E₁(Z)u + E₂(Z)Zũ with (E₁, E₂) = (1, 0), (0, 1), (Z, e^Z) | below 10⁻²⁹ |

## 4. Open items

1. An independent check of v67–v69.
2. The same for the laws of Theorem 16 of v24 (two different vectors, one at q and one at p). Done in v70 (Theorems 59, 60, Corollary K there): these laws leave one free constant each, and the free solution is the generator u of this addendum.
3. The exact growth of Φ̃ at r = −1 (the bound of Theorem 58 (a) comes from r = +|r|). Done in v70 (Theorem 61 there): at r = −1 there is no growth. φ₀ → 1, φ₁ → −1 in the regions |Re w| ≤ c₀, and Φ̃ is the only solution that is bounded there; the rate (log 2)²/4 of Theorem 58 (a) belongs to r → +1. The exact rate of φ₀, φ₁ at r → +1 is π²/120 (Theorem 62 (e) of v71).
4. Unchanged: ψ₁\*; other finite sets of points closed under the continued law.

## Scripts

`psi_star/v69/pair_law.py`, `run_log.txt` (complete output), `README.md`.
