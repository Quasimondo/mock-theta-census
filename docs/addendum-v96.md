# Mock theta search: addendum v96 (Observation M10 is a theorem, and so are the two period relations; with v94 and v95 this is a proof of M8 and M9, the closed forms for the negative halves of the two Maass forms of the member y = q, given the results it rests on)

Session of 2 Dec 2026 (Claude Fable 5.2 with Mario Klingemann). Task: Observation M10 of `addendum-v93.md` with a proof, and input (A) of `addendum-v94.md` (the law of v86 above the axis as a theorem). Both are short. The four state integrals that enter M10 are the four values of Proposition M of v24, pure powers times entries of the matrix N; and the law above the axis is the limit c₀ → ½ that Theorem Y′ of v35 already contains. So the two period relations (A) and (B) hold with one function ψ, and Theorem 99 of v95 gives Observations M8 and M9. The identity that was open since v85 (Observation M2 there) is thereby proved, through a chain of results of these notes and two results of the literature; the chain is listed in §4. Scripts and output are in `psi_star/v96/`.

**Independent check** (Claude Opus, 2 Dec 2026, `psi_star/v96/check_v93_96.py`, one script for v93–v96, own code from the text; nothing from `m9.py`, `period.py`, `zwegers.py`, `law_lattice.py`; only q-series, no state or kernel integrals). Only the consequences that need no integrals: the identity of Theorem 103 and its companion (M8, M9 exactly to Q⁶⁹⁹) and the continuation of the period function (note in v95). Not checked: Theorems 100, 101, 102 and Corollary 4, which rest on the state and kernel integrals, Theorem Y′ of v35 and Proposition M of v24.

Labels: **proved** (a complete argument is written here; it has not been checked by anyone else), **proved, given …** (the named results are used as stated in their addenda; each is itself labelled there), **verified** (numerics to the stated accuracy).

Notation of v93 to v95 (g, f, G⁺, N, P₁, P₃, e = (11/60, 59/60), s_j = sin(jπ/5)) and of v34, v35 for the integrals: b = √x, I(u) the kernel-free state integral, J₀(v; w̃) the kernel integral, a₁ = a − c₀, w̃ = e^{2πic₀/x}, T = e^{πi(2a−1)/x}. Above the axis q = e^{2πix}, p = e^{−πi/x}, q̃ = p²; below, Q = 1/q, P = 1/p, Q̃ = P². ℂ′ = ℂ ∖ (−∞, 0].

---

## 0. Summary

1. **Theorem 100 (proved, given Theorem Y′ of v35).** The law of the member y = q above the axis, stated in v86 §0 item 3 as a derivation, holds for Im x > 0 and all a:

     𝒢(z; q) = ν₀·{ℬ₀′(½) + (2πi/x)·[−pT·I((a−½−1)/b)·𝒢(−p²T; p²) + p⁴T²·I((a−½)/b)·𝒢(−p⁴T; p²)]}.

   It is the limit of Theorem Y′ at the pole c₀ = ½ of its factor ν, which lies outside the excluded sector.
2. **Theorem 101 (Observation M10 of v93; proved, given Proposition M of v24).** At a = ½ and a = ½ + x the coefficient functions of the law are x⁻¹N_{jk} times powers of the nomes. The integrals that occur are I(0), I(1/b), I(b), I(b + 1/b), which Proposition M of v24 evaluates; the fourth enters through the relation I(v − 1/b) = p·I(v) + I(v + 1/b).
3. **Theorem 102 (the period relations; (a) proved, given Theorems 100, 101; (b) proved, given Theorem 101 and the law on the lattice below the axis, v90 §0 item 2).** There is one function ψ, holomorphic on ℂ′, with

   - (a) G⁺(x) = x⁻¹N·G⁺(−1/x) + ψ(x) for Im x > 0,
   - (b) g(x) = x⁻¹N·g(−1/x) + ψ(x) for Im x < 0.

   These are (A) and (B) of v94 §3. (a) was tested directly: 10⁻¹³.
4. **Theorem 103 (Observations M8 of v92 and M9 of v93, hence M2 of v85; proved, given Theorem 102 and Theorem 99 of v95).** For |Q| < 1:

     Σ_{|10n+3| ≤ |6ν+1|} w·(−1)^{n+ν}·Q^{(3ν²+ν)/2 − (5n²+3n)/2} = −½·(Q;Q)∞·Σ_{a,b≥1} Q^{ab}/(Q;Q)_{a+b−1},

   and the companion identity for the cone |10n + 1| ≤ |6ν + 1| (w = 1 inside the cone, ½ on its boundary). In words: the negative Fourier coefficients of the two Maass forms of Bringmann, Lovejoy and Rolen with positive halves 𝒢(−1; q) and 𝒢(−q; q) are given by q-hypergeometric double sums, which are the values at z = −1, −1/Q of the continuation of the same series 𝒢(z; q) to |q| > 1. A second proof, in which every step is an identity of power series and the period relations are not used: v201 (Theorem 213 there).
5. **Corollary 4 (proved, given Theorem 102 and Corollary 3 of v95).** ψ = Ψ: the function of kernel integrals of v93 is the period function of the Maass vector.
6. **What "proved" means here.** Every link is an argument written in these notes or a quoted theorem (§4). None has been refereed. The second instance has checked many of them numerically, not line by line, and has not yet seen v93 to v96. Independent of the proof, the first identity holds for all coefficients below Q⁶⁰⁰⁰ and the second below Q³⁰⁰⁰ (v92, v93).

---

## 1. Theorem 100: the law above the axis

**Theorem 100 (proved, given Theorem Y′ of v35).** Let Im x > 0, a ∈ ℂ, z = e^{2πia}. Put

  ℬ₀(c₀) = J₀((a − c₀)/b; w̃) − w̃·I((a − c₀ − 1)/b) + w̃·p·T·I((a − c₀)/b),  ν₀ = −(b/2π)·(q;q)∞·e^{−πia + πi/(4x) − πia/x}/(q^{1/8}·(p²;p²)∞).

Then ℬ₀ is holomorphic near c₀ = ½, ℬ₀(½) = 0, and with a₁ = a − ½

  𝒢(z; q) = ν₀·{ℬ₀′(½) + (2πi/x)·[−pT·I((a₁−1)/b)·𝒢(−p²T; p²) + p⁴T²·I(a₁/b)·𝒢(−p⁴T; p²)]}.

*Proof.* In Theorem Y′ (k = 0) the parameter is κ = c₀ + x/2, and y = −q·e^{2πic₀}. The point c₀ = ½ is κ = (x + 1)/2, where y = q.

*It is outside the sector.* Σ(x) = −(x+1)/2 + cone(i·b, −1, −x), and by the proof of Lemma L (i) of v35 the cone consists of the directions φ with π/2 + β ≤ φ ≤ π + 2β (β = arg b ∈ (0, π/2)). The vector from the apex to κ is x + 1, of argument in (0, 2β), and 2β < π/2 + β. So a neighbourhood of c₀ = ½ lies outside Σ(x), and there Theorem Y′ reads

  𝔉(z, y; q) = ν(a)·B(c₀),  B(c₀) = J₀(a₁/b; w̃) − w̃·I((a₁−1)/b)·𝔉(−T, w̃p; p²) + w̃pT·I(a₁/b)·𝔉(−p²T, w̃p; p²),  a₁ = a − c₀.

*Holomorphy.* B is holomorphic in c₀ near ½: J₀ by the proof of Theorem Y′ (Lemma L (iii) and differentiation under the integral), I is entire in its argument (Theorem C of v12), 𝔉 is entire in its second argument, and T does not depend on c₀. The left side is entire in y.

*The pole of ν.* ν(a) = i·Φ_b(iκ/b)·e^{−πia}·e^{πic₀²/x − 2πiac₀/x}/(b·q^{1/8}) with Φ_b(iκ/b) = (y;q)∞/(pw̃; p²)∞ (v34 §1). For c₀ = ½ + δ: pw̃ = e^{2πiδ/x} =: 1 + η, and (pw̃; p²)∞ = −η·(p²;p²)∞·(1 + O(η)); (y;q)∞ → (q;q)∞. With η = 2πiδ/x + O(δ²): ν(a) = ν₀/δ + O(1).

*The limit.* Since the left side is finite, B(½) = 0, and 𝔉(z, q; q) = ν₀·B′(½). Now (w̃p; p²)ₙ = −η·(p²;p²)_{n−1} + O(η²) for n ≥ 1 gives 𝔉(Z, 1 + η; r) = 1 − η·Zr·𝒢(Zr; r) + O(η²), locally uniformly (v85 §1 (b)). For Z = −T, r = p² this is 1 + η·Tp²·𝒢(−p²T; p²), and for Z = −p²T it is 1 + η·p⁴T·𝒢(−p⁴T; p²). So

  B(c₀) = ℬ₀(c₀) + η·[−w̃·I((a₁−1)/b)·Tp²·𝒢(−p²T; p²) + w̃pT·I(a₁/b)·p⁴T·𝒢(−p⁴T; p²)] + O(η²).

At c₀ = ½, w̃ = 1/p and dη/dc₀ = 2πi/x. Hence ℬ₀(½) = B(½) = 0 and

  B′(½) = ℬ₀′(½) + (2πi/x)·[−pT·I((a₁−1)/b)·𝒢(−p²T; p²) + p⁴T²·I(a₁/b)·𝒢(−p⁴T; p²)],  a₁ = a − ½. ∎

*Remark.* This is the derivation of v86 §2 with the two points written out that make it a proof: the point c₀ = ½ is in the domain of Theorem Y′, and all terms are holomorphic in c₀ there. The proof of Theorem Y in v34 already says that at the poles of ν the formula holds as a limit.

---

## 2. Theorem 101: the constants

**Two facts about I.**

- (R) For all v and Im x > 0: I(v − 1/b) = p·e^{2πiv/b}·[I(v) + I(v + 1/b)/p]. This is (B1) of v12 with m = 0 (the form used in the proof of Theorem Y, v34). For v = 0 and v = b the factor e^{2πiv/b} is 1: I(v − 1/b) = p·I(v) + I(v + 1/b).
- (M) Proposition M of v24 (proved there, given classical identities for the Rogers–Ramanujan functions), with ε = e^{−πi/4}:

    I(0) = ε(2/√5)s₂·q^{−1/60}p^{1/30},  I(1/b) = ε(2/√5)s₁·q^{−1/60}p^{19/30},  I(b) = ε(2/√5)s₁·q^{−19/60}p^{1/30},  I(b + 1/b) = −ε(2/√5)s₂·q^{−19/60}p^{19/30}.

Both sides of (R) and of (M) are holomorphic functions of x on ℂ′ (I(u) is holomorphic in (u, x) for x in the cut plane, v34 §0 item 4: for I there is no kernel pole; b = √x), so (R) and (M) hold on ℂ′, with q^α = e^{2πiαx}, p^α = e^{−πiα/x}.

**The elementary factor.** By the transformation of η, (q;q)∞/(p²;p²)∞ = q^{−1/24}p^{1/12}/√(−ix) for Im x > 0, and √(−ix) = ε·b. So

  ν₀ = ν₀^{el}(a, x) := −(e^{πi/4}/2π)·e^{−πia − πia/x + πi/(6x) − πix/3},

an elementary function on ℂ′. Below the axis the factor ν₀^♭ of v86 §0 item 4 is the same function (the same computation with (P²;P²)∞/(Q;Q)∞ = √(ix)·Q^{1/24}P^{−1/12}).

**Theorem 101 (Observation M10 of v93; proved, given (M)).** Let x ∈ ℂ′, and for j = 1, 2 let a = ½, v = 0 (j = 1) or a = ½ + x, v = b (j = 2). Then

  2πi·ν₀^{el}·I(v) = N_{j1}·e^{−2πix·e_j}·e^{−2πi·e_1/x},  −2πi·ν₀^{el}·p·I(v + 1/b) = N_{j2}·e^{−2πix·e_j}·e^{−2πi·e_2/x},

and 2πi·ν₀^{el}·[p²·I(v) − p·I(v − 1/b)] equals the second expression. Below the axis these are the statements of Observation M10: x·A = N_{j1}·Q^{e_j}Q̃^{−e_1}, x·B = N_{j2}·Q^{e_j}Q̃^{−e_2}.

*Proof.* At a = ½: e^{−πia − πia/x} = −i·p^{1/2}, so 2πi·ν₀^{el} = −e^{πi/4}·q^{−1/6}p^{1/3}. With (M): 2πi·ν₀^{el}·I(0) = −(2/√5)s₂·q^{−11/60}p^{11/30} and −2πi·ν₀^{el}·p·I(1/b) = (2/√5)s₁·q^{−11/60}p^{59/30}. At a = ½ + x: e^{−πia − πia/x} = i·q^{−1/2}p^{1/2}, so 2πi·ν₀^{el} = e^{πi/4}·q^{−2/3}p^{1/3}, and 2πi·ν₀^{el}·I(b) = (2/√5)s₁·q^{−59/60}p^{11/30}, −2πi·ν₀^{el}·p·I(b + 1/b) = (2/√5)s₂·q^{−59/60}p^{59/30}. Here p^{11/30} = q̃^{11/60}, p^{59/30} = q̃^{59/60}, and the constants are the rows of N. The last claim is (R): p²I(v) − p·I(v − 1/b) = −p·I(v + 1/b). ∎

---

## 3. Theorem 102: the two period relations

For j = 1, 2 and a_j = ½, ½ + x put

  ψ_j(x) = e^{2πix·e_j}·ν₀^{el}(a_j, x)·{ℬ₀′(½) − (2πi/x)·I((a_j − ½)/b)},

where ℬ₀ is the function of Theorem 100 at a = a_j (so T = 1), with J₀ and I continued in x.

**Theorem 102.**

- (c) (proved, given Proposition M (iii) of v35) ψ is holomorphic on ℂ′.
- (a) (proved, given Theorems 100 and 101) For Im x > 0: G⁺(x) = x⁻¹N·G⁺(−1/x) + ψ(x).
- (b) (proved, given Theorem 101 and v90 §0 item 2, which is proved there, given Theorem 89 of v88) For Im x < 0: g(x) = x⁻¹N·g(−1/x) + ψ(x).

*Proof.* (c) I is holomorphic in (u, x). For J₀: by Proposition M (iii) of v35 the product ν·J₀ is meromorphic in (a, κ, x) on ℂ × ℂ × ℂ′ with poles at most those of ν; ν has a simple pole along κ = (x + 1)/2 and no other pole or zero of ν meets this set for x ∈ ℂ′ (the zeros are at κ = −(m+½)x − n − ½ and the poles at κ = (m+½)x + n + ½, m, n ≥ 0; a coincidence would need mx + n = 0 or (m+1)x + n + 1 = 0). So J₀ = (ν·J₀)/ν is holomorphic in (c₀, x) near c₀ = ½ for every x ∈ ℂ′, at a = ½ and at a = ½ + x, and so is ℬ₀; the derivative in c₀ is holomorphic in x.

(a) Theorem 100 at a = a_j, where T = 1. By v85 §1 (a) at z = −1 and the nome q̃: 𝒢(−q̃²; q̃) = q̃⁻²·(𝒢(−1; q̃) − 1) + q̃⁻¹·𝒢(−q̃; q̃). With p⁴ = q̃²:

  𝒢(z; q) = ν₀·{ℬ₀′(½) − (2πi/x)I(v)} + (2πi/x)·ν₀·I(v)·𝒢(−1; q̃) + (2πi/x)·ν₀·[p²I(v) − p·I(v − 1/b)]·𝒢(−q̃; q̃),

with v = (a_j − ½)/b = 0 or b, and z = −1 or −q. Multiply by q^{e_j} and insert Theorem 101: the last two terms are x⁻¹·[N_{j1}·q̃^{e_1}𝒢(−1; q̃) + N_{j2}·q̃^{e_2}𝒢(−q̃; q̃)] = x⁻¹·(N·G⁺(−1/x))_j.

(b) v93 §2: by v90 §0 item 2 the lattice values satisfy u = ψ^{raw} + A·ũ₀ + B·ũ₋₁ at a = ½ (u = u₀) and a = ½ + x (u = u₋₁), with ψ^{raw} = ν₀^♭·{ℬ₀′(½) − (2πi/x)I}, where the integrals are the continuations from the upper half-plane (Theorem 89 of v88 is stated for these). By Theorem 101, A = x⁻¹N_{j1}Q^{e_j}Q̃^{−e_1} and B = x⁻¹N_{j2}Q^{e_j}Q̃^{−e_2}. Multiply by Q^{−e_j} = e^{2πix·e_j}. ∎

**Corollary 4 (proved, given Theorem 102 (a), (c) and Corollary 3 of v95).** ψ = Ψ on ℂ′, where Ψ is the period function of the Maass vector U of v95: Ψ = G⁺ − x⁻¹N·G⁺(−1/x) above the axis and −f + x⁻¹N·f(−1/x) below.

---

## 4. Theorem 103, and what it rests on

**Theorem 103 (Observations M8 of v92 and M9 of v93; proved, given Theorem 102 and Theorem 99 of v95).** g = −f on the lower half-plane; that is, for |Q| < 1

  P₁(Q) = −Ĝ(−1) = −½·(Q;Q)∞·Σ_{a,b≥1} Q^{ab}/(Q;Q)_{a+b−1},  P₃(Q) = −Q⁻¹·Ĝ(−1/Q),

with P₁, P₃ the cone sums of v85 and v93 and Ĝ(−1/Q) the double sum of Theorem 94 (b) of v92 at k = −1. Observation M2 of v85 follows (v92 §4: it is equivalent to M8, given a classical identity of Rogers).

*Proof.* Theorem 99 of v95 with (A), (B) from Theorem 102. ∎

**The chain.** In the order of use; each item with its label in its own addendum.

| step | result | label there | check by the second instance |
|---|---|---|---|
| the two Maass forms, their halves | Lemma P74 of v95 | proved from definitions quoted from Zwegers by Bringmann–Lovejoy–Rolen; positive halves by Bailey's lemma (their Proposition 3.2; v85 §2) | not yet |
| the pair is a vector with the matrix N | Theorem 98 of v95 | proved, given Zwegers' transformation formula as quoted there | not yet |
| period function of a vector of Maass forms | Lemma P71 of v94 | proved, following Lewis–Zagier, Chapter I §4 | not yet |
| one period function for series and cone sums | Corollary 3 of v95 | proved, given the two above | not yet |
| the law of the family above the axis | Theorem Y′ of v35 (with Theorem Y of v34, Theorem C and (B1) of v12) | proved | spot checks (numerical) |
| its limit at y = q | Theorem 100 | proved, given Theorem Y′ | not yet |
| the four state integrals | Proposition M of v24 | proved, given classical identities | numerical |
| continuation of the integrals in x | Proposition M (iii) of v35, v34 §0 item 4 | proved | — |
| the constants | Theorem 101 | proved, given Proposition M of v24 | not yet |
| the law below the axis on the lattice | v90 §0 item 2 (Theorem 92 of v90, Theorem 91 of v89, Theorem 89 of v88; behind Theorem 89: Proposition Q (i) of v30, Proposition M (iii) of v35, Theorem 64 of v73) | proved, given Theorem 89 | v88: not yet; v89, v90: parts without integrals |
| the lattice values as double sums | Theorem 94 of v92 | proved | numerical |
| uniqueness | Lemma P70 of v93 | proved | not yet |
| conclusion | Theorem 99 of v95 | proved, given (A), (B), Theorem 98 | not yet |

Literature used: Zwegers' theorem on Φ_{a,b} (as quoted in arXiv:1603.01783, Section 2.3; his paper was not read); the argument of Lewis and Zagier (read, reproduced in Lemma P71); the transformation of η and of the Rogers–Ramanujan functions and the identities listed in v24 §4 (classical).

*Remarks.*

1. **Two independent routes meet.** The matrix N appears (i) as the matrix of S on Zwegers' pair, from 15 roots of unity (Theorem 98), and (ii) as the values of four state integrals (Theorem 101). Neither computation knows of the other. The agreement is what makes the period function of the Maass forms and the function ψ of the state integrals the same function.
2. **The question of Bringmann, Lovejoy and Rolen** (their Section 4, item 1) asks for q-hypergeometric forms of the negative coefficients, related to the positive side as σ* is to σ. For k = ℓ = 1 and F₁, F₃, Theorem 103 gives them: double sums, not single sums, and the relation to the positive side is that both are values of one function 𝒢(z; q) on the lattice z = −qᵏ, at q and at 1/q, where at 1/q "value" means the solution of the q-difference equation of 𝒢 fixed by the rule of v85 (Theorem 87 of v86). Whether this is new I cannot say; I have not searched the literature after 2017.
3. **Not a second proof of anything classical.** (For σ\* the statement of the rule is Observation M12 of v101, proved by elementary means in v195, Theorem 205 there.) For σ and σ* (F₂, F₄ at k = 1) the corresponding statement is Cohen's theorem; the method here would need the member of the family that contains σ, which was not looked at.

---

## 5. Numerics

`psi_star/v96/law_lattice.py`, about 2½ minutes.

| | statement | result |
|---|---|---|
| 1 (a) | (M) above the axis by quadrature, x = 0.25 + 0.9i, −0.3 + 0.8i | ≤ 1.4·10⁻²⁰ |
| 1 (b) | (R) at v = 0, b | ≤ 1.4·10⁻²⁰ |
| 1 (c) | Theorem 101 above the axis | ≤ 2.3·10⁻²⁰ |
| 1 (d) | Theorem 102 (a): G⁺(x) − x⁻¹N·G⁺(−1/x) − ψ(x), ℬ₀′ by Cauchy's formula (8 points, radius 0.02) | 1.3·10⁻¹⁴, 1.1·10⁻¹³; 5.8·10⁻¹⁴, 2.4·10⁻¹⁴ (\|ψ\| between 0.17 and 0.58); \|ℬ₀(½)\| ≤ 5·10⁻²⁰ |
| 2 (a) | (M) below the axis (I by Theorem 37 of v55), x = 0.3 − 0.6i, −0.4 − 0.7i | ≤ 6·10⁻²² |
| 2 (b) | (R) below the axis | ≤ 5·10⁻²¹ |
| 2 (c) | Theorem 101 below the axis; ν₀^♭ against ν₀^{el} | ≤ 3·10⁻²²; ≤ 1.3·10⁻²² |

Theorem 102 (b) was tested in v93 (`psi_star/v93/period.py`, 10⁻¹¹ to 10⁻¹³). Theorem 103: v92 (`m8.py`, all coefficients below Q⁶⁰⁰⁰) and v93 (`m9.py`, below Q³⁰⁰⁰).

---

## 6. Open

1. An independent check of v93 to v96 by the second instance, and of the proofs in the chain of §4 by a reader. The step most worth reading is Lemma P71 of v94, which carries the argument of Lewis and Zagier to vectors.
2. Zwegers' paper in the source.
3. Observation M1 of v85 (the radial limits of the two halves agree): should now follow from the expansions of the period function at rational points; not done here. Done in v97: M1 is Theorem 104 there.
4. Observation M3 of v85 and the questions of v86 §0 item 8 (which solution is the other side off the lattice): untouched. M3 is done in v97 (Theorem 105 there).
5. General k, ℓ of Bringmann–Lovejoy–Rolen, and σ, σ*: the family 𝔉 contains 𝒢 only at y = q; whether their other forms are members of a similar family was not looked at.

---

## 7. Scripts

`psi_star/v96/law_lattice.py` (part 1 above the axis with the quadrature code of `psi_star/v35`; part 2 below with `psi_star/v55`), `run_log.txt`, `README.md`.
