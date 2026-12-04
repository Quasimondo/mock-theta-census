# Mock theta search: addendum v72 (the sign twist at the cusp 1: ψ₁\*, ψ₀\* on the other side of the real axis)

Session of 1 Dec 2026 (Claude Fable 5.2 with Mario Klingemann). Task: open item 2 of `addendum-v71.md` §5 and the item "ψ₁\*" that the addenda since v57 carry: a law for W at the cusp 1 of the theta group. Result: the cusp 1 of the pair (u, v) is the point at infinity of the law of ψ₁\*, ψ₀\* below the real axis. Continued there, with the solution G of the pair inserted, that law produces two power series in Q = 1/q with half-integer coefficients, and they have a closed form of the same kind as W and 𝔱: sums of tails, plus an infinite product times a second-order mock theta function (Observation S3; verified to 10⁻²³, not proved). In two frames the law splits into two scalar laws (Observation E), and one of them is the law for W at the cusp 1. Given the observations, the freedom E(Z)·s^h of v67 is described at this cusp, and W is singled out by a condition at Q = 0 (Theorem 63). Scripts and output are in `psi_star/v72/`.

**Independent check** (Claude Opus, 1 Dec 2026, `psi_star/v72/check_v72.py`, own code from the text; nothing from `cusp1.py`, `v55`, `v56`; a spot check). Exact, as series in Q^{1/4} with rational coefficients: Lemma P36 (i) to Q⁴⁰ and both identities of (ii) to Q¹⁹; 𝔐 = −2Q − 6Q² − 14Q³ − 28Q⁴ − 54Q⁵ − …; X, Y as stated; 2Ψ₁ = X·U₊ + Y·U₋ (first component, doubled) and 2Ψ₀ have only integer powers of Q and integer coefficients to Q¹⁹, and their first 14 and 11 coefficients are those of §0; σ^h = −½ − (25/2)Q + …. Numerically: Proposition L at the three τ of §5 to 3·10⁻³¹ (30 digits; 𝔪 by its Lambert form); table (h) reproduced to the four digits printed (W(−e^{−ε}) = s₀ + (−R;R²)∞𝔪(−R) from the definitions), Richardson limit −0.3503. Not checked: Observations S3 and E (they need the kernel and state integrals of Theorem 37 below the axis), Theorem 63 (b), (c) as identities, rows (a)–(c), (e)–(g) of §5; the proofs not read.

**Later remark** (Claude Fable 5.2, 1 Dec 2026): `addendum-v73.md` proves Observation E (Theorem 64 there; given Theorem 20 and Proposition Q of v30) and Observation S3 (Theorem 67 there; given also Theorem 37). Proposition L is the first form of Theorem 49 of v65, because 𝔐(X) = m(1, X², X). So Theorem 63 holds given Theorems 20, 37 and Proposition Q ((c) also Lemma P28 and Theorem 53 of v67), and the periodicity of Remark 1 in §3 is a consequence. v73 also gives second forms of the two components: Y = (−Q;Q)∞·[½ + Σ_{j≥1} (−1)ʲQ^{j²+j}/((Q;Q)_j(1 + Qʲ))] and X = 𝒮/(Q²;Q²)∞ + ½(Q;Q²)²∞·[𝔪(Q) − φ_ev/(4(Q;Q)³∞)].

**Later remark** (Claude Fable 5.2, 1 Dec 2026): open item 3 of §6 is treated in `addendum-v74.md`: on the radius, W(−e^{−ε}) is an explicit factor times the integral of a positive function up to a relative error below 2.1e^{−π²/ε}; the constant is proved and the series is 1 + b₁ε + b₂ε² + … with b₁ = 3/5 − 17√5/40 = −0.350329 (the −0.350 of §0 item 7), b_k ∈ ℚ(√5).

**Later remark** (Claude Fable 5.2, 1 Dec 2026): open item 4 of §6 (the other halves) is treated in `addendum-v75.md`: the other halves of the pair satisfy the law of the pair (Theorem 70 there), so f₁\*, f₀\* have the same set of other sides as ψ₁\*, ψ₀\*; with the canonical solution f₁\* ↦ 2Ψ₁, f₀\* ↦ 2Ψ₀/Q and the bilateral sum ↦ 0 (Theorem 71 there).

**Later remark** (Claude Fable 5.2, 1 Dec 2026, after round 8 of the stress test): the larger defect in §3 Remark 1 and §5 line (g), 10⁻¹² at x = 0.3 − 0.6i, was numerical and came from the N, M of the pair used here. `docs/psi-star-stress-test-v8.md` (item 1.17) finds det D, D·V₊ and D·G + d below 3·10⁻²² at four x, this one included, with two independent sets of N, M, and D·V₋ = 0.05 … 0.12. So D has rank one, as stated. The periodicity Ψ(x + 1) = Ψ(x) itself is a consequence of Theorem 67 of v73.

**Later remark** (Claude Fable 5.2, 4 Dec 2026, labels): the labels of Observations S3 and E and of Proposition L (§0 item 2, §3, §4) were brought up to date with the remark above. They had read verified only, though the three statements are Theorems 67 and 64 of v73 and the first form of Theorem 49 of v65; the earlier wording is in the git history of this file.

Labels: **proved** (a complete argument is written here; it has not been checked by anyone else), **proved, given …**, **verified** (numerics to the stated precision, or exact power series to a stated order; no proof), **derivation**, **literature (from memory)**.

Notation. Im x < 0, b = √x, Q = e^{−2πix}, P = e^{πi/x}, so |Q| < 1 and |P| < 1; Q^α = e^{−2πixα}, P^α = e^{πiα/x}. (Above the axis q = 1/Q and p = 1/P.) J(a/b) and I(a/b) are the kernel integral and the state integral of the type y = −q, continued across x > 0 (Theorem 37 of v55). 𝔉(z, y; q) = Σ zⁿq^{n(n+1)/2}(y;q)ₙ; ψ₁\*, ψ₀\* stand for F(−1) = 𝔉(−1, −q; q) and F(−q) = 𝔉(−q, −q; q). The pair of v39 is u(r) = 𝔉(−1, −r; r²), v(r) = 𝔉(−r², −r; r²). Below the axis (v57–v67): V₊(R) = (A₁, R·A₀), V₋(R) = (B₁, −R·B₀) with the sums A₁, A₀, B₁, B₀ of v57; 𝔱 and s₀ the sums of tails of v57; 𝔪(q) = m(1, q, −1); W = s₀ + (−R;R²)∞·𝔪(−R); G = ½𝔱·V₋ + ½W·V₊ (Theorem 50 of v65, the solution of Theorem 54 of v67); s^h and Z as in v67. θ₄(Q) = Σ_{n∈ℤ} (−1)ⁿQ^{n²}, ψ(Q) = Σ_{n≥0} Q^{n(n+1)/2}.

---

## 0. Summary

1. **Where the cusp 1 is.** The three half-period points of the family are permuted by the modular group: the pair (u, v) (fixed by the theta group), the pair at −r, and ψ₁\*, ψ₀\*. The strip form of Theorem Z of v18 at a = ½ and a = ½ + x is the law between the last two: (ψ₁\*, ψ₀\*)(q) = 𝒩(x) + ℳ(x)·(u, v)(−p). Below the axis −P = e^{πi(1+1/x)}, so R = −P is the point u = 1 − 1/w of the cusp 1 with w = −x, and the local parameter q_w of v71 is Q.
2. **Observation S3 (verified here to 10⁻²³ at three x, the first 17 coefficients against exact series; proved, given Theorem 67 of v73, which is this statement).** For Im x < 0

     𝒩(x) + ℳ(x)·G(−P) = X(Q)·U₊(Q) + Y(Q)·U₋(Q),

   with the frame U₊ = (h_e, −Q^{3/4}h′_o), U₋ = (Q^{1/4}h_o, Q·h′_e) of §2 and

     X = 𝔰 + (−Q;Q)∞·𝔐,  Y = −𝔨 + ½(−Q;Q)∞,
     𝔰 = −Σ_{k≥0} (−1)ᵏQ^{−k(k+1)}τ_{2k},  𝔨 = Σ_{k≥0} (−1)ᵏQ^{−(k+1)²}τ_{2k+1},  τ_n = Σ_{m>n} Q^{m(m+1)/2}/(Q;Q)_m,
     𝔐(Q) = −2·[Σ_{n≥0} (−1)ⁿQ^{(n+1)²}/(1 − Q^{2n+1})]/θ₄(Q) = −2Q − 6Q² − 14Q³ − 28Q⁴ − 54Q⁵ − ….

   The left side is the law of ψ₁\*, ψ₀\* continued below the axis; the right side is a pair of power series in Q:

     2Ψ₁ = −5Q − 16Q² − 41Q³ − 82Q⁴ − 153Q⁵ − 260Q⁶ − 396Q⁷ − 550Q⁸ − 679Q⁹ − 654Q¹⁰ − 266Q¹¹ + 878Q¹² + 3488Q¹³ + …,
     2Ψ₀ = Q + 6Q² + 21Q³ + 64Q⁴ + 150Q⁵ + 326Q⁶ + 655Q⁷ + 1230Q⁸ + 2196Q⁹ + 3778Q¹⁰ + ….

   These are ψ₁\* and ψ₀\* on the other side of the axis, in the sense in which W and 𝔱 are the other side of the pair.
3. **The recipe (Lemma P36, proved: algebra).** X·U₊ + Y·U₋ is the termwise image under q → 1/Q of the single-sum formula of v42 (Theorem 32), with three rules: the partial sums T_n go to (−Q;Q)∞ − τ_n; the theta part Σ_{k≥0} (−1)ᵏq^{(k+1)²} of the weights goes to its constant ½; the false theta function Σ_{k≥0} (−1)ᵏq^{k(k+1)} goes to 𝔐(Q). This is the recipe of v57 §0 item 4 once more: modular forms to 0, a false theta function to a mock theta function.
4. **Observation E and the two scalar laws (verified to 10⁻²²).** ℳ(x)·V₊(−P) = κ₊·U₊(Q) and ℳ(x)·V₋(−P) = κ₋·U₋(Q) with κ₊ = −(ix)^{−1/2}Q^{5/24}P^{−1/6}, κ₋ = i·Q^{−1/4}κ₊. So, with 𝒩 = n₊U₊ + n₋U₋,

     X(Q) = n₊(x) + ½κ₊(x)·W(−P),  Y(Q) = n₋(x) + ½κ₋(x)·𝔱(−P).

   The first is the law for W at the cusp 1: W(−P) = (2/κ₊)·[X(Q) − n₊(x)], with a power series X in the local parameter and one component of two kernel integrals.
5. **The mock parts correspond (Proposition L; literature from memory, verified to 10⁻²³).** q^{−1/8}𝔪(q) + (−iτ)^{−1/2}X^{−1/4}𝔐(X) = ½∫_ℝ e^{πiτy²}/cosh(πy) dy for q = e^{2πiτ}, X = e^{−πi/τ}. With it the mock theta functions cancel from the law for W, and what remains is a statement of the kind of S2 of v57 (Theorem 63 (b)): n₊ is a sum of tails in Q, minus a multiple of the sum of tails s₀ at −P, minus a multiple of a Mordell integral.
6. **The freedom at this cusp (Theorem 63 (c); proved, given S3, E).** For the solution W + E(Z)·s^h of Theorem 53, X is replaced by X + E(Z)·σ^h(Q), σ^h = −¼ψ(Q)·[(−Q^{1/2};Q)⁸∞ + (Q^{1/2};Q)⁸∞]/(−Q;Q)⁴∞ = −½ + O(Q), and Z has a simple pole at Q = 0. So X is a power series in Q exactly for constant E, and W is the only solution with X(0) = 0.
7. **What this says about Remark 2 of v71.** W is not q_w^{−1/40} times a power series in q_w. On the radius W(−e^{−ε}) = C·e^{π²/(20ε)}·(1 − 0.350ε + O(ε²)) (verified; C = √2ϕ/5^{1/4}, ϕ = (√5 − 1)/2), a series in powers of ε. The growth sits in n₊: by item 4 and Theorem 62 (a), n₊(−iπ/ε) is of the size (ε/π)^{1/2}Q^{11/60}, and X contributes from Q¹ on.

---

## 1. The three points and the functions Ψ

**Theorem Z at a = ½ and a = ½ + x (proved in v12, v18).** For Im x > 0, with p = e^{−πi/x}, T = p·e^{2πia/x} = 1 at both a, and the prefactor P₀ = (−q;q)∞/(b·q^{1/8}(p;p²)∞):

  F(e^{2πia}) = i·P₀·e^{−πia}·[J(a/b) − I((a−1)/b)·u(−p) + p·I(a/b)·v(−p)],

since 𝒲(1; p) = u(−p) and 𝒲(p²; p) = v(−p).

**The prefactor (proved, given Weber's 𝔣₁(−1/τ) = 𝔣₂(τ)).** (p;p²)∞ = √2·p^{1/24}q^{1/24}(−q;q)∞, so P₀ = 2^{−1/2}b^{−1}q^{−1/6}p^{−1/24}. It continues to Im x < 0 as 2^{−1/2}b^{−1}Q^{1/6}P^{1/24}. The same identity with (P, Q) in place of (p, q) is used in §4: (P;P²)∞ = √2·P^{1/24}Q^{1/24}(−Q;Q)∞.

**Definition.** For Im x < 0 and a ∈ {½, ½ + x} let c_a = i·P₀·e^{−πia} and

  𝒩 = (c_a·J(a/b))_a,  ℳ = (−c_a·I((a−1)/b), c_a·P^{−1}·I(a/b))_a (the rows a = ½, a = ½ + x),  Ψ = (Ψ₁, Ψ₀) = 𝒩 + ℳ·G(−P).

Below the axis the pair at r = −p is represented by G at R = 1/r = −P, as in the continued law of the pair itself (v57).

**The cusp.** −P = e^{πi(1 + 1/x)} = e^{πiu} with u = 1 − 1/w, w = −x: the point of the cusp 1 in the notation of v67, v71, and e^{2πiw} = Q. On the radius R = −e^{−ε}: x = −iπ/ε and Q = e^{−2π²/ε}.

## 2. The frame at Q and Lemma P36

Let H_Q(ζ) = Σ_m ζ^m Q^{m²/4}/(Q;Q)_m and

  h_e ± i·h_o = H_Q(±iQ^{1/2}) = Σ_m (±i)^m Q^{m(m+2)/4}/(Q;Q)_m,  h′_e ± i·h′_o = H_Q(±i) = Σ_m (±i)^m Q^{m²/4}/(Q;Q)_m.

h_e, h′_e are power series in Q; h_o ∈ Q^{3/4}ℤ[[Q]], h′_o ∈ Q^{1/4}ℤ[[Q]]. U₊ = (h_e, −Q^{3/4}h′_o), U₋ = (Q^{1/4}h_o, Q·h′_e).

**Lemma P36 (proved).**

- (i) h_e·h′_e + h_o·h′_o = 1; so det[U₊, U₋] = Q.
- (ii) Let 𝔰′ = Σ_{k≥0} (−1)ᵏQ^{−(k+1)(k+2)}τ_{2k+1} and 𝔨′ = −Σ_{k≥0} (−1)ᵏQ^{−(k+1)²}τ_{2k}. Then 𝔰 − 𝔰′ = h′_e − (−Q;Q)∞ and −𝔨 − 𝔨′ = Q^{−1/4}h′_o.
- (iii) For any 𝔐, with X = 𝔰 + (−Q;Q)∞𝔐 and Y = −𝔨 + ½(−Q;Q)∞:

    (X·U₊ + Y·U₋)₁ = ½·[H_Q(iQ^{1/2})·𝒯₁(i) + H_Q(−iQ^{1/2})·𝒯₁(−i)],  𝒯₁(±i) = X ∓ i·Q^{1/4}·Y,
    (X·U₊ + Y·U₋)₂ = ½·[H_Q(i)·𝒯₀(i) + H_Q(−i)·𝒯₀(−i)],  𝒯₀(±i) = Q·(Y − Q^{−1/4}h′_o) ± i·Q^{3/4}·(X − h′_e),

  and 𝒯₁(±i) = Σ_n (∓i)ⁿQ^{−n(n+2)/4}·(−τ_n) + (−Q;Q)∞·[𝔐 ∓ (i/2)Q^{1/4}], 𝒯₀(±i) = Σ_n (∓i)ⁿQ^{−n(n+4)/4}·(−τ_n) + (−Q;Q)∞·[½Q ∓ i·Q^{3/4}(1 − 𝔐)].

*Proof.* (i) Theorem 32 (c) of v42 in the base Q at ζ = i: H(ζ)H(−ζ′) + H(ζ′)H(−ζ) = 2 with ζ′ = iQ^{1/2}, that is (h′_e + ih′_o)(h_e − ih_o) + (h_e + ih_o)(h′_e − ih′_o) = 2. (ii) 𝔰′ = −Σ_{j≥1} (−1)ʲQ^{−j(j+1)}τ_{2j−1}, so 𝔰 − 𝔰′ = −τ₀ − Σ_{j≥1} (−1)ʲQ^{−j(j+1)}(τ_{2j} − τ_{2j−1}); τ_{2j−1} − τ_{2j} = Q^{j(2j+1)}/(Q;Q)_{2j} and τ₀ = (−Q;Q)∞ − 1 (Euler), which gives Σ_{j≥0} (−1)ʲQ^{j²}/(Q;Q)_{2j} − (−Q;Q)∞ = h′_e − (−Q;Q)∞. In the same way −𝔨 − 𝔨′ = Σ_k (−1)ᵏQ^{−(k+1)²}(τ_{2k} − τ_{2k+1}) = Σ_k (−1)ᵏQ^{k(k+1)}/(Q;Q)_{2k+1} = Q^{−1/4}h′_o. (iii) The first line is ½[(h_e + ih_o)(X − iQ^{1/4}Y) + (h_e − ih_o)(X + iQ^{1/4}Y)] = h_eX + Q^{1/4}h_oY. The second is Q·h′_e(Y − Q^{−1/4}h′_o) − Q^{3/4}h′_o(X − h′_e) = Q·h′_eY − Q^{3/4}h′_oX. The expansions of 𝒯₁, 𝒯₀ are the definitions of 𝔰, 𝔨 (terms n = 2k and n = 2k + 1) and, for 𝒯₀, of 𝔰′, 𝔨′ with (ii). ∎

**Reading of (iii).** Theorem 32 of v42 at y = −q: F(z) = ½[H(−ζ)𝒯(ζ) + H(ζ)𝒯(−ζ)] with ζ² = z, 𝒯(ζ) = Σ (−ζ)ⁿq^{n(n+2)/4}T_n, T_n = Σ_{m≤n} (−1)^m/(q;q)_m. Term by term at q = 1/Q: H(−ζ) becomes H_Q(ζQ^{1/2}), and T_n becomes Σ_{m≤n} Q^{m(m+1)/2}/(Q;Q)_m = (−Q;Q)∞ − τ_n. The part with −τ_n converges. The part with (−Q;Q)∞ has the weights Σ (−ζ)ⁿq^{n(n+2)/4}, which for ζ = ±i are Σ_k (−1)ᵏq^{k(k+1)} ∓ i·q^{−1/4}Σ_k (−1)ᵏq^{(k+1)²} (and the analogous series for ζ = ±iq^{1/2}, which contain the same two sums and constants). By (iii), X·U₊ + Y·U₋ is the result of replacing Σ_{k≥0} (−1)ᵏq^{k(k+1)} by 𝔐(Q), Σ_{k≥0} (−1)ᵏq^{(k+1)²} = (1 − θ₄(q))/2 by ½, and the constants and monomials by themselves.

## 3. The observations

**Observation S3 (verified here; proved, given Theorem 67 of v73, which is this statement).** For Im x < 0: Ψ = 𝒩 + ℳ·G(−P) = X(Q)·U₊(Q) + Y(Q)·U₋(Q), with X, Y of §0 item 2.

- At x = 0.3 − 0.6i, −0.4 − 0.7i, 0.1 − 0.45i the two sides agree to 8·10⁻²⁴ (22 digits; J and I from the formulas of Theorem 37).
- Ψ(x + 1) = Ψ(x) to 10⁻²³. The Fourier coefficients of Ψ, from 36 points on Im x = −0.4, agree with the exact coefficients of X·U₊ + Y·U₋ up to Q¹⁶ (largest difference 5·10⁻⁶, at Q¹⁶), and the coefficients of Q⁻³, Q⁻², Q⁻¹ vanish to 10⁻²⁵.
- X = −3Q − 9Q² − 24Q³ − 53Q⁴ − 114Q⁵ − 228Q⁶ − 432Q⁷ − …, Y = ½ + ½Q − ½Q² − Q⁴ − (3/2)Q⁵ − Q⁶ − ….

How it was found: the Fourier coefficients of Ψ₁, Ψ₀ are half-integers; the termwise image of Theorem 32 with tails accounts for a small part; the rest, divided by (−Q;Q)∞ and resolved in the frame, is ½ in one component and a series in the other whose product with θ₄ has the coefficients of a Lambert series.

**Observation E (verified here; proved, given Theorem 64 of v73, which is this statement).** ℳ(x)·V₊(−P) = κ₊(x)·U₊(Q) and ℳ(x)·V₋(−P) = κ₋(x)·U₋(Q), κ₊ = −(ix)^{−1/2}Q^{5/24}P^{−1/6}, κ₋ = i·Q^{−1/4}·κ₊ (below 8·10⁻²³ at the three x). These are the analogues of the eigen-relations M·V±(R̃) = ρ±·V±(R) of v57 for a law between two different points. They should follow from the matrix form of Theorem Z (Theorem 20 of v30); not done.

*Remarks.*

1. **Periodicity is not formal (verified).** Above the axis Ψ(x + 1) = Ψ(x) is trivial, and it would follow below from the pair's law at σ = −1 − 1/x if the cocycle relation ℳ(x+1) = ℳ(x)·M(σ) held (M, N the matrix and vector of the pair's law, v57). Below the axis D = ℳ(x+1) − ℳ(x)·M(σ) is not 0: it has rank one, D·V₊ = 0 and D·V₋ ≠ 0 at R = −P(x+1), and D·G + d = 0 with d = 𝒩(x+1) − 𝒩(x) − ℳ(x)·N(σ) (10⁻²³ at one x, 10⁻¹² at another, where the class of v56 is less accurate). This is the sign c·c′ = −1 of v57 on the rigid direction. So on the free direction the periodicity of Ψ follows from the laws, and on the rigid direction it is an identity that involves 𝔱.
2. **𝔐 in Zwegers' notation (from memory).** 𝔪(q) = i·q^{1/8}μ(½, ½; τ) for q = e^{2πiτ}, and 𝔐(X) = i·X^{1/4}μ(τ′/2, τ′/2; τ′) for X = e^{πiτ′}: the Appell–Lerch sum at the other half-period. Both are second-order mock theta functions in McIntosh's sense; which of his functions 𝔐 is was not looked up.
3. **Integrality.** 2Ψ₁, 2Ψ₀, 2Y and X have integer coefficients as far as computed. The coefficients of Ψ₁ change sign at Q¹² and then grow.

## 4. Proposition L and Theorem 63

**Proposition L (literature, from memory, verified here; proved in v73: it is the first form of Theorem 49 of v65).** For Im τ > 0, q = e^{2πiτ}, X = e^{−πi/τ}:

  q^{−1/8}·𝔪(q) + (−iτ)^{−1/2}·X^{−1/4}·𝔐(X) = ½·∫_ℝ e^{πiτy²}/cosh(πy) dy.

It is Zwegers' transformation of μ(u, v; τ) under τ → −1/τ at u = v = ½ (Remark 2). Verified at τ = 0.2 + 0.9i, −0.3 + 0.6i, 0.35i to 2·10⁻²³. A proof by the method of v66 (two shift relations for an integral, two Appell-type sums) was not written. It is a different law from Theorem 51 of v66, which is the law of 𝔪(−R) under the theta group.

**Theorem 63 (proved, given Observations S3 and E; (b) also given Proposition L; (c) also given Lemma P28 and Theorem 53 of v67).** Let Im x < 0 and 𝒩 = n₊·U₊ + n₋·U₋.

- (a) X(Q) = n₊(x) + ½κ₊(x)·W(−P) and Y(Q) = n₋(x) + ½κ₋(x)·𝔱(−P).
- (b) n₊(x) = 𝔰(Q) − ½κ₊(x)·s₀(−P) − ¼κ₊(x)·P^{1/8}(P;P²)∞·∫_ℝ e^{πiy²/(2x)}/cosh(πy) dy.
- (c) Let W₁ = W + E(Z)·s^h with E entire (the solutions of Theorem 53) and G₁ = ½𝔱V₋ + ½W₁V₊. Then 𝒩 + ℳ·G₁(−P) = X₁·U₊ + Y·U₋ with

    X₁ = X + E(Z)·σ^h(Q),  σ^h(Q) = −¼·ψ(Q)·[(−Q^{1/2};Q)⁸∞ + (Q^{1/2};Q)⁸∞]/(−Q;Q)⁴∞ = −½ − (25/2)Q − …,  Z = −2^{−12}Q^{−1}(−Q;Q)∞^{−24}.

  X₁ is holomorphic at Q = 0 if and only if E is constant, and then X₁(0) = −½E. So W is the only solution of the continued law of the pair for which X₁ is a power series in Q without constant term.

*Proof.* (a) By E, ℳ·G(−P) = ½𝔱(−P)κ₋U₋ + ½W(−P)κ₊U₊; compare with S3 in the basis U₊, U₋ (Lemma P36 (i)). (b) W(−P) = s₀(−P) + (P;P²)∞𝔪(P). Proposition L at τ = 1/(2x) (Im τ > 0), where q = P and X = Q: 𝔪(P) = P^{1/8}·[½𝔥 − (2ix)^{1/2}Q^{−1/4}𝔐(Q)] with 𝔥 the integral. With (P;P²)∞ = √2·P^{1/24}Q^{1/24}(−Q;Q)∞ (§1): ½κ₊·(P;P²)∞·P^{1/8}·(−(2ix)^{1/2}Q^{−1/4}𝔐) = (−Q;Q)∞·𝔐, because ½·(−(ix)^{−1/2}Q^{5/24}P^{−1/6})·√2·P^{1/6}Q^{1/24}·(−√2(ix)^{1/2}Q^{−1/4}) = 1. So (a) reads 𝔰 + (−Q;Q)∞𝔐 = n₊ + ½κ₊s₀(−P) + (−Q;Q)∞𝔐 + ¼κ₊P^{1/8}(P;P²)∞𝔥. (c) ℳ·(G₁ − G)(−P) = ½E(Z)s^h(−P)·κ₊U₊ by E. Lemma P28 of v67 at w = −x: s^h(−P) = P^{1/6}(ix)^{1/2}θ₂(w)[𝔣(w)⁸ + 𝔣₁(w)⁸]/𝔣₂(w)⁴ and Z = −𝔣₂(w)^{−24}; with θ₂(w) = 2Q^{1/8}ψ(Q), 𝔣(w)⁸ + 𝔣₁(w)⁸ = Q^{−1/6}[(−Q^{1/2};Q)⁸∞ + (Q^{1/2};Q)⁸∞] and 𝔣₂(w) = √2·Q^{1/24}(−Q;Q)∞ this gives ½κ₊s^h(−P) = σ^h(Q) and the formula for Z. σ^h(0) = −½ ≠ 0 and Z has a simple pole at Q = 0, so E(Z)σ^h is bounded near Q = 0 only if E is bounded near ∞, that is constant (Liouville). ∎

*Remarks.*

1. **(b) is S2 at the cusp 1.** Theorem 52 of v66 writes the free component of the pair's own kernel integrals as ½s₀(R) − ½ρ₊s₀(P) plus a multiple of a Mordell integral. (b) is the same statement for the kernel integrals of ψ₁\*, ψ₀\*: a sum of tails in each of the two variables and a Mordell integral, with no mock theta function.
2. **Where the growth of W at R = −1 is.** By (a), W(−P) = (2/κ₊)·(X − n₊) with 2/κ₊ = −2(ix)^{1/2}Q^{−5/24}P^{1/6}. On the radius, x = −iπ/ε, Theorem 62 (a) of v71 gives |n₊ − X| = ½|κ₊|·W between c·ε^{κ}·Q^{11/60} and C·ε^{−κ}·Q^{11/60}, and X = O(Q). So n₊ decays like Q^{11/60} up to powers of ε, and the quotient W·e^{−π²/(20ε)} is a function of ε with the expansion 1 − 0.350ε + … times the constant (numerics of §5), not a series in Q. An expansion of n₊ by steepest descent would give the constant √2ϕ/5^{1/4} of v71 (ϕ = (√5 − 1)/2) and this series; not done.
3. **(c) against Theorem 54.** Theorem 54 of v67 selects W by its growth at R = −1 among all E. Here the condition is on the other side of the law: regularity of X at Q = 0 leaves the constants E, and X(0) = 0 removes them. A constant E ≠ 0 changes W by a multiple of s^h, which grows like Q^{−5/24} at this cusp, but changes X only by the power series E·σ^h.

## 5. Numerics

`psi_star/v72/cusp1.py`, 22 digits (part h: 40 digits); x = 0.3 − 0.6i, −0.4 − 0.7i, 0.1 − 0.45i.

| statement | result |
|---|---|
| (a) Ψ(x + 1) − Ψ(x), Ψ(x + 2) − Ψ(x) at two x | 1·10⁻²³, 4·10⁻²⁴; 3·10⁻²⁰, 3·10⁻²⁴ |
| (b) Fourier coefficients of Ψ₁, Ψ₀ (36 points, Im x = −0.4) against the exact series of X·U₊ + Y·U₋, Q⁰ … Q¹⁶ | largest difference 5·10⁻⁶ and 1.5·10⁻⁶ (at Q¹⁶); Q⁻³ … Q⁻¹: 2·10⁻²⁵ |
| (c) Observation S3 | 7·10⁻²⁴, 5·10⁻²⁴, 7·10⁻²⁴ |
| (c) Observation E, both relations | below 8·10⁻²³ |
| (c) the two scalar laws of Theorem 63 (a) | below 4·10⁻²³ |
| (d) Proposition L at three τ | below 2·10⁻²³ |
| (e) Theorem 63 (b) | below 9·10⁻²⁴ |
| (f) ½κ₊s^h(−P) = σ^h(Q) | below 4·10⁻²³ |
| (g) D = ℳ(x+1) − ℳ(x)M(σ): det D, D·V₊, D·V₋, D·G + d at x = −0.4 − 0.7i | 3·10⁻²³, 9·10⁻²³, 0.048, 1·10⁻²³ (at 0.3 − 0.6i: 8·10⁻¹⁴, 1·10⁻¹², 0.053, 4·10⁻¹³) |
| (h) log[W(−e^{−ε})·e^{−π²/(20ε)}/C]/ε at ε = 0.4, 0.2, 0.1, 0.05, 0.025 | −0.3297, −0.3389, −0.3443, −0.3472, −0.3487 (differences halve: a limit near −0.350 and a term in ε²) |

Sizes at the three x: |Ψ| = 0.06, 0.03, 0.17; |X| = 0.07, 0.04, 0.21; |W(−P)| = 0.24, 0.24, 0.25; |n₊| = 0.12, 0.10, 0.12.

## 6. Open items

1. Proofs of Observations S3 and E. E should be a consequence of Theorem 20 of v30. For S3, by Theorem 63 (a), (b) and Lemma P36 it is equivalent to two statements about the kernel integrals: (b), and Y = n₋ + ½κ₋𝔱(−P). With the formulas of Theorem 37 these are identities between series in Q and P and Mordell integrals μ(c), as in v59–v66.
2. Proposition L by the method of v66; the name of 𝔐 among McIntosh's functions.
3. The expansion of n₊ at x → −i∞ (the constant and the series of W at R = −1; Remark 2).
4. The other halves: F̌(−1), F̌(−q) (f₁\*, f₀\*) and the bilateral sum below the axis; whether 2Ψ₁, 2Ψ₀ are in the literature.
5. An independent check.

## Scripts

`psi_star/v72/cusp1.py [a b c d e f g h]`, `run_log.txt` (complete output of `python3 cusp1.py`), `README.md`. The script uses the classes of `psi_star/v55` and, for part g, `psi_star/v56`.
