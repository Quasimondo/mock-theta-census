# Mock theta search: addendum v209 (the second family of Bringmann, Lovejoy and Rolen as a vector for the full modular group: 6k(k + 1) components in three blocks, with the matrices; Observation M82 of v204 follows; the two halves of every component have the same asymptotic expansions at every rational point)

Session of 11 Dec 2026 (Claude Fable 5.2 with Mario Klingemann). After `addendum-v208.md`. Task: Observation M82 of v204 as a theorem: the law of the forms of the second family under τ ↦ −1/τ, and the vector for the full modular group that v204 §6 item 2 asks for.

**Independent check** (Claude Opus, 14 Dec 2026, `psi_star/v209/check_v209.py`, own code: the K₀-series U_x, V_x summed over lattice points with the weights w decided in integers, the matrices from their definitions, exact Fourier coefficients (numpy, scipy, python-flint); nothing from `vector2.py`; 1 second). The proofs of **Lemma P237** (a)–(e), **Theorem 219** (a)–(e), **Corollary 72** and **Theorem 220** were read; no gap. The criterion of the paper and the formula (S) were taken as quoted in v95 and v99, as the addendum does; I did not open the paper. Tested: **Lemma P237** (a) the symmetries, (b) τ ↦ τ + 1, (d) τ ↦ −1/τ in the form with the sum over all 4pp′ odd classes, for odd classes and for even classes including β even and α odd (k = 1, 2; two points τ; at most 1.4·10⁻¹⁵), all on the K₀-series themselves, so without the step Φ̂ = Φ; (c) no point with p′|X| = p|Y| on the odd classes and on the even classes of block I, no point with |X| = |Y| when α ≢ β, and (e) the hypotheses of the criterion, exact, for k ≤ 8. **Theorem 219**: (b), (c) the matrix identities C₁C₁ᵀ, C₂², K₁², K₂ symmetric, C·C⁻¹ = 1, K² = 1 for k ≤ 6; (a)–(d) on the three blocks of functions for k ≤ 3 at two points (at most 1.8·10⁻¹⁵, functions up to 2.6); (e) the parities of 16pp′·m, k ≤ 8. **Corollary 72** (b) and **Observation M84** (a): no component vanishes and the 6k(k + 1) coefficient vectors have full rank modulo a prime for k ≤ 4; no u_{α,β} vanishes for k = 5. **Observation M84** (b): u_{(1,1)}, u_{(3,1)} carry ½χ(n)T(n) at −n/48 and u_{(2,1)} carries T(n) at n/6, with T(n) from σ and σ\* (80 coefficients). **Theorem 220**, a spot check only: for k = 1 and four components (u_{(2,1)}, u_{(1,1)}, 𝔳 + 𝔴 at (1, 1), 𝔳 − 𝔴 at (3, 1)) the limits of F_g from above and below agree at x₀ = 0, ½, ⅓ (relative gap 10⁻⁴ to 10⁻³ at the smallest radius, shrinking with it; at x₀ = 0 the limits are ±2, 4). Not tested: part A of the addendum (the orbit in the Weil representation). My slip: my first test of Theorem 220 used points at the distance 0.025 from x₀, where the term x⁻¹·W·F(−1/x) is not small (the smallest frequency of the other components is 1/192), and failed; with the distance 10⁻³/c² and coefficients up to |m| = 60000 it passes.

Labels: **proved** (a complete argument is written here), **proved, given …**, **verified**, **literature** (quoted: Zwegers' theorem and the criterion of the paper, in the form in which v95 §1 and v99 §2 quote them from arXiv:1603.01783v3; the paper was not opened again for this addendum), **from memory**.

Notation. As in v204: the paper is Bringmann, Lovejoy, Rolen, arXiv:1603.01783; k ≥ 1, p = 2k + 2, p′ = 2k + 1, M = 4k + 3, A = diag(2p, −2p′), Q(r) = p·r₁² − p′·r₂², B(r, s) = 2p·r₁s₁ − 2p′·r₂s₂, b = (1/(4p), 1/(4p′)), a\* = (−a₁, a₂). Zwegers' functions Φ_{a,b}, the completed functions Φ̂_{a,b} with their definition (2.7), the weights ρ_A, ρ_A^⊥ and the formula (S) are as quoted in v95 §1. A⁻¹ℤ² = (ℤ/(2p)) × (ℤ/(2p′)). An *even class* is a = (α/(2p), β/(2p′)) with integers α, β (an element of A⁻¹ℤ²); an *odd class* is y = (j/(4p), l/(4p′)) with j and l odd (an element of −b + A⁻¹ℤ²). For a class x of either kind, not in ℤ²,

    Û_x = e(−B(x, b))·Φ̂_{x,b},        V̂_x = Φ̂_{x,0},        U_x, V_x: the same with Φ in place of Φ̂.

u_{α,β} = U_a for the even class a = (α/(2p), β/(2p′)); for α even and β odd these are the forms of v204. For a point r = x + (n, ν) put X = 4p·r₁ and Y = 4p′·r₂ (integers; for an even class both are even), so that Q(r) = (p′X² − pY²)/(16pp′), and

    w(r) = [p′|X| > p|Y|] + ½·[p′|X| = p|Y|] + [|X| < |Y|] + ½·[|X| = |Y|].

The three blocks, each with 2k(k + 1) functions:

    I:    u_{α,β},                                          0 ≤ α ≤ p − 1,  β odd, 1 ≤ β ≤ 2k − 1;
    II:   𝔳_{j,l} = V_{j,l} − V_{j,2p′−l},                    j odd, 1 ≤ j ≤ 2p − 1,  l odd, 1 ≤ l ≤ 2k − 1;
    III:  𝔴_{j,l} = U_{j,l} − (−1)^{(p′−l)/2}·U_{j,2p′−l},     the same j, l;

here V_{j,l}, U_{j,l} belong to the odd class (j/(4p), l/(4p′)). The matrices:

    C₁ = [cos(παj/(2p))]   (0 ≤ α ≤ p − 1; j odd in [1, 2p − 1]),        C₂ = [cos(πβl/(2p′))]   (β, l odd in [1, 2k − 1]),
    K₁ = [cos(πjj′/(4p))]  (j, j′ odd in [1, 2p − 1]),                    K₂ = [cos(πll′/(4p′)) − σ_{l,l′}·sin(πll′/(4p′))]   (l, l′ odd in [1, 2k − 1]),

with σ_{l,l′} = (−1)^{(p′−l)/2 + (l′−1)/2}, and ε_0 = ½, ε_α = 1 for α ≥ 1.

---

## 0. Summary

1. **Lemma P237 (the classes; §1).** For every even or odd class: the symmetries of Û and V̂; the law under τ ↦ τ + 1 (it fixes Û_a for even a and exchanges V̂_y and Û_y for odd y); the law under τ ↦ −1/τ (Û_a for even a goes to the V̂_y, and the Û_y go to the Û_y); the weights of the K₀-series; and Φ̂ = Φ for the classes that are needed.
2. **Theorem 219 (the vector; §2).** The 6k(k + 1) functions of the blocks I, II, III are closed under τ ↦ τ + 1 and τ ↦ −1/τ:

       u(−1/τ) = C·𝔳(τ),    𝔳(−1/τ) = C⁻¹·u(τ),    𝔴(−1/τ) = K·𝔴(τ),        C = (2/√(pp′))·C₁ ⊗ C₂,    K = (2/√(pp′))·K₁ ⊗ K₂,
       u_{α,β}(τ + 1) = e(α²/(4p) − β²/(4p′))·u_{α,β}(τ),    𝔳_{j,l}(τ + 1) = e(j²/(16p) − l²/(16p′))·𝔴_{j,l}(τ),    𝔴_{j,l}(τ + 1) = e(j²/(16p) − l²/(16p′))·𝔳_{j,l}(τ),

   and C⁻¹ = (4/√(pp′))·(C₁ᵀ·diag(ε)) ⊗ C₂, K² = 1. All 6k(k + 1) functions are K₀-series with the weights w: Maass forms of eigenvalue ¼ whose two halves are sums over cones.
3. **Corollary 72 (§2).** (a) Observation M82 of v204. (b) The image of u_{α,β} under τ ↦ −1/τ lies in block II, whose frequencies are disjoint from those of block I; so the k(k + 1) forms of v204 are not closed, and the vector that contains them has the 6k(k + 1) components above.
4. **Theorem 220 (the two halves at rational points; §3).** For each of the 6k(k + 1) functions u_{α,β}, 𝔳_{j,l} ± 𝔴_{j,l}: the generating series of its coefficients of positive frequency (above the real axis) and minus that of its coefficients of negative frequency (below) have complete asymptotic expansions at every rational point, and the two coincide. For the forms of v204 this is: q^{Q(a)}·𝒩⁺_{(α,β)}(q²) at q → ξ and −𝔔^{−Q(a)}·𝒩⁻_{(α,β)}(𝔔²) at 𝔔 → ξ⁻¹ have the same expansion, for every root of unity ξ. This is the counterpart of Theorem 109 of v99 and the analytic side of the rule of v196.
5. **Observation M84 (§4).** (a) The 6k(k + 1) functions are linearly independent for k ≤ 4 (exact, from their Fourier coefficients). (b) For k = 1 the components u_{(1,1)}, u_{(3,1)} have the coefficients ±T(n)/2 of Cohen's form, at the frequencies −n/48.
6. **Not done.** That no u_{α,β} vanishes, and the linear independence, for every k; q-hypergeometric series for the halves of the new components (odd α, and the blocks II, III); the values of the limits in item 4.

---

## 1. Lemma P237

**Lemma P237 (proved from the definitions quoted in v95 §1; part (d): given the formula (S) quoted there; part (e): given the criterion of the paper as quoted in v99 §2).** For every k ≥ 1:

- (a) *Symmetries.* For a class x of either kind and λ ∈ ℤ²: V̂_{x+λ} = V̂_x and Û_{x+λ} = (−1)^{λ₁+λ₂}·Û_x; V̂ and Û are even in each coordinate of x. Hence Û_x = 0 if x₁ ∈ ½ + ℤ or x₂ ∈ ½ + ℤ.
- (b) *τ ↦ τ + 1.* For an even class a: Û_a(τ + 1) = e(Q(a))·Û_a(τ). For an odd class y: V̂_y(τ + 1) = e(Q(y))·Û_y(τ) and Û_y(τ + 1) = e(Q(y))·V̂_y(τ).
- (c) *The series.* For a class x ∉ ℤ² and r = x + (n, ν): ρ_A(r) = 1, ½, 0 for p′|X| >, =, < p|Y|, and ρ_A^⊥(r) = 1, ½, 0 for |X| <, =, > |Y|; Q(r) ≠ 0; so

      U_x(τ) = √v·Σ_{n,ν} w(r)·(−1)^{n+ν}·K₀(2π|Q(r)|v)·e(Q(r)u),        V_x(τ) = √v·Σ_{n,ν} w(r)·K₀(2π|Q(r)|v)·e(Q(r)u)

  with w = ρ_A + ρ_A^⊥ as in the notation. The case p′|X| = p|Y| does not occur for an odd class, nor for an even class with β odd and 0 ≤ α ≤ p − 1. Points with |X| = |Y| (weight ½) can occur only for odd classes and for even classes with α ≡ β modulo 2. The series converge absolutely, the coefficient of e(mu) is O(√|m|), and the functions decay exponentially for v → ∞.
- (d) *τ ↦ −1/τ.* For an even class a ∉ ℤ², and for an odd class y:

      Û_a(−1/τ) = (4pp′)^{−1/2}·Σ_{y′} e(B(y′, a))·V̂_{y′}(τ),        Û_y(−1/τ) = (4pp′)^{−1/2}·Σ_{y′} e(B(y, y′))·Û_{y′}(τ),

  the sums over the 4pp′ odd classes y′ modulo ℤ². With the symmetries (a), for a = (α/(2p), β/(2p′)) and y = (j/(4p), l/(4p′)):

      Û_a(−1/τ) = (2/√(pp′))·Σ_{j′,l′} cos(παj′/(2p))·cos(πβl′/(2p′))·V̂_{j′,l′}(τ),        Û_y(−1/τ) = (2/√(pp′))·Σ_{j′,l′} cos(πjj′/(4p))·cos(πll′/(4p′))·Û_{j′,l′}(τ),

  the sums over j′ odd in [1, 2p − 1] and l′ odd in [1, 2p′ − 1].
- (e) *Φ̂ = Φ.* Û_a = U_a for the even classes with 0 ≤ α ≤ p − 1 and β odd, and Û_y = U_y, V̂_y = V_y for every odd class y.

*Proof.* (a) From (2.7): Φ̂_{x+λ,b} = Φ̂_{x,b}; Φ̂_{x,b+μ} = e(B(x, μ))·Φ̂_{x,b} for μ ∈ A⁻¹ℤ² (because B(λ, μ) ∈ ℤ); Φ̂_{−x,−b} = Φ̂_{x,b}; Φ̂_{x\*,b\*} = Φ̂_{x,b} (v95 §2, Remark; v99, Lemma P79 (ii)). For V̂ these give the statements directly (b = 0). For Û: Û_{x+λ} = e(−B(λ, b))·Û_x and B(λ, b) = (λ₁ − λ₂)/2. With −b = b − 2b and 2b = (1/(2p), 1/(2p′)) ∈ A⁻¹ℤ²: Û_{−x} = e(B(x, b))·Φ̂_{x,−b} = e(B(x, b) − 2B(x, b))·Φ̂_{x,b} = Û_x. With b\* = b − (1/(2p), 0): Φ̂_{x\*,b} = Φ̂_{x,b\*} = e(−x₁)·Φ̂_{x,b}, and B(x\*, b) = −(x₁ + x₂)/2, so Û_{x\*} = e((x₁ + x₂)/2 − x₁)·Φ̂_{x,b} = Û_x. An even function with Û_{x+(1,0)} = −Û_x vanishes at x₁ = ½; likewise for x₂.

(b) In (2.7) the variable u occurs only in q^{Q(r)}, so τ ↦ τ + 1 multiplies the term of r by e(Q(r)). For r = x + λ: Q(r) = Q(x) + B(x, λ) + Q(λ), Q(λ) = pλ₁² − p′λ₂² ∈ ℤ, and B(x, λ) = (Xλ₁ − Yλ₂)/2 with (X, Y) the numerators of x over 4p, 4p′. For an even class X and Y are even and e(Q(r)) = e(Q(x)). For an odd class e(Q(r)) = e(Q(y))·(−1)^{λ₁+λ₂}. Since e(B(r, b)) = e(B(x, b))·(−1)^{λ₁−λ₂}, the factor (−1)^{λ₁+λ₂} turns the series of V̂_y into that of Û_y and conversely.

(c) As in Lemma P225 (i) of v204: c₁^⊥, c₂^⊥ are positive multiples of (1, −1), (1, 1); B(r, c₁)·B(r, c₂) is a positive multiple of r₂² − r₁², and |r₁| > |r₂| is p′|X| > p|Y|; B(r, c₁^⊥)·B(r, c₂^⊥) = (2p·r₁)² − (2p′·r₂)² = (X² − Y²)/4. Q does not vanish on rational points other than 0 because pp′ is not a square. e(B(r, b)) = e(B(x, b))·(−1)^{n−ν}. On p′|X| > p|Y|: Q(r) ≥ r₁²; on |X| ≤ |Y|: −Q(r) ≥ (p′/p)·r₂²; so there are O(√m) points with |Q(r)| = m in the two regions, which gives the convergence, the bound and the decay. For an odd class p′|X| is odd and p|Y| is even. For an even class with β odd write X = 2X′, Y = 2Y′, X′ = 2pn + α, Y′ = 2p′ν + β: p′|X′| = p|Y′| forces p | α, so α = 0, and then 2p′|n| = |Y′| is odd, which is impossible. |X′| = |Y′| needs α ≡ β modulo 2.

(d) In (S) −det A = 4pp′ and the sum runs over −b + P, P ∈ A⁻¹ℤ²/ℤ², that is over the odd classes y′ modulo ℤ². For an even class a ∉ ℤ² (so that Q does not vanish on a + ℤ²; it does not vanish on y′ + ℤ² either): Φ̂_{y′,a} = e(B(y′, a))·Φ̂_{y′,0} because a ∈ A⁻¹ℤ², and the prefactor e(B(a, b)) of (S) cancels against that of Û_a. For an odd class y: y − b ∈ A⁻¹ℤ², so Φ̂_{y′,y} = e(B(y′, y − b))·Φ̂_{y′,b} = e(B(y′, y))·Û_{y′}, and again the prefactor cancels. For the second forms: B(y′, a) = αj′/(4p) − βl′/(4p′) and B(y, y′) = jj′/(8p) − ll′/(8p′). The classes ±j′ modulo 4p are represented by the odd j′ in [1, 2p − 1] (the class 4p − j′ is −j′), and likewise for l′. In the first sum V̂ is even and periodic, which gives 2cos(παj′/(2p))·2cos(πβl′/(2p′)). In the second Û_{y′} is even, and e(B(y, y′))·Û_{y′} is periodic in y′ (both factors change sign under j′ ↦ j′ + 4p, because j is odd), which gives 2cos(πjj′/(4p))·2cos(πll′/(4p′)). The factor is 4/√(4pp′) = 2/√(pp′).

(e) The criterion (the second theorem of the paper, second alternative, as quoted in v99 §2 and used in Lemma P225 (iii) of v204) asks, for Φ̂_{x,b′}: γ_M·x ≡ x\*, γ_M·x\* ≡ x, γ_M·b′ ≡ b′\*, γ_M·b′\* ≡ b′ modulo ℤ², B(x, μ) and B(x\*, μ) integral for the shifts μ of the second argument, x ≠ 0 and x₁ ± x₂ ∉ ℤ; γ_M = [M, M − 1; M + 1, M] = [2p − 1, 2p′; 2p, 2p′ + 1]. For b′ = b the shifts are (1, 1) and 0 (v204, Lemma P225 (iii)); for b′ = 0 they are 0. *Even class, 0 ≤ α ≤ p − 1, β odd:* the computation of Lemma P225 (iii) uses only that α and β are integers: γ_M·a = (α + β − a₁, α + β + a₂) ≡ a\*, B(a, (1, 1)) = α − β; and a₁ ± a₂ = (p′α ± pβ)/(2pp′) with 0 < |p′α ± pβ| < 2pp′ (it is 0 only if p | α, so α = 0 and then β = 0; and p′α + pβ ≤ p′(p − 1) + p(p′ − 2)). *Odd class:* γ_M·y = (j/2 − j/(4p) + l/2, j/2 + l/2 + l/(4p′)) = y\* + ((j + l)/2)·(1, 1), and (j + l)/2 is an integer; with −j in place of j, γ_M·y\* ≡ y. B(y, (1, 1)) = (j − l)/2 and B(y\*, (1, 1)) = −(j + l)/2 are integers. y₁ ± y₂ = (p′j ± pl)/(4pp′), and p′j ± pl is odd. So the criterion applies to Φ̂_{a,b}, Φ̂_{y,b} and Φ̂_{y,0}. ∎

*Remark.* The criterion is used here in the form in which v99 quotes it, also for the second argument 0, which the paper does not need. Part C of the script tests the statements that depend on it without it: the laws (b) and (d) hold for the K₀-series U, V themselves, for every even class a ∉ ℤ² (also with β even) and every odd class, with differences at most 2·10⁻¹⁵.

---

## 2. Theorem 219 and Corollary 72

**Theorem 219 (proved, given Lemma P237).** For every k ≥ 1, with the blocks and matrices of the notation:

- (a) u(−1/τ) = C·𝔳(τ), C = (2/√(pp′))·C₁ ⊗ C₂.
- (b) C₁·C₁ᵀ = (p/2)·diag(2, 1, …, 1) and C₂² = (p′/4)·1, so C is invertible, C⁻¹ = (4/√(pp′))·(C₁ᵀ·diag(ε)) ⊗ C₂, and 𝔳(−1/τ) = C⁻¹·u(τ):

      𝔳_{j,l}(−1/τ) = (4/√(pp′))·Σ_{α=0}^{p−1} Σ_{β odd} ε_α·cos(παj/(2p))·cos(πβl/(2p′))·u_{α,β}(τ).

- (c) 𝔴(−1/τ) = K·𝔴(τ), K = (2/√(pp′))·K₁ ⊗ K₂; K₁² = (p/2)·1, K₂ is symmetric, and K² = 1.
- (d) u_{α,β}(τ + 1) = e(α²/(4p) − β²/(4p′))·u_{α,β}(τ); 𝔳_{j,l}(τ + 1) = e(j²/(16p) − l²/(16p′))·𝔴_{j,l}(τ) and 𝔴_{j,l}(τ + 1) = e(j²/(16p) − l²/(16p′))·𝔳_{j,l}(τ). So 𝔳_{j,l} ± 𝔴_{j,l} are multiplied by ±e(j²/(16p) − l²/(16p′)).
- (e) With S = [0, C, 0; C⁻¹, 0, 0; 0, 0, K] on (u, 𝔳, 𝔴): S² = 1. All 6k(k + 1) functions are K₀-series as in Lemma P237 (c); their frequencies m satisfy: 16pp′·m ≡ 0 modulo 4 in block I, and 16pp′·m odd in blocks II and III.

*Proof.* (a) Lemma P237 (d), (e) for a = (α/(2p), β/(2p′)) with β odd: cos(πβ(2p′ − l′)/(2p′)) = cos(πβ − πβl′/(2p′)) = −cos(πβl′/(2p′)), so the terms l′ and 2p′ − l′ combine to cos(πβl′/(2p′))·(V_{j′,l′} − V_{j′,2p′−l′}), and the term l′ = p′ has the factor cos(πβ/2) = 0.

(b) For an integer e, Σ over the odd j modulo 4p of e(ej/(4p)) is 2p·(−1)^{e/(2p)} if 2p | e and 0 otherwise; the classes j and 4p − j give Σ_{j odd, 1 ≤ j ≤ 2p−1} cos(πej/(2p)) = p for e ≡ 0, −p for e ≡ 2p modulo 4p, and 0 otherwise. For 0 ≤ α, α″ ≤ p − 1: Σ_j cos(παj/(2p))·cos(πα″j/(2p)) = ½Σ_j [cos(π(α − α″)j/(2p)) + cos(π(α + α″)j/(2p))], with |α − α″| < p and 0 ≤ α + α″ ≤ 2p − 2; so it is (p/2)·(δ_{α,α″} + δ_{α+α″,0}). C₂² = (p′/4)·1 is the computation in the proof of Theorem 108 (c) of v99 with p′ in place of p (the odd indices 1 ≤ β ≤ p′ − 2). Replacing τ by −1/τ in (a): u(τ) = C·𝔳(−1/τ).

(c) By Lemma P237 (d), (e), for every odd class: U_{j,l}(−1/τ) = (2/√(pp′))·Σ_{j′,l′} cos(πjj′/(4p))·cos(πll′/(4p′))·U_{j′,l′}(τ). Put s_l = (−1)^{(p′−l)/2}. For l′ odd, cos(π(2p′ − l)l′/(4p′)) = cos(πl′/2 − πll′/(4p′)) = (−1)^{(l′−1)/2}·sin(πll′/(4p′)), so in 𝔴_{j,l}(−1/τ) the coefficient of cos(πjj′/(4p))·U_{j′,l′} is c(l, l′) = cos(πll′/(4p′)) − s_l·(−1)^{(l′−1)/2}·sin(πll′/(4p′)), the entry of K₂ extended to all odd l′ in [1, 2p′ − 1]. For the reflected index 2p′ − l′, with cos(πl(2p′ − l′)/(4p′)) = (−1)^{(l−1)/2}·sin(πll′/(4p′)) and sin(πl(2p′ − l′)/(4p′)) = (−1)^{(l−1)/2}·cos(πll′/(4p′)) (l is odd):

      c(l, 2p′ − l′) = (−1)^{(l−1)/2}·sin(πll′/(4p′)) − s_l·(−1)^{(2p′−l′−1)/2}·(−1)^{(l−1)/2}·cos(πll′/(4p′)) = −s_{l′}·c(l, l′):

  for the cosine, (p′ − l)/2 + (2p′ − l′ − 1)/2 + (l − 1)/2 = (p′ − l′)/2 + p′ − 1 and p′ − 1 is even; for the sine, (p′ − l′)/2 + (p′ − l)/2 + (l′ − 1)/2 = p′ − (l + 1)/2, and (−1)^{p′−(l+1)/2} = (−1)^{(l−1)/2} because p′ is odd. So the terms l′ and 2p′ − l′ combine to c(l, l′)·𝔴_{j′,l′}, and c(l, p′) = −s_{p′}·c(l, p′) = −c(l, p′) = 0. This is 𝔴(−1/τ) = K·𝔴(τ). The exponents in σ_{l,l′} and σ_{l′,l} differ by l′ − l, which is even, so K₂ is symmetric. K₁² = (p/2)·1 by the sum in (b): Σ_{j′} cos(πjj′/(4p))·cos(πj″j′/(4p)) = ½Σ_{j′}[cos(πe₋j′/(2p)) + cos(πe₊j′/(2p))] with e_± = (j ± j″)/2, |e₋| < p and 1 ≤ e₊ ≤ 2p − 1. The same holds for K₁′ = [cos(πll′/(4p′))] with l, l′ odd in [1, 2p′ − 1]: K₁′² = (p′/2)·1. So K̃ = (2/√(pp′))·K₁ ⊗ K₁′ satisfies K̃² = 1 on the space with basis e_{j,l}; the computation above says that the span of the vectors e_{j,l} − s_l·e_{j,2p′−l} (l < p′), which are linearly independent, is invariant under K̃, and that K is the matrix of K̃ on it. Hence K² = 1.

(d) Lemma P237 (b), (e). Q(a) = α²/(4p) − β²/(4p′). For the odd class with (j, 2p′ − l): Q = j²/(16p) − (2p′ − l)²/(16p′) = Q(y) − (p′ − l)/4, and e(−(p′ − l)/4) = (−1)^{(p′−l)/2}. So 𝔳_{j,l}(τ + 1) = e(Q(y))·[U_{j,l} − (−1)^{(p′−l)/2}·U_{j,2p′−l}] = e(Q(y))·𝔴_{j,l}, and 𝔴_{j,l}(τ + 1) = e(Q(y))·[V_{j,l} − V_{j,2p′−l}].

(e) S² = 1 from C·C⁻¹ = 1 and K² = 1. The frequencies are the values Q(r) = (p′X² − pY²)/(16pp′): for an even class X and Y are even, for an odd class p′X² is odd and pY² is even. ∎

**Corollary 72 (proved, given Theorem 219; the non-vanishing in (b) verified for k ≤ 5).**

- (a) Observation M82 of v204: for α even and β odd, Φ_{a,b}(−1/τ) = (e(B(a, b))/√(4pp′))·Σ_{a′} Φ_{a′,a}(τ), with Φ on both sides.
- (b) A function that is a linear combination of block I and also one of block II is 0. So u_{α,β}(−1/τ) is a linear combination of the functions u only if u_{α,β} = 0. No u_{α,β} vanishes for k ≤ 5.

*Proof.* (a) Lemma P237 (d) for Φ̂ and (e): Φ̂_{a,b} = Φ_{a,b}, and Φ̂_{a′,a} = e(B(a′, a))·Φ̂_{a′,0} = e(B(a′, a))·Φ_{a′,0} = Φ_{a′,a}, because Φ has the same rule for a shift of the second argument by an element of A⁻¹ℤ². (b) A K₀-series √v·Σ_m c(m)K₀(2π|m|v)e(mu) with frequencies in (1/N)ℤ determines its coefficients (Fourier coefficients in u). By Theorem 219 (e) the frequencies of the two blocks are disjoint. If u_{α,β}(−1/τ) = C·𝔳 were in the span of block I, it would vanish identically, and then u_{α,β} = 0. The last statement is part E of the script. ∎

*Remarks.*

1. **The shape of the vector.** Under τ ↦ −1/τ the blocks I and II are exchanged and III goes to itself; under τ ↦ τ + 1 block I is fixed and II, III are exchanged. The first family (Theorem 108 of v99) has one block with k(k + 1) functions; there a − b lies in A⁻¹ℤ², here a does, and b = (1/(4p), 1/(4p′)) does not, which is where the odd classes come from. In the language of lattices: the sign (−1)^{n+ν} is a character of ℤ² that is trivial on L₂ = {n ≡ ν mod 2}; all the functions are combinations of theta series of the cosets of L₂ in its dual, a group of order 16pp′, and the 6k(k + 1) functions span the part of that representation which contains the forms of the paper (part A of the script: the orbit has this dimension for k ≤ 3).
2. **The factor of the second variable.** C₂ = [cos(πββ′/(2p′))] on the odd indices below p′ is the second factor of Theorem 108 of v99: up to signs the S-matrix of the Andrews–Gordon functions for the modulus 2k + 1 (from memory, as in Remark 2 there). The dimension is k·6(k + 1): this factor times a block of size 6(k + 1) from the first variable and the prime 2.
3. **Item 2 of Section 4 of the paper** asks about the other components of the vector-valued forms. For the second family: the forms of F₂(k, ℓ) and F₄(k, ℓ) are u_{(2k,β)} and u_{(0,β)} (v204, Corollary 67), two of the 2k + 2 values of α; the vector has 6k(k + 1) components, and the halves of all of them are the cone sums of Lemma P237 (c). For the components with α even the two halves are also given by v200 to v203; for α odd and for the blocks II, III no q-hypergeometric series is known to me.
4. **The paper's own group.** The paper proves that the forms are Maass forms on a congruence subgroup; which one it states was not looked up (v204 §6 item 3). From Theorem 219: u_{α,β} is a form, with a multiplier, for every subgroup that acts on the vector by multiples of the identity on block I; the principal congruence subgroup of level 16pp′ does (from memory: the level of the lattice L₂; not proved here).

---

## 3. Theorem 220

For a K₀-series g = √v·Σ_m c_g(m)·K₀(2π|m|v)·e(mu) put F_g(x) = Σ_{m>0} c_g(m)·e(mx) for Im x > 0 and F_g(x) = −Σ_{m<0} c_g(m)·e(mx) for Im x < 0.

**Theorem 220 (proved, given Theorem 219, Lemma P71 of v94 and the proofs of Theorem 104 (a) of v97 and Theorem 106 (a) of v98).** For every k ≥ 1 and every g among the 6k(k + 1) functions u_{α,β}, 𝔳_{j,l} + 𝔴_{j,l}, 𝔳_{j,l} − 𝔴_{j,l}: at every rational point x₀ the function F_g has complete asymptotic expansions in powers of x − x₀, non-tangentially from above and from below, and they coincide. In particular the two limits exist and are equal.

*Proof.* The vector G = (u, 𝔳 + 𝔴, 𝔳 − 𝔴) is in the setting of Lemma P71 with s = ½: each component is an eigenfunction of the Laplacian with eigenvalue ¼ (a K₀-series); G(τ + 1) = D·G(τ) with D diagonal and entries roots of unity (Theorem 219 (d)); G(−1/τ) = W·G(τ) with W the matrix of S in this basis, W² = 1 (Theorem 219 (e)); the components decay exponentially and their coefficients are O(√|m|) (Lemma P237 (c)). So Ψ = F − x⁻¹·W·F(−1/x), with F = (F_g), is holomorphic on ℂ′, Lemmas P75 of v97 and P77 of v98 give its expansion at 0, F(x + 1) = D·F(x), and F(w) is exponentially small for |Im w| → ∞ because no frequency is 0. The proofs of Theorem 104 (a) of v97 and Theorem 106 (a) of v98 use nothing else, as in the proof of Theorem 109 of v99. ∎

*In the notation of v204.* For α even and β odd, F_g for g = u_{α,β} is q^{Q(a)}·𝒩⁺_{(α,β)}(q²) with q = e^{2πix} above the axis and −𝔔^{−Q(a)}·𝒩⁻_{(α,β)}(𝔔²) with 𝔔 = e^{−2πix} below (Lemma P225 (ii) of v204). So for every root of unity ξ = e^{2πix₀}: the expansion of q^{Q(a)}·𝒩⁺_{(α,β)}(q²) for q → ξ and that of −𝔔^{−Q(a)}·𝒩⁻_{(α,β)}(𝔔²) for 𝔔 → ξ⁻¹ (both from inside the disc, the powers with q^{Q(a)} = e(Q(a)x)) are the same series in x − x₀. With Corollary 67 (a), (b) of v204 (the positive halves are 2q^{Q(a)}·F₂(k, ℓ; q²) and −q^{Q(a)}·F₄(k, ℓ; q²), the negative halves −2𝔔^{−Q(a)}·rule(F₂(k, ℓ))(𝔔²) and 𝔔^{−Q(a)}·rule(F₄(k, ℓ))(𝔔²)): for j = 2, 4 and every root of unity ξ, q^{Q(a)}·F_j(k, ℓ; q²) for q → ξ and 𝔔^{−Q(a)}·rule(F_j(k, ℓ))(𝔔²) for 𝔔 → ξ⁻¹ have the same expansion. The rule is an identity of formal series (v200, v202); this is the corresponding statement about the functions: the series that the rule makes of F_j continues F_j across the roots of unity, to all orders.

*What is not claimed.* The values of the limits. For the first family they are the finite sums F_j(k, ℓ; ξ) (Corollary 6 of v99, given a statement of the paper). F₂ is defined as an average of partial sums, and I have not looked at its values at roots of unity.

---

## 4. Observation M84 and numerics

**Observation M84 (verified: (a) exactly for k ≤ 4; (b) exactly for |n| ≤ 960).**

- (a) For k ≤ 4 the 6k(k + 1) functions of the three blocks are linearly independent: the matrix of their Fourier coefficients with |Q| ≤ 4 has rank 6k(k + 1) (12, 36, 72, 120) modulo a prime.
- (b) k = 1 (p = 4, p′ = 3, 12 components). With Cohen's coefficients T(n) (n ≡ 1 mod 24; v204 §4): u_{(2,1)} has the coefficient T(n) at the frequency n/6, and

      u_{(1,1)}(τ) = ½·√v·Σ_{n ≡ 1 (48)} χ(n)·T(n)·K₀(2π|n|v/48)·e(−nu/48),        u_{(3,1)}(τ) = ½·√v·Σ_{n ≡ 25 (48)} χ(n)·T(n)·K₀(2π|n|v/48)·e(−nu/48),

  with χ(n) = +1 for n ≡ 1, 25 and −1 for n ≡ 49, 73 modulo 96.

*What (b) says.* The two new components of block I for k = 1 carry the same coefficients as Cohen's form, at the frequencies −n/48: they are combinations of the complex conjugate of φ₀ at the points (τ + s)/2 with s ∈ ½ + ℤ (the residue of n modulo 48 and χ(n), which depends on n modulo 96, are characters of such shifts; the combination was not written out). u_{(0,1)} is described in v204 §4. The frequencies of the blocks II and III are −n/192 with n ≡ 1 modulo 24; I expect the conjugate of φ₀ at points (τ + s)/8 there, and have not checked it. 12 is the index of Γ₀(8) in the modular group, which fits a vector made of φ₀(4τ) and its images (from memory: Cohen's form is on Γ₀(2)).

`psi_star/v209/vector2.py`, 30 checks, 1 second.

| part | what | k | result |
|---|---|---|---|
| A | the orbit of the k(k + 1) vectors in the Weil representation of L₂ | 1, 2, 3 | dimension 12, 36, 72; spanned by the blocks; contains no u with β even |
| B | C₁C₁ᵀ, C₂², K₁², K₂², K₂ symmetric, C·C⁻¹, K², S², (ST)³ | 1 to 6 | at most 10⁻¹⁴ |
| C | Lemma P237 (a), (b), (d) and Theorem 219 (a), (b), (c) for the K₀-series, at τ = 0.3 + 0.9i and −0.4 + 1.1i | 1, 2, 3 | at most 2·10⁻¹⁵, functions up to 2.6 |
| D | the hypotheses of the criterion, exact | 1 to 8 | hold for all classes of the three blocks |
| E | frequencies; non-vanishing; rank of the coefficients | 1 to 5; 1 to 4 | as stated |
| F | Observation M84 (b) | 1 | 54 coefficients, \|n\| ≤ 960 |

(ST)³ = 1 for the matrices is verified (part B), not proved here; for k ≤ 4 it follows from the linear independence.

**What did not work.**

| what was tried | test and outcome | what it means |
|---|---|---|
| linear independence of the 36 functions for k = 2 from their values at 72 points τ | singular values from 38 down to 2·10⁻¹¹, numerical rank 28 | at points with v ≥ 0.35 few terms of the series matter; the rank is taken from the exact coefficients instead |
| the signs (−1)^{n+ν} as `(-1)**(n + m)` in the exact part | Python returns a float for a negative exponent, and the rank computation modulo a prime stopped with an error | replaced by 1 − 2·((n + m) mod 2) |
| first guess for the vector: the k(k + 1) forms together with the functions Φ_{a′,a} of v204 §3 | the orbit in the Weil representation has dimension 6k(k + 1), not 2k(k + 1): τ ↦ τ + 1 does not fix the V_y but turns them into the U_y, and α has to run over both parities | the three blocks |

---

## 5. Open

1. The check by the second instance. In particular the criterion of the paper for the second argument 0 (Lemma P237 (e)) against the source.
2. u_{α,β} ≠ 0 and the linear independence of the 6k(k + 1) functions for every k.
3. q-hypergeometric series for the halves of the new components: α odd in block I, and the blocks II, III; and whether the rule of v196 extends to them.
4. The values of the limits of Theorem 220 at roots of unity, for F₂ and F₄.
5. k = 1: the blocks II, III and u_{(0,1)} in terms of Cohen's form (Observation M84, the expectation after it).
6. The subgroup of the paper for these forms (v204 §6 item 3).

## Scripts

`psi_star/v209/vector2.py` with `run_log.txt` (30 checks, 1 second); `psi_star/v209/README.md`.
