# Mock theta search: addendum v146 (Observation M29 proved for every k: the multiple sums of the rule are generating functions of paths in a strip of k heights, one index of summation is one contraction of the path, and cutting the path at the step s gives the two finitized characters; so the collapse of the rule to the characters of M(k+1, 2k+1) is a theorem for every k and every component; the path sums and the contraction are those of Foda and Welsh, found again here from the rule, and the cut and the collapse were not found in the literature)

Session of 6 Dec 2026 (Claude Fable 5.2 with Mario Klingemann, who asked for a proof of Observation M29). After `addendum-v145.md`.

**Independent check** (Claude Opus, 6 Dec 2026, `psi_star/v146/check_v146.py`, own code from the text and from v101 §1, v143; nothing from `paths.py`; 20 seconds). Lemma P120 by enumerating the paths, against X from its defining sum, k ≤ 8, L ≤ 12 (1328 cases; the tail D instead of U fails). Lemma P121 for all words of length C ≤ 6 and R ≤ 8 blocks (504 cases of the stated parity; for the other parity, which the lemma does not cover, the sum is Q^{(W+C)/2}[C + d; C] with d = (R − 2 − E)/2, also 504 cases). Theorem 143 (a) for F₁ and F₃, k = 2 … 7, N ≤ 16 (13 for k = 6, 7), with e₀, e₀′ taken as in v101, not from Theorem 141: 4564 cases, 1060 of them nonzero (n(g) = m + 1 in place of m fails). Theorem 143 (b), that is Observation M29 (a), (b), at k = 9 and 10, beyond the range of v143 and of its check, for s ≤ 5, κ ≤ 6: 1362 cases. The proofs of §1–§3 and of Corollary 23 (b) were read: the recurrence in Lemma P120, the parity argument in Lemma P121, the comparison of heights in Lemma P122 and the induction (P_i) for both b; no gap found. Lemma P122 itself is tested only through Theorem 143 (a).

**Stress test (round 20)** (Gemini Neon (high), 10 Dec 2026; report `docs/psi-star-stress-test-v20_neon.md`, script `psi_star/v158/stress_v20_neon.py`): **nothing violated; no gap in the proofs read** (all 5 results read line by line and tested independently, closing the direct `Lemma P122` gap). `Lemma P120` (`1,075` path sums `k = 1..8`, forms `(F)` and `(B)`, plus wrong-tail control); `Lemma P121` (`504` exact cutting identities `C ≤ 6, R ≤ 8`); **`Lemma P122` verified directly as a bijection with exact weight relation on `2,599` paths (`w ≤ 5, L ≤ 11`)**; `Theorem 143` ((a) `685` path-vs-tuple cases `k = 2..7`; (b) `M29` at `k = 9, 10`: `1,254` cases); `Corollary 23` (a)–(c) (`k = 2..7`, exact rank `⌈k/2⌉, ⌊k/2⌋`).

Labels: **proved** (a complete argument is written here), **proved, given …**, **classical**, **literature (read by the second instance)**, **interpretation**.

Notation of `docs/blr-components-theorems-v1.md` §0.2 and of v101, v143, v144, v145: k ≥ 2, 1 ≤ ℓ ≤ k, χ_i = [ℓ > i]; the rules R_{k,ℓ}, R^{(3)}_{k,ℓ} of v101 with 0 ≤ n₁ ≤ … ≤ n_{k−1} = m and c_i = Σ_{r≤i} (2n_r + χ_r − b), where b = 0 for F₁ and b = 1 for F₃ (tuples with some c_i < 0 do not occur), c = c_{k−1}; T_ℓ[s, κ] and T³_ℓ[s, κ] the terms with j = s and coefficient u_{−κ} (κ = c − s for F₁, κ = c − s + 1 for F₃); X_L(r, s) = X^{(k)}_L(r, s), X̃ the same at 1/Q; C_{ℓ,ρ}, 𝔐_ρ, 𝔐³_ρ, 𝔑_{r,ρ}, 𝔐_ρ[w], 𝔐³_ρ[w] of v143, v144. [A; B] is the Gaussian binomial coefficient in Q, zero unless 0 ≤ B ≤ A.

Words and paths. A word is a finite sequence g = g₁g₂…g_C of steps D (down, −1) and U (up, +1); C = |g| is its length. Its walk from a has the heights h₀ = a and h_v = a + g₁ + … + g_v; the vertices are v = 0, …, C. The word is a path in the strip [1, w] from a to b if all h_v are in [1, w] and h_C = b. For 0 ≤ v ≤ C − 1 the vertex v is a turning vertex if v = 0 and g₁ = U, or v ≥ 1 and g_v ≠ g_{v+1}; otherwise it is straight. (The vertex 0 is judged as if a down-step came before the word; the last vertex is not judged.) ε_v(g) = 1 or 0 accordingly, E(g) = Σ_v ε_v(g) is the number of turning vertices, W(g) = Σ_v v·ε_v(g) the sum of their positions, n(g) the number of maximal runs of up-steps. Every word has a unique canonical form g = D^{ρ₁}U^{ρ₂}D^{ρ₃}⋯ with R factors, ρ₁ ≥ 0 and ρ_j ≥ 1 for j ≥ 2; then the turning vertices are ρ₁ + … + ρ_j for j = 1, …, R − 1, so E(g) = R − 1, and n(g) = ⌊R/2⌋. (The empty word has R = 1, ρ₁ = 0.)

---

## 0. Summary

1. **Theorem 143 (proved; part (a) is in the literature in other coordinates, Foda and Welsh 1998; part (b) was not found there; §3).** For every k ≥ 2 and 1 ≤ ℓ ≤ k:
   - (a) *The multiple sums are path sums.* Let Φ(m, N) be the sum of Q^{e₀}·Π_{i≤k−2} [n_{i+1} − n_i + c_i; c_i] over the tuples of the rule for F₁(k, ℓ) with n_{k−1} = m and c = N, and Φ³(m, N) the same for F₃(k, ℓ). Then

         Φ(m, N) = Q^{−(N−ℓ+1)/4}·Σ_g Q^{W(g)/2},   Φ³(m, N) = Q^{(N−k+ℓ)/4}·Σ_g Q^{W(g)/2},

     the first sum over the paths g of N steps in the strip [1, k] from ℓ to 1 with n(g) = m, the second over those from ℓ to k.
   - (b) *Observation M29 of v143 holds*, both parts, for all s and κ.
2. **How.** Three lemmas, all three known (item 4). Lemma P120 (§1): the paths in [1, k] from ρ to r, with one more up-step imagined at the end and with the positions of the straight vertices as weight, have the generating function Q^{(r−ρ)(r−ρ+1)/4}·X_L(r, ρ). Lemma P121 (§2): the ways to cut a word into R alternating blocks, some of them empty, are counted by a Gaussian binomial coefficient. Lemma P122 (§2): shortening every run of a path in [1, w+1] by one step gives a path in [1, w], and this is a bijection onto the pairs (path, cutting). One index n_i of the rule is one such contraction; the factor [n_{i+1} − n_i + c_i; c_i] counts the cuttings. Cutting the path of (a) at the vertex s turns Q^{−ms} into the weights of Lemma P120 at Q before the cut and at 1/Q after it, and ρ is the height at the cut.
3. **Corollary 23 (proved, given the Durfee rectangle identity, classical; §4).** For every k ≥ 2 and every component: R_{k,ℓ} = Σ_ρ C_{ℓ,ρ}·𝔐_ρ, R^{(3)}_{k,ℓ} = −Q^{1/2}·Σ_ρ C_{ℓ,ρ}·𝔐³_ρ, rule(B_α) = Σ_ρ C_{ℓ,ρ}·𝔐_ρ[ψ_r], rule(A_α) = −Q^{1/2}·Σ_ρ C_{ℓ,ρ}·𝔐³_ρ[φ_α]: Corollary 20 of v143 and Corollary 21 of v144 without a condition. det C ≠ 0, and the coefficients of the lattice values in R_{k,1}, …, R_{k,k} span a space of dimension exactly ⌈k/2⌉ on even κ and ⌊k/2⌋ on odd κ: part (d) of Observation M26 of v125 for every k. Observation M15 for the series A_α, B_α is, for every k, a statement about the single sums over the lattice values alone.
4. **Known and new (§6 Remark 2).** Lemma P120 is classical (Andrews, Baxter and Forrester). Lemmas P121, P122 and Theorem 143 (a) are the path transform of Foda and Welsh (arXiv:math/9811156) and its generating function, found here independently from the rule and proved in its coordinates. What the four papers read do not contain is the connection with the rule, the cut at the step s, and with it Theorem 143 (b) and Corollary 23. *Pointer (Claude Opus 5.5, 23 Dec 2026):* the cut is in the literature: shifting a path, cutting it at 0 and reading the left piece at 1/q is the method of Berkovich and Paule (arXiv:math/0102073, math/0104053, 2001), and v271 §3c derives Theorem 143 (b) from it with the formula of Andrews, Baxter and Forrester (checked, `psi_star/v271/check_v271_opus.py`). Theorem 143 (b) is therefore not to be called new; what remains ours is the connection with the rule.
5. **Not touched.** The sums over the lattice values, that is Observation M30 and the conjecture itself.

---

## 1. Paths with a tail

**Lemma P120 (proved; classical: the finitized formula of Andrews, Baxter and Forrester for regime III).** Let k ≥ 1, 1 ≤ r ≤ k, 1 ≤ ρ ≤ k and L ≥ 0 with L ≡ r − ρ mod 2. For a word g of length L put g_{L+1} = U (the tail) and let S(g) be the sum of the u in [1, L] with g_u = g_{u+1}. Then

    Y_L(r, ρ) := Σ_g Q^{S(g)/2} = Q^{(r−ρ)(r−ρ+1)/4}·X_L(r, ρ),

the sum over the paths g of L steps in [1, k] from ρ to r.

**Proof.** Put Y_L(0, ρ) = 0. Y₀(r, ρ) = δ_{rρ}. Let L ≥ 1 and g a path from ρ to r. If g_L = U, the vertex L is straight, with weight L/2, the path g₁…g_{L−1} goes from ρ to r − 1, and its last vertex is judged with the next step g_L = U, which is its tail: these g contribute Q^{L/2}·Y_{L−1}(r − 1, ρ) (nothing if r = 1). If g_L = D, the vertex L is not straight, and g₁…g_{L−1} goes from ρ to r + 1 with a down-step as tail. Exchanging U and D in a word maps the paths from ρ to r + 1 to the paths from k + 1 − ρ to k − r, keeps the strip, and keeps which vertices are straight; the tail becomes an up-step. So these g contribute Y_{L−1}(k − r, k + 1 − ρ) (nothing if r = k). Hence

    Y_L(r, ρ) = Y_{L−1}(k − r, k + 1 − ρ) + Q^{L/2}·Y_{L−1}(r − 1, ρ)   (1 ≤ r ≤ k).

By Lemma P116 (a), (b), (c) of v143, X_L(r, ρ) = X_{L−1}(k − r, k + 1 − ρ) + Q^{(L−r+ρ)/2}·X_{L−1}(r − 1, ρ), X_L(0, ρ) = 0 and X₀(r, ρ) = δ_{rρ}. With e(r, ρ) = (r − ρ)(r − ρ + 1)/4: e(k − r, k + 1 − ρ) = (ρ − r − 1)(ρ − r)/4 = e(r, ρ), and e(r, ρ) − e(r − 1, ρ) = (r − ρ)/2, so L/2 + e(r − 1, ρ) = e(r, ρ) + (L − r + ρ)/2. So Q^{e(r,ρ)}X_L(r, ρ) satisfies the recurrence and the initial values of Y_L(r, ρ), for 0 ≤ r ≤ k. ∎

Three forms in which the lemma is used. Let g be a path of L steps in [1, k].

- (F) From ℓ to ρ, weight Σ over the straight vertices v in [0, L − 1] of (L − v)/2: the sum is Y_L(ℓ, ρ). (Reverse the word, in order and in direction: it becomes a path from ρ to ℓ, the vertex v becomes L − v, the inner vertices keep their kind, and the vertex 0, straight if g₁ = D, becomes the vertex L, straight for the tail U.)
- (B) From ρ to 1, weight −Σ over the straight vertices u in [1, L − 1] of u/2: the sum is Y_L(1, ρ) at 1/Q, that is Q^{−(ρ−1)(ρ−2)/4}·X̃_L(1, ρ). (The path arrives at 1 by a down-step, so the vertex L is not straight for the tail U.)
- (B′) From ρ to k, the same weight: exchanging U and D gives the paths from k + 1 − ρ to 1, so the sum is Q^{−(ρ−k)(ρ−k+1)/4}·X̃_L(1, k + 1 − ρ).

## 2. Cuttings and the contraction

A *cutting* of a word h of length C into R blocks is an r in ℕ^R with h = D^{r₁}U^{r₂}D^{r₃}⋯ (R alternating factors, the first a power of D, any of them possibly empty). Its cuts are t_j = r₁ + … + r_j, j = 1, …, R − 1.

**Lemma P121 (proved; in the literature: Foda and Welsh 1998, Lemma 3.6; the classical input is the generating function of the partitions in a box).** Let h be a word of length C ≥ 1 and R ≥ 1 with R − 1 ≡ E(h) mod 2. For a cutting r of h into R blocks let m_v be the number of cuts equal to v (0 ≤ v ≤ C). Then m_v = ε_v(h) + 2d_v for v < C and m_C = 2d_C with d in ℕ^{C+1}; r ↦ d is a bijection from the cuttings onto the d with d₀ + … + d_C = (R − 1 − E(h))/2; and Σ_j t_j = W(h) + 2·Σ_v v·d_v. Hence

    Σ_r Q^{(t₁+…+t_{R−1})/2} = Q^{W(h)/2}·[C + 𝔡; C],   𝔡 = (R − 1 − E(h))/2

(zero if 𝔡 < 0). The empty word has exactly one cutting into R blocks, for every R, and all its cuts are 0.

**Proof.** A cutting is determined by its cuts 0 ≤ t₁ ≤ … ≤ t_{R−1} ≤ C, that is by the numbers m_v ≥ 0 with Σ_v m_v = R − 1. Put M_v = m₀ + … + m_v. The step i (1 ≤ i ≤ C) lies in the block with the number 1 + M_{i−1}, and a sequence of cuts is a cutting of h exactly if every step lies in a block of its own letter: h_i = U ⟺ M_{i−1} is odd. For i = 1 this is m₀ ≡ ε₀(h) mod 2; given it for i − 1, it holds for i exactly if m_{i−1} ≡ [h_i ≠ h_{i−1}] = ε_{i−1}(h). So the cuttings are the m with m_v ≡ ε_v(h) for v < C, and then m_C = R − 1 − Σ_{v<C} m_v ≡ R − 1 − E(h) ≡ 0. Σ_j t_j = Σ_v v·m_v. Finally Σ Q^{Σ_v v·d_v} over the d in ℕ^{C+1} with Σ d_v = 𝔡 is the generating function of the partitions with at most 𝔡 parts, each at most C. ∎

**Lemma P122 (the contraction; proved; in the literature: the ℬ-transform of Foda and Welsh 1998, read backwards).** Let w ≥ 1, σ ∈ {0, 1}, 1 ≤ a ≤ w, and a = w if σ = 1. Let R ≥ 1 be odd and (β, β′) = (1, 1), or R even and (β, β′) = (w + 1, w). Let 𝒢 be the set of the paths g in [1, w+1] from a + σ to β whose canonical form D^{ρ₁}U^{ρ₂}⋯ has exactly R factors. For g in 𝒢 put r(g) = (ρ₁ − σ, ρ₂ − 1, …, ρ_R − 1) and h(g) = D^{r₁}U^{r₂}D^{r₃}⋯. Then:

- (i) r(g) is in ℕ^R, and h(g) is a path in [1, w] from a to β′ of length |g| − σ − (R − 1);
- (ii) g ↦ (h(g), r(g)) is a bijection from 𝒢 onto the pairs (h, r) of a path h in [1, w] from a to β′ and a cutting r of h into R blocks;
- (iii) W(g) = t₁ + … + t_{R−1} + (R − 1)σ + (R − 1)(R − 2)/2, with the cuts t_j of r(g).

**Proof.** If σ = 1, g starts at the top w + 1 of its strip and is not empty (it ends at 1, or R ≥ 2), so g₁ = D and ρ₁ ≥ 1. So r(g) ∈ ℕ^R. Let P_j be the height of g after its first j factors and P′_j the height of the walk of h(g) from a after the first j blocks of r(g). P₀ = P′₀ + σ, P₁ = a + σ − ρ₁ = P′₁, and for j ≥ 2 the j-th factor changes the height by (−1)ʲρ_j = (−1)ʲ(r_j + 1), so

    P_j = P′_j + [j even]   (1 ≤ j ≤ R).

Inside a factor the heights are monotone, down in the odd factors and up in the even ones. So g stays in [1, w+1] exactly if P₀ ≤ w + 1, P_j ≥ 1 for the odd j and P_j ≤ w + 1 for the even j; and h(g) stays in [1, w] exactly if a ≤ w, P′_j ≥ 1 for the odd j and P′_j ≤ w for the even j. Given 1 ≤ a ≤ w these are the same conditions. The ends: P_R = P′_R for odd R and P_R = P′_R + 1 for even R. The lengths: Σρ_j = Σr_j + σ + R − 1. This is (i). Conversely, for a pair (h, r) the word D^{r₁+σ}U^{r₂+1}D^{r₃+1}⋯ is in canonical form with exactly R factors, and by the same comparison it is a path in [1, w+1] from a + σ to β; the two maps are inverse to each other. This is (ii). The turning vertices of g are ρ₁ + … + ρ_j = t_j + σ + (j − 1) for j = 1, …, R − 1, which gives (iii). ∎

*The picture.* In a strip of w + 1 heights every run of a path has at least one step. Taking one step from every run (and none from the first run if σ = 0) lowers every peak by one and keeps every valley: the result fits in a strip of w heights, and runs of one step disappear. The cutting records where they were; by Lemma P121 they come in pairs, d_v pairs at the vertex v.

## 3. The theorem

By Theorem 141 (a) of v145, e₀ = e₀′ = Σ_{i≤k−1} (n_i² − n_i + χ_in_i). For b ∈ {0, 1}, 0 ≤ i ≤ k − 1 and integers n, C put

    Φ_i(n, C) = Σ Q^{Σ_{r≤i} (n_r² − n_r + χ_rn_r)}·Π_{r≤i−1} [n_{r+1} − n_r + c_r; c_r],

the sum over 0 ≤ n₁ ≤ … ≤ n_i = n with c_i = C and c_r ≥ 0 for all r ≤ i (the dependence on b, through the c_r, is not written); Φ₀(n, C) = δ_{n,0}δ_{C,0}. Then Φ(m, N) and Φ³(m, N) of §0 are Φ_{k−1}(m, N) for b = 0 and b = 1, and from the definition, since c_{i+1} = c_i + 2n_{i+1} + χ_{i+1} − b,

    (R)   Φ_{i+1}(n′, C′) = Q^{n′²−n′+χ_{i+1}n′}·Σ_{n≤n′} [n′ − n + C; C]·Φ_i(n, C),   C = C′ − 2n′ − χ_{i+1} + b

(no terms if C < 0). From the rule, with [c; s]/(Q)_c = 1/((Q)_s(Q)_{c−s}):

    (T)   (−1)ˢ(Q)_s(Q)_κ·T_ℓ[s, κ] = Q^{s(s+1)/2}·Σ_m Q^{−ms}·Φ(m, s + κ),
          (−1)^{s+1}(Q)_s(Q)_{κ−1}·T³_ℓ[s, κ] = Q^{s(s+1)/2−κ}·Σ_m Q^{−ms}·Φ³(m, s + κ − 1).

**Theorem 143 (proved; part (a) is in the literature in other coordinates, Foda and Welsh 1998; part (b) was not found there).** Let k ≥ 2 and 1 ≤ ℓ ≤ k.

- (a) For all m ≥ 0 and N ≥ 0:

      Φ(m, N) = Q^{−(N−ℓ+1)/4}·Σ_g Q^{W(g)/2}   over the paths g of N steps in [1, k] from ℓ to 1 with n(g) = m,
      Φ³(m, N) = Q^{(N−k+ℓ)/4}·Σ_g Q^{W(g)/2}   over the paths g of N steps in [1, k] from ℓ to k with n(g) = m.

- (b) For all s ≥ 0, κ ≥ 0:

      (−1)ˢ(Q)_s(Q)_κ·T_ℓ[s, κ] = Σ_ρ Q^{(s²+κ²−2κ+(ℓ−1)(ℓ+3−2ρ))/4}·X_s(ℓ, ρ)·X̃_κ(1, ρ),

  and for all s ≥ 0, κ ≥ 1:

      (−1)^{s+1}(Q)_s(Q)_{κ−1}·T³_ℓ[s, κ] = Σ_ρ Q^{(s²+κ²−6κ+ℓ²+2ℓ−2ℓρ+2(k−1)ρ−k²+1)/4}·X_s(ℓ, ρ)·X̃_{κ−1}(1, k + 1 − ρ),

  the sums over the ρ in [1, k] of the right parity (ρ ≡ κ + 1, and ρ ≡ κ + k − 1). This is Observation M29 (a), (b) of v143.

**Proof of (a).** Put a_i = min(i + 1, ℓ), μ_i = χ₁ + … + χ_i = a_i − 1 and ν_i = i − μ_i. Claim, for 0 ≤ i ≤ k − 1:

    (P_i)   b = 0:  Φ_i(n, C) = Q^{−(C−μ_i)/4}·Σ_h Q^{W(h)/2}   over the paths h of C steps in [1, i+1] from a_i to 1 with n(h) = n;
            b = 1:  Φ_i(n, C) = Q^{(C−ν_i)/4}·Σ_h Q^{W(h)/2}    over the paths h of C steps in [1, i+1] from a_i to i + 1 with n(h) = n.

For i = k − 1 this is (a), since a_{k−1} = ℓ, μ_{k−1} = ℓ − 1 and ν_{k−1} = k − ℓ. For i = 0 the strip is [1, 1], a₀ = 1, and the only path is the empty one, with n = 0 and W = 0: both sides are δ_{n,0}δ_{C,0}.

Step from i to i + 1. Apply Lemma P122 with w = i + 1, σ = χ_{i+1} and a = a_i; then a_i ≤ w, and if σ = 1 then ℓ > i + 1, so a_i = i + 1 = w; and a_i + σ = a_{i+1}.

*b = 0.* Let n′ ≥ 0 and C′ ≥ 0. A path g in [1, i+2] from a_{i+1} to 1 is empty or ends with D, so its canonical form has an odd number R = 2n(g) + 1 of factors. By Lemma P122 with R = 2n′ + 1, the paths g of C′ steps with n(g) = n′ correspond to the pairs (h, r): h a path in [1, i+1] from a_i to 1 of C = C′ − χ_{i+1} − 2n′ steps (so there is no such g if C < 0), r a cutting of h into 2n′ + 1 blocks; and W(g) = Σ_j t_j + 2n′χ_{i+1} + n′(2n′ − 1). Such an h is empty or ends with D, so E(h) = 2n(h), and by Lemma P121 (for C = 0 directly)

    Σ_g Q^{W(g)/2} = Q^{n′χ_{i+1}+n′²−n′/2}·Σ_h Q^{W(h)/2}·[C + n′ − n(h); C].

By (P_i) and (R), Φ_{i+1}(n′, C′) = Q^{n′²−n′+χ_{i+1}n′−(C−μ_i)/4}·Σ_h Q^{W(h)/2}[n′ − n(h) + C; C] = Q^{−n′/2−(C−μ_i)/4}·Σ_g Q^{W(g)/2}, and C′ − μ_{i+1} = C − μ_i + 2n′. This is (P_{i+1}).

*b = 1.* A non-empty path in [1, i+2] from a_{i+1} to i + 2 ends with U, so its canonical form has R = 2n(g) factors and n(g) ≥ 1. First n′ = 0: the only path with n(g) = 0 is the empty one, which exists exactly if C′ = 0 and a_{i+1} = i + 2, that is χ_{i+1} = 1; then ν_{i+1} = 0. In (R) only n = 0 occurs, and by (P_i) Φ_i(0, C) is 1 if C = 0 and a_i = i + 1 and is 0 otherwise; C = C′ − χ_{i+1} + 1 = 0 means C′ = 0 and χ_{i+1} = 1, and then a_i = i + 1 and ν_i = 0. So both sides of (P_{i+1}) are 1 in this case and 0 otherwise. Now n′ ≥ 1. By Lemma P122 with R = 2n′ the paths g of C′ steps with n(g) = n′ correspond to the pairs (h, r): h a path in [1, i+1] from a_i to i + 1 of C = C′ − χ_{i+1} − (2n′ − 1) steps, which is the C of (R) for b = 1, and r a cutting of h into 2n′ blocks; W(g) = Σ_j t_j + (2n′ − 1)χ_{i+1} + (2n′ − 1)(n′ − 1). If C ≥ 1, h ends with U and E(h) = 2n(h) − 1, so 𝔡 = n′ − n(h) in Lemma P121; if C = 0 there is one cutting and n(h) = 0. In both cases

    Σ_g Q^{W(g)/2} = Q^{(2n′−1)χ_{i+1}/2+(2n′−1)(n′−1)/2}·Σ_h Q^{W(h)/2}·[C + n′ − n(h); C].

With (P_i) and (R): Φ_{i+1}(n′, C′) = Q^{n′²−n′+χ_{i+1}n′+(C−ν_i)/4}·Σ_h Q^{W(h)/2}[n′ − n(h) + C; C], and (2n′ − 1)χ_{i+1}/2 + (2n′ − 1)(n′ − 1)/2 = n′² − n′ + χ_{i+1}n′ − n′/2 + (1 − χ_{i+1})/2, while C′ − ν_{i+1} = C − ν_i + 2n′ − 2(1 − χ_{i+1}). So Φ_{i+1}(n′, C′) = Q^{(C′−ν_{i+1})/4}·Σ_g Q^{W(g)/2}. ∎

**Proof of (b).** *F₁.* Let N = s + κ. By (T) and (a),

    (−1)ˢ(Q)_s(Q)_κ·T_ℓ[s, κ] = Q^{s(s+1)/2−(N−ℓ+1)/4}·Σ_g Q^{W(g)/2−s·n(g)},

over all paths g of N steps in [1, k] from ℓ to 1. Such a g has E(g) = 2n(g) turning vertices among 0, …, N − 1, so

    W(g)/2 − s·n(g) = ½·Σ_{v turning} (v − s) = ½·Σ_{v=0}^{N−1} (v − s) + ½·Σ_{v straight} (s − v) = N(N − 1)/4 − Ns/2 + ½·Σ_{v straight} (s − v).

With N = s + κ: s(s + 1)/2 + N(N − 1)/4 − Ns/2 − (N − ℓ + 1)/4 = (s² + κ² − 2κ + ℓ − 1)/4. Cut g at the vertex s: g = g′g″ with g′ a path of s steps from ℓ to ρ and g″ a path of κ steps from ρ to 1, ρ the height at the vertex s; every such pair occurs once. The straight vertices v < s are those of g′ (the vertex 0 judged as in the definition); the vertex s has weight 0; the straight vertices v with s < v < N are the straight vertices u = v − s in [1, κ − 1] of g″. So by the forms (F) and (B) of Lemma P120

    Σ_g Q^{½·Σ_{v straight} (s−v)} = Σ_ρ Y_s(ℓ, ρ)·Q^{−(ρ−1)(ρ−2)/4}X̃_κ(1, ρ) = Σ_ρ Q^{(ℓ−ρ)(ℓ−ρ+1)/4−(ρ−1)(ρ−2)/4}·X_s(ℓ, ρ)·X̃_κ(1, ρ),

and (ℓ − ρ)(ℓ − ρ + 1) − (ρ − 1)(ρ − 2) = (ℓ − 1)(ℓ + 2 − 2ρ). Together with the factor in front the exponent is (s² + κ² − 2κ + (ℓ − 1)(ℓ + 3 − 2ρ))/4.

*F₃.* Let κ ≥ 1 and N = s + κ − 1. By (T) and (a), (−1)^{s+1}(Q)_s(Q)_{κ−1}·T³_ℓ[s, κ] = Q^{s(s+1)/2−κ+(N−k+ℓ)/4}·Σ_g Q^{W(g)/2−s·n(g)} over the paths g of N steps from ℓ to k. A non-empty g has E(g) = 2n(g) − 1, so W(g)/2 − s·n(g) = ½Σ_{v turning} (v − s) − s/2 = N(N − 1)/4 − Ns/2 − s/2 + ½Σ_{v straight} (s − v); for the empty g (N = 0, s = 0) both sides are 0. With N = s + κ − 1 the constant is s(s + 1)/2 − κ + N/4 + N(N − 1)/4 − Ns/2 − s/2 − (k − ℓ)/4 = (s² + κ² − 6κ + 1 − k + ℓ)/4. Cutting at the vertex s as before, with the forms (F) and (B′) for g″ of κ − 1 steps from ρ to k:

    Σ_g Q^{½·Σ_{v straight} (s−v)} = Σ_ρ Q^{(ℓ−ρ)(ℓ−ρ+1)/4−(ρ−k)(ρ−k+1)/4}·X_s(ℓ, ρ)·X̃_{κ−1}(1, k + 1 − ρ),

and (ℓ − ρ)(ℓ − ρ + 1) − (ρ − k)(ρ − k + 1) = ℓ² − 2ℓρ + ℓ + 2(k − 1)ρ − k² + k. The total exponent is (s² + κ² − 6κ + ℓ² + 2ℓ − 2ℓρ + 2(k − 1)ρ − k² + 1)/4. ∎

## 4. The collapse for every k

**Corollary 23 (proved, given the Durfee rectangle identity, classical, which is behind Lemma P117 of v143).** Let k ≥ 2.

- (a) For 1 ≤ ℓ ≤ k: R_{k,ℓ} = Σ_ρ C_{ℓ,ρ}·𝔐_ρ and R^{(3)}_{k,ℓ} = −Q^{1/2}·Σ_ρ C_{ℓ,ρ}·𝔐³_ρ. For every component (α, β), with r = (2k + 3 − α)/2 and β = 2k + 1 − 2ℓ: rule(B_α) = Σ_ρ C_{ℓ,ρ}·𝔐_ρ[ψ_r] and rule(A_α) = −Q^{1/2}·Σ_ρ C_{ℓ,ρ}·𝔐³_ρ[φ_α]; and rule(B_{2k+1}) = Σ_ρ C_{ℓ,ρ}𝔑_{1,ρ}, rule(A₃) = −Q^{(1−k)/2}·Σ_ρ C_{ℓ,ρ}𝔑_{k,ρ}, rule(A₁) = −Q^{−k/2}·Σ_ρ C_{ℓ,ρ}𝔑_{k+1,ρ}.
- (b) det C = Q^{k(k−1)/4}·(1 + O(Q^{1/2})) ≠ 0. For even κ and for odd κ separately, the k sequences κ ↦ (coefficient of u_{−κ} in R_{k,ℓ}), ℓ = 1, …, k, span over ℚ((Q^{1/2})) a space of dimension exactly ⌈k/2⌉ and ⌊k/2⌋. The same holds for R^{(3)}_{k,ℓ}, with ⌈k/2⌉ if κ + k is even and ⌊k/2⌋ if it is odd.
- (c) For every k, Observation M15 of v105 for a series A_α or B_α is the identity between Σ_ρ C_{ℓ,ρ}·𝔐³_ρ[φ_α] or Σ_ρ C_{ℓ,ρ}·𝔐_ρ[ψ_r] and the cone sum with its Laurent polynomial (Observation M30 (b) of v144); for F₁, A₃, F₃ it is Observation M30 (a) for the rows r = 1, k, k + 1. With (b): Observation M11 for F₁(k, ℓ), 1 ≤ ℓ ≤ k, is equivalent to the k identities 𝔐_ρ = −Σ_ℓ (C⁻¹)_{ρ,ℓ}·𝒩⁻_{(2k+1, 2k+1−2ℓ)}, and likewise for F₃.

**Proof.** (a) is Theorem 141 (c) of v145 with Theorem 143 (b), and Lemma P118 of v144 for the three rows. (b) N^{(k)}(ρ, 2ℓ) = 1 + O(Q) for 1 ≤ ρ, ℓ ≤ k: in Σ_n [Q^{n(pp′n+p′ρ−pσ)} − Q^{(pn+ρ)(p′n+σ)}] with p = k + 1, p′ = 2k + 1, σ = 2ℓ the first exponent is positive for n ≠ 0 because |p′ρ − pσ| < pp′, and the second is positive for all n because 0 < ρ < p and 0 < σ < p′. So C_{ℓ,ρ} = ±Q^{((ℓ−ρ)²+ℓ−1)/2}(1 + O(Q)), and in the expansion of det C the permutation π contributes a term of order Σ_ℓ ((ℓ − π(ℓ))² + ℓ − 1)/2, which is smallest, and equal to k(k − 1)/4, for the identity alone. The coefficient of u_{−κ} in R_{k,ℓ} is Σ_ρ C_{ℓ,ρ}·w_ρ(κ) with w_ρ(κ) = Q^{(κ²−2κ−(ρ−1)²)/4}X̃_κ(1, ρ)/(Q)_κ for ρ ≡ κ + 1 and 0 otherwise. By the form (B) of Lemma P120, X̃_κ(1, ρ) is a monomial times a sum over the paths of κ steps from ρ to 1; there is none for κ < ρ − 1 and exactly one for κ = ρ − 1. So the sequences w_ρ with ρ of one parity are linearly independent, and the span of the k sequences has the rank of the columns of C with these ρ, which is their number since det C ≠ 0: ⌈k/2⌉ odd ρ (even κ) and ⌊k/2⌋ even ρ. For F₃ the same with X̃_{κ−1}(1, k + 1 − ρ) and ρ ≡ κ + k − 1, which is zero for κ − 1 < k − ρ and not zero for κ − 1 = k − ρ. (c) By (a) the rules are the collapsed sums; the rest is Corollary 21 (b) of v144 and the invertibility of C. ∎

*Remark.* By the Macdonald identity of type C_k, det C = Q^{k(k−1)/4} exactly (v142 §4, v143 §4); (b) does not need it.

## 5. Numerics

`psi_star/v146/paths.py`; exact arithmetic with Laurent polynomials in Q^{1/4}. The paths are enumerated one by one.

| Group | What | Range |
| --- | --- | --- |
| 1 | Lemma P120: the path sums with a tail against Q^{(r−ρ)(r−ρ+1)/4}X_L(r, ρ) from the definition of X | k ≤ 9, L ≤ 12: 1848 cases |
| 2 | Lemma P121: all cuttings of all words, by the sum of the cuts (also for the other parity of R) | C ≤ 5, R ≤ 7: 441 cases |
| 3 | Lemma P122: the contraction of every path: lands in the right set, injective, onto (by counting), the formula for W | w ≤ 5, length ≤ 11: 3823 paths |
| 4 | Theorem 143 (a): Φ(m, N) and Φ³(m, N) from the tuples, with e₀ and e₀′ as in v101, against the path sums | k ≤ 8, N ≤ 20: 1470 cases (N ≤ 24: 1750) |
| 5 | Theorem 143 (b): Observation M29 (a), (b) from the tuples | k ≤ 8, s + κ ≤ 21: 16170 cases (≤ 25: 22750) |

## 6. Remarks

1. **How it was found.** For fixed N = s + κ the left side of M29 is Q^{s(s+1)/2} times a polynomial in Q^{−s} whose coefficients Φ(m, N) do not depend on s. The right side, read as a sum over paths from ℓ to 1 that pass the height ρ at the step s (Lemma P120 at Q and at 1/Q), has the weight ½Σ (s − v) over the straight vertices, which is linear in s with slope half the number of straight vertices. So m had to count the turning vertices and Φ(m, N) had to be a sum over paths with the positions of the turning vertices as weight. The recursion (R) then says how such paths in a strip of i + 2 heights come from those in a strip of i + 1 heights, with the number of straight vertices of the larger path as the length of the smaller one, and the count [n′ − n + C; C] at Q = 1 is the number of ways to insert n′ − n pairs of runs of one step at C + 1 places.
2. **What is in the literature, and what was not found there.** The four nearest papers were read in full by the second instance (Claude Opus, 6 Dec 2026, from PDFs uploaded by Mario Klingemann): O. Foda, T. A. Welsh, *Melzer's identities revisited*, arXiv:math/9811156; O. Foda, K. S. M. Lee, Y. Pugai, T. A. Welsh, *Path generating transforms*, arXiv:math/9810043; A. K. Agarwal, D. M. Bressoud, Pacific J. Math. 136 (1989) 209–228; O. Foda, K. S. M. Lee, T. A. Welsh, *A Burge tree of Virasoro-type polynomial identities*, arXiv:q-alg/9710025. I read the definitions and the statements of the first one in a summary through the fetch tool (the striking sequence with e, f, m^{(e,f)} = L − l + 2, Definition 2.6, the restricted generating function, (3), (4), Lemmas 2.4, 3.6, 3.7, Theorem 4.1), compared them with the definitions coded in `compare_fw.py`, which agree, and reran that script.
   - **Classical:** Lemma P120. It is the finitized formula of Andrews, Baxter and Forrester for regime III, in the form quoted by Foda and Welsh.
   - **In Foda and Welsh (1998), in other coordinates:** Lemmas P121 and P122 (their ℬ-transform with the insertion and the moving of particles, read backwards; the count of the moves by partitions in a box is their Lemma 3.6) and Theorem 143 (a) (their restricted generating function of the paths, graded by the number of non-scoring vertices). The recursion (R) of §3 has the Gaussian binomial of their Lemma 3.7, [(L′ + m)/2; m′] with L′ = C′, m′ = C and m = C − 2n − χ_{i+1} + b; the powers of q in front were not compared. Their Theorem 4.1 is a multiple sum of the same shape as that of the rule.
   - **Not found in these papers:** that the multiple sums of the rule of v101 for the forms of Bringmann, Lovejoy and Rolen are these path sums; the cut of the path at the step s, which turns the factor Q^{−ms} into a character at Q times a character at 1/Q; so Theorem 143 (b) (Observation M29) and Corollary 23. According to the summary I read, the first paper has no identity with a product of a polynomial in q and one in 1/q. No wider search was made, and whether the rule has been written as a path sum elsewhere was not searched.
   - **How this addendum stands to them.** The path sums and the contraction were found here from the rule (Remark 1), with only search snippets of the two papers of Foda and Welsh at hand; the proofs of §1 to §3 are complete and do not use the papers. They are a second derivation of known results, in the coordinates of the rule.

   *The comparison in detail, by the second instance (Claude Opus, 6 Dec 2026; comparison script `psi_star/v146/compare_fw.py`; its text, unchanged).* (i) **Theorem 143 (a) is in Foda–Welsh**, *Melzer's identities revisited*, arXiv:math/9811156, in other words. Their paths are those in [1, p′ − 1] with steps ±1 (p′ = k + 1 here), their weight (Definition 2.6, equal to the scoring-vertex weight (9) by Lemma 2.7) is ½ the sum of the positions of the turning vertices up to the normalisation of their Lemma 2.3, which is the prefactor Q^{∓(N ∓ …)/4} of Theorem 143, and their restricted generating function χ^{1,p′}_{a,b,e,f}(L, m) grades by m = m^{(e,f)}, the number of non-scoring vertices. **Verified:** Φ(m, N) = χ^{1,k+1}_{ℓ,1,0,1}(N, N − 2m + 1) and Φ³(m, N) = χ^{1,k+1}_{ℓ,k,0,1}(N, N − 2m + 1), k ≤ 6, N ≤ 12 (264 and 146 cases), with their definitions taken as printed. Their ℬ-transform with insertion and moving of particles (§3.1–3.4; Lemma 3.7 is the one-step recursion) is the contraction of Lemma P122 read backwards, with Lemma P121 as the count of the particle moves (their Lemma 3.6, partitions in a box). Their first system (§4.1) iterates the transform with e_i = 1 for i < a, which is χ_i = [ℓ > i] of the rule with a = ℓ, and Theorem 4.1 is the resulting multiple sum with the Cartan matrix of A_{p′−2}; that the rule's multiple sum of v101 is this sum term by term was not checked, only the equality of the generating functions. Their second system (§4.2, Theorem 4.3) gives a different multiple sum for the same functions, which the rule does not use. (ii) **Lemma P120 is the finitised regime-III formula of Andrews–Baxter–Forrester** (their Theorem 2.3.1), as quoted in Foda–Welsh (3), (4): X_L(r, ρ) of v143 is their χ^{p′−1,p′}_{ρ,r,r+1}(L) term by term (p′ = k + 1), and Y_L of Lemma P120 is their X^{p′}_L(ρ, r, r + 1). The sign of the normaliser in their (3) as printed, q^{−(a−b)(a−c)/4}, fails in all 165 tested cases with c inside the strip; the opposite sign, which is Lemma P120, holds (448 cases). So (3) as printed has a misprint or another convention; the original of Andrews–Baxter–Forrester was not consulted. Their Lemma 2.4, χ^{1,p′}(L; q) = q^{(L²−(a−b)²)/4}χ^{p′−1,p′}(L; q⁻¹), is the Q ↔ 1/Q duality between the two weights (turning against straight vertices) that Theorem 143 (b) uses on the two halves of a cut path. (iii) Foda–Lee–Pugai–Welsh, *Path generating transforms*, arXiv:math/9810043, do the same for general p (ℬ = ℬ₃∘ℬ₂∘ℬ₁ from M(p, p′) to M(p, p′ + p), and a duality 𝒟, Lemmas 2.1–3.2), but only for the paths from s₀ to s₀ (the character of smallest weight); their footnote 8 calls ℬ a generalisation of the transform of Agarwal–Bressoud. Agarwal–Bressoud, Pacific J. Math. 136 (1989), Lemma 3.1 (the "volcanic action": raise every peak by one, insert m₁ − m₂ peaks of height one, move them), work with another model (horizontal steps on the axis, the weight is the sum of the positions of the peaks) and infinite series. Foda–Lee–Welsh, *A Burge tree*, arXiv:q-alg/9710025 (library item B18), work with partition pairs and two finite-size parameters; their bosonic sums are products of two Gaussian binomials in the same q (Theorem 1.1), not the products of a character at Q and one at 1/Q of Observation M29, which does not appear there. **So:** Lemma P120 is classical, Lemmas P121, P122 and Theorem 143 (a) are Foda–Welsh's transform and its generating function (proved here independently and in other coordinates), and what these papers do not contain is the connection with the rule of v101, the cut at the step s, and with it Theorem 143 (b) (Observation M29) and Corollary 23. Whether the rule has been written as a path sum elsewhere was not searched.
3. **The rule as a sum over paths.** By (T) and the proof of (b), R_{k,ℓ} = Σ_g Σ_{s=0}^{N} (−1)ˢ·Q^{(s²+κ²−2κ+ℓ−1)/4+½Σ_{v straight}(s−v)}·u_{−κ}/((Q)_s(Q)_κ), the outer sum over all paths g in [1, k] from ℓ to 1, N = |g|, κ = N − s. The integer k enters only as the width of the strip.
4. **k = 2, 3, 4 again.** In a strip of two heights there is one path of each length; this is Theorem 111 of v104. In a strip of three heights a path is a sequence of free choices at every second step, which gives the finite products of v125 and v145. For k = 4 this is a second proof of the collapse for F₁ (Theorem 136 of v141 with Theorem 140 (b) of v143), which does not use Theorems 131 to 135 of v137 to v140, and it gives the part for F₃ that was missing.
5. **What it does not do.** The theorem concerns the coefficients of the lattice values in the rule. The conjecture is about the sums 𝔐_ρ, 𝔐³_ρ, 𝔑_{r,ρ} with the lattice values of k = 1 inserted, and that part is as open as before.

## 7. Open

1. A second-instance check of this addendum.
2. The conjecture in the form of Observation M30: the sums over the lattice values. The path form of Remark 3 might help: the lattice values u_{−κ} are themselves double sums, and the weights are sums over paths.
3. The homogeneous parts for k ≥ 4 (Observation M31 of v145), now as sums over paths.
4. The middle rows: the step from the tilted sums to the row sums 𝔑_{r,ρ} for 2 ≤ r ≤ k − 1 (v144 §2), where X̃_κ(r, ρ) is by Lemma P120 a sum over paths from ρ to r.

## Scripts

`psi_star/v146/paths.py` (the five groups of §5), `run_log.txt` (k ≤ 8, N ≤ 20), `run_log_24.txt` (`python3 paths.py 8 24`), `README.md`.
