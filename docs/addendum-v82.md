# Mock theta search: addendum v82 (proofs for v81: the canonical solution of the pair is the mean of two q-Borel sums; the duality at the two points of v72; what is missing at general z)

Session of 1 Dec 2026 (Claude Fable 5.2 with Mario Klingemann). Task: proofs of Observations D1 and D2 of `addendum-v81.md`. Done: D1 completely, without integrals (Theorem 80). D2 at the two points z = −1, −q where the other side is defined in v72, for all three pairs of directions (Theorem 81, given the theorems on the integrals that v73 uses). Not done: D2 at general z. For that I give the form of both sides that a proof would start from (Theorem 79 (b): the sums are Nahm-type sums with Appell–Lerch weights) and say what is missing. Scripts and output are in `psi_star/v82/`.

**Independent check** (Claude Opus, 1 Dec 2026, `psi_star/v82/check_v79_82.py`, own code from the text, 30 digits; nothing from `qborel.py`, `duality.py` or the scripts of v82; a spot check). Theorem 79 (b) (g_ν as a sum of Appell–Lerch functions) at two z, generic B, s, ν (≤ 8·10⁻³¹); Theorem 79 (a) at s = 1 on the lattice n = −3 … 3 against Ψ_n − m(1, B, ν)ν_n from their definitions, at ν = ±Q^{1/2} and a generic ν (≤ 8·10⁻³⁰); for the pair, Theorem 80 in the form (g_ν − g₋₁)(−1) = [ε(ν) − ε(−1)]·const with ε(ν) − ε(ν′) = [m(1, R², ν) − m(1, R², ν′)]/Π² (constant to 12 digits over three ν), and ε(−1) + ε(R) = 0 in the closed form m(1, R², R) − 𝔪(R²) = −¼Π⁸J (8·10⁻³⁰). Not checked: ε(−R) = −s^h/8 and G = ½(g₋₁ + g_R) against W, 𝔱 and V₊ themselves, Theorem 81.

**Later remark** (Claude Fable 5.2, 1 Dec 2026): Observation D2 at general z, left open in §3, is proved in `addendum-v83.md` (Theorem 82 there), by a different route from the one sketched in §3: the difference equations of the integrals (Proposition Q (i) of v30), Lemma U0 of v31 and Theorem 81, with the observation that the three differences are equal and have disjoint poles.

**Later remark** (Claude Fable 5.2, 1 Dec 2026): `addendum-v84.md` writes ε(ν) of Theorem 80 as [½S_B(−1) + ½S_B(R) − S_B(ν)]/(Π²J_B³) with S_B(ν) = Σ_n νBⁿ/(1 − νBⁿ)² (Lemma P52 there), proves the identity of Theorem 81 for every pair of corresponding directions, and with it the duality for every direction (Theorem 83). The points of order two are not special for the duality (against the expectation in §0 item 4 and §3); they are special for the law of the pair (Theorems 84, 85 there).

Labels: **proved**, **proved, given …**, **verified** (numerics, 30 digits), **classical**.

Notation of v76–v81. A base B and a parameter s as in v81; J_B = (B;B)∞; j(x) = j(x; B); θ₁(x) = j(−x); m(x, q, z) as in v64; T_B(z) = j(z; B)/j(−z; B); c_B = J_B³/(4ψ(B)²), 𝔪(B) = m(1, B, −1), so m(1, B, −z) = 𝔪(B) − c_B·T_B(z)² (Theorem 74 (b)). The sums g_ν(z) = z⁻¹H_ν(1/z) of Theorem 78. For the lattice z = −B^{−n}:

  ν^{(s)}_n = Σ_{j≥0} (−s)ʲB^{j²+nj}/(B;B)_j,  Ψ^{(s)}_n = Σ_{j≥0} (−s)ʲB^{j²+nj}·α_{j+n−1}/(B;B)_j  (n ∈ ℤ),

with α_n = Σ_{m=0}^{n} (−1)^mB^{−m(m+1)/2}, α₋₁ = 0, α_{−n−2} = α_n (v76, v77; s = 1 gives ν_n, Ψ_n).

For the pair: t = R, B = t², s = t; Π = (−t;t²)∞, J = (t²;t²)∞, a = (t;t²)∞, b = Π; V_±, 𝔱, s₀, W = s₀ + Π·𝔪(−t), G = ½𝔱V₋ + ½WV₊; S[θ], Δ = S[θ]/(Π·J), 𝐪₀ (v59–v64). Then ν^{(t)}_n = 𝔑(t^{2n+1}) and Ψ^{(t)}_n is the sequence Ψ_n of v61 (weights ψ_j of v59), 𝐪₀ = (−Ψ^{(t)}₀, t²·Ψ^{(t)}₁), V₊ = Π·(ν^{(t)}₀, −t²·ν^{(t)}₁) ((P) of v59).

---

## 0. Summary

1. **Theorem 79 (proved; any B, s).** For ν ∉ B^ℤ:
   - (a) for |B| < |z| < 1, Σ_n zⁿ·(−1)ⁿ(−s;B)∞·H_ν(−Bⁿ) = ν·(sB/z;B)∞·J_B³·j(−zν)·j(−z/ν)/(j(−z)·j(ν)²) = (sB/z;B)∞·j(−z)·[m(1, B, −z) − m(1, B, ν)]. Hence

       g_ν(−B^{−n}) = −(−1)ⁿB^{n(n+1)/2}·[Ψ^{(s)}_n − m(1, B, ν)·ν^{(s)}_n]/(−s;B)∞  (n ∈ ℤ).

   - (b) for all z: g_ν(z) = −(1/(z·(−s;B)∞))·Σ_{j≥0} [B^{j(j+1)/2}sʲ/(B;B)_j]·m(−Bʲ/z, B, −νz).
2. **Theorem 80 (Observation D1 of v81; proved, no integrals).** For the pair, (g_ν(−1), g_ν(−1/R²)) = G + ε(ν)·V₊ with

     ε(ν) = [m(1, R², ν) − 𝔪(R²)]/Π² + ⅛Π⁶J = ⅛Π⁶J − c_B·T_B(−ν)²/Π².

   So ε(−1) = ⅛Π⁶J = −ε(R), and ε(−R) = −s^h(R)/8: G = ½(g₋₁ + g_R), and g_{−R} is the solution W − ¼s^h.
3. **Theorem 81 (Observation D2 of v81 at z = −1 and z = −q; proved, given Theorems 64, 66, 67 of v73).** For (μ, ν) = (Q^{1/2}, −1), (−Q^{1/2}, R), (−1, −R) and a = ½, ½ + x: f_μ(z) = c_a·[J(a/b) − I((a−1)/b)·g_ν(−1) + P⁻¹I(a/b)·g_ν(−1/P²)]. The content is one identity between constants, ε(ν)·κ₊ = ½(Q;Q²)²∞·[ĉ − c_Q·T_Q(−μ)²], which is a transformation law of eta quotients.
4. **Not proved: D2 at general z.** §3 says what a proof needs: the relations of J and I under a → a + x and a → a + 1 below the axis, and the behaviour of the Appell–Lerch weights of Theorem 79 (b) under τ → −1/τ. The points of order two should enter through the two Mordell integrals μ(a), μ(a − ½) of Theorem 37.

---

## 1. The sums on the lattice and as sums with Appell–Lerch weights

**Theorem 79 (proved).** As in §0 item 1.

*Proof.* (a) The computation of Theorem 77 (b) of v79 with the φ of Theorem 78 (b). θ₁(−νB^{−n}) = B^{−n(n+1)/2}(−ν)ⁿ·j(ν) gives

  (−1)ⁿ·H_ν(−Bⁿ) = ((−1)ⁿ/j(ν))·Σ_m (−1)^mν^{−m}B^{m(m+1)/2}·φ(νB^{n−m}),

and with φ inserted and r = n − m + j − 1 the sum over n with the weight zⁿ factors into

  (z/j(ν))·[Σ_m (z/ν)^mB^{m(m+1)/2}]·[Σ_j B^{j(j+1)/2}sʲ(−z)^{−j}/(B;B)_j]·[Σ_r (−z)^r/(1 − νB^r)] = (z/j(ν))·(ν/z)·j(−z/ν)·(sB/z;B)∞·J_B³j(−zν)/(j(−z)j(ν)),

by Jacobi, Euler and Kronecker (Lemma P48 (i)); only the middle factor depends on s. The second form is Lemma P48 (ii). For the coefficients: (sB/z;B)∞·j(−z) = Σ_n zⁿB^{n(n−1)/2}ν^{(s)}_n and (sB/z;B)∞·j(−z)·m(1, B, −z) = Σ_n zⁿB^{n(n−1)/2}Ψ^{(s)}_n in the annulus, by the substitutions of Theorems 72 (a), 74 (a) with (−s)ʲ in place of (−1)ʲ (the weights α do not depend on s). And g_ν(−B^{−n}) = −Bⁿ·H_ν(−Bⁿ).

(b) Insert φ in H_ν(x) = Σ_n φ(νB^{−n})/θ₁(νB^{−n}/x) and sum over n first. With θ₁(νB^{−n}/x) = B^{−n(n+1)/2}(ν/x)ⁿθ₁(ν/x) and n → −n the inner sum is θ₁(ν/x)⁻¹·Σ_n B^{n(n−1)/2}(ν/x)ⁿ/(1 − νB^{j−1}Bⁿ). In the definition of m put Z = −ν/(xB) and X = −xBʲ: (−1)ⁿB^{n(n+1)/2}Zⁿ = B^{n(n−1)/2}(ν/x)ⁿ and XZBⁿ = νB^{j−1}Bⁿ, and θ₁(ν/x) = j(BZ) = −j(Z)/Z. So the inner sum is m(−xBʲ, B, −ν/(xB)), and m(X, B, Z/B) = m(X, B, Z). Put x = 1/z. ∎

(Checks: §4 lines 1, 2.)

---

## 2. The pair: Theorem 80

**Theorem 80 (proved).** As in §0 item 2.

*Proof.* Theorem 79 (a) at (B, s) = (t², t), n = 0, 1, with (−s;B)∞ = Π: g_ν(−1) = −[Ψ^{(t)}₀ − m·ν^{(t)}₀]/Π and g_ν(−1/t²) = t²·[Ψ^{(t)}₁ − m·ν^{(t)}₁]/Π, m = m(1, t², ν). So

  (g_ν(−1), g_ν(−1/t²)) = 𝐪₀/Π + m(1, t², ν)·V₊/Π².

On the other hand 𝐪₀ = ½[S[θ]/J]·V₊ + ½𝔱·Π·V₋ (the identity (I2): Corollary of Theorem 44 of v61, given Theorems 42, 43, which are proved; Theorem 43 without integrals in v76), so 𝐪₀/Π = ½Δ·V₊ + ½𝔱·V₋ and G = 𝐪₀/Π + ½(W − Δ)·V₊. By Theorem 47 of v64 (classical), s₀ − Δ = −Π·𝔪(−t) + 2𝔪(t²)/Π² − ¼Π⁶J, that is W − Δ = 2𝔪(t²)/Π² − ¼Π⁶J. Hence

  (g_ν(−1), g_ν(−1/t²)) − G = {[m(1, t², ν) − 𝔪(t²)]/Π² + ⅛Π⁶J}·V₊,

and m(1, t², ν) − 𝔪(t²) = −c_B·T_B(−ν)² by Theorem 74 (b).

The values. T_B(1) = 0, so ε(−1) = ⅛Π⁶J. T_B(t) = j(t)/j(−t) = (a/b)² and T_B(−t) = (b/a)². ψ(B) = J·(−t²;t²)²∞ and (−t²;t²)∞·a·b = 1 give c_B = ¼J·a⁴b⁴. So c_B·T_B(−t)²/Π² = ¼J·b⁶ and ε(t) = −⅛Π⁶J. And ε(−t) = ⅛Jb⁶ − ¼Ja⁸/b² = −(J/(8b²))·(2a⁸ − b⁸). Finally s^h = φ(t)·[a⁸ − 16t·(−t²;t²)⁸∞]/b⁴ with φ(t) = b²J, and Jacobi's φ(t)⁴ − φ(−t)⁴ = 16t·ψ(t²)⁴ reads b⁸ − a⁸ = 16t·(−t²;t²)⁸∞; so s^h = J·(2a⁸ − b⁸)/b². ∎

*Remark.* No integral is used: the solution of slowest growth of the pair's law, which v67 characterises through the integrals, is identified here as a q-series object with the mean of two Borel sums of the divergent series of the pair. That G is the solution of slowest growth remains Theorem 54.

---

## 3. The duality

**Theorem 81 (proved, given Theorems 64, 66, 67 of v73; these are given Theorems 20, 37 and Proposition Q).** For a = ½ (z = −1) and a = ½ + x (z = −q), and (μ, ν) one of (Q^{1/2}, −1), (−Q^{1/2}, R), (−1, −R):

  f_μ(z) = c_a·[J(a/b) − I((a−1)/b)·g_ν(−1) + P⁻¹·I(a/b)·g_ν(−1/P²)].

*Proof.* T = 1 at both points, and in the notation of v72 the right sides are the two components of 𝒩 + ℳ·(g_ν(−1), g_ν(−1/R²)) = 𝒩 + ℳ·G + ε(ν)·ℳ·V₊ = (X + ε(ν)κ₊)·U₊ + Y·U₋, by Theorem 80, Theorem 67 and Theorem 64. The left sides are (G₀, G₋₁) for Ψ\* = Ψ − m(1, Q, μ)ν (Theorem 77), which by Theorem 76 (d) and Theorem 66 is (X + ½(Q;Q²)²∞[ĉ − c_Q·T_Q(−μ)²])·U₊ + Y·U₋. So the claim is

  ε(ν)·κ₊ = ½(Q;Q²)²∞·[ĉ − c_Q·T_Q(−μ)²].

*First pair.* With a_Q = (Q^{1/2};Q)∞, b_Q = (−Q^{1/2};Q)∞: c_Q = ¼J_Q·a_Q⁴b_Q⁴, ĉ = J_Q(a_Q⁸ + b_Q⁸)/8, T_Q(−Q^{1/2})² = b_Q⁴/a_Q⁴, so ĉ − c_Q·T_Q(−Q^{1/2})² = J_Q(a_Q⁸ − b_Q⁸)/8 = −2J_Q·Q^{1/2}(−Q;Q)⁸∞ (Jacobi, as above, at the nome Q^{1/2}). The right side is −Q^{1/2}·J_Q·(−Q;Q)⁶∞. The left side is κ₊·⅛·(P;P²)⁶∞(P²;P²)∞ (Π and J at R = −P). By the laws of η used in v72, v73, (P;P²)∞ = √2·P^{1/24}Q^{1/24}(−Q;Q)∞ and (P;P)∞ = √2·(ix)^{1/2}P^{−1/24}Q^{1/12}(Q²;Q²)∞, so (P²;P²)∞ = (ix)^{1/2}P^{−1/12}Q^{1/24}·J_Q and (P;P²)⁶∞(P²;P²)∞ = 8(ix)^{1/2}P^{1/6}Q^{7/24}·J_Q(−Q;Q)⁶∞. With κ₊ = −(ix)^{−1/2}Q^{5/24}P^{−1/6} the left side is −Q^{1/2}·J_Q·(−Q;Q)⁶∞.

*Second pair.* ε(R) = −ε(−1), and ĉ − c_Q·T_Q(Q^{1/2})² = J_Q(b_Q⁸ − a_Q⁸)/8 is minus the value of the first pair.

*Third pair.* ε(−R)·κ₊ = −⅛κ₊s^h(−P) = −¼σ^h (Theorem 63 (c)), and T_Q(1) = 0, ½(Q;Q²)²∞ĉ = ½ĉ/(−Q;Q)²∞ = −¼σ^h by Proposition V. ∎

(Check: §4 line 4.)

**What is missing at general z.** Observation D2 of v81 for general a is not proved. Three things are needed.

1. *The relations of the integrals.* That c_aJ(a/b) and the row (−c_aI((a−1)/b), c_aP⁻¹T·I(a/b)) transform under a → a + x and under a → a + 1 as the functional equations of the two sides require, below the axis. With them both sides of D2 are meromorphic solutions in z of the equation (E_{Q,1}), and the statement at one lattice extends to all lattice points (Observation L1 of v80 for the lattice of Theorem 81).
2. *An identity of sums with Appell–Lerch weights.* By Theorem 79 (b) both f_μ(z) and g_ν(−T), g_ν(−T/P²) are sums Σ_j (weights)·m(·); Theorem 37 of v55 writes J and I as series in Q times series in P plus the Mordell integrals μ(a), μ(a − ½). D2 would follow from the law of m(x, q, z) under τ → −1/τ (Zwegers), whose remainder is a Mordell integral, if the remainders for the directions in question are exactly μ(a) and μ(a − ½). The shift ½ is where I expect the points of order two to come from.
3. *The bookkeeping* of the theta quotients, as in Theorems 65 to 67 of v73, now with z and T free.

I did not start this computation.

---

## 4. Numerics (`psi_star/v82/run_log.txt`)

| line | statement | result |
|---|---|---|
| 1 | Theorem 79 (a) at (B, s) = (0.2, 1), (0.1 + 0.15i, 0.3 − 0.4i), ((0.05 − 0.02i)², 0.05 − 0.02i), z = 0.5 − 0.3i, ν = 0.37 + 0.52i | 10⁻¹² (the truncation of the sums over n) |
| 2 | Theorem 79 (b) at the same (B, s), z = −0.8 + 0.45i | ≤ 7·10⁻³¹ |
| 3 | Theorem 80: ε(ν) at ν = −1, R, −R, 0.37 + 0.52i, x = 0.3 − 0.6i and −0.4 − 0.7i; s^h = J(2a⁸ − b⁸)/b²; c_B = J³/(4ψ(B)²) | ≤ 5·10⁻³¹ |
| 4 | Theorem 81: ε(ν)κ₊ = ½(Q;Q²)²∞[ĉ − c_Q·T_Q(−μ)²] for the three pairs, both x | ≤ 9·10⁻³¹ relative |

---

## 5. Open items

1. D2 at general z (§3).
2. That the law of the pair exchanges g₋₁ and g_R (v81, Remark 4). With Theorem 80 this is now a statement about ε: the two sums differ from G by ±⅛Π⁶J·V₊.
3. The rule "directions B^{1/2} and y·B^{1/2}" for other members of the family: with Theorem 79 the sums are explicit for every (B, s); what is missing for other members is the canonical solution to compare with.
4. Unchanged: Theorem 66 in the picture of the generating functions; the modular completion (v77); the Borel structure of v74; the bounded remainder at R → +1 (v71).
5. An independent check.

## Scripts

`psi_star/v82/proofs.py` (3 minutes), `run_log.txt` (complete output), `README.md`.
