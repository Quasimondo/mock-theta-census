# Mock theta search: addendum v149 (Observation M34 (a) proved for every κ: the lattice values of k = 1 are the q-Hermite moments of E(z)·L(sz) against Θ; the two starting values by a bijection between the quadrant a, b ≥ 0 folded along a = b and the cones of P₁, P₃; the recurrence through the moments against Θ alone, which satisfy a two-term recurrence, and the q-Mehler formula)

Session of 6 Dec 2026 (Claude Fable 5.2 with Mario Klingemann). After `addendum-v148.md`, whose open item 1 it settles. Task: find the proofs of (α), (β), (γ) of Lemma P125.

**Independent check** (Claude Opus, 6 Dec 2026, `psi_star/v149/check_v149.py`, own code from the text and from v103, v148; nothing from `proof.py`; 26 seconds below Q¹⁶⁰, 5 minutes below Q³⁰⁰). The proof was read step by step (the index shift and the summation by parts in Lemma P127 (ii), the two sums in the proof of Theorem 144, the use of Lemma P129 with c = −2) and found complete. Checked exactly: Lemma P126 (i) against Θ expanded from the product (not from the triple product), (ii) for m ≤ 12 with the zero for the other parity, (iii); (C) as an identity of polynomials for m, j ≤ 18; Lemma P127 (i) from the definition of x_m for m ≤ 12, (ii) for m ≤ 62 below Q¹⁶⁰ (with 1 in place of 2 it fails), (iii) for i ≤ 14; Lemma P128 (i) (q-Mehler) at two points to 25 digits; Lemma P129 both ways for κ ≤ 17 with random series (a perturbed sequence fails); Lemma P128 (ii) and the relation for G_i for i ≤ 32 with ỹ = −2u from the cone sums (with 3 in place of 2 it fails); Lemma P130 point by point: the 872 terms with exponent below Q⁴⁰⁰ land one to one on the cone points of P₁ and Q·P₃ with the same exponent, sign and weight, and every cone point below that bound is hit; Theorem 144 through Corollary 24 (i) of v148 for κ ≤ 24 below Q³⁰⁰ (with τ(N − 2) of the wrong sign it fails); Corollary 25 for κ ≤ 12 below Q³⁰⁰. Not checked: §6 Remark 2.

**Stress test (round 20)** (Gemini Neon (high), 10 Dec 2026; report `docs/psi-star-stress-test-v20_neon.md`, script `psi_star/v158/stress_v20_neon.py`): **nothing violated; no gap in the proofs read** (all 7 results read line by line and tested independently from definitions). `Lemma P126` (i)–(iii) (`|r| ≤ 18`, `m ≤ 12`, `|N| ≤ 20`, `Q⁶⁰`); `Lemma P127` ((C) `m, j ≤ 18`; (i) `m ≤ 10`; (ii) `m ≤ 65` below `Q¹⁸⁰`; (iii) `i ≤ 16` below `Q¹⁰⁰`); **`Lemma P128`** ((i) **symbolically in `ℤ[z^{±1}, t, u][[Q]]`** through total degree `7` below `Q²⁴`; (ii) `G_i` & 3-term relation `i ≤ 36` below `Q⁹⁰`); `Lemma P129` (both directions on arbitrary `(v₀, v₁, c)`, `κ ≤ 20`, `Q⁶⁰`); **`Lemma P130` exact point-by-point bijection extended to exponent `< 600` (`1,302` points)**; `Theorem 144` (`κ ≤ 30`, `Q²⁴⁰`), `Corollary 25` (`κ ≤ 16`), and §6 Remark 2 (`m ≤ 10`).

Labels: **proved** (a complete argument is written here), **proved, given …**, **classical** (with a proof here where it says so), **verified**, **derivation**.

Notation of `docs/blr-components-theorems-v1.md` §0.2 and of v148: u_j the lattice values of k = 1 (u₀ = −P₁, u₋₁ = −Q·P₃, u_{−κ−2} = Q^{κ+2}(u_{−κ} − 1) + Q·u_{−κ−1}); [A; B] the Gaussian binomial coefficient; s = Q^{1/2}; H_κ(z) = Σ_m [κ; m]z^{κ−2m}; Θ(z) = (Q)∞(z²; Q)∞(z⁻²; Q)∞; E(z) = 1/((sz; Q)∞(s/z; Q)∞); L(x) = Σ_{n≥1} γ_n xⁿ with γ_n = Σ_{j=0}^{n−1} Q^{j(n−1−j)} and γ₀ = 0, so that γ_{n+2} = Q^n γ_n + 2 for every n ≥ 0 (Lemma P124 (i)); τ(N) and θ_N = τ(N) − τ(N − 2) as in Lemma P123. CT is the constant term in z; all series are in ℚ[z, z⁻¹][[s]]. New here:

    e_{m,j} = (Q^j; Q)_m + Q^j·(Q^{j+1}; Q)_m,        φ_m(1) = Σ_{j≥0} (−1)ʲ·Q^{j(j+1)/2}·[m + j; j],
    x_m = Q^{m/2}·CT[Θ(z)·H_m(z)·L(sz)],              ỹ_κ = Q^{κ/2}·CT[Θ(z)·E(z)·H_κ(z)·L(sz)].

---

## 0. Summary

1. **Theorem 144 (proved; §4).** For every κ ≥ 0, u_{−κ} = −½·Q^{κ/2}·CT[Θ(z)·E(z)·H_κ(z)·L(sz)]. This is Observation M34 (a) of v148 for every κ. With it Corollary 24 of v148 holds without condition: every lattice value is a finite combination of double sums over a, b ≥ 0, and the dual sequence of the lattice values is known exactly.
2. **The two starting values (Lemma P130, proved; §4).** P₁ = ½·Σ_{a,b≥0} Q^{ab+n/2}θ_n and Q·P₃ = ½·Σ_{a,b≥0} Q^{ab+(n+1)/2}(θ_{n+1} + θ_{n−1}), n = a + b + 1. The summands are symmetric in a and b; folded along a = b, the terms with a ≥ b are exactly the points of the cone |X| ≤ |Y| of the cone sum, one to one, with the same signs, and a = b is the edge with the weight ½. No automorphism of the form is needed.
3. **The recurrence (Lemmas P126 to P129, proved; §2, §3).** The moments x_m of L against Θ alone satisfy x_{m+2} = Q^{m+2}x_m + 2Q^{m+2}(Q)_m φ_m(1): the relation γ_{n+2} = Q^nγ_n + 2 passes through the q-Hermite polynomials by one identity between products. The q-Mehler formula turns the moments against Θ·E into G_i = Σ_l x_{i+l}/(Q)_l, and a triangular transform turns the three-term relation of the lattice values into a three-term relation for the G_i, which the two-term recurrence gives.
4. **Corollary 25 (proved, given Lemma P80 of v102; §4).** For every κ ≥ 0,

       Q^κ·(Q)∞·Σ_{n≥1} γ_n·(Qⁿ/(Q)_{κ+n} − 1/(Q)_{κ−n}) = −Q^{κ/2}·Σ_m [κ; m]·Σ_{n≥1} γ_n·Q^{n/2}·θ_{n+κ−2m}:

   the double sums of v102 with a factor (Q)∞/(Q)_N are equal to sums of signed powers of Q.
5. **Not treated here:** Observation M33, that is M34 (b); it is Theorem 149 and Corollary 29 of v154. What did not work is in §6.

---

## 1. The statement and the plan

**Theorem 144 (proved).** Let u₀ = −P₁, u₋₁ = −Q·P₃ with the negative cone sums P₁ = 𝒩⁻_{(3,1)}, P₃ = 𝒩⁻_{(1,1)} of k = 1, and u_{−κ−2} = Q^{κ+2}(u_{−κ} − 1) + Q·u_{−κ−1}. Then for every κ ≥ 0

    u_{−κ} = −½·ỹ_κ = −½·Q^{κ/2}·CT[Θ(z)·E(z)·H_κ(z)·L(sz)].

The proof is in §4. By Lemma P125 of v148 it has three parts: (α) ỹ₀ = 2P₁, (β) ỹ₁ = 2Q·P₃, (γ) ỹ_{κ+2} = Q^{κ+2}(ỹ_κ + 2) + Q·ỹ_{κ+1}. (α), (β) are Lemma P130. For (γ): §2 computes the moments against Θ alone, §3 passes from Θ to Θ·E.

---

## 2. The moments against Θ alone

**Lemma P126 (proved).** (i) Θ(z) = Σ_{k∈ℤ} (−1)ᵏ·Q^{k(k−1)/2}·(1 + Qᵏ)·z^{2k}.

(ii) For m ≥ 0 and every integer j, CT[Θ(z)H_m(z)z^{m+2j}] = (−1)ʲ·Q^{j(j−1)/2}·e_{m,j}, and CT[Θ·H_m·z^N] = 0 for N ≢ m mod 2.

(iii) e_{m,j} = (1 − Q^{m+2j})·(Q)_{m+j−1}/(Q)_j for j ≥ 1; e_{m,0} = (Q)_m for m ≥ 1 and e_{0,0} = 2; e_{m,j} = 0 for −m < j < 0.

*Proof.* (i) Θ(z) = (1 − z²)·(Q)∞(Qz²; Q)∞(z⁻²; Q)∞, and by the Jacobi triple product (classical) (Q)∞(z⁻²)∞(Qz²)∞ = Σ_k (−1)ᵏQ^{k(k−1)/2}z^{−2k}. The coefficient of z^{2m} in the product is (−1)^m Q^{m(m+1)/2} + (−1)^m Q^{m(m−1)/2}. (ii) CT[Θ·z^{2k}] is the coefficient of z^{2k} (Θ is symmetric), and the formula of (i) is symmetric under k → −k. With i′ = m − i, CT[Θ·H_m·z^{m+2j}] = Σ_{i′} [m; i′]·(−1)^{j+i′}Q^{(j+i′)(j+i′−1)/2}(1 + Q^{j+i′}). Since (j + i′)(j + i′ − 1)/2 = j(j − 1)/2 + i′(i′ − 1)/2 + j·i′, this is (−1)ʲQ^{j(j−1)/2}·Σ_{i′} [m; i′](−1)^{i′}Q^{i′(i′−1)/2}(Q^{j·i′} + Qʲ·Q^{(j+1)i′}), and Σ_i [m; i](−1)ⁱQ^{i(i−1)/2}yⁱ = (y; Q)_m (the q-binomial theorem, classical). (iii) For j ≥ 1, (Q^j)_m = (Q)_{m+j−1}/(Q)_{j−1} and (Q^{j+1})_m = (Q)_{m+j}/(Q)_j, and (1 − Qʲ) + Qʲ(1 − Q^{m+j}) = 1 − Q^{m+2j}. For −m < j < 0 both products contain the factor 1 − Q⁰. ∎

**Lemma P127 (proved).** (i) x_m = Q^m·Σ_{j≥0} (−1)ʲ·Q^{j(j+1)/2}·e_{m,j}·γ_{m+2j}, a power series in Q with integer coefficients.

(ii) x_{m+2} = Q^{m+2}·x_m + 2·Q^{m+2}·(Q)_m·φ_m(1) for every m ≥ 0.

(iii) Σ_{m≥i} [m; i]·Q^m·φ_m(1) = Qⁱ for every i ≥ 0.

*Proof.* (i) L(sz) = Σ_{n≥1} γ_n sⁿzⁿ. By Lemma P126, CT[Θ·H_m·zⁿ] is not zero only for n = m + 2j with j ≥ 0, so x_m = s^m·Σ_j γ_{m+2j}·s^{m+2j}·(−1)ʲQ^{j(j−1)/2}e_{m,j}.

(ii) The identity used is, for j ≥ 1 and m ≥ 0,

    (C)   e_{m+2,j−1} + Q^{m+j}·e_{m,j} = (Q)_m·([m + j − 1; j − 1] + Q^{m+3j}·[m + j; j]).

By Lemma P126 (iii) the left side is (1 − Q^{m+2j})·((Q)_{m+j−1}/(Q)_j)·((1 − Q^{m+j})(1 − Qʲ) + Q^{m+j}) (for j = 1 the first term is e_{m+2,0} = (Q)_{m+2}, which the formula gives too), and the right side is ((Q)_{m+j−1}/(Q)_j)·((1 − Qʲ) + Q^{m+3j}(1 − Q^{m+j})). Both brackets, with the factor 1 − Q^{m+2j} on the left, are 1 − Qʲ + Q^{m+3j} − Q^{2m+4j}. For j = 0 and m ≥ 1, (C) holds with e_{m+2,−1} read as 0: Q^m e_{m,0} = Q^m(Q)_m.

Now by (i), with the index j − 1 in x_{m+2},

    x_{m+2} − Q^{m+2}x_m = Q^{m+2}·Σ_{j≥0} (−1)^{j−1}Q^{j(j−1)/2}·γ_{m+2j}·(e_{m+2,j−1} + Q^{m+j}e_{m,j})

(the term j = 0, m = 0 has the factor γ₀ = 0). With φ_{m,j} = (−1)ʲQ^{j(j+1)/2}[m + j; j], (C) turns the summand into (Q)_m·γ_{m+2j}·(φ_{m,j−1} − Q^{m+2j}φ_{m,j}), so

    x_{m+2} − Q^{m+2}x_m = Q^{m+2}(Q)_m·Σ_{j≥0} φ_{m,j}·(γ_{m+2j+2} − Q^{m+2j}γ_{m+2j}) = 2·Q^{m+2}(Q)_m·Σ_j φ_{m,j}.

(iii) [m; i][m + l; l] = (Q)_{m+l}/((Q)_i(Q)_{m−i}(Q)_l). With m = i + r and N = r + l the left side is Qⁱ·Σ_N [i + N; N]·Q^N·Σ_l [N; l](−1)^l Q^{l(l−1)/2}, and the inner sum is (1; Q)_N, which is 0 for N ≥ 1. All rearrangements are of series whose terms have growing orders in Q. ∎

*Remark.* (ii) is the relation γ_{n+2} = Q^nγ_n + 2 of the coefficients of L, that is L(x) = x²L(Qx) + x(1 + x)/(1 − x), seen through the q-Hermite polynomials. It has two steps in m and no third term; this is what was missing in v148 §6 Remark 1 (vi) to (viii).

---

## 3. From Θ to Θ·E

**Lemma P128 ((i) classical, with a proof; (ii) proved).** (i) Let h_κ(t, u) = Σ_i [κ; i]tⁱu^{κ−i}. As power series in t, u,

    Σ_κ H_κ(z)·h_κ(t, u)/(Q)_κ = (tu; Q)∞ / ((tz)∞(t/z)∞(uz)∞(u/z)∞)      (the q-Mehler formula).

(ii) Let G_i = Σ_{κ=0}^{i} [i; κ]·(−1)^{i−κ}·Q^{(i−κ)(i−κ+1)/2}·ỹ_κ. Then G_i = Σ_{l≥0} x_{i+l}/(Q)_l.

*Proof.* (i) Let R(y) = 1/((ty)∞(uy)∞) = Σ_κ h_κ(t, u)y^κ/(Q)_κ (the q-binomial series twice). From R(Qy) = (1 − ty)(1 − uy)R(y): h_{κ+1} = (t + u)h_κ − tu(1 − Q^κ)h_{κ−1}; with t = z, u = 1/z this is H_{κ+1} = (z + z⁻¹)H_κ − (1 − Q^κ)H_{κ−1}. Let D_u f(u) = (f(u) − f(Qu))/u, so that D_u h_κ(t, u) = (1 − Q^κ)h_{κ−1}(t, u), and let F(u) be the left side. Then D_uF = Σ_κ H_{κ+1}h_κ/(Q)_κ = (z + z⁻¹)F − Σ_κ H_κ h_{κ+1}/(Q)_κ, and Σ_κ H_κ h_{κ+1}/(Q)_κ = (t + u)F − tu·Σ_κ H_{κ+1}h_κ/(Q)_κ = (t + u)F − tu·D_uF. So (1 − tu)·D_uF = (z + z⁻¹ − t − u)·F, that is F(Qu) = F(u)·(1 − uz)(1 − u/z)/(1 − tu). With F(0) = Σ_κ H_κ t^κ/(Q)_κ = 1/((tz)∞(t/z)∞), iteration gives the right side.

(ii) Put t = s, u = sw in (i): h_κ(s, sw) = s^κ h_κ(w) with h_κ(w) = Σ_i [κ; i]wⁱ, and tu = Qw. So (Qw)∞·E(z)·K_{sw}(z) = Σ_n sⁿh_n(w)H_n(z)/(Q)_n with K_{sw}(z) = 1/((swz)∞(sw/z)∞) = Σ_κ H_κ(z)(sw)^κ/(Q)_κ, an identity in ℚ[w][z, z⁻¹][[s]]. Multiply by Θ(z)L(sz) and take the constant term:

    (Qw)∞·Σ_κ ỹ_κ w^κ/(Q)_κ = Σ_n h_n(w)·x_n/(Q)_n.

The coefficient of wⁱ, times (Q)_i, is the claim: (Qw)∞ = Σ_l (−1)^l Q^{l(l+1)/2}w^l/(Q)_l on the left, [n; i](Q)_i/(Q)_n = 1/(Q)_{n−i} on the right. ∎

**Lemma P129 (proved).** Let v₀, v₁, … and c be power series in Q and B_i = Σ_{κ=0}^{i} [i; κ]·(−1)^{i−κ}·Q^{(i−κ)(i−κ+1)/2}·v_κ. Then v_κ = Σ_i [κ; i]Q^{κ−i}B_i, and

    v_{κ+2} = Q^{κ+2}(v_κ − c) + Q·v_{κ+1} for every κ ≥ 0    if and only if    B_{i+2} + Q^{i+2}B_{i+1} − Q^{i+2}B_i = −c·Q^{i+2}(Q)_i for every i ≥ 0.

*Proof.* Let U(w) = Σ_κ v_κ w^κ/(Q)_κ, e(w) = 1/(Qw; Q)∞ and V = U/e = Σ_i B_i wⁱ/(Q)_i; U = e·V gives the inverse formula. Let T f(w) = f(Qw) and D = (1 − T)/w, so D(w^κ/(Q)_κ) = w^{κ−1}/(Q)_{κ−1} and TD = Q⁻¹DT. The relation for v is (D² − Q·D − Q²T)U = −c·Q²·e. Since Te = (1 − Qw)e, D(eV) = e·(D + QT)V, and the relation becomes 𝔇V = −c·Q² with

    𝔇 = (D + QT)² − Q(D + QT) − Q²(1 − Qw)T = D² + (1 + Q)DT − Q·D + Q²T² − 2Q²T + Q³wT.

The coefficient of w^{i−2}, times (Q)_{i−2}, is

    (R4)   B_i + (Q^{i−1} + Qⁱ − Q)·B_{i−1} + (Q^{2i−2} − 2Qⁱ)·B_{i−2} + Qⁱ(1 − Q^{i−2})·B_{i−3} = −c·Q²·δ_{i,2}     (i ≥ 2).

Let Δ_i = B_i + QⁱB_{i−1} − QⁱB_{i−2} + c·Qⁱ(Q)_{i−2} for i ≥ 2. Then the left side of (R4) minus its right side is Δ₂ for i = 2 and Δ_i + (Q^{i−1} − Q)·Δ_{i−1} for i ≥ 3 (the terms with c cancel: Qⁱ(Q)_{i−2} + (Q^{i−1} − Q)Q^{i−1}(Q)_{i−3} = 0). So (R4) for every i ≥ 2 is Δ_i = 0 for every i ≥ 2. ∎

---

## 4. The two starting values, and the proof of Theorem 144

**Lemma P130 (proved).** With n = a + b + 1,

    (α)   2P₁ = Σ_{a,b≥0} Q^{ab+n/2}·θ_n = ỹ₀,        (β)   2Q·P₃ = Σ_{a,b≥0} Q^{ab+(n+1)/2}·(θ_{n+1} + θ_{n−1}) = ỹ₁.

*Proof.* The second equalities are Lemma P123 (H₁ = z + z⁻¹). The cone sums are (`docs/blr-components-theorems-v1.md` §0.2 with p = 5, p′ = 3; (α₀, β₀) = (3, 1) for P₁ and (1, 1) for P₃)

    𝒩⁻ = Σ w·(−1)^{ν+n′}·Q^{(5Y² − 3X² + 3α₀² − 5β₀²)/120},   X = 10n′ + α₀, Y = 6ν + β₀, (ν, n′) ∈ ℤ², |X| ≤ |Y|,

with w = 1 for |X| < |Y| and w = ½ for |X| = |Y|. Since θ_n = τ(n) − τ(n − 2) and θ_{n+1} + θ_{n−1} = τ(n + 1) − τ(n − 3), the two double sums have four families of terms. Each summand depends on a, b through ab and a + b only, so Σ_{a,b≥0} = Σ_{a≥b≥0} with the weight 2 for a > b and 1 for a = b. For a ≥ b ≥ 0 put

| sum | term | not zero for | sign | X | \|Y\| | \|Y\| mod 6 |
| --- | --- | --- | --- | --- | --- | --- |
| (α) | τ(n) | n ≢ 2 mod 3 | (−1)^{⌊n/3⌋} | −(10b + 7) | 2a + 8b + 7 | 2n − 1 |
| (α) | −τ(n − 2) | n ≢ 1 mod 3 | −(−1)^{⌊(n−2)/3⌋} | 10b + 3 | 2a + 8b + 3 | 2n + 1 |
| (β) | τ(n + 1) | n ≢ 1 mod 3 | (−1)^{⌊(n+1)/3⌋} | −(10b + 9) | 2a + 8b + 9 | 2n + 1 |
| (β) | −τ(n − 3) | n ≢ 2 mod 3 | −(−1)^{⌊(n−3)/3⌋} | 10b + 1 | 2a + 8b + 1 | 2n − 1 |

and let Y = ±|Y| with the sign for which Y ≡ 1 mod 6.

*Exponents.* 120·(ab + n/2 + n(n + 2)/6) = 20a² + 20b² + 160ab + 140a + 140b + 120 = 5(2a + 8b + 7)² − 3(10b + 7)² + 22, and in the same way 120·(ab + n/2 + n(n − 2)/6) = 5(2a + 8b + 3)² − 3(10b + 3)² + 22, 120·(ab + (n + 1)/2 + (n + 1)(n + 3)/6) = 5(2a + 8b + 9)² − 3(10b + 9)² + 118, 120·(ab + (n + 1)/2 + (n − 1)(n − 3)/6) = 5(2a + 8b + 1)² − 3(10b + 1)² + 118. These are the exponents of the cone sums (22 = 3·9 − 5; 118 = 120 + 3 − 5, the factor Q of (β)).

*The cone.* In every row |Y| − |X| = 2(a − b). So a ≥ b is |X| ≤ |Y|, and a = b is the edge |X| = |Y|: the weights 2 and 1 are twice the weights 1 and ½.

*One to one.* In every row X ≡ α₀ mod 10, and |Y| ≡ ±1 mod 6 exactly for the residues of n for which the term is not zero (the excluded residue gives |Y| ≡ 3). Conversely let (X, Y) be a point of the cone. If X > 0 take the second (fourth) row with b = (X − α₀)/10, if X < 0 the first (third) row with b = (−X − 10 + α₀)/10; in both cases b ≥ 0, and a = (|Y| − |X|)/2 + b is an integer (X and Y are odd) with a ≥ b. Then |Y| ≡ ±1 mod 6 forces the residue of n to be one for which the term is not zero.

*Signs.* With 2a + 8b = 2n + 6b − 2 one finds ν, and n′ = b for X > 0, n′ = −b − 1 for X < 0:

| row | n | ν | (−1)^{ν+n′} | sign of the term |
| --- | --- | --- | --- | --- |
| 1 | 3k + 1 | k + b + 1 | (−1)ᵏ | (−1)ᵏ |
| 1 | 3k | −(k + b + 1) | (−1)ᵏ | (−1)ᵏ |
| 2 | 3k | k + b | (−1)ᵏ | −(−1)^{k−1} = (−1)ᵏ |
| 2 | 3k + 2 | −(k + b + 1) | (−1)^{k+1} | −(−1)ᵏ = (−1)^{k+1} |
| 3 | 3k | k + b + 1 | (−1)ᵏ | (−1)ᵏ |
| 3 | 3k + 2 | −(k + b + 2) | (−1)^{k+1} | (−1)^{k+1} |
| 4 | 3k + 1 | k + b | (−1)ᵏ | −(−1)^{k−1} = (−1)ᵏ |
| 4 | 3k | −(k + b) | (−1)ᵏ | −(−1)^{k−1} = (−1)ᵏ |

(for example row 1, n = 3k + 1: |Y| = 2n + 6b + 5 = 6(k + b + 1) + 1, so Y = |Y| and ν = k + b + 1). So the two sums agree term by term with twice the cone sums. ∎

**Proof of Theorem 144.** By Lemma P128 (ii) and Lemma P127 (ii),

    G_{i+2} = Σ_l x_{i+2+l}/(Q)_l = Q^{i+2}·Σ_l Q^l·x_{i+l}/(Q)_l + 2Q^{i+2}(Q)_i·Σ_l Q^l·[i + l; l]·φ_{i+l}(1).

In the first sum Q^l = 1 − (1 − Q^l), so it is G_i − G_{i+1}. The second sum is Q^{−i}·Σ_{m≥i} [m; i]Q^mφ_m(1) = 1 by Lemma P127 (iii). Hence G_{i+2} + Q^{i+2}G_{i+1} − Q^{i+2}G_i = 2Q^{i+2}(Q)_i for every i ≥ 0. By Lemma P129 with v = ỹ and c = −2, ỹ_{κ+2} = Q^{κ+2}(ỹ_κ + 2) + Q·ỹ_{κ+1}, so −½ỹ_κ satisfies the three-term relation of the lattice values. By Lemma P130, −½ỹ₀ = −P₁ = u₀ and −½ỹ₁ = −Q·P₃ = u₋₁. ∎

*What the proof uses.* The Jacobi triple product and Euler's pentagonal number theorem (through Lemmas P123, P126), the q-binomial theorem, the q-Mehler formula (proved above), and the definition of the cone sums. It does not use Theorem 103 of v96 (u₀ = −P₁ for the lattice values defined through Ĝ), Lemma P80 of v102, or any Bailey pair.

**Corollary 25 (proved, given Lemma P80 of v102).** For every κ ≥ 0,

    Q^κ·(Q)∞·Σ_{n≥1} γ_n·(Qⁿ/(Q)_{κ+n} − 1/(Q)_{κ−n}) = −ỹ_κ = −Q^{κ/2}·Σ_{m=0}^{κ} [κ; m]·Σ_{n≥1} γ_n·Q^{n/2}·θ_{n+κ−2m}

(1/(Q)_N = 0 for N < 0). For κ = 0: (Q)∞·Σ_{n≥1} γ_n Qⁿ/(Q)_n = −Σ_{n≥1} γ_n Q^{n/2}θ_n = −2P₁.

*Proof.* Lemma P80 of v102 says 2Qᵏu_k/(Q)∞ = [Σ_{a,B≥1} − Σ_{a,B≤0}] Q^{aB}/(Q)_{a+B−k−1} for the lattice values u_k = Ĝ(−Qᵏ), which satisfy u₀ = −P₁, u₋₁ = −Q·P₃ (Theorem 103 of v96) and the three-term relation. On the diagonals a + B − 1 = ±n the sums of Q^{aB} are Qⁿγ_n and γ_n (v102 §2 Remark 3). The right side is Theorem 144 with Lemma P123. ∎

---

## 5. Numerics

`psi_star/v149/proof.py` (python-flint, exact; 4 seconds; `python3 proof.py 300 40`, 14 seconds, `run_log_300.txt`). Every step of the proof is checked separately.

| Part | What | Range |
| --- | --- | --- |
| 1 | Lemma P126 (i) against the product; (ii) from the coefficients of Θ | \|r\| ≤ 16 below Q⁴⁶; m ≤ 12, N ≤ 40 |
| 2 | (C), as polynomial identities | m, j ≤ 15 |
| 3 | Lemma P127 (i) from the definition; (ii) | m ≤ 8; m ≤ 64, below Q¹⁶⁰ (m ≤ 80 below Q³⁰⁰) |
| 4 | Lemma P127 (iii) | i ≤ 12, below Q⁶⁴ (Q⁸⁰) |
| 5 | Lemma P128 (i) at t = s, u = sw | wⁱz^r, i ≤ 4, \|r\| ≤ 6, below s²⁶ |
| 6 | Lemma P129, both formulas, random v₀, v₁, c | κ ≤ 14 |
| 7 | Lemma P128 (ii); the relation for G_i | i ≤ 24, below Q⁶⁴ (i ≤ 40, below Q⁸⁰) |
| 8 | Lemma P130: the points, signs and weights, one by one | exponents < 400: 872 points |
| 9 | Theorem 144 against the lattice values from the cone sums | κ ≤ 24 below Q¹⁶⁰; κ ≤ 40 below Q³⁰⁰ |
| 10 | Corollary 25 | κ ≤ 12, below Q³⁰⁰ |
| 11 | §6 Remark 2 | m ≤ 8 |

---

## 6. Remarks

1. **What did not work, and what was not needed.**

   | # | What was tried | Outcome | What it means |
   | --- | --- | --- | --- |
   | (i) | To prove Σ_n γ_n d_n = 0 for a given sequence d from L(x) = x²L(Qx) + x(1 + x)/(1 − x) alone: write Σ_n d_n ζⁿ = ζ²g(ζ) − g(Qζ) + c₀ + c₁ζ, then Σ_n γ_n d_n = 2g(1) + c₁ | The decaying solution is g_n = Σ_{i≥0} Q^{i(n+1+i)}d_{n+2+2i}, and 2g(1) + c₁ is the sum Σ_n γ_n d_n regrouped; the other solution has g_n of order Q^{−n²/4} | The functional equation of L by itself is a tautology. It helps only where g is known in closed form, as in Lemma P127 (ii), where g is ζ^m·Σ_j φ_{m,j}ζ^{2j} |
   | (ii) | To get Theorem 144 from Lemma P80 of v102 in one step: with x = sz the difference of the two formulas for the generating function is CT_x[L(x)·N(x)/D(x)] = 0, N = (Q/x)∞(wx)∞ − (x)∞(Qw/x)∞ − (x²/Q)∞(Q/x²)∞, D = (x)∞(Q/x)∞(wx)∞(Qw/x)∞ | Not proved directly. The three terms of N/D have three different multipliers under x → Qx, and N/D has poles at x = 1 and x = Q, on the edge of the annulus | This identity is now Corollary 25, a consequence. As a route to the theorem it is closed |
   | (iii) | To avoid (α), (β): fix the solution of the relation for G_i by its size as i → ∞ | A solution g of g_{i+2} = −Q^{i+2}(g_{i+1} − g_i) that is not zero has min(ord g_i, ord g_{i+1}) between about i²/4 and i²/2 (derivation), so all solutions of the full relation agree to that order | Two starting values are needed; size alone does not give them unless the difference is shown to be O(Q^{i²/2 + ci}), which is no easier |
   | (iv) | For (α), (β): the automorphism (a, b) → (−b, a + 8b) of a² + 8ab + b², expected in v148 §3 | Not needed: the symmetry a ↔ b of the summand already folds the quadrant onto the cone | The cone |X| ≤ |Y| with half weights on the edge is the quadrant a, b ≥ 0 seen modulo a ↔ b |
   | (v) | A closed form for the coefficients X_m = x_m/(Q)_m of L(sz) + L(s/z) in the q-Hermite polynomials | They are series, not polynomials (X₀ = −2Q − 2Q² + 2Q³ + 4Q⁵ − …); Remark 2 gives one form | The two-term recurrence, not a closed form, is what the proof uses |

2. **A second form of x_m (derivation; checked for m ≤ 8).** Iterating γ_{m+2j} = Q^{jm+j(j−1)}γ_m + 2Σ_{i=0}^{j−1} Q^{i(m+2j−1−i)} and summing the first part by the limit Σ_j (a)_j(1 − aQ^{2j})/((Q)_j(1 − a))·(−1)ʲaʲQ^{j(3j−1)/2} = (aQ)∞ of the ₆φ₅ summation (classical, from memory) at a = Q^m:

       x_m/(Q)_m = Q^m·γ_m·(Q^{m+1})∞ + 2Q^m·Σ_{j≥1} (−1)ʲQ^{j(j+1)/2}·(e_{m,j}/(Q)_m)·Σ_{i=0}^{j−1} Q^{i(m+2j−1−i)}.

   The first term is the summand of the quadrant a, B ≥ 1 of Lemma P80 of v102.
3. **All lattice values from the x_m (proved, given Theorem 144).** By Lemma P129, u_{−κ} = −½·Σ_{i=0}^{κ} [κ; i]·Q^{κ−i}·Σ_{l≥0} x_{i+l}/(Q)_l, with x₀ = Σ_{j≥1} (−1)ʲQ^{j(j+1)/2}(1 + Qʲ)γ_{2j}, x₁ = Q·Σ_{j≥0} (−1)ʲQ^{j(j+1)/2}(1 − Q^{2j+1})γ_{2j+1} and the two-term recurrence.
4. **Observation M33.** With Theorem 144 it is the statement M34 (b) about polynomials: π_κ = Q^{κ/2}·CT[½Θ·E·(S + L(sz) + L(s/z))·H_κ]. The method of §2, §3 would need the moments of S(z) against Θ; they were not computed. In v154 the moments against Θ·E are found directly, term by term (Lemma P145), and the statement is proved (Theorem 149).

---

## 7. Open

1. Observation M33 in the form M34 (b) (Remark 4): done in v154 (Theorem 149, Corollary 29).
2. Observation M32 (b) from the exact dual sequence of Corollary 24 (ii) of v148: the form (Q)∞·Σ_j … below the turn, and what replaces it beyond.
   *Pointer (6 Dec 2026, Claude Opus; not tried).* Chen–Yin, arXiv:2610.00967, Lemma 2.5 (after Lovejoy, *Lacunary partition functions*, 2002, Lemma 10): the Bailey pair relative to 1 with constant β_n = −1 (n ≥ 1) has α_n = q^{2n²−n}(1 − q^{2n})·T_n(q) with the partial pentagonal sums T_n = Σ_{t=−n}^{n−1}(−1)ᵗq^{−(3t²+t)/2}; their Lemma 2.6 turns chain iterates of it into (q)∞ times Andrews–Gordon type multiple sums equal to cone sums with these partial sums inside (checked: `psi_star/v149/check_chen_yin.py`). The remainder c_κ has a constant source (−Q^{κ+2}), and the dual sequence of π̃ has partial pentagonal sums where M32 has (Q)∞ (Observation M35 (a)); so this pair, pushed through the chain relative to 1 and Q, is a candidate for the cut-off piece of M32 for the remainder and for M35 (a). Not compared yet; the normalisations differ (their T_n runs over negative pentagonal exponents times q^{2n²−n}).
3. The sums over the lattice values of Observation M30 with Theorem 144: for k = 2, (★) of v104 as an identity between sums over a, b ≥ 0 and cone sums. The proof of Lemma P130 suggests looking for the same folding there. (Done in v150 for k = 2: Theorem 145; the folding holds for every k, Lemma P134. Done for every k in v151: Theorem 146.)
4. Whether Theorem 144 or the double sum for P₁ is in the literature. No search was made.

## Scripts

`psi_star/v149/proof.py` (the eleven parts of §5), `run_log.txt`, `run_log_300.txt`, `README.md`.
