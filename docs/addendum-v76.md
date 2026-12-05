# Mock theta search: addendum v76 (Proposition U of v73 and (I1) of v60 among q-series: the weighted sums on a lattice and their generating functions)

Session of 1 Dec 2026 (Claude Fable 5.2 with Mario Klingemann). Task: the open item "a proof of Proposition U among q-series" (`addendum-v73.md` §6 item 1; still open in v74, v75). Done, and more came out. The sums ν_i, Υ_i of v73 are defined for every integer i and solve one three-term recurrence. Summed over the whole lattice with the weight zⁱ, the weighted sums Υ_i collapse to an Appell–Lerch sum that is a theta quotient, and the coefficients of that quotient are the closed forms (Theorem 72). Proposition U is the case i = 0, 1. The same computation on the half-integer lattice proves the identities (I1) of v59, that is Theorem 43 of v60, which until now was proved only through Theorems 20 and 37 (Theorem 73). No integral is used anywhere in this addendum. Scripts and output are in `psi_star/v76/`.

**Independent check** (Claude Opus, 1 Dec 2026, `psi_star/v77/check_v76_79.py`, own code from the text, numerics at 40 digits at q = 0.25 + 0.2i, z = 0.45 − 0.3i; nothing from the scripts of v76–v79; a spot check). Theorem 72 (a) for ν_i and Υ_i at i = −6 … 6 (to 10⁻⁴⁰, with β_n extended to n < −1 as stated); the generating functions Σ zⁱq^{i(i−1)/2}ν_i = E(z) and Σ zⁱq^{i(i−1)/2}Υ_i = z(q/z;q)∞B(z) (Theorem 72 (c)); Lemma P45 (a). Not checked: Theorem 73 (the half-integer lattice), Lemma P45 (b).

**Stress test, round 9** (Claude Fable 5.2, 1 Dec 2026; report `docs/psi-star-stress-test-v9.md`, on the branch `stress-test-v9` when this was written): Theorems 72, 73 hold exactly as Laurent series for |i|, |I| ≤ 30, and nothing is violated. Finding 4: the condition |q| < |z| < 1 in Theorem 72 (c) and Theorem 73 (b) is only what the proof used; the identities hold on 0 < |z| < 1. For Theorem 72 (c) this is a consequence of what is proved here: by Theorem 72 (a), q^{i(i−1)/2}Υ_i = (q²;q²)∞·Σ_{k ≥ (1−i)/2} (−1)ᵏq^{k²}/(q;q)_{i−1+2k} = O(|q|^{i²/4}) for i → −∞, so the series Σ zⁱq^{i(i−1)/2}Υ_i converges for 0 < |z| < 1; the right side z·(q/z;q)∞·B(z) is holomorphic there (the poles of B at z = qⁿ, n ≥ 1, are zeros of (q/z;q)∞); two holomorphic functions that agree on the annulus agree on the punctured disc. I expect the same for Theorem 73 (b) and did not write the estimate. For the signed sums of v77 (Theorem 74 (a)) the edge |z| = |q| is real, as the report says.

Labels: **proved** (a complete argument is written here; not checked by anyone else), **verified** (exact Laurent series to the stated order, or numerics), **classical**, **derivation**.

Notation. |q| < 1. j(x; q) = (x;q)∞(q/x;q)∞(q;q)∞ = Σ_{k∈ℤ} (−1)ᵏq^{k(k−1)/2}xᵏ (Jacobi), so j(qx; q) = −j(x; q)/x. 1/(q;q)_n = 0 for n < 0. ε = (1, 1, −1, −1), ε′ = (1, −1, −1, 1), both of period 4 and defined for all integers. (E1) Σ_j (−1)ʲq^{j(j−1)/2}yʲ/(q;q)_j = (y;q)∞ and (E2) Σ_m z^m/(q;q)_m = 1/(z;q)∞ (Euler).

*The integer lattice* (v73 with q for Q). For i ∈ ℤ:

  ν_i = Σ_{j≥0} (−1)ʲq^{j²+ij}/(q;q)_j,  Υ_i = Σ_{j≥0} (−1)ʲq^{j²+ij}·β_{j+i−1}/(q;q)_j,

where β_n = Σ_{m=0}^{n} q^{−m(m+1)/2} for n ≥ 0, β₋₁ = 0, and β_{−n−2} = −β_n. This is the sequence on ℤ with β_n − β_{n−1} = q^{−n(n+1)/2} for all n and β₋₁ = 0 (the exponent is invariant under n → −1 − n). For i ≥ 0 only β_n with n ≥ −1 occurs and ν_i, Υ_i are those of v73.

*The half-integer lattice* (v59, v60: the variable t, q = t², Π = (−t;t²)∞, φ = Σ_{n∈ℤ} t^{n²}, A₁, B₁ = Σ ε_m, ε′_m·t^{m(m+1)/2}/(t²;t²)_m, A₀, B₀ = Σ ε′_m, ε_m·t^{m(m−1)/2}/(t²;t²)_m). For I ∈ ℤ:

  𝔑_I = 𝔑(t^{2I+1}) = Σ_{j≥0} (−1)ʲt^{2j²+(2I+1)j}/(t²;t²)_j,  Θ^{(I)} = Σ_{j≥0} (−1)ʲt^{2j²+(2I+1)j}·θ_{j+I}/(t²;t²)_j,

where θ_k = Σ_{|n|≤k} t^{−n²} for k ≥ 0 and θ_{−k−1} = −θ_k: the sequence with θ_k − θ_{k−1} = 2t^{−k²} for all k and θ₋₁ = −θ₀. The left sides of (I1) are Θ₁ = Θ^{(0)} and Θ₂ = t·Θ^{(1)}. (In the base q these are sums of the first kind at the half-integers: 𝔑_I = ν_{I+½}, and ½t^{1/4}θ_k = β_{k−½} satisfies the same difference equation.)

Two Appell–Lerch sums, for z ∉ q^ℤ:

  B(z) = Σ_{r∈ℤ} z^r·q^{r(r+1)/2}/(1 − zq^r),  K(z) = Σ_{r∈ℤ} z^r·t^{r²}·(1 + zq^r)/(1 − zq^r)  (q = t²),

and ϑ(t) = Σ_{b∈ℤ} (−1)ᵇt^{2b²+b} = (t;t²)∞(t⁴;t⁴)∞ (the ϑ of v41, v75).

---

## 0. Summary

1. **Theorem 72 (the integer lattice; proved).** For all i ∈ ℤ:

     ν_i = (q;q²)∞·q^{−i(i−1)/2}·Σ_k (−1)ᵏq^{k²+k}/(q;q)_{i+2k},  Υ_i = (q²;q²)∞·q^{−i(i−1)/2}·Σ_k (−1)ᵏq^{k²}/(q;q)_{i−1+2k}.

   At i = 0, 1 the first pair is Lemma P37 of v73 and the second pair is **Proposition U** of v73: Υ₀ = −(Q²;Q²)∞Q^{1/4}h_o, Υ₁ = (Q²;Q²)∞h′_e. So Proposition U is proved without Theorems 20, 37 and Proposition Q.
2. **Theorem 73 (the half-integer lattice; proved).** For all I ∈ ℤ:

     𝔑(t^{2I+1}) = (t^{−I²}/Π)·Σ_{m≥0} ε′_{I−m}·t^{(I−m)(I−m−1)/2}/(t²;t²)_m,  Θ^{(I)} = (φ·t^{−I²}/Π)·Σ_{m≥0} ε_{I−m}·t^{(I−m)(I−m−1)/2}/(t²;t²)_m.

   At I = 0, 1 the first pair is (P) of v59 and the second pair is (I1) of v59: Θ₁ = φ·B₁/Π, Θ₂ = φ·B₀/Π. So **Theorem 43 of v60** is proved without Theorems 20 and 37.
3. **The mechanism.** For |q| < |z| < 1 (Theorems 72 (c), 73 (c)):

     Σ_{i∈ℤ} zⁱq^{i(i−1)/2}·Υ_i = z·(q/z;q)∞·B(z),  Σ_{I∈ℤ} z^I·t^{I²}·Θ^{(I)} = (q/z;q)∞·K(z).

   In the notation of v64 the first is (q/z;q)∞·j(−z; q)·m(−1, q, −z), next to (q/z;q)∞·j(−z; q) for the unweighted sums ν_i. The partial sums β, θ in the weights turn into the geometric series in the denominators of B and K. And B, K are theta quotients (Lemma P45; proved): each has two zeros that a symmetry forces, at z = ±q^{1/2} for B and at z = −1, t for K.
4. **Why v73 did not find it.** There the two identities were attacked one index at a time, which leads to a bilateral sum without such a symmetry. The sum over the lattice index is the one that closes.
5. **The signed weights give a mock object (Remark 3; the same rearrangement, verified to 10⁻¹⁷).** For the sums Ψ_i of v73 with the weights α: Σ_i zⁱq^{i(i−1)/2}Ψ_i = z·(q/z;q)∞·Σ_r z^rq^{r(r+1)/2}/(1 + zq^r), the Appell–Lerch sum at the other sign, which is not a theta quotient. This is the place of X, Y, 𝔐 of v72, v73 in this picture; I have not rederived them from it. The signed weights are treated in v77 (Theorems 74, 75 there; see §3 Remark 3).
6. **Effect on the labels.** Proposition U and Theorem 43 are now proved outright. By the labels of v73, Theorem 65 (the rigid half) then rests on Theorem 37 alone (through Lemma P41). The main theorems are statements about integrals and keep their dependence on Theorems 20, 37, 38.

---

## 1. Two theta quotients

**Lemma P45 (proved).** Let q = t², 0 < |t| < 1. As meromorphic functions of z ∈ ℂ∖{0}:

- (a) B(z) = (q;q)∞(q²;q²)∞·j(qz²; q²)/j(z; q);
- (b) K(z) = c_K·j(−z; q)·j(tz; q)/j(z; q) with c_K = (q;q)∞/((−q;q)²∞(t;t²)²∞).

*Proof.* Both series converge absolutely and locally uniformly on ℂ∖({0} ∪ q^ℤ): for r → +∞ the terms are O(|z|^r|q|^{r²/2}), and for r → −∞ the denominator is of size |zq^r|, which leaves O(|z|^{r−1}|q|^{r(r−1)/2}). The poles are simple, at z = q^{−r}.

(a) Shifting r → r − 1: B(qz) = B(z)/(qz). Replacing r by −1 − r: B(q/z) = −(z²/q)·B(z). At z = ±q^{1/2} the second relation reads B(z) = −B(z), so B(±q^{1/2}) = 0, and by the first relation B vanishes on ±q^{1/2}·q^ℤ. The function f(z) = j(q^{1/2}z; q)·j(−q^{1/2}z; q)/j(z; q) satisfies f(qz) = f(z)/(qz), has simple zeros exactly on ±q^{1/2}q^ℤ and simple poles exactly on q^ℤ. So B/f is holomorphic on ℂ∖{0} and invariant under z → qz, hence bounded, hence constant (its Laurent coefficients c_n satisfy c_n = qⁿc_n). At z → 1: B(z) ~ 1/(1 − z) and f(z) ~ (q^{1/2};q)²∞(−q^{1/2};q)²∞(q;q)²∞/((1 − z)(q;q)³∞) = (q;q²)²∞/((1 − z)(q;q)∞). So B = [(q;q)∞/(q;q²)²∞]·f, and j(q^{1/2}z; q)·j(−q^{1/2}z; q) = (qz²;q²)∞(q/z²;q²)∞(q;q)²∞ = j(qz²; q²)·(q;q)²∞/(q²;q²)∞; with (q;q)∞ = (q;q²)∞(q²;q²)∞ the constant is (q;q)∞(q²;q²)∞.

(b) Shifting r → r − 1: K(qz) = K(z)/(tz). Replacing r by −r: K(1/z) = −K(z). So K(−1) = 0, and K(t) = K(q·t⁻¹) = K(1/t) = −K(t), so K(t) = 0; K vanishes on −q^ℤ and on t·q^ℤ. The function f(z) = j(−z; q)·j(tz; q)/j(z; q) satisfies f(qz) = f(z)/(tz), with simple zeros exactly on −q^ℤ ∪ t·q^ℤ (two disjoint sets) and simple poles on q^ℤ. As in (a), K = c·f. At z → 1: K ~ 2/(1 − z), f ~ j(−1; q)·j(t; q)/((1 − z)(q;q)³∞) with j(−1; q) = 2(−q;q)²∞(q;q)∞ and j(t; q) = (t;q)∞(t;q)∞(q;q)∞ = (t;t²)²∞(q;q)∞. ∎

(The points ±q^{1/2}, −1, t are not in q^ℤ, so the values used are finite. Check: §4 line b, also at a point outside the annulus |q| < |z| < 1.)

*In the notation of v64* (m(x, q, z) = −z·j(z;q)⁻¹·Σ_r (−1)^rq^{r(r+1)/2}z^r/(1 − xzq^r)): B(z) = z⁻¹·j(−z; q)·m(−1, q, −z). With Lemma P46 (a) below, (a) is the evaluation

  m(−1, q, z) = −z·[(q²;q²)∞/(q;q²)∞]·j(qz²; q²)/j(z²; q²),

an odd function of z. Lemma P40 of v73 was this oddness alone.

**Lemma P46 (classical; the products of two theta functions that are needed).**

- (a) j(z; q)·j(−z; q) = (q;q)∞(q;q²)∞·j(z²; q²).
- (b) With q = t²: j(−z; q)·j(tz; q) = ϑ(t)·Σ_{N∈ℤ} ε_N·t^{N(N−1)/2}·z^N and j(z; q)·j(−tz; q) = ϑ(t)·Σ_{N∈ℤ} ε′_N·t^{N(N−1)/2}·z^N.

*Proof.* (a) (z;q)∞(−z;q)∞ = (z²;q²)∞, the same for q/z, and (q;q)²∞ = (q;q)∞(q;q²)∞·(q²;q²)∞. (b) j(−z; q) = Σ_a t^{a(a−1)}z^a and j(tz; q) = Σ_b (−1)ᵇt^{b²}z^b. The coefficient of z^N is c_N = Σ_b (−1)ᵇt^{2b²−(2N−1)b+N(N−1)}. For N = 2M replace b by b + M: the exponent becomes 2b² + b + M(2M − 1), so c_N = (−1)^M·t^{N(N−1)/2}·ϑ(t). For N = 2M + 1 replace b by b + M: the exponent becomes 2b² − b + M(2M + 1), so c_N = (−1)^M·t^{N(N−1)/2}·ϑ(t) (b → −b). And ε_{2M} = ε_{2M+1} = (−1)^M. In the second product the sign is (−1)^a = (−1)^N(−1)ᵇ, and (−1)^Nε_N = ε′_N. ϑ = (t;t⁴)∞(t³;t⁴)∞(t⁴;t⁴)∞ by Jacobi's product. ∎

---

## 2. The integer lattice

**Theorem 72 (proved).**

- (a) For z ≠ 0: Σ_{i∈ℤ} zⁱq^{i(i−1)/2}·ν_i = (q/z;q)∞·j(−z; q). Hence, for all i ∈ ℤ, ν_i = (q;q²)∞·q^{−i(i−1)/2}·Σ_k (−1)ᵏq^{k²+k}/(q;q)_{i+2k}.
- (b) For all i ∈ ℤ: L(Υ)_i := Υ_i − Υ_{i+1} + q^{i+1}Υ_{i+2} = 0, and the same for ν.
- (c) For |q| < |z| < 1: Σ_{i∈ℤ} zⁱq^{i(i−1)/2}·Υ_i = z·(q/z;q)∞·B(z) = (q²;q²)∞·z·j(qz²; q²)/(z;q)∞.
- (d) For all i ∈ ℤ: Υ_i = (q²;q²)∞·q^{−i(i−1)/2}·Σ_k (−1)ᵏq^{k²}/(q;q)_{i−1+2k}.

*Proof.* (a) In the double series put n = i + j: i(i−1)/2 + j² + ij = n(n−1)/2 + j(j+1)/2, so the sum is Σ_n zⁿq^{n(n−1)/2}·Σ_j (−1)ʲq^{j(j+1)/2}z^{−j}/(q;q)_j = j(−z; q)·(q/z;q)∞ by (E1); the double series converges absolutely for every z ≠ 0. Now (q/z;q)∞ = j(z; q)/((z;q)∞(q;q)∞), and by Lemma P46 (a) the sum is (q;q²)∞·j(z²; q²)/(z;q)∞ = (q;q²)∞·Σ_k (−1)ᵏq^{k²−k}z^{2k}·Σ_m z^m/(q;q)_m for |z| < 1. Compare the coefficients of zⁱ and replace k by −k.

(b) The computation of Lemma P38 (i) of v73 uses only the difference equation of the weights, which now holds for all n ∈ ℤ, and no restriction on i.

(c) Put n = i + j − 1 ∈ ℤ: i(i−1)/2 + j² + ij = n(n+1)/2 + j(j+1)/2. So formally

  Σ_i zⁱq^{i(i−1)/2}Υ_i = z·[Σ_{n∈ℤ} zⁿq^{n(n+1)/2}β_n]·[Σ_j (−1)ʲq^{j(j+1)/2}z^{−j}/(q;q)_j] = z·(q/z;q)∞·Σ_{n∈ℤ} zⁿq^{n(n+1)/2}β_n.

Convergence: for n ≥ 0, q^{n(n+1)/2}β_n = Σ_{m=0}^{n} q^{(n−m)(n+m+1)/2} is bounded by Σ_{r≥0} |q|^{r(r+1)/2}; for n = −N − 2 with N ≥ 0, q^{n(n+1)/2}β_n = −Σ_{m=0}^{N} q^{(N+1)(N+2)/2−m(m+1)/2} = O(|q|^{N+1}), since the exponents are (N + 1) + s(2N + 1 − s)/2 with s = N − m. So the n-series converges absolutely exactly for |q| < |z| < 1, the j-series for every z ≠ 0, and the rearrangement is justified there.

The n-series is B(z). For n ≥ 0 write n = m + r with r ≥ 0: Σ_{r,m≥0} z^{m+r}q^{r(r+1)/2+rm} = Σ_{r≥0} z^rq^{r(r+1)/2}/(1 − zq^r). For n = −N − 2 write N + 1 = m + r with r ≥ 1, m ≥ 0: the exponent is r(r+1)/2 + rm, and −Σ_{r≥1,m≥0} z^{−m−r−1}q^{r(r+1)/2+rm} = −z⁻¹·Σ_{r≥1} z^{−r}q^{r(r+1)/2}/(1 − q^r/z); with r → −r each term becomes z^rq^{r(r+1)/2}/(1 − zq^r), r ≤ −1. (The geometric series converge because |q| < |z| < 1.) So Σ_n zⁿq^{n(n+1)/2}β_n = B(z).

By Lemma P45 (a), z·(q/z;q)∞·B(z) = z·(q;q)∞(q²;q²)∞·j(qz²; q²)·(q/z;q)∞/j(z; q) = (q²;q²)∞·z·j(qz²; q²)/(z;q)∞.

(d) j(qz²; q²) = Σ_k (−1)ᵏq^{k²}z^{2k}. For |q| < |z| < 1 the right side of (c) is (q²;q²)∞·Σ_{k∈ℤ, m≥0} (−1)ᵏq^{k²}z^{2k+m+1}/(q;q)_m, a convergent Laurent series; so is the left side. Their coefficients agree: q^{i(i−1)/2}Υ_i = (q²;q²)∞·Σ_k (−1)ᵏq^{k²}/(q;q)_{i−1−2k}; replace k by −k. This holds for each q with 0 < |q| < 1, hence as an identity of Laurent series in q. ∎

**Corollary (Lemma P37 and Proposition U of v73; proved).** With the frame of v72, h_e = Σ_k (−1)ᵏQ^{k²+k}/(Q;Q)_{2k}, Q^{−1/4}h′_o = Σ_k (−1)ᵏQ^{k²+k}/(Q;Q)_{2k+1}, Q^{1/4}h_o = Σ_k (−1)ᵏQ^{(k+1)²}/(Q;Q)_{2k+1}, h′_e = Σ_k (−1)ᵏQ^{k²}/(Q;Q)_{2k}:

  ν₀ = (Q;Q²)∞h_e,  ν₁ = (Q;Q²)∞Q^{−1/4}h′_o,  Υ₀ = −(Q²;Q²)∞Q^{1/4}h_o,  Υ₁ = (Q²;Q²)∞h′_e.

(Theorem 72 (a), (d) at i = 0, 1; in Υ₀ the sum starts at k = 1.)

*Remarks.*

1. **One complex solution.** Let g_i = q^{−i²/4}·(−i)ⁱ·H_q(i·q^{(1−i)/2}) with H_q(ζ) = Σ_m ζ^mq^{m²/4}/(q;q)_m (i in the base is the imaginary unit, in the exponent the index). By H_q(ζ) − H_q(ζq) = ζq^{1/4}H_q(ζq^{1/2}), g solves L(g) = 0. Theorem 72 says ν_i = (q;q²)∞·Re g_i and Υ_i = −q^{1/4}(q²;q²)∞·Im g_i, real and imaginary part taken with q and q^{1/4} treated as real. The unweighted sum and the sum with the partial theta weights are the two real forms of one solution; the frame h_e ± i·h_o, h′_e ± i·h′_o of v72 is g₀ and g₁.
2. **What the earlier proof used.** Lemma P38 (iii) of v73 gives one relation between Υ₀, Υ₁ (the Casoratian with ν) from the behaviour at i → +∞. A second relation cannot be read off there, because the solution ν is smaller than every correction. The generating function over all of ℤ contains both relations: the residue at z = 1 is the Casoratian, and the zeros at z = ±q^{1/2} are the second relation.

---

## 3. The half-integer lattice

**Theorem 73 (proved).** Let q = t².

- (a) For z ≠ 0: Σ_{I∈ℤ} z^I·t^{I²}·𝔑_I = (q/z;q)∞·j(−tz; q). Hence, for all I ∈ ℤ, 𝔑(t^{2I+1}) = (t^{−I²}/Π)·Σ_{m≥0} ε′_{I−m}·t^{(I−m)(I−m−1)/2}/(t²;t²)_m.
- (b) For |q| < |z| < 1: Σ_{I∈ℤ} z^I·t^{I²}·Θ^{(I)} = (q/z;q)∞·K(z).
- (c) For all I ∈ ℤ: Θ^{(I)} = (φ·t^{−I²}/Π)·Σ_{m≥0} ε_{I−m}·t^{(I−m)(I−m−1)/2}/(t²;t²)_m.

*Proof.* (a) With k = I + j: I² + 2j² + (2I + 1)j = k² + j² + j. So the sum is Σ_k z^kt^{k²}·Σ_j (−1)ʲq^{j(j+1)/2}z^{−j}/(q;q)_j = j(−tz; q)·(q/z;q)∞. By Lemma P46 (b) this is [ϑ/(q;q)∞]·Σ_N ε′_Nt^{N(N−1)/2}z^N/(z;q)∞, and ϑ/(q;q)∞ = (t;t²)∞(−t²;t²)∞ = 1/Π (Euler: (t;t²)∞(−t;t²)∞(−t²;t²)∞ = 1). Compare coefficients, with (E2).

(b) The same substitution gives Σ_I z^It^{I²}Θ^{(I)} = (q/z;q)∞·Σ_{k∈ℤ} z^kt^{k²}θ_k. For k ≥ 0, t^{k²}θ_k = Σ_{|n|≤k} t^{k²−n²} is bounded; for k = −K − 1, t^{k²}θ_k = −t^{(K+1)²}θ_K = O(|t|^{2K+1}). So the k-series converges absolutely for |q| < |z| < 1. For k ≥ 0 put r = k − |n| ≥ 0 in t^{k²}θ_k = Σ_{|n|≤k} t^{k²−n²}: k² − n² = r² + 2r|n|, so Σ_{k≥0} z^kt^{k²}θ_k = Σ_{r≥0} z^rt^{r²}·[1 + 2Σ_{n≥1} zⁿq^{rn}] = Σ_{r≥0} z^rt^{r²}(1 + zq^r)/(1 − zq^r). For k = −K − 1 put r = K + 1 − |n| ≥ 1: the sum is −Σ_{r≥1} z^{−r}t^{r²}·[1 + 2Σ_{n≥1} z^{−n}q^{rn}] = −Σ_{r≥1} z^{−r}t^{r²}(1 + q^r/z)/(1 − q^r/z), and r → −r turns each term into z^rt^{r²}(1 + zq^r)/(1 − zq^r). (The geometric series converge because |q| < |z| < 1.) So the k-series is K(z).

(c) By Lemma P45 (b) and Lemma P46 (b), (q/z;q)∞·K(z) = [c_K/(q;q)∞]·j(−z; q)j(tz; q)/(z;q)∞ = [c_K·ϑ/(q;q)∞]·Σ_N ε_Nt^{N(N−1)/2}z^N/(z;q)∞, and

  c_K·ϑ/(q;q)∞ = (t⁴;t⁴)∞/((−t²;t²)²∞(t;t²)∞) = (t²;t²)∞/((−t²;t²)∞(t;t²)∞) = (t²;t²)∞(−t;t²)∞ = φ/Π.

Compare the coefficients of z^I in the annulus. ∎

**Corollary ((P) and (I1) of v59; Theorem 43 of v60; proved).** 𝔑(t) = A₁/Π, 𝔑(t³) = −t⁻¹A₀/Π, and

  Θ₁ = Σ_j (−1)ʲt^{2j²+j}θ_j/(t²;t²)_j = φ·B₁/Π,  Θ₂ = Σ_j (−1)ʲt^{2j²+3j+1}θ_{j+1}/(t²;t²)_j = φ·B₀/Π.

(I = 0: ε′_{−m} = ε_m and ε_{−m} = ε′_m, exponent m(m+1)/2. I = 1: ε′_{1−m} = −ε′_m and ε_{1−m} = ε_m, exponent m(m−1)/2, and the factor t⁻¹.)

*Remarks.*

1. **Relation to v60, v61.** (P) was proved in v60 by Gaussian binomial sums; this is a second proof. (I1) was proved in v60 by comparing two formulas for the same state integrals (Theorems 20 and 37); the proof above uses neither. v61 §1 noted in a parenthesis that the sequence with the shifted weights θ_{j+i} solves the recurrence without a source, and identified it through Theorem 43 (as a derivation, not checked there); (c) is that statement for all I, proved directly.
2. **The two lattices.** On a lattice c + ℤ the same rearrangement leads to Σ_r z^rq^{r(r+1)/2+cr}/(1 − zq^r) (up to the choice of the constant in the weights). For c = 0 and, after symmetrising, c = ½ a reflection of r fixes this sum up to a sign and forces the zeros used in Lemma P45. For other c I see no such symmetry and expect a proper Appell–Lerch sum (not examined).
3. **The signed weights (derivation; verified).** Let α_n = Σ_{m=0}^{n} (−1)^mq^{−m(m+1)/2}, α₋₁ = 0, α_{−n−2} = α_n, and Ψ_i = Σ_j (−1)ʲq^{j²+ij}α_{j+i−1}/(q;q)_j for i ∈ ℤ (the Ψ_i of v73 for i ≥ 0; not the Ψ₁, Ψ₀ of v72). The steps of Theorem 72 (c) give, for |q| < |z| < 1,

     Σ_{i∈ℤ} zⁱq^{i(i−1)/2}·Ψ_i = z·(q/z;q)∞·Σ_{r∈ℤ} z^rq^{r(r+1)/2}/(1 + zq^r).

   The sum on the right is z⁻¹·j(−z; q)·m(1, q, −z) with m as in v64. So the three generating functions are

     Σ_i zⁱq^{i(i−1)/2}·(ν_i, Υ_i, Ψ_i) = (q/z;q)∞·j(−z; q)·(1, m(−1, q, −z), m(1, q, −z)),

   the first for z ≠ 0, the other two for |q| < |z| < 1. The sum with x = 1 has no reflection that forces zeros, its poles at z = −q^{−r} are not cancelled, and the two Laurent expansions on the two sides of a pole differ: that is the source term L(Ψ)_i = −2(−1)ⁱq^{−i(i+1)/2}(−q;q)∞ of Lemma P38 (i), which holds for all i ∈ ℤ. Checked numerically (§4 line c). Theorem 66 and Lemma P39 of v73 should follow from this generating function by known properties of m(1, q, z); not done here. v77 gives m(1, q, −z) = 𝔪(q) − [J₁³/(4ψ²)]·j(z;q)²/j(−z;q)² (Theorem 74 there), and the canonical other side of ψ₁\*, ψ₀\* has the generating function with the modular constant φ_ev/(4J₁³) in place of 𝔪 (Theorem 75 there, given Theorem 66 of v73). Theorem 66 and Lemma P39 are not rederived there.

---

## 4. Numerics (`psi_star/v76/run_log.txt`)

| line | statement | result |
|---|---|---|
| a | integer lattice: Theorem 72 (a), (d) for −6 ≤ i ≤ 8; Proposition U in the form of v73; exact Laurent series in q | true to q¹⁶⁰ |
| a | half-integer lattice: Theorem 73 (a), (c) for −6 ≤ I ≤ 8; (P) and (I1) in the form of v59; exact Laurent series in t | true to t¹⁶⁰ |
| b | Lemma P45 (a), (b), the symmetries of B, K and the closed form of m(−1, q, z) at (t, z) = (0.55, 0.6 + 0.2i), (0.3 + 0.5i, −0.5 + 0.3i), (−0.2 + 0.6i, 1.7 − 0.4i) | ≤ 6·10⁻³⁰ |
| b | Theorem 72 (c), 73 (b) at t = 0.45, z = 0.45 + 0.2i: the sums over −22 ≤ i < 110 of the series as defined (120 digits) against the closed forms | ≤ 3·10⁻³¹ |
| c | Remark 3 at q = 0.1, z = 0.3 + 0.1i: the sum over −34 ≤ i < 40 (700 digits, because Ψ_i for negative i is a difference of terms of size q^{−i²/2}) | 5·10⁻¹⁸, the size of the omitted tail |
| c | L(Ψ)_i = −2(−1)ⁱq^{−i(i+1)/2}(−q;q)∞ for −8 ≤ i < 8 | exact at 700 digits |

First coefficients: Υ₁ = 1 − q − 2q² − q³ − q⁴ + q⁵ + q⁶ + 3q⁷ + 3q⁸ + …; Θ₁ = 1 − 2t² − t³ − 2t⁴ − t⁵ − t⁷ + t⁹ + 3t¹⁰ + ….

---

## 5. Open items

1. The signed weights: derive Lemma P39 and Theorem 66 of v73 (and (I2) of v59, proved in v61) from the generating function of Remark 3. This would give the Q-side of v73 one source. Treated in v77 (Theorems 74, 75 there; see §3 Remark 3), but Theorem 66 and Lemma P39 are not rederived there.
2. Other lattices c + ℤ (Remark 2), and the same method for the sums of v55 at general a.
3. Unchanged: whether another principle fixes the bilateral sum below the axis (v75); the Borel structure of the series of W at R = −1 (v74).
4. An independent check.

## Scripts

`psi_star/v76/lattice.py [a b c] [order]` (a: 1 second; b: 25 seconds; c: 45 seconds), `run_log.txt` (complete output), `README.md`.
