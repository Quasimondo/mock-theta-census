# Mock theta search: addendum v234 (the amplitude of v231 as a cyclic Rogers–Ramanujan system: a direct proof of its size and of its zeros at z = 1)

Session of 18 Dec 2026 (Claude Fable 5.2 with Mario Klingemann). After `addendum-v233.md`. Task: the open item of v233 §7, a direct proof of the finite identity A(h/m; 1) = 0 for 5 | m, h ≡ ±2 (mod 5); and the zeros of A(h/m; z) for z ≠ 1 (v231 §9).

**Independent check** (Claude Opus, 18 Dec 2026, `psi_star/v234/check_v234.py`, output in `run_log_check_v234.txt`; 10 checks, all passed; own code throughout, nothing from `cyclic.py`). All proofs were read line by line, with the six points of §5 item 7; no gap. By hand: **Lemma P308** (a) (the exponent mr + m(m + 1)/2 and Π(1 + ζ^k y) = 1 + y^m for odd m), (b), (c) (the exponent (j² + 3j + 4)/2 − (j + 2)(j + 3)/2 = −(j + 1)); **Lemma P309** (a), (b), (d) (the ratio −ζ^{−i} of the two coefficients); **Lemma P310**, all four cases with the parities of n, the floors at negative arguments and (m ± 1)/2 ≡ 3, 2 (mod 5) for m ≡ 5 (mod 10); **Theorem 245** (a) (YX = ζXY, X^m = z^m w, Y^m = z^m w², the trace test needing both m | i + 2k and m | i + k, Π² = mΠ), (b), (c) (both directions, w ≠ −½, the degree and constant term of T_m/x), (d) (c_s·c̃_{−s−1} = 1/(zy(1 + y)) for every s, the exponent e = m(m + 1)/2 − mk + k² and the coefficient [m − k; k]_ζ), (e); **Corollary 99** (a)–(e), in (b) the pairing of ρ with m − ρ for real y. Numerically, with my own construction of the amplitude as in v231: **Lemma P308** (a), (c) and **Lemma P309** (d) at 42 cases (7 pairs (m, h), three z on and off the circle, both saddles), defects ≤ 5·10⁻⁴²; **Theorem 245** (b), (d) at 18 random z with |z| up to 4 (not used in v234), both saddles, ≤ 2·10⁻³⁶; (c) as an equivalence at all 44 roots of T_m(x; ζ) for nine pairs (m, h), both saddles: A = 0 exactly where S_m = −w (one of the two saddles at every root, as it must be: when T_m = 0, S_m is an eigenvalue of N), and |A| ≥ 4.7·10⁻³ elsewhere; **Lemma P310** at all 1356 fractions with odd m ≤ 81 (v234: 1165, m ≤ 75); **Corollary 99** (a), (c) at all fractions with odd m ≤ 61 (v234: m ≤ 45 for (a)): |A|² as stated, and the 60 + 60 zeros of A(h/m; 1) and A(h/m; ζ) exactly in the stated classes; **Observation M97** (a) extended to odd m ≤ 41 (v234: m ≤ 27): 4830 roots of T_m(x; ζ)/x, and the zeros of A on |z| = 1 with |w| < 1 are exactly the 56 expected ones (z = 1 for h ≡ ±2, z = ζ for h ≡ ±1, 5 | m), no others. My slips: none in the results; the docstring of the first version announced a test of M97 (b) that the script does not make, removed before the run.

**Labels.** *proved*: a complete argument is written here. *proved, given …*: complete given the named statement. *classical*: in the literature; the reference is named. *numerical*: computed, not proved. *interpretation*: a reading, not a statement with a proof.

**Notation.** m ≥ 1 is odd, ζ a primitive m-th root of unity, z ∈ ℂ^×, x = 1/z. w is a root of w² + w = z^{−m} and y an m-th root of w; then w ≠ 0, −1 and 1 + ζ^k y ≠ 0 for all k (otherwise y^m = −1). w′ = −1 − w is the other root. For the amplitude of Theorem 241 of v231, ζ = e^{2πih/m}, |z| = 1, w is the root in the open unit disc and y its principal m-th root; at z = 1, w = 1/φ = 0.6180…, φ the golden ratio, and y = φ^{−1/m}. [n; k]_q is the Gaussian binomial coefficient (0 unless 0 ≤ k ≤ n). The method is taken from §4 of C. Hakimoglu-Brown, *Three mixed-base Rogers–Ramanujan identities of modulus thirteen*, hexagon:2612.02952v1 (read on 18 Dec 2026, `docs/library.md`).

---

## 0. Summary

The amplitude of Theorem 241 is A = W₀, where

    c₀ = 1,   c_{r+1} = c_r·z·y·ζ^{r+1}(1 + ζ^{r+1}y),        W_j = Σ_{r mod m} c_r ζ^{jr}        (so W_j = A(h/m; zζ^j)).

1. **The system (Lemma P308; proved).** c_r has period m, and this is the saddle equation w² + w = z^{−m}. The numbers V_j = (zy)^j ζ^{j(j+1)/2} W_j satisfy the Rogers–Ramanujan recurrence at the root of unity ζ^{−1},

       V_j = V_{j+1} + x·ζ^{−(j+1)}·V_{j+2},        V_{j+m} = V_j/(1 + w).

   So the amplitude is the first entry of a solution of that recurrence which is periodic up to the factor 1/(1 + w).

2. **Theorem 245** (proved). Let S_k(x), T_k(x) be the two solutions of P_k = P_{k−1} + x q^{k−1} P_{k−2} with (S_{−1}, S₀) = (0, 1), (T_{−1}, T₀) = (1, 0) (Schur's polynomials with a parameter), at q = ζ, and N = (S_m T_m; S_{m−1} T_{m−1}).
   - tr N = 1, det N = −z^{−m}; the eigenvalues are 1 + w and −w, and (V₀, V₁) is an eigenvector for 1 + w. The solutions of the cyclic system form a line.
   - **Zeros.** For z^m ≠ −4: A = 0 if and only if T_m(1/z; ζ) = 0 and S_m(1/z; ζ) = −w. T_m(x; ζ)/x is a polynomial of degree (m − 1)/2 with constant term 1, so for every h/m the amplitude vanishes for at most (m − 1)/2 values of z.
   - **Product.** A(ζ)·A(ζ^{−1}) = m·(w + S_m(1/z; ζ)) / ((1 + w)·z·y·(1 + y)), both amplitudes with the same z, w, y.
   - **Reflection.** (−z)^j ζ^{−j(j−1)/2} V_{1−j} solves the system of ζ^{−1} at the other saddle w′. Hence W₁(ζ; w) = 0 if and only if W₀(ζ^{−1}; w′) = 0.

3. **Corollary 99** (z = 1; proved, given Lemma P88 of v107, which proves Schur's two identities; the last part also given Theorem 241). With w = 1/φ:

   | | S_m(1; ζ) | T_m(1; ζ) | \|A(h/m; 1)\|²·y(1 + y)/m | \|𝔤A\|/(m/2)^{1/2} |
   |---|---|---|---|---|
   | m ≡ ±1 (mod 5) | 1 | ±ζ^k | 1 | 1 |
   | m ≡ ±2 (mod 5) | 0 | ±ζ^k | w² | 1/φ = 0.61803 |
   | 5 ∣ m, h ≡ ±1 (mod 5) | φ | 0 | √5·w | (√5/φ)^{1/2} = 1.17557 |
   | 5 ∣ m, h ≡ ±2 (mod 5) | −1/φ | 0 | 0 | 0 |

   So A(h/m; 1) = 0 exactly when 5 | m and h ≡ ±2 (mod 5), and |𝔤A| is as in Corollary 98 (a) of v233. This proof is finite: it uses no asymptotics, not the transformation law of ψ₁, ψ₀ (Theorems 16, 17 of the z-family document) and not Theorem 244. Also: A(h/m; ζ) = W₁ = 0 exactly when 5 | m and h ≡ ±1 (mod 5); for 5 ∤ m, |V₁/V₀| = 1/φ (m ≡ ±1) or φ (m ≡ ±2); and with Theorem 241 the nonzero leading sizes of ψ₁ at the odd roots of unity (0.85065, 0.52573, 1 times (π/(mt))^{1/2}e^{π²/(60m²t)}) follow without the transformation law.

4. **Observation M97** (numerical; proved in part in v246, see below). For odd 3 ≤ m ≤ 27 and all h, the zeros of A(h/m; z) on |z| = 1 with |w| < 1 are only the two families of item 3: z = 1 and z = ζ, both with 5 | m. For odd m ≤ 99 and z = ζ^j, W_j vanishes only for j = 0, 1 as in item 3. Proved in `docs/addendum-v246.md` (Gemini Neon, 20 Dec 2026; checked by the second instance) for every odd prime power m (Theorem 267), for m = 3p^a and m = 5p^a with p ≥ 7 (Theorem 268; for 3p^a part (b) by Theorem 268 (1)), (b) for every m with 5 ∤ m (Theorem 268 (1)), and for all odd m ≤ 501 by finite-field certificates (Corollary 109; the second instance's check extends the certificates to m ≤ 1001); open for the other composite m.

What this settles: the direct proof asked for in v233 §7 item 1; the size of the amplitude without the classical laws; and for z ≠ 1 an exact criterion, with a finite bound on the number of zeros. What it does not settle: a proof that there are no further zeros on the unit circle (item 4 is numerical).

---

## 1. The cyclic system

**Lemma P308 (the system; proved).** With the notation above:

(a) c_{r+m} = c_r for all r ∈ ℤ (c_r for r < 0 by the recurrence backwards; all factors are nonzero).

(b) W_j = z·y·ζ^{j+1}·W_{j+1} + z·y²·ζ^{j+2}·W_{j+2} for j ∈ ℤ/m, and W is not the zero vector.

(c) V_j = (zy)^j ζ^{j(j+1)/2} W_j (j ∈ ℤ) satisfies V_j = V_{j+1} + x·ζ^{−(j+1)}·V_{j+2} and V_{j+m} = μ·V_j with μ = z^m w = 1/(1 + w). (V₀, V₁) ≠ (0, 0).

(d) U_j = (−z)^j ζ^{−j(j−1)/2} V_{1−j} satisfies U_j = U_{j+1} + x·ζ^{j+1}·U_{j+2} and U_{j+m} = z^m w′·U_j.

*Proof.* (a) The product of the factors z y ζ^k (1 + ζ^k y) over k = r + 1, …, r + m is (zy)^m·ζ^{mr + m(m+1)/2}·Π_{k mod m}(1 + ζ^k y) = z^m w·(1 + y^m) = z^m w(1 + w) = 1: (m + 1)/2 is an integer, and Π_{k mod m}(1 + ζ^k y) = 1 − (−y)^m = 1 + y^m for odd m.

(b) By (a) the sum over a period may be shifted: W_j = Σ_r c_{r+1} ζ^{j(r+1)} = Σ_r c_r ζ^{jr}·ζ^j·z y ζ^{r+1}(1 + ζ^{r+1} y) = z y ζ^{j+1} W_{j+1} + z y² ζ^{j+2} W_{j+2}. W ≠ 0 because c_r = m^{−1} Σ_j W_j ζ^{−jr} and c₀ = 1.

(c) Multiply (b) by (zy)^j ζ^{j(j+1)/2}. Since j(j+1)/2 + j + 1 = (j+1)(j+2)/2, the first term is V_{j+1}. The second is z^{j+1} y^{j+2} ζ^{(j²+3j+4)/2} W_{j+2} = V_{j+2}·z^{−1} ζ^{((j²+3j+4) − (j+2)(j+3))/2} = x ζ^{−(j+1)} V_{j+2}. V_{j+m}/V_j = (zy)^m ζ^{mj + m(m+1)/2} = z^m w, and z^m w(1 + w) = 1. The recurrence determines V_j from V_{j+1}, V_{j+2} and V_{j+2} from V_j, V_{j+1}; so V₀ = V₁ = 0 would give V = 0, W = 0.

(d) (c) at the index 1 − j − 2 = −1 − j reads V_{−1−j} = V_{−j} + x ζ^{j} V_{1−j}, that is V_{1−j} = z ζ^{−j}(V_{−1−j} − V_{−j}). Insert V_{1−j} = (−z)^{−j} ζ^{j(j−1)/2} U_j, V_{−j} = (−z)^{−j−1} ζ^{j(j+1)/2} U_{j+1}, V_{−1−j} = (−z)^{−j−2} ζ^{(j+1)(j+2)/2} U_{j+2} and multiply by (−z)^{j} ζ^{−j(j−1)/2}: U_j = z ζ^{−j}(z^{−2} ζ^{2j+1} U_{j+2} + z^{−1} ζ^{j} U_{j+1}) = U_{j+1} + x ζ^{j+1} U_{j+2}. U_{j+m}/U_j = (−z)^m ζ^{−mj − m(m−1)/2}·μ^{−1} = −z^m(1 + w) = z^m w′. ∎

The recurrence in (d) is the recurrence of (c) with ζ^{−1} in place of ζ, and the factor z^m w′ is the factor of (c) at the other saddle.

**Lemma P309 (the polynomials; proved).** For k ≥ −1 let S_k, T_k ∈ ℤ[q, x] be given by P_k = P_{k−1} + x q^{k−1} P_{k−2} (k ≥ 1), (S_{−1}, S₀) = (0, 1), (T_{−1}, T₀) = (1, 0).

(a) S_k(x) = Σ_{i≥0} x^i q^{i²} [k − i; i]_q and T_k(x) = x·S_{k−1}(xq) = Σ_{i≥0} x^{i+1} q^{i²+i} [k − 1 − i; i]_q (k ≥ 0).

(b) S_k T_{k−1} − S_{k−1} T_k = (−x)^k q^{k(k−1)/2} (k ≥ 0).

(c) At x = 1: S_k = X₀(k), T_k = X₁(k) in the notation of Lemma P88 of v107, that is

    S_k(1) = Σ_n (−1)ⁿ q^{n(5n+1)/2} [k; ⌊(k − 5n)/2⌋]_q,        T_k(1) = Σ_n (−1)ⁿ q^{n(5n−3)/2} [k; ⌊(k − 5n)/2⌋ + 1]_q.

(d) At q = ζ: S_m(x; ζ) + T_{m−1}(x; ζ) = 1 identically in x, and S_m T_{m−1} − S_{m−1} T_m = −x^m.

*Proof.* (a) By [n; i] = [n − 1; i] + q^{n−i}[n − 1; i − 1] with n = k − i: x^i q^{i²}[k − i; i] = x^i q^{i²}[k − 1 − i; i] + x q^{k−1}·x^{i−1} q^{(i−1)²}[k − 2 − (i − 1); i − 1]; the sums over i are S_{k−1} and x q^{k−1} S_{k−2}. The initial values are S₀ = S₁ = 1. x S_{k−1}(xq) satisfies the same recurrence (x q·q^{k−2} = x q^{k−1}) with the values 0, x at k = 0, 1, which are those of T_k. (b) The left side C_k satisfies C_k = −x q^{k−1} C_{k−1} by inserting the recurrence into the first factors, and C₀ = 1. (c) X₀, X₁ satisfy X_s(L + 1) = X_s(L) + q^L X_s(L − 1) (shown in the proof of Lemma P88) with X₀(0) = X₀(1) = 1, X₁(0) = 0, X₁(1) = 1. (d) The coefficient of x^i in S_m is ζ^{i²}[m − i; i]_ζ, in T_{m−1} it is ζ^{i²−i}[m − 1 − i; i − 1]_ζ, both for 1 ≤ i ≤ (m − 1)/2. From [n; k]_q = Π_{l=1}^{k}(1 − q^{n−k+l})/(1 − q^l): [m − i; i]_ζ / [m − 1 − i; i − 1]_ζ = (1 − ζ^{−i})/(1 − ζ^{i}) = −ζ^{−i} (the other factors agree, and no denominator vanishes since i < m). So the two coefficients cancel; the constant terms are 1 and 0. The second identity is (b) at k = m, q = ζ: (−x)^m ζ^{m(m−1)/2} = −x^m. ∎

**Lemma P310 (Schur's polynomials at a root of unity; proved, given Lemma P88 of v107; classical: I. Schur 1917, as quoted by Bowman–Mc Laughlin).** Let ζ be a primitive m-th root of unity, m odd, and for 5 | m let ε = ζ^{m/5}, a primitive fifth root of unity. Then

    S_m(1; ζ) = 1 (m ≡ ±1 mod 5),   0 (m ≡ ±2 mod 5),   −(ε² + ε³) (5 | m);
    T_m(1; ζ) = ±ζ^k for some k (5 ∤ m),   0 (5 | m).

For ζ = e^{2πih/m}: −(ε² + ε³) = −2cos(4πh/5), which is φ for h ≡ ±1 and −1/φ for h ≡ ±2 (mod 5).

*Proof.* At q = ζ, [m; k]_ζ = 0 for 0 < k < m (the factor l = k of the numerator is 1 − ζ^m) and 1 for k = 0, m. In S_m(1) the term n survives only if ⌊(m − 5n)/2⌋ ∈ {0, m}, that is 5n ∈ {m, m − 1, −m, −m − 1}. For m ≡ 1: n = (m − 1)/5, which is even, and the exponent n(5n + 1)/2 = (n/2)·m; the term is 1. For m ≡ 4: n = −(m + 1)/5, even, exponent n(5n + 1)/2 = −(n/2)·m; the term is 1. For m ≡ 2, 3 there is no term. For 5 | m: n = ±m/5, both odd; the terms are −ζ^{(m/5)(m+1)/2} = −ε^{(m+1)/2} and −ζ^{(m/5)(m−1)/2} = −ε^{(m−1)/2}, and (m ± 1)/2 ≡ 3, 2 (mod 5) because m ≡ 5 (mod 10). In T_m(1) the term n survives only if ⌊(m − 5n)/2⌋ ∈ {−1, m − 1}, that is 5n ∈ {m + 2, m + 1, 2 − m, 1 − m}: exactly one n if 5 ∤ m (m ≡ 3, 4, 2, 1 in this order), none if 5 | m. 2cos(2π/5) = 1/φ, 2cos(4π/5) = −φ. ∎

---

## 2. The theorem

Let 𝒜 = X + Y on functions on ℤ/m, (Xf)_j = z y ζ^{j+1} f_{j+1}, (Yf)_j = z y² ζ^{j+2} f_{j+2}. Lemma P308 (b) says 𝒜W = W. Let c̃, W̃_j = Σ_r c̃_r ζ^{−jr} be formed with ζ^{−1} in place of ζ and the same z, w, y; so W̃₀ is the amplitude at ζ^{−1}.

**Theorem 245 (proved).** Let m be odd, ζ, z, w, y as in the notation, N = (S_m T_m; S_{m−1} T_{m−1}) at q = ζ and x = 1/z.

(a) 𝒜^m = 1, and the solutions f of 𝒜f = f form the line ℂ·W.

(b) tr N = 1 and det N = −z^{−m}; the eigenvalues of N are 1 + w and −w = 1 + w′; N·(V₀, V₁)ᵀ = (1 + w)·(V₀, V₁)ᵀ.

(c) Let z^m ≠ −4 (that is w ≠ −½). Then W₀ = 0 if and only if T_m(1/z; ζ) = 0 and S_m(1/z; ζ) = −w. T_m(x; ζ)/x is a polynomial in x of degree (m − 1)/2 with constant term 1.

(d) W₀·W̃₀ = m·(w + S_m(1/z; ζ)) / ((1 + w)·z·y·(1 + y)).

(e) W₁ formed with (ζ, w) vanishes if and only if W₀ formed with (ζ^{−1}, w′) vanishes (z^m ≠ −4; any m-th roots y, y′ of w, w′).

*Proof.* (a) (XYf)_j = z y ζ^{j+1}·z y² ζ^{j+3} f_{j+3} and (YXf)_j = z y² ζ^{j+2}·z y ζ^{j+3} f_{j+3}, so YX = ζ·XY. By the q-binomial theorem (classical), (X + Y)^d = Σ_k [d; k]_ζ X^{d−k} Y^k, hence 𝒜^m = X^m + Y^m. (X^m f)_j = (zy)^m ζ^{mj + m(m+1)/2} f_j = z^m w f_j and (Y^m f)_j = (zy²)^m ζ^{m(j+2) + m(m−1)} f_j = z^m w² f_j, so 𝒜^m = z^m(w + w²) = 1. Let Π = Σ_{d=0}^{m−1} 𝒜^d. Then 𝒜Π = Π and Π² = mΠ, so Π/m is a projector onto the solutions of 𝒜f = f, and their dimension is tr Π/m. (X^i Y^k f)_j = κ·ζ^{(i+k)j} f_{j+i+2k} with κ independent of j. Its trace is zero unless m | i + 2k, and then it is κ·Σ_j ζ^{(i+k)j}, which is zero unless m | i + k. For d = i + k with 0 < d < m this fails, so tr 𝒜^d = 0 and tr Π = m. W is a nonzero solution.

(b) P_k = V_{m−k} satisfies P_k = P_{k−1} + x ζ^{k−1} P_{k−2} by Lemma P308 (c) (ζ^{−(m−k+1)} = ζ^{k−1}), with P₀ = V_m, P_{−1} = V_{m+1}. So V_{m−k} = V_m S_k + V_{m+1} T_k for k ≥ −1, and with V_m = μV₀, V_{m+1} = μV₁:

    V₀ = μ·(S_m V₀ + T_m V₁),        V₁ = μ·(S_{m−1} V₀ + T_{m−1} V₁).        (★)

This is the eigenvector statement, 1/μ = 1 + w, and (V₀, V₁) ≠ 0. Trace and determinant are Lemma P309 (d). The characteristic polynomial λ² − λ − z^{−m} has the roots 1 + w and −w, since (1 + w)² − (1 + w) = w² + w and (−w)² + w = w² + w.

(c) If W₀ = 0, then V₀ = 0 and V₁ ≠ 0; the first line of (★) gives T_m = 0, the second T_{m−1} = 1 + w, so S_m = 1 − T_{m−1} = −w. Conversely, if T_m = 0 and S_m = −w, the first line of (★) is V₀·(1 + w/(1 + w)) = 0, and 1 + 2w ≠ 0. The degree: in Lemma P309 (a) the index i runs to (m − 1)/2, and the top coefficient has [(m − 1)/2; (m − 1)/2] = 1.

(d) By (a), Π = W·λ with a row vector λ, λ𝒜 = λ, λW = m. Put ℓ_k = ζ^k W̃_{−k}. Then (ℓ𝒜)_k = ℓ_{k−1} z y ζ^k + ℓ_{k−2} z y² ζ^k = ζ^k(z y ζ^{k−1} W̃_{1−k} + z y² ζ^{k−2} W̃_{2−k}) = ζ^k W̃_{−k} by Lemma P308 (b) for ζ^{−1} at the index −k. So ℓ𝒜 = ℓ. The left solutions also form a line (same trace), so λ = mℓ/(ℓW) provided ℓW ≠ 0. Now ℓW = Σ_k ζ^k Σ_{r,s} c̃_r c_s ζ^{k(r+s)} = m·Σ_{s mod m} c_s c̃_{−s−1}. For 0 ≤ s < m: c_s = (zy)^s ζ^{s(s+1)/2} Π_{k=1}^{s}(1 + ζ^k y), and from the recurrence of c̃ backwards, c̃_{−s−1} = Π_{k=0}^{s} (z y ζ^k (1 + ζ^k y))^{−1}. The product is 1/(z y (1 + y)) for every s. So ℓW = m²/(z y (1 + y)) ≠ 0 and

    Π₀₀ = W₀·λ₀ = W₀ W̃₀·z y (1 + y)/m.

On the other side Π₀₀ = Σ_d (𝒜^d)₀₀. A word X^i Y^k with i + k = d < m has a diagonal entry only if m | i + 2k, and 0 ≤ i + 2k = d + k < 2m, so i + 2k ∈ {0, m}. For i + 2k = m (k ≥ 1, i = m − 2k ≥ 1): (X^i Y^k)₀₀ = z^{m−k} y^m ζ^{e}, e = i(i + 1)/2 + k(i + 2) + k(k − 1) = m(m + 1)/2 − mk + k² ≡ k² (mod m), with the coefficient [m − k; k]_ζ. So Π₀₀ = 1 + w z^m Σ_{k≥1} x^k ζ^{k²}[m − k; k]_ζ = 1 + μ(S_m(x) − 1) = (w + S_m)/(1 + w).

(e) By Lemma P308 (d), U is a nonzero solution of the recurrence of ζ^{−1} with the factor z^m w′ = 1/(1 + w′). The solutions with this factor are the eigenvectors of the matrix N of ζ^{−1} for the eigenvalue 1 + w′, and they form a line because the two eigenvalues differ. V′ formed with (ζ^{−1}, w′, y′) is one of them by Lemma P308 (c). So U = λV′ with λ ≠ 0, and U₀ = V₁ = z y ζ W₁, V′₀ = W′₀. ∎

---

## 3. The case z = 1

**Corollary 99 (proved, given Lemma P88 of v107; part (e) also given Theorem 241 of v231).** Let m be odd, ζ = e^{2πih/m}, gcd(h, m) = 1, z = 1, w = 1/φ, y = φ^{−1/m}, and A = A(h/m; 1), 𝔤 = 𝔤(y) as in Theorem 241.

(a) |A|² = m·w·(w + S_m(1; ζ))/(y(1 + y)), and w(w + S_m) = 1, w², √5·w, 0 in the four cases of the table of §0.

(b) |𝔤|² = y(1 + y)/2, so |𝔤·A| = (m/2)^{1/2}·(1, 1/φ, (√5/φ)^{1/2}, 0). This is Corollary 98 (a) of v233.

(c) A(h/m; 1) = 0 if and only if 5 | m and h ≡ ±2 (mod 5). A(h/m; ζ) = W₁ = 0 if and only if 5 | m and h ≡ ±1 (mod 5). For 5 | m the matrix N is diagonal.

(d) For 5 ∤ m: V₁/V₀ = (1 + w − S_m)/T_m, of absolute value w = 1/φ for m ≡ ±1 and φ for m ≡ ±2 (mod 5).

(e) (proved, given Theorem 241 of v231.) For odd m with A ≠ 0: |ψ₁(ζe^{−t})| = (π/(mt))^{1/2} e^{π²/(60m²t)}·κ·(1 + O(t)) with κ = (φ/√5)^{1/2} = 0.85065 (m ≡ ±1), κ = (φ/√5)^{1/2}/φ = 0.52573 (m ≡ ±2), κ = 1 (5 | m, h ≡ ±1). These are the nonzero entries of the first column of the table of Theorem 244, now without the transformation law.

*Proof.* (a) y is real, so c̃_r is the complex conjugate of c_r and W̃₀ = conj(W₀). Theorem 245 (d) with z = 1 and 1/(1 + w) = w. The values: w(w + 1) = 1; w·w; w(w + φ) = w² + 1 = 2 − w = √5·w; w(w − 1/φ) = 0. (b) In |𝔤|² = y·Π_{ρ=1}^{m} |(1 + ζ^ρ y)/(1 + ζ^ρ)|^{2ρ/m − 1} the factors ρ and m − ρ (1 ≤ ρ < m) have equal bases, because y is real, and opposite exponents; the factor ρ = m is (1 + y)/2. (c) The first statement is (a) (or Theorem 245 (c) with Lemma P310: for 5 ∤ m, T_m ≠ 0; for 5 | m, T_m = 0 and S_m = −w exactly for h ≡ ±2). For the second, by Theorem 245 (e), W₁ = 0 if and only if W₀(ζ^{−1}; w′) = 0, with w′ = −φ; by Theorem 245 (c) for ζ^{−1} and the root w′ this holds if and only if T_m(1; ζ^{−1}) = 0 and S_m(1; ζ^{−1}) = −w′ = φ, that is 5 | m and h ≡ ±1 by Lemma P310 (S_m(1; ζ^{−1}) = S_m(1; ζ), as cos is even). N diagonal: T_m = 0; and S_{m−1} = 0 follows from the second line of (★), which for h ≡ ±1 is V₁ = μ S_{m−1} V₀ + μ T_{m−1} V₁ with V₁ = 0, V₀ ≠ 0, and for h ≡ ±2 from the same line for the solution at the other saddle (whose V₁ vanishes by Theorem 245 (e), since A(ζ^{−1}; w) = 0, while its V₀ ≠ 0). (d) The first line of (★): (1 + w − S_m)V₀ = T_m V₁; |T_m| = 1; 1 + w − 1 = w and 1 + w = φ. (e) Theorem 241 (a) at z = 1 has α = 0, the exponent V_α(X\*) of v231 equal to π²/60, and β = √5·w; (2π/(m²t·√5w))^{1/2}·(m/2)^{1/2} = (π/(mt))^{1/2}·(φ/√5)^{1/2}, times 1, 1/φ, (√5/φ)^{1/2}; and (φ/√5)^{1/2}·(√5/φ)^{1/2} = 1. ∎

**Observation M97 (numerical; proved in part: for odd prime powers, for 3p^a and 5p^a with p ≥ 7, (b) for 5 ∤ m, and for all odd m ≤ 501, given Theorems 267, 268 and Corollary 109 of `docs/addendum-v246.md`).** (a) For odd 3 ≤ m ≤ 27 and all h prime to m, I computed all roots x of T_m(x; ζ)/x (1356 roots, 50 digits) and tested the second condition of Theorem 245 (c) at those with |x| = 1. With |w| < 1 the zeros of A(h/m; z) on the unit circle are: z = 1 for 5 | m, h ≡ ±2, and z = ζ for 5 | m, h ≡ ±1 (32 zeros for m = 5, 15, 25), and no others. (One more root lies on the circle with |w| = 1, at m = 3, z³ = −1; this is α = ½, outside Theorem 241 (a).) (b) For all 2006 fractions with odd 3 ≤ m ≤ 99 and all j, W_j = A(h/m; ζ^j) vanishes only for j = 0, 1 as in Corollary 99 (c) (344 zeros; the smallest other |W_j| is 0.055; double precision).

---

## 4. Numerics

| check | result |
|---|---|
| Lemma P308 (a)–(c) and (★): 7 pairs (m, h), three z each (two on the circle, one off), both saddles | defects ≤ 7·10⁻²⁸ |
| YX = ζXY, 𝒜^m = 1, rank of 𝒜 − 1 equal to m − 1 (m = 3, 5, 7, 9, 13) | 3·10⁻³³; ranks 2, 4, 6, 8, 12 |
| Π = mWℓ/(ℓW), ℓW = m²/(zy(1 + y)), Π₀₀ = (w + S_m)/(1 + w) | 10⁻³² |
| tr N = 1, det N = −x^m at random complex x, odd m ≤ 41 | 5·10⁻³² |
| S_L(1), T_L(1) against the sums of Lemma P88 at q = 0.37 + 0.21i, L ≤ 60 | 10⁻³⁴ |
| Lemma P310 and N diagonal for 5 ∣ m: all 1165 fractions with odd m ≤ 75 | 2·10⁻²⁵ |
| Corollary 99 (a): all 423 fractions with odd m ≤ 45 | 4·10⁻²⁸ |
| Corollary 99 (b): \|𝔤\|² = y(1 + y)/2 and the four values 1, 0.61803398875, 1.17557050458, 0 | 10⁻³⁰; 40 zeros, all at 5 ∣ m, h ≡ ±2 |
| Theorem 245 (d): 72 cases, both saddles, \|z\| = 1 and not | 7·10⁻³⁰ |
| Theorem 245 (c) against A at the 1356 roots; Observation M97 (a) | agree; 32 zeros |
| Lemma P308 (d) / Theorem 245 (e): proportionality, 7 pairs, three z | 9·10⁻³³ |
| Corollary 99 (c), (d): W₁ = 0 at 40 fractions (5 ∣ m, h ≡ ±1), \|V₁/V₀\| | 10⁻³¹ |
| Observation M97 (b) | 344 zeros, as predicted |

---

## 5. Remarks

1. **Where the method comes from.** §4 of the paper named in the notation treats the leading amplitudes of a double Nahm sum at a root of unity as a solution of a finite cyclic system obtained from the shift equations, shows with the q-binomial theorem that the solutions form a line, and evaluates a norm through the projector and a pairing that telescopes. Lemma P308 (b), Theorem 245 (a) and (d) are that argument for the single sum F(z; q), whose shift equation is F(z) = 1 + zq·F(zq) + zq²·F(zq²). What is different here: the system is of order two, so it reduces to a 2 × 2 matrix N of Schur polynomials, and the evaluation at z = 1 is Schur's (Lemma P310) instead of a symmetry argument. I did not check the paper's own proofs; nothing here depends on them.

2. **Schur's theorem.** (classical: I. Schur, Berliner Sitzungsberichte 1917, not read; quoted in D. Bowman, J. Mc Laughlin, Trans. Amer. Math. Soc. 356 (2004), arXiv:math/0107043, see `docs/library.md`; the repository has its own proofs from Lemma P88 in v169, v170.) Schur evaluated the Rogers–Ramanujan continued fraction K(x) at a primitive m-th root of unity from the same two polynomials: it diverges for 5 | m, and for 5 ∤ m its value is given by m mod 5. Corollary 99 (c), (d) is the same phenomenon: V₀/V₁ is the ratio of two consecutive terms of a solution of the Rogers–Ramanujan recurrence, and for 5 | m the matrix N is diagonal. At x = 1 the matrix N is the matrix T of Lemma P164 of v170, which is evaluated there at the roots of even order in the same way (trace 1, determinant −1, diagonal for 5 | N); Lemma P310 is its counterpart at odd order, and the parameter x is new here. I have not looked for the amplitude formula (a) in the literature.

3. **The two saddles are conjugate** (interpretation). The second eigenvector of N belongs to w′ = −φ, the conjugate of w under √5 → −√5. In the normalisation of Theorem 244 the square of the entry is w(w + S_m)/β with β = (1 + 2w)/(1 + w) = √5·w: this is (5 + √5)/10 = (4/5)sin²(2π/5) for m ≡ ±1 and (5 − √5)/10 = (4/5)sin²(π/5) for m ≡ ±2. The two numbers are conjugate and add up to 1. For 5 | m, √5 lies in ℚ(ζ), and the automorphism also moves h between the classes ±1 and ±2, which exchanges the values 1 and 0.

4. **What rests on what now.** Corollary 98 (a) of v233 (the size and the zeros of 𝔤A) no longer needs Theorems 16, 17 of the z-family document, nor Theorem 244: it is Corollary 99 (a)–(c), and uses only Lemma P88 of v107. Theorem 244 itself (the error O(1), hence the boundedness of ψ₁ at the zeros) still needs the transformation law. Corollary 99 (e) gives the nonzero leading sizes of ψ₁ from Theorem 241 alone.

5. **The threshold rule of v231.** "F(z) grows along the radius exactly for |α| < a₀" was proved up to the zeros of A. By Theorem 245 (c), for each h/m these are at most (m − 1)/2 values of z; on the unit circle only the two families of Corollary 99 (c) were found (Observation M97; proved in v246 for the m listed there, including all odd m ≤ 501).

6. **What did not work, and slips.**

   | what was tried | test and outcome | what it means |
   |---|---|---|
   | The reflection of Lemma P308 (d) without the factor z^j | script check E3: defect 1.99 for z ≠ 1 | the factor is (−z)^j; with it the defect is 9·10⁻³³ |
   | S_{m−1}(1; ζ) = 0 for 5 ∣ m directly from Schur's sum, pairing n with −1 − n | the paired terms have the ratio −ζ^{5M−n−δ} (m = 5M, δ ∈ {0, 1}), not −1 | no termwise cancellation; the vanishing is obtained from the reflection instead |
   | A closed form for \|W₁\|² at z = 1 | the product formula at z = ζ pairs W₁ with W̃₁, which is not its conjugate | only the ratio \|V₁/V₀\| is stated |
   | Listing the unit-circle zeros with the smaller root chosen by \|w\| ≤ \|w′\| | at α = ½ both roots have modulus 1 and the choice is arbitrary | the zero at m = 3 is reported apart |

7. **For the second instance.** (i) Lemma P308 (a): the exponent mr + m(m + 1)/2 and Π(1 + ζ^k y) = 1 + y^m need m odd. (ii) Theorem 245 (a): the trace test uses both m | i + 2k and m | i + k. (iii) Theorem 245 (d): the exponent e ≡ k² (mod m), and the range of k (1 ≤ k ≤ (m − 1)/2). (iv) Lemma P310: the parity of n in each case, and the floor for negative arguments. (v) Corollary 99 (c), second statement: Theorem 245 (c) is applied at ζ^{−1} with the root w′ of modulus > 1; nothing in Theorem 245 uses |w| < 1. (vi) Corollary 99 (b): the product in 𝔤 runs over ρ = 1, …, m.

---

## 6. Open

1. No further zeros of A(h/m; z) on |z| = 1 (Observation M97 (a)); equivalently, for z = ζ^j, that X₀, X₁-type combinations V₀S_k + V₁T_k do not vanish for 1 < k < m. Answered in part in `addendum-v246.md` (Gemini Neon, 20 Dec 2026): proved for odd prime powers, for 3p^a and 5p^a (p ≥ 7), for z = ζ^j whenever 5 ∤ m, and for all odd m ≤ 501; open for the other composite m.
2. Even m: the system exists (𝒜^m = X^m + Y^m still holds), but Theorem 242 has no saddle term; not looked at.
3. The fixed-z function F(ζ; q) at 5 | m, h ≡ ±1: its leading term vanishes (Corollary 99 (c)); whether it is bounded was not known here (Theorem 244 treats ψ₀(q) = qF(q; q), where z moves with q). Answered in `addendum-v237.md` (Gemini Neon, 18 Dec 2026): it is not bounded; F(ζ; ζe^{−t}) = (2πm²t/β)^{1/2}e^{π²/(60m²t)}·(𝔤(y)/m²)·(z·dA/dz)(ζ) + O(t·e^{π²/(60m²t)}), with |…| = (πt/(5m))^{1/2}φ^{1/m}|S_{m−1}′(1; ζ)|e^{π²/(60m²t)}; proved to be nonzero for m = 5, numerically for 5 | m ≤ 85.
4. Theorem 241 for z = q (ψ₀), as in v233 §7.

## Scripts

`psi_star/v234/cyclic.py` (mpmath, numpy; 45 seconds; 19 checks), output `run_log.txt`, notes in `README.md`.
