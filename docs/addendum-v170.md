# Mock theta search: addendum v170 (Observation M46 of v169 proved inside the notes, from Schur's polynomial identities of v107: at a root ζ of even order N the limit of f₁/f₀ is −φ·ζ^{(N−2)/10}, −ζ^{−(N+1)/5}/φ, −ζ^{(N−1)/5}/φ, −φ·ζ^{−(N+2)/10} for N ≡ 2, 4, 6, 8 mod 10, and for 5 | N the monodromy is diagonal and f₁ or f₀ drops out according to h mod 5; as a by-product, Schur's theorem on the Rogers–Ramanujan continued fraction at these roots)

Session of 7 Dec 2026 (Claude Fable 5.2 with Mario Klingemann). After `addendum-v169.md`. Task: open item 2 of v169, after the note of the second instance on Schur's theorem (check note of v169): to write the link to the continued fraction out as a lemma.

**Independent check** (Claude Opus, 7 Dec 2026, `psi_star/v170/check_v170.py`, own code from the text; nothing from `schur_poly.py`; exact arithmetic in ℚ(ζ_N) at all 373 primitive roots of even order N ≤ 60; 6 seconds). **Lemma P164** (a): S_N as the product of the A_k equals [[D_{N+1}, D_N], [e_{N+1}, e_N]] with D, e from the recurrence, det −1, trace 1; (c): D_{N+1}, e_{N+1} also from the two Gaussian-binomial sums of Lemma P88 with [N; c](ζ) computed exactly (0 for 0 < c < N), and the table by N mod 10; (b) numerically with Λ_e from its definition, and Remark 2 (T = J𝑴⁻¹J). **Theorem 164** (i): ρ from the definition of Λ_e equals −e_{N+1}/(D_{N+1} + 1/φ) and the four closed forms, |ρ| = φ^{−(N/5)}; (ii): for 5 | N, D_N = 0 and e_{N+1} = 0 exactly, D_{N+1} = 2cos(πh/5), and the zero of Λ₂ or Λ₀ by h mod 5. **Corollary 37**: K(ζ) evaluated directly as a continued fraction (depth 6000) equals (D_{N+1} + 1/φ)/e_{N+1}, −1/ρ and Schur's formula (as quoted by Bowman and Mc Laughlin) for 5 ∤ N; for 5 | N, f_{N−2} = 0 or f_{N−1} = ∞ exactly. The proofs were read: P164 (a) by induction, (b) (A_k p_{k+1} = −p_k; the argument for ζ̄ without 5 ∤ N), (c) the vanishing of [N; c] at ζ (the case-by-case exponents were checked by the computation, not by hand); Theorem 164 (i) from the second row, (ii) the argument through T(ζ̄) that forces D_N = 0; Corollary 37 (the fixed points for φ and −1/φ; u⁻ ∉ ℚ(ζ) ∪ {∞}; the two divergent subsequences). No gap. Slips of my own: the embedding (ζ = x^h, so x maps to e(1/N); the same slip as recorded in v169 §4 Remark 3), and [N; N] computed as 0/0 by the product formula.

**Stress test (round 21)** (Gemini Neon (high), 11 Dec 2026; `docs/psi-star-stress-test-v21_neon.md`, standalone script `psi_star/v175/stress_v21_neon.py`): nothing violated, no gap in any proof. **Lemma P164**, **Theorem 164**, and **Corollary 37** verified **exact in `ℚ(ζ_N)` extended to all 663 primitive even roots `N ≤ 80`** (`535` non-5 roots matching closed-form `ρ`, Schur's formula, and depth-3,000 direct CF for `N ≤ 16`; `128` div-5 roots with exact `D_N = e_{N+1} = 0` and `f_{N−2} = 0` or `f_{N−1} = ∞`; direct Gaussian-binomial check `[N; c](ζ) = 0` for `N ≤ 30`).

Labels: **proved** (a complete argument is written here), **proved, given …**, **verified** (numerically or by exact computation in finitely many cases), **literature (excerpt)** (read by the second instance in a secondary source).

Notation of v168, v169: ζ = e(h/N) a primitive root of unity of even order N; Λ_e(ζ); λ_k = Λ_{2k}(ζ), which satisfy λ_k + λ_{k+1} = ζ^{1+k}λ_{k+2} and λ_{k+N} = λ_k/φ; ρ(ζ) = Λ₂/Λ₀, the limit of f₁/f₀ at q = ζe^{−t} when Λ₀ ≠ 0; φ = (1 + √5)/2; (N/5) the Legendre symbol. Of v107 (Lemma P88, with Q = ζ): D_κ and e_κ are the solutions of y_{κ+2} = y_{κ+1} + ζ^κ y_κ with D₀ = 0, D₁ = 1, e₀ = 1, e₁ = 0. Here also

- A_k = [[1, ζ^{k+1}], [1, 0]], S_n = A₀A₁⋯A_{n−1}, T(ζ) = S_N; a matrix acts on a number w by w ↦ (aw + b)/(cw + d);
- K(ζ) = 1 + ζ/(1 + ζ²/(1 + ζ³/(1 + ⋯))), with the approximants f_n = 1 + ζ/(1 + ⋯ + ζ^n/1) = S_n(1).

---

## 0. Summary

1. **Lemma P164 (proved, given Corollary 35 of v168, Lemma P163 and the proof of Theorem 162 (iii) of v169, and Lemma P88 of v107; §1).** (a) S_n = [[D_{n+1}, ζ^n D_n], [e_{n+1}, ζ^n e_n]], so T = [[D_{N+1}, D_N], [e_{N+1}, e_N]]; det T = −1. (b) T(ζ)·(−Λ₀, Λ₂)ᵀ = φ·(−Λ₀, Λ₂)ᵀ, and T(ζ̄)·(Λ₂(ζ), Λ₀(ζ))ᵀ = −(1/φ)·(Λ₂(ζ), Λ₀(ζ))ᵀ. So the eigenvalues of T are φ and −1/φ and e_N = 1 − D_{N+1}. (c) At ζ:

   | N mod 10 | 2 | 4 | 6 | 8 | 0 |
   | --- | --- | --- | --- | --- | --- |
   | D_{N+1} | 0 | 1 | 1 | 0 | ζ^{N/10} + ζ^{−N/10} |
   | e_{N+1} | ζ^{(N−2)/10} | ζ^{−(N+1)/5} | ζ^{(N−1)/5} | ζ^{−(N+2)/10} | 0 |

2. **Theorem 164 (proved, given Lemma P164; §2).** (i) For 5 ∤ N: ρ(ζ) = −e_{N+1}/(D_{N+1} + 1/φ), that is

       ρ(ζ) = −φ·ζ^{(N−2)/10},   −ζ^{−(N+1)/5}/φ,   −ζ^{(N−1)/5}/φ,   −φ·ζ^{−(N+2)/10}      for N ≡ 2, 4, 6, 8 mod 10.

   So |ρ(ζ)| = φ^{−(N/5)}, and ρ(ζ)·φ^{(N/5)} is an N-th root of unity. (ii) For 5 | N: T(ζ) is diagonal, T = diag(δ, 1 − δ) with δ = 2cos(πh/5); δ = φ and Λ₂(ζ) = 0 for h ≡ ±1 mod 5; δ = −1/φ and Λ₀(ζ) = 0 for h ≡ ±2 mod 5. This is Observation M46 of v169, and with Theorem 162 of v169 it is Observation M45 (a) of v168.
3. **Corollary 37 (proved, given Theorem 164; §3).** Schur's theorem at the roots of even order. (i) For 5 ∤ N the continued fraction K(ζ) converges, and K(ζ) = −1/ρ(ζ) = (D_{N+1} + 1/φ)/e_{N+1}: ζ^{−(N−2)/10}/φ, φ·ζ^{(N+1)/5}, φ·ζ^{−(N−1)/5}, ζ^{(N+2)/10}/φ for N ≡ 2, 4, 6, 8 mod 10. (ii) For 5 | N it diverges: f_{n+N} = −φ^{±2}·f_n, while f_{N−2} = 0 (h ≡ ±1 mod 5) or f_{N−1} = ∞ (h ≡ ±2 mod 5). The values in (i) are those of Schur's formula K(ζ) = λ·ζ^{(1−λσN)/5}·K(λ), λ = (N/5), σ = N mod 5, K(1) = φ, K(−1) = 1/φ (**literature (excerpt)**: Schur 1917 as quoted by Bowman and Mc Laughlin, arXiv:math/0107043, (1.1); read by the second instance).

For the mock theta functions: at q = ζe^{−t}, f₁/f₀ tends to the number of (i) for 5 ∤ N; for 5 | N, f₁ is exponentially smaller than f₀ when h ≡ ±1 mod 5, and f₀ than f₁ when h ≡ ±2 mod 5 (Theorem 161 of v168).

Numerical side (`psi_star/v170/schur_poly.py`): all statements of items 1 to 3 in exact arithmetic in ℚ(ζ_N) for the 373 primitive roots of even order N ≤ 60, with D_κ, e_κ from the recurrence (not from Lemma P88).

---

## 1. The matrix of the continued fraction

**Lemma P164 (proved, given Corollary 35 of v168, Lemma P163 and the proof of Theorem 162 (iii) of v169, and Lemma P88 of v107).** The statements of §0 item 1.

*Proof.* (a) S₀ is the unit matrix, which is the formula for n = 0. S_{n+1} = S_n·A_n has the first column (D_{n+1} + ζ^n D_n, e_{n+1} + ζ^n e_n)ᵀ = (D_{n+2}, e_{n+2})ᵀ and the second column ζ^{n+1}(D_{n+1}, e_{n+1})ᵀ. det A_k = −ζ^{k+1}, so det T = (−1)^N ζ^{N(N+1)/2} = −1, as in Lemma P163 (c).

(b) For a solution (λ_k) of the recurrence put p_k = (−λ_k, λ_{k+1})ᵀ. Then A_k·p_{k+1} = (−λ_{k+1} + ζ^{k+1}λ_{k+2}, −λ_{k+1})ᵀ = (λ_k, −λ_{k+1})ᵀ = −p_k. So T·p_N = (−1)^N p₀ = p₀. For λ_k = Λ_{2k}(ζ), p_N = p₀/φ (Lemma P163 (a)), which gives T·p₀ = φ·p₀ with p₀ = (−Λ₀, Λ₂)ᵀ ≠ 0. In the proof of Theorem 162 (iii) the numbers c_j = (−1)^{j−1}ζ^{j(j−1)/2}λ_{1−j} solve the recurrence for ζ̄ with c_{j+N} = −φ·c_j, c₀ = −Λ₂(ζ), c₁ = Λ₀(ζ); that argument does not use 5 ∤ N. For them p₀ = (Λ₂(ζ), Λ₀(ζ))ᵀ and p_N = −φ·p₀, so T(ζ̄)·p₀ = −p₀/φ. The eigenvalues of T are φ and, by the determinant, −1/φ; the trace is φ − 1/φ = 1.

(c) (Q)_N = [N; c]·(Q)_c·(Q)_{N−c}, and at Q = ζ the left side is 0 while (ζ)_c(ζ)_{N−c} ≠ 0 for 0 < c < N. So [N; c] is 0 at ζ for 0 < c < N, and 1 for c = 0, N. By Lemma P88 with κ = N + 1,

    D_{N+1} = Σ_n (−1)^n ζ^{n(5n+1)/2}·[N; ⌊(N − 5n)/2⌋],        e_{N+1} = Σ_n (−1)^n ζ^{n(5n−3)/2}·[N; ⌊(N − 5n)/2⌋ + 1].

In D_{N+1} the lower index is 0 for 5n = N or N − 1, and N for 5n = −N or −N − 1. In e_{N+1} it is 0 for 5n = N + 1 or N + 2, and N for 5n = −(N − 1) or −(N − 2). Recall ζ^{N/2} = −1 and that N is even.

- N ≡ 2 mod 10: no term in D_{N+1}. In e_{N+1}, n = −(N − 2)/5 is even and n(5n − 3)/2 = (−n/2)(N + 1) ≡ −n/2 mod N: e_{N+1} = ζ^{(N−2)/10}.
- N ≡ 8 mod 10: no term in D_{N+1}. In e_{N+1}, n = (N + 2)/5 is even and n(5n − 3)/2 = (n/2)(N − 1) ≡ −n/2: e_{N+1} = ζ^{−(N+2)/10}.
- N ≡ 6 mod 10: in D_{N+1}, n = (N − 1)/5 is odd and n(5n + 1)/2 = nN/2: D_{N+1} = −(−1)^n = 1. In e_{N+1}, the index is −n with this n, and (−n)(−5n − 3)/2 = n(N + 2)/2: e_{N+1} = −ζ^{nN/2}ζ^n = ζ^{(N−1)/5}.
- N ≡ 4 mod 10: in D_{N+1}, the index is −n with n = (N + 1)/5 odd, and (−n)(−5n + 1)/2 = nN/2: D_{N+1} = 1. In e_{N+1}, n(5n − 3)/2 = n(N − 2)/2: e_{N+1} = −ζ^{nN/2}ζ^{−n} = ζ^{−(N+1)/5}.
- N ≡ 0 mod 10: no term in e_{N+1}. In D_{N+1}, n = ±N/5 is even, and n(5n + 1)/2 = (N/10)(N + 1) and (N/10)(N − 1): D_{N+1} = ζ^{N/10} + ζ^{−N/10}. ∎

---

## 2. The limits

**Theorem 164 (proved, given Lemma P164).** The statement of §0 item 2.

*Proof.* (i) The second row of T·p₀ = φ·p₀ is −e_{N+1}Λ₀ + e_NΛ₂ = φΛ₂, that is e_{N+1}·Λ₀ = −(φ − e_N)Λ₂ = −(D_{N+1} + 1/φ)·Λ₂. For 5 ∤ N, e_{N+1} is a root of unity and D_{N+1} + 1/φ is 1/φ or 1 + 1/φ = φ. The four values follow, and −1 = ζ^{N/2}. (This proves Λ₀Λ₂ ≠ 0 for 5 ∤ N again, without the field argument of Theorem 162.)

(ii) Now e_{N+1} = 0 and δ = D_{N+1} = ζ^{N/10} + ζ^{−N/10} = 2cos(2πh/10). h is odd and prime to 5, so δ = 2cos(π/5) = φ for h ≡ ±1 mod 10 and δ = 2cos(3π/5) = −1/φ for h ≡ ±3 mod 10; for odd h these are h ≡ ±1 and h ≡ ±2 mod 5. T(ζ) = [[δ, D_N], [0, 1 − δ]], and ζ̄ belongs to the same case as ζ.

*δ = φ.* The second row of T(ζ)p₀ = φp₀ is (1 − φ)Λ₂ = φΛ₂, so Λ₂(ζ) = 0 and Λ₀(ζ) ≠ 0. The first row of T(ζ̄)·(Λ₂(ζ), Λ₀(ζ))ᵀ = −(1/φ)(Λ₂(ζ), Λ₀(ζ))ᵀ is then D_N(ζ̄)·Λ₀(ζ) = 0. So D_N(ζ̄) = 0, for every ζ of this case, hence D_N(ζ) = 0.

*δ = −1/φ.* The second row of T(ζ̄)·(Λ₂(ζ), Λ₀(ζ))ᵀ = −(1/φ)(…) is φ·Λ₀(ζ) = −Λ₀(ζ)/φ, so Λ₀(ζ) = 0 and Λ₂(ζ) ≠ 0. The first row of T(ζ)p₀ = φp₀ is then D_N(ζ)·Λ₂(ζ) = 0, so D_N(ζ) = 0. ∎

*Remarks.* 1. Examples: ρ(−1) = −φ; ρ(i) = −i^{−1}/φ = i/φ; ρ(e(1/6)) = −e(1/6)/φ = e(−1/3)/φ; ρ(e(1/8)) = −φ·e(−1/8) = φ·e(3/8); ρ(e(1/12)) = −φ·e(1/12) = φ·e(−5/12). These are the values of the table of v169 §2.

2. The matrices of v169 and of this addendum are related by T = J·𝑴^{−1}·J with J = diag(−1, 1). So 𝑴(ζ) is diagonal too for 5 | N; v169 had found it triangular by exact computation.

3. What enters: Schur's polynomial identities (Lemma P88 of v107, proved there by Pascal's rule), the fact that a q-binomial with upper index N vanishes at a primitive N-th root of unity, and the reversal of the recurrence (v169). No Gauss sum is needed, because the trace and the determinant of T are known from the eigenvector (Λ₀, Λ₂); D_N, which is a sum of about 2N/5 terms, is never computed.

---

## 3. The continued fraction

**Corollary 37 (proved, given Theorem 164).** The statement of §0 item 3.

*Proof.* f_n = S_n(1) = (D_{n+1} + ζ^n D_n)/(e_{n+1} + ζ^n e_n) = D_{n+2}/e_{n+2}, a point of ℚ(ζ) ∪ {∞}. A_{k+N} = A_k, so S_{nN+j} = T^n·S_j and f_{nN+j} = T^n(f_j).

(i) T has the fixed points u⁺ = (D_{N+1} + 1/φ)/e_{N+1} (eigenvalue φ; it is −Λ₀/Λ₂ = −1/ρ by Lemma P164 (b)) and u⁻ = (D_{N+1} − φ)/e_{N+1} (eigenvalue −1/φ). For every w ≠ u⁻, T^n(w) → u⁺. For 5 ∤ N, √5 is not in ℚ(ζ) (v169), and D_{N+1} is 0 or 1 and e_{N+1} a root of unity, so u⁻ is not in ℚ(ζ) ∪ {∞}. Hence f_j ≠ u⁻ for all j, and f_{nN+j} → u⁺ for every j.

(ii) T(w) = (δ/(1 − δ))·w, and δ/(1 − δ) is −φ² or −φ^{−2}. For δ = φ: f₀ = 1, so f_{nN} = (−φ²)^n → ∞, while f_{N−2} = D_N/e_N = 0 (e_N = 1 − φ ≠ 0), so f_{nN+N−2} = 0 for all n. For δ = −1/φ: f_{nN} → 0, while f_{N−1} = D_{N+1}/e_{N+1} = ∞, so f_{nN+N−1} = ∞ for all n.

The comparison with Schur's formula: for N ≡ 6 mod 10, λ = 1, σ = 1 and the formula gives φ·ζ^{(1−N)/5}, which is the value above; for N ≡ 4, λ = 1, σ = 4, and (1 − 4N)/5 = (N + 1)/5 − N; for N ≡ 2, λ = −1, σ = 2, and −ζ^{(1+2N)/5} = ζ^{N/2+(1+2N)/5} = ζ^{−(N−2)/10}·ζ^N; for N ≡ 8, λ = −1, σ = 3, and −ζ^{(1+3N)/5} = ζ^{(N+2)/10}·ζ^N. ∎

*Remarks.* 1. The second instance found the link ρ(ζ) = −1/K(ζ) and Schur's formula (check note of v169). Given Schur's theorem, that link proves Observation M46 (a). Here the direction is the other one: Theorem 164 is proved from the identities of v107, and Schur's theorem at the roots of even order follows, including the divergence for 5 | N and the part (b) of the observation, which Schur's theorem does not give.

2. The roots of odd order are not covered: the vector (Λ₀, Λ₂), which fixes the trace of T here, comes from the mock theta functions at roots of even order.

3. For 5 | N the approximants do not converge, but all of them except one in each period tend to the attracting fixed point, ∞ or 0. This fits the convergence "in the general sense" that Bowman and Mc Laughlin prove there (**literature (excerpt)**, read by the second instance; not compared in detail).

4. **What did not work:** a display of the divergence in floats. After 40 periods the approximant that sits exactly on the repelling fixed point has drifted away by rounding (the errors grow by φ² per period), so the script showed N − 1 approximants at the attracting point and one in between. The divergence is tested exactly instead (f_{N−2} = 0 or f_{N−1} = ∞ in ℚ(ζ_N)).

---

## 4. Open

1. A check of this addendum by the second instance.
2. The size of f₁ (h ≡ ±1 mod 5) or f₀ (h ≡ ±2 mod 5) at a root of order divisible by 5.
3. The class of d1151 at q = −1 (v169, open item 3).
4. Whether the constants of Corollaries 35, 36 are non-zero for all N: with Theorem 164 they are explicit numbers of ℚ(ζ, √5) times Λ₀ or Λ₂, so this is now a finite question for each N.

## Scripts

`psi_star/v170/schur_poly.py` with `run_log.txt` (2 seconds; python-flint; reads nothing); `psi_star/v170/README.md`.
