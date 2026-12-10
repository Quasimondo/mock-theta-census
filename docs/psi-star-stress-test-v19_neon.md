# Stress test, round 19: radial limits of Ψ and V_e, Dawson formula, Identity (VII), homogeneous lattice solutions, and real quadratic companions in ℚ(√2), ℚ(√3), ℚ(√5) (v191, v193, v194, v205–v208)

10 Dec 2026. **Tester: Gemini Neon (high).** Independent standalone script: `psi_star/v208/stress_v19_neon.py` (2,160 lines; pure standard library plus `python-flint`, `sympy`, and `mpmath`; zero imports from any addendum script or check script; full run log `psi_star/v208/run_log_stress_v19_neon.txt`, **87.7 seconds**).

This round attacks all remaining untested addenda in the `v189`–`v208` block — **`v191`, `v193`, `v194`, `v205`, `v206`, `v207`, `v208` (32 results)** — completing 100% adversarial stress-test coverage of the entire 20-addendum `v189`–`v208` block (106 results across Rounds 17, 18, and 19, all by Gemini Neon (high)).

---

## Summary

- **Nothing is violated, and no gap was found in any proof across all seven addenda (`v191`, `v193`, `v194`, `v205`, `v206`, `v207`, `v208`).**
- **All 32 results** were read line by line and tested independently from their definitions, pushing substantially past the addenda and earlier checks in precision, order, parameter range, and symbolic generality.
- **Analytic & certified Arb-ball audit (`v191`):** Every explicit analytic constant in the proofs of `Lemma P195` (`A(V) ≥ V + V log(1/V)` on `(0, 1]`, min gap `2.500 × 10⁻⁹` near `V = 1`) and `Lemma P196` (`1 + e⁻¹ − 1/16 = 1.30537944… > 1.3`, certified in 128-bit Arb balls) holds on the safe side.
- **High-precision & large-`N` extensions (`v191`, `v193`):**
  - `Theorem 199` checked across 28 even roots (`N = 2..20`) plus `S_J` asymptotic expansions through `J = 4`; `Theorem 200` across 50 odd roots (`N = 1..19`); `Lemma P197` across `N = 3..11`, `e = −3..5` (confirming the sharper `O(t)` remainder).
  - `Lemma P200` verified as an exact integer power series below `q¹⁰⁰⁰` (plus Rogers–Fine at 3 complex tuples to `< 10⁻⁴⁵`).
  - `Theorem 202`: exact Bernoulli Fourier values `L₁..L₁₁` cross-checked against Hurwitz zeta; Dawson series at 6 values of `τ` (max error `3.33 × 10⁻³⁶`); principal-value Mordell integral at 2 values of `τ` (max error `6.66 × 10⁻⁴¹`).
  - `Theorem 203`: **220 primitive roots** `e(−h/N)` (`N ≤ 120`, `h ≤ 11`) matching `v191` finite sums to max error **`2.93 × 10⁻³⁵`**, plus 6-term asymptotic expansion of `Λ(y)` and direct theta-series limit.
  - `Corollary 54`: `𝒢(N, 1)` for `N ≤ 100`, full §3 table reproduced, and the **direct finite sums extended to `N = 2000, 2001` at 420 dps** (requiring ~160 guard digits against cancellation).
- **Symbolic & exact-algebraic extensions (`v194`, `v205`–`v208`):**
  - `Lemma P201` (`v194`) verified **symbolically in `ℤ[z^{±1}][[Q]]`** (17 powers of `z`, below `Q⁵⁰`) plus 4 far-out complex pairs (rel. error `6.16 × 10⁻⁵⁶`), and `Theorem 204` (Identity (VII)) verified identically below **`r³⁰⁰⁰`** (doubling the earlier `r¹⁵⁰⁰` check).
  - `Lemma P226` (`v205`) verified **symbolically in `ℤ[z^{±1}, β][[Q]][[t]]`** through `t¹⁰` below `Q⁴⁰` (with the 5-term step proved symbolically for all `(κ, k)` and Lebesgue's identity proved symbolically in `ℤ[a][[Q]]` below `Q⁶⁰`); `Theorem 215` direct constant term extended to `0 ≤ κ ≤ 16` below `Q⁴⁰` (plus `(O)` for `0 ≤ κ, λ ≤ 10` and recurrences to `κ = 60` below `Q²⁰⁰`); **`Corollary 68` extended to `k = 5`** (all **115** identities, 100 non-zero, for `−1 ≤ r ≤ k + 2`, both RHS forms, below `Q²⁴`).
  - `Lemma P227` (`v206`) extended to `1 ≤ l ≤ 20` below `Q²⁵⁰`; **`Lemma P228` and `Theorem 216` verified symbolically in `ℚ[a][[Q]]` through `a²⁰` below `Q⁸⁰`** (plus 6 specializations below `Q²⁰⁰`); `Lemma P230` extended to `−14 ≤ j ≤ 14` below `Q¹⁸⁰`; `Corollary 69` extended to `Q³⁰⁰`; `Observation M83` extended to `Q⁴⁰⁰` (with symbolic `q → 1/Q` to `n ≤ 10`).
  - `Lemma P231` (`v207`) verified as exact polynomials to `n ≤ 45`/`46`; `Lemma P232` directly from the Bailey pair definition (no inversion) to `n ≤ 32` below `x³⁵⁰`; `Lemma P233` to `Q⁴⁰⁰` plus an adversarial synthetic Bailey pair to `Q²⁶⁰`; `Theorem 217` and `Corollary 70` below **`Q⁵⁰⁰`**, plus exact bijection verification on all `10,000` pairs `1 ≤ a ≤ 200`.
  - `Lemma P234` (`v208`) directly from the Bailey pair definition to `n ≤ 35` below `x⁴⁰⁰` (plus explicit non-polynomiality verification at `x = 1`); `Lemma P235` tested on **adversarial non-polynomial power-series Bailey pairs** below `x³⁵⁰`; `Theorem 218` and `Corollary 71` extended to **`x¹⁰⁰⁰`**; `Lemma P236` verified directly on all `O_K` elements with **`|N(γ)| ≤ 600`**; and §4's `T₃` extended to **`Q¹⁰⁰⁰`** (900/1000 nonzero coefficients vs 368/1000 for `G₂`).

---

## Results table (all 32 targets)

| Addendum | Result | What was tested (own code, `stress_v19_neon.py`) | Outcome |
| :--- | :--- | :--- | :--- |
| `v191` | **Lemma P195** | Arb-ball + analytic audit of `A(V) ≥ V + V log(1/V)` (min gap `2.500e-09`); tail `Σ_{g≥G} e^{-tg} |(-q)_g| / t^{G/N - 1/2}` strictly decreasing as `t → 0+` for `N = 2, 4, 6, 8, 10`, `G = N, 2N, 3N`. | **PASSED** |
| `v191` | **Theorem 199** | Both limit formulas `1 − Σ_{j<M} (-1)^j ζ^{j+1} P(j) = 2 Σ_{i<M} (-1)^i P(i)` at 28 primitive even roots (`N = 2..20`); `S_J` expansion `Ψ − S_J = O(t^J)` verified through `J = 1..4` (`S_J − S_{J-1} = O(t^{J-1})`). | **PASSED** |
| `v191` | **Lemma P196** | Arb-ball certification `1 + e⁻¹ − 1/16 = 1.30537944… > 1.3`; `max_m |a_m(ζ e^{-t})| · 1.3^{⌊m/N⌋}` bounded uniformly down to `t₀/100` for `N = 1, 3, 5, 7, 9`. | **PASSED** |
| `v191` | **Theorem 200** | Period ratio `a_{m+N}(ζ) = −a_m(ζ)/2`, reversal `a_{N-1-i}(ζ) = (−1)^i P(i)`, all three limit forms at 50 primitive odd roots (`N = 1..19`), plus direct definition series `Σ a_m(ζ e^{-t})` vs Rogers false theta series and `2/3` at `ζ = 1`. | **PASSED** |
| `v191` | **Lemma P197** | `γ_{r+N} = −γ_r`, `c_{r+N}(ζ) = −c_r(ζ)`, and `|V_e(ζ e^{-t}) − V_e°(ζ)|` for `N = 3, 5, 7, 9, 11`, `e = −3, −1, 1, 3, 5` (confirming sharper `O(t)` decay, half-scaling when `t → t/2`, vs stated `O(t^{1/2})`). | **PASSED** |
| `v191` | **Corollary 51** | (a) Negative-index sum `−Σ_{m<0} a_m(ζ)` (finite for even `N ≤ 14`, geometric ratio `−2` for odd `N ≤ 15`) matches radial limit; (b) end-to-end `f_e = Σ a_m V_e^{(m)}` at `ζ e^{-t}` converges at `O(t)` to `Σ_{-N≤m<0} a_m V_e^{(m)}(ζ) + 4 (lim Ψ)(lim V_e)` for `N = 3, 5, 7, 9` and `e = −3, −1, 1, 3`. | **PASSED** |
| `v193` | **Lemma P200** | Exact integer power series `Σ_{m≥0} a_m(q) = Σ_{n≥0} q^{n(3n+1)/2}(1 − q^{2n+1})` verified identically below **`q¹⁰⁰⁰`**; Rogers–Fine identity verified at 3 complex parameter tuples `(a, b, τ, q)` to `< 10⁻⁴⁵`. | **PASSED** |
| `v193` | **Theorem 202** | Exact Bernoulli Fourier constants `L₁, L₃, L₅, L₇, L₉, L₁₁` verified against Hurwitz zeta; Dawson series at 6 complex/real `τ` (max err **`3.33 × 10⁻³⁶`**); principal-value Mordell integral via `sinh`/`sin` singularity subtraction at 2 values of `τ` (max err **`6.66 × 10⁻⁴¹`**). | **PASSED** |
| `v193` | **Theorem 203** | Exact formula `Ψ(ζ) ζ^{1/24} = −2 e^{iπ/4} (y/3)^{1/2} 𝒢(N, h) + Λ(y)` tested across **220 primitive roots** (`N ≤ 120`, `h ≤ 11`, max err **`2.93 × 10⁻³⁵`**); 6-term asymptotic expansion of `Λ(y)` at `y = 200, 640, 1000`; direct theta limit `t → 0+` independent of `v191`. | **PASSED** |
| `v193` | **Corollary 54** | (a) `𝒢(N, 1) = (√3/6) e(N/6) (2 + (−1)^N)` for `N ≤ 100` and mean-zero `σ`; §3 table reproduced; **direct finite sums extended to `N = 2000, 2001` at 420 dps**; (b), (c) closed forms of alternating sums at `N = 12, 40, 63, 101, 200, 201`. | **PASSED** |
| `v194` | **Lemma P201** | Verified **symbolically in `ℤ[z^{±1}][[Q]]`** across 17 powers of `z` (`z⁻⁸..z⁸`) below `Q⁵⁰` (LHS bilateral sum vs RHS `(Q; Q²)∞ [ϑ(z) Σ_even + ϑ(zQ) Σ_odd]`), plus 4 far-out complex `(z, Q)` pairs (max rel. err **`6.16 × 10⁻⁵⁶`**), plus Euler expansion for `m = −5..5`. | **PASSED** |
| `v194` | **Theorem 204** | Identity (VII) `𝒥(r) + 𝒦(r) = ψ(r) (r²; r⁴)∞ 𝒪(r)` verified identically in `ℤ[[r]]` below **`r³⁰⁰⁰`** from the `v8` definitions. | **PASSED** |
| `v205` | **Lemma P226** | 5-term `q`-difference proof step verified symbolically for ALL `(κ, k)` via `(U = Q^κ, K = Q^k)` and explicitly for `0 ≤ κ, k ≤ 7`; **full identity verified symbolically in `ℤ[z^{±1}, β][[Q]][[t]]`** through `t¹⁰` below `Q⁴⁰`; Lebesgue's identity `(Le)` verified symbolically in `ℤ[a][[Q]]` below `Q⁶⁰`. | **PASSED** |
| `v205` | **Theorem 215** | Orthogonality `(O)` verified directly for `0 ≤ κ, λ ≤ 10` below `Q⁴⁰`; direct constant term `h_κ = Q^{κ/2} CT[Θ·E·H_κ·ϑ]` vs closed form for **`0 ≤ κ ≤ 16`** below `Q⁴⁰`; special forms `h₀, h₁, h_{2m}, h_{2m+1}` (`m ≤ 20`) and recurrence (`κ ≤ 60`) below `Q²⁰⁰`. | **PASSED** |
| `v205` | **Corollary 68** | **Extended to `k = 5`**: all **115** identities (`100` non-zero) for `1 ≤ k ≤ 5`, `1 ≤ ℓ ≤ k`, `−1 ≤ r ≤ k + 2`, checking `Σ_ρ C_{ℓ,ρ} 𝔑_{r,ρ}[h]` against both RHS forms (via `b_β` and via the explicit 4-term unary theta sum) in `s = Q^{1/2}` below `Q²⁴`. | **PASSED** |
| `v206` | **Lemma P227** | `T₀ = −σ*/2` and `(1 + Q^l) T_l = T_{l-1} − Q^l (Q)_{l-1}` plus `(1 − Q^{2l}) Φ_l = Φ_{l-1} − Q^l` verified in `ℤ[[Q]]` for **`1 ≤ l ≤ 20`** below **`Q²⁵⁰`**. | **PASSED** |
| `v206` | **Lemma P228** | `(1 − a) R(a) = R(a Q²) − a Q / (1 − a Q)` and same for `Φ(a)` verified **symbolically in `ℚ[a][[Q]]`** through **`a²⁰`** below `Q⁸⁰` (and at 6 specializations below `Q²⁰⁰`). | **PASSED** |
| `v206` | **Theorem 216** | All three forms (`Φ(a)` single sum, `Φ(a)` double sum, `R(a)`, and sum-of-tails form) verified **symbolically in `ℚ[a][[Q]]`** through **`a²⁰`** below `Q⁸⁰` + 6 specializations (`a = 0, −1, −Q, 2, −5/2, Q³ − 2`) below `Q²⁰⁰`. | **PASSED** |
| `v206` | **Lemma P229** | `W₂(Q) = −2 R(−1)` and `L(Q) = R(−Q)` verified identically below `Q³⁰⁰`. | **PASSED** |
| `v206` | **Lemma P230** | Oriented `Ω(M)` recurrence for `M < 0` and both (I) `A_{j+1} = −A_j − 2 Q^{j+1} B_j` and (II) `B_j = −2 Q^{j+1} A_{j+1} − B_{j+1} + 2 Q^{j+1}` verified for **`−14 ≤ j ≤ 14`** below **`Q¹⁸⁰`**. | **PASSED** |
| `v206` | **Corollary 69** | `A₀ = W₂(Q)`, `B₀ = −W₂(Q) + 2 L(Q)`, `B₁ = −2 L(Q)`, `A₁ = −W₂(Q) + 2 Q W₂(Q) − 4 Q L(Q)`, sum-of-tails identities, and literature checks (`LL(q) = L(−q)`, Lovejoy (2.11), `W₁ = 𝒩⁺`, `W₂ = 𝒩⁻`) verified identically below **`Q³⁰⁰`**. | **PASSED** |
| `v206` | **Observation M83** | Symbolic `q → 1/Q` summand reversal of `M₃` for `n ≤ 10`; `N₃ = ½ 𝒩⁻` (weight `½` on edge `|j| = 3|n|`) and `M₃ = ½ 𝒩⁺` (and Lovejoy (2.16)) verified identically below **`Q⁴⁰⁰`**. | **PASSED** |
| `v207` | **Lemma P231** | Identities (A), (B), (C) verified as exact integer polynomials in `ℤ[x]` for **`n ≤ 45`** and closed forms (D) for **`n ≤ 46`** (extending `n ≤ 30`). | **PASSED** |
| `v207` | **Lemma P232** | `V_n = α_n =` closed form for `n ≤ 45`; **direct Bailey pair definition** `(x)_n/(x)_{2n} = Σ_{r=0}^n α_r / ((x)_{n-r}(x)_{n+r})` (no inversion) verified identically for **`n ≤ 32`** below **`x³⁵⁰`**. | **PASSED** |
| `v207` | **Lemma P233** | (i), (ii) verified below **`Q⁴⁰⁰`**; (iii) verified on the `ℱ₀` pair below `Q⁴⁰⁰` AND on an **adversarial synthetic Bailey pair** (arbitrary non-monic `α_r`) below `Q²⁶⁰`. | **PASSED** |
| `v207` | **Theorem 217** | `N₃(Q)` verified against both the `(a, b)` double sum and the `½ 𝒩⁻` indefinite theta sum below **`Q⁵⁰⁰`**, plus exact verification of the bijection `(a, b) ↦ ((3a + b)/2, (a + b)/2)` on all **10,000 pairs** `1 ≤ a ≤ 200`. | **PASSED** |
| `v207` | **Corollary 70** | `M₃(q) = ½ 𝒩⁺(q)` and term-by-term `M₃(1/Q) = −N₃(Q) = −½ 𝒩⁻(Q)` verified identically below **`Q⁵⁰⁰`**. | **PASSED** |
| `v208` | **Lemma P234** | Both pairs `(i)` (`ℱ₁`, rel. `1`) and `(ii)` (`ℱ₂`, rel. `x`) verified directly from the Bailey pair definition (no inversion) for **`n ≤ 35`** below **`x⁴⁰⁰`**, plus explicit check that `(U_{n+1} − x^{2n} U_n)(1) = (−1)^n (2n + 1) ≠ 0` (confirming `α_n` for `ℱ₂` is a true power series, not a polynomial). | **PASSED** |
| `v208` | **Lemma P235** | Both `(i)` (rel. `x`) and `(ii)` (rel. `1`) verified below **`x³⁵⁰`** on **adversarial non-polynomial power-series Bailey pairs** (`α_r = (r + 1)/(1 − x) + (−1)^r x^r / (1 − x^2)` for `r ≥ 1`, `α₀ = 1` or `1 + 2x/(1 − x)`), directly stressing the power-series hypothesis. | **PASSED** |
| `v208` | **Theorem 218** | `G₀`, `G₁`, `G₂` verified against both the `U_n` sums and the explicit `(n, b)` double sums (form `5n² − b²`), plus the Durfee identity for `𝔇`, identically below **`x¹⁰⁰⁰`**. | **PASSED** |
| `v208` | **Lemma P236** | Direct enumeration of all `O_K` elements with **`|N(γ)| ≤ 600`** grouped into associate classes `mod ±ε^k`: unique representative in `b/a ∈ [−1, 1)` (negative norm) and `b/c ∈ [−1/5, 1/5)` (positive norm), exact class count `= r(M)`, and exact boundary-inequality sums below `x¹⁰⁰⁰`. | **PASSED** |
| `v208` | **Corollary 71** | `G₀ = −Σ r(m) x^m = −Σ χ₅(d) x^d / (1 − x^d)`, `G₁ = −Σ r(5m − 1) x^m`, `G₂ = Σ r(5m + 1) x^m`, and 5-dissection `G₀(x) = G₀(x⁵) + x⁻¹ G₁(x⁵) − x G₂(x⁵)` verified identically below **`x¹⁰⁰⁰`** (plus §4 `T₃` below `Q¹⁰⁰⁰`: 350/400 and 900/1000 nonzero coefficients vs 157/400 and 368/1000 for `G₂`). | **PASSED** |

---

## Proof readings

Every proof across all seven addenda was read line by line before running code:

| Addendum | Proofs read | Findings |
| :--- | :--- | :--- |
| `v191` | `Lemma P195`, `Theorem 199`, `Lemma P196`, `Theorem 200`, `Lemma P197`, `Corollary 51` | No gap. Every inequality in `Lemma P195` (`A(V) ≥ V + V log(1/V)`, ratio `h(g + 1)/h(g) ≤ (N t (g + 1))^{1/N}`) and `Lemma P196` (`1 + e⁻¹ − 1/16 > 1.3`, block count `b ≤ 1/(t N²)`, tail `B > 1/(t N²)`) is rigorous and verified with certified Arb balls. Second-order Euler–Maclaurin cancellation in `Lemma P197` is exact. |
| `v193` | `Lemma P200`, `Theorem 202`, `Theorem 203`, `Corollary 54` | No gap. Limit `τ → 0` in Rogers–Fine, Poisson summation of `sgn(x) e^{-α x²}` at the continuity point `1/6`, contour/integral equivalence to the PV Mordell integral, `E = (2π²/3)(1/τ − 1/τ₀) → 0` with `arg E → 0`, mean-zero cancellation `σ(6h − k) = −σ(k)`, and `erfc` asymptotic subtraction for continuity of `Λ(y)` are all solid. |
| `v194` | `Lemma P201`, `Theorem 204` | No gap. Absolute convergence `m² + mk + k(k + 1)/2 = m²/2 + (m + k)²/2 + k/2`, theta shift `ϑ(x Q^{2j}) = Q^{-j²} x^{-j} ϑ(x)`, parity split, and specialization `z = r = Q^{1/2}` are completely elementary and watertight. |
| `v205` | `Lemma P226`, `Theorem 215`, `Corollary 68` | No gap. The `q`-difference equation in `β`, the 5-term step, Lebesgue's identity `(Le)`, summability in `ℚ[z, z⁻¹][[s]]` via `ord c_m ≥ m/2`, orthogonality `(O)`, and the `s`-adic sum exchange in `Corollary 68` are complete. |
| `v206` | `Lemma P227`, `Lemma P228`, `Theorem 216`, `Lemma P229`, `Lemma P230`, `Corollary 69` | No gap. The telescoping recurrence for `T_l`, the `q`-difference equation in `a` (uniquely determining the formal series in `ℚ[[Q]][[a]]` from `Φ(0) = R(0) = −σ*/2`), the oriented `Ω(M)` recurrence, and the `ℚ(√2)` lattice recursions are all airtight. |
| `v207` | `Lemma P231`, `Lemma P232`, `Lemma P233`, `Theorem 217`, `Corollary 70` | No gap. Gaussian binomial recurrences + index shift for `(A)`, telescoping for `(B)`, induction for `(D)`, Bailey inversion for `ℱ₀`, `q`-Gauss sum evaluation for `ρ₁ = Q, ρ₂ → 1` in base `Q²`, divisor identity for `Λ`, and the norm-preserving bijection `(a, b) ↦ ((3a + b)/2, (a + b)/2)` are all verified. |
| `v208` | `Lemma P234`, `Lemma P235`, `Theorem 218`, `Lemma P236`, `Corollary 71` | No gap. Non-polynomiality of `α_n` for `ℱ₂` (`α_n ∈ ℤ[[x]]` via `(1 − x)⁻¹`) is properly covered by `Lemma P235`'s power-series hypothesis; the `b → ∞` limit of the `q`-Gauss sum, unconditional `x`-adic exchange, logarithmic derivative at `ρ = 1`, Möbius fundamental domains in `ℚ(√5)`, and parity/norm-mod-5 bookkeeping are complete. |

---

## Own script slips during development (none in the addenda)

Recorded transparently per project convention (every slip was in `stress_v19_neon.py` and fixed before the final clean 87.7 s run):

1. **`v191` (`Lemma P195`, Section 1B):** `|(-q)_g|` levels off near `|(-q)_∞| ~ 10⁻¹⁸` for `N = 10, t = 4 × 10⁻⁴`, so summing in `mpmath` until `10⁻²⁵ × tail` triggered ~10⁵ iterations. Fixed by evaluating the tail in fast float64 complex arithmetic with a `10⁻¹³ × tail` cutoff (`< 0.1 s`).
2. **`v191` (`Theorem 200`, `psi_def_series_mp`):** Originally broke when `|q|^m < tol`, ignoring the geometric decay of `|a_m|` in `m/N` (`Lemma P196`), causing >50,000 unnecessary terms. Fixed to break after 20 consecutive terms below `tol`.
3. **`v193` (`Theorem 202`, `exact_L_odd`):** First wrote `(-1)^((p-1)//2)` instead of `(-1)^((p+1)//2)` in the Bernoulli Fourier formula; caught immediately by our Hurwitz zeta cross-check and fixed.
4. **`v193` (`Theorem 202`, Dawson & PV integral truncation):** Initial truncation thresholds (`J_d = 6, K_d = 350` and `δ = 0.4, N_tr = 260`) left truncation remainders of `2.74 × 10⁻³⁴` and `5.19 × 10⁻¹⁷`; raising to `J_d = 7, K_d = 450` and `δ = 0.7, U_max = 26, N_tr = 500` brought them to `3.33 × 10⁻³⁶` and `6.66 × 10⁻⁴¹`.
5. **`v193` (`Theorem 203`, Section 2C):** Computing `P(i)` from scratch inside the sum was `O(N²)` and `K_lim = 300` was slightly short at `y = 1/12` (`6.41 × 10⁻³²`). Fixed by computing `P(i)` incrementally (`O(N)`), memoizing `exact_L_odd`, and scaling `K_lim = max(300, int(300 / sqrt(min(y, 1))))` (`2.93 × 10⁻³⁵`).
6. **`v205` (`Lemma P226`, Section 4A):** Calling `sympy.simplify` on rational functions of degree 112 in `(Q, β)` caused slow multivariate GCDs. Fixed by clearing `(Q)_k` and checking pure polynomial expansion `sp.expand(diff5) == 0` plus the general `(U = Q^κ, K = Q^k)` identity.
7. **`v205` (`Theorem 215`, `build_Theta_E_s`):** First wrote `Θ(z)` with an extra `(Q)∞` factor and omitted the `(1 − z⁻²)` factor from `(z⁻²; Q)∞ = (1 − z⁻²)(Q z⁻²; Q)∞`, which failed `(O)` immediately at `(0, 0)`. Fixed to the exact Jacobi triple product expansion `Σ_{j ∈ ℤ} (−1)^j (Q^{j(j-1)/2} + Q^{j(j+1)/2}) z^{2j}`.
8. **`v205` (`Corollary 68`, Section 4C):** First built `h_κ` truncated at `Q^{prec_68}` before shifting by `Q^{-κ/2} = s^{-κ}` and stopped `κ` at `prec_68 + 4` instead of `prec_68_s`, silently dropping terms with `26 ≤ κ < 52` (caught immediately at `k = 4, ℓ = 1, r = 6`). Fixed by building `Q^{-κ/2} h_κ` directly in `s = Q^{1/2}` up to `κ < prec_68_s`.
9. **`v208` (`Lemma P236`, Section 7C):** Caught by code review before running: wrote `-c // 5` (`floor(−c/5)`) instead of `-(c // 5)` (`ceil(−c/5)`) for the lower bound of `b`. Fixed prior to execution.
