# Stress test, round 21: the rank-2 double-sum census and the four zero-volume classes (v159–v175)

11 Dec 2026. **Tester: Gemini Neon (high).** Independent standalone script: `psi_star/v175/stress_v21_neon.py` (3,888 lines; pure standard library plus `python-flint`, `sympy`, `mpmath`, `numpy`, and `scipy`; reads only `census2/cands2.json`, `census2/results/report2.json`, and `census2/results/stage{A,B,C,D}.jsonl`; zero imports from any addendum script or check script; full run log `psi_star/v175/run_log_stress_v21_neon.txt`, **272.5 seconds**).

This round attacks the entire 17-addendum rank-2 double-sum census chain — **`v159` through `v175` (all 59 results)** — covering the odd-order finite-sum formula and Bloch–Wigner volume rule across all 916 sign-twist functions, the identification and reduction of the four zero-volume classes (`d1151`, class B `(1, 1, 2)`, class A `(1, −1, 2)`, and class C `(1, 1, 2)` with `(−q)_m`), the elementary fifth-order asymptotics and Schur monodromy at all even roots of unity, the termwise bound across all 6,544 census cells, and the complete resolution of the `d1151` class (including `d1243` at `q = −1`).

---

## Summary

- **Nothing is violated, and no gap was found in any proof across all seventeen addenda (`v159`–`v175`).**
- **All 59 results** were read line by line and tested independently from their definitions and the raw `census2/` data files, closing earlier check gaps and extending exact arithmetic, root-of-unity orders, and series truncations substantially beyond both the addenda and earlier checks.
- **Earlier check gaps closed directly in this round:**
  - `Observation M41` (`v160`): verified the 60-coefficient search against all eight shifted fifth-order mock theta functions `±q^k F(±q) + c` (`0 ≤ k ≤ 3`, `|c| ≤ 2`, at `q` and `−q`): **`0/24` zero-volume functions match** (not repeated in the earlier check).
  - `Observation M40` (`v159`): using a certified `flint.acb_poly` Bluestein convolution exploiting `2⁻¹ ≡ (N + 1)/2 (mod N)` for odd `N`, evaluated `f°(e^{2πi/N})` in certified ball arithmetic for **all 254 quantum-type functions** at `N = 201, 401, 801` (`245/254` within `3 × 10⁻³`, the remaining `9` all in the two oscillating `1.328182` classes, plus direct oscillation check on `d2236`), **all 24 class representatives + `d1151`** at `N = 401, 801, 1601`, **all 24 zero-volume functions** and **all 89 growing class representatives** of `v160` at `N = 201, 401, 801`.
  - `Theorem 156` (`v165`): verified both the explicit proof inequalities (`Π(1 + wζ^i) = 1 + w^N` and the uniform summable bound at `N = 3, 5`) and the exact `census2/` counts across `stageA`–`stageC` (`1,525` odd-order cells all `Q`, `252` non-`Q` cells all even order) plus all `56` extra `stageD` odd-order cells (all bounded, `1,581/1,581` total).
  - `Theorem 174` (`v175`): upgraded the `q = −e^{−t}` check of `Theorem 172` (c) to 110-dps certified Arb ball arithmetic (relative defect **`1.21 × 10⁻¹⁰⁶`** vs `4 × 10⁻¹³` in double precision).
- **Major extensions beyond the addenda and earlier checks:**
  - `Lemma P156`, `Corollary 32`, `Theorem 153`, `Lemma P158`, `Theorem 154`, `Theorem 155`: exact `flint.fmpz_series` identities extended to **`q³⁰⁰`–`q³⁵⁰`** (vs `q¹⁶⁰`–`q²³⁰`).
  - `Lemma P159` (ii), (iii) & `Theorem 157` (`v166`): exact Laurent series to **`q²⁵⁰`** (`−8 ≤ k ≤ 0`), terminating sums to **even `N ≤ 12`** (`−5 ≤ r ≤ 8`).
  - `Observation M45` (`v168`): `Λ₀, Λ₂` zero/modulus pattern and non-vanishing of all 12 `Corollary 35` constants **extended to all 95 primitive even roots `N ≤ 30`** (`min |const|` at `N = 22..30`: `14.48, 14.27, 10.65, 18.32, 3.36`).
  - `Lemma P163`, `Theorem 162`, `Observation M46` (`v169`): exact monodromy `𝑴(ζ)` in `ℚ(ζ_N)` **extended to all 263 primitive even roots `N ≤ 50`** (`207` with `5 ∤ N`, `56` with `5 | N`).
  - `Lemma P164`, `Theorem 164`, `Corollary 37` (`v170`): exact `D_{N+1}, e_{N+1}`, Gaussian binomials (`N ≤ 30`), Schur formula, and exact divergence `f_{N−2} = 0` or `f_{N−1} = ∞` in `ℚ(ζ_N)` **extended to all 663 primitive even roots `N ≤ 80`** (`535` with `5 ∤ N`, `128` with `5 | N`).
  - `Observation M47` (`v171`): non-vanishing of `Ξ_{d,e}(ζ)` for all 6 members **extended to even `N ≤ 24`** (unique zero `d1243` at `−1`).
  - `Observation M48` (`v172`): non-vanishing of `Ω_{d,e}(ζ)` for all 6 class-C members **extended to all primitive odd roots `N ≤ 25`** (smallest modulus `0.8950` at `d349, N = 3`).
  - `Theorem 170` Remark 2 & `Observation M50` (`v174`): double-sum relation extended to **`q¹²⁰`**; zero classification for `(2, ±1, 2)` **extended to even `N ≤ 16`**; non-vanishing of all 66 `Theorem 171` constants **extended to even `N ≤ 22`** (smallest modulus `1.1681`).
  - `Lemma P169`, `Theorem 172`, `Theorem 173`, `Observation M51` (`v175`): `Lemma P169` (a) exact Laurent polynomials extended to **`s ≤ 12, |k| ≤ 18`**, (b)–(c) in `ℤ[ζ_N]` to **even `N ≤ 30`**; `Theorem 172` (a)–(c) constructively to **`q³⁰⁰`** (all 45 pairs of (b)); `Theorem 173` (i)–(v) to **all 45 primitive even roots `N ≤ 20`** (`max rel. defect 1.08 × 10⁻⁴¹`); and `Observation M51` (a) **extended to all even `N ≤ 160`** modulo two primes `P ≡ 1 (mod N)` each (`3,320` total zeros, `1,890` for `N ≤ 120`, **zero extra zeros** beyond `Theorem 173` (iv)).

---

## Results table (all 59 targets)

| Addendum | Result | What was tested (own code, `stress_v21_neon.py`) | Outcome |
| :--- | :--- | :--- | :--- |
| `v159` | **Lemma P155** | Periodicity `(−ζ; ζ)_{Nk+r} = 2^k(−ζ; ζ)_r`, fast Bluestein `acb_poly` vs direct `O(N²)` finite sum (`< 10⁻⁶⁵`), and 16-period direct series at `N = 3, 5, 7, 9` (`d1151, d429, d2613, d3711`). | **PASSED** |
| `v159` | **Observation M39** | 3-step Richardson radial limits at `e(1/3), e(1/5), e(2/5), e(1/7)` for `d1151, d429, d2613, d3711` (max rel. `6.46 × 10⁻⁴`) and `d900` in Arb ball arithmetic (max rel. `1.49 × 10⁻³`). | **PASSED** |
| `v159` | **Observation M40** | Independent SymPy resultant saddles for all 24 classes (`17` distinct volumes, `6` edge, `2G`, Weeks `0.942707`, `3/2×`, `2×`, `d900`, `d1151` zero); all 24 reps + `d1151` at `N = 401, 801, 1601` (max non-osc err `2.07 × 10⁻⁵`, osc `1.33 × 10⁻⁴`, `d1151` `2πc = −6.42 × 10⁻⁵, β = 1.0043`); `d2236` oscillation; **all 254 functions** at `N ≤ 801` (`245/254 < 3 × 10⁻³`, `9` in oscillating `1.328182` classes). | **PASSED** |
| `v160` | **Observation M41** | All 916 sign-twist functions (`93` classes), exact census split, exact 4 zero-volume classes (`24` IDs); all 24 zero-volume (`max |2πc| = 0.0185` at `d376`), all 89 growing reps (`max err 0.0174`), `d459` oscillation `[−2.72, −1.19]`; **60-coeff non-match against all 8 shifted 5th-order functions (`0/24`)**. | **PASSED** |
| `v161` | **Lemma P156** | Exact `(R1)`, `(R2)`, and `Φ` recurrences across 4 classes (including saddle-volume `d429` class) at multiple `(d, e)` to **`q³⁰⁰`**. | **PASSED** |
| `v161` | **Corollary 32** | All 6 census members (IDs & canonical coeffs verified against `cands2.json`), `𝔉(−2, 2) = 2f₁`, `𝔉(−2, 0)`, `qΦ(4) = f₀ + f₁ − 2`, and compact form `(f)` to **`q³⁰⁰`**; rank `35/35` mod `2⁶¹ − 1` and Rogers pentagonal check to `q³⁰⁰`. | **PASSED** |
| `v161` | **Lemma P157** | Exact SymPy solution of `x²/y = 1 + x, y²/x = 1 + y` (`x = (−1 ± i)/2, y = x̄`), real 1D roots, and `D(−x) + D(−y) = 0` (`< 10⁻³⁵`). | **PASSED** |
| `v162` | **Theorem 153** | `(A)`, `(B)`, `(U)`, `S_d = (−1)^d(f − 2P_d)` (`d ≤ 14`), parts (a)–(d) and `g` formula to **`q³⁵⁰`**; `max|Θ| < 200 = 8`, `max|Θ − 4ψϑ_p| < 200 = 12`; Remark 5 ChatGPT (7) and corrected (8). | **PASSED** |
| `v163` | **Lemma P158** | Parts (i) (`r ≤ 14`), (ii) (`−8 ≤ k ≤ 12` as Laurent series), (iii) Rogers false theta + ADH `σ` identity to **`q³⁵⁰`**. | **PASSED** |
| `v163` | **Theorem 154** | Both formulas for `d259, d287, d316` and first formula for `d346, d376, d404` against double sums and `cands2.json` to **`q³⁵⁰`**; rank `54/54` mod `2⁶¹ − 1`. | **PASSED** |
| `v163` | **Theorem 155** | Class A (`d61, d81, d101`) + `C₀ = (1 + θ₄²)/2` to **`q³⁵⁰`**; rank `54/54` for all 6 members; Remark 2 `z`-family identity for all 6 class-C members to `q²⁰⁰`. | **PASSED** |
| `v164` | **Observation M42** | Certified Arb at `q = −e^{−t}` (`t = 0.0125, 0.0065, 0.003`): `Theorem 154` verified `< 10⁻⁵⁵` relative against direct double sum; cancellation `10⁵⁹ → 10²⁵`; exponents `0.16463` vs `π²/60` and `0.41136` vs `π²/24`; `X/f₀ → 5.23698` vs `3 + √5 = 5.23607`. | **PASSED** |
| `v165` | **Theorem 156** | Proof inequalities verified numerically at `N = 3, 5`; census Remark 1 verified across all 300 two-`1/(−q)` functions (`1,525` odd `stageA`–`C` cells all `Q`, `252` non-`Q` all even, plus `56/56` `stageD` odd cells bounded). | **PASSED** |
| `v165` | **Observation M43** | Certified Arb at `t = 0.01, 0.005, 0.0025`: `f₁/f₀ → −1.618034`, `(X − 2f₀ + 2f₁)/(t·f₀) → 13.7180` vs `6φ + 4 = 13.7082`. | **PASSED** |
| `v166` | **Lemma P159** | (i) 6 exact-precision complex `(q, z)` points for `J = 1..6` (`< 10⁻⁴⁰`); (ii) exact Laurent series to **`q²⁵⁰`** (`−8 ≤ k ≤ 0`); (iii) terminating sums at **even `N ≤ 12`** (`−5 ≤ r ≤ 8`, `< 10⁻⁴⁰`). | **PASSED** |
| `v166` | **Theorem 157** | Exact Laurent series against double sums for `d ∈ {−3, −1, 1, 3}`, `e ∈ {0, 2, 4}` to **`q²⁵⁰`**. | **PASSED** |
| `v166` | **Lemma P160** | Parts (a)–(c) at `t = 0.01`: `|G(z)| ≤ 9/t`, `|τ^{(J)}/((−q)_J)|` bounded (`J ≤ 6`), `max |T_n|/bound = 0.0215`, `max h = π²/60`, `Li₂(1/φ) = π²/10 − log²φ` (`< 10⁻⁴⁵`). | **PASSED** |
| `v166` | **Theorem 158** | Measured `t`-orders for `d259, d287, d346, d61` (`J = 1..8`, `t = 0.005, 0.0025`) matching `⌈J/2⌉` (`1, 1, 2, 2, 3, 3, 4, 4`) after cross-checking recurrence vs direct double sum (`< 10⁻⁵⁰`). | **PASSED** |
| `v166` | **Corollary 33** | `(d259/f₀ − 2 + 2ρ − (4 − 6ρ)t)/t²` verified in `(125, 150)` at `t = 0.005, 0.0025`. | **PASSED** |
| `v166` | **Observation M44** | (a) Radial limits of `σ₁, σ₂` at `e(1/2), e(1/4), e(1/6), e(3/8)` at 300 dps (`< 1.5 × 10⁻²`, `σ(i) = −4 − 2i`, `σ₂(i) = 2 + 4i`); (b) `d259` at `q = i e^{−t}` orders jump at `J = 2, 6, 10` (`1.22, 2.39, 3.54`). | **PASSED** |
| `v167` | **Lemma P161** | Parts (a)–(e) at `t = 0.01`: exact ratio `a_{2p+1}/a_{2p} = e^t R(x_{2p+1})` (`p < 100`, `< 10⁻⁴⁵`), two-sided bounds (b), and tail bound (e). | **PASSED** |
| `v167` | **Theorem 159** | `f₁/f₀ → −1.618034 = −φ`, `f₀ < 0`, `|f₀| t^{1/2} e^{−π²/(60t)} ≈ 0.932` at `t = 0.01, 0.005, 0.0025`. | **PASSED** |
| `v167` | **Corollary 34** | All 12 census functions (`d259..d404`, `d61..d170`) extrapolated to exact `±2, ±2φ, ±2φ², ±2/φ` (max err `7.64 × 10⁻⁴`). | **PASSED** |
| `v168` | **Lemma P162** | Bounds and `h_N(u_N) = π²/(15N²)` verified at `ζ = i, e(1/6), e(1/10), e(3/10)`. | **PASSED** |
| `v168` | **Theorem 160** | Asymptotic expansion and `ν(J)` error jump verified at `ζ = i` (`d259`, `J = 1..10`) and via `Corollary 35`. | **PASSED** |
| `v168` | **Theorem 161** | `Φ(e)/E → Λ_e(ζ)` (`e = 0, 2, 4`) verified at `ζ = i, e(1/6), e(1/10), e(3/10)` (`t = 0.0005`, max rel. `< 10⁻³`). | **PASSED** |
| `v168` | **Corollary 35** | `d259, d287, d346, d61, d147` at `ζ = i` (`t = 0.002, 0.001, 0.0005`) extrapolated to explicit constants (max rel. `4.84 × 10⁻⁵`), plus `Λ_e + Λ_{e+2} = ζ^{1+e/2} Λ_{e+4}`. | **PASSED** |
| `v168` | **Observation M45** | Parts (a) and (b) **extended to all 95 primitive even roots `N ≤ 30`**: exact `5 | N` zero pattern, `|Λ₂/Λ₀| ∈ {φ, 1/φ}`, and all 12 constants non-zero (`min mod ≥ 2.34`). | **PASSED** |
| `v169` | **Lemma P163** | `det 𝑴 = −1`, `tr 𝑴 = −1` **exact in `ℚ(ζ_N)` for all 263 primitive even roots `N ≤ 50`**; numerical `𝑴v = v/φ` (`< 10⁻⁴⁰`, `N ≤ 20`). | **PASSED** |
| `v169` | **Theorem 162** | Parts (i)–(iii) verified for all `207` primitive even roots `N ≤ 50` with `5 ∤ N`: `𝑴₁₂, 𝑴₂₁ ≠ 0`, `ρ·σ(ρ̄) = −1` (`< 10⁻⁴⁰`). | **PASSED** |
| `v169` | **Observation M46** | **Extended to all 263 primitive even roots `N ≤ 50`**: exact `|ρ| = φ^{−(N/5)}` & `(ρ φ^{(N/5)})^N = 1` (`207` roots); `𝑴` diagonal with `1/φ` vs `−φ` by `h mod 5` (`56` roots). | **PASSED** |
| `v169` | **Corollary 36** | Exact series identity for all 6 class-C members to **`q²⁵⁰`**, plus numerical limits at `ζ = −1` (`1, −φ, 1/φ` times `Λ₀`, `< 10⁻⁵`). | **PASSED** |
| `v169` | **Theorem 163** | All 6 class-C members at `q = e^{−t}` (`t = 0.01, 0.005, 0.0025`) extrapolated to `2φ/√5` (max err `1.09 × 10⁻⁶`), plus `Li₂(−1/φ)` to 45 dps. | **PASSED** |
| `v170` | **Lemma P164** | **Exact in `ℚ(ζ_N)` for all 663 primitive even roots `N ≤ 80`**: `S_N = [[D_{N+1}, D_N], [e_{N+1}, e_N]]` (`N ≤ 30`), `det = −1`, `tr = 1`, exact mod-10 table, and `[N; c](ζ) = 0` (`0 < c < N`, `N ≤ 30`). | **PASSED** |
| `v170` | **Theorem 164** | **Exact in `ℚ(ζ_N)` for all 663 primitive even roots `N ≤ 80`**: closed-form `ρ(ζ)` (`535` non-5 roots) and diagonal `D_N = e_{N+1} = 0, D_{N+1} = 2cos(πh/5)` (`128` div-5 roots). | **PASSED** |
| `v170` | **Corollary 37** | Schur formula match for all `535` non-5 roots (`N ≤ 80`), direct CF (depth 3,000) vs `−1/ρ` (`N ≤ 16`, `< 10⁻³⁵`), and exact `f_{N−2} = 0` or `f_{N−1} = ∞` in `ℚ(ζ_N)` (`128` div-5 roots). | **PASSED** |
| `v171` | **Lemma P165** | `max H_N = π²/(6N²)` at `u = v = (log 2)/N` (`N = 2, 4, 6`), concavity bound, and `Li₂(1/2) = π²/12 − ½ log²2` (`< 10⁻⁴⁵`). | **PASSED** |
| `v171` | **Theorem 165** | All 6 members of the `d1151` class from double sums at `q = −e^{−t}` (`t = 0.01, 0.005, 0.0025`) matching `2^{−(d+e)/4} Ξ_{d,e}(−1)` (`< 2 × 10⁻⁵`), plus Remark 1's 4 relations at `ζ = i` (`< 10⁻⁴⁰`). | **PASSED** |
| `v171` | **Corollary 38** | Exact `Ξ_{d,e}(−1) = 1 − (ε_d + ε_e)r − ε_dε_e r²` (`< 10⁻⁴⁰`) and ratios `1, −1/2, 1/2, 0, −1/4, 1/4`. | **PASSED** |
| `v171` | **Observation M47** | (a) `d1243/(t·d1151) → 0.250000`; (b) **extended to even `N ≤ 24`**, confirming `Ξ_{2,2}(−1) = 0` is the unique zero among all 6 members. | **PASSED** |
| `v172` | **Lemma P166** | `max k_N = π²/(60N²)` (`N = 1, 3, 5, 7`), and (d) `P_e(w)` series vs closed form (`< 10⁻³⁵`). | **PASSED** |
| `v172` | **Theorem 166** | All 6 class-C members at `e(1/3), e(2/5), e(1/7)` from double sums extrapolated to `Ω_{d,e}(ζ)` (max rel. `5.17 × 10⁻⁶`). | **PASSED** |
| `v172` | **Observation M48** | **Extended to all primitive odd roots `N ≤ 25`**: zero zeros among all 6 members, smallest modulus `0.8950` at `(N = 3, h = 1, d349)`. | **PASSED** |
| `v173` | **Theorem 167** | Independent `κ_term` maximization (both parities, all 93 classes) verified across **all 6,544 census cells**: `0` cells above `κ_term`; Remark 3 `1/32` and `5/96` exact. | **PASSED** |
| `v173` | **Theorem 168** | Direct positive-term double sums at `q = e^{−t}` (`t = 0.01, 0.005`) for `(2, −1, 2; (−q), (−q))` and `(1, −1, 2; (−q), 1/(−q))` decreasing to `4π² κ_term`. | **PASSED** |
| `v173` | **Observation M49** | Exact `420 (192 even + 228 q = 1) / 1,580 / 4,544` cell split, `q = 1` `228 / 194 / 194` split, `181` non-rational `neither` functions matching the 3 algebraic dilogarithm values (`y³ + y² = 1, y⁴ + y³ = 1, y³ + y = 1`, no rational `p/q` with `q ≤ 500` within `5 × 10⁻⁸`, census fits `1/407, 7/4007, 112/3903` within `2 × 10⁻⁷`). | **PASSED** |
| `v174` | **Lemma P167** | Region bound verified directly via `Theorem 169` and `Theorem 171` numerical tails. | **PASSED** |
| `v174` | **Theorem 169** | All 19 classes (**all 194 functions**) satisfy hypotheses and match `1/(1 − s₁ y_c^b/2)` from double sums at `q = e^{−t}` (max err `3.55 × 10⁻⁶`). | **PASSED** |
| `v174` | **Theorem 170** | All 4 classes (**all 30 functions**) verified at `ζ = −1` (closed form `< 10⁻³⁵` and double sums max err `9.88 × 10⁻⁶`); Remark 2 `Ξ` recurrence (`N = 2, 4, 6, 8`, `< 10⁻³⁵`) and double-sum identity extended to **`q¹²⁰`**. | **PASSED** |
| `v174` | **Lemma P168** | `v(s) < w(s)`, `v(s) ≤ s + 1`, and `H_even ≤ π²/15 − U log(1/U)` verified directly across `(s, U, V)`. | **PASSED** |
| `v174` | **Theorem 171** | All 7 classes (**all 66 functions**) verified at `ζ = −1` (max err `3.81 × 10⁻⁵`), plus sample at `ζ = i` (`< 10⁻⁴`, verifying exact integer `E // 2 mod 4` when `a, d` odd). | **PASSED** |
| `v174` | **Corollary 39** | Census counts `228 = 34 + 194`, `93 = 96 − 3`, `181 = 166 + 15` verified directly from `report2.json`. | **PASSED** |
| `v174` | **Observation M50** | (a) Zeros of `Ξ` for `(2, ±1, 2)` **extended to even `N ≤ 16`**; (b) `f/(t·E₂)` at `−1` for `d1187 → −(1 + √2)/√2`, `d1315 → −(3/2)(1 + √2)/√2` (`< 5 × 10⁻⁴`); (c) all 66 constants non-zero **extended to even `N ≤ 22`** (`min mod = 1.1681`). | **PASSED** |
| `v175` | **Lemma P169** | (a) Exact Laurent polynomials in `p` **extended to `s ≤ 12, |k| ≤ 18`**; (b), (c) and `T_{s+N} = 2 T_s` **exact in `ℤ[ζ_N]` for even `N ≤ 30`**. | **PASSED** |
| `v175` | **Theorem 172** | Exact Laurent series to **`q³⁰⁰`**: (a) `k = −6..5`; (c) both identities (`i = −4..4`); (b) constructive proof replay for all 45 pairs `|i|, |j| ≤ 4, i + j ≤ 0`. | **PASSED** |
| `v175` | **Theorem 173** | Parts (i)–(v) verified from `Ξ` definition at **all 45 primitive even roots `N ≤ 20`** (`max rel. defect 1.08 × 10⁻⁴¹`), including `Σ Ξ = N²` (`N ≤ 10`). | **PASSED** |
| `v175` | **Theorem 174** | Certified 110-dps Arb ball arithmetic at `q = −e^{−t}` (`t = 0.01, 0.005, 0.0025`): `Theorem 172` (c) verified to **`1.21 × 10⁻¹⁰⁶`** relative; extrapolated limits `−(1 + √2)`, `r/2`, `r`, `1/4` (`< 10⁻⁴`). | **PASSED** |
| `v175` | **Corollary 40** | All 24 zero-volume functions covered; `𝔉(−6, 6) = 2Φ(6) + 2q^{−2}(2 − f₀)` exact to `q³⁰⁰`. | **PASSED** |
| `v175` | **Observation M51** | (a) **Extended to all even `N ≤ 160`** modulo two primes `P ≡ 1 (mod N)` per `N`: `3,320` total zeros (`1,890` for `N ≤ 120`), **0 extra zeros** beyond `Theorem 173` (iv); (b) linear algebra mod `2⁶¹ − 1` at `q = 3` on `|i|, |j| ≤ 7` confirms free dimensions `2` (symmetric) and `3` (twist) modulo corners. | **PASSED** |

---

## Proof readings

Every proof across all seventeen addenda (`v159`–`v175`) was read line by line before running code:

| Addendum | Proofs read | Findings |
| :--- | :--- | :--- |
| `v159` | `Lemma P155` | Complete; `aN + d` even for odd `N`, `Π_{j=0}^{N−1}(1 + ζ^j) = 2`. No gap. |
| `v161` | `Lemma P156`, `Corollary 32`, `Lemma P157` | Complete; formal Laurent shifts in `m, n`, all 6 reductions + compact form `(f)`, product `xy = (1 + x)(1 + y)` forcing `2x² + 2x + 1 = 0`. No gap. |
| `v162` | `Theorem 153` (a)–(d), `(A)`, `(B)`, `(U)` | Complete; diagonal iteration in `ℤ[[q]]` and cone regrouping `j = i − 1` including boundary `d = 0, 1`. No gap. |
| `v163` | `Lemma P158`, `Theorem 154`, `Theorem 155` | Complete; first-order recurrences for `σ_r, π_k`, Euler product, and `C₀` symmetrisation. No gap. |
| `v165` | `Theorem 156` | Complete; product perturbation `2^{N−1} Σ|a_i − b_i|`, split at `k₁ = k/2` (`b₀ = ⌊k/2⌋`), uniform summable majorant and dominated convergence. No gap. |
| `v166` | `Lemma P159`, `Theorem 157`, `Lemma P160`, `Theorem 158`, `Corollary 33` | Complete; uniqueness of `2M`-periodic solution in `P159 (iii)`, explicit analytic constants (`|G| ≤ 9/t`, `|(w; q)₂| ≤ 1 − δ′²/2`, `|T_n| ≤ (4/t) e^{h/t}`), and `j = 1, 2, 3` terms of `Corollary 33`. No gap. |
| `v167` | `Lemma P161`, `Theorem 159`, `Corollary 34` | Complete; lower/upper integral bounds, `h″ ≤ −2`, window/tail split, exact algebra `x*(φ − x*) + φ(2 − φ − x*) = 0`, and `λ(e)` recursion. No gap. |
| `v168` | `Lemma P162`, `Theorem 160`, `Theorem 161`, `Corollary 35` | Complete; `N`-step contraction `θ = 1 − δ′^N/2` on `𝓡`, residue-class integral comparison with `Σ F_c = log(1 − e^{−Ns})`, block-phase arc bound `κ ≤ 1`, and `J = 5N`. No gap. |
| `v169` | `Lemma P163`, `Theorem 162`, `Corollary 36`, `Theorem 163` | Complete; Vandermonde non-vanishing of `v`, unramified-5 field argument, conjugate recurrence `c_j`, and inner-sum uniform limit `2φ/√5`. No gap. |
| `v170` | `Lemma P164`, `Theorem 164`, `Corollary 37` | Complete; `v107` Schur polynomial identities evaluated via `[N; c](ζ) = 0`, all five `N mod 10` exponent cases checked both by hand and exactly in `ℚ(ζ_N)`, `T(ζ̄)` forcing `D_N = 0` for `5 | N`, and irrationality of repelling fixed point `u⁻` for `5 ∤ N`. No gap. |
| `v171` | `Lemma P165`, `Theorem 165`, `Corollary 38` | Complete; 2D Hessian `≤ −1`, peak `u = v = (log 2)/N`, 2D block-window argument, and `N = 2` algebra with `r = 1 + √2`. No gap. |
| `v172` | `Lemma P166`, `Theorem 166` | Complete; odd-`N` `Π(1 + wζ^c) = 1 + w^N`, uniform inner-sum convergence to `P_e(w)`, and odd-`N` block integrality (`N + d` even). No gap. |
| `v173` | `Theorem 167`, `Theorem 168` | Complete; uniform termwise bound across both parities and single-term Lipschitz lower bound at `q = e^{−t}`. No gap. |
| `v174` | `Lemma P167`, `Theorem 169`, `Theorem 170`, `Lemma P168`, `Theorem 171`, `Corollary 39` | Complete; strict concavity `(a − σ(U))(c + σ(V)) > (a − ½)c ≥ b²` in `Theorem 169`, envelope `g(U)` and `(1 − p + p²) − p(1 − p)² > 0` in `Lemma P168`, three-range `m` split with `m₀ = 6N` in `Theorem 171`. No gap. |
| `v175` | `Lemma P169`, `Theorem 172`, `Theorem 173`, `Theorem 174`, `Corollary 40` | Complete; `q`-Pascal shift, involution `l → 1 − l` for `4 | N`, induction on `s = −(i + j)`, character orthogonality `Σ Ξ = N²`, and order-`t` cancellation `4(r/2) − 3r = −r` in `Theorem 174`. No gap. |

---

## Own slips during script development

Recorded transparently (none reflects any defect in the addenda):

1. **Oscillating-class representative choice (`v159`):** picking the lowest-ID member of every class landed on an oscillating member of one of the two `1.328182` classes, where `β` swings outside `1 ± 0.06`; switching those two classes to the addendum representatives (`d3768`, `d2075`) and adding an explicit oscillation check on `d2236` (`N = 301..361`) matched the table of `v159 §4`.
2. **`python-flint` `fmpz_series.__eq__` quirk:** in this version of `python-flint`, `a == b` can return `False` for two `fmpz_series` objects with identical coefficients and truncation order. Replaced with explicit coefficient-by-coefficient comparison `assert_ser_eq(a, b, N)`.
3. **Canonicalized `cands2.json` coefficients (`v161`, `v163`):** `cands2.json` strips the constant term and leading zeros and normalizes under `±f(±q)`; updated the coefficient check to verify membership among those four canonical forms.
4. **`flint.arb.mid()` string formatting (`v166`, `v167`):** `str(x.mid())` includes Arb radius brackets (`"[... +/- ...]"`), causing `mpmath.mpf(...)` to fail; switched to `x.str(digits, radius=False)`.
5. **Census stage alignment (`v165`):** `report2.json`'s `cells` string corresponds to `stageA`–`stageC` (`1,525` odd `Q`, `252` even non-`Q`), while `stageD.jsonl` adds `56` further odd-order cells (all bounded); verified both explicitly.
6. **Float64 literals in `Lemma P159` (i) and precision in `Observation M44` (a) (`v166`):** passing Python `complex` literals capped `mpmath` accuracy at `10⁻¹⁶`; and computing `σ_r(ρζ)` at `1 − ρ = 0.001` with `dps = 120` suffered catastrophic cancellation from `e^{π²/(24 ε)}` terms (the same pitfall noted in the earlier check). Switching to `mp.mpc` strings and `dps = 300` fixed both cleanly.
7. **Slow dilogarithm inside Nelder–Mead and rational-distance threshold (`v173`):** calling `mpmath.polylog` inside `scipy.optimize.minimize` took `> 250 s`; switching to C-level `scipy.special.spence(1 − z)` reduced Section 15 to `11.1 s`. Also `1/407` lies `6.91 × 10⁻⁸` from `0.002456933...` (just inside our initial `10⁻⁷` threshold, matching `v173 §2`'s census fit `1/407`).
8. **Upper clip in `np.clip` (`v174`):** `np.clip(-En * t - log_p - sh, -700, 0)` silently clipped positive shifted peaks of `Φ(e + 2bm)` when `b = −1, e = 0` (`m ≥ 1`), causing a 2.5% error at `ζ = i`; raising the upper clip to `500` restored `5 × 10⁻⁵` agreement.
9. **Table bounds and root-count typo (`v162`, `v166`, `v168`, `v174`, `v175`):** initial index caps on `P_d` (`32 → 45`), `shift` on `π_k` (`0 → 45`), `compute_lambda_range` (`6 → 8` at `N = 2`), `Phi_rat` (`44 → 68`), `S_part` (`k ≤ 8 → k ≤ 14` to reach `(−4, −4)`), and `n_roots_173` (`47 → 45` for even `N ≤ 20`) were corrected before the clean final run.
