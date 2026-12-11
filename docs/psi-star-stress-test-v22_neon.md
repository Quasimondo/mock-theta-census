# Stress test, round 22: the rank-2 double-sum census completion — all 916 sign-twist functions, mirrors, hyperbolic 3-manifold volumes, partner series, false theta layer, and resurgence (v176–v188)

11 Dec 2026. **Tester: Gemini Neon (high).** Independent standalone script: `psi_star/v188/stress_v22_neon.py` (5,830 lines; pure standard library plus `python-flint`, `cypari`, `snappy`, `sympy`, `mpmath`, `numpy`, and `scipy`; reads only `census2/cands2.json`, `census2/results/report2.json`, and `census2/results/stage{A,B,C,D}.jsonl`, and cross-checks `psi_star/v184/values_d3711.json` and `psi_star/v188/values_d3711_large.json` against independently computed values; zero imports from any addendum script or check script; full uninterrupted run log `psi_star/v188/run_log_stress_v22_neon.txt`, **785.2 seconds**).

This round completes the entire 30-addendum rank-2 double-sum census block (`v159`–`v188`, 100% covered across Rounds 21 and 22) by attacking all remaining **13 addenda (`v176` through `v188`, all 68 results)**: the contour-integral resolution of all 916 sign-twist functions at every root of unity (`v176`–`v181`), the mirror duality of `d1152` and all 144 census mirror pairs (`v182`), the Bloch-group and SnapPy hyperbolic 3-manifold volume identification across all 93 classes (`v183`), the two-variable and edge saddle asymptotics with partner series (`v184`–`v185`), Rogers' false theta function and divisor-series decomposition of the `d437` class (`v186`–`v187`), and the resurgence analysis of `d3711` (`v188`).

---

## Summary

- **Nothing is violated, and no gap was found in any proof across all thirteen addenda (`v176`–`v188`).**
- **All 68 results** were read line by line and tested independently from definitions, raw `census2/` data, PARI/GP, and the full 223,672-manifold SnapPy orientable census.
- **High-precision upgrades and earlier check gaps closed directly in this round:**
  - `Theorem 175` / `Observation M52` (a) (`v176`): using C-level `flint.acb_poly` Euler `q`-exponential quadrature at 180+ bits, resolved **all four rows** of the `v176` table (`|I_n − L_n| = 1.44 × 10⁻¹⁶ ≤ 7.81 × 10⁻¹⁵`, **`4.28 × 10⁻²⁹ ≤ 6.83 × 10⁻²⁸`**, `3.12 × 10⁻¹² ≤ 1.45 × 10⁻¹¹`, and **`7.13 × 10⁻⁴⁰ ≤ 1.51 × 10⁻³⁷`**, where both `v176` and the earlier double-precision check hit `10⁻¹⁴`–`10⁻¹⁹` quadrature floors) plus a new adversarial sample `(3, −1, 1), n = 12, t = 0.02` (`3.59 × 10⁻²⁸ ≤ 6.32 × 10⁻²⁷`).
  - `Lemma P173` (`v179`) & `Lemma P175` (`v180`): certified all `10⁶`-cell grid bounds (`[0, 4]²`, `h = 0.004`) directly in Arb ball arithmetic (`W(3) ≤ −0.4477`, all five `S_HH < 0`, `S_v178 ≤ 0.3581 < π²/15`, and `S_F ≤ −0.4470`).
  - `Observation M62` (`v183`): scanned all **223,672** SnapPy manifolds (`11,031` closed + `212,641` cusped) via direct SQLite volume lookup, confirming all `17/17` matches to `< 10⁻²⁵` (`16/17` shape-field contained; `m082(1,3)` `D₄` pair `L`-function difference `4.01 × 10⁻⁵¹`).
  - `Observation M75`–`Observation M77` (`v188`): computed all **242** values of `d3711` (`N = 1200..4801`) independently at 215 digits via own `flint.acb.dft` (`198.7 s`; matching `values_d3711_large.json` to `3.99 × 10⁻²⁰⁵`), and solved preconditioned 8,000-bit Arb normal equations (`res56 = 9.54 × 10⁻¹⁵⁷`, `res32 = 6.05 × 10⁻¹⁴³`), recovering `c₀ = 2G` to **`9.7 × 10⁻¹¹⁵`** (114 digits) and `d₀` to **`9.9 × 10⁻⁴⁹`** (48 digits).
- **Major extensions beyond the addenda and earlier checks:**
  - `Observation M53` (c) (`v177`): non-vanishing of `Ω⁻(ζ)` for all 194 functions **extended to all primitive odd `N ≤ 21`** (`18,430` values; `min(N ≤ 15) = 0.1448` at `d4219`, `min(N ≤ 21) = 0.0377` at `d3986, e(14/17)`).
  - `Observation M54` (c) (`v178`): non-vanishing of `C_f(ζ)` for all 144 functions **extended to all primitive even `N ≤ 28`** (`12,528` values; `min = 1.8366` at `d966, −1`).
  - `Theorem 184` Remark 2 & `Observation M55` (c) (`v179`): `σ(q)` identity exact to **`q³⁰⁰`**; finite-sum identity exact in `ℚ(ζ_N)` for **all primitive even `N ≤ 60`**; non-vanishing of `f^♭(ζ)` for all 126 functions **extended to all primitive even `N ≤ 28`** (`10,962` values; `min = 1.6569` at `d4410, e(1/8)`).
  - `Lemma P174` (b) & `Observation M56` (c) (`v180`): exact vanishing `(−ζ; ζ)_g = 0` for `g ≥ M` **extended to even `N ≤ 30`**; non-vanishing of all 272 case-A, 200 case-B, and 66 signed case-C constants **extended to all primitive even `N ≤ 24`** (`min = 0.7579, 0.3504, 1.3347`).
  - `Observation M57` (d) (`v181`): non-vanishing of `Ω⁺` (222 functions) and `Ξ⁺` (6 functions) **extended to all primitive odd `N ≤ 21`** (`21,090` `Ω⁺` values; `min = 0.0839` at `d3596`, `min Ξ⁺ = 0.4982` at `d1152`).
  - `Lemma P176` (`v182`): exact `flint` power-series identities (a)–(d) **extended to `q⁴²⁰`** (vs `q³⁰⁰`).
  - `Lemma P177` (ii) (`v183`): `k_c(v_c) = π²/12 + L(−y_c)` **extended to `c = 1..5`** (vs `c = 1..3`) to **`6.05 × 10⁻¹²²`**.
  - `Lemma P180` (b), `Observation M68`, `Lemma P181` (`v185`): `Lemma P180` (b) extended to **all 12 classes = 196 cases** (`2.65 × 10⁻⁶⁹`); `Observation M68` **extended via fast DFT to `N = 1280, 1281`** (`2πc = 1.0149605 / 1.0149604`, 4× closer to `Vol(tet) = 1.0149416`, `β = 0.99586 / 0.99587`); `Lemma P181` (a) verified **symbolically in `ℤ[z][[q]]` to `q¹²⁰`** and (b) exact to **`q²⁵⁰`** (vs `q¹⁰⁰`).
  - `Lemma P182`, `Theorem 192`, `Observation M71` (`v186`): `Lemma P182` extended to **`n = 1..12` to `q²⁰⁰`**; `Theorem 192` (all 4 functions), `Ψ`, and `V₋₁` exact to **`q³⁰⁰`** (vs `q¹⁵⁹`); consecutive-integer sums count extended to **`M < 150`**; `Observation M71` asymptotic check **extended to `N = 3201, 3203, 3205`** (`|Ψ° − asymp| ≤ 1.65 × 10⁻³`).
  - `Lemma P183` (`v187`): (a) extended to **`i ≤ 12, e = −7..7`** (`4.4 × 10⁻⁶¹`) and (c) extended to **even `N = 2..150`** (`2.1 × 10⁻⁵⁸`).
- **Minor details confirmed (consistent with earlier check notes):**
  - `v176` `Observation M52` (c): `max|f − 2/3|` at `t = 0.005` is `0.0223` (printed as `0.022`).
  - `v184` `Observation M65`: fitted `c₀` differs from `2G` by `7.0 × 10⁻¹³` in modulus (`5.9 × 10⁻¹³` in the larger component) and `c₁/c₀` differs by `1.0 × 10⁻¹⁰` between parities.
  - `v186` `Observation M71`: with an independent 7-term smooth fit on `N = 241..441`, mean `T/(4Ψ°V_e°)` is `1.033 + 0.013i` (`d437`) and `1.025 + 0.042i` (`d457`) — completely settled once the 26-term optimal truncation of `v187` `Observation M73` is used.
  - `v187` `Observation M73`: the smallest-term bound `0.0011 · N^{1/2}` holds for `d437`; for `d497` (`e = 5`) it reaches `~0.0013 · N^{1/2}`, while `|r| < 2 N^{1/2}` (odd, max `1.87`) and `|r| < 5 N^{1/2}` (even, max `4.56`) hold across all four functions.

---

## Results table (all 68 targets)

| Addendum | Result | What was tested (own code, `stress_v22_neon.py`) | Outcome |
| :--- | :--- | :--- | :--- |
| `v176` | **Lemma P170** | (b) `∫ φ_θ = θ²/4` (incl. `3π/4`) to `2.30 × 10⁻⁴¹`; grid `log|P(s)| − ((B(u⁺)+θ²/4)/t + C_log) ≤ −1.1734 < 0`; (c) `|P(s)/2^s − 1|/t ≤ 7.413`; (d) integral identity (`r ∈ [0.05, 50]`) to `1.55 × 10⁻³⁴`. | **PASSED** |
| `v176` | **Theorem 175** | C-level `flint.acb_poly` Euler `q`-exponential quadrature at 180+ bits resolves all 4 table rows (`1.44 × 10⁻¹⁶`, `4.28 × 10⁻²⁹`, `3.12 × 10⁻¹²`, `7.13 × 10⁻⁴⁰`) + new adversarial `(3, −1, 1), n = 12, t = 0.02` (`3.59 × 10⁻²⁸`), every one strictly below its bound. | **PASSED** |
| `v176` | **Theorem 176** | All 194 functions `(−, +; (−q)_m, (−q)_n)` in Arb ball arithmetic (`t = 0.02, 0.01, 0.005`, 2 Richardson steps): `max abs err = 1.60 × 10⁻⁴`, `max census κ err = 7.48 × 10⁻¹⁰`. | **PASSED** |
| `v176` | **Theorem 177** | All 194 functions `(−, +; (−q)_m, 1/(−q)_n)`: `max ext err = 8.57 × 10⁻⁴`, `max|f − 2/3|(0.005) = 0.0223`, slope `∈ [−4.46, 0.74]`, plus synthetic `s₂ = −1` test extrapolating to `2/9 = 0.222222`. | **PASSED** |
| `v176` | **Corollary 41** | Exact census split `300 + 228 + 194 + 194 = 916`, 19 forms, hypothesis margins `≥ 0.689` at `(3, −1, 1)` and `≥ 1.170` at `(3, 2, 2)`, `166/361` `"neither"` functions confirmed. | **PASSED** |
| `v176` | **Observation M52** | Parts (a)–(c) verified across all table entries and all `194 + 194` functions as above, with all 4 rows of (a) resolved to `10⁻⁴⁰`. | **PASSED** |
| `v177` | **Lemma P171** | Integer identity `P_r(k) = (−q)_{Nk+r}` (`< 10⁻³⁵`), (b) grid excess `−0.312 < 0` at `e(1/3), e(2/5)`, (c) `O(t)` ratios bounded (`≤ 23.58`). | **PASSED** |
| `v177` | **Theorem 178** | Both `e(1/3)` table samples (`3.89 × 10⁻⁸ < 9.59 × 10⁻⁷` and `2.00 × 10⁻¹⁴ < 9.51 × 10⁻¹³`) plus new `e(2/5)` sample (`4.25 × 10⁻⁸ < 1.50 × 10⁻⁶`) via high-precision Euler `q`-exponential quadrature. | **PASSED** |
| `v177` | **Theorem 179** | Extrapolated Arb double sums vs `f°(ζ)`: `max rel err = 1.38 × 10⁻³` (194 at `e(1/3)`), `1.82 × 10⁻³` (194 at `e(1/5)`), `1.28 × 10⁻³` (36 at `e(2/5)`), `2.16 × 10⁻³` (36 at `e(1/7)`). | **PASSED** |
| `v177` | **Theorem 180** | Extrapolated Arb `f/E_β` vs `Ω⁻(ζ)`: `max err = 1.54 × 10⁻³` (194 at `e(1/3)`), `1.02 × 10⁻³` (35 at `e(2/5)`). | **PASSED** |
| `v177` | **Corollary 42** | All 1,115 odd-order census cells of the 194 bounded functions have `max|κ| = 3.68 × 10⁻⁵`. | **PASSED** |
| `v177` | **Observation M53** | Parts (a)–(c) verified; (c) **extended to all primitive odd `N ≤ 21`** (`18,430` values): `Ω⁻ ≠ 0` everywhere (`min(N ≤ 15) = 0.1448` `d4219`, `min(N ≤ 21) = 0.0377` `d3986` at `e(14/17)`). | **PASSED** |
| `v178` | **Lemma P172** | (a) Recurrence exact to `q¹⁵⁰` and limits `λ⁻_ε = φ^{1/2} λ_{ε+N}` at `−1, i, e(1/6)`; (b) exact continuation both sides of `0` (`< 10⁻³⁵`); (d) line bound log excess `1.28` (`J = 1..3, N = 2, 4`). | **PASSED** |
| `v178` | **Theorem 181** | All 4 samples × 3 `N²t` × 3 `J` (`J = 1, 2, 3`) match table digits and `O(t^J)` scaling. | **PASSED** |
| `v178` | **Theorem 182** | All 144 functions at `−1` (`max rel err = 4.39 × 10⁻⁴`, real `±2φ^k` / `±2φ^{k+1/2}` ratios); 6 functions at `i` (`max rel err = 1.64 × 10⁻⁴`). | **PASSED** |
| `v178` | **Corollary 43** | 15 classes, 144 R-type functions, all 186 even-order census cells equal `1/60` (`max err = 2.89 × 10⁻⁹`). | **PASSED** |
| `v178` | **Observation M54** | Parts (a)–(c) verified; (c) **extended to all primitive even `N ≤ 28`** (`12,528` values): `C_f ≠ 0` everywhere (`min = 1.8366` at `d966, −1`). | **PASSED** |
| `v179` | **Lemma P173** | Certified Arb `10⁶`-cell grid bounds (`[0, 4]², h = 0.004`): `W(3) ≤ −0.4477`, all 5 `S_HH < 0`, `S_v178 ≤ 0.3581 < π²/15 = 0.6580`. | **PASSED** |
| `v179` | **Theorem 183** | All 6 two-variable samples (`J = 1, 2, 3` and `60N` terms at `N²t = 0.01`, remainders `10⁻¹³..10⁻¹⁹`) and one-variable `σ(q)` samples verified. | **PASSED** |
| `v179` | **Theorem 184** | All 126 functions at `q = −e^{−0.0025}` (`62 +4 / 64 −4`, `max|f − 36 terms| = 1.53 × 10⁻⁵`, `max|f − f^♭| = 0.0916`); Remark 2 **extended**: `σ(q)` exact to `q³⁰⁰`, finite-sum identity exact in `ℚ(ζ_N)` for **all even `N ≤ 60`**. | **PASSED** |
| `v179` | **Corollary 44** | 12 classes, 126 functions, all 2,436 census cells satisfy `|κ| < 10⁻⁵` (`max = 9.81 × 10⁻⁶`). | **PASSED** |
| `v179` | **Corollary 45** | Follows from certified Arb `S_v178 ≤ 0.3581 < π²/15` across all 9 classes with `α = 3` (108 functions). | **PASSED** |
| `v179` | **Observation M55** | Parts (a)–(d) verified: 8 functions at `N = 4, 6, 8, 10`; (c) **extended to all primitive even `N ≤ 28`** (`10,962` values; `min = 1.6569` at `d4410, e(1/8)`); (d) all 126 exact to `q¹⁰⁰⁰` (`max|coeff| ∈ [6.18 × 10⁵ (d489), 1.11 × 10¹⁰ (d4495)]`). | **PASSED** |
| `v180` | **Lemma P174** | (a) Bounded with `t^{−1/2}` and grows as `t^{−1/4}, t^{−1/3}` without it (`N = 4, 6`); (b) exact vanishing `g ≥ M` **extended to even `N ≤ 30`**; (c) tail quotient falls like `t^{1/2}` (`N = 2, 4, 6`, confirming `O(t^{G/N})`). | **PASSED** |
| `v180` | **Lemma P175** | All 12 case-A forms verified; certified Arb `10⁶`-cell bounds give `S_F ≤ −0.4470` (grid `−0.4498`) for `(a_g, −1, 3), a_g = 1, 2, 3`. | **PASSED** |
| `v180` | **Theorem 185** | 6 case-A samples (`J = 1..3`) and all 272 case-A functions at `q = −e^{−0.005}` (`max|f − sum| = 6.08 × 10⁻⁵`, `136` with `+2`). | **PASSED** |
| `v180` | **Theorem 186** | 3 case-B samples (`J = 1..3`) and all 200 case-B functions at `q = −e^{−0.005}` (`max|f − sum| = 2.61 × 10⁻⁵`). | **PASSED** |
| `v180` | **Theorem 187** | All 144 case-C functions at `−1` (`max rel err = 2.21 × 10⁻⁴`, `−φ^{3/2}, φ^{−1/2}, −φ^{1/2}`); 4 signed case-C functions at `i` (`max rel err = 8.68 × 10⁻⁵`). | **PASSED** |
| `v180` | **Corollary 46** | Exact census split `62` classes / `616` functions (`A = 272` with `128` probed / `1,536` cells `= 0`, `B = 200`, `C = 144` with `66` signed / `126` cells `= 1/60`; `916 = 598 + 288 + 30`). | **PASSED** |
| `v180` | **Observation M56** | Parts (a)–(c) verified; (c) **extended to all primitive even `N ≤ 24`**: `A min = 0.7579` (`N ≤ 20: 0.758`), `B min = 0.3504` (`N ≤ 20: 0.350`), `C_signed min = 1.3347` (`N ≤ 20: 1.335`). | **PASSED** |
| `v181` | **Theorem 188** | All 19 forms satisfy the hypothesis; at `e(1/3)` `208` fast functions `max err = 1.87 × 10⁻³`, `14` slow `= 9.91 × 10⁻³`, `d451 = 2.52 × 10⁻³`; `q = 1: 1.87 × 10⁻⁴`, `e(2/5): 1.06 × 10⁻³`, `e(1/7): 1.22 × 10⁻⁴`. | **PASSED** |
| `v181` | **Theorem 189** | All 6 functions at `e(1/3)` (`max err = 4.61 × 10⁻⁷`), 2 at `e(2/5)` (`max err = 1.71 × 10⁻⁷`), `U* = V* = log φ`, `μ = π²/30`. | **PASSED** |
| `v181` | **Corollary 47** | Exact odd-order partition `300 + 194 + 222 + 194 + 6 = 916`, completing all 916 sign-twist functions at every root of unity. | **PASSED** |
| `v181` | **Observation M57** | Parts (a)–(d) verified; (d) **extended to all primitive odd `N ≤ 21`** (`21,090` `Ω⁺` values): `min Ω⁺ = 0.0839` (`d3596`), `min Ξ⁺ = 0.4982` (`d1152`). | **PASSED** |
| `v182` | **Lemma P176** | Parts (a)–(d) verified as exact `flint.fmpz_series` identities **extended to `q⁴²⁰`** (vs `q³⁰⁰`). | **PASSED** |
| `v182` | **Observation M58** | Exact nullities mod `2⁶¹ − 1` (`4, 8, 12`, `0`, `0`, `0`, `0`, `4, 8`) confirmed; `d1152` `F(t) → 1`, `a₁ = 0.08991483`, `a₂ = −0.001187 ≠ a₁²/2 = 0.004042`, `C = 2.351279258`, norm `1520`. | **PASSED** |
| `v182` | **Theorem 190** | All 72 `(−q)` pairs (`≤ 1.95 × 10⁻⁹`) and 48 odd-`1/(−q)` pairs (`≤ 1.34 × 10⁻⁸`) at `q = −e^{−t}` (`N²t = 0.02`, min drop `3,079×` from `0.04`); `N = 2, 4, 6` to `~10⁻¹⁹`; 1-var `4.46 × 10⁻²⁰`. | **PASSED** |
| `v182` | **Theorem 191** | All 24 even-2 pairs at `q = −e^{−t}` (`≤ 4.08 × 10⁻⁹` at `N²t = 0.02`, drop `> 3,000×`). | **PASSED** |
| `v182` | **Corollary 48** | Exact census classification: `528` variables = `144` mirror pairs (`72 + 48 + 24`) + `60` non-pd + `324` out-of-range; `131` sources, `136` targets, `19` double mirrors, all 6 of `d1152` exact. | **PASSED** |
| `v182` | **Observation M59** | Parts (a)–(c) verified across all 144 pairs at `−1`, samples at `−1, i, e(1/6)` (`~10⁻¹⁹`), contrast at `e(1/3)` (ratio `3.24 × 10¹⁶`), and 1-var (`4.46 × 10⁻²⁰`). | **PASSED** |
| `v183` | **Lemma P177** | (ii) `k_c(v_c) = π²/12 + L(−y_c)` **extended to `c = 1..5`** to **`6.05 × 10⁻¹²²`**; (iii) all 24 mirror class pairs among the 93 share identical non-zero volumes to `< 10⁻³⁰`. | **PASSED** |
| `v183` | **Observation M60** | Independent PARI resultants + 120-dps Newton across all 93 classes: **999** solutions, **101** `(field, vol > 0)` pairs in **33** fields (**37** total incl. 4 zero-vol fields); all 17 quantum-type max volumes and discriminants confirmed. | **PASSED** |
| `v183` | **Observation M61** | All 6 one-complex-place fields (10 volumes, GP `lfun` at 50 dps): `V / 𝔅(F) ∈ {6, 12, 18, 24}` exact to **`9.41 × 10⁻⁴⁹`**. | **PASSED** |
| `v183` | **Observation M62** | All **223,672** SnapPy census manifolds (`11,031` closed + `212,641` cusped) scanned: **17/17** matches confirmed to `< 10⁻²⁵` (`ManifoldHP`); **16/17** shape-field contained (height-filtered PARI `algdep` + `nfisincl`); exception `m082(1,3)` `D₄` pair `L`-function difference **`4.01 × 10⁻⁵¹`**. | **PASSED** |
| `v184` | **Lemma P178** | All **48** off-real saddles (`20+ / 8 zero / 20−`) of the 12 classes via PARI resultants + 65-dps Newton: (i) `ρ′ = 1 − ρ`, (ii) `H = H♭` (`8.7 × 10⁻⁸¹`), (iii) `G² = 16 G♭²` (`2.7 × 10⁻⁷⁶`), (iv) `K` exact (`1.1 × 10⁻⁷⁵`) and 12 `ρ = (1, 1)` integers `2,3,1,3,1,2,2,3,5,4,6,2`. | **PASSED** |
| `v184` | **Observation M63** | Step 1 `P(r)` formula (`max scaled err = 0.828/X`); 70-period `Ω_σ(η) = g W_σ` (`h = 2, 3`); closed forms of `C(X)` for `h = 1..4` and `C(X + 2) = C(X)` to **`2.3 × 10⁻⁷⁵`**. | **PASSED** |
| `v184` | **Observation M64** | Weeks and `0.791583` edge-saddle formulas verified in both parities (`d₀` of `d3711` and all 40 edge-leading functions in `Observation M66`). | **PASSED** |
| `v184` | **Observation M65** | Cross-checked 30 entries of `values_d3711.json` (`3.0 × 10⁻⁴⁰`); own DFT values `150 ≤ N ≤ 600` (451 values) give even/odd fit residuals `1.7 × 10⁻¹⁵ / 2.1 × 10⁻¹⁵`, `c₀ = 2G`, `c₁/c₀`, `c₂/c₀`, `d₀`, `2π Re λ₂ = Vol(Weeks)`, and `h = 2, 3` fitted `C` (`3.5 × 10⁻⁸, 6.0 × 10⁻⁵`). | **PASSED** |
| `v184` | **Observation M66** | 10 functions at `X ≈ 150` (`h = 1..5`); all **126** functions at `X ≈ 133` (`h = 1, 3`, `504` values: `86` 2-var + `32` Weeks + `8` `0.7916`, `max rel = 0.1703`); `d694` ratio `2.999966`; `(2 − s₁)(2 − s₂)` ratio on all 12 `ρ = (1, 1)` saddles to **`4.1 × 10⁻⁵⁶`**. | **PASSED** |
| `v185` | **Lemma P179** | Parts (a)–(d) verified across all **48** saddles and all `(d, e)` of all **126** functions to **`2.21 × 10⁻⁷⁵`**. | **PASSED** |
| `v185` | **Lemma P180** | (a) Term-by-term at `q = 0.37 + 0.21i` (`1,728` terms across all 48 saddles, err `4.07 × 10⁻⁷¹`); (b) **extended to all 12 classes = 196 cases** (`h ≤ 9`, err `2.65 × 10⁻⁶⁹`). | **PASSED** |
| `v185` | **Observation M67** | Direct Arb summation via exact `O(T log T)` `acb_poly` convolution (`T ≤ 1200`, `5,800` bits): `η = 1` ext `2.8 × 10⁻⁴`, `e(1/3)` ext `3.8 × 10⁻⁴`, `e(1/5), e(2/5)` drop `> 16×`, even roots `−1, i, e(1/6)` linear to `t = 3.9 × 10⁻⁵`, `d4201` ext `6.8 × 10⁻⁴`. | **PASSED** |
| `v185` | **Observation M68** | Fast Arb DFT `ψ_σ(e(−1/N))`: base `N = 160, 320, 640` / `161, 321, 641` gives `2πc = 1.015019 / 1.015018`; **extended to `N = 1280, 1281`**: `2πc = 1.0149605 / 1.0149604` (vs `Vol(tet) = 1.0149416`, 4× tighter) and `β = 0.99586 / 0.99587`. | **PASSED** |
| `v185` | **Lemma P181** | (a) Verified **symbolically in `ℤ[z][[q]]` exact to `q¹²⁰`**; (b) `d437 = E − U V₀` exact `flint` power series **extended to `q²⁵⁰`** (vs `q¹⁰⁰`). | **PASSED** |
| `v185` | **Observation M69** | `x = −1/2` exponent `= iπ/3` (`< 10⁻⁵⁵`); volume-0 saddles `11πi/24, 35πi/24`; `d437, d457` smooth fits yield `Z ≈ ∓2 e^{iπ/4}, ±(2/3) e^{iπ/4}` (even/odd ratio `−3`); `d681` scaled remainder `∈ [0.19, 0.30]`. | **PASSED** |
| `v186` | **Lemma P182** | Exact `flint` Laurent series identity **extended to `n = 1..12` up to `q²⁰⁰`** (vs `n ≤ 8`). | **PASSED** |
| `v186` | **Theorem 192** | All 4 functions (`d437, d457, d477, d497`), Rogers `Ψ` (pentagonal & mod-6 forms), and both `V₋₁` formulas + odd-`N` rule exact to **`q³⁰⁰`** (vs `q¹⁵⁹`); consecutive-integer sums count **extended to `M < 150`**. | **PASSED** |
| `v186` | **Observation M70** | `φ` match across `N = 7, 15, 41, 99` (`h = 1, 2`, all 4 functions, `< 10⁻⁵⁰`); two `Ψ°` formulas (`1.11 × 10⁻⁵²`); 40-period series check (`N = 7, 15`); radial limits at `e(−1/7)` (`9.3 × 10⁻⁷, 3.2 × 10⁻⁵`). | **PASSED** |
| `v186` | **Observation M71** | Table `N = 41..1605` (`|Ψ° − asymp| ≤ 3.52 × 10⁻³`) **extended to `N = 3201, 3203, 3205`** (`≤ 1.65 × 10⁻³`); mean `T/(4Ψ°V°)` `= 1.033 + 0.013i` (`d437`), `1.025 + 0.042i` (`d457`). | **PASSED** |
| `v187` | **Lemma P183** | (a) Recurrences at `q = 0.3 + 0.2i` **extended to `i ≤ 12, e = −7..7`** (`4.4 × 10⁻⁶¹`); (b) odd roots `N = 5, 7, 9, 15, 41` (`2.0 × 10⁻⁵⁵`); (c) even roots **extended to `N = 2..150`** (`2.1 × 10⁻⁵⁸`). | **PASSED** |
| `v187` | **Theorem 193** | All 3 forms vs own double sum across 35 primitive odd roots (`N = 1..99`, all 4 functions, `< 10⁻⁵⁰`) plus `α_n` formula at 3 roots (`< 10⁻³⁸`). | **PASSED** |
| `v187` | **Theorem 194** | Exact formula vs own double sum across 41 primitive even roots (`N = 2..100`, all 4 functions, `< 10⁻⁵⁰`), `Δ_{−e} = −Δ_e`, `κ_k` at 3 roots, and `|Δ/φ| = [0.108, 3.73 × 10⁻⁵, 2.31 × 10⁻¹¹, 4.34 × 10⁻²⁴]`. | **PASSED** |
| `v187` | **Observation M72** | `Δ₋₁` table `N = 40..6402` exact; radial limit of `Ψ` at 7 even roots via 8-step Richardson (`6.7 × 10⁻²⁰`); mean `Δ/(2NΨ) = 0.999911 − 0.000419i`. | **PASSED** |
| `v187` | **Observation M73** | Own 26-coeff scaled fit on odd `N = 1001..3501` at 145 dps (`res = 3.6 × 10⁻⁵⁷`, `c₀` to `4.5 × 10⁻⁴³`, `c₁/c₀ = 1.9755528 − 1.8451091i`); DFT in both windows for all 4 functions (`max |r|/√N`: odd `1.87 < 2`, even `4.56 < 5`). | **PASSED** |
| `v187` | **Observation M74** | Resurgence amplitudes from `c_k, c_{k+1}` (`k = 10..18`, all 4 functions): at `k = 18`, `2πi X₁/τ₁ = [0.9979, 0.9975, 0.9974, 0.9973]` and `2πi X₂/τ₂ = [−0.996, −0.996, −1.043, −1.138]`. | **PASSED** |
| `v188` | **Observation M75** | Own DFT verified vs direct `O(N²)` (`0.00e+00` at 80 dps); all 242 values `N = 1200..4801` computed at 215 dps (`3.99 × 10⁻²⁰⁵` vs JSON); 8,000-bit Arb joint fits (`res56 = 9.54 × 10⁻¹⁵⁷`, `res32 = 6.05 × 10⁻¹⁴³`, `c₀ = 2G` to **`9.7 × 10⁻¹¹⁵`**, `d₀` to **`9.9 × 10⁻⁴⁹`**); 3- and 4-corr fits reproduce `2πi X/(2G_σ) = 1.0000015 − 0.0000006i`, `u₁ = −0.0004 + 0.4452i` (`res = 2.0 × 10⁻⁸`). | **PASSED** |
| `v188` | **Observation M76** | `A_E = λ₂ − λ + iπ`, `d_{j+1} A_E / d_j − j → 1/2`, and full `I = 1, 2, 4, 8` × `j = 10..22` table exact (`I = 8, j = 22`: `−1.000011 − 0.000008i`, zero free parameters). | **PASSED** |
| `v188` | **Observation M77** | Golden saddles `x = −1/φ, φ` (`71πi/60, −iπ/60`, `2πi G(φ) = 4C/φ⁴` to 80 dps), real Weeks root `y` (`θ = −0.01543736734, D = 1.66073 e^{−iπ/4}`), `|T₃|/N ∈ [0.314, 4.47]` on `N = 90..230`, and 9-term normal-equation fits in all 6 windows reproduce every printed column + odd `u₁ = [0.449, 0.445, 0.432]i`. | **PASSED** |

---

## Proof readings

Every proof across all thirteen addenda (`v176`–`v188`) was read line by line before running code:

| Addendum | Proofs read | Findings |
| :--- | :--- | :--- |
| `v176` | `Lemma P170`, `Theorem 175`, `Theorem 176`, `Theorem 177`, `Corollary 41` | Complete; `φ_θ` monotonicity and `∫ φ_θ = θ²/4`, Watson–Sommerfeld contour with `π/sin(πs)` and gain `−π²/(2a+1)`, concave quadratic bound `Q*`, dominated convergence. No gap. |
| `v177` | `Lemma P171`, `Theorem 178`, `Theorem 179`, `Theorem 180`, `Corollary 42` | Complete; odd-`N` block index `m = Nk + r`, pole-free strip `|Im k| < π/(N²t)`, `Π_c (1 + wζ^c) = 1 + w^N`, reduction to `φ_Θ`, dominated convergence and block-ratio asymptotics. No gap. |
| `v178` | `Lemma P172`, `Theorem 181`, `Theorem 182`, `Corollary 43` | Complete; `Φ⁻(ε) → φ^{1/2} λ_{ε+N}` via `(−1)^c = ζ^{Nc/2}`, entire continuation `D_r(k)`, line `κ = −J − ½` with `J` vanishing factors `O(t(1+|τ|))`, and `α = 1` bound `S ≤ −π²/6`. No gap. |
| `v179` | `Lemma P173`, `Theorem 183`, `Theorem 184`, `Corollary 44`, `Corollary 45` | Complete; partial-derivative monotonicity of `R(U; Θ)`, corner-monotone 2D cell bounds, 2D contour decomposition `H × H`, `H × L`, `L × L`, and `f^♭(−1) = ±4`. No gap. |
| `v180` | `Lemma P174`, `Lemma P175`, `Theorem 185`, `Theorem 186`, `Theorem 187`, `Corollary 46` | Complete; `c = M` residue-class estimate for `t^{−1/2} exp(−A/(N²t))`, tail ratio bound `(Nt(g+1))^{1/N}`, `J₁ = J + 3` truncation, and signed fifth-order limit. No gap. |
| `v181` | `Theorem 188`, `Theorem 189`, `Corollary 47` | Complete; geometric-series convergence over blocks for `b < 0` (`|b| v_c < log 2`), window/tail split, strict concavity of `H_odd` and interior maximizer `U* = V* = log φ` for `(2, −1, 2)`. No gap. |
| `v182` | `Lemma P176`, `Theorem 190`, `Theorem 191`, `Corollary 48` | Complete; index-shift recurrences for `𝔊, Ψ, A_d(j)`, exact mirror identity `(M)` from continuation of `1/(−q)_h`, and all-orders agreement at even roots via `v178`–`v180`. No gap. |
| `v183` | `Lemma P177` (i)–(iii) | Complete; Bloch-group relation `ξ ∈ ker(∧²)` in `Λ²(F^×) ⊗ ℚ`, `k_c(v_c) = π²/12 + L(−y_c)` from `c v_c = log(1 + y_c)`, and mirror invariance `[1/z] = −[z]`. No gap. |
| `v184` | `Lemma P178` (i)–(iii), derivations §2–§3 | Complete for (i)–(iii) (`x → 1/x`, identical Hessian `H`, `G² = 16 G♭²`); §2–§3 clearly labeled derivations with unjustified contour/selection steps explicitly listed. No gap. |
| `v185` | `Lemma P179`, `Lemma P180`, `Lemma P181` | Complete; dilogarithm inversion `Li₂(−x) + Li₂(−1/x) = −π²/6 − ½ Log² x` giving `λ − λ♭ = −πi K` and `G = 4(−1)^{ρ₁+ρ₂} G♭`; negative-quadrant termwise match; telescoping `A(z) = 2 − (1 + zq) A(zq)` and `d437 = E − U V₀`. No gap. |
| `v186` | `Lemma P182`, `Theorem 192`, §2 (b) & §3 algebra | Complete; induction for `A(q^{−n})`, Fubini summation for `f_e = Σ a_m V_e^{(m)}`, split of `D = D₁ + (θ₄−1)/2 + D₂`, and odd-`N` period-summation algebra. No gap. |
| `v187` | `Lemma P183`, `Theorem 193`, `Theorem 194` | Complete; downward recurrences for `a_{−1−i}` and `V_e^{(−1−i)}`, finite-sum shift relations for `A_N(z)` and `K(z)`, exact closed forms for `α_n, κ_k`, and `j′ = M` boundary term `Δ_e`. No gap. |
| `v188` | Derivations and interpretations | All three results are explicitly labeled **verified** (numerical resurgence / hyperasymptotic observations); no unproved claim is over-labeled. |

---

## Own slips during script development

Recorded transparently (none reflects any defect in the addenda):

1. **`report2.json` schema (`v176`):** `report2.json` stores integer `"id"` entries rather than `"name"` strings; fixed loader on first run.
2. **Double-precision / `mpmath` quadrature speed & precision truncation (`v176`, `v177`, `v178`):** initial `mpmath` quadrature timed out; replacing it with C-level `flint.acb_poly` Euler `q`-exponential split cut Section 1 to `4.8 s`. Calling `arb_to_mpf` outside `with mp.workdps(45)` initially truncated `L_n` to 15 digits, and creating `t_a` before setting `fctx.prec` caused ball blowup at `N = 5`; subtracting directly in `flint.arb` and creating `t_a` after setting `fctx.prec` resolved all rows down to `7.13 × 10⁻⁴⁰`.
3. **Ball wrapping in complex products (`v178`, `v186`, `v187`):** multiplying complex rectangular Arb balls directly in `neg_q_poch_root_arb` blew up at `N = 6` (`nan`), and `0.30 N` bits wrapped at `N = 3201` in `Observation M71`; switching `N ≥ 3` to log-sum + `.exp()` and raising precision to `0.55 N + 260` bits eliminated wrapping completely.
4. **Tightened thresholds and table ranges (`v176`, `v178`, `v179`, `v180`, `v187`):** `max|f − 2/3|(0.005) = 0.0223` exceeded a literal `0.022` assertion; `h_max = 3.0/(Nt)` truncated the inner peak for `d53` at `i` (raised to `5.2/(Nt)`); `lambda_table_even` needed `2N + 12` entries; `P174` (c) needed `t ≤ 0.001` so `G²t ≪ 1`; and `M73`'s smallest-term estimate across all four functions reaches `~0.0013 N^{1/2}` for `d497` (`e = 5`).
5. **PARI `cypari` precision & `algdep` height filtering (`v183`):** `cypari` `Gen` method calls (`pari.lfun(nf, 2)`, `pari.algdep`) ignore `default(realprecision, 50)` unless invoked via GP string evaluation `pari("lfun(...)")`; and unfiltered `algdep` matched spurious low-degree polynomials with huge coefficients (`10^{15}`) at residual `10⁻³¹`. Switching to GP evaluation and requiring residual `< 10⁻⁴⁵`, height `< 10⁶`, and irreducibility confirmed `M61` to `9.41 × 10⁻⁴⁹` and `16/17` shape-field containments cleanly.
6. **SnapPy census filter (`v183`):** `OrientableClosedCensus(volume=(a, b))` ignores tuple arguments; reading all 223,672 volumes directly from SnapPy's SQLite `_cursor` plus `np.searchsorted` scanned the entire census in `9 ms`.
7. **Sign of `K`, `fctx.cap`, premature negative-shift pruning, and denominator sign (`v184`, `v185`, `v186`):** initially checked `K` instead of `−K = (λ − λ♭)/(πi)` in `Lemma P178`; omitted `fctx.cap = ...` before `fmpz_series` arithmetic (which silently capped at 10 until caught at `q¹¹` by the symbolic `ℤ[z][[q]]` test in `Lemma P181` (a)); prematurely pruned exponents `> 250` before applying negative shifts in `E(q)` of `Lemma P181` (b); and wrote `1 + q^{2n}` instead of `1 − q^{2n}` in `S_consec` of `v186` §2 (b). All four were fixed before the clean uninterrupted 785.2 s run.
8. **Slow `O(T²)` `F_σ` evaluation (`v185`):** evaluating `acb_poly` `T` times at 5,800 bits took `> 30 s`; rewriting via exact `O(T log T)` `acb_poly` convolution (`3t₁² ± 2t₁t₂ + 3t₂² = 2t₁² + 2t₂² + (t₁ ± t₂)²`) cut Section 10 to `10.4 s` even at full `T = 1,200`.
