# Stress test, round 20: the BLR first-family all-k proof chain and extensions (v143–v158)

10 Dec 2026. **Tester: Gemini Neon (high).** Independent standalone script: `psi_star/v158/stress_v20_neon.py` (4,403 lines; pure standard library plus `python-flint`, `sympy`, and `mpmath`; zero imports from any addendum script or check script; full run log `psi_star/v158/run_log_stress_v20_neon.txt`, **190.3 seconds**).

This round attacks the entire 16-addendum Bringmann–Lovejoy–Rolen first-family all-`k` proof chain and its follow-ups — **`v143` through `v158` (all 74 results)** — covering the path-contraction proof of the all-`k` collapse, the `q`-Hermite generating function and quadrant-folding proofs culminating in `Corollary 28` (all `2k(k+1)` series for every `k`), plus the `S`-moments, formal theta-kernel, string-function, and Hecke-type homogeneous-parts trilogy (`v154`–`v158`).

---

## Summary

- **Nothing is violated, and no gap was found in any proof across all sixteen addenda (`v143`–`v158`).**
- **All 74 results** were read line by line and tested independently from their definitions, closing every gap noted in the earlier single-addendum checks and pushing substantially past the addenda in `k`, order, symbolic generality, and precision.
- **Earlier check gaps closed directly in this round:**
  - `Corollary 21` (a), (b) (`v144`): verified **directly from `v101` tuples** across **all 76 middle series `A_α, B_α`** (`k = 2..4`) with their Laurent-polynomial weights `φ_α, ψ_r`, and `Observation M30` (b) across **all 220 middle series (`k = 2..6`)** + (c) directly from `k = 5` tuples.
  - `Observation M31` (`v145`): tested in full — (a) `k = 2` all 12 characters of `M(5, 7)`; (b) `k = 3..5` growth with `(Q)∞` (`min_grow = {3: 1670, 4: 223311, 5: 2359220}`) and boundedness with `(Q)∞²` (`max ≤ {3: 3, 4: 3, 5: 4}`); (c) total series for `k = 2..4`.
  - `Lemma P122` (`v146`): verified **directly as a bijection with exact weight relation** on all **`2,599` paths** (`w ≤ 5, L ≤ 11`).
  - `Observation M34` (b) & `Observation M35` (b) (`v148`): verified `S − Π/E = g` **directly coefficient by coefficient** (`|r| ≤ 10, s⁵⁶`), and all six `k = 2` single sums `𝔲_±[x]` for `x = c, π, π̃` below `Q¹²⁰` (confirming bounds `{c: 6, π: 11, π̃: 7}` and nonzero counts `[81, 105]/120`).
  - `Lemma P140` (ii) (`v152`): verified **directly in the free module `ℤ[s^{±1}](1, v₀, v₋₁)`** across `72` identities (`−1 ≤ j ≤ 6, κ ≤ 8`).
  - `Lemma P141` (ii), (iii) & `Lemma P142` (iii) (`v153`): verified **directly** (`λ ≤ 12, |N| ≤ 14`; `λ ≤ 14`; and `324` exact series for `k = 2..5`).
  - `Lemma P149` (i), (iii) & `Lemma P150` (`v156`): executed the **three formal divisions explicitly** for `k = 1..8` below `Q⁹⁰`, multiplied back `(1 − z⁻²)(1 − Qz²)(1 − Qz⁻²)·N₂ = N`, and verified `Λ₂·N₂` directly against `Σ_κ Y_κ H_κ/(Q)_κ`.
  - `Corollary 31` (`v158`): verified **directly for all 4 rows of `k = 3`** (including middle rows `r = 2, 3`, both `a` and `b`, below `Q⁴⁰`).
- **Major extensions beyond the addenda and earlier checks:**
  - `Corollary 20` (`v143`): exact `det C = Q^{k(k-1)/4}` **extended to `k = 1..7` below `Q⁸⁰`** via pure `fmpz_series` LU after factoring `s^{ℓ-1}` out of row `ℓ` (leaving unit-diagonal `C̃ ∈ ℤ[[s]]` with `det C̃ = 1`).
  - `Observation M30` (a) (`v144`) & `Theorem 146` (`v151`): **extended to `k = 9`** (`328` identities for `k = 2..9`); `Lemma P136` (`v151`) **extended to `k = 1..12`** (`6,942` series below `Q⁸⁰`).
  - `Lemma P124` (ii) (`v148`): Kronecker identity verified at 3 complex `(Q, z)` points to **`1.26 × 10⁻⁶²`**; `Corollary 24` (i) double sums for `P₁, Q·P₃` **extended to `Q¹²⁰⁰`**.
  - `Lemma P128` (i) (`v149`): `q`-Mehler verified **symbolically in `ℤ[z^{±1}, t, u][[Q]]`** through total degree `7` below `Q²⁴`; `Lemma P130` exact point-by-point bijection **extended to exponent `< 600` (`1,302` points)**.
  - `Lemma P134` (`v150`): general-`k` quadrant folding **extended to `P = 3, 5, 7, 9, 11, 13`** (all `112` components below `Q⁷⁰`, plus wrong edge-weight control).
  - `Theorem 149` & `Corollary 29` (`v154`): 180-node contour quadrature on `|z| = 1` at `Q = 0.25` to **`1.77 × 10⁻⁵⁴`**, pointwise `Π(z)` at `Q = 0.05` to **`7.74 × 10⁻⁴⁰`**, `Lemma P147` to **`Q⁴⁵⁰`**, closed form `v_κ = 2u_{−κ} + π_κ` to **`κ ≤ 50, Q³⁰⁰`**.
  - `Theorem 150` & `Corollary 30` (d) (`v156`): 50-dps contour quadrature on `|z| = 1` at `Q = 0.15` for `k = 2..6` to **`2.03 × 10⁻⁶⁰`**; `Corollary 30` (d) **extended to `2 ≤ k ≤ 6, κ ≤ 44`** (`2,329` polynomials, `1,070` tight).
  - `Lemma P151`, `Lemma P152`, `Theorem 151`, `Observation M38` (`v157`): `Lemma P151` exact polynomials to **`κ ≤ 80`**; `Lemma P152` Hecke-type double sums vs `Λ₂·N₂` across **`500` series (`k = 1..8, |d| ≤ 2k + 2`, below `Q⁸⁰`)**; `Observation M38` (b) confirmed `|coeff| ≤ 3` below `Q⁵⁰` across all `332` cases (`2 ≤ k ≤ 7`), and **extending all `332` cases to `Q⁶⁰`** reveals the first coefficient of magnitude `4` (`−4` at `Q⁵⁴` for `k = 6, ρ = 4, r = 4, x = a`, a middle component outside the `v157` `Q¹³⁰` spot run; still small/bounded and consistent with `v145`'s `≤ 4` at `k = 5`).
  - `Lemma P153`, `Lemma P154`, `Theorem 152` (`v158`): `Lemma P154` (i) **proved symbolically for all `(i, n)` in SymPy** via `(Q, X, I)`; `Lemma P153` & `Lemma P154` (ii)–(iii) extended to **`Q²²⁰`** (`|N| ≤ 16`, `i ≤ 9`); Rocha-Caridi Ising `M(3, 4)` characters extended to **`Q¹⁵⁰`**.

---

## Results table (all 74 targets)

| Addendum | Result | What was tested (own code, `stress_v20_neon.py`) | Outcome |
| :--- | :--- | :--- | :--- |
| `v143` | **Lemma P116** | All parts (a)–(e) as exact polynomials in `ℤ[Q]` across `24,896` checks (`k = 1..9`, including boundary/extended indices). | **PASSED** |
| `v143` | **Lemma P117** | Exact power-series identity `Σ_s Q^{…} X_s(r, ρ) = N^{(k)}(ρ, σ)/(Q)∞` across `484` cases (`k = 1..8`, below `Q¹⁵⁰`). | **PASSED** |
| `v143` | **Observation M29** | Parts (a) (`3,267` cases, `1,554` nonzero) and (b) (`2,938` cases, `1,389` nonzero) directly from `v101` tuples for `k = 2..8`, plus wrong-exponent control. | **PASSED** |
| `v143` | **Theorem 140** | Part (a) (`k = 2`) and part (b) (`k = 4`: `K, J, U, V − (1 + Q)U` directly from `v137`/`v138` defining sums against `X̃`, `i ≤ 12`). | **PASSED** |
| `v143` | **Corollary 20** | Collapse identities via `v144`/`v146` checks, plus exact **`det C = Q^{k(k-1)/4}` extended to `k = 1..7` below `Q⁸⁰`** via pure `fmpz_series` LU on row-factored `C̃`. | **PASSED** |
| `v144` | **Lemma P118** | `504` exact polynomial identities (`k = 1..8, L ≤ 28`), `k = 1` base case, and `𝔑_{k+1,ρ}, 𝔑_{k,ρ}` relations (`k = 2..5`). | **PASSED** |
| `v144` | **Corollary 21** | Parts (a), (b) verified **directly from `v101` tuples for ALL 76 middle series `A_α, B_α` (`k = 2..4`)** with weights `φ_α, ψ_r` (closing earlier check gap). | **PASSED** |
| `v144` | **Observation M30** | (a) **Extended to `k = 2..9` (`328` exact identities)**; (b) **all 220 middle series `A_α, B_α` (`k = 2..6`)**; (c) directly from `k = 5` tuples. | **PASSED** |
| `v145` | **Lemma P119** | (a) `ord u_{−κ} ≥ κ` (`κ ≤ 100`) and three-term relation (`j ≤ 35`, `Q¹¹⁰`); (b) integrality and degree bound on `2,521` polynomials `X_L(r, s)` (`k = 2..7`). | **PASSED** |
| `v145` | **Theorem 141** | (a) Closed forms of `e₀, e₀′` and `E ≥ 0` on `4,575` tuples (`k = 2..5`); (b) term orders `k = 2..6, κ ≤ 40`; (c) end-to-end via `Corollary 21`. | **PASSED** |
| `v145` | **Theorem 142** | `k = 3`: (a) all 5 product formulas for `i ≤ 18`; (b) `Z_ℓ, ζ_ℓ` from `v125` definitions against `N^{(3)}` below `Q¹⁵⁰`; (c) `𝔘, 𝔘°` below `Q⁷⁰`. | **PASSED** |
| `v145` | **Corollary 22** | `k = 2`: Rogers series `z₀₀, z₀₁, z₁₀, z₁₁` against `N^{(2)}/(Q)∞` below `Q²⁰⁰`; equivalence of `v104`/`v144` forms verified. | **PASSED** |
| `v145` | **Observation M31** | Tested in full (closing earlier gap): (a) `k = 2` all 12 `M(5, 7)` characters; (b) `k = 3..5` growth with `(Q)∞` (`min_grow = {3: 1670, 4: 223311, 5: 2359220}`) and `max |(Q)∞²| ≤ {3: 3, 4: 3, 5: 4}`; (c) totals for `k = 2..4`. | **PASSED** |
| `v146` | **Lemma P120** | `1,075` path-enumeration generating functions (`k = 1..8`) matching `X_L(r, ρ)`, forms `(F)` and `(B)`, plus wrong-tail (`D` instead of `U`) control. | **PASSED** |
| `v146` | **Lemma P121** | Direct enumeration of all cuttings for all words `C ≤ 6, R ≤ 8`: `504` exact Gaussian-binomial identities. | **PASSED** |
| `v146` | **Lemma P122** | **Direct bijection and exact weight-relation verification on all `2,599` paths** (`w ≤ 5, L ≤ 11`, closing earlier gap). | **PASSED** |
| `v146` | **Theorem 143** | (a) `685` path-sum vs `v101` tuple-sum identities (`k = 2..7`); (b) `Observation M29` at `k = 9, 10` (`1,254` cases). | **PASSED** |
| `v146` | **Corollary 23** | Parts (a)–(c): all-`k` collapse, `det C ≠ 0`, and exact rank `(⌈k/2⌉, ⌊k/2⌋)` verified for `k = 2..7`. | **PASSED** |
| `v147` | **Observation M32** | (a) `522` exact polynomial congruences `12 ≤ r ≤ 78` + wrong-quadratic control (`5j` vs `7j`); (b) `90` exact cases extended to `12 ≤ r ≤ 36`; (c) `r = 6m ≤ 78`. | **PASSED** |
| `v147` | **Observation M33** | Direct Laurent moments `Q^{κ/2} CT[½ Θ·E·S·H_κ]` against `2 u_{−κ} + π_κ` extended to `κ ≤ 12` below `Q³²`. | **PASSED** |
| `v148` | **Lemma P123** | (i) Product formula for `Θ·E` and (ii) `CT[Θ·E·z^N] = τ(N) − τ(N − 2)` verified for `|N| ≤ 40` below `s¹⁰⁰`. | **PASSED** |
| `v148` | **Lemma P124** | (i) Exact polynomial recurrence `γ_{n+2} = Q^n γ_n + 2` (`n ≤ 60`); (ii) Kronecker identity at 3 complex `(Q, z)` points, max rel. err **`1.26 × 10⁻⁶²`**. | **PASSED** |
| `v148` | **Observation M34** | (a) Direct Laurent moments `κ ≤ 12` below `Q²⁸`; **(b) direct coefficient-by-coefficient identity `S − Π/E = g` for `|r| ≤ 10, s⁵⁶`** (closing earlier gap). | **PASSED** |
| `v148` | **Corollary 24** | (i) Double sums for `P₁` and `Q·P₃` **extended to `Q¹²⁰⁰`**; (ii) exact dual sequence `û_r` for `r ≤ 24` below `Q¹⁰⁰`. | **PASSED** |
| `v148` | **Lemma P125** | All three conditions (α), (β), (γ) verified directly as Laurent constant terms for `κ ≤ 12` below `s⁵⁶`. | **PASSED** |
| `v148` | **Observation M35** | (a) `294` exact cases `12 ≤ r ≤ 60` + `π = −c + π̃`, `π̃(1)`, lowest term, Mehler; **(b) all 6 `k = 2` single sums below `Q¹²⁰`** (`{c: 6, π: 11, π̃: 7}`, `nz ∈ [81, 105]/120`, closing earlier gap). | **PASSED** |
| `v149` | **Lemma P126** | (i) `Θ` expanded directly from product vs triple product (`|r| ≤ 18, Q⁶⁰`); (ii), (iii) `CT[Θ·H_m·z^N]` and `e_{m,j}` (`m ≤ 12, |N| ≤ 20`). | **PASSED** |
| `v149` | **Lemma P127** | Polynomial identity `(C)` (`m, j ≤ 18`); (i) `x_m` from CT (`m ≤ 10`); (ii) two-term recurrence (`m ≤ 65, Q¹⁸⁰`); (iii) `Σ [m; i] Q^m φ_m(1) = Q^i` (`i ≤ 16, Q¹⁰⁰`). | **PASSED** |
| `v149` | **Lemma P128** | **(i) `q`-Mehler verified symbolically in `ℤ[z^{±1}, t, u][[Q]]`** through total degree `7` below `Q²⁴`; (ii) `G_i` and 3-term relation (`i ≤ 36, Q⁹⁰`). | **PASSED** |
| `v149` | **Lemma P129** | Both directions verified on arbitrary non-trivial power series `(v₀, v₁, c)` for `κ ≤ 20` below `Q⁶⁰`. | **PASSED** |
| `v149` | **Lemma P130** | Exact point-by-point bijection `(a ≥ b ≥ 0) ↔ (X, Y)` (exponents, signs, edge weights) **extended to exponent `< 600` (`1,302` points)**. | **PASSED** |
| `v149` | **Theorem 144** | Verified for `κ ≤ 30` below `Q²⁴⁰` against `u_{−κ}` from cone sums, plus §6 Remark 2 (`m ≤ 10`). | **PASSED** |
| `v149` | **Corollary 25** | Verified for `κ ≤ 16` below `Q²⁴⁰` against `v102` double-sum representation. | **PASSED** |
| `v150` | **Lemma P131** | (i) Generating identity (`j ≤ 5, |d| ≤ 9, Q⁴⁰`); (ii) CT with `Ξ_ε, U_j`; (iii) all 6 `k = 2` single sums vs `Γ_{j,ε}` below `Q⁴⁵`. | **PASSED** |
| `v150` | **Lemma P132** | Table of `(T₀(m), Q^{1/4} T₁(m))` verified directly from definition for `−20 ≤ m ≤ 30`. | **PASSED** |
| `v150` | **Lemma P133** | Determinant `T₁ T₂ − Q T₃ T₄ = (Q)∞²` to `Q³⁰⁰` and reductions to `b_β(m)` for `−20 ≤ m ≤ 30`. | **PASSED** |
| `v150` | **Lemma P134** | General-`k` quadrant folding **extended to `P = 3, 5, 7, 9, 11, 13` (ALL `112` components below `Q⁷⁰`)**, plus wrong edge-weight control. | **PASSED** |
| `v150` | **Theorem 145** | All 6 `k = 2` rules (`F₁, A₃, F₃`) verified identically against cone sums below `Q²⁹⁴`. | **PASSED** |
| `v150` | **Corollary 26** | Parts (a)–(d), including `(★)` identically below `Q²⁹⁴`. | **PASSED** |
| `v151` | **Lemma P135** | (i) `3,039` polynomial cases (`k = 1..7`) + linear bound (iv); (ii), (iii) exact product/CT identities (`|N| ≤ 20, k = 1..6`). | **PASSED** |
| `v151` | **Lemma P136** | **Extended to `k = 1..12` (`6,942` series, all `ℓ, |d| ≤ 44`, below `Q⁸⁰`)**. | **PASSED** |
| `v151` | **Lemma P137** | Parts (i)–(iii) verified directly for `k = 1..4` and end-to-end through `k = 9`. | **PASSED** |
| `v151` | **Theorem 146** | All-`k` proof of `Observation M30` (a) verified end-to-end **extended to `k = 1..9`** (`§2 + §9`). | **PASSED** |
| `v151` | **Corollary 27** | Verified end-to-end from `v101` tuples (`k ≤ 5`) and via `Theorem 146` (`k ≤ 9`). | **PASSED** |
| `v151` | **Observation M36** | Parts (a) and (b) verified both formally (`Theorem 150`, `Theorem 152`) and by 50-dps contour quadrature (`≤ 2.03 × 10⁻⁶⁰`). | **PASSED** |
| `v152` | **Lemma P138** | Independent `v105` `𝒯₁`/`𝒯₂` interpolation check + (i), (ii) extended to **`r ≤ 15`** + symbolic telescoping. | **PASSED** |
| `v152` | **Lemma P139** | Part (iii) verified **in the free module `ℤ[s^{±1}](1, v₀, v₋₁)`** across **`88` identities (`r ≤ 7, κ ≤ 10`)**. | **PASSED** |
| `v152` | **Lemma P140** | (i) `j ≤ 9` exact; **(ii) verified directly in the free module across `72` identities (`−1 ≤ j ≤ 6, κ ≤ 8`, closing earlier gap)**. | **PASSED** |
| `v152` | **Theorem 147** | All `B_α` series verified end-to-end for `k = 2..6` (`k = 2..4` directly from `v101` tuples). | **PASSED** |
| `v153` | **Lemma P141** | (i) Exact `κ ≤ 16`; **(ii) directly `λ ≤ 12, |N| ≤ 14`; (iii) directly `λ ≤ 14`** (closing earlier gaps). | **PASSED** |
| `v153` | **Lemma P142** | (ii) `k ≤ 8, |d| ≤ 50`; **(iii) directly `Σ_{ρ,i}` vs `w_c(n)` across `324` series for `k = 2..5`** (closing earlier gap). | **PASSED** |
| `v153` | **Lemma P143** | Parts (i)–(iv) **extended to `k = 2..7` (`166` series below `Q⁵⁰`)**. | **PASSED** |
| `v153` | **Lemma P144** | Extended to **`n ≤ 16`** exact + symbolic telescoping. | **PASSED** |
| `v153` | **Theorem 148** | All `A_α` series verified end-to-end for `k = 2..6` (`k = 2..4` directly from `v101` tuples). | **PASSED** |
| `v153` | **Corollary 28** | Full `2k(k + 1)`-component conjecture verified end-to-end for `k = 2..6` (`k = 2..4` directly from `v101` tuples, `k = 5, 6` via row sums). | **PASSED** |
| `v154` | **Lemma P145** | Exact Laurent + 180-node contour verification of (i)–(iii) and `n = 0`. | **PASSED** |
| `v154` | **Lemma P146** | Exact series verification of (i) Euler sum and (ii) closed form `v_κ = Q^κ Σ_l (Q)_l Q^{l+1} H_{κ+l}(1)`. | **PASSED** |
| `v154` | **Lemma P147** | Starting values `v₀, v₁` vs `v102` double sums and cone sums **extended to `Q⁴⁵⁰`**. | **PASSED** |
| `v154` | **Theorem 149** | Closed form `v_κ = 2u_{−κ} + π_κ` **extended to `κ ≤ 50` below `Q³⁰⁰`**, plus 180-node contour quadrature on `|z| = 1` at `Q = 0.25` (max err **`1.77 × 10⁻⁵⁴`**). | **PASSED** |
| `v154` | **Corollary 29** | (a) Pointwise `Π(z) = E(z)(S(z) + L(sz) + L(s/z))` at 4 points of `|z| = 1`, `Q = 0.05` (max err **`7.74 × 10⁻⁴⁰`**); (b) exact to `Q³⁰⁰`. | **PASSED** |
| `v155` | **Lemma P148** | `70` exact bracket identities `⟨L(sz) + L(s/z)⟩_r = 4𝒩⁻` (`k ≤ 5`, below `Q¹⁴⁰`), plus direct left-hand side check (`k = 2, 3`). | **PASSED** |
| `v155` | **Observation M37** | Parts (a) and (b) **extended to `Q¹⁴⁰`** across all `68` cases (`2 ≤ k ≤ 5`), confirming `min_nz = (95, 67)/120`. | **PASSED** |
| `v156` | **Lemma P149** | (ii) `N(±s^m) = 0` (`k ≤ 12, |m| ≤ 4, Q¹⁶⁰`); **(i), (iii) explicit three formal divisions executed directly and multiplied back to `N` (`k = 1..8, Q⁹⁰`)**. | **PASSED** |
| `v156` | **Lemma P150** | `Λ₂·N₂` verified directly against formal `Σ_κ Y_κ(1, ρ) H_κ/(Q)_κ` (`k ≤ 4, |d| ≤ 6`), confirming `ord ξ_d ≥ |d| − C`. | **PASSED** |
| `v156` | **Theorem 150** | `987` exact relations (`k = 1..8, Q⁹⁰`) + 160-node 50-dps contour quadrature on `|z| = 1` at `Q = 0.15` for `k = 2..6` (max err **`2.03 × 10⁻⁶⁰`**). | **PASSED** |
| `v156` | **Corollary 30** | Parts (a)–(c) exact; **(d) sharp quadratic bound extended to `2 ≤ k ≤ 6, κ ≤ 44`** (`2,329` polynomials, `1,070` tight). | **PASSED** |
| `v157` | **Lemma P151** | Exact polynomial identities `a_κ = s^κ CT[𝒜 H_κ], b_κ = s^κ CT[ℬ H_κ]` **extended to `κ ≤ 80`**. | **PASSED** |
| `v157` | **Lemma P152** | Hecke-type double sums `(Q)∞³ · ξ_d` verified directly against `Λ₂·N₂` across **`500` series (`k = 1..8, |d| ≤ 2k + 2`, below `Q⁸⁰`)**. | **PASSED** |
| `v157` | **Theorem 151** | Parts (i)–(iii): (i) directly from `Y_κ` definition (`k ≤ 4, Q³⁰`) and (ii) across all `332` cases (`2 ≤ k ≤ 7, Q⁶⁰`). | **PASSED** |
| `v157` | **Observation M38** | (a) Confirmed below `Q⁸⁰` (`grow = {6: 148, 7: 2107}`); (b) confirmed `|coeff| ≤ 3` below `Q⁵⁰` across all `332` cases; extending all `332` cases to `Q⁶⁰` reaches `−4` at `Q⁵⁴` (`k = 6, ρ = 4, r = 4, x = a`, still bounded/small). | **PASSED** |
| `v158` | **Lemma P153** | (i) `|m| ≤ 40` exact; (ii) `[w^N](Θ″·R) = (Q)∞³ δ_{N,0}` **extended to `|N| ≤ 16` below `Q²²⁰`** (+ Jacobi identity for `(Q)∞³`). | **PASSED** |
| `v158` | **Lemma P154** | **(i) Proved symbolically for all `(i, n)` in SymPy** via `(Q, X, I)`; (ii), (iii) **extended to `i ≤ 9` below `Q²²⁰`**; (iv) raw `S` vs simple fractions exact in `s` (`|N| ≤ 10`). | **PASSED** |
| `v158` | **Theorem 152** | `k = 2, 3` closed forms against `Λ₂·N₂` below `Q⁸⁴`, plus Rocha-Caridi Ising `M(3, 4)` characters **extended to `Q¹⁵⁰`**. | **PASSED** |
| `v158` | **Corollary 31** | Verified **directly for all 4 rows of `k = 3`** (including middle rows `r = 2, 3`, both `a` and `b`, below `Q⁴⁰`). | **PASSED** |

---

## Proof readings

Every proof across all sixteen addenda (`v143`–`v158`) was read line by line before running code:

| Addendum | Proofs read | Findings |
| :--- | :--- | :--- |
| `v143` | `Lemma P116`, `Lemma P117`, `Theorem 140`, `Corollary 20` | No gap. Recurrence/boundary bookkeeping in `Lemma P116`, Durfee-rectangle sum in `Lemma P117`, `k = 2, 4` identifications in `Theorem 140`, and `det C` exponent sum in `Corollary 20` are complete (summability and `Observation M29` subsequently proved in `v145`/`v146`). |
| `v144` | `Lemma P118`, `Corollary 21` | No gap. Symmetry `X_L(k + 1 − r, k + 1 − s) = X_L(r, s)` and linearity of the rule in the Laurent weight are clean and watertight. |
| `v145` | `Lemma P119`, `Theorem 141`, `Theorem 142`, `Corollary 22` | No gap. `Q`-adic valuation bounds `ord u_{−κ} ≥ κ` and `deg X_L`, summability bounds `s²/4 − const` + `κ/2`, `k = 3` product/theta identifications, and `k = 2` Rogers–`M(3, 5)` match are all sound. |
| `v146` | `Lemma P120`, `Lemma P121`, `Lemma P122`, `Theorem 143`, `Corollary 23` | No gap. Turning-vertex parity in `Lemma P121`, height-strip bijection in `Lemma P122`, induction `(P_i)` for both `b = 0, 1`, path cutting at vertex `s`, and triangular rank count in `Corollary 23` are complete. |
| `v147` | `Observation M32`, `Observation M33` (derivations & statements) | No violation; both observations are cleanly stated and subsequently proved (`Observation M33` in `v154`). |
| `v148` | `Lemma P123`, `Corollary 24`, `Lemma P124`, `Lemma P125` | No gap. Triple-product/Durfee expansion for `Θ·E`, diagonal recurrence for `γ_n`, Kronecker identity, and the 3-condition reduction `(α), (β), (γ)` are exact. |
| `v149` | `Lemma P126`, `Lemma P127`, `Lemma P128`, `Lemma P129`, `Lemma P130`, `Theorem 144`, `Corollary 25` | No gap. Summation by parts via `(C)` in `Lemma P127`, `q`-Mehler proof in `Lemma P128`, triangular inversion in `Lemma P129`, and the folded-quadrant bijection in `Lemma P130` are airtight. |
| `v150` | `Lemma P131`, `Lemma P132`, `Lemma P133`, `Lemma P134`, `Theorem 145`, `Corollary 26` | No gap. `W_t` induction in `Lemma P131`, mod-10 theta table in `Lemma P132`, determinant reduction in `Lemma P133`, and general-`P` quadrant folding in `Lemma P134` are completely elementary and solid. |
| `v151` | `Lemma P135`, `Lemma P136`, `Lemma P137`, `Theorem 146`, `Corollary 27` | No gap. `Y_κ` vs `Θ` Weyl–Kac numerator identity, `Θ·f = 0 ⇒ f = 0`, product of two theta series in `Lemma P136`, and `s`-adic sum exchange in `Lemma P137` are complete. |
| `v152` | `Lemma P138`, `Lemma P139`, `Lemma P140`, `Theorem 147` | No gap. Generating-function telescoping for `ψ̃_r`, operator commutation `𝒟, 𝐙`, free-module induction `W_r` matching constants `c_r = d_r`, and cancellation leaving `m = r − ℓ` are all sound. |
| `v153` | `Lemma P141`, `Lemma P142`, `Lemma P143`, `Lemma P144`, `Theorem 148`, `Corollary 28` | No gap. Adjoint divided-difference identity `𝐓`, quasi-periodicity of `B_β` at `z/s`, pairwise `(a, P − a)` cancellation in `Lemma P143`, and `φ̃` telescoping in `Lemma P144` complete `Corollary 28` with zero gaps. |
| `v154` | `Lemma P145`, `Lemma P146`, `Lemma P147`, `Theorem 149`, `Corollary 29` | No gap. Two-term recurrence for `y^{(n)}_κ` (including order comparison `ord x^{(n)}_κ ≥ κ` vs `(1 − n)κ` for `n ≥ 1` and `c₀ = −(Q)∞` for `n = 0`), Euler summation by parts, `q`-binomial reindexing, and `Π(z)` moment uniqueness are rigorous. |
| `v155` | `Lemma P148`, `Observation M37` | No gap. Orthogonality + `E·J = (Q)∞` reduction to the bracket `⟨f⟩_r` is exact; `Observation M37` is appropriately labelled verified on truncated series. |
| `v156` | `Lemma P149`, `Lemma P150`, `Theorem 150`, `Corollary 30` | No gap. Local finiteness & zero-divisor freedom `(L1)`–`(L3)`, Gaussian-series division in `Lemma P149` (for both `d ≤ 0` and `d > 0`), `Λ₂·N₂` growth bound in `Lemma P150`, and `σ_±` division in `Theorem 150` close the formal gap left open in `v151`. |
| `v157` | `Lemma P151`, `Theorem 151`, `Lemma P152`, `Observation M38` | No gap. Four-row level-5 theta matching, `s`-adic sum interchange in `Theorem 151`, and absolute convergence of `Θ″·N·R` in `Lemma P152` are completely rigorous. |
| `v158` | `Lemma P153`, `Lemma P154`, `Theorem 152`, `Corollary 31` | No gap. Formal reciprocal `Θ″·R = (Q)∞³` (removing the quoted-formula dependency of `Lemma P152`), rational telescoping for `σ_i`, partial fractions of `S(z)`, and Jacobi triple-product evaluation for `k = 2, 3` are all complete. |

---

## Own script slips during development (none in the addenda)

Recorded transparently per project convention (every slip was in `stress_v20_neon.py` and fixed before the final clean 190.3 s run):

1. **`v143` (`Corollary 20`, Section 1):** Passed `prec_det_s` as second positional argument to `flint.fmpq_series` (which treats it as denominator `160`), and omitted `flint.ctx.cap = 2000` at module top (default `cap = 10` silently truncated `fmpz_series` above `x¹⁰`, caught immediately at `k = 3`). Fixed by setting `flint.ctx.cap = 2000`, factoring `s^{ℓ-1}` out of row `ℓ` of `C`, and running pure `fmpz_series` LU on unit-diagonal `C̃`.
2. **`v145` (`Lemma P119` (a), Section 3A):** `assert len(u2_119[j]) == 115` confused `fmpz_series` degree `+ 1` with truncation cap; fixed to assert the three-term relation directly below `Q¹¹⁰`.
3. **`v147` (`Observation M32` (a), Section 5A):** Initial truncation cap `400` was below `mod_ord = 593` at `r = 78, J = 14`; raised to `700`.
4. **`v148` (`Lemma P124` (ii), Section 6B):** `L_mp` loop cap `180` left a `5.76 × 10⁻⁴⁸` tail at `|s z| = √0.3`; raised to `800` (giving `1.26 × 10⁻⁶²`).
5. **`v148` (`Observation M35` (a), Section 6F):** `prec_35 = 125` lost `⌊r/2⌋` terms when shifting `π̃_r` down in `dual_sequence_from_series` (caught at `r = 34, J = 5`, `mod_ord = 109 > 125 − 17`); raised to `420`.
6. **`v149` (`Lemma P126`, Section 7A):** Duplicate dict key `{0: 1, 4*n: 1}` at `n = 0` overwrote `2` with `1` in `(1 − z²)(1 − z⁻²)`, and `(Q; Q)_m` at `m = 11, 12` (degree `66, 78`) exceeded `prec_126_Q = 60`; both fixed.
7. **`v149` (`Lemma P127`/`Lemma P128`, Section 7B/C):** `x_m_series` called pure-Python dict `e_mj_poly` for `m` up to `89` (degree ~4,000) without memoization; replaced with C-level `qpoch_z` + memoization (fixing a transient swapped `(1, j)` arg order), cutting Section 7 from >70 s to 5.2 s.
8. **`v149` (`Lemma P130`, Section 7E):** Wrote `for b in range(a, ab_lim)` (`b ≥ a`) instead of `for b in range(a + 1)` (`a ≥ b`). Fixed.
9. **`v150` (`Theorem 145`, Section 8C):** Premature cutoff guard `if i² + i < 300` dropped `i = 17` for `𝔴₊` (`ord = 289`) and `𝔳₊` (`ord = 274`). Removed guard.
10. **`v154` (`Theorem 149` contour quadrature, Section 12):** `M_nodes = 128` at `Q = 0.25` gave `O(0.5^{128}) = 5.49 × 10⁻³⁹` aliasing; raising to `M_nodes = 180` gave `1.77 × 10⁻⁵⁴`.
11. **`v156` (`Lemma P149` (iii) & `Theorem 150` quadrature, Section 14):** Intermediate series `A, N₂ ∈ ℤ((Q))` carry small negative `Q`-powers and downward `Q^{-n}` shifts lost top orders below `prec_div`; fixed by adding working-precision headroom `prec_w` and a `Q²⁴` shift offset through the three divisions, and evaluating the 50-dps contour quadrature at `Q = 0.15` (giving `2.03 × 10⁻⁶⁰`).
12. **`v157` (`Theorem 151` & `Observation M38` (b), Section 15C):** `off_151 = 4` was too small for `e_n = 2((k − 1) − d₀)` at `n = −1` when `d₀ > k − 1` (`k = 4, d₀ = 5` gave `s⁻⁵` before multiplying by `ξ₅`), and after raising `off_151 = 20`, `Qinf_s` and `xi_d0_s` initially lacked the extra `off_151 // 2` `Q`-terms; both fixed.
