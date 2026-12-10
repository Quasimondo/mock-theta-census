# Stress test, round 17: the odd-even partitions proof chain (v189, v190, v192)

10 Dec 2026. Written by **Gemini Neon (high)** at the request of Mario Klingemann.

Script and complete log: `psi_star/v192/stress_v17_neon.py` (422 s; `python-flint`, `mpmath`, `numpy`), complete output in `psi_star/v192/run_log_stress_v17_neon.txt`. Independent code throughout: nothing from `psi_star/v189/wobble.py`, `psi_star/v190/recipe.py`, `orders.py`, `probe.py`, `psi_star/v192/theta.py`, `psi_star/v45/formal.py`, or Claude Opus's `check_v189.py` / `check_v190.py` / `check_v192.py` was imported or copied.

**Done:**
- Certified `python-flint` Arb-ball audit of all 49 printed constants and inequality bounds across `docs/addendum-v189.md`, `docs/addendum-v190.md`, and `docs/addendum-v192.md`.
- Line-by-line proof reading of every theorem, lemma, and corollary of `v189` (Theorem 195, Theorem 196, Corollary 49, Lemma P184, Lemma P185, Lemma P186, Lemma P187, Lemma P188, Lemma P189), `v190` (Theorem 197, Theorem 198, Lemma P190, Lemma P191, Lemma P192, Lemma P193, Lemma P194, Corollary 50), and `v192` (Theorem 201, Corollary 52, Corollary 53, Lemma P198, Lemma P199).
- Boundary, edge-of-sector, outside-sector, near-zero, and higher-order adversarial numerical stress tests of every link in the chain.
- Exact arithmetic extension in `ℚ(√5)` and `ℚ(√−3)` (`flint.fmpq`) comparing Recipe `(R)` of `v190` directly against an independent Euler–Maclaurin formal saddle expansion (`v45`) through **j = 25** (extending `v190`'s `j ≤ 20` by 5 full orders).
- Exact integer computation of `OE(n)`, `c(n)`, `V₁(n)`, `p(n)` and exact verification of Ramanujan's identity `(L1)` through **n = 10 001** (extending `v192`'s `n ≤ 6401`), plus adversarial near-zero checks of `cos(√(Vn) + 3π/8)` (`n = 2528`) and `cos(√(Vn) + π/4)` (`n = 9496`).

**Not done:**
- Analytic proof of `v190` §5 Remark 2 (`a_j = α_j`, `b_j = β_j` for all `j ≥ 0`), which is explicitly marked open in `v190`.
- Re-proving the two literature inputs `(L1)` and `(L2)` of Corollary 53 (both are explicitly labelled `literature`; `(L1)` is verified here exactly to `n = 10 001`, and `(L2)` is checked numerically to `n = 10 001`).

## Summary

**Nothing is violated, and no gap was found in the proofs of v189, v190, and v192.** Four printed intermediate constants in `v189` and `v192` are rounded the wrong way by at most `2.0 · 10⁻⁴`, each with a safe margin behind it (or with the true unrounded bound strictly on the safe side); none affects any theorem, lemma, or corollary.

Key findings:

- **Certified constants audit (Section 1, 49 checks in 128-bit Arb balls):** All 45 other constants and inequalities are on the safe side. The **four wrong-way printed roundings** (table under *Constants*) are:
  1. `v189` Lemma P187 (c) line 103: `f_{c1}(1.45) = −0.243801…` printed as `−0.244` (wrong way by `1.99 · 10⁻⁴`, still `≤ −0.24` with margin `3.80 · 10⁻³`).
  2. `v189` Theorem 196 line 197: `n t₁ + 0.483/t₁ = 1.39004409… √n` printed as `e^{1.3900√n}` (wrong way by `4.41 · 10⁻⁵`; line 201 immediately absorbs it into `O(e^{1.391√n})` with margin `9.56 · 10⁻⁴`, and the needed threshold is `π/√5 = 1.40496`). (Claude Opus's check note on line 5 of `v189` noted the true `1.39004` while misquoting the printed string as `1.3901`; the text actually prints `1.3900`.)
  3. `v192` Theorem 201 line 74: `n t = V/(4t) = 0.25373540…/t` printed as `e^{0.2537/t}` (wrong way by `3.54 · 10⁻⁵`; the true unrounded sum `V/4 + 0.151 = 0.4047354 < 0.405` is still strictly safe).
  4. `v192` Theorem 201 lines 74 & 80: `0.405/t = (0.810/V)√(Vn) = 0.79807547… √(Vn)` printed as `e^{0.798·√(Vn)}` (wrong way by `7.55 · 10⁻⁵` as a conversion of `0.405/t`; however, the true unrounded bound `(V/4 + 0.151)·2/V = 0.797554… √(Vn) < 0.798 √(Vn)` holds strictly with margin `4.46 · 10⁻⁴`).
- **Lemma P184 & Lemma P185 (Section 2):** The Mordell-type integral representation of Lemma P184 matches the defining `q`-series to `4.4 · 10⁻²⁷` at `c = 1, σ = 0`, `1.7 · 10⁻²³` and `1.4 · 10⁻²⁰` at the exact sector edges `c = i, σ = ±λ`, `3.5 · 10⁻¹⁷` at `c = i, t = 0.02, σ = +λ`, and `3.6 · 10⁻²⁴` strictly *outside* `𝒮` (`c = e^{1.234i}`, `t = 0.05`, `σ = 5`, `arg τ = 78.7° > 75.5°`). For Lemma P185 (b) at `σ = ±λ`, `t` down to `0.002`, and angles down to `0.001`: `max |R(z, τ)| = 0.8123` on `|z| = e^{−t/2}` and `max |R(z, τ)|·|1 − z|/|τ| = 0.4451` on `|z| = 1`; the strip constant `sup |1/(1 − e^{−w}) − 1/w|` on `{Re w ≥ 0, |Im w| ≤ π}` is `0.9670` (approaching `1`).
- **Lemma P186 (Section 3):** Tested at the exact arc edges `θ = λt`, `π − λt`, the `k = 2` peak `q = i`, the Dirichlet edge `π/2 + 1/(2N)`, roots of orders 3, 5, 6, 8, and the irrational angle `π/φ` for `t = 0.05, 0.01, 0.002`. The normalized excess `(S − main)/(t^{−1/2} log(1/t))` shrinks monotonically (`+0.1934 → +0.0830 → +0.0459`), and `max t log|𝒪(q)| = 0.12015` (at `θ = π − λt`, `t = 0.01`) stays far below `π²/48 = 0.20562`.
- **Lemma P187 (Section 4):** Global fine-grid optimization confirms all four parts `(a)`–`(d)` and `v192`'s finer sub-intervals of `(d)`:
  - `(a)`: max excess `3.55 · 10⁻¹⁵` on `[−20, 20]` (outside `[−π/2, 3π/2]`: `≤ −0.01196`).
  - `(b)`: max `0.008327` at `(u, s) = (−1.84, 3.873)` vs bound `V/8 = 0.126868`.
  - `(c)`: `−0.5642 ≤ −0.14` (`|v| ≤ 1`), `−0.5642 ≤ −0.24` (`1 ≤ |v| ≤ 3`), `−0.4030 ≤ −0.25` (`|v| ≥ 3`).
  - `(d)`: max `0.4569 ≤ 0.482` on `[1, 1.2]`, `0.3950 ≤ 0.455` on `[1.2, 2]`, `0.2439 ≤ 0.305` on `[2, λ]`, and `−0.4543 ≤ −0.25` for `|u| ≥ 2π`.
- **Lemma P193 — NEW EXTENSION to `j = 25` (Section 6):** Both Recipe `(R)` of `v190` and an independent Euler–Maclaurin formal saddle expansion (`v45`) were computed in exact `flint.fmpq` arithmetic in `ℚ(√5)` and `ℚ(√−3)` through `j = 25` (5.2 s). Exact equality `a_j = α_j` and `b_j = β_j` and the parity pattern `a_j ∈ ℚ·(√5)^j`, `b_j ∈ ℚ·(√−3)^j` hold for **all `0 ≤ j ≤ 25`** (extending `v190`'s `j ≤ 20` by 5 orders). The ratios at `j = 20..24` converge smoothly to the Borel singularities `−5/(2π²) = −0.2533030` (`−0.2534297 → −0.2533925`) and `−i/V = −0.9852784i` (`−0.9856043i → −0.9855064i`).
- **Lemmas P189, P190, P191, P192 & Corollaries 49, 50 at exact sector edges (Section 5):**
  - Lemma P191 measured implicit constants `max |R_K|·δ₀^{2K−1}/|τ|^{2K−1}` at `σ = ±λ`, `|1 − z| = 0.05`: `0.418, 2.50, 70.6, 2758` for `K = 1, 2, 3, 4`. At `σ = λ, t = 0.02, z = e^{iπ/3}`, the non-perturbative remainder `|R₂ − term₂| = 3.4347 · 10⁻⁵` matches `e^{−(π²/3)Re(1/τ)} = 3.4284 · 10⁻⁵` to 0.2%.
  - Lemma P189 (b) and (d) hold at exact boundaries `σ ∈ {−λ, −2, −1, −0.1, 0}` (`max +0.12665 < V/8 = +0.12687`) and `σ ∈ {1, 1.2, 2, 3, λ}` (`+0.2465 < 0.482`, `+0.0491 < 0.305`).
  - Lemma P192 (a) and (b) at exact sector edges (`t = 0.002`, 100 dps): `rem/(b_J τ^J)` for `g_i` at `σ = +√15` runs from `1.008 − 0.002i` (`J = 1`) to `1.083 − 0.024i` (`J = 10`); `rem/(a_J τ^J)` for `g₁` at `σ = +1` runs from `0.9992 − 0.0008i` (`J = 1`) to `0.9949 − 0.0050i` (`J = 10`).
  - Corollary 50 on the radius (`σ = 0, t = 0.002`, 180 dps) holds cleanly through `J = 15`: `|alt err|/scale_J = 0.0497, 0.0419, 0.9993, 0.0222` and `|pos err|/scale_J = 0.9992, 0.9975, 0.9950, 0.9925` for `J = 1, 5, 10, 15`.
- **Lemmas P194, P198, P199 (Section 7):**
  - Lemma P198 tested right on the exact boundary `y = Re(1/τ) = 1` for `σ = 0, 1, λ`: Jacobi dual matches the direct `q`-series to `0 .. 3.7 · 10⁻⁶⁰`, and both `|ϑ|/e^{−π²}` and `|θ₄|/(|√(π/τ)| e^{−π²/4})` equal `2.000000 ≤ 3`.
  - Lemma P194 (b) and Lemma P199 (b) at `n = 400`, `j = 0, 2, 5, 10`: the segment integrals differ from `𝔅_j(A₁, n)` and `𝔅^{1/2}_j(A₁, n)` by `2.3 · 10⁻⁶ .. 2.3 · 10⁻¹⁶` and `7.3 · 10⁻⁶ .. 7.4 · 10⁻¹⁶` times `e^{√(Vn)}` (vs the exponential bound `e^{(0.7421−1)√(Vn)} = 5.54 · 10⁻³`), and the `K_{j+1/2}` identity of Lemma P199 (c) holds to `< 10⁻⁴⁵`.
- **Theorems 195, 196, 197, 198, 201 & Corollaries 52, 53 — exact integers to `n = 10 001` & adversarial near-zero attacks (Section 8):**
  - Exact integer sequences `OE(n), c(n), V₁(n), p(n)` computed for `0 ≤ n ≤ 10 001` (1.13 s), matching direct combinatorial odd-even partition counts for `1 ≤ n ≤ 30` and satisfying Ramanujan's identity `(L1)` `c(n) = (−1)ⁿ V₁(n) − 2p(n)` **identically for all `0 ≤ n ≤ 10 001`**.
  - `(L2)` check: `max log|V₁(n)|/√n = 0.458335` over `400 ≤ n ≤ 10 001` (below `√V/2 = 0.50372` and `v192`'s `0.52`).
  - Independent contour quadrature of `M*(n)` and `W*(n)` at `n = 400, 2500` (convergence `|ΔM*| = 2.6 · 10⁻²¹`, `|ΔW*| = 3.4 · 10⁻²¹` between `64 × 28` and `80 × 32` nodes) and the adversarial near-zero `n = 2528` (`|cos(√(Vn) + 3π/8)| = 4.73 · 10⁻³`):
    - Theorem 195 & Theorem 196 hold right on top of the near-zero (`r_W √n = −0.1203`, `r_M √n = −0.3061`, `|OE − M* − (−1)ⁿ W*| = 2.11 · 10¹² < e^{0.912√n} = 8.21 · 10¹⁹`).
    - Theorem 197 & `v190` Remark 1 endpoint floor confirmed directly: at `n = 400`, `J = 3`, `|W* − W₃|/amp = 7.62 · 10⁻⁵` (endpoint floor `~ e^{−0.258√(Vn)}`) is **184× larger** than `|OE − M* − (−1)ⁿ W₃|/amp = 4.15 · 10⁻⁷`, showing why the endpoints cancel against the minor arcs in `OE − M*`.
    - Theorem 198: `(M* − M₃)/M_{term,3} = 0.96311` (`n = 400`), `0.98986` (`n = 2500`), `0.98991` (`n = 2528`).
  - Theorem 201 & Corollary 53 at `n = 10 000, 10 001`, and the adversarial near-zero `n = 9496` (`|cos(√(Vn) + π/4)| = 2.04 · 10⁻³`):
    - Leading `J = 1` holds right at the near-zero: `(c(9496)/((−1)ⁿ amp) − cos)√n = −0.06883`.
    - Through `J = 10`, `c(n)` and `−2p(n)` have identical normalized remainders `rem/scale_J ∈ [−1, +1]`. Right at `J = 15`, `V₁(n)` (`~ 10⁻²² amp`) overtakes the asymptotic term in `c(n)` (`rem/scale₁₅ = +1.436, −0.318, +7.188`), whereas `−2p(n)` continues to track `C_J(n)` cleanly through `J = 20` (`rem/scale₂₀ = +0.1478, −0.1487, −0.3055`; relative error `2.4 · 10⁻²⁸` to `8.3 · 10⁻²⁸`)!
    - After `J = 20`, `(c(n) − C₂₀(n))/((−1)ⁿ V₁(n)) = 1.00000192` (`n = 10 000`), `1.00000491` (`n = 10 001`), and `0.99999875` (`n = 9496`) — six significant digits of `V₁(n)` emerging directly as the remainder of `c(n) − C₂₀(n)`.
  - Corollary 52 up to `n = 10 001`: `max log|c(n)|/√n` on `[9000, 10 001]` is `0.958272` (`1.007451` after restoring `3^{1/4}√n`, vs `√V = 1.007443`); `(−1)ⁿ c(n)` changes sign **17 times** on `[2000, 10 000]` (predicted `√V (100 − √2000)/π = 17.73`).

## Results table

| id | result | domain / test | worst value / finding | verdict |
|---|---|---|---|---|
| 1 | Lemma P184 (`v189`) | quadrature vs `q`-series at `σ = 0, ±λ` and `σ = 5` outside `𝒮` | rel err `4.4 · 10⁻²⁷` … `3.5 · 10⁻¹⁷` | **holds** |
| 2 | Lemma P185 (`v189`) | `R(z, τ)` on `|z| = e^{−t/2}` and `|z| = 1`, `σ = ±λ`, `t` to `0.002` | `max |R| = 0.8123`; `max |R||1−z|/|τ| = 0.4451`; strip sup `0.9670` | **holds** |
| 3 | Lemma P186 (`v189`) | majorant `S` & `t log|𝒪|` at arc edges, `q = i`, Dirichlet edge, roots, `π/φ` | excess `0.193 → 0.083 → 0.046`; `max t log|𝒪| = 0.12015 < 0.20562` | **holds** |
| 4 | Lemma P187 (`v189`) | global grid optimization of `(a)`–`(d)` + `v192` sub-intervals + Arb audit | all 4 bounds hold; one wrong-way printed rounding (`−0.244` vs `−0.24380`, margin `3.8e-3` to `−0.24`) | **holds** (1 cosmetic rounding) |
| 5 | Lemma P188 (`v189`) | classical complex stationary phase; line-by-line reading | conditions verified in all applications (`v189` §5) | **holds** |
| 6 | Lemma P189 (`v189`) | `(a)`–`(d)` at exact boundaries `σ = −λ … 0`, `σ = 1 … λ` | `max = +0.12665 < V/8` (`(b)`), `+0.2465 < 0.482` (`(d)`) | **holds** |
| 7 | Theorem 195 (`v189`) | `M*(n), W*(n)` quadrature at `n = 400, 2500` and near-zero `n = 2528` | `|OE − M* − (−1)ⁿ W*| < e^{0.912√n}` by `> 10⁷×`; `|r_W|√n ≤ 0.148` | **holds** |
| 8 | Theorem 196 (`v189`) | `M*(n)` leading term & Arb audit of line 197 | `r_M √n = −0.3061`; line 197 prints `1.3900` for `1.390044` (line 201 safely uses `1.391`) | **holds** (1 cosmetic rounding) |
| 9 | Corollary 49 (`v189`) | radial limit via `g_i, g₁` (`σ = 0`, `t = 0.002`) | `J = 1` error `0.0497 × scale₁` (alt), `0.9992 × scale₁` (pos) | **holds** |
| 10 | Lemma P190 (`v190`) | line-by-line proof reading (`K = J`, `L = 5J`, `P = 2J + 2L`) + tested via P192 | all truncations and exponents checked | **holds** |
| 11 | Lemma P191 (`v190`) | `K = 1..4` at `σ = ±λ`, `|1 − z| = 0.05`; non-perturbative check at `t = 0.02` | `C_K = 0.418, 2.50, 70.6, 2758`; `|R₂ − term₂| = 3.435 · 10⁻⁵` vs `3.428 · 10⁻⁵` | **holds** |
| 12 | Lemma P192 (`v190`) | `g_i` at `σ = +√15` and `g₁` at `σ = +1`, `t = 0.002`, `J = 1..10` (100 dps) | `rem/(b_J τ^J) = 1.008 … 1.083`; `rem/(a_J τ^J) = 0.999 … 0.995` | **holds** |
| 13 | Lemma P193 (`v190`) | exact `flint.fmpq` in `ℚ(√5)`, `ℚ(√−3)` for Recipe `(R)` vs `v45` formal | **exact match `a_j = α_j`, `b_j = β_j` and parity for ALL `0 ≤ j ≤ 25`** | **holds** (extended to `j = 25`) |
| 14 | Lemma P194 (`v190`) | segment integral vs `𝔅_j(A₁, n)` at `n = 400`, `j = 0, 2, 5, 10` | diff `2.3 · 10⁻⁶ … 2.3 · 10⁻¹⁶ × e^{√(Vn)}` (bound `5.5 · 10⁻³`) | **holds** |
| 15 | Theorem 197 (`v190`) | `OE − M*` vs `W_3` and `W*` vs `W_3` endpoint floor (`n = 400, 2500, 2528`) | `|OE − M* − (−1)ⁿ W₃|/amp = 4.1 · 10⁻⁷` (184× below `W*` floor at `n = 400`) | **holds** |
| 16 | Theorem 198 (`v190`) | `(M* − M₃)/M_{term,3}` at `n = 400, 2500, 2528` | `0.96311, 0.98986, 0.98991` | **holds** |
| 17 | Corollary 50 (`v190`) | radial expansion at `σ = 0, t = 0.002`, `J = 1, 5, 10, 15` (180 dps) | `|alt err|/scale_J ≤ 0.9993`; `|pos err|/scale_J ≤ 0.9992` | **holds** |
| 18 | Lemma P198 (`v192`) | Jacobi identity & bounds right at `y = Re(1/τ) = 1`, `σ = 0, 1, λ` | dual err `≤ 3.7 · 10⁻⁶⁰`; both bound ratios `= 2.000000 ≤ 3` | **holds** |
| 19 | Lemma P199 (`v192`) | segment vs `𝔅^{1/2}_j`, series & `K_{j+1/2}` identity (`n = 400`, `j = 0, 2, 5, 10`) | segment diff `7.3 · 10⁻⁶ … 7.4 · 10⁻¹⁶`; `K_{j+1/2}` err `< 10⁻⁴⁵` | **holds** |
| 20 | Theorem 201 (`v192`) | exact `c(n)` at `n = 10 000, 10 001` & near-zero `n = 9496`, `J = 1..20` + Arb audit | `J ≤ 10` all `|q| ≤ 1.00`; 2 wrong-way printed roundings on line 74 (true unrounded bound safe) | **holds** (2 cosmetic roundings) |
| 21 | Corollary 52 (`v192`) | `log|c(n)|/√n` on `[9000, 10 001]` & sign changes on `[2000, 10 000]` | `0.9583` (`1.007451` w/ prefactor vs `1.007443`); 17 sign changes vs `17.73` | **holds** |
| 22 | Corollary 53 (`v192`) | exact `(L1)` & `(L2)` to `n = 10 001`; `−2p(n)` to `J = 20` & `V₁(n)` floor | `(L1)` exact to `10 001`; `−2p` to `2.4 · 10⁻²⁸`; `(c − C₂₀)/((−1)ⁿ V₁) = 1.000002` | **holds** (given `(L1)`, `(L2)`) |

## Constants audit (the four wrong-way printed roundings)

All 49 constants and inequality steps were certified in 128-bit `python-flint` Arb balls (`run_log_stress_v17_neon.txt`, Section 1). Forty-five are strictly on the safe side; four printed intermediate values are rounded the wrong way:

| where | printed | true (Arb enclosure) | used as | effect |
|---|---|---|---|---|
| `v189` Lemma P187 (c), line 103 | `f_{c1}(1.45) = −0.244` | `−0.2438013943` (exact `−0.24395…`) | upper bound (`≤ −0.24`) | none: `−0.24380 ≤ −0.24` with margin `3.80 · 10⁻³` |
| `v189` Theorem 196, line 197 | `n t₁ + 0.483/t₁` → `e^{1.3900√n}` | `1.3900440900 · √n` | upper bound | none: line 201 uses `O(e^{1.391√n})` (margin `9.56 · 10⁻⁴`) and needs `< π/√5 = 1.40496` |
| `v192` Theorem 201, line 74 | `n t = V/(4t)` → `e^{0.2537/t}` | `0.2537354016 / t` | upper bound | none: true unrounded sum `V/4 + 0.151 = 0.4047354 < 0.405` (margin `2.65 · 10⁻⁴`) |
| `v192` Theorem 201, lines 74 & 80 | `0.405/t` → `e^{0.798·√(Vn)}` | `(0.810/V)√(Vn) = 0.7980754704 · √(Vn)` | upper bound | none: true unrounded `(V/4 + 0.151)·2/V = 0.797554… < 0.798` (margin `4.46 · 10⁻⁴`) |

## Readings

| item | read | verdict |
|---|---|---|
| `v189` Lemmas P184–P189, Theorems 195–196, Corollary 49 | line by line | **holds**; no logical gap (2 cosmetic roundings noted above) |
| `v190` Lemmas P190–P194, Theorems 197–198, Corollary 50 | line by line | **holds**; no logical gap; Remark 1's endpoint cancellation and Remark 2's open scope are both accurately stated |
| `v192` Lemmas P198–P199, Theorem 201, Corollaries 52–53 | line by line | **holds**; no logical gap (2 cosmetic roundings on line 74/80 noted above; `(L1)` and `(L2)` properly labelled `literature`) |

## Slips of my own during script development

Recorded for transparency (all were bugs in `stress_v17_neon.py`, none in the addenda):

1. **Section 1 (`V_alt` trigamma cross-check):** first wrote `(√3/18)(ψ₁(1/3) − ψ₁(2/3))` instead of `(√3/12)(ψ₁(1/3) − ψ₁(2/3))` for `Cl₂(π/3)`. Fixed.
2. **Sections 2, 7, 8 (Gauss–Legendre nodes):** first used `float64` nodes from `numpy.polynomial.legendre.leggauss` inside `mpmath` quadratures, capping accuracy at 15 digits. Replaced with Newton-refined arbitrary-precision `mp_leggauss(n, dps)`.
3. **Section 6 (`v45` formal expansion):** first wrote `−½ Li₁(x)` instead of `+½ Li₁(x)` for `−½ log(1 − x)` in `compute_v45_formal`, causing a mismatch from `j = 1`. Fixed; exact match through `j = 25` followed immediately.
4. **Section 5B (`B₂` factor):** first wrote `(1/12)·(2τ)·Li₀(z)/2` instead of `(1/6)·(2τ)·Li₀(z)/2` (`B₂ = 1/6`, `B₂/2! = 1/12`), dividing by `2` twice and leaving a `6.7 · 10⁻³` linear residual. Fixed; `|R₂ − term₂| = 3.435 · 10⁻⁵` then matched `e^{−(π²/3)Re(1/τ)} = 3.428 · 10⁻⁵`.
5. **Sections 5D & 5E (term cancellation in `q`-series):** at `t = 0.002, σ = +1`, `g₁(τ)` has ~36 digits of term cancellation (`|g₁| ~ 10^{53.6}` vs max term `~ 10^{89.3}`), so `dps = 55` failed at `J = 10` (fixed by raising Section 5D to `100 dps`). At `t = 0.002, σ = 0`, `g_i(t)` has ~107 digits of term cancellation (`|g_i| = O(1)` vs max term `e^{π²/(20t)} ~ 10^{107.1}`), so `dps = 100` failed on `alt` (fixed by raising Section 5E to `180 dps`).
6. **Section 8D (`c(n)` at `J = 15`):** first asserted `|c(n) − C_J(n)|/scale_J < 1.05` through `J = 15` at `n = 10 000`; in fact `|V₁(10 000)|/amp` crosses `scale_J/amp` right at `J = 15`, producing `+1.436` for `c(10 000)` while `−2p(10 000)` stays at `−0.401` (and `+0.148` at `J = 20`) — a direct confirmation of Corollary 53's `V₁(n)` floor.
