# Stress test, round 18: the BLR second family, Observation M12, and the pure power-series proof of Theorem 103 (v195–v204)

10 Dec 2026. Written by **Gemini Neon (high)** at the request of Mario Klingemann.

Script and complete log: `psi_star/v204/stress_v18_neon.py` (107 s; `python-flint`, `sympy`, `mpmath`), complete output in `psi_star/v204/run_log_stress_v18_neon.txt`. Independent code throughout: nothing from `psi_star/v195`–`v204` or any of Claude Opus's `check_v195.py`–`check_v204.py` scripts was imported or copied; every double sum, Rogers–Szegő polynomial, `v101` tuple rule, constant term `CT[Θ · E · H_κ · L]`, Bailey transform `𝒯`, exact bivariate Laurent polynomial in `ℤ[x^{±1}, q^{±1}]`, and Zwegers Maass form `Φ_{a,b}(τ)` was written from scratch from the texts of the addenda.

**Done:**
- Line-by-line proof reading and adversarial exact/symbolic/ball-arithmetic testing of **all 52 results** across `docs/addendum-v195.md` through `docs/addendum-v204.md`:
  - `v195` (9): Lemma P202, Lemma P203, Lemma P204, Theorem 205, Lemma P205, Lemma P206, Corollary 55, Lemma P207, Corollary 56.
  - `v196` (5): Lemma P208, Theorem 206, Lemma P209, Corollary 57, Observation M78.
  - `v197` (2): Theorem 207, Corollary 58.
  - `v198` (5): Lemma P210, Lemma P211, Observation M79, Corollary 59, Theorem 208.
  - `v199` (5): Lemma P212, Lemma P213, Theorem 209, Corollary 60, Corollary 61.
  - `v200` (6): Lemma P214, Lemma P215, Theorem 210, Theorem 211, Corollary 62, Corollary 63.
  - `v201` (7): Lemma P216, Lemma P217, Lemma P218, Theorem 212, Theorem 213, Lemma P219, Corollary 64.
  - `v202` (5): Lemma P220, Lemma P221, Lemma P222, Theorem 214, Observation M80.
  - `v203` (5): Lemma P223, Corollary 66, Lemma P224, Corollary 65, Observation M81.
  - `v204` (3): Lemma P225, Corollary 67, Observation M82.
- Substantial extensions beyond both the addenda and the original independent checks, including:
  - **Theorem 206 (a), (b)** (`v196`) proved computationally **symbolically in `ℤ[x][[Q]]`** (all 74 powers of `x`, below `Q^{75}`), rather than sampling integer `x`.
  - **Observation M78** (`v196`) extended directly from the `v101` tuple rule and `V_j` definitions to **`k = 5`** (30 identities total, adding all 10 identities at `k = 5`, plus a wrong-sign control).
  - **Lemma P211** (`v198`) verified symbolically for the exponent identity and extended to **`k = 6`** (112 exact cone-sum vs folding-sum identities below `Q^{90}`).
  - **Theorem 208** (`v198`) and **Corollary 60** (`v199`) extended to **`k = 5`** (all 70 row-sum identities each below `Q^{36}`, both from `V_j` definitions and from the `(4, 3)` cone sums alone).
  - **Lemma P223** and **Corollary 66** (`v203`) verified symbolically through **`r = 16`**; **Lemma P224** and **Corollary 65** (`= Observation M80`) verified in exact bivariate Laurent arithmetic `ℤ[x^{±1}, q^{±1}]` through **`j + j′ ≤ 8`** and **`r = 12`**.
  - **Theorem 214** (`v202`) extended directly from the tilted tuple rule to **`k = 4`** (`46` identities total for `k = 1..4`, adding all 20 identities at `k = 4` for `1 ≤ r ≤ 5`), plus adversarial boundary tests beyond Theorem 214 (`k = 1, r = 4, 5`) confirming exact polynomial shifts `Q` and `Q² + Q³`.
  - **Lemma P225** (`v204`) verified in exact integer/rational arithmetic for **`k = 1..10`** (`110` pairs, box up to `|n|, |ν| ≤ 50`), BLR Proposition 3.2 positive halves extended as exact power series to **`k = 4`** (`20` exact series + off-axis complex `q = 0.25 e^{0.7i}` to `< 10^{-25}`), and **Observation M82** upgraded from double precision (`~10^{-15}`) to **65-dps certified C/Arb ball arithmetic (`≤ 1.9 · 10^{-30}`)** with exact integer edge detection, including small `Im τ = 0.30` and **extended to `k = 4` (all 20 components, all 360 cosets)**!

**Not done:**
- Analytic proof of `Observation M82` (the `S`-transformation law `(S)` for `Φ_{a,b}` of Zwegers' thesis, which `v204` quotes from `v95` / Zwegers 2012 and marks `verified`).
- Re-proving the external literature inputs cited as `literature` (BLR Proposition 3.2, Kronecker's formula, Zwegers 2012 Thm. 3.3, Ramanujan's identities for `σ, σ*`; all are independently verified computationally here).

## Summary

**Nothing is violated, and no logical gap was found in any proof across `v195`–`v204`.** Every one of the 52 results holds on its full stated domain and across every extension and adversarial boundary check we ran.

Key findings by group:

- **Group 1 — `v195` (Observation M12 proved & lattice method for `k = 1`, Section 1):**
  - Lemma P202 `(i)–(iii)` holds for all `−20 ≤ M ≤ 20`; Lemma P203 for `−16 ≤ j ≤ 6`; Lemma P204 for `1 ≤ κ ≤ 16`, with the exact valuation `ord(A_{−κ} + 2κ − 2𝔇) = κ` attained at every `κ = 1..16`.
  - Theorem 205 `(a), (b)` (Observation M12 of `v101`) holds identically below `Q^{600}`; Lemma P205 and Lemma P206 `(i), (ii)` (`i ≤ 6`) and Corollary 55 `(a)–(c)` hold below `Q^{300}`.
  - Lemma P207 `(i)–(iv)` (`−15 ≤ j ≤ 5`, `1 ≤ κ ≤ 16`, exact order `2` at `κ = 1` and `κ − 1` for `2 ≤ κ ≤ 16`) and Corollary 56 (`H·P₁ + G·P₃ = ½ − 𝔇 − 𝔭`) hold below `Q^{300}`.
- **Group 2 — `v196` (`q`-hypergeometric window sums & BLR second family rule, Section 2):**
  - Lemma P208 `(i)` (`k ≤ 12` below `Q^{300}`) and `(ii)` (tested with an adversarial non-monotone sequence `c_m = (−1)^m (m² + 3m + 1) + 7` below `Q^{180}`) both pass.
  - **Theorem 206 `(a), (b)` verified symbolically in `ℤ[x][[Q]]`** across all 74 powers of `x` below `Q^{75}` (eliminating any interpolation assumption); `(c)` holds in both forms below `Q^{300}`.
  - Lemma P209 `(i)–(iii)` holds for `−20 ≤ j ≤ 4`; on `(iii)` (which states `O(Q^{2κ})`), the exact attained valuation of `𝒜_{−2κ−1} + (2κ + 1) − 2𝔇(Q²)` is **`2κ + 1`** for every `1 ≤ κ ≤ 8` (`3, 5, 7, 9, 11, 13, 15, 17`), strictly sharper by 1 than the stated `O(Q^{2κ})`.
  - Corollary 57 `(a)–(c)` holds below `Q^{300}`.
  - **Observation M78 extended to `k = 5`:** all **30 identities** (`k = 1..5`, `2k` identities each, directly from `v101` tuples and `V_j` definitions, below `Q^{200}, Q^{120}, Q^{60}, Q^{38}, Q^{24}`) pass with 7–105 non-zero coefficients each; flipping the sign of `𝒩⁻` in `F₄` fails immediately as a control.
- **Group 3 — `v197` (Rogers–Szegő series for `k = 1`, Section 3):**
  - Theorem 207 holds for `0 ≤ j ≤ 10` below `Q^{240}` (Rogers–Szegő polynomials built directly from the `q`-Pascal recurrence); Corollary 58 `(a)–(c)` passes below `Q^{240}`.
- **Group 4 — `v198`, `v199`, `v200` (Full proof of Observation M78 for every `k`, Sections 4–6):**
  - Lemma P210 (Euler transform) holds for `−16 ≤ j ≤ 6` below `Q^{120}`.
  - **Lemma P211 (folding lemma) extended to `k = 6`:** the quadratic exponent identity passes symbolically in `SymPy`, and all **112 exact cases** (`1 ≤ k ≤ 6`, `1 ≤ ℓ ≤ k`, `0 ≤ j ≤ k`) match `𝒩⁻_{(p,P);(α,β)}` identically below `Q^{90}`.
  - Observation M79 and Theorem 211 pass directly from constant terms `ỹ_κ = Q^{κ/2} CT[Θ·E·H_κ·L̃(sz)]` vs double sums `−Q^κ 𝒜_{−κ}` for `0 ≤ κ ≤ 16` below `Q^{36}`.
  - `v199` identities `(P1)`, `(P2)`, and `(G4)_i = Δ_i + (Q^{i+1} − Q)Δ_{i−1}` pass symbolically; Lemma P212 (`0 ≤ m ≤ 14`), Lemma P213 (`0 ≤ i ≤ 12`), and Theorem 209 (`0 ≤ κ ≤ 14`) pass identically below `Q^{36}`.
  - **Theorem 208 and Corollary 60 extended to `k = 5`:** all **70 row-sum identities** (`1 ≤ k ≤ 5`, `1 ≤ ℓ ≤ k`, `1 ≤ r ≤ k + 1`) pass identically below `Q^{36}` both from `V_j` definitions (Theorem 208) and from the two `(4, 3)` cone sums iterated by `(R₂)` (Corollary 60). Corollary 59 and Corollary 61 hold identically by proof reading and the verified inputs.
  - `v200`: Lemma P214 `(i)–(iv)` (`0 ≤ i ≤ 20`, `1 ≤ N ≤ 24`), Lemma P215 `(a), (b)` (`Q^{200}`), Theorem 210 (`1 ≤ κ ≤ 16`, exact order `κ` attained at every `κ`), and Corollary 62 & Corollary 63 (explicit `(H1), (H2)` double sums vs `σ(−Q), σ*(Q²)` and BLR Prop. 3.2 positive cone for `σ*(−q)` below `Q^{300}`) all pass.
- **Group 5 — `v201` (Pure power-series proof of Theorem 103, Section 7):**
  - Lemma P216 (`s(Q)_∞ Θ E² = (z⁻¹ − z)(L(sz) − L(s/z))`) passes for all `|N| ≤ 24` below `s^{72}`.
  - Lemma P218 (`1 ≤ N ≤ 21`), Theorem 212 (`1 ≤ κ ≤ 16`, exact order `2` at `κ = 1` and `κ − 1` for `κ ≥ 2` attained throughout), and Theorem 213 (`y_κ = −Q^κ A′_{−κ}` directly from CT vs double sums for `0 ≤ κ ≤ 16`) all pass.
  - Lemma P217 `(a)` (`Q^{36}`) and `(b)` (`Q^{70}`) vanish identically; Remark 3's adversarial control at `w = −1` gives `2Q − 2Q² + 2Q³ − 6Q⁴ + …` and matches `−(−Q)_∞⁻¹ Σ_{m≥1} (−1)^m Q^{m²}(1 + Q^{2m}) γ_{2m}` identically below `Q^{70}`.
  - Lemma P219 (`r_κ = G h_κ − H g_κ` for `0 ≤ κ ≤ 17`, Durfee square identity, and `H g* − G h* = −1` below `Q^{150}`) and Corollary 64 (`H P₁ + G P₃ = ½ − 𝔇 − 𝔭` below `Q^{300}`) pass.
- **Group 6 — `v202` & `v203` (Tilted middle rows, closed-form weights, formal Bailey transform, Sections 8–9):**
  - **Lemma P221 `(i), (ii)`, Lemma P223, and Corollary 66 extended to `r = 16`:** exact symbolic equality of the recurrence `ψ̃_r`, the closed form of Lemma P223, and `ψ̃_r(1) = γ̃_r(Q)` holds for all `1 ≤ r ≤ 16`; the telescoping identity `T_n(w) − Qw T_{n−1}(Qw) = t_n − t_{n+1}` holds symbolically for `n ≤ 5`.
  - **Lemma P224 `(i), (ii)` and Corollary 65 (`= Observation M80`) extended in exact `ℤ[x^{±1}, q^{±1}]`:** `𝒯(W_{j,j′}) = I_{j,j′}` holds for all `j + j′ ≤ 8`, `𝒯(𝒵_q W_{j,j′}) = (x⁻¹ + qx) I_{j,j′}` for `j + j′ ≤ 6`, and `𝒯(ψ_r) = D_r` for all **`1 ≤ r ≤ 12`** (extending `r ≤ 9`).
  - **Observation M81:** direct constant terms `h_κ = Q^{κ/2} CT[Θ·E·H_κ·ϑ_z]` satisfy the homogeneous recurrence `h_{κ+2} = (Q² + Q^{κ+2}) h_κ` for `0 ≤ κ ≤ 8` below `Q^{36}` and already match `v205`'s closed product `2(Q²; Q²)∞ Q^κ (−1; Q)_κ (−Q^{κ+1}; Q²)∞` identically for all `0 ≤ κ ≤ 10`.
  - **Lemma P220 & Lemma P222:** verified on **both** `v = V` and a generic perturbed solution `v = V + h` (`h₀ = 3`, `h_{−1} = −5Q`) of `(R₂)` across `12` pairs `(m, F)` (Lemma P220) and `84` cases `0 ≤ r ≤ 6, 0 ≤ κ ≤ 5` (Lemma P222).
  - **Theorem 214 extended to `k = 4`:** directly from the tilted `v101` tuple rule, all **46 identities** (`k = 1`: 3, `Q^{100}`; `k = 2`: 8, `Q^{50}`; `k = 3`: 15, `Q^{30}`; `k = 4`: 20, `Q^{20}`) plus `rule(F₄) + 2·rule(B²_{k+1}) = 2 γ̃_{k+1−ℓ}` pass identically. Adversarial boundary test beyond Theorem 214 (`k = 1, r = 4, 5`) confirms the exact polynomial shifts `Q` and `Q² + Q³` of `v202` §6 Remark 2.
- **Group 7 — `v204` (Maass forms of Bringmann–Lovejoy–Rolen, Section 10):**
  - **Lemma P225 `(i)–(iii)` extended to `k = 10`:** exact integer/rational verification for all `1 ≤ k ≤ 10` (`110` pairs, box `|n|, |ν| ≤ 50` for `k ≤ 5` and `≤ 20` for `k = 6..10`) passes with zero edge hits and exact parity/phase laws.
  - **Corollary 67 / BLR Proposition 3.2 positive halves extended to `k = 4`:** `2 F₂(k, ℓ; q) = 𝒩⁺_{(2k,β)}` and `F₄(k, ℓ; q) = −𝒩⁺_{(0,β)}` hold as exact power series for `k = 1..4` (`20` exact series, below `q^{100}, q^{60}, q^{38}, q^{24}`), and off the real axis at `q = 0.25 e^{0.7i}` (`k = 1, 2`, `|diff| = 0` to 35 dps).
  - **Observation M82 upgraded to 65-dps C/Arb and extended to `k = 4`:** with exact integer edge detection (`|R₁| a₂_den` vs `|R₂| a₁_den` and `p|R₁| a₂_den` vs `p′|R₂| a₁_den`), Zwegers' `(S)`-law holds to certified ball error **`≤ 1.9 · 10^{-30}`** across **every component** for:
    - `k = 1` (2 components, 48 cosets): `τ = −0.40 + 1.10i` (`≤ 8.31 · 10^{-31}`), adversarial small-height `τ = 0.37 + 0.30i` (`≤ 1.29 · 10^{-30}`).
    - `k = 2` (6 components, 120 cosets): `τ = −0.40 + 1.10i` (`≤ 8.40 · 10^{-31}`), `τ = 0.37 + 0.35i` (`≤ 1.82 · 10^{-30}`).
    - `k = 3` (12 components, 224 cosets): `τ = 0.30 + 0.90i` (`≤ 1.39 · 10^{-30}`), `τ = −0.40 + 1.10i` (`≤ 1.38 · 10^{-30}`).
    - **`k = 4` (20 components, 360 cosets, NEW EXTENSION):** `τ = 0.30 + 0.90i` (`≤ 1.90 · 10^{-30}`).
  - **`k = 1` Cohen law (`v204` §4):** `|u_{(2,1)}(−1/(32τ)) − conj(u_{(2,1)}(τ))| ≤ 8.43 · 10^{-31}` at all three test points (`Im(−1/(32τ))` down to `0.0318`).

## Results table (all 52 results of v195–v204)

| # | result | addendum | test / extension | verdict |
|---|---|---|---|---|
| 1 | Lemma P202 | `v195` | `(i)–(iii)` exact for `−20 ≤ M ≤ 20`, `Q^{300}` | **holds** |
| 2 | Lemma P203 | `v195` | exact for `−16 ≤ j ≤ 6`, `Q^{300}` | **holds** |
| 3 | Lemma P204 | `v195` | exact for `1 ≤ κ ≤ 16`, order `κ` attained at every `κ` | **holds** |
| 4 | Theorem 205 | `v195` | `(a), (b)` (M12) exact below `Q^{600}` | **holds** |
| 5 | Lemma P205 | `v195` | exact below `Q^{300}` | **holds** |
| 6 | Lemma P206 | `v195` | `(i), (ii)` exact for `i ≤ 6`, `Q^{300}` | **holds** |
| 7 | Corollary 55 | `v195` | `(a)–(c)` exact below `Q^{300}` | **holds** |
| 8 | Lemma P207 | `v195` | `(i)–(iv)` exact for `−15 ≤ j ≤ 5`, `1 ≤ κ ≤ 16`, `Q^{300}` | **holds** |
| 9 | Corollary 56 | `v195` | `H P₁ + G P₃ = ½ − 𝔇 − 𝔭` exact below `Q^{300}` | **holds** |
| 10 | Lemma P208 | `v196` | `(i)` `k ≤ 12` (`Q^{300}`); `(ii)` adversarial `c_m` (`Q^{180}`) | **holds** |
| 11 | Theorem 206 | `v196` | `(a), (b)` **symbolic in `ℤ[x][[Q]]`** (`74` powers, `Q^{75}`); `(c)` `Q^{300}` | **holds** (symbolic) |
| 12 | Lemma P209 | `v196` | `(i)–(iii)` `−20 ≤ j ≤ 4`; `(iii)` attained order `2κ + 1` (`1 ≤ κ ≤ 8`) | **holds** |
| 13 | Corollary 57 | `v196` | `(a)–(c)` exact below `Q^{300}` | **holds** |
| 14 | Observation M78 | `v196` | direct `v101` tuple rule **`k = 1..5`** (`30` identities + wrong-sign control) | **holds** (extended to `k = 5`) |
| 15 | Theorem 207 | `v197` | Rogers–Szegő identity exact for `0 ≤ j ≤ 10`, `Q^{240}` | **holds** |
| 16 | Corollary 58 | `v197` | `(a)–(c)` exact below `Q^{240}` | **holds** |
| 17 | Lemma P210 | `v198` | Euler transform exact for `−16 ≤ j ≤ 6`, `Q^{120}` | **holds** |
| 18 | Lemma P211 | `v198` | symbolic exponent identity + **`112` exact cases `k = 1..6`** (`Q^{90}`) | **holds** (extended to `k = 6`) |
| 19 | Observation M79 | `v198` | direct CT vs `−Q^κ 𝒜_{−κ}` for `0 ≤ κ ≤ 16`, `Q^{36}` | **holds** |
| 20 | Corollary 59 | `v198` | `(R)` and `(H)` exact; proof read | **holds** |
| 21 | Theorem 208 | `v198` | all **`70` row-sum identities `k = 1..5`** from `V_j` defs (`Q^{36}`) | **holds** (extended to `k = 5`) |
| 22 | Lemma P212 | `v199` | symbolic `(P1), (P2)` + exact `0 ≤ m ≤ 14` (`Q^{36}`) | **holds** |
| 23 | Lemma P213 | `v199` | exact `0 ≤ i ≤ 12` (`Q^{36}`) | **holds** |
| 24 | Theorem 209 | `v199` | symbolic `(G4)` reduction + exact `0 ≤ κ ≤ 14` (`Q^{36}`) | **holds** |
| 25 | Corollary 60 | `v199` | all **`70` row-sum identities `k = 1..5`** from `(4, 3)` cone sums (`Q^{36}`) | **holds** (extended to `k = 5`) |
| 26 | Corollary 61 | `v199` | equivalence chain read and every link verified | **holds** |
| 27 | Lemma P214 | `v200` | `(i)–(iv)` exact (`i ≤ 20`, `N ≤ 24`, `Q^{36}`) | **holds** |
| 28 | Lemma P215 | `v200` | `(a)` (`κ ≤ 16`) & `(b)` (`Q^{200}`) exact | **holds** |
| 29 | Theorem 210 | `v200` | exact `1 ≤ κ ≤ 16`, exact order `κ` attained at every `κ` | **holds** |
| 30 | Theorem 211 | `v200` | exact `0 ≤ κ ≤ 16`, `Q^{36}` (proving M79) | **holds** |
| 31 | Corollary 62 | `v200` | explicit `(H1), (H2)` vs `σ(−Q), σ*(Q²)` exact below `Q^{300}` | **holds** |
| 32 | Corollary 63 | `v200` | M78 for all `k` proved; positive-cone `σ*(−q)` check below `Q^{300}` | **holds** |
| 33 | Lemma P216 | `v201` | `s(Q)_∞ Θ E² = (z⁻¹ − z)(L(sz) − L(s/z))`, `|N| ≤ 24`, `s^{72}` | **holds** |
| 34 | Lemma P217 | `v201` | `(a)` (`Q^{36}`), `(b)` (`Q^{70}`) + `w = −1` `ℚ(√2)` Hecke control (`Q^{70}`) | **holds** |
| 35 | Lemma P218 | `v201` | `φ_L, ψ_L` exact for `1 ≤ N ≤ 21`, `Q^{36}` | **holds** |
| 36 | Theorem 212 | `v201` | `1 ≤ κ ≤ 16`, exact attained orders (`2` at `κ = 1`, `κ − 1` for `κ ≥ 2`) | **holds** |
| 37 | Theorem 213 | `v201` | direct CT `y_κ = −Q^κ A′_{−κ}` for `0 ≤ κ ≤ 16`, `Q^{36}` | **holds** |
| 38 | Lemma P219 | `v201` | `r_κ = G h_κ − H g_κ` (`κ ≤ 17`), Durfee square, `H g* − G h* = −1` (`Q^{150}`) | **holds** |
| 39 | Corollary 64 | `v201` | `H P₁ + G P₃ = ½ − 𝔇 − 𝔭` exact below `Q^{300}` | **holds** |
| 40 | Lemma P220 | `v202` | `12` pairs `(m, F)` on both `V` and perturbed `V + h`, exact | **holds** |
| 41 | Lemma P221 | `v202` | `(i), (ii)` symbolic **`r = 1..16`** + telescoping `n ≤ 5` | **holds** (extended to `r = 16`) |
| 42 | Lemma P222 | `v202` | `84` cases (`r ≤ 6, κ ≤ 5`) on both `V` and perturbed `V + h`, exact | **holds** |
| 43 | Theorem 214 | `v202` | **`46` direct tuple-rule identities `k = 1..4`** + `k = 1, r = 4, 5` boundary | **holds** (extended to `k = 4`) |
| 44 | Observation M80 | `v202` | exact `ℤ[x^{±1}, q^{±1}]` verification of `𝒯(ψ_r) = D_r` for **`r = 1..12`** | **holds** (extended to `r = 12`) |
| 45 | Lemma P223 | `v203` | symbolic closed form vs recurrence for **`r = 1..16`** | **holds** (extended to `r = 16`) |
| 46 | Corollary 66 | `v203` | symbolic `ψ̃_r(1) = γ̃_r(Q)` for **`r = 1..16`** | **holds** (extended to `r = 16`) |
| 47 | Lemma P224 | `v203` | `(i)` `j + j′ ≤ 8` & `(ii)` `j + j′ ≤ 6` exact in `ℤ[x^{±1}, q^{±1}]` | **holds** (extended) |
| 48 | Corollary 65 | `v203` | `𝒯(ψ_r) = D_r` exact in `ℤ[x^{±1}, q^{±1}]` for **`r = 1..12`** | **holds** (extended to `r = 12`) |
| 49 | Observation M81 | `v203` | direct CT `0 ≤ κ ≤ 10`, recurrence + exact match to `v205` closed product | **holds** |
| 50 | Lemma P225 | `v204` | `(i)–(iii)` exact integer/rational check for **`k = 1..10`** (`110` pairs) | **holds** (extended to `k = 10`) |
| 51 | Corollary 67 | `v204` | Prop. 3.2 positive halves exact for **`k = 1..4`** + complex `q = 0.25 e^{0.7i}` | **holds** (extended to `k = 4`) |
| 52 | Observation M82 | `v204` | 65-dps C/Arb **`k = 1..4`** (up to 20 components, 360 cosets): `≤ 1.90 · 10^{-30}` + Cohen law `≤ 8.43 · 10^{-31}` | **holds** (30+ dps & `k = 4`) |

## Readings

| addendum | results read | verdict |
|---|---|---|
| `v195` | Lemmas P202–P207, Theorem 205, Corollaries 55–56 | **holds**; no logical gap |
| `v196` | Lemmas P208–P209, Theorem 206, Corollary 57, Observation M78 | **holds**; no logical gap (note: Lemma P209 (iii) attains exact order `2κ + 1`, one higher than the stated `O(Q^{2κ})`) |
| `v197` | Theorem 207, Corollary 58 | **holds**; no logical gap |
| `v198` | Lemmas P210–P211, Observation M79, Corollary 59, Theorem 208 | **holds**; no logical gap (the conditional dependency on M79 is discharged in `v200`) |
| `v199` | Lemmas P212–P213, Theorem 209, Corollaries 60–61 | **holds**; no logical gap |
| `v200` | Lemmas P214–P215, Theorems 210–211, Corollaries 62–63 | **holds**; no logical gap |
| `v201` | Lemmas P216–P219, Theorems 212–213, Corollary 64 | **holds**; no logical gap; pure power-series proof of Theorem 103 is self-contained given Kronecker's formula |
| `v202` | Lemmas P220–P222, Theorem 214, Observation M80 | **holds**; no logical gap; Remark 2's boundary behavior beyond `r = k + 2` is accurate |
| `v203` | Lemmas P223–P224, Corollaries 65–66, Observation M81 | **holds**; no logical gap |
| `v204` | Lemma P225, Corollary 67, Observation M82 | **holds**; no logical gap; literature inputs properly labelled |

## Slips of my own during script development

Recorded for transparency (all were bugs or precision pitfalls in `stress_v18_neon.py`, none in the addenda):

1. **`python-flint` default `flint.ctx.cap = 10`:** silently truncated `fmpz_series` arithmetic to `O(Q^{10})` until `flint.ctx.cap = 1200` was set globally.
2. **`fmpz_series` exact division by `-2`:** `sig_star / (-2)` raises `ValueError: leading term in denominator is not a unit`; fixed with exact integer coefficient division.
3. **`(-Q; Q)_∞` vs `subst_neg_z((Q; Q)_∞)`:** substituting `Q → −Q` in `(Q; Q)_∞` produces `(-Q; Q²)_∞(Q²; Q²)_∞`, not `(-Q; Q)_∞`; fixed in four places using `qpoch_inf_z(1, 1, prec, sign=+1)`.
4. **Series loop cutoffs in Theorem 206 (c) (`w_N`) and Lemma P210:** `w_N` has lowest power `2N − 1` (not `N²`), and Lemma P210 requires `j + i < prec_eul` (so `i < prec_eul − j` when `j < 0`); fixed both.
5. **`flint.fmpq_series` positional signature:** the 2nd positional argument of `flint.fmpq_series(val, den, prec)` is the denominator, not `prec`; fixed by wrapping `fmpq_series(val, prec)` to pass `prec=prec`.
6. **Negative shifts losing top coefficients:** `eval_rule_second_family` (`F₄` shifts by `−c − 1`), `row_sum_pair`, and `V_sol[j]` (`j > 0` shifts by `−j`) lost top terms until built at guarded working precision (`prec + 20`).
7. **`fmpq_series` inversion:** `s ** (−1)` raises `OverflowError` in `python-flint`; fixed to `fmpq_series([1], prec) / s`.
8. **Dict-literal collision `{2: 1, e + 2: 1}` at `e = 0`:** collapsed `Q² + Q²` to `Q²` (the exact same slip noted in `v202`'s check); fixed using explicit series sums.
9. **Negative `s`-exponents in `eval_Lambda` / `eval_at_xQ`:** fixed by shifting uniformly by `OFF_S = 24`.
10. **`flint.arb.bessel_k(0)` at intermediate argument `x ≈ 30`:** at `dps = 35`, Arb's convergent series just below its asymptotic crossover loses ~26 digits (`rad ~ 3 · 10^{-8}`); fixed by setting Arb working precision to `dps = 65` with `2πv Q_cut = 76`, giving certified ball error `≤ 1.9 · 10^{-30}` everywhere in ~11 seconds.
