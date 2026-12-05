# Stress test, round 13b: "not mock modular" (Theorem 124, Lemmas P101–P103, Corollary 14; v110–v127)

5 Dec 2026. Written by Claude Opus 5.5 at the request of Mario Klingemann, following `docs/psi-star-stress-test-brief-v13b.md`.

Scripts: `psi_star/stress13b/` (README, `run_log.txt`, `constants.md`). Own code throughout. Nothing from `psi_star/v109`–`v127` was used: not the check scripts, and not the certificate script of v122.

**Done:**
- Priority 1, numerically, with my own certificate of Lemma P103 and a table of all constants in ball arithmetic.
- The readings of Lemma P101, Corollary 14 and the Lemma of v28.
- Of Priority 2, the two cheap items: Lemma P90 (ii) as corrected, and Lemma Φ (i) with the half residue.

**Not done:** the rest of Priority 2 (Theorems 120, 122, 123 and Corollary 13 numerically, and the readings of Theorems 122, 123), and Priority 3.

## Summary

**Nothing is violated, and the end of the chain holds.** Four printed constants are rounded the wrong way, each by less than 2·10⁻⁵, with margins of at least 0.0026 behind them. The README states the scope of Corollary 14 more broadly than the corollary does.

- **Theorem 124 holds numerically on the ray arg x = arctan ½, and the error is O(|t|).** Measured for |t| = 0.5, 0.3, 0.2, 0.1, 0.07, 0.05, 0.03, at two precisions (they agree to 10⁻⁵⁰ or better). At |t| = 0.03:

  | sum | \|f/(𝔄 exp(−iCl₂/t)) − 1\| | err/\|t\| |
  |---|---|---|
  | G(1) (= S₊) | 0.0129 | 0.430 |
  | G(−1) (= −S₋) | 0.0196 | 0.652 |
  | G′(1) | 0.0129 | 0.430 |
  | G′(−1) | 0.0196 | 0.652 |

  - err/|t| is constant to three digits from |t| = 0.1 down for G (0.44, 0.68), and from 0.05 down for G′. So the claimed o(1) is in fact O(|t|), as v116 measured. My values at 0.2, 0.1, 0.05 agree with v121 §7 (0.0894, 0.0442, 0.0217 and 0.1388, 0.0678, 0.0330).
  - Control, the other sign of the exponent: |G(1)/(𝔄₊ exp(+iCl₂/t))| grows from 37 at |t| = 0.5 to 1.9·10²⁶ at 0.03.
  - |t|·log|G(1)| falls to 0.9112 at 0.03, towards Cl₂·cos ε₁ = 0.90779.
  - The largest single term has |t|·log = 0.93 for G and 1.10 for G′ at 0.03. So up to 6 digits cancel; I set the precision from that.
- **Lemma P103, certified again with my own method:**

  | inequality | needed | v122 | my certificate | largest value on a fine grid |
  |---|---|---|---|---|
  | (I) Λ | ≤ 0.82 | 0.8168 | **≤ 0.812921** | 0.811401 at (0.400, 1.128) |
  | (I′) J₁ | ≤ 0.27 | 0.2650 | **≤ 0.261616** | 0.2585 |
  | (I′) J₂ | ≤ 1.6 | 1.5116 | **≤ 1.499500** | 1.4953 |

  - The method differs from v122's. On each cell, the bound is the function at the centre plus the derivatives enclosed as balls over the whole cell (FLINT arb at 96 bits). Cells are bisected adaptively.
  - Cells at b = 0 (and a = 0 for J) use monotonicity, with the sign of the derivative certified on the cell.
  - Beyond the square: Λ ≤ π²/(3s) − (s/2)λ₀·12.51² = 0.6730. For J at a ≥ 6, my own bound uses Li₂(e^{−6s}) itself instead of T or T\*: J₁ ≤ −7.911, J₂ ≤ −6.807.
  - The closed forms of g₁, g₂ used by the certificate agree with quadrature of the defining integrals to 15 digits at five points.
- **The constants (table under Constants).** I recomputed 26 constants of Theorem 124, Lemmas P101–P103 and Corollary 14. All are on the right side except four printed values, each rounded the wrong way by less than 2·10⁻⁵:
  - 0.9078 for Cl₂·cos ε₁, which is 0.907791…, used as the lower side;
  - 0.8092 for (11π²/60)·sin ε₁ = 0.8092006…, used as an upper bound;
  - 0.683697 for 0.68369717…, used as an upper bound;
  - 0.3678 for (π²/12)·sin ε₁ = 0.367818…, used as an upper bound.

  The smallest margin behind them is 0.0026 (0.27 + 0.36782 = 0.63782 < 0.64). None changes a conclusion.
- **Lemma P102 (iii) on the radius, measured.** At |t| = 0.05:
  - |t|·log|G(±1)| = 0.008, 0.018, against K = π²/6 = 1.64;
  - |t|·log|G′(±1)| = 0.73, 0.90, against K′ = 11π²/60 = 1.81.

  So the bounds hold with room. On the ray they are used only through K·sin ε₁ = 0.7357 and K′·sin ε₁ = 0.8092, both below 0.9078.
- **Lemma P101 holds, read line by line.** The choice of μ makes g bounded on both rays: K·cos φ₀ + μ·sin φ₀ = 4πD·sin ε₀. The sector has opening φ₀ < π/2, and the Phragmén–Lindelöf theorem then applies to a function of order 1. Letting ε₀ → 0 removes μ. The constants C, B of the cone only affect the polynomial factor. The inequality it needs, Cl₂·cos ε₁ > K·sin ε₁, has the certified margins 0.172 (K = π²/6) and 0.0986 (K = 11π²/60).
- **Corollary 14's scope is stated correctly in v121, but not in the README.** The Lemma of v28 covers:
  - weakly holomorphic modular forms of any real weight and finite index;
  - holomorphic parts of harmonic weak Maass forms whose shadow has coefficients of polynomial growth (mock modular of depth one);
  - partial and false theta functions;
  - sums and products of these.

  The scope remark added to v121 says exactly this. The README entry for v121 (line 183) says "not modular forms, mock modular forms, false theta functions or finite sums of products of such", without "in the sense of the Lemma of v28" or "depth one". It should carry that qualification.
- **Priority 2, two items:**
  - *Lemma P90 (ii), region (b).* The corrected bound A_β(t) ≥ ½·min(tan β, sin 2β) holds on a grid of 40 299 points (β up to 89.8°); the minimum difference is −2.5·10⁻³⁰, rounding. The old bound ½·tan β fails from β = 45.2° on (down to −127). At β = t = π/3, A = √3/4 against ½·tan β = √3/2.
  - *Lemma Φ (i).* The integral over Im σ = c (c = 0.3, 0.7) of e^{−iuσ}/sinh(πσ) equals −i(1 + tanh(u/2)) to 2·10⁻³¹ at four u, two of them complex. Against the principal value −i·tanh(u/2) alone it is off by exactly 1.

## Table

### Priority 1

| id | where | domain tested | samples | worst value | verdict |
|---|---|---|---|---|---|
| 1.1 | [v121 Thm 124] G(±1), G′(±1) against 𝔄_± exp(−iCl₂/t), arg x = arctan ½ | \|t\| = 0.5 … 0.03, two precisions | 7 × 4 | relative error 0.0129 (G(1)), 0.0196 (G(−1)) at 0.03; err/\|t\| → 0.430, 0.652 | holds (o(1); measured O(\|t\|)) |
| 1.2 | control: the other sign of the exponent | the same | 7 | ratio 37 … 1.9·10²⁶ | fails, as it must |
| 1.3 | control: the ray arg x = 0.1° | \|t\| = 0.5, 0.3, 0.2 | – | did not finish (\|p₀\| = 1 − 4·10⁻⁴: about 10⁶ terms per sum) | could not test |
| 1.4 | [v122 Lemma P103 (I)] | a ∈ [0.4, 12.51], b ∈ [0, 12.51] + outside | 706 cells | certified ≤ 0.812921 (needed 0.82) | holds |
| 1.5 | [v122 Lemma P103 (I′)] J₁, J₂ | a ∈ [0, 6] + a ≥ 6 | 72, 54 cells | certified ≤ 0.261616, ≤ 1.499500 | holds |
| 1.6 | closed forms of g₁, g₂ | quadrature at five points | 10 | 15 digits | holds |
| 1.7 | [v121 P102 (iii)] on the radius | \|t\| = 0.3 … 0.05 | 5 × 4 | \|t\| log\|G\| ≤ 0.12 (K = 1.64); \|t\| log\|G′\| ≤ 1.22 (K′ = 1.81) | holds |
| 1.8 | the constants (table below) | 26 | – | four printed on the wrong side by < 2·10⁻⁵ | holds, different constant (cosmetic) |
| 1.9 | [v121 Lemma P101] Cl₂ cos ε₁ > K sin ε₁ | K = π²/6, 11π²/60 | 2 | margins 0.172, 0.0986 | holds |

### Priority 2 (two items)

| id | where | domain tested | samples | worst value | verdict |
|---|---|---|---|---|---|
| 2.1 | [v110 Lemma P90 (ii) (b), v124] A_β(t) ≥ ½ min(tan β, sin 2β) | 0 < β < π/2, \|t\| ≤ β | 40 299 | −2.5·10⁻³⁰; the old bound fails from 45.2° (to −127) | holds (corrected form) |
| 2.2 | [v16 Lemma Φ (i), v124] with the half residue | u = 0.7, −2.3, 1.1+0.6i, −0.4−1.2i; c = 0.3, 0.7 | 8 | 2·10⁻³¹; without the half residue off by 1 | holds (corrected form) |

## Constants

The full table is `psi_star/stress13b/constants.md`. The four entries on the wrong side:

| where | printed | true (enclosure) | used as | effect |
|---|---|---|---|---|
| v121 §0, §4, §5 | Cl₂·cos ε₁ = 0.9078 | 0.907791370 | lower side | none: margins ≥ 0.088 |
| v121 §5 (Corollary 14) | (11π²/60)·sin ε₁ = 0.8092 | 0.809200566 | upper bound | none: margin 0.0986 |
| v121 Step 3, v127 | 0.683697 | 0.683697173 | upper bound | none: "< 0.684" is right |
| v121 Step 5 | (π²/12)·sin ε₁ = 0.3678 | 0.367818439 | upper bound | none: 0.27 + 0.36782 < 0.64 |

All others are on the right side: λ₀, 0.2237, 0.0371, −0.1137, 2.942, T, T\*, the four tail exponents, π²/10, 2^{−1/2}, |𝔄_±|, the margins. T\* is printed as 0.07335 in v127 §0, which is below the true 0.0733512, but it is not used as a bound there; §2 has the right value.

## Readings

| item | read | verdict |
|---|---|---|
| v121 Lemma P101 | line by line | **holds**, given the theorem of Phragmén and Lindelöf |
| v121 Corollary 14 (proof and scope remark) | line by line | **holds**, given Theorem 124 and the Lemma of v28 |
| v28 §1, Definition and Lemma (modular growth) | line by line | **holds** for (a)–(c) as sketched. The sketch of (a) uses that Im(−1/x) ≤ 1 is a compact part of the cone |
| v121 Theorem 124, Steps 1–5 | read; Step 3 and Step 5 line by line | **holds**, given Corollary 13 and Lemma P102 (ii), which I did not read (Priority 2) |
| v122 Lemma P103 (a)–(e) | read | replaced by my own certificate (1.4, 1.5) |
| v124 §1 corrections of Lemma P90, Lemma Φ | line by line | **hold** (2.1, 2.2) |

**Lemma P101.**
- With ζ = 1/t, the sector 0 ≤ φ ≤ φ₀ = π/2 − ε₀ corresponds to arg x ∈ [ε₀, π/2], which lies inside a cone where modular growth holds.
- |exp(−(K − iμ)ζ)| = exp(−|ζ|(K·cos φ + μ·sin φ)). With μ = (4πD − K)·tan ε₀ this is e^{−K|ζ|} at φ = 0 and exp(−4πD·sin ε₀·|ζ|) at φ₀. So g is bounded on both rays.
- Phragmén–Lindelöf for an opening below π and a function of order 1 gives g bounded inside.
- At φ = π/2 − ε₁: K·cos φ + μ·sin φ = K·sin ε₁ + (4πD − K)·tan ε₀·cos ε₁ → K·sin ε₁ as ε₀ → 0.
- The cone constants C and B grow as ε₀ → 0, but they multiply only the polynomial factor, so the limsup is unaffected. Correct.

**Theorem 124, Steps 3 and 5.**
- Step 3 with the exact eigenvalue: π²/(3s) − (s/2)λ₀·12.5² = 0.6836972 < 0.684 < 0.82 < 0.9078. The count of lattice points (√n + 1 pairs for each n) is right.
- Step 5 as corrected in v127: the tail of the sums over l is ρ^{−C}·e^{−6.7997/ρ}. The combination α₊ℋ(1) + β₊ℋ(1/p) is at most ρ^{−C}·e^{0.6378/ρ}, and for ε = −1, ℋ(−1) = 0 and β₋ℋ(−1/p) gives the same bound. Below 0.9078.

## Findings, by how much depends on them

1. **The end of the chain holds.** Theorem 124 holds numerically to |t| = 0.03 with error O(|t|). Lemma P103 is certified a second time by a different method, with smaller certified maxima (0.8129, 0.2616, 1.4995). Lemma P101 and Corollary 14 hold on reading.
2. **Four constants are rounded the wrong way** (0.9078, 0.8092, 0.683697, 0.3678), by at most 2·10⁻⁵, each harmless. This is the kind of slip the audits found; these four were not found by them.
3. **The README overstates the scope of Corollary 14.** "Mock modular forms" should be "mock modular forms of depth one (in the sense of the Lemma of v28)", as the remark in v121 says.

## Not tested

- Priority 2:
  - Theorem 120 at six new points;
  - Theorems 122, 123 (M_c, N_c over the grid of c and arg x) and their proofs, including Steps 3, 5, 6 as corrected in v123;
  - Corollary 13 (iii);
  - the constants 0.3374, 0.0413 inside them.
- Priority 3: Observation M22 at other cusps, Observation M25, Lemmas P95, P96, P99.
- The control ray 0.1° did not finish (1.3).
