# Stress test, round 24d: the z-family paper, Part I (`papers/zfamily-1-exact-formula/main.tex`)

24 Dec 2026. **Tester: Claude Opus 5.5.**
- Brief: `docs/psi-star-stress-test-brief-v24d.md`.
- Scripts: `psi_star/stress24d/` (README there).
- Output: `psi_star/stress24d/run_log.txt`.
- Branch: `stress-test-v24d`.
- `main.tex` was not edited. Line numbers refer to `main.tex` at the branch point (main, 24 Dec).

**Own code.** Nothing was imported or copied from `anc/`, `review/`, `psi_star/v12` … `v27` or `v248` … `v270`. Reused: Faddeev's function from my round-23a `phib.py` (integral formula, double precision). I read `review/review-opus.md` only after all tests below had run.

**How the integrals were computed.** In the paper's variable w = 2πby:
- I(a′/b) is integrated on the straight line through the critical point (w₀ for a′ = a − 1, w₁ for a′ = a), in the steepest-descent direction. A check confirms that no zero of Φ_b, at w = −iπ(1 + x) − 2πi(xk + n), lies between this line and L.
- J(a/b) is integrated on L = e^{−iδ}ℝ.
- Trapezoid rule, step ≤ x/6. **Pitfall found:** a step of 0.02 is accurate for X ≤ 30 but gives J wrong by up to 50 % at X ≥ 200, because the kernel 1/(1 + e^{w/x}) and Φ_b vary on the scale x.
- Every number at real x = 1/X is cross-checked against Theorem 2.4. Where the three computed terms do not reproduce the finite sum to 10⁻⁶, the number is not reported. This happens only at a = 0.01, X ≥ 100 and a = 0.05, X = 200: there w₀ is within |t| of the edge Im w = π, and my line loses everything in double precision.

## Summary

### Priority 1: every statement holds at its edges

- **Theorem 2.4.** The finite sum equals iPe^{−πia}[J(a/b) − I((a−1)/b) + z^X·I(a/b)] at real b = X^{−1/2}, to relative error ≤ 2.2·10⁻¹² for every even X from 2 to 30 at a = 0.01, 0.13, 0.5, 0.77, 0.99 (75 cases). J does not depend on δ (π/4 against π/6: 10⁻¹⁵).
- **Theorem 2.5, term by term, X = 2 … 200, a = 0.01 … 0.99:**
  - **X|ρ₁|:** 1.59, 1.45, 1.19 at a = ½, 0.3, 0.75 as X → ∞ (text 1.6, 1.45, 1.19). At small X it is 1.1 – 3.8. The C(a) needed over the computed X is:

    | a | 0.01 | 0.05 | 0.13 | 0.3 | 0.5 | 0.75 | 0.95 | 0.99 |
    |---|---|---|---|---|---|---|---|---|
    | C(a) needed | ≥ 49 | 13.3 | 5.6 | 3.15 | 1.77 | 1.19 | 1.15 | 1.15 |

  - At a = 0.01, X|ρ₁| still grows linearly up to X = 50 (it is preasymptotic until |t| ≪ (π − Im w₀)², that is X ≫ 10³).
  - **C(a) blows up only as a → 0. As a → 1 it stays at 1.15.**
  - **X·ρ₂:** −0.2 … +0.21, small at both ends (−0.005 at a = 0.01, +0.011 at a = 0.99).
  - **|E_J|/(1/(2√2 sin πa))** ≤ 0.965 at every computed point.
- **Corollary 10.5** holds at every computed point, X = 2, 4, 6, 8 included, with the actual |ρ₁| and |ρ₂| in place of C(a)/X and C′(a)/X.
- **The limit (1/X)log|F| → Vol/2π** holds, but slowly: at X = 200 the value is 0.172 against 0.1615 at a = ½. The log X/X term is still visible.
- **Theorem 2.3 at real x in (0, 2/3],** including x = 2/3, the largest real x in the range:
  - (i): (ratio − 1)/|t| = 0.017 … 0.088, stable in x.
  - (ii): (ratio − 1)/|t| = 0.016 … 0.34 at a ≥ 0.3. At a = 0.05 it rises to 1.97 at x = 0.05 before falling (0.035 at x = 0.005): preasymptotic.
- **Theorem 2.3 at complex x,** arg x = π/6 and π/3, with |x| from the edge Re(1/x) = 3/2 down to 0.02:
  - (i) holds with (ratio − 1)/|t| = 0.03 … 0.09.
  - **(ii) holds just as well at arg x = π/3 for a = 0.3, 0.5, 0.8** ((ratio − 1)/|t| = 0.02 … 0.18). The paper proves it only for arg x ≤ ε(a) with ε(a) ≤ φ₁, which (8.1) makes about 0.6° – 2°.
  - So the sector of (ii) is, numerically, the whole range at these a. The proof's ε(a) is far from sharp, as Remark 8.2 says.
- **Proposition 9.1.** |PJ(a/b)|·2√2 sin πa ≤ 1 at all 165 points (a from 0.001 to 0.999, x from 0.005 to 2/3).
  - The largest value is 0.9653, at a = 0.3, x = 0.07. The text has 0.966, at sixteen pairs.
  - As x → 0 at a = ½ it tends to 0.9428.
  - My first run gave 0.984 and even 1.78. That was the step-size artefact above, not a counterexample.

### Priority 2

- **Remark 10.6.** |F(−1; e^{2πi/X})| / ((2/X)⟨4₁⟩_{X/2}) = 0.8273, 0.9760, 0.9907, 0.9977, 0.9991, 0.99955 at X = 10, 40, 100, 400, 1000, 2000 (text: 0.99943 at X = 1600, which lies between my values). The Andersen–Hansen quotient ⟨4₁⟩_N/(3^{−1/4}N^{3/2}e^{N·Vol(4₁)/2π}) → 1 (1.00056 at N = 1000).
- **Remark 10.7.**
  - X|ρ₁| and X|ρ₂| are confirmed.
  - **"X times it being between 0.25 and 0.53":** the limits are 0.255 (a = 0.3), 0.368 (0.75) and 0.557 (½). 0.53 is the value at X = 50 (0.534); at X = 400 it is 0.557. See proposed change 1.
- **Section 5 constants:**
  - Lemma 5.2 (i): C₁ ≥ 0.347 … 0.357, at w = −iπ, the corner of the region.
  - Lemma 5.2 (ii): sup |Λ + Li₂/t|/|t| = 0.085 (ε₁ = 0.5) and 0.049 (ε₁ = 1), bounded in x.
  - Lemma 5.3 (i): C ≥ √2 at every x.
  - (8.1): on 𝖢₂′ the true minimum of Im V is 0 (at iπ), against the bound −(3/2)π² tan φ₁ = −0.15 … −0.50.
- **Section 12.**
  - "0.966" holds: I find 0.9653.
  - "0.99943 at X = 1600" is consistent with my values.
  - "At x = 1/64 the deviations are between 0.003 and 0.009": mine are 0.004 … 0.009.
- **Lean names in Section 12:** all 22 declarations exist in `lean/MockTheta/` under the files named, with no `sorry` and no `axiom` in those files (`grep`).

### Priority 3: readings

Sections 5–10 were read line by line; no gap that affects a statement. Three textual points follow below (proposed changes 2–4).

## Table

| # | item | test | label |
|---|---|---|---|
| 1 | Thm 2.4 | X = 2 … 30 even × 5 a | **holds** (≤ 2.2·10⁻¹²) |
| 2 | Thm 2.5: ρ₁, E_J, E_dec separately | X = 2 … 200 × 8 a, each checked through Thm 2.4 | **holds**; C(a) grows as a → 0 only |
| 3 | Cor 10.5 | same grid, X = 2 … 8 included | **holds** |
| 4 | Thm 2.3 (i), (ii), real x ∈ (0, 2/3] | 5 a × 8 x | **holds** |
| 5 | Thm 2.3 (i), (ii), arg x = π/6, π/3 | 3 a × 5 \|x\| up to the edge | **holds**; (ii) also far outside the proved ε(a) |
| 6 | Prop 9.1 | 11 a × 15 x | **holds** (max 0.9653) |
| 7 | Remark 10.6 | X ≤ 2000 | **holds** |
| 8 | Remark 10.7 | X ≤ 400 | **holds, different constant**: 0.557 in place of 0.53 |
| 9 | Lemma 5.2, 5.3, (8.1) | grids | **holds** (constants above) |
| 10 | Section 12 numbers, Lean names | as above | **holds** |
| R1 | Sections 5–10 | reading | **holds** (three text points) |

## Details

**Theorem 2.5 at a = ½,** X = 2, 4, 6, 8, 10, 16, 24, 32, 50, 100, 200:

| quantity | values |
|---|---|
| X\|ρ₁\| | 1.31 1.54 1.69 1.75 1.77 1.73 1.67 1.64 1.62 1.60 1.59 |
| \|E_J\|/bound | 0.80 0.88 0.91 0.92 0.93 0.94 0.94 0.94 0.94 0.94 0.94 |
| Xρ₂ | −0.09 … −0.20 |
| \|F/Π − 1\| | 0.98 0.49 0.25 0.18 0.18 0.11 0.072 0.051 0.032 0.016 0.0080 |
| Cor 10.5 right side | 1.5 0.84 0.53 0.36 0.26 0.13 0.073 0.052 0.032 0.016 0.0080 |

At large X the corollary is nearly an equality, because ρ₁ dominates. At X = 2 the left side 0.98 sits under the right side 1.5. The other a are in the log.

**Theorem 2.3 at complex x** (a = 0.5, arg x = π/3):

| \|x\| | 0.333 (edge) | 0.167 | 0.1 | 0.05 | 0.02 |
|---|---|---|---|---|---|
| (i) | 0.061 | 0.071 | 0.077 | 0.083 | 0.087 |
| (ii) | 0.072 | 0.084 | 0.090 | 0.092 | 0.091 |

Turning the line by ±10° changes the integral by ≤ 2·10⁻¹⁵.

## Readings

- **Lemma 5.1 (Faddeev).**
  - (i): the periodicity argument, and the value R = 1 from y → −∞.
  - (iii): conjugation symmetry of the integrand.
  - The Fourier integral (5.2): its derivative check by the principal value and the half-residue.
  - Holds.
- **Lemma 5.2.**
  - (i): the distance from the line Im σ = ½ to the poles in/x of r₁ is ≥ π/3; |r₁(u)| ≤ C min(|u|, 1/|u|).
  - (ii): r₂ = O(u³) on the rays.
  - (iii): the inversion relation.
  - Holds. Leans on the two integrals (5.6), proved by residues.
- **Lemma 5.3.** The functional equations, and the factor bounds |p^{2j+1}e^{w/x}| ≤ |e^{(w−iπ)/x}|. Holds.
- **Lemma 5.4.** Turning L between admissible directions. Holds.
- **Lemma 6.1:** the argument bookkeeping. **Lemma 6.2 (Laplace):** Re κ ≥ ςc/A from (L1); |g| ≤ M on |s| ≤ A^{1/3}; the error is O(A^{3/2}) against a main term of size A^{1/2}. Holds. It leans only on (L1) and (L2), which the applications check.
- **Lemma 7.1:**
  - (ii): the quartic g(λ); the local maximum is ≤ ½(1 − (2√2/3) + ¼) = 0.154 < 0.16 (rechecked).
  - (iii) holds.
  - The proof of Theorem 2.3 (i) with the closing segments holds.
- **Lemma 8.1 and Section 8.**
  - The heights on the five pieces hold.
  - In the sector proof the chain Im V ≥ −|r|(η* − η)₊ − |r|(2π − η)/2 ≥ −(3/2)π² tan φ₁ holds, with |r| ≤ π tan φ₁, (η* − η)₊ ≤ π and (2π − η)/2 ≤ π/2.
  - ∂Im Li₂/∂log ϱ ∈ [0, (π − θ)/2] holds.
- **Proposition 9.1.** The modulus bound on ℝ holds. In the contour turn, 2^{bR sin θ} ≤ e^{πa(R/b)cos θ} follows from b² tan δ ≤ πa because log 2 < 1. Holds.
- **Lemmas 10.1, 10.2.**
  - |B_m − (1 − c^X)| ≤ X²3^{X−1}δ (mean value).
  - (2k)!/(k!(4k)^k) ≤ (e/√π)e^{−k} (Stirling, both directions).
  - The bracket 1/3 − e^{−2/3+δ}/(2 − δ) = 0.0727 at δ = 0.01.
  - Hold.
- **Lemma 10.3:** holds, with the point of proposed change 3.
- **Lemma 10.4:** Re((1 + W)/(1 + 2W)) > 0 by |W + 3/4| > 1/4; the arguments add to 2π. Holds.
- **Exposition.**
  - The introduction's summary matches Theorems 2.1–2.6.
  - "In the range" is defined in Section 5 (line 472), but Theorem 2.3 (line 168) and Section 2 use the range implicitly. Proposed change 4.
  - I found no symbol used before its definition.
  - The literature inputs are marked (FKV, AK, GK2, Olver, Zagier, Andersen–Hansen).

## Proposed changes to the text

1. **Line 938 (Remark 10.7).** "X times it being between 0.25 and 0.53 at these a" → "X times it tends to 0.26, 0.56 and 0.37 at a = 0.3, ½, 0.75 (0.53 at X = 50)".
2. **Line 938 (Remark 10.7, the sentence on C(a), C′(a)).** The text says the constants are not controlled as a → 0 or a → 1, "where the critical points approach the edge of the strip". As a → 0 it is w₀ (growing integral) that approaches Im w = π, and C(a) for ρ₁ does grow: X|ρ₁| reaches 13 at a = 0.05 and is ≥ 49 at a = 0.01. As a → 1 it is w₁ (decaying integral) that approaches Im w = −π, but there the horizontal-line contour keeps the constant small: X|ρ₂| = 0.011 at a = 0.99, and X|ρ₁| = 1.15. Suggested clause: "numerically only C(a) as a → 0 is large".
3. **Line 851/853 (Lemma 10.3).** "δ′ ≥ δ/2" needs β ≤ δ/2, that is arg x ≤ δ. The proof restricts to arg x ≤ π/6, which is enough only for δ = π/6, the δ used in the proof of Theorem 2.4. Either restrict the lemma to δ = π/6, or write "φ = arg x ≤ δ" in line 851. (As x → x₀ this costs nothing.) A nit in the same paragraph: the moduli of the zeros are ≥ |c_b| ≥ cos β, not ≥ 1, when b is not real; "at least ½" would do.
4. **Line 168 (Theorem 2.3).** "As x → 0 with 0 ≤ arg x ≤ π/3": the reader meets "in the range" only in Section 5. One clause, "(then x is in the range of Section 5)", would tie the statement to the lemmas that prove it.
5. **Optional, line 758 (Remark 8.2).** One sentence: "Numerically (ii) holds in the whole range at a = 0.3, 0.5, 0.8 (stress test 24d)." This would tell the reader that ε(a) is an artefact of the proof.

## Comparison with the second instance's review (read after the tests)

- **Point 3 (Remark 10.7).** We agree: X·|I/pred − 1| = 0.53, 0.25, 0.37 there; mine 0.534 at X = 50, tending to 0.557, 0.255, 0.368. My change 1 adds only the limit.
- **Point 5 (Lemma 5.2 (i), distance π/3).** Agree. My C₁ ≈ 0.35 is attained at the corner w = −iπ.
- **Point 7 (N ≤ 2 on 𝖢₂′).** The text now says N ≤ 1 (in the "Bounds" paragraph of the sector proof, lines 750–753). Agree.
- **Point 10 (constants for small X).** The text now has the sentence (line 907). My data give the needed C(a) for X ≥ 2 (table above).
- **Point 11 (Lemma 10.3).** The review checked the pointwise convergence. It did not mention the condition φ ≤ δ behind δ′ ≥ δ/2 (my change 3), nor the nit on |c_b|.
- **Not in the review:**
  - the asymmetry a → 0 / a → 1 (change 2);
  - Theorem 2.3 (ii) at arg x = π/3 (change 5);
  - the step-size pitfall at large X (relevant for anyone recomputing Proposition 9.1 at small x).
- **No disagreement** on any statement.

## Not tested

- **Theorem 2.3 at complex x for a near 0 and 1,** and in general beyond a = 0.3, 0.5, 0.8. **Theorem 2.5 at a = 0.01, X ≥ 100 and a = 0.05, X = 200**: the double-precision line through w₀ fails. The paper's five-piece contour 𝖢, or more digits, would be needed.
- **The concordance:** no spot-check of the ten entries against the addenda.
- **Section 11 (Theorem 2.6) was not read line by line.** Only Remarks 11.x and the Lean names were checked. Theorems 2.1, 2.2 and 2.6 themselves were not recomputed.
- **Lemma 5.2 (ii)'s O(|x|³) and the C·2^N of Lemma 5.3 for N ≥ 2** separately.
