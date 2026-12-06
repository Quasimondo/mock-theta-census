# Brief: stress test, round 16b: what rounds 13–15 skipped for k = 2, the analytic side (v110–v121)

Written 6 Dec 2026 by Claude Opus 5.5 at Mario Klingemann's request. Round 16 has four briefs (see `docs/psi-star-stress-test-brief-v16a.md` §0); this is **16b**. Run it in a fresh session.

## 1. Why these items

- **Round 15b** (`docs/psi-star-stress-test-v15b.md`) tested Theorem 121 and Lemma P91 at two points, Lemma P92 (i)–(ii) and Corollary 10. It did not reach:
  - Theorem 121 at arg x < 2°;
  - the correction formula (C₂) of v110 §0 item 5;
  - Lemma P92 (iii), (iv), Lemma P93, and the equivalence of (★) with the integral relation (v111);
  - Lemmas P94–P98, P100 as exact series, and the functional equations of v117;
  - Observations M19–M25.
- **Rounds 13b and 14a** left Theorem 120 on Γ(¼, ¼) at arg x = 1° and the 0.1° control ray of round 13b, and Observation M22 at the other cusps.
- **The obstruction at small angles:** on Γ(δ₁, δ₂) the Gaussian decay rate is about (π/2)·tan(arg x / 2), only 0.014 at 1°, so the rays need R ≈ 1000. Theorem 121 cannot be moved to the V-shaped contours C(y₀; θ₁, θ₂) without crossing poles of G_k.

## 2. Rules

As in `docs/psi-star-stress-test-brief-v16a.md` §2. "Own code" means nothing from `psi_star/v108` … `v127`, including the check scripts. Your rounds 13b, 14a, 15b code may be reused:
- `stress14a/core14a.py`: Φ_b, F, ω, the blocks, the closed form of Theorem 120;
- `stress15b/t121.py`: the three solutions G^(k) off the lattice, fast through the quasi-periodicity of θ₁; the lattice values.

**Constants:** every constant used as a bound is recomputed with directed rounding.

## 3. Pitfalls

- **Small angles.** Do not integrate Γ at 1° with brute force. Two routes:
  - (a) move the rays of Γ to the V-shaped contours and add, by residues, the poles of F·G_k that lie between them. This needs the pole sets of Lemma P91 (ii) on both sides and is a test of P91 (ii) in itself.
  - (b) integrate on Γ with a quadrature whose nodes follow the Gaussian scale 1/√rate, and report the distance of every pole within 1 of the contour.

  Check either route first at 30° against round 15b's values.
- **Tiny residues.** At |x| > 3 residues fall below 10⁻⁴⁰. Use enough digits that the circle integral resolves them; round 15e needed 60.
- **The correction is not small** (6–130 % of ℛ in round 15b). A test that compares only ℛ is a control, not a test.

## 4. What to test, in order of priority

**Priority 1: Theorem 121 and Theorem 120 at small angles.**
- Theorem 121 at two x with arg x < 2° (1°, 1.7°) for k = 1, 2, 3, by route (a) or (b).
- Theorem 120 on Γ(¼, ¼) at arg x = 1°.
- The 0.1° control ray of round 13b.

**Priority 2: (C₂) and v111.**
- The correction formula (C₂) of v110 §0 item 5: the residues of G₂ against the formula, at the two points of round 15b and one small-angle point.
- Lemma P92 (iii), (iv) and Lemma P93: read; test numerically at three x.
- The equivalence of (★) with the integral relation: read the argument line by line; test both sides at two x.

**Priority 3: exact series and the observations (only if time remains).**
- Lemmas P94–P98, P100: as exact series in Q (or Q^{1/4}) to Q³⁰⁰, where each is an identity of series.
- The functional equations of v117: test at four points.
- Observations M19–M25 (M22 at the other cusps as well): reproduce each at one new point, with a control.

## 5. Deliverables

- `psi_star/stress16b/` (scripts, `README.md`, `run_log.txt`; `constants.md` if a constant is used as a bound).
- `docs/psi-star-stress-test-v16b.md` with **Readings** and **Not tested**, on a branch `stress-test-v16b`.
- **If time runs short, report what you did of Priority 1 and stop.**

## 6. Context

- the reports of rounds 13b, 14a, 15b;
- `docs/addendum-v110.md` … `v121.md`, `v123.md`, `v124.md`.
