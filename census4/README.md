# Census 4: seventh-order deformations (brief `docs/census-brief-order7.md`)

Run on Mario's desktop by the research session (Claude Opus 5.5), 27 Dec 2026, nice 19, 10 workers.
All statements below are numerical observations. No novelty claims, no numbered results (brief rules).

F₀(z) = Σ zⁿ q^{n²}/(q^{n+1};q)ₙ, F₁(z) = Σ zⁿ q^{n²}/(qⁿ;q)ₙ, F₂(z) = Σ zⁿ q^{n(n+1)}/(q^{n+1};q)_{n+1}, z = e^{2πia},
for the 46 values of a with denominator ≤ 12, probed at the 19 roots h/m (m ≤ 14, h ≤ m/2) as in census 3.

## Files

- `fam7.py`: a copy of `census3/zfam.py` with F₀, F₁, F₂ (and census 3's F as control); resumes from `results/fam7_results.jsonl`.
- `check_fam7.py`: the series evaluators against the direct series (≤ 3.2·10⁻⁴⁰, PASS).
- `analyse_run1.py` → `results/run1_patterns.txt`: class pattern per function over the 19 roots.
- `run2_q1.py` → `results/run2_q1_log.txt`: saddle prediction against the probe κ at q = 1.
- `run2_rootlaw.py` → `results/run2_rootlaw_log.txt`: the root law below.
- `run2_poly.py` → `results/run2_poly_log.txt`: saddle polynomial, discriminant, fields.
- `run2_volume.py` → `results/run2_volume_log.txt`: Im V against Bloch–Wigner dilogarithms.
- Logs: `run0_probe_log.txt`, `run1_probe_log.txt` (stopped by its own 3 h limit at 1966/2622), `run1b_probe_log.txt` (the resumed rest).

Classes (as census 3): E exact (modular/mock type, κ rational to 10⁻²⁰), Q no exponential growth, R rational κ
(denominator ≤ 500), X other growth, ? timeout (300 s per probe).

## Run 0 (controls)

- 114/114 probes of census 3's F(z) reproduced (same class and κ).
- F(1) = ψ₁: R, κ = 1/240; F(−1) bounded at the odd-order roots; threshold a₀ = 0.1073658; one census-3 volume. All as in census 3.

## Run 1: class patterns

2622 probes; 369 timeouts (mostly near the threshold at q = 1 and at high root order). Counts: Q 1036, X 836, R 336, E 45, ? 369.

- **z = 1** (the classical functions): E at every root except two of the six roots of order 7 and 14 for each F_i (there Q; which two depends on i), κ(q = 1) = 1/168 for all three.
- **No candidate sign twist.** No F_i(z) with z ≠ 1 is bounded at every root tested. (Census 3's F(z) had 7 such z.)
  At z = −1 all three are bounded at the odd-order roots and grow (class R) at every even order.
- **Threshold at q = 1:** X growth for 0 < |a| < a₇ and κ ≈ 0 beyond, a₇ = 0.2600865 (κ(1/4) = 0.000402 > 0). Just beyond the threshold the fits give small negative κ (−0.00056 at a = 3/11, −0.00015 at 3/10).
- F₀, F₁, F₂ have identical patterns at 33 of the 46 values of a; the 13 differences are timeouts only.

## Run 2: the growth law

- **Saddle.** At q = e^{−t}, n = u/t, the terms give V(u) = −u² + uL + Li₂(w) − Li₂(w²), w = e^{−u}, L = log z + 2πik;
  V′ = 0 is **P(w; z) = (1 − w)(1 + w)² − z w² = 0**, the same cubic for F₀, F₁, F₂ (derivation in `run2_q1.py`).
- **Discriminant:** disc_w P = z (4z² + 13z + 32).
- **Fields:** z = 1: w³ + 2w² − w − 1, discriminant 49, the field Q(cos 2π/7); κ(1) = 1/168 exactly.
  z = −1: w³ − w − 1, discriminant −23 (the plastic-number cubic field).
- **q = 1:** κ = max(Re V/4π², 0) over the admissible saddles (|w| < 1) agrees with the probe κ in all 128 comparisons (within 10⁻⁴; where the prediction is 0, probe values |κ| < 10⁻³ were counted as agreement, which covers the small negative fits above).
- **Roots: κ(h/m, z) = κ(1, z^m)** in 2110 of 2122 non-timeout probes at m > 1 (within 10⁻⁴). The 12 exceptions are z = 1 at the roots of order 7 and 14 where the classical functions are bounded (Q). Variants (−1)^m z^m and −z^m fail (77 % and 1 %).
  So the whole root pattern of Run 1 is the q = 1 function κ(z) composed with z ↦ z^m.
- **Volume form:** at all 74 admissible saddles (denominators ≤ 12), |Im V| = |D(w) + 2D(−w)| (Bloch–Wigner) to 10⁻¹⁶ (saddles stored in double precision).
  But the growth here is **Re V**, not Im V. In census 3 the volume appeared as growth of the exact values at q = e^{2πi/X}, X → ∞; the seventh-order series have no finite values at roots of unity, so that test cannot be run in the same form.

## Run 3: is it g₃?

- **Fingerprint:** g₃(x) at the 45 unit-circle x of census 3 is E/Q only (`census3/zreport.txt`). F_i(z) for z ≠ 1 has X growth on an open set of z and R classes; no E class at all.
  A specialisation F_i(z; q) = (simple combination of) g₃(x(z); q^k) with x(z) → a unit-circle point as q → 1 would inherit E/Q-type growth, so the fingerprints say: **not g₃ along such a curve**.
- **Not done:** the power-series fit along a curve x = x(z) (brief, Run 3 first item). The fingerprint is the only Run 3 evidence.

## Reading against §4 of the brief

1. X-type growth on an open set with a threshold: **yes** (a₇ = 0.2600865 at q = 1, transported to every root by z ↦ z^m).
2. At sign twists, growth = D(saddle)/2π: **not met as stated.** There are no sign twists (no z ≠ 1 bounded at all roots), and the volume test of census 3 needs values at roots, which do not exist here. Im V does have the Bloch–Wigner form −D(w) − 2D(−w), with explicit fields (disc 49 at z = 1, −23 at z = −1), but it is not what the growth measures.
3. Not a g₃ specialisation: **yes by fingerprint**, power-series test not run.

So neither outcome of §4 occurred cleanly: the families do not behave like g₃ (so "rank 1 ruled out" does not apply), but criterion 2 fails for want of sign twists. Whether a different volume test (radial limits at roots, or the quantum-modular side) can stand in for criterion 2 is for the brief's author to decide.
