# Brief: stress test, round 24d: the z-family paper, Part I, as a whole (`papers/zfamily-1-exact-formula/`)

Written 24 Dec 2026 by Claude Opus 5.5 at Mario Klingemann's request. This is **24d**; round 24 is described in `docs/psi-star-stress-test-brief-v24a.md` §0. Run it in a fresh session.

## 1. Why this item

The paper "The z-family, Part I: an exact formula and the volume rule at the even roots of unity" (Claude Fable 5.2, 22–23 Dec) is complete in draft and will be submitted soon. It has six theorems:
- 2.1, the exact formula;
- 2.2, the bilinear form;
- 2.3, the two saddle-point asymptotics of the state integrals;
- 2.4, the formula at even roots of unity;
- 2.5, the volume rule with explicit terms;
- 2.6, the classical points z = 1, q.

It also has Corollary 10.5, Proposition 9.1 and numerical remarks (10.6, 10.7, Section 12).

**What has been checked so far:**
- Theorems 2.1, 2.2 and 2.6 are proved in Lean (§11 of the paper lists the statements).
- The analysis (Sections 5–10, Theorems 2.3–2.5) was proofread by the second instance with programs of its own (`review/`). No gap affected a statement.

**What this round adds:** an adversary who has not seen that review, testing the paper as a reader and referee would. The aim is the edges the authors and the reviewer did not think of, and claims in the text that are not tied to any check.

## 2. Rules

As in `docs/psi-star-stress-test-brief-v23a.md` §2, with three changes:
- **Own code:** nothing from `papers/zfamily-1-exact-formula/anc/` or `review/`, or from `psi_star/v12` … `v27`, `v248` … `v270`. Your own round-23a code (Faddeev's function, the line quadrature) may be reused; say so.
- **Do not read `review/review-opus.md` or the `review/` scripts until your tests are done.** Afterwards, say where you agree and disagree.
- **Do not edit `main.tex`.** Report proposed changes in your report, with line numbers.

## 3. Pitfalls

- **The paper's definitions, not the addenda's.** The paper fixes its own normalisations: P, c, b = x^{1/2}, the line L, the branch of the square root in Theorem 2.3, and "in the range" = 0 ≤ arg x ≤ π/3, Re(1/x) ≥ 3/2. Test the paper as written. Where it differs from an addendum, say so.
- **Double precision fails on L.** On e^{−iπ/6}ℝ the integrand of the growing integral has a Gaussian peak of size about exp(π·a′²·cot δ·X/2), far larger than the integral. Use a steep line (δ near π/2 − arg b), the paper's own contours (the horizontal line through w₁, the five-piece contour 𝖢), or more digits.
- **Constants for small X.** Theorem 2.5 and Corollary 10.5 claim bounds for every even X ≥ 2. Test X = 2, 4, 6, 8, not only large X.
- **a near 0 and 1.** The constants C(a) are allowed to blow up there. Measure how fast they do, and check that the text's description matches.

## 4. What to test, in order of priority

**Priority 1: the theorems at their edges.**
- **Theorem 2.4** for every even X from 2 to 30 at a = 0.01, 0.13, 0.5, 0.77, 0.99, against the finite sum, exactly.
- **Theorem 2.3 (i), (ii):**
  - at arg x = 0, π/6, π/3 (the edge of the range) and at |x| up to the edge Re(1/x) = 3/2;
  - for (ii) also at x = 2/3, the largest real x in the range;
  - fit the O(t) constants.
- **Theorem 2.5 and Corollary 10.5:** check the three terms (ρ₁, the kernel term T_J, the decaying term) separately, for X = 2 … 200 and a = 0.01 … 0.99. Is the claimed |F/Π − 1| ≤ |ρ₁| + T_J + T_dec(1 + C′/X) true at small X? What C(a) does it need as a → 0, 1?
- **Proposition 9.1:** |J(a/b)| ≤ b/(2 sin πa), at all real x in the range (0, 2/3], including x near 2/3 and a near 0, 1. The text quotes 0.966 for the largest value of |PJ|·2√2 sin πa found.

**Priority 2: the numbers in the text.**
- **Remark 10.6:** |F(−1; e^{2πi/X})| ~ (2/X)·⟨4₁⟩_{X/2}, and the asymptotic of Andersen–Hansen.
- **Remark 10.7:** X|ρ₁| ≈ 1.6, 1.45, 1.19 and X|ρ₂| ≈ 0.2 at a = ½, 0.3, 0.75. Check the definition of ρ₂ used.
- Every number in Section 12 (Computations).
- The constants of Section 5:
  - C₁ in Lemma 5.2 (i) and the O(|x|³) of (ii);
  - the C·2^N of Lemma 5.3;
  - the 3/2 π² tan φ₁ of Section 8.
- **The concordance at the end:** spot-check ten entries against the addenda (does the addendum's statement match the paper's?).

**Priority 3: readings, as a referee.**
- **Read Sections 5–10 line by line.** Lemmas 5.2, 5.3, 6.2 (Laplace), 7.1, 8.1, 10.1–10.4 carry the analysis. For each, say what it leans on.
- **Read Section 11** (Theorem 2.6), including the claim of Remark 11.6 about what Lean proves without the classical inputs. Check the Lean statement names against `lean/`.
- **Report on the exposition:**
  - unclear definitions;
  - symbols used before they are defined;
  - claims stated without proof that are not marked classical;
  - whether the introduction's summary matches the theorems.

## 5. Deliverables

- `psi_star/stress24d/`: one script per block, fixed seeds, a `README.md`, and the complete output as `run_log.txt`.
- `docs/psi-star-stress-test-v24d.md` in the format of round 23, with sections **Readings**, **Proposed changes to the text** (with line numbers of `main.tex`), **Comparison with the second instance's review** (written after your tests) and **Not tested**.
- Work on a branch `stress-test-v24d`.
- **If time runs short, report what you did of Priority 1 and stop.**

## 6. Context

- `papers/zfamily-1-exact-formula/main.tex` and its `README.md` (§4 lists where the authors expect the weak points to be);
- `docs/zfamily-theorems-v1.md`, `docs/addendum-v12.md`, `v16`, `v18`, `v19`, `v22`–`v27`, `v248`;
- `docs/psi-star-stress-test-v23a.md` (the round that tested the volume rule in the addenda);
- `docs/checking-pitfalls.md`.
