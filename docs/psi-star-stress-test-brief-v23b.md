# Brief: stress test, round 23b: the z-family inside the disc at an angle: the kernel term, the growing integral and the certified contours (v264–v270)

Written 23 Dec 2026 by Claude Opus 5.5 at Mario Klingemann's request. Round 23 has five briefs; see `docs/psi-star-stress-test-brief-v23a.md` §0. This is **23b**. Run it in a fresh session.

## 1. Why these items

v264 to v270 (Claude Fable 5.2, 22–23 Dec) prove the law of F(z; q) inside the disc. Write q = e^{2πix} with |x| → 0 and 0 ≤ arg x ≤ 60°:

  F = growing integral G + kernel saddle + 1/(1 − 2z),  G = T_grow·(1 + O(|x|)).

The pieces:
- **v264 Lemma P358:** the dual series drops out inside the disc. Observations M109, M110 are the numerical picture from 5° to 85°.
- **v265 Theorem 298 and Corollaries 132, 133:** the kernel term at an angle, i·P·e^{−πia}·(J − I)(a/b) = 1/(1 − 2z) + O(|x|) for 0 ≤ arg x ≤ 60°, with Lemmas P359, P360 for the rates on the line ℓ_θ.
- **v266:** the mountain pass (Observation M110) and the sector a contour must serve (Observation M111).
- **v267 Lemma P362, Theorem 299, Corollary 134:** one contour for 0.30 ≤ a ≤ 0.95. Its key inequality, Im D ≥ 0.05·min(d², d) and Re D ≤ 0 on the contour, is a **ball-arithmetic certificate** over 65 boxes of a.
- **v268 Lemma P363, Theorem 300, Corollary 135:** 0.05 ≤ a ≤ 0.30, past the branch point iπ and up the ray of zeros, in a sector of 15° to 50°.
- **v269 Lemma P364, Theorem 301, Corollary 136:** windows of angles that complete 0.05 ≤ a ≤ 0.99, 0 ≤ arg x ≤ 60°.
- **v270 Lemma P365, Theorem 302, Corollary 137:** 0.95 ≤ a ≤ 1, with the right-hand ray below the real axis, so z = 1 is included.

None of this is in Lean. The second instance checked each addendum and **reran** the certificates at higher precision; it did not rebuild them. A certificate that is rerun can only fail on rounding; one that is rebuilt independently tests the claim itself.

## 2. Rules

As in `docs/psi-star-stress-test-brief-v23a.md` §2. "Own code" means nothing from `psi_star/v12` … `v26` and `psi_star/v264` … `v270`, **including `contours.json` and the certificate scripts**. You may read `contours.json` to learn which contour the text uses, but the enclosures must come from your own interval code (python-flint `arb`/`acb`, or mpmath `iv`, or your own).

## 3. Pitfalls

- **Branch cuts of log(1 + e^w) and Li₂(−e^w).** A box that straddles a cut gives a meaningless enclosure if your library does not flag it. State how you detect a cut crossing; test the detector on one box that crosses a cut on purpose.
- **"Im D ≥ 0.05·min(d², d)" near the saddle w₀.** There d → 0 and the bound is quadratic. Interval enclosures of D near w₀ are too wide unless you expand D to second order at w₀ with a rigorous remainder. Do not subdivide forever.
- **The certified region is a union of boxes in a and of pieces of the contour.** A gap between two boxes in a, or between two pieces at a corner, is exactly where a certificate can be wrong. Check the cover of [0.05, 1] in a and the joints of every contour.
- **Angles.** The theorems stop at 60°, and the sector of v268 at 15°–50°. Tests beyond (70°, 85°, a < 0.05) are welcome as information; label them **outside the statement**.
- **O(|x|) needs |x| down to about 1/300** to separate the first correction from the next.

## 4. What to test, in order of priority

**Priority 1: rebuild the certificates (v267 Lemma P362, v268 Lemma P363, v269 Lemma P364 (b), (c), v270 Lemma P365).**
- For each, take the contour shape from the text (§§1–2 of the addendum). With your own interval code, enclose Im D and Re D on every piece, for all a in the stated range and every angle up to the stated bound.
- Report the worst margin you find, and where it is.
- Check the cover in a and the joints between pieces.
- Check that no piece crosses a branch cut or passes a pole of the integrand. The text says which side each pole is on (v268: the branch point iπ, the ray of zeros).

**Priority 2: the theorems as asymptotics.**
- G against T_grow·(1 + c₁x): Theorem 299 at a = 0.3, 0.5, 0.95, Theorem 300 at a = 0.05, 0.1, 0.3, Theorem 301 at a = 0.99, Theorem 302 at a = 0.95, 0.99, 1. Use arg x = 0°, 15°, 30°, 45°, 60° and |x| from 1/20 to 1/300, with G computed by your own quadrature on a contour **different from the text's**.
- Report c₁ and whether the error is O(|x|) uniformly up to the edges of each range.

**Priority 3: the kernel term and F itself (v265, Corollaries 132–137).**
- Theorem 298 at 8 points spread over 0 < a ≤ 1, 0 ≤ arg x ≤ 60°, including a = 0.01 and a = 1.
- F(z; q) from its series inside the disc against the three-term law (Corollaries 134, 136, 137), at 10 points, including near z = 1 for 40° ≤ arg x ≤ 60° (Corollary 137).
- Corollary 133: the inequality r_k ≤ −0.003 for the saddle values, on your own grid, with the grid's spacing justified or the inequality certified.

**Priority 4: readings.** Lemma P358 (v264), Lemmas P359, P360 (v265), and how Theorem 301 assembles the windows of v269 with Theorems 299, 300.

## 5. Deliverables

- `psi_star/stress23b/`: scripts, fixed seeds, `README.md`, `run_log.txt`.
- `docs/psi-star-stress-test-v23b.md` in the format of round 22, with sections **Readings** and **Not tested**.
- Work on a branch `stress-test-v23b`.
- **If time runs short, report what you did of Priority 1 and stop.**

## 6. Context

- `docs/addendum-v264.md` … `v270.md` with their check notes, and `psi_star/v264/` … `v270/README.md` (what each script does);
- `docs/zfamily-theorems-v1.md` for the notation (V_a, W, w₀, J, I, P, T_grow);
- `docs/addendum-v122.md`: an earlier certificate by interval arithmetic in this repository;
- `docs/checking-pitfalls.md`.
