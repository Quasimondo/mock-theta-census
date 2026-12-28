# census5: the volume filter (docs/census-brief-5.md, Runs B and C)

Run on Mario's desktop by the research session (Claude Opus 5.5), 27 Dec 2026. Python: `~/venvs/general/bin/python`. All runs are `nice 19`. No series is evaluated except in the growth control (C4).

**Kinds of statement used below.**
- *Exact or algebraic:* the saddle polynomials are built from integer resultants. Their roots and Bloch–Wigner volumes are computed at 30 digits.
- *Numerical:* the growth fits in `runC_sample.py`.
- *Not a numbered result:* nothing here is one; the observations get numbers only when an addendum is written about them.

## Files

| file | what |
| --- | --- |
| `volfilter.py` | the filter. `volfilter(par)` takes `par` = (a, b, c, d, e, s₁, s₂, f₁, f₂) and returns the saddle points, their volumes and a verdict, "no volume" or "largest volume V". The code is `psi_star/v159/saddles.py` `candidates`, copied, with the saddle points kept. `check_against_v159` compares the two |
| `runB.py` | the controls T1 and T2, and the timing of T3, on census2 `small` → `results/runB_small.jsonl`, `runB_small_log.txt` |
| `t3_counts.py` | T3: forms and classes per size (from `census2/gen2.py candidates()`), and the filter on the 19 modular functions and the trivial mock members → `results/t3_counts_log.txt` |
| `runC.py` | Run C: every sign-twist class of `small`, `medium` and `large` through the filter. The members of the zero-volume classes are deduplicated exactly with `gen2.coeffs`/`canon`, as in census2 → `results/runC_<size>_classes.jsonl`, `runC_<size>_zero.json`, `runC_log.txt` |
| `runC_check.py` | are the "NEW" zero-volume classes transposes (m ↔ n) of the known four? Also the volume counts up to transposition |
| `runC_sample.py` | control C4: 20 random new classes of `medium` (seed 20261227), with log\|f°(e^{2πi/N})\| fitted at N = 201, 401, 801 by the exact values of `rootval.py` → `results/runC_sample.json`, `runC_sample_log.txt` |
| `checkF.py`, `checkF_growth.py` | check F (Nahm-type duality A ↔ EA⁻¹E): the dual saddle systems of all `medium` classes and of the zero-volume classes; growth fits of the duals of A, B, C → `results/checkF_log.txt`, `results/checkF_growth_log.txt` |

`gen2` is only imported, never run as a script, so `census2/cands2.json` is untouched.

## Run B: controls

- **T1: passed.** "No volume" goes to exactly the 24 ids of `docs/census2-classes-theorems-v1.md` §0.1, out of the 916 functions of sign-twist type in `report2.json`. The functions of quantum type have 17 distinct largest volumes, which are the 17 of v159 (0.791583 … 1.962738). All 916 volume lists equal those in `psi_star/v160/classes.jsonl`, and `volfilter` equals the original `candidates()` on 40 classes.
- **T2: passed, and structural.** The 916 functions fall into 93 classes, and no class has a volume list that depends on (d, e). This is not an empirical finding: d and e do not enter the saddle equations at all (see the docstring of `saddles.py`). So one call per class is enough.
- **T3.**
  - Timing: 0.057 s per call (median), 0.137 s mean, 1.3 s at most; all 916 calls take 16 s with 8 workers.
  - Counts of forms, from `gen2.candidates`, before deduplication:

    | size | forms | sign-twist forms | sign-twist classes | all classes (all factors, couplings) |
    | --- | --- | --- | --- | --- |
    | small | 8,442 | 1,552 | 152 | 846 |
    | medium | 111,840 | 7,752 | 552 | 8,160 |
    | large | 456,768 | 10,336 | 736 | 33,408 |

  - `small` has 152 sign-twist classes of forms but only 93 among the 916 functions. Census2 deduplicated the functions (transposition m ↔ n, for instance, merges classes) and dropped those with an irrational q → 1 exponent (the pre-filter of `gen2.py`).
- **What the filter cannot see.** None of the 19 modular functions, and none of the trivial mock members (d2341 and d2587, halves of θ₄; d1130, a partial theta function), is of sign-twist type. All have factors 1/(q), and some have a coupling 1/(q)_{m+n}. The filter does not apply to them, so "no volume" never refers to them. The only mock function of sign-twist type is d1151, with "no volume".

## Run C: the larger sizes, volume first

- **Total cost: 3 s, 26 s and 38 s** of wall time for `small`, `medium` and `large`, filter and deduplication of the zero-volume classes included. The deduplication of all 457k forms is not needed: only the members of the zero-volume classes are deduplicated.
- **Zero-volume classes.**

  | size | classes (up to m ↔ n) | without volume | of these, the known four | new |
  | --- | --- | --- | --- | --- |
  | small | 119 | 4 | A, B, C, d1151 | 0 |
  | medium | 388 | 4 | A, B, C, d1151 | 0 |
  | large | 388 | 4 | A, B, C, d1151 | 0 |

  `runC.py` itself prints 6, 6 and 7 classes without volume. The extra ones, (2, 1, 1; +, +; 1/(−q), (−q)), (2, 1, 1; +, +; 1/(−q), 1/(−q)) and (2, −1, 1; +, −; 1/(−q), 1/(−q)), are the transposes of C, B and A. Their member functions coincide exactly (canonical 40-coefficient sets) with those of the known classes (`runC_check.py`). Each zero-volume class has 6 distinct functions: d1151's class has 9 forms but 6 functions, as in census2.
- **`large` adds no sign-twist class beyond `medium`.** Its extra sign pair (+, −) gives only transposes of classes with (−, +). Its extra factors (1/(q;q²), (−q;q²), 1/(q²;q²), and the couplings) are outside the filter. As the brief says, these were not probed; their numbers are in the T3 table.
- **Reduction tests:** not run, because no new class exists to test.
- **Volumes.** There are 43 distinct largest volumes among the classes of `small` (34 among the 916 functions after census2's deduplication and pre-filter; 17 among those of quantum type) and 119 in `medium` and `large`. So the list of volumes **grows**: 76 volumes of `medium` are not among the classes of `small` (the smallest new ones are 0.850171, 1.050506, 1.226057, 1.246783, 1.353192). Tables: `results/runC_<size>_classes.jsonl`.
- **Control C4 (numerical): 20 of 20 random new classes of `medium` grow at the largest volume.**
  - 17 fits agree within 0.0012.
  - The other three differ by 0.005 to 0.015: (4, 1, 4; −, +; (−q), 1/(−q)) has β = −0.33; (1, 1, 3; −, −; (−q), (−q)) and (2, −1, 4; +, +; (−q), (−q)) have β ≈ 1.5. These are fits at N ≤ 801 with a different log N term, not a different volume. No class showed "no growth" or a smaller volume.

**Answer to "what we want to know" (brief §3).**
- There are no zero-volume classes beyond the four in `medium` or `large` (sign-twist type, no coupling). So there is nothing new to reduce.
- The list of volumes grows from 43 to 119.
- The rule "growth = largest volume" holds in the 20-class sample.

## Run D: d1151 with twists z₁, z₂ (brief §4)

Files: `rootval_z.py` (exact values at odd order N with the twists (s z)^r and the factor 1/(1 − (sz)^N/2); checked against the radial series, rel. ≤ 1.1·10⁻⁴), `runD.py` (saddles, volumes, growth fit), `runD_signed.py` (signed volumes), `runD_bigN.py` (refits at N ≈ 1601–3205). Results: `results/runD_d1151.json`, `results/runD_d1151_log.txt`, `results/runD_d1151_signed_log.txt`, `results/runD_d1151_bigN_log.txt`.

- **Slices** (z, 1), (1, z), (z, z) with z = e(k/M), M ≤ 12; growth fitted from log|f(e^{2πi/N})| at three odd N ≈ 201, 401, 801 with N ≡ 1 (mod M).
- **d1151 grows for every z ≠ 1** on all three slices. There is no threshold.
- (z, 1) and (1, z) give identical numbers (the class is symmetric).
- **The growth is not the largest |volume|.** It equals the largest **signed** volume e₁D(−x) + e₂D(−y) over the saddles, at 127 of 138 points within 0.01, most within 10⁻⁴ (`runD_d1151_signed_log.txt`).
- **The 11 misses** are the same 5 values of z on (z, 1) and (1, z) (5/6, 6/7, 7/8, 8/9, 11/12, all approaching z → 1), plus 3/5 on (z, z). The fit lies below the prediction by 0.017–0.045. Refits at N ≈ 1601–3205:
  - 11/12: 0.24991 against 0.249816; 7/8: 0.37066 against 0.370676; (z, z) 3/5: 0.95915 against 0.959147. These agree within 10⁻⁴.
  - 5/6: the three-point fit is unstable (β = −5.2), but the slopes rise 0.4831 → 0.4879 towards 0.486618.
  - 6/7 and 8/9 were **not** refitted.
  - Control 3/4 (no miss): 0.76048 against 0.760482.
- Reading: the misses look like slow convergence near z → 1 rather than a different rule. Two points are unchecked, and the rule "growth = largest signed volume" is observed, not derived.
- Not done (optional in the brief): the threshold question beyond these slices, the polynomial and field at special z, and the classes d262, d61, d259 (`runD.py` accepts them).

## Check F: Nahm-type duality A ↔ A⁻¹ (run 28 Dec 2026; results at the end of this section)

Added 27 Dec 2026 at Mario's word and run on 28 Dec at Mario's word ("Yes run it"); the earlier line that it waited for Fable's agreement was the research session's own addition and is withdrawn. The idea came up while we read a non-mathematical archive.org text (Lis, "Formal simulations…"), whose list of dualities includes the Legendre transform. Nothing in that text is used here.

- **Not done before.** On 27 Dec we searched the repository (docs, psi_star, census*, lean, literature lists). Every "duality" there is the modular one (q against the dual point; v35 Theorem 27, v83 Theorem 82), and the A⁻¹ hits are Siegel theta inversions (v209, Lean). No census class was ever compared with its Nahm dual, and nothing like it was set aside. The only related paper, hexagon:2612.06784 (J. Helminen, failures of Zagier's duality conjecture; Hexagon: mixed authorship), appeared in S8 as a near miss for another question. It was read on 27 Dec; see the next item.
- **Question.** Does the classical duality of Nahm sums, (A, B, C) ↔ (A⁻¹, A⁻¹B, ½BᵀA⁻¹B − rk/24 − C), with Legendre-dual q → 1 exponents, have an analogue for the sign-twist sums of the census? If it does, what are the duals of the four zero-volume classes A, B, C and d1151?
- **Difficulty.** The factors are (−q)_n = (q²;q²)_n/(q;q)_n and 1/(−q)_n, not 1/(q)_n, so the standard dual does not apply as it stands. The analogue has to be set up on the saddle equations first. For Nahm sums, 1 − x = ∏ x^A becomes 1 − x′ = ∏ x′^{A⁻¹} with x′ = 1 − x. Here s₁x^a y^b = (1+x)^{e₁}, s₂x^b y^c = (1+y)^{e₂}, so the roles of x and 1+x are exchanged and A = [[a, b], [b, c]] is replaced by A⁻¹. Signs and the e's go along. For d1151 (A₂ Cartan matrix), A⁻¹ = ⅓[[2, 1], [1, 2]] is not integral, so its dual lies outside the census family and needs a q^{1/3} or q³ rescaling.
- **Steps.**
  1. Dual saddle system for every class of `runC_medium_classes.jsonl`, with its volumes |e₁D(−x) + e₂D(−y)| (minutes with `volfilter.py`). **This is a consistency check, not a test.** The sign flip of the volumes is classical and elementary: z ↦ 1 − z carries Nahm's equation for A to that for A⁻¹, and [1 − z] = −[z] in the Bloch group, i.e. D(1 − z) = −D(z). Helminen §1.1 states this with a reference to Zagier, *The dilogarithm function*, §II.3B(f), p. 50; we checked it numerically. With x ↔ 1 + x the same identity gives D(1 + x) = −D(−x). So the signed volumes change sign and |V| is kept whenever the dual system is set up this way. If step 1 ever gives a different |V|, the dual system has been set up wrongly.
- **What Helminen shows, and what it means for steps 2 and 3.** For Nahm sums, modularity need not pass from A to A⁻¹. Wang and Cao–Wang showed this for prescribed dual shifts. Helminen claims it for every rational shift: an infinite integer family M_m (rank 3, det (15m − 1)/2) whose inverses are modular, while M_m itself is modular for no shift. The obstruction is a second component of the Nahm variety with the non-torsion class [e^{±iπ/3}] (volume ±v₃ = ±1.01494…), which produces an oscillation cos(v₃/x + φ) at q → 1 that no modular function has. Checked by us: Theorem 1.1(i) (identity for N₂ to q⁴⁰); Theorem 1.2: det, inverse formula (m = 1, 3, 5) and identity (1.9) for m = 1 to q⁸; Theorem 1.4(d) for m = 1 (8 points: 4 with D = 0, 4 with ±v₃; z ↦ 1 − z gives points of M₁⁻¹, tested with 14th powers). Scripts in `census5/literature/check_helminen_*.py`. The all-shifts non-modularity proofs (Theorems 1.2(b), 1.3, 1.4(b), (c)) were read in outline only. **For check F:** equal volumes say nothing about whether the dual is modular or mock. So steps 2 and 3 carry the content, and a dual without a nice q-series would be no surprise. A dual class with a non-torsion second component (like Helminen's [e^{±iπ/3}]) would be worth noting.
  2. Is the dual of each zero-volume class again zero-volume?
  3. Only if 1 and 2 are clean: for the classes whose dual is integral after rescaling, write the dual q-series. Compare its first coefficients with census2 (`report2.json`) and with the known mock and modular lists.
- **Rules.** As in the brief: no novelty claims, no numbered results, one handoff entry when it is done.

### Check F: results (28 Dec 2026)

Files: `checkF.py` (exact saddle systems at 30 digits, no series) → `results/checkF_log.txt`, 30 s; `checkF_growth.py` (numerical growth fits, as `runC_sample.py`) → `results/checkF_growth_log.txt`, 2 s.

- **The duality, made precise.** With L = (log x, log y), M = (log(1+x), log(1+y)), E = diag(e₁, e₂) and the signs as σ = iπt, the saddle equations read AL + σ = EM. The map x′ = −(1+x), y′ = −(1+y) (Nahm's u ↦ 1 − u for u = −x) turns them into A′L′ + σ′ = EM′ with **A′ = EA⁻¹E**, t′ = E𝟙 − EA⁻¹(t + E𝟙), the same factor types. For |det A| = k > 1 the dual potential is a function of L′, and its critical points are the solutions with A′L′ + σ′ − EM′ ∈ 2πi(ℤ² + A′ℤ²) (k cosets).
- **Step 1 (consistency): passed for all 552 classes of `runC_medium_classes.jsonl`.**
  - det 1 (48 classes): the dual is again a census-type class; `volfilter` run on it independently gives the same set of 2d volumes for all 48; the dual of the dual is the class itself; 32 of the 48 duals are in the list (the others have the sign pair (+, −) of `large`).
  - det > 1 (504 classes): the images of all stored 2d saddles are critical points of the dual potential, and every signed volume changes sign (|V + V′| ≤ 10⁻³⁰). For d1151 the dual system (cubed equations, filtered by the coset condition) has exactly the 2 images of its 2 saddles as genuine critical points.
  - So the 2d part of the volume list is kept by the duality, as expected (D(1 + x) = −D(−x)).
- **Step 2: is the dual of a zero-volume class again zero-volume? For A and B yes; for C and d1151 no.**
  - **A and B are each other's duals** (up to the transposition m ↔ n): dual(A) = (2, 1, 1; +, +; 1/(−q), 1/(−q)), the transpose of B; dual(B) = (2, −1, 1; +, −; 1/(−q), 1/(−q)), the transpose of A. Both have no volume, edges included.
  - **dual(C) = (2, 1, 1; +, −; (−q), 1/(−q))**, the transpose of the `medium` class (1, 1, 2; −, +; 1/(−q), (−q)), has largest volume **0.942707**. Its 2d saddles still have volume 0; the volume comes from an **edge saddle** (one index fixed at 0), which the duality does not carry over: the dual's edge equation has the diagonal entry (A⁻¹)ᵢᵢ, not 1/aᵢᵢ.
  - **dual(d1151)**: A′ = ⅓[[2, 1], [1, 2]], t′ = (0, 0), so the dual is a q^{1/3}-series outside the census family. Its 2d critical points have volume 0, but its edge equation x^{2/3} = 1 + x, i.e. x² = (1 + x)³, has the roots −0.785 ± 1.307i with |D(−x)| = **0.942707**, the same number as for dual(C) (same cubic field, discriminant −23). This is a prediction from the saddle count only: no dual series was built.
  - **Numerical control (`checkF_growth.py`), fit of log|f(e^{2πi/N})| at N = 201, 401, 801:** dual(C) grows with 2πc = 0.942762, 0.942734, 0.942762 (three members/orientations; volume 0.942707; log|f| ≈ 123 at N = 801). The controls C, dual(A) and dual(B) do not grow (2πc between −0.0015 and +0.0013, log|f| ≤ 7.3 at N = 801).
- **Step 3: not run.** Step 2 is not clean (it was the condition). The one clean case, A ↔ B, maps two known census classes onto each other, so there is no new series to compare.
- **Reading.** For these sign-twist sums the duality A ↔ EA⁻¹E keeps the 2d saddles and their volumes up to sign, but not the edge saddles, and "no volume" depends on the edges. So "no volume" is not invariant under the duality: it holds for the pair A, B and fails for C and d1151. Whether A ↔ B is also an identity between the q-series (with suitable linear terms), as for Nahm sums, was not tested. Observed, not derived; no numbered results.
