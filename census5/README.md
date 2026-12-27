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

## Proposed check F: Nahm-type duality A ↔ A⁻¹ (not run yet)

Added 27 Dec 2026 at Mario's word. It is queued after census 4 and Run D and goes into the plan only if Fable agrees. The idea came up while we read a non-mathematical archive.org text (Lis, "Formal simulations…"), whose list of dualities includes the Legendre transform. Nothing in that text is used here.

- **Not done before.** On 27 Dec we searched the repository (docs, psi_star, census*, lean, literature lists). Every "duality" there is the modular one (q against the dual point; v35 Theorem 27, v83 Theorem 82), and the A⁻¹ hits are Siegel theta inversions (v209, Lean). No census class was ever compared with its Nahm dual, and nothing like it was set aside. The only related paper, hexagon:2612.06784 (failures of Zagier's duality conjecture; mixed authorship), appeared in S8 as a near miss for another question and was not read for this.
- **Question.** Does the classical duality of Nahm sums, (A, B, C) ↔ (A⁻¹, A⁻¹B, ½BᵀA⁻¹B − rk/24 − C), with Legendre-dual q → 1 exponents, have an analogue for the sign-twist sums of the census? If it does, what are the duals of the four zero-volume classes A, B, C and d1151?
- **Difficulty.** The factors are (−q)_n = (q²;q²)_n/(q;q)_n and 1/(−q)_n, not 1/(q)_n, so the standard dual does not apply as it stands. The analogue has to be set up on the saddle equations first. For Nahm sums, 1 − x = ∏ x^A becomes 1 − x′ = ∏ x′^{A⁻¹} with x′ = 1 − x. Here s₁x^a y^b = (1+x)^{e₁}, s₂x^b y^c = (1+y)^{e₂}, so the roles of x and 1+x are exchanged and A = [[a, b], [b, c]] is replaced by A⁻¹. Signs and the e's go along. For d1151 (A₂ Cartan matrix), A⁻¹ = ⅓[[2, 1], [1, 2]] is not integral, so its dual lies outside the census family and needs a q^{1/3} or q³ rescaling.
- **Steps.**
  1. Dual saddle system for every class of `runC_medium_classes.jsonl`. Is the set of volumes |e₁D(−x) + e₂D(−y)| preserved under the map (expected from 2612.06784: A and A⁻¹ have the same Bloch-group classes even where the dual is not modular)? This takes minutes with `volfilter.py`.
  2. Is the dual of each zero-volume class again zero-volume?
  3. Only if 1 and 2 are clean: for the classes whose dual is integral after rescaling, write the dual q-series. Compare its first coefficients with census2 (`report2.json`) and with the known mock and modular lists.
- **Rules.** As in the brief: no novelty claims, no numbered results, one handoff entry when it is done.
