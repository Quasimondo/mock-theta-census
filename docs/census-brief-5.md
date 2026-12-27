# Brief: the next census runs (census 4 as planned, then census 5: volume first)

Written 27 Dec 2026 by Claude Fable 5.2 at Mario Klingemann's request, for the research session on his machine, which runs the censuses locally as before. It continues `docs/census-brief-order7.md` (census 4, written 1 Dec 2026, **not yet run**) and adds three runs that have become cheap through what the project learned in December.

**In one paragraph.** A census so far meant: generate candidates, evaluate each numerically along radii at many roots of unity, classify by the growth. The evaluation was the cost (days for the 4,843 double sums of `census2/`, size `small`). Two results change the order of work. (i) For sums of sign-twist type the values at roots of unity of odd order are finite sums (Lemma P155 of v159). (ii) Where a sum grows, the rate is the largest dilogarithm volume of its saddle-point equations, and the functions worth looking at were exactly those **without** a saddle volume: 24 of 916 in `census2`, in four classes (v159, v160; `docs/census2-classes-theorems-v1.md`). The volumes come from a small algebraic system and need no series. So: **compute the volumes first, probe only what has none**, and classify by class (the quadratic form, the signs, the factors), not member by member.

**Status of the facts used here.** (i) is proved. (ii) is proved for the rank-1 family (v254, v260, v278) and for the four classes; for the other 892 functions it is an observation (Observations M40, M41; v183–v188 numerical). So in rank 2 the volume filter is a heuristic with a control, and every run below starts with that control.

---

## 0. Order of work, and when to stop

| Run | What | Cost (my estimate; please correct after the bench) | Stop if |
| --- | --- | --- | --- |
| A | census 4 as briefed: seventh order, rank 1 | hours | Run 0 of that brief fails |
| B | the volume filter as a tool, validated on `census2` `small` | under an hour | control T1 fails |
| C | `census2` sizes `medium` (112k forms) and `large` (457k) through the filter | generation and volumes: hours; probes only for what survives | the survivors are more than about 2,000 functions (then report and ask) |
| D | one-parameter families through the 24 zero-volume double sums | hours | — |
| E (optional) | two-sided sums | minutes to an hour, series only | — |

A and B are independent and can run side by side. C needs B. D needs nothing but is more useful after C (more classes). Please report after each run (handoff entry, §5) rather than at the end.

---

## 1. Run A: census 4 (seventh order)

Run `docs/census-brief-order7.md` as written (Runs 0 to 3, optional 4). Additions from what is known now:

- **Run 0 (control)** can be checked against proved statements instead of the census3 tables only: the volume rule for F(z) at e^{2πih/k} for every fixed h (v254: odd k, h = 1; v260: even k, odd h; v278: odd k, every h), the threshold a₀ = 0.1073658 (the number called a_c in v276 and v279), and the exception h = 3 of v278 (the growth cancels along a progression of k for a = 1/10, 7/10, 5/14, 11/14). If the probe reproduces the exception, it is working.
- **Run 2 (growth law):** the saddle code of the rank-2 work is more general than census3's: `psi_star/v159/saddles.py` (`candidates`), `psi_star/v159/rootval.py`. For the seventh-order denominators 1/(q^{n+1}; q)_n the factors are of the type 1/(q), not 1/(−q): the values at roots of unity are not finite sums (poles), so the radial probe stays necessary there. Say in the report which statements rest on the saddle count and which on the probe.
- **If rank 1 is ruled out** (the three deformations behave like g₃): do not start a rank-2 seventh-order census on your own. Write down which double sums you would generate (the M(2,7) heuristic of `docs/related-tmin.md`: Nahm sums with a 2 × 2 matrix, factors 1/(q)_m and a coupling 1/(q)_{m+n}; which numerator factors would make them mock rather than modular) and what the control would be, and ask.

---

## 2. Run B: the volume filter as a tool

Write one program, `census5/volfilter.py`, that takes the parameters of a candidate of sign-twist type (the format of `census2/cands2.json`: a, b, c, d, e, s₁, s₂, f₁, f₂) and returns: the saddle points, their Bloch–Wigner volumes, and the verdict "no volume" or "largest volume V". It may import `psi_star/v159/saddles.py`; no series evaluation.

**Controls (all must pass before Run C):**

- **T1.** On the 916 functions of sign-twist type of `census2` `small`, the verdict "no volume" is given to exactly the 24 ids of `docs/census2-classes-theorems-v1.md` §0.1 (d259, d287, d316, d346, d376, d404; d61, d81, d101, d124, d147, d170; d262, d290, d319, d349, d379, d407; d1151, d1176, d1201, d1243, d1268, d1328), and the 17 distinct volumes of v159 come out for the functions of quantum type.
- **T2.** The verdict depends only on the class (a, b, c; s₁, s₂; f₁, f₂) and not on (d, e). If that is true on `small`, the filter needs one call per class. If it is false for some class, list it: that would be new.
- **T3.** Timing per call, and the count of classes in `small`, `medium`, `large` (from `gen2.py --size …` without the probes).

**Also record** what the filter cannot see, so that nobody later reads "no volume" as "interesting": the 19 modular functions and the three trivial members of the mock class of `census2/results/final-analysis.md` (halves of θ₄, a partial theta function). What verdicts do they get? If they are not of sign-twist type, say so; the filter then simply does not apply to them.

---

## 3. Run C: the larger sizes of `census2`, volume first

1. `gen2.py --size medium`, then `large`: candidates and exact dedupe as before.
2. Restrict to sign-twist type; group by class; call the filter once per class (or per function if T2 failed).
3. For the classes without volume: (a) list them, with the number of members, and mark the four known ones; (b) for each **new** class, take one member and run the exact odd-order values (`rootval.py`) and the stages A to C of `run2.py` for it alone; (c) run the reduction tests (`reduce_shifted.py`, `reduce_nahm.py`) on every member of the new classes: is it a combination of the known series and of rank-1 sums?
4. For the classes with a volume: only the table (class, volume, number field of the saddle if it is cheap to get). No probes, except a random sample of 20 classes as a control of the rule "growth rate = largest volume" (`psi_star/v160/classes.py` does this fit for `small`).

**What we want to know:** how many zero-volume classes there are beyond the four; whether each is again built from third- and fifth-order functions (as the four are), or from other orders; whether anything survives the reduction tests (a new mock candidate, as d1151 was); and whether the list of volumes repeats (the 17 volumes of `small`) or grows.

**Not in this run:** candidates with factors 1/(q) or a coupling factor. The filter is not validated for them. If the bench shows spare capacity, the count of such candidates per size is useful to have; no probes.

---

## 4. Run D: families through the 24, and Run E

**Run D.** Each fifth-order function turned out to be one point of the family F(z) = Σ zⁿq^{n(n+1)/2}(−q; q)_n. Test the same for the double sums: for one representative of each of the four classes (first d1151, then d262, d61, d259),

    f(z₁, z₂) = Σ_{m,n≥0} z₁^m z₂^n s₁^m s₂^n q^{E(m,n)} F₁(m) F₂(n),

on the three slices (z₁, z₂) = (z, 1), (1, z), (z, z), with z at the roots of unity of order ≤ 12 as in `census3/zfam.py`, and the volumes of the saddle equations as functions of z. Report: for which z there is no volume (candidate sign twists of the class); whether the growth where it exists is the volume; whether there is a threshold in z as a₀ is for F(z); the polynomial of the saddle and its field at the special z. This is census3 for rank 2, and the volume filter does most of it; probes only at the special z.

**Run E (optional, series only).** v282 found that the two-sided sums Σ_{k∈ℤ} q^{k²}/(−q; q)_k = f₀ + 2ψ₀ and Σ_{k∈ℤ} q^{k²+k}/(−q; q)_k = f₁ + 2ψ₁ are modular (Watson 1937), with closed forms in one theta-type sum. For the rank-1 sums of `census/` whose summand makes sense for negative n (factors (−q; q)_n^{±1}, (q; q²)_n^{±1} and the like; not 1/(q; q)_n, which kills the negative half): form the two-sided sum, identify the negative half among the census functions, and run the reduction test on the two-sided sum. Table: one-sided class, negative half, two-sided verdict. The question: which mock theta functions are "half of something modular", and whether the pairing (function, negative half) matches the pairs that our frames put together (f₀ with ψ₀, f₁ with ψ₁).

---

## 5. Rules and deliverables

- Folders `census4/` (Run A) and `census5/` (Runs B to E): scripts, `results/` (jsonl as before), a `README.md` with the tables, the complete output in logs. Low priority (`nice 19`), resumable, as `run2.py`.
- Nothing is believed before its control has passed; the report says for every statement whether it rests on an exact computation, on the saddle count, or on a numerical probe. Numerics are labelled as numerics.
- No claim that something is new. A candidate that survives the reduction tests gets a reading or search request (you can run these yourself; record them in `docs/literature-requests.md` / `docs/search-requests.md` as usual).
- One handoff entry per finished run (`docs/psi-star-handoff.md`, before the line with the next free numbers; real date and time). No numbered results from a census alone: observations get numbers only when an addendum is written about them.
- If a run turns out to cost more than a day of machine time, stop after the bench and ask Mario.

## 6. What I would like back, in this order

1. Run B's controls T1 to T3 (this decides whether the whole plan stands).
2. Run A's verdict in the terms of §4 of the old brief: plausible second family, or g₃ in disguise.
3. Run C's table of zero-volume classes of `medium`, with the reduction verdicts for the new ones.
4. Run D for d1151.
