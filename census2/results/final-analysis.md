# census2, final run: analysis (Claude Opus, 1 Dec 2026)

The final stage files (`stageA.jsonl`, `stageB.jsonl`, `stageC.jsonl`, run by Mario Klingemann, finished 1 Dec 2026) are classified by `report2.py` in `report2.md` and `report2.json`. Every one of the 4,843 functions now has a verdict: no errors and no pending probes remain.

| class | first run (Nov 25) | final |
|---|---|---|
| mock (E and Q cells) | 1 | 4 |
| modular (E at every root) | 0 | 19 |
| quantum type (Q at every root, no E) | 0 | 270 |
| R type (rational exponent, inexact law) | 1,593 | 1,667 |
| neither (an X somewhere) | 2,670 | 2,883 |
| undecided / pending with errors | 6 / 573 | 0 / 0 |

The 573 functions parked in the first run (time limits of the old evaluator) and the timeouts and kills of the final days (see `run2.py`: `--tlim`, the SIGTERM handling) are all resolved.

## The mock class

- **d1151** stays the one genuine candidate. It is described in `../../docs/d1151.md`, and its identity in `../../docs/d1151-identity.md`.
- **d2341** = Σ_{n≥0} (−1)ⁿq^{n²} = (1 + θ₄)/2 and **d2587** = Σ_{n≥0} (−1)ⁿq^{n²+2n}. These are halves of θ₄, so a constant plus a theta function: the E cells come from θ₄ and the Q cells from the constant. Both reduce to the known basis (`reduce_log.txt`).
- **d1130** = Σ_{n≥0} q^{n(n+3)/2}, exactly (to q³⁰⁰), a partial theta function. Partial theta functions are quantum modular (Lawrence–Zagier; from memory), and this one is not new.

So the final run adds no new mock candidate.

## The 19 modular functions

Several are recognised in the table of `report2.md`:
- η (d55);
- Euler's (−q;q)∞ (d1080);
- the Rogers–Ramanujan G and H (d3555, d3623);
- a product match with the single-sum census (d280).

The others (for example d50, d252, d1148, d1149, d1349, d1457) have exact laws at every root with the κ values listed. They are modular in the classifier's sense but not yet identified. They are not mock candidates.

## The 270 functions of quantum type

These are bounded at all 19 roots, with power-series corrections and no exponential term. In the first run this class was empty, because these were mostly the parked functions.

- **Shape.** 12 have all coefficients in {−1, 0, 1} to q³⁰⁰ (partial-theta-like). Two have coefficients up to 100. The other 256 have coefficients that grow beyond 100 (sub-exponentially, as boundedness at q → 1 requires).
- **Structure.** Almost all carry factors 1/(−q)_m or (−q)_m, the sign-twist type.
- **Reduction test** (`../reduce.py`, exact over F_p, 520 coefficients, Laurent-polynomial coefficients of degree ≤ 2).
  - The known basis has 31 series: θ₄, the fifth-order ψ₀, ψ₁, f₀, f₁, their sign twists ψ₀\*, ψ₁\*, f₀\*, f₁\*, R₀, R₁, G, H, θ₄R₀, θ₄R₁, and all of these at −q.
  - Only d351 (= 1 + q) and d352 (= 1/(1 − q)) reduce, together with the halves of θ₄ above.
  - The other 270 span a space of rank 267, and together with the known basis rank 390 (basis alone 124). **So 266 independent directions are not explained by the known q-series.**
  - The span test only rules out the tested basis. It does not rule out partial theta functions, eta quotients or other Nahm sums, which were not in the basis.

## Shortlist for the orders 9, 11, 13 (`../shortlist.json`, `run2.py --stage D`)

The 19 roots of stages A–C skip the orders 9, 11 and 13. A function that is quantum or mock at all 19 could still show an exponential at those orders. Stage D runs the 14 roots of orders 9, 11 and 13 for six functions:
- **d1151**, the mock candidate, as a control: it should stay mock;
- **d900, d429, d2613, d3711, d3538**: the simplest quantum-type function (by a + |b| + c, then |d| + |e|) from five different quadratic forms. They cover the three factor types: (−q)_m/(−q)_n, 1/(−q)_m(−q)_n, and the coupled 1/(q)_m(q)_n(q)_{m+n}.

Cost: 84 probes at about 25 minutes and up to 6 GB each. With 2 workers that is about 17 hours.

```bash
cd census2
python3 run2.py --stage D --workers 2      # writes stageD.jsonl
```

## Next

- **The wider reduction test:** add partial theta functions Σ_{n≥0} (±1)ⁿq^{(an²+bn)/2} (a ≤ 4), eta quotients up to weight ½, and the rank-1 Nahm sums of the single-sum census to the basis, and repeat on the 270.
- **The volume-growth test:** at the roots where a quantum-type function has its largest power-series correction, does the correction carry a tetrahedron volume as ψ₁\* does (the volume rule, item 7 of the main README)? A candidate test: fit the first correction at e^{2πi/X} for X = 20 … 200.

## The wider reduction test (2 Dec 2026; `../reduce_wide.py`, log `reduce_wide_log.txt`)

- **Basis.** The 31 known series, plus 1,386 more:
  - 48 partial theta functions Σ_{n≥0} (±1)ⁿq^{n(an+b)/2}, a ≤ 6;
  - 1,338 half Appell–Lerch sums Σ_{n≥0} (±1)ⁿq^{(An²+cn)/2}/(1 ∓ q^{kn+a}), A ≤ 6, step k = 1, 2, 4.

  A bilateral Appell–Lerch sum, and so a classical mock theta function or a μ-function of Folsom–Garthwaite–Kang–Swisher–Treneer (arXiv:1604.00941), is a sum of two such half sums, times an eta or theta quotient in front. The test allows 15 multipliers: (q;q)^{1,2,3}, (q²;q²), (q;q²)^{1,2}, (−q;q)^{1,2}, θ₄, ψ(q), j(q²;q⁴), (q;q)(q²;q²), (q⁴;q⁴), (q³;q³).
- **Method.** Exact over F_p on 1,501 coefficients, constant coefficients only. The basis has rank 1,101.
- **Controls.**
  - Ramanujan's third-order f is found (multiplier (q;q)), and so is ω (multiplier (q²;q²)).
  - The second-order A(q) is **not** found. As m(q, q⁴, q²) it needs its half sums shifted by q and q², and this run has no shifts.
  - So the test covers Appell–Lerch sums whose pieces need no extra power of q. It is not complete for the others.
- **Result.** 7 of the 274 lie in the span with multiplier 1: d292, d352, d409, d1130, d2341, d2463, d2587. These are the partial-theta-like ones and the halves of θ₄, three more than the first test. d351 = 1 + q needs a shift and is not counted here.
  - The other 267 add 262 independent directions to the wide basis.
  - **So the quantum-type class is not explained by partial theta functions or by Appell–Lerch sums of this shape.**
- **Not covered.** Shifted Appell–Lerch pieces (the case of A(q)) need about 4,000 columns, so the series would have to be computed to about q⁵⁰⁰⁰, which takes hours here. Also not covered: indefinite theta series of other signatures, false theta functions of higher rank, and Nahm sums of rank 1 and 2.

## Stage D: the orders 9, 11, 13 (run 2 Dec 2026; `stageD.jsonl`)

All 84 probes finished, with no errors and no time limits hit. Every cell is Q (bounded, κ = 0 within 2·10⁻⁶) for all six functions:

| function | 1/9 2/9 4/9 | 1/11 … 5/11 | 1/13 … 6/13 | max \|κ\| |
|---|---|---|---|---|
| d1151 | Q Q Q | Q Q Q Q Q | Q Q Q Q Q Q | 6·10⁻⁷ |
| d900 | Q Q Q | Q Q Q Q Q | Q Q Q Q Q Q | 2·10⁻⁷ |
| d429 | Q Q Q | Q Q Q Q Q | Q Q Q Q Q Q | 9·10⁻⁷ |
| d2613 | Q Q Q | Q Q Q Q Q | Q Q Q Q Q Q | 3·10⁻⁷ |
| d3711 | Q Q Q | Q Q Q Q Q | Q Q Q Q Q Q | 2·10⁻⁶ |
| d3538 | Q Q Q | Q Q Q Q Q | Q Q Q Q Q Q | 7·10⁻¹² |

- **d1151, the control, behaves as predicted.** In stages A–C its exact cells (E, κ = 1/24) are exactly the roots of even order (2, 4, 6, 8, 10, 12, 14), and its bounded cells are the roots of odd order (1, 3, 5, 7). The orders 9, 11, 13 are odd, and all its cells there are Q. So its mock pattern, "exact at even order, bounded at odd order", holds at 33 roots.
- **The five quantum-type functions stay bounded at all 33 roots** (19 + 14). The verdict "quantum type" is not an artefact of the orders that A–C skipped.

## The shifted reduction test (2 Dec 2026; `../reduce_shifted.py 4000`, log `reduce_shifted_log.txt`)

- **Basis.**
  - The pieces of bilateral Appell–Lerch sums in the form they actually take: half sums q^d·Σ_{n≥n₀} (±1)ⁿq^{(An²+cn)/2}/(1 ∓ q^{kn+a}), with A ≤ 6, step k ≤ 4, a from −k+1 to k, c from −A to 2A, and shifts d = 0, 1, 2.
  - The geometric pieces q^d/(1 ∓ q^a).
  - The partial theta functions and the 31 known series.

  That is 8,905 columns of rank 3,349. The test is exact on 4,001 coefficients, with python-flint and the same 15 multipliers as before.
- **Controls: all four found.** Third-order f and φ (multiplier (q;q)), ω ((q²;q²)), and the second-order A(q) (j(q²;q⁴)), which the unshifted test had missed.
- **Result: unchanged.** The same 8 of 274 reduce, all with multiplier 1 (d292, d351, d352, d409, d1130, d2341, d2463, d2587). The other 266 add 260 independent directions.
- **So none of the 266 is an eta or theta quotient times a combination of Appell–Lerch sums of these shapes, partial theta functions and the known series.**

**A correction to the two earlier tests.** `series2.py`, used by `reduce.py` and `reduce_wide.py`, stopped its loops too early for forms with a negative cross term b. For such a form the minimum over n at fixed m lies inside the range, not at n = 0, so terms with large m and small exponent were missed. That made the highest coefficients wrong for those functions. Fixed in `series2.py` on 2 Dec; the fixed series agree between truncations at q¹⁵⁰ and q³⁰⁰ for all 274. `reduce_shifted.py` computes the series afresh with the corrected loops and checks them against the fixed `series2.py`. It confirms the earlier conclusions (8 reducible, the rest not), so the logs of `reduce.py` and `reduce_wide.py` stand as records but are superseded by this one. The census classification itself (`probe.py`, `sum2_fast.py`) bounds the double sum by a scan of the whole rectangle and was not affected.

## The Nahm reduction test (2 Dec 2026; `../reduce_nahm.py 6000`, run by Mario Klingemann locally, log `reduce_nahm_log.txt`)

- **Basis.**
  - The rank-1 sums of the single-sum census that are bounded at every root probed there: 1,357 sums, read from `../census/quantum_followup.jsonl` and `search_filter_results.jsonl` (|κ| < 10⁻⁴, no error). Each one is checked against the coefficients stored in `../census/cands.json`: 300 of 300 agree.
  - Each with shifts q⁰, q¹, q², plus the 31 known series. That is 4,102 columns of rank 3,944, on 6,001 coefficients (no saturation).
  - The same 15 multipliers as before, exact over F_p.
- **Result.** 2 of 274 reduce, d351 and d2341, both with multiplier 1. Both were already among the 8 explained by the shifted Appell–Lerch test. The other 272 add 262 independent directions.
- **With the shifted test:** still 8 reducible, and none of the 266 is a combination of bounded rank-1 Nahm sums (with these shifts and multipliers). Neither is it a combination of the Appell–Lerch pieces, partial theta functions and known series of the shifted test. The two bases were tested separately, not together.
- **Caveat: no positive control in this run.** `reduce_nahm.py` reuses the basis and multipliers of `reduce_shifted.py` but not its control loop. The rank-1 sums are verified against the census (300 of 300). The span test itself is the one whose controls were all found in the shifted run.
- **What is left untested:** rank-1 sums that are not bounded (the mock and "neither" classes of the single census), rank-2 sums against each other, false theta functions of higher rank, and indefinite theta series of other signatures.
