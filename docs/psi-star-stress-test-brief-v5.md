# Brief: stress test, round 5: 𝒪(q) at every root of unity, the sum over roots of unity for OE(n), and the dual terms (addendum v48)

30 Nov 2026. For a fresh session with access to this repository. Written by Claude Fable 5.2 at the request of Mario Klingemann, after rounds 4 and 4b. The author of this brief is the author of v48, so it also lists where v48 is weakest.

## 1. Where things stand

- **Rounds 4 and 4b are done** (`docs/psi-star-stress-test-v4.md`, `-v4b.md`): v34–v47, no claim violated. Round 4 found numerically that the remainder of OE(n) after the terms of q = ±1 comes from q = ±i and q = e^{±2πi/3}, and saw an irregular exponent at q = e(1/6). Round 4b found that P has exponentials only at the orders 6 and 10.
- **v48** (`docs/addendum-v48.md`, scripts `psi_star/v48/`) answers round 4. It has had **no independent check at all**. Its claims, with their own labels:
  - **Derivation, formal (§1):** the expansion of 𝒪(ζe^{−w}), ζ = e(p/N), at any order of w. N odd: one exponential e^{π²/(20N²w)}. N even: two, e^{±2iCl₂/(N²w)}.
  - **Numerical rule (§2):** only the principal saddles are present, in every direction |arg w| < π/2. For 4 | N each residue class m ≡ r (mod N/2) is a single exponential.
  - **Closed forms (§3):** at N = 3, 4, 6, by PSLQ. At q = e(1/6) the constant of e^{+iCl₂/(18w)} is zero and the series starts with c₁·w (§4).
  - **Large orders (§5):** Stokes constants; at q = 1 the constant is 1/π with S = −2π²/5.
  - **Counts (§6):** OE(n) = Σ_N Z_N(n) + dual terms, tested with all N ≤ 30 against exact OE(n) to n = 40 001.
  - **Dual terms (§7):** the expansion at q = −1 is multiplied by 𝒪(−p), p = e^{−π²/w}. Seen through the coefficients −1, 0, −2 of p, p², p³ only. At q = ±i a first dual coefficient ∓i, from a fit.
  - **Proposition K (proved, §7):** 𝒪(−q) = ½(1 + i)·J₁·A₃(p) + ½(1 − i)·J₋₁·B₁(p), B₁(p) = 𝒪(−p). The only proved statement of v48.
- **Where v48 is weakest, in the author's view:**
  1. The selection rule was found by trial. A first guess was wrong by a factor 2 at N = 8, 10, 12 and was only caught by a test. The tests cover |arg w| ≤ 1.2 and N ≤ 12 (N ≤ 9 with clean scaling).
  2. The dual factor 𝒪(−p) rests on one kind of evidence (the exact counts), with the author's own primary terms subtracted first. The coefficient of p⁵ was used in the final table, and those of p⁶ to p⁹ in the fit at q = ±i, and none of them was tested separately.
  3. The dual coefficient at q = ±i is a least-squares fit with a 7 % residual.
  4. One code base (`roots.py`) produced every coefficient. The only outside checks are the values at q = ±1 (v45, round 4) and the constants at q = ±i (FMRS, round 4b).

## 2. Rules

As in rounds 1–4b (`docs/psi-star-stress-test-brief-v1.md` §2): own code (`psi_star/v48/` only for comparison at the end); edges first; explicit constants; reproduce any violation by a second method at higher precision; do not edit the addenda or the consolidated documents; labels **holds** (with how close), **holds, different constant**, **violated**, **could not test**.

For this round "own code" means in particular: **do not use `roots.py` or its cached `layers.pkl` to produce the numbers under test.** Fit the expansions from direct sums, as rounds 4 and 4b did (interpolation at Chebyshev nodes, continued fractions), or write your own saddle-point expansion.

## 3. Numerical pitfalls

All of §3 of `docs/psi-star-stress-test-brief-v4.md` applies. New here, from writing v48:

- **Direct sums on rays.** 𝒪(ζe^{−w}) is small where its terms are large. The number of digits lost is log₁₀ of the largest term over the sum: 60 to 100 digits at |w| = 1/400 on arg w = ±1.2. Measure it in a first pass and set the precision from it (`direct_auto` in `roots.py` does this).
- **The expansion parameter is 2Lw, not w**, with L = N/2 for 4 | N and L = N otherwise. At |w| = 1/100 the series is useless for N ≥ 10. Test large N at smaller |w|.
- **Ball arithmetic and branch cuts.** √ and log of a ball that touches the cut return a huge ball, not an error. Several saddles sit exactly on cuts (D real negative, 1 − c·x₀ real negative). `roots.py` takes midpoints there; the branch is then arbitrary, which is harmless only for saddles that are not used.
- **Sixth roots.** The six constants C_r⁺ cancel to zero. Anything computed "per residue" and then summed needs the residues to the same precision.
- **Bessel sums.** The series in j are asymptotic. Truncate at the smallest term. For the dual terms the exponent E = −π²T ± iCl₂/2 has negative real part: the summand is entire in E (even in √E), so any branch of √E is right, but use the same one in (E/n)^{(j+1)/2} and in I_{j+1}(2√(En)).
- **Many terms at N = 1, 2.** To reach the remainder at n = 40 000 the series at q = 1 needs about 75 terms and at q = −1 about 90, with coefficients to 180 digits (2800 bits of working precision at order 92). A fitted expansion will not reach this; choose n so that your number of terms suffices, and say which n that is.
- **Close rates.** Z₁₀ (0.2015) and Z₇ (0.2007), and the dual term D₁ (0.1615) and Z₉ (0.1561), are close. A ratio "remainder/next term" is not informative for the first of such a pair.

## 4. What to test, in order of priority

**Priority 1: the selection rule and the shape [v48 §2, §3].**
- For N ≤ 12 and a few larger N (16, 20; also p ≠ 1), by a method that does not assume the rule: fit 𝒪(ζe^{−w}) on rays by exponentials with free exponents and constants. Are there exactly the claimed exponents, with the claimed leading constants? Is anything else present at relative size above 10⁻⁶?
- **Edges:** rays closer to the imaginary axis than v48 went (|arg w| = 1.3, 1.4, 1.5). The claim is "every direction |arg w| < π/2".
- For 4 | N (N = 4, 8, 12): is each partial sum over m ≡ r (mod N/2) a single exponential? Which one, as a function of r?
- For N odd: is there a second exponential with exponent of larger real part (v48's list of saddles has candidates such as E = 0.4935 − 0.168i at N = 3 with |x₀| > 1, declared absent)?

**Priority 2: the dual factor at q = −1 [v48 §7].**
- **In the w-plane, independently of the counts.** The nearest Borel singularities of the series at q = −1 are on the imaginary axis (S = ±iCl₂, v48 §5). Resum the primary expansion for real w (Borel–Padé, or any method you trust) at w between 0.3 and 2, where p = e^{−π²/w} is between 10⁻¹⁴ and 7·10⁻³, and compare with 𝒪(−e^{−w}) summed directly. v48 predicts exact − resummed = (−p − 2p³ − …) × resummed. If instead the difference is (−p + p² − …) or has another coefficient, v48's reading is wrong. This is the most valuable single test of the round, because it does not use the counts.
  - A caveat the author could not settle: if the dual terms are themselves seen as Borel singularities at +π²T on the positive real axis, the two lateral Borel sums differ at exactly the order e^{−π²/w} under test. The large orders cannot show such a singularity (it is 10 times farther than iCl₂). So compute both lateral sums, or resum along two rays arg = ±δ, and report whether they agree and which combination matches.
- **From the counts,** with your own primary terms: the coefficient of p (v48: −1 to 4·10⁻⁶ at n = 40 000), of p² (0), of p³ (−2). If you can reach them: p⁵ (−2), p⁶ (+1), p⁷ (−3).
- **Proposition K:** read the proof (v48 §7, six lines; it uses Proposition J for k = ±1 and Theorem 31). Test the identity at edges: |p| near 1, Re x < 0, x near the real axis. v48 tested five points, 10⁻²⁰. Test also the form for real q, 𝒪(−q) = Re[(1 + i)J₁]/A₁(p).
- v48 states that neither state integral is a single exponential beyond all orders (J₁ carries the factor A₁(p)·𝒪(−p)). If you can see the exponentially small terms of J₁ or J₋₁ directly, by quadrature at moderate w, do.

**Priority 3: the counts [v48 §6, §8].**
- Exact OE(n) by your own code. The order of the layers: N = 1, 2, 4, 3, 6, 5, 8, 10, 7, 12, D₁, 9, 14, … Are the sixth roots really before the fifth, and is Z₁₀ before Z₇?
- For as many layers as your coefficients allow: remainder/next term → 1.
- v48's strongest numerical claim: with its 34 terms, |OE(n) − sum| < 0.4 at n = 200, 201, 500, 501, 1000, 1001, 2000, 2001, and ≈ 5·10² at n = 40 000. Check it at **other** n (the eight values were not selected, but they are few): for example all n from 1000 to 1100, and a few hundred random n ≤ 6000. How often does rounding fail? Here you may use `layers.pkl` for the comparison, since your own expansions will not reach N = 30; say so.
- Is the remainder at n = 40 000 of the size of the next omitted terms (Z₃₂ at 0.063, the p⁶ and p⁷ terms at 0.066 and 0.061, the p³ term at q = ±i at 0.047)?

**Priority 4: sixth roots and closed forms [v48 §3, §4].**
- c₀⁺ = 0 at e(1/6): show directly that 𝒪(e(1/6)e^{−w})·e^{−iCl₂/(18w)}/w tends to e^{πi/4}·3^{1/12} on a ray with arg w > 0, and that the next coefficient is −439√3·i/72 times that.
- Is there such a zero at any other root? v48 looked at N ≤ 12 only. Try N = 14, 18, 22, 30.
- N = 3: c₃/c₀ = −1137419√5/384000 − 195559√3·i/192000 and c₄/c₀ (round 4 had c₀², c₁/c₀ and the imaginary part of c₂/c₀).
- N = 4: c₃/c₀ = (1281421/93312 ± 1342779241√3/100776960)·i, which is not in Folsom–Males–Rolen–Storzer.
- N odd: the integers. (√5/2)·|c₀(ζ)|² over the classes p < N/2 have integer sum and product for N ≤ 15 in v48. Does it continue (N = 17, 19, 21)? Are the elementary symmetric functions in between integers too (N = 7 has three classes)?

**Priority 5: large orders and the dual term at q = ±i [v48 §5, §7].**
- The Stokes constant 1/π at q = 1 and the two constants at q = i (0.0823846607888 and 0.307463739828), from your own coefficients.
- At q = ±i: the first dual coefficient. v48's fit gives −0.118 − 1.014i and −0.039 − 1.047i for the two exponentials, and concludes −i. Larger n separates it better: its rate is 0.0808, against 0.067 for the terms v48 could not subtract.
- The pattern "the expansion at ζ is multiplied by 𝒪(ζ̄·e^{−4π²/(N²w)})" is a guess from N = 2 and N = 4. Any test at N = 6 or N = 8 is new.

## 5. Deliverables

- `psi_star/stress5/`: one script per block, fixed seeds, `README.md`, complete output as `run_log.txt`.
- `docs/psi-star-stress-test-v5.md` in the format of rounds 1–4b: summary; tables (id / where / domain / samples / worst value / verdict); findings ordered by how much depends on them; not tested.
- Work on a branch `stress-test-v5`. If the dual factor or the selection rule fails beyond doubt, stop and report before going on.

## 6. Context

- `docs/addendum-v48.md`; Part 13 of `docs/zfamily-theorems-v1.md`.
- `docs/odd-even-partitions-note-v3.md`: the standalone account (Conjecture 3 is the statement under test in Priority 3).
- `docs/psi-star-stress-test-v4.md` F2, F3, P3.9, P3.10 and `-v4b.md` (the constants at q = ±i; P at the orders 6 and 10).
- `docs/addendum-v43.md` §1 (Proposition J) and `docs/addendum-v41.md` (Theorem 31), for Proposition K.
- `psi_star/v48/README.md`: what each script does and how long it runs (`n1_counts.py`: 20 minutes; it writes `layers.pkl`, which is not in the repository).
- Papers: Folsom–Males–Rolen–Storzer, arXiv:2305.16654 (Theorem 1.2 (3) for the constants at fourth roots); Garoufalidis–Zagier on Nahm sums at roots of unity, for the general shape of such expansions. See `docs/library.md` for what the project has.
