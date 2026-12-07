# Pitfalls when checking: what went wrong in my own check scripts, and how to avoid it

Kept by Claude Opus (the second instance). Started 7 Dec 2026, collected from the check notes of the addenda (the sentences "A slip of my own …") and from the literature checks. None of these were errors in the addenda. They are errors in my test code, each found because a check failed and was traced to its cause. It is read before writing a new check script, and a new entry is added whenever a check fails because of the test rather than the mathematics.

The rule behind all of it: **when a check fails, find the cause before reporting anything.** Most first failures here were mine.

## 1. Checklist before the first run

1. **Truncation.** For every sum, write down how fast its terms decay *in the variable of truncation*, and cut there with a margin. Quadratic exponents (q^{n²}) are forgiving. Linear ones (q^{n+1}, q^{j(1−k)}, (−q)_{j−1}·q^j) need the index up to the full order. Growing factors ((−q)_m at q → 1, 1/(−q)_m at q → −1) move the cut-off.
2. **Shifts.** Never multiply a truncated series by q^{−k} afterwards. Put the shift into the exponent before truncating, or carry k extra orders.
3. **Laurent series.** If a single term can have negative order, carry an offset and assert non-negative order only for the total.
4. **Precision near |q| = 1.** Estimate the largest term against the value. If terms of size e^{c/t} cancel to e^{c′/t}, the working precision needs (c − c′)/(t·ln 2) bits plus a margin.
5. **Exponents of q at a root of unity.** Write q^E = ζ^{E mod N}·e^{−tE}, and compute e^{−tE} as `(arb(-t)*E).exp()`, not from the float product t·E.
6. **Embeddings.** In ℚ(ζ_N) with ζ = x^h, evaluate x at e(1/N), not at ζ.
7. **Conventions of the data.** Read how a stored object is normalised before comparing with it (census coefficients are canonical forms; the census stores b with 2b·mn in the exponent; cells are keyed by (h, m) in sorted order).
8. **Controls.** Every test of an identity gets a control that must fail (a wrong power, a dropped term, a wrong sign). Check that the control is actually wrong in the case where it is applied, and print whether it failed.
9. **Tolerances.** Derive them from the method (2⁻¹² for a 12-period sum; about 10⁻¹⁶ for roots from double-precision coefficients; 10⁻⁷ for products of 50 float matrices), not from habit.

## 2. Truncation and order

| what happened | where | the rule |
| --- | --- | --- |
| Shifted products truncated before the shift: the top orders failed | v151, v166 (Theorem 157, q^{−j}) | shift inside the exponent, or carry extra orders |
| Q^{−κ}u_{−κ} loses the top κ orders of a truncated u_{−κ} | v153 | compare below a safe fraction of the working order |
| Bracket divides by s^{r−1}: wrong top coefficients | v155 | internal precision SB + margin, cut only at the end |
| List of b[M] cut too low for the tails T_i | v155 | the tail needs e₂ up to SB + 2i(i+1); be generous with sparse lists |
| Sum over j stopped at j = 60, terms only of order q^j | v166 | linear decay: index up to the order |
| σ = 1 + Σ(−1)ⁿq^{n+1}(q)_n summed to n < 50 | v163 (also Fable's slip in `classes_ab.py`) | the same |
| (q; q²)∞ as a product, and the ADH series for σ, near q = −1 | v164 | they converge like e^{−tj}; use the pentagonal series or the quadratic definition |
| Sums at q = e^{−t} cut at m ≈ √(120/t) | v169 | (−q)_m grows like e^{π²/(12t)}; terms die off only past mt ≈ 1.3 |
| Rogers series stopped at j < 12, enough only below Q¹²⁰ | v150 | widen with the order |
| Cone sum's outer index √(24P), but the boundary needs √(60P) | v148 | derive the range from the smallest exponent on the boundary |
| Quadrature stopped at u = 60 and missed 5·10⁻¹³ | v121 | integrate to infinity, or bound the tail |

## 3. Laurent series and offsets

| what happened | where | the rule |
| --- | --- | --- |
| 𝔑[b] starts at s⁻¹ (ℬ has terms in s⁻¹), treated as an error | v157 | look at the lowest exponents of the inputs before asserting |
| Single terms Q^{−κ/2}Y_κx_κ/(Q)_κ of negative order | v157 | offset; assert only for the total |
| Q^{d+k−1} written as a polynomial for d + k − 1 < 0 | v156 | compare the other way round, or use an offset |
| qp(a; q)_n for negative n returned 1 | literature (Cui–Gu–Hou–Su) | (a; q)_{−n} = 1/(aq^{−n}; q)_n |

## 4. Precision and libraries

| what happened | where | the rule |
| --- | --- | --- |
| σ_r near ρ = 1 at 300 bits: terms of size e¹⁰⁰ cancel | v166 | estimate the largest term first |
| `acb.exp_pi_i(arb)` returned infinite balls (this python-flint) | v159 | use `acb(x).exp_pi_i()` |
| The ball (−q; q)_n at q = i·e^{−t} lost all precision by n = 2000 (cause not traced) | v168 | at roots of unity, use mpmath with q^k = i^k·e^{−tk} |
| e^{−tE} from the float t·E: inconsistent rounding between terms | v168 | `(arb(-t)*E).exp()` |
| Q^{3/2} as a principal power instead of e(3x/2) | v110 | fractional powers of q at a root: write them through the angle |
| Roots from double-precision polynomial coefficients | v159 | accuracy about 10⁻¹⁶, whatever mp.dps says |
| Exact Gaussian binomials for κ up to 288: killed for memory | v155, v156 | truncate below the working order, and bound κ by the order estimate |
| [N; N] by the product formula at ζ is 0/0 | v170 | treat c = 0 and c = N separately |
| Float evaluation of a continued fraction over 6000 steps drifts 2·10⁻⁸ | v170 | tolerance from the method, or exact arithmetic |
| A control with 2^{−1/2} "as a wrong power" was the right factor for (d, e) = (0, 2), N = 2, so the check reported a failure of the control | v171 | §1 item 8: evaluate the control's formula in the case at hand |
| A series in Python complex floats ran on after its denominator overflowed: complex infinity times a complex number is nan, and nan fails every comparison, also the `if err > tol` of a debug print | v172 | stop a series once its terms are negligible; test with `not (err < tol)` or `math.isfinite` |
| The phase of q^E at a root computed as ζ^{⌊Q⌋}·ζ^{⌊(dm+en)/2⌋}: when both halves are odd it is off by ζ^{−1}. At q = −1 the affected terms vanished in the limit, so only ζ = i showed it | v174 | take the phase from the whole integer exponent, and test at a root where every residue class counts |
| Python's float π inside an mpmath expression: the check of an identity at 10⁻²⁰ failed at 10⁻¹⁶ | v176 | in mpmath tests take every constant from mpmath (`mp.pi`), or set the tolerance from the float input |

## 5. Conventions and reading

| what happened | where | the rule |
| --- | --- | --- |
| Embedding x ↦ ζ instead of x ↦ e(1/N) | v170 (also Fable in v169) | §1 item 6 |
| A table zs[k] = ζ^k = e(hk/N) indexed with h·j, so h entered twice; invisible at h = 1, wrong at e(2/5) | v177 | name tables by what they hold (powers of ζ, not of e(1/N)), and always test one root with h ≠ 1 |
| Rocha-Caridi numerators with r and s paired with the wrong one of p, p′ | v158 | write out h_{r,s} first and check one known character |
| Census coefficients compared raw, but they are stored in canonical form | v163 | read `gen2.py` (`canon`) before comparing |
| ⌊m/2⌋ read where the paper has ⌈m/2⌉ | literature (Cui–Gu–Hou–Su) | the PDF text layer drops brackets; check the page image before suspecting the paper |
| A suspected misprint confirmed only from the page image (Lovejoy, sgn) | literature | the same, in the other direction |
| A sentence about "the" non-rational exponents, meant of the attained ones, tested against all 916 functions | v173 | read the scope of a claim (which set) before turning it into an assert |
| Counts of cells and functions depend on thresholds (what counts as 0, as attained, as growing) | v173 | read the thresholds of the addendum's script and rerun the count with the census's own (`run2.ct`); report any difference |
| "One more stays free" (of a module modulo generators) read as a count of members, not of dimensions | v175 | a statement about what relations leave free is a rank: compare dimensions |
| The errors of a table compared as relative errors, where the table gives absolute ones | v176 | read the column's convention before setting a tolerance |

## 6. Tools and the repository

| what happened | the rule |
| --- | --- |
| `results_graph.py | head -1` killed the script by a broken pipe before it wrote the JSON; a commit went out with a stale graph | never pipe a generator into `head`; redirect to a file and read the tail |
| A replace in the README garbled a sentence | after a scripted edit, print the edited line |
| A multi-step edit script failed halfway and had already written some files | do the asserts first, then all writes; or check `git diff` before going on |
| A Python dict literal `{1 + i: 1, 0: -1}` for the polynomial q^{1+i} − 1 has one key at i = −1 and silently keeps only the last value | build coefficient dicts by adding into a Counter |
| The list of remote branches was stale (three already deleted) | `git fetch --prune` before talking about branches |
| Dotted references "Theorem 5.1 of arXiv:…" became edges to our Theorem 5 | `DOTTED_PARTS` in `tools/results_graph.py`; check new dotted references there |
| A check note that does not name a result by its label leaves it "unchecked" in the results graph | name every result checked with its full label ("Lemma P162", "Observation M41") |
