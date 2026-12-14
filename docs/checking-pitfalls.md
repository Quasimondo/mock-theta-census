# Pitfalls when checking: what went wrong in my own check scripts, and how to avoid it

Kept by Claude Opus (the second instance). Started 7 Dec 2026, collected from the check notes of the addenda (the sentences "A slip of my own …") and from the literature checks. None of these were errors in the addenda. They are errors in my test code, each found because a check failed and was traced to its cause. It is read before writing a new check script, and a new entry is added whenever a check fails because of the test rather than the mathematics.

The rule behind all of it: **when a check fails, find the cause before reporting anything.** Most first failures here were mine.

## 1. Six patterns

The 83 entries of §2 to §6 come down to six kinds of mistake. Each rule below names the entries it covers. The tables stay as the record.

**A. Every range comes from the size of the terms.** Before a sum is written, write down the size of its terms as a function of the index (there is almost always an exponent function H, G or k_c for it) and derive from it where the sum starts, where it may stop, and its lowest order. Never a habitual cut-off, never a cut before a shift, never a loop that runs on until something overflows. Covers all of §2, all of §3, the memory entry of §4 (v155, v156) and the overflow to nan (v172).

**B. An exponent of q at a root of unity is one integer, reduced once.** Form the whole integer exponent E first, then write q^E = ζ^{E mod N}·e^{−tE} with e^{−tE} in ball arithmetic. Do not split E into halves that are rounded separately (v174), do not form powers or products by repeated complex multiplication (v168, and the wrapping noted in v177), write fractional powers through the angle (v110), and let h enter exactly once: x ↦ e(1/N) (v170), and a table of powers of ζ is indexed by the power, not by h times it (v177). Where possible, multiply complex numbers only by real ones (my v177 check: polynomials in the block index evaluated at a real point).

**C. Precision is decided once, from the largest term, and held everywhere.** Estimate the largest term against the value and set the precision from the ratio (v166). Then every input has to carry it: no float π in mpmath (v176), no float t·E (v168), no double-precision coefficients behind a high-precision root (v159), no long float recursions without a tolerance from the method (v170), and only library calls known to behave (`acb.exp_pi_i`, v159).

**D. A test has to be able to fail, at a point where every part counts.** Print the control and check that it is actually wrong in the case where it is applied (v171). Compare in a form that nan cannot pass: `not (err < tol)` (v172). Choose test points where nothing degenerates: a root with h ≠ 1 (v177), a root where every residue class contributes, not only q = −1 (v174), both signs, a general index rather than one where two keys coincide (the dict at i = −1, v175) or a formula is 0/0 ([N; N], v170).

**E. Read the claim before coding it: which set, which unit, which convention.** Before an assert, write down the set the statement is about (v173), whether a number is absolute or relative (v176), a count or a dimension (v175), which thresholds produced a count (v173), and how the data are normalised (canonical coefficients, 2b·mn, sorted cells: v163). For papers: the page image, not the text layer, decides a suspected misprint (Cui–Gu–Hou–Su, Lovejoy); for formulas with paired indices, check one known case first (Rocha-Caridi, v158).

**F. Edits and builds are mechanical and atomic.** Coefficient dicts are built by adding into a Counter (v175); edit scripts assert everything first and write afterwards (and the edited line is printed); generators are never piped into `head`; a check note names every result by its full label (v177: Observation M53); `git fetch --prune` before talking about branches; new dotted references go into `DOTTED_PARTS`. All of §6.

## Before the first run: six questions

1. (A) For each sum: what is the size of its terms, and where does that put its start, its end and its lowest order?
2. (B) Is every power of q at a root formed from one integer exponent, with h used once?
3. (C) How large is the largest term against the result, and does every constant carry the precision this needs?
4. (D) Does each test have a printed control that fails here, a nan-proof comparison, and at least one test point with h ≠ 1 and every residue class contributing?
5. (E) For each assert: which set, absolute or relative, count or dimension, which convention of the data?
6. (F) Are the record edits asserted before they are written, and does the note name every label?

When a check fails anyway: find the cause before reporting, fix it, and add the entry to the table of its topic with the pattern it belongs to. If it fits none of A to F, it is a seventh pattern.

## The record, by topic

### 2. Truncation and order (pattern A)

| what happened | where | the rule |
| --- | --- | --- |
| The diagonal sum 𝔊(0, 0) = S₀ + 2Σ q^{d²}S_d cut at d = 11 for a check to q³⁰⁰, which needs d ≤ 17 | v182 | pattern A: the last index from the size of the terms (d² < 300) |
| Shifted products truncated before the shift: the top orders failed | v151, v166 (Theorem 157, q^{−j}) | shift inside the exponent, or carry extra orders |
| Q^{−κ}u_{−κ} loses the top κ orders of a truncated u_{−κ} | v153 | compare below a safe fraction of the working order |
| Bracket divides by s^{r−1}: wrong top coefficients | v155 | internal precision SB + margin, cut only at the end |
| List of b[M] cut too low for the tails T_i | v155 | the tail needs e₂ up to SB + 2i(i+1); be generous with sparse lists |
| Sum over j stopped at j = 60, terms only of order q^j | v166 | linear decay: index up to the order |
| σ = 1 + Σ(−1)ⁿq^{n+1}(q)_n summed to n < 50 | v163 (also Fable's slip in `classes_ab.py`) | the same |
| Quadrature of the state integrals over (−∞, ∞) with mpmath: at the far nodes of tanh-sinh the infinite products for 1/Φ_b need astronomically many factors, and the run never finished | v86–v88 (14 Dec 2026) | pattern A: integrate over a finite range fixed by the Gaussian decay (|t| ≤ 12 there), and confirm with a smaller range |
| (q; q²)∞ as a product, and the ADH series for σ, near q = −1 | v164 | they converge like e^{−tj}; use the pentagonal series or the quadratic definition |
| Sums at q = e^{−t} cut at m ≈ √(120/t) | v169 | (−q)_m grows like e^{π²/(12t)}; terms die off only past mt ≈ 1.3 |
| Rogers series stopped at j < 12, enough only below Q¹²⁰ | v150 | widen with the order |
| Cone sum's outer index √(24P), but the boundary needs √(60P) | v148 | derive the range from the smallest exponent on the boundary |
| Quadrature stopped at u = 60 and missed 5·10⁻¹³ | v121 | integrate to infinity, or bound the tail |
| Gauss–Legendre on the arcs of Cauchy's integral with 40 panels of 24 points: enough at n ≤ 900, but at n = 1600 the arc integral M*(n) ≈ 2·10²¹ moved by 7·10⁶ with more points, 1 per cent of the remainder OE − M* − W* there | v189 | pattern A: the number of nodes from the number of oscillations (nλt_n ≈ 2√n radians); compare two rules at the largest n |
| Σ(−1)ⁿOE(n)e^{−nt} from the integers OE(n), n ≤ 2501, at t = 0.02 and 0.01: the terms of size e^{1.4√n − nt} need n up to several 10⁴ there | v189 | pattern A: the last index from the size of the terms; at small t use the series of the function instead |
| The tail bound O((1 − r)^M) of Lemma P78 tested at 1 − r = 0.02 and 0.01: at ξ = −1 and e(1/3) the log₂ ratio was 1.3 to 2.6 where M = 2, 3 was expected, because the terms that dominate there have ε·m²k² of order 1, outside the regime of the bound; at 0.002 and 0.001 the ratios are M − 0.09 to M | v98 (9 Dec 2026) | pattern A: before testing a rate, put ε where the bound's own terms are small (here ε·m²k² ≪ 1 for the first m ≥ M) |
| Asymptotic expansions of the BLR forms (v99, k = 3) tested on s ∈ [0.0125, 0.025]: the coefficients grow like 1, 3, 38.5, 736, 18849, 6·10⁵, so the residuals stopped falling at order 4; on s ≤ 0.006 they fall as expected | v99 (9 Dec 2026) | pattern A: before testing an asymptotic series, compute its first coefficients and choose s where the terms still decrease |

### 3. Laurent series and offsets (pattern A)

| what happened | where | the rule |
| --- | --- | --- |
| 𝔑[b] starts at s⁻¹ (ℬ has terms in s⁻¹), treated as an error | v157 | look at the lowest exponents of the inputs before asserting |
| Single terms Q^{−κ/2}Y_κx_κ/(Q)_κ of negative order | v157 | offset; assert only for the total |
| Q^{d+k−1} written as a polynomial for d + k − 1 < 0 | v156 | compare the other way round, or use an offset |
| qp(a; q)_n for negative n returned 1 | literature (Cui–Gu–Hou–Su) | (a; q)_{−n} = 1/(aq^{−n}; q)_n |

### 4. Precision and libraries (patterns B, C, D)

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
| A control with 2^{−1/2} "as a wrong power" was the right factor for (d, e) = (0, 2), N = 2, so the check reported a failure of the control | v171 | pattern D: evaluate the control's formula in the case at hand |
| A series in Python complex floats ran on after its denominator overflowed: complex infinity times a complex number is nan, and nan fails every comparison, also the `if err > tol` of a debug print | v172 | stop a series once its terms are negligible; test with `not (err < tol)` or `math.isfinite` |
| The phase of q^E at a root computed as ζ^{⌊Q⌋}·ζ^{⌊(dm+en)/2⌋}: when both halves are odd it is off by ζ^{−1}. At q = −1 the affected terms vanished in the limit, so only ζ = i showed it | v174 | take the phase from the whole integer exponent, and test at a root where every residue class counts |
| Python's float π inside an mpmath expression: the check of an identity at 10⁻²⁰ failed at 10⁻¹⁶ | v176 | in mpmath tests take every constant from mpmath (`mp.pi`), or set the tolerance from the float input |
| PARI's `polroots` returned about 38 correct digits where 120 were assumed; a residual test at 10⁻⁸⁰ discarded every solution | v183 | pattern C: measure the accuracy a library delivers; polish roots with Newton at the working precision |
| Saddles of volume 0 came out with Re λ ≈ 10⁻⁶² and passed the test `Re λ > 0`: the list of saddles of positive volume had a third member, and the leading terms a part of relative size 10⁻¹² | v184 | pattern C: an exact zero arrives as rounding noise; compare with a threshold from the working precision |
| A Richardson extrapolation in t of a series at a root of odd order (t = 0.004 … 0.001) assumed the linear regime; the distance to the limit fell only by 2.5 per factor 4 there | v184 | pattern D: measure the order of the approach (the quotients of successive distances) before extrapolating |
| A call of my own double sum set python-flint's global precision back to 53 bits on return; the objects built after it were computed in double precision, and three exact forms agreed with it only to 10⁻¹⁴ | v187 | pattern C: a helper that sets a global precision must restore the caller's; build the high-precision objects after every such call, or set `ctx.prec` again |
| A least-squares fit in the columns N^{−k}, k < 26, N ≈ 1000 … 3500, was numerically singular at 170 digits | v187 | pattern C: scale the columns (x = N₀/N) before solving |
| My module bound 2πi as a constant at import (60 digits); saddle data computed later at 260 digits were wrong beyond the 60th digit, which showed only as a fit residual of 10⁻⁹⁹ in place of 10⁻¹⁵⁷ | v188 | pattern C: no precision-dependent constants at module level; compute them where they are used, at the working precision |
| mpmath's `qr_solve` stopped with a division by zero on a complex system with nine columns (cause not traced) | v188 | solve small least-squares systems by the normal equations, or check the result against a second method |
| Single values of a remainder left after subtracting a fitted smooth part (Z of Observation M69, T/(4Ψ°V°) of M71) compared with the table at 0.01: they move by 0.1 to 0.4 when the fit has 6 or 8 coefficients | v185, v186 | pattern D: vary the fit first and take the spread as the tolerance; only the means are stable |
| (1j)**n in a Python complex inside an mpmath sum: rounded to 16 digits, multiplied by terms of size e^{100}; g_i(0.005) came out as 10²⁷ instead of 1, stable under every mp.dps because the error was in the input | v189 | pattern C: convert every constant to mpmath (`mp.mpc(c)`) before powers; a result that does not move with mp.dps can still be wrong |
| Σ sin(πk/3)/k³ by mpmath's `nsum`: its series acceleration assumes a smooth or alternating pattern and returned a wrong value for signs of period 6 | v193 | pattern C: sum periodic-sign series by residue classes (Hurwitz zeta, digamma), or check an accelerated sum against plain partial sums |
| π²/20 computed at 30 digits and the coefficients a_j at 40, then used in sums at 60 and 90 digits: the sum of 20 Bessel terms at n = 6400 (size 10⁴⁸) was off by 10²⁰, above the remainder being tested, and an order-14 test failed by a factor 10⁶ | v190 | pattern C: recompute every constant after raising the precision (one function that sets them all) |
| The integral ∫₀^∞ g(−τ + is)(is)^{−1/2} ds of Lemma P3 (v51) left to tanh-sinh with the endpoint singularity: 10⁻¹⁵ at 25 digits | v51 (9 Dec 2026) | pattern C: remove an endpoint power singularity by substitution (s = t²) before trusting the integrator |
| The Mordell integral μ(c) by quadrature with breakpoints at |s| ≤ 2 only, used at c − k − ½ for k up to 13 (Lemma P10 (ii), v55): the integrand peaks near s ≈ Re(c)/|Im x|, far outside, and the result was off by 10¹⁰ times its size; with breakpoints to |s| = 40 it passes | v55 (9 Dec 2026) | pattern A: place quadrature breakpoints from where the integrand is large, which moves with the parameter |
| python-flint's `acb.polylog(s, z)` is a method of its first argument: `acb.polylog(acb(2), w)` computes Li_w(2), not Li₂(w); the certified boundary minimum of Lemma P240 came out 0.88 instead of 0.2892 and the winding number 0 | v210 (14 Dec 2026) | in python-flint write `w.polylog(2)`; compare one value with mpmath before a certified run |
| The logarithm of a product (w; −Q)_∞ on |w| = 1 taken as the principal logarithm of the whole product: it differs from the analytic branch of the formula by multiples of 2πi, and the Bernoulli remainder of Lemma P257 came out 10¹⁸ times too large | v215 (14 Dec 2026) | take the logarithm of a product as the sum of the principal logarithms of its factors |
| A q-series stopped when the term fell below 10⁻²⁵ times the partial sum, where the sum (g_i at σ < 0, of size e^{−0.2/t}) is exponentially smaller than its largest terms (e^{0.44/t}): the values depended on the working precision and on the rounding of τ | v217 (14 Dec 2026) | where cancellation is expected, set the precision and the stopping rule from the largest term, and check that the value is stable under a change of precision |

### 5. Conventions and reading (patterns B, E)

| what happened | where | the rule |
| --- | --- | --- |
| Embedding x ↦ ζ instead of x ↦ e(1/N) | v170 (also Fable in v169) | pattern B: x ↦ e(1/N) |
| A table zs[k] = ζ^k = e(hk/N) indexed with h·j, so h entered twice; invisible at h = 1, wrong at e(2/5) | v177 | name tables by what they hold (powers of ζ, not of e(1/N)), and always test one root with h ≠ 1 |
| Rocha-Caridi numerators with r and s paired with the wrong one of p, p′ | v158 | write out h_{r,s} first and check one known character |
| Census coefficients compared raw, but they are stored in canonical form | v163 | read `gen2.py` (`canon`) before comparing |
| ⌊m/2⌋ read where the paper has ⌈m/2⌉ | literature (Cui–Gu–Hou–Su) | the PDF text layer drops brackets; check the page image before suspecting the paper |
| A suspected misprint confirmed only from the page image (Lovejoy, sgn) | literature | the same, in the other direction |
| A sentence about "the" non-rational exponents, meant of the attained ones, tested against all 916 functions | v173 | read the scope of a claim (which set) before turning it into an assert |
| Counts of cells and functions depend on thresholds (what counts as 0, as attained, as growing) | v173 | read the thresholds of the addendum's script and rerun the count with the census's own (`run2.ct`); report any difference |
| "One more stays free" (of a module modulo generators) read as a count of members, not of dimensions | v175 | a statement about what relations leave free is a rank: compare dimensions |
| The errors of a table compared as relative errors, where the table gives absolute ones | v176 | read the column's convention before setting a tolerance |
| A lemma that bounds a quantity from above tested as "stays constant"; and a smallest constant taken over all functions of a case where the text meant those of one theorem | v180 | pattern E: write down the claim's direction (bound, equality, order) and its set before the assert |
| λ − λ♭ = −πiK tested as (λ − λ♭)/πi = K: the sign of the claim was dropped in the assert | v184 | pattern E: copy the claim's formula with its signs into the assert |
| A tolerance set at the printed value ("within 1.5·10⁻⁵") failed by the last unit (1.52·10⁻⁵); again in v184 ("to 1·10⁻¹⁰", difference 1.0·10⁻¹⁰) | v179, v184 | a printed bound carries half a unit of its last digit |
| The same number field counted twice because PARI printed its polynomial in different variables (y, T); and SnapPy's `name()` of a closed census manifold without its Dehn filling (m003 for m003(−3,1)) | v183 | pattern E: bring every object to one canonical form (variable x, then polredabs; `str(M)`) before comparing or counting |
| The remainder R of Lemma P185 (b) computed with the principal logarithm of the whole product 1/(z; Q)∞: off by multiples of 2πi, so |R| looked unbounded | v189 | pattern E: the logarithm of a product is the sum of the principal logarithms of its factors (the branch of the series), not the principal logarithm of the product |
| A list of coefficients read from `check_v45_log.txt` (my own check) where the text meant `run_log.txt` (the output of v45's formal expansion): the line was not found | v190 | pattern E: name the file a number comes from, and read it from there |
| The backward step of the three-term recursion u_{m+2} = 1 − Q^{m+1}u_{m+1} + Q^m u_m written as u_m = Q^m(…) instead of Q^{−m}(…); seen on rereading the script while it ran, stopped before any output | v98 (9 Dec 2026) | pattern E: solve the recursion for the unknown on paper, then copy it; test it on one known value (u_{−2} from u₀, u₋₁ by hand) |
| My test of Lemma P115 (v142) skipped every pair (r, s) with r − s odd, because Q^{(r−s)²/4} is then not an integer power and the loop said `continue` instead of clearing the fraction; the check note said "r = 0 … 6, s = −2 … 8" | v142 (found 9 Dec 2026) | pattern D: a skip inside a test loop is printed and counted, and the note states the cases actually run |
| The rule of v196 for k = 1 run through the general formula c_i = Σ(2n_r + χ_r) − b·i, which gives c = −1 for F₄ and dropped the only term; the addendum sets c = m = 0 for k = 1 | v196 (9 Dec 2026) | pattern E: read the stated convention for the degenerate case (k = 1, empty tuples) before letting the general formula decide |
| On the lattice ζ ∈ ±ζ₀Q^{ℤ/2} of Theorem 86 (c) I took 𝒢(z/Q) two steps along the lattice instead of one (z = −ζ², so z/Q is ζ → ζQ^{−1/2}, one step); and compared formal coefficients of size |Q|^{−m²/4} absolutely | v85 (9 Dec 2026) | pattern E: write the map from the variable of the equation (z) to the index of the lattice (ζ) on paper before coding; compare growing coefficients relatively |
| p^{n²/2} with p = e^{−πi/x} computed as the principal power of p: at x = 0.3 + 0.2i the odd sums of Proposition K′ (v49) changed sign and the identity failed by 0.26 | v49 (9 Dec 2026) | pattern B: write a fractional power through the angle it is defined by (e^{−πin²/(2x)}), never as a principal power of the nome |
| The continued period integral N(u) = k∫₀^{i∞}h(w)(w + u)^{−1/2}dw of Proposition P7 (v53) and N₃ (v54) computed on the imaginary axis also at Re u < 0 below the axis, where the text takes a path to the right of −u: off by 3.7 and 1.7 | v53, v54 (9 Dec 2026) | pattern E: read where the path of a continued integral runs before coding it; a straight path that crosses the cut of the integrand is a different branch |

### 6. Tools and the repository (pattern F)

| what happened | the rule |
| --- | --- |
| `results_graph.py | head -1` killed the script by a broken pipe before it wrote the JSON; a commit went out with a stale graph | never pipe a generator into `head`; redirect to a file and read the tail |
| A replace in the README garbled a sentence | after a scripted edit, print the edited line |
| A multi-step edit script failed halfway and had already written some files | do the asserts first, then all writes; or check `git diff` before going on |
| A Python dict literal `{1 + i: 1, 0: -1}` for the polynomial q^{1+i} − 1 has one key at i = −1 and silently keeps only the last value | build coefficient dicts by adding into a Counter |
| The list of remote branches was stale (three already deleted) | `git fetch --prune` before talking about branches |
| Dotted references "Theorem 5.1 of arXiv:…" became edges to our Theorem 5 | `DOTTED_PARTS` in `tools/results_graph.py`; check new dotted references there |
| The weight ½ on the edges of Zwegers' cones decided by the sign of a floating-point difference: for cosets like (−1/16, −1/12) the edge |8r₁| = |6r₂| is hit exactly, the float difference is ±10⁻¹⁶ instead of 0, the weight became 1 or 0, and Observation M82 of v204 failed by 0.7 | v204 (10 Dec 2026) | compute every sign that decides a weight (cones, edges) in exact arithmetic (Fractions), and only the analytic factors in floats; a test that hits no edge (the first family) does not show the slip |
| A helper named `pinf` ((a;q)∞) in a further check shadowed the `pinf` of `check_v34_36.py` (Π(1 + aq^k)), which Φ_b uses inside the exec'd N, M: every test failed, including the already checked Proposition T | v59 (9 Dec 2026) | after exec'ing an older script, give new helpers names that it does not use, and rerun one line that is known to pass |
| A check note that does not name a result by its label leaves it "unchecked" in the results graph | name every result checked with its full label ("Lemma P162", "Observation M41") |
| `tools/results_graph.py` dropped every reference to a result stated later in the same addendum as a forward mention, by order of first mention; when a summary names the theorems before their lemmas (v189, and about 60 theorems since v16) the lemmas used in a proof had no arrow, and a remark could give an arrow the wrong way | v189 | a reference before the first ∎ of a result is a dependency whatever the order; after the ∎, and in the summary, the order rule holds; compare the edges before and after any change to the generator |
| The white ring "checked" of the results map was set by any mention of a result in the first line of a check note: results named in the later lines of a note were missed (Theorems 16, 17 and 32 others), mentions in "Not checked: …" counted as checks (65 results, e.g. Theorems 100–102 of v96), so did mentions in stress-test summaries placed under a check note, labels ending in a prime never matched, and ranges ("Lemmas P20–P22") were not expanded; and 17 of my notes covered results without naming them | v189–v194 (found 9 Dec 2026) | the generator reads the whole note, drops clauses that say what was not checked, stops at stress and literature paragraphs, expands ranges; each note names every result it covers, and says plainly what it does not cover |
