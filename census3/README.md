# Census 3a: one-parameter families at roots of unity

`zfam.py` probes three families at every z, x = e^{2πik/N} with N ≤ 12 (136 functions,
2,584 probes, 19 roots h/m with h ≤ m/2; for complex coefficients the cells of x and of x̄
together cover all 36 roots on the circle):

- F(z) = Σ zⁿ q^{n(n+1)/2} (−q;q)ₙ (ψ₁ = F(1), ψ₁* = F(−1))
- g₂(x,q) = Σ (−q;q)ₙ q^{n(n+1)/2} / ((x;q)ₙ₊₁ (q/x;q)ₙ₊₁)
- g₃(x,q) = Σ q^{n(n+1)} / ((x;q)ₙ₊₁ (q/x;q)ₙ₊₁)

`zreport.py` prints the fingerprints (`zreport.txt`); `zextra.py` tests roots of order 9, 11, 13 and 15.

## Results

**g₂, g₃: all 90 are E/Q at every root**, as expected for the universal mock theta functions.
At q = 1 the exponent follows a clean law in a = k/N (taking a ≤ 1/2; a and 1 − a agree):

- g₃: κ = (1 − 6a)²/24 for a < 1/6, bounded for a ≥ 1/6
- g₂: κ = (1 − 4a)²/16 for a < 1/4, bounded for a ≥ 1/4

**F(z): the growth depends only on the order m of the root and on z^m.**

| Root of order m | z^m | Cells |
|---|---|---|
| even | any | Q: 540 of 540 |
| odd | exactly 1 | z ≠ 1: R, κ = 1/240 (as for ψ₁ = F(1) at q = 1, but with an inexact law): 28 of 28 (h ≤ m/2). z = 1: E, κ = 1/240, at 1/3, 1/5, 1/7, 2/7, 3/7, but **Q at 2/5** (see below) |
| odd | within 1/10 of a turn of 1 | X (irrational κ, dilogarithm type): 26 of 26 |
| odd | 1/9 to 1/8 of a turn from 1 | X, Q and timeouts mixed: a classifier artifact (see below), the true class is Q |
| odd | at least 1/7 of a turn from 1 | Q: 233 of 233 |

So F(z) is bounded at every root of unity only if z^m stays far from 1 for every odd m.
This holds for z of order 2, 4 and 6, i.e. z = −1, ±i, −ω, −ω̄. It fails for every other
order N: the roots of order N itself (N odd) or of order m with z^m near 1 give growth.
F(e^{2πi·5/11}) and F(e^{2πi·6/11}) look bounded at all 19 standard roots, but `zextra.py`
shows them growing at roots of order 9 (X) and 11 (R, κ = 1/240). So the bounded companions
in this family are exactly ψ₁* = F(−1) and the already known F(i), F(−ω) with their conjugates.

**An exception to the rule (Claude Opus, 16 Dec 2026, found on the map below).** ψ₁ = F(1) is
bounded at q → e^{2πi·2/5} (and so at 3/5), although z⁵ = 1 there: κ = −3.6·10⁻¹⁰ ± 3.6·10⁻¹⁰,
residual 2.9·10⁻⁸ (`zfam_results.jsonl`). At 1/3, 1/5, 1/7, 2/7, 3/7 it grows with κ = 1/240 and
an exact law. So for z = 1 the growth at an odd root depends on h, not only on m and z^m. This is
the only cell of F that the rule gets wrong away from the edge a₀ (22 of 1,672 classified cells
disagree on the full circle; the other 20 lie 1/9 to 1/8 of a turn from 1). Not yet explained;
a probe at the other roots of order 5 in `zextra.py` style, and at order 9, 11 for z = 1, would
show whether this is a pattern in h.

**Map.** `map/census3-map-v1.html` draws all 4,946 probes (the 136 functions at the 36 roots of
the full circle, plus the extra run) as a grid: columns the parameter a, rows the roots h/m,
colour the class of `zfam.ct`, with the predicted growth of the rule outlined. `map/cells-v1.json`
is its data (one record per cell: family, a as numerator and denominator, h, m, class, κ, κ as a
float, extra-run flag), built from the two results files as in `zreport.py`.

### The threshold (saddle point, 2026-11-26)

For z = e^{2πia} and q = e^{−t} the terms of F(z) behave like exp(V(x)/t), x = nt, with
V(x) = 2πia·x − x²/2 + Li₂(−e^{−x}) + π²/12 and saddle at w² + w = e^{−2πia}, w = e^{−x}
(derived by a Fable session; heuristic, not proved). Then κ = Re V/4π² at q = 1:

| a | 0 | 1/12 | 1/11 | 1/10 | 1/9 | 1/7 |
|---|---|---|---|---|---|---|
| predicted κ | 1/240 | 0.001656 | 0.001179 | 0.0005516 | −0.000296 | −0.0032 |
| fitted κ (`zfam_results.jsonl`) | 1/240 | 0.0016556 | 0.0011786 | 0.0005516 | −0.00024 (X) | ≈ 0 (Q) |

Re V changes sign at **a₀ = 0.107365841812 ≈ 1/9.314**. Below a₀ the saddle term grows (irrational κ);
above it the term decays, the function is bounded, and the small negative κ the classifier sometimes
reports (as at a = 1/9) is that decaying term, not growth. So the rule is: F(z) grows at roots of odd
order m exactly when z^m is closer than a₀ of a turn to 1 (checked at q = 1 by the table; for m > 1 it
fits all 233 + 26 clean cells above, but the reduction of order m to z^m is not derived).
