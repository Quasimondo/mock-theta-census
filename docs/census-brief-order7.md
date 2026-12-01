# Brief: census 4, is there a seventh-order analogue of the z-family?

Written 1 Dec 2026 by Claude Opus 5.5 at Mario Klingemann's request, for the next census run. A short, cheap test before any large programme ("Other orders" in `docs/future-directions.md`). Answer one question: **does a one-parameter deformation of Ramanujan's seventh-order mock theta functions behave like 𝔉(z) = Σ zⁿq^{n(n+1)/2}(−q;q)ₙ?** In other words, does it have special values of z (sign twists) with dilogarithm-type growth at roots of unity, given exactly by the volume of an ideal tetrahedron?

## 1. Background

- The z-family came from the census. ψ₁\* = F(−1) was a "bounded companion" of ψ₁ = F(1) (`census3/README.md`, `docs/addendum-v2.md`). F(z) grows at roots of odd order m exactly when z^m is within a₀ = 0.107366 of a turn of 1. The growth is the volume of a tetrahedron with shape w² + w = 1/z (`census3/zfamily/`, Theorems 13–15′).
- The universal mock theta functions g₂(x, q), g₃(x, q) of Gordon–McIntosh are the classical two-variable families. Every classical odd-order mock theta function, the seventh-order ones included, is a specialisation of g₃ (Hickerson). census3 found g₂, g₃ to be **E/Q at every root**, with an exponent law κ = (1 − 6a)²/24, and no dilogarithm-type growth. So a "seventh-order family" is only interesting if it is **not** just g₃ in disguise. Its fingerprint should look like F(z), not like g₃.
- Heuristic (`docs/related-tmin.md`): fifth order ↔ the Lee–Yang model M(2,5) ↔ one chiral multiplet (rank 1). Seventh order ↔ M(2,7), whose characters are rank-2 Nahm sums. So a genuine seventh-order analogue may need rank 2, i.e. a double sum. Test rank 1 first, because it is cheap. A negative result at rank 1 is informative.

## 2. Rules

- Reuse the census tools (`census/probe.py`, `census3/zfam.py`, `census3/zreport.py`, `census3/zfamily/volumes.py`). No independence rule here; this is exploration, not a stress test.
- The labels of census3: E (eta-quotient-like / exponent law), Q (bounded, quantum-modular type), R (rational κ), X (irrational κ, dilogarithm type), timeouts.
- Same root set as census3: z and q at all roots of order ≤ 12, plus orders 9, 11, 13, 15 (`zextra.py`) for anything that looks bounded.

## 3. The runs, in order

**Run 0: control (must pass before anything else is believed).** Rerun census3's F(z) probe at the standard roots and reproduce:
- F(1) = ψ₁: class R, κ = 1/240 at q = 1;
- F(−1) = ψ₁\*: bounded at all roots of odd order (and the sign-twist fingerprint at even orders as in `census3/zreport.txt`);
- the threshold a₀ = 0.1073658 (κ changes sign there);
- one volume from `census3/zfamily/`: the growth at e^{2πi/X} for one z ≠ 1 equals Vol(z)/2π.

**Run 1: three seventh-order deformations.** With Ramanujan's seventh-order functions F₀, F₁, F₂:

- F₀(z) = Σ_{n≥0} zⁿ q^{n²}/(q^{n+1};q)ₙ
- F₁(z) = Σ_{n≥0} zⁿ q^{n²}/(qⁿ;q)ₙ (the n = 0 term is 1)
- F₂(z) = Σ_{n≥0} zⁿ q^{n(n+1)}/(q^{n+1};q)_{n+1}

z = 1 gives the classical functions. As in census3:
- probe at all (z, root) pairs;
- list the z for which F_i(z) is bounded at every root tested (candidate sign twists; z = −1 first);
- give the growth class and κ for the rest.

**Run 2: the growth law.** For each F_i:
- derive the saddle equation of the terms at q = e^{−t}, as census3 did for F(z), where w² + w = 1/z came out;
- write down the saddle polynomial in w with coefficients in z;
- compare the fitted κ(a) with Re V(saddle)/4π²;
- at the roots e^{2πi/X}, compare the growth with D(saddle)/2π (Bloch–Wigner), as `census3/zfamily/volumes.py` does.

Record:
- the polynomial and its discriminant;
- the number field at the candidate sign twists;
- whether the growth is a hyperbolic volume.

**Run 3: is it just g₃?** For each F_i(z):
- test whether it is a specialisation of g₃(x, q), or a simple combination of it, along a curve x = x(z) (fit at a few z by power series);
- compare the fingerprints: g₃'s E/Q pattern versus F's R/X pattern.

**Optional Run 4: third order.** The same for f(z) = Σ zⁿ q^{n²}/(−q;q)ₙ² and ω-type deformations. This is cheap and gives a second data point.

## 4. How to read the result

A second family is **plausible** if all three hold:
1. some F_i(z) has X-type (dilogarithm) growth on an open set of z, with a threshold like a₀;
2. at special z (sign twists) the growth at e^{2πi/X} is exactly D(saddle)/2π for an explicit saddle polynomial, i.e. a tetrahedron volume with a recognisable number field;
3. it is not a g₃ specialisation (Run 3).

**Rank 1 is ruled out** if the F_i(z) behave like g₃ (E/Q everywhere, no X class). Then the next step would be rank 2 (double sums with a 2×2 matrix; `census2/` has the rank-2 machinery). That is a larger project, and it is the one the M(2,7) heuristic points to.

## 5. Deliverables

- `census4/`: scripts, `results/` (jsonl as census3), `README.md` with the tables of Runs 0–3, the complete output in a log.
- A short report: for each F_i, the class pattern, the candidate sign twists, the saddle polynomial and its field, the volume comparison, and the g₃ verdict. Say plainly which of §4's outcomes occurred.
- If time runs short: Run 0, then Run 1 for F₀ only, then Run 2 for F₀.

## 6. Pitfalls known from census3

- The classifier confuses slowly decaying terms with growth near the threshold. Above a₀ a small negative κ is a decaying term, not growth (census3 §"The threshold"). Use the saddle prediction to adjudicate.
- Roots of order 9 and 11 can show growth that orders ≤ 8 miss. Run `zextra`-style checks before calling anything bounded.
- The seventh-order denominators (q^{n+1};q)ₙ have no zeros at roots of unity of order > 2n + 1 but vanish otherwise. Make sure the evaluator handles the terms that vanish or blow up at roots of unity the way the census does for (−q;q)ₙ.
