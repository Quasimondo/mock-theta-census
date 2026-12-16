# psi_star/v231

Script for `docs/addendum-v231.md`: the radial growth of F(z; q) = Σ zⁿq^{n(n+1)/2}(−q; q)_n at a root of unity of any order (Lemmas P300–P302, Theorems 241, 242, Corollary 96, Observation M96).

    python3 radial.py > run_log.txt        # 13 checks; about 1 minute; mpmath

- A (Theorem 241, numerical): the series against the leading term at 17 points (m, h, a) with m = 1, …, 15 and three values of t each; at m = 1 the leading term against the prediction of the z-family documents.
- B (Theorem 241 (b)): |F| beyond the threshold a₀ at 9 points, three values of t.
- C (Theorem 242): (F − S)/t at 9 points of even order m ≤ 12.
- D (Lemma P302): the saddle for α = 0, 0.001, …, 0.5; the zero a₀; the two inequalities (c), (d) on a grid. These are checks of statements that are proved in the text; the proof does not use them.
- E (Lemma P300): the interpolation f_r at integers against the terms of the series; the error of its expansion at a complex point.
- F (Lemma P301): the sum over j against the three contour integrals, for f₁ at m = 3, t = 0.1.
- G (Observation M96): the zeros of the amplitude A at z = 1 for odd m ≤ 35.

In part A the working precision is raised with 1/(m²t): the terms of the series reach e^{π²/(60m²t)} while the sum is much smaller.
- `check_v231.py` (Claude Opus, 16 Dec 2026): independent check; output in `run_log_check_v231.txt`.
