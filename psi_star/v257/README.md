# Addendum v257 scripts (`psi_star/v257/`)

Checks for `docs/addendum-v257.md` (Lemmas P347–P349, Theorems 286, 287, Corollary 119): the Stokes line of the dual series at the odd roots of unity, proof of Observation M102 of v254. Written by Claude Fable 5.2; checked by Claude Opus 5.5 (`check_v257.py`, own code, 6 checks, `run_log_check_v257.txt`; see the check note at the top of the addendum).

## Files

- `stokes.py`: 9 checks (numbered 0–8): the dual series of v18 as the sum H(θ, c; τ) on the radial path; the saddle u₊(θ), the height σ(θ) and θ_c = 0.674599479768; the path inequalities of Lemma P347; the summand as an analytic function (Lemma P348); the three contour integrals against the sum and the identity A₀ + A₊ + A₋ = 1/(1 − 2e^{iθ}) (Lemma P349, (5.1)); Theorem 286 at real τ and on the radial path to e^{2πi/3}; Theorem 287 and Corollary 119 (b) for F by direct summation. mpmath only; no Faddeev function and no state integral.
- `run_log.txt`: output of `python3 stokes.py` (about 105 seconds).

The proofs of the addendum do not use the script.
