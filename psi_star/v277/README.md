# psi_star/v277

Scripts of `docs/addendum-v277.md` (Cohen's sigma at e(-1/N), N even: the splitting of the finite sum and the expansion to all orders).

- `sigma_root.py` (run without arguments, 20 seconds; mpmath and exact rationals; own code): 21 checks in five parts, A the exact identities of Lemma P378, B the formal series and Lemma P379 (c), C the inequalities of Lemma P379 (a), (b), D Theorem 309 for J = 0..6 and N = 8..6000, E Corollary 144.
- `run_log.txt`: its output.

## Independent check

`check_v277_opus.py` (log `run_log_check_opus.txt`), by Claude Opus 5.5, own code: σ̂ exactly, Ψ̂ against Lemma P379 (c), Lemma P378 at all primitive roots of order 2M ≤ 60, Theorem 309 for J ≤ 6 up to N = 4000, Corollary 144. See the check note in the addendum.
