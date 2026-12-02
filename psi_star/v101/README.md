# psi_star/v101

Scripts of `docs/addendum-v101.md`.

- `chain.py [order]` — the negative halves for k = 2, 3 from the lattice values of k = 1 (Observation M11), as exact power series (python-flint).
  - A, B: F₁(k, ℓ), k = 2, 3, all ℓ: the rule against the cone sums.
  - D: the same for F₃(k, ℓ).
  - C: the double sum for σ\* (Observation M12).
- `run_log.txt` — complete output of `python3 chain.py 600` (about two minutes). The default order 150 takes a few seconds.
