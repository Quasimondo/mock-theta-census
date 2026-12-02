# psi_star/v97

Scripts of `docs/addendum-v97.md`.

- `limits.py` — the limits at rational points of the two halves of the Maass forms of the member y = q.
  - A: the period function Ψ tends to (1, 1) at 0 in eight directions, also in the left half-plane (Lemma P75).
  - B: the limits of F at x₀ = 0, 1/2, 1/3, 2/5, −3/7 from above and from below against the finite sums at the root of unity (Theorem 104; Richardson extrapolation in the height).
  - C: the lattice values Ĝ(−Qᵏ), k = −1, …, 2, from the double sums of Theorem 94 of v92 and the three-term relation, against the finite sums of the member at the inverse root (Theorem 105), at x₀ = 0 and 1/2. This part does not use Theorem 103.
- `run_log.txt` — complete output (about ten minutes; numpy for A and B, mpmath at 150 digits for C).
