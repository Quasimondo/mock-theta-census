# psi_star/v205

Script of `docs/addendum-v205.md` (Observation M81 of v203 proved: the homogeneous solutions of the lattice relation of the second family in closed form).

- `hom.py` — 10 checks, 2 seconds, sympy and python-flint: Lemma P226 (the connection formula) at four rational points for N ≤ 10 and symbolically for N ≤ 4, and the step of its proof; Lebesgue's identity; the orthogonality relation; Theorem 215 (h_κ from the definition against the closed form, κ ≤ 8, below Q⁸⁰; the recurrence for κ ≤ 40); Corollary 68 (the row sums of h against unary theta series, k ≤ 4, 40 identities below Q²⁶).
- `run_log.txt` — the complete output; ends with "all checks passed: True".

Run: `python3 hom.py > run_log.txt`.

- `check_v205.py` (Claude Opus, 10 Dec 2026): independent check; output in `run_log_check_v205.txt`.
