# psi_star/v197

Script of `docs/addendum-v197.md` (the lattice values of k = 1 at j ≥ 0 as series with Rogers–Szegő polynomials; P₁ and P₃).

- `lattice1.py` — 6 checks, 7 seconds, exact power series below Q¹⁶⁰, no libraries: Theorem 207 for 0 ≤ j ≤ 5, the recurrence of the Rogers–Szegő polynomials at x = 1, Corollary 58 (a), and the two cone sums P₁, P₃ (given Theorem 103).
- `run_log.txt` — the complete output; ends with "all checks passed: True".

Run: `python3 lattice1.py > run_log.txt`.

- `check_v197.py` (Claude Opus, 9 Dec 2026): independent check; output in `run_log_check_v197.txt`.
