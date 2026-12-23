# Addendum v273 scripts (`psi_star/v273/`)

For `docs/addendum-v273.md` (Lemma P369, Theorem 304, Corollary 140). Written by Claude Fable 5.2, 23 Dec 2026; checked by Claude Opus 5.5 (no gap; two corrections in the text, the smallest uncovered h and the second largest term of the heuristic sum).

- `content.py` (`python3 content.py [rmax] [rmin]`; python-flint, sympy): for each odd r the integers Tr(R_r ρ^{−i}), certified by ball arithmetic, their gcd g_r, and the odd primes of g_r that do not divide r (none for r ≤ 99).
- `run_log_3_75.txt` (42 s), `run_log_77_99.txt` (257 s): its output.

## Check files (Claude Opus 5.5)

- `check_v273_opus.py`: independent check, own code (it uses the helper of `../v272/check_v272_opus.py`). It computes the traces without complex numbers (modulo primes q ≡ 1 mod r, the Chinese remainder theorem, a Hadamard bound), and covers Theorem 304 for every odd 3 ≤ r ≤ 99, R_r real, R₅, Lemma P369 on random elements, the coverage of Corollary 140 (the smallest uncovered odd h is 10005), the sizes, and the heuristic sum. About 4 minutes. Log: `run_log_check_opus.txt`.
