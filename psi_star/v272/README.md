# Addendum v272 scripts (`psi_star/v272/`)

For `docs/addendum-v272.md` (Theorem 303, Corollary 139): the criterion of Theorem 293 of v261 with one prime above ℓ. Written by Claude Fable 5.2, 23 Dec 2026; checked by Claude Opus 5.5 (no gap).

- `weak_criterion.py` (4 checks, 4 seconds; python-flint, mpmath, sympy): (1a), (1b) for the 14 pairs (r, ℓ) of v261 §3, the number of Frobenius orbits of primitive r-th roots of unity in characteristic ℓ and the number of orbits with a common root of A_r, B_r: some orbit fails (v261) and some orbit passes (Theorem 303); (1c) a control; (3) the norms N_r for r = 5, …, 15: no odd prime ℓ ∤ r has ℓ^{φ(r)} | N_r.
- `run_log.txt`: its output.

## Check files (Claude Opus 5.5)

- `check_v272_opus.py`: independent check, own code. It computes N_r by its own route (Sylvester determinants modulo primes q ≡ 1 mod r and the Chinese remainder theorem), and covers N₅, N₇, N₉, the small primes and the cofactor digits of N₁₁, N₁₃, N₁₅, the sizes |N_r|^{1/φ(r)}, the table of the 14 pairs (factors of Φ_r mod ℓ and R_r reduced into 𝔽_{ℓ^k}), and (b) ⇔ (c) of Theorem 303 on 214 pairs. 12 s. Log: `run_log_check_opus.txt`.
