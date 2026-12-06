# psi_star/v147

Script of `docs/addendum-v147.md` (Observations M32, M33: the dual sequences of the remainder and of the lattice values of k = 1; the lattice values as q-Hermite moments).

- `dual.py [N] [ORD] [KMAX] [M] [R]` (default `60 320 40 240 40`; 11 seconds) — exact arithmetic with python-flint.
  1. Observation M32 (a), (c): the dual sequence ĉ_r of the remainder c_κ for r ≤ 2N + 1, against 2Q^(⌈r/2⌉−1)(Q)∞Σ_{j≤J}(−1)^j Q^(jr−(5j²+7j)/2)(1 − Q^(2j+1)) below the term j = J + 1; the top term of ĉ_r for r ≡ 0 mod 6.
  2. Observation M32 (b): the same for the dual sequence û_r of the lattice values u_{−κ} (from the cone sums P₁, P₃ and the three-term relation), r ≤ KMAX.
  3. Observation M33: Θ(z)E(z)S(z) as a Laurent series in z (powers up to z^(±R)) with coefficients in ℤ[[Q^(1/2)]] (order M); its moments against the q-Hermite polynomials are 2u_{−κ} + π_κ for κ ≤ 12.
- `run_log.txt` — the default run.
- `check_v147.py [RMAX]` — independent check by the second model (Claude Opus): M32 (a)–(c), M33 for κ ≤ 8 below Q²² (python-flint, scipy; about a minute); `run_log_check_v147.txt`.

Run from inside this folder. Needs python-flint.
