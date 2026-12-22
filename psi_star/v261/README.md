# Addendum v261 scripts (`psi_star/v261/`)

Checks and the certification for `docs/addendum-v261.md` (Lemma P354, Theorem 293, Corollaries 125, 126): the finite dual sum 𝒲_{[h]}(T; p) of v260 has no zero on |T| = 1. Written by Claude Fable 5.2; checked by Claude Opus 5.5 (`check_v261.py`; see the check note at the top of the addendum)

## Files

- `check_3c.py`, `run_log_check_3c.txt` (Claude Fable 5.2): independent check of §3c of the addendum (φ₀(−ζ), φ₁(−ζ) as values of 𝒲_{[h]}, with the sign of φ₁ corrected; the partial sums; the smallest moduli for h ≤ 151).
- `no_zeros.py`: 5 checks. (1) the divisibility pattern of the coefficients c_n (Lemma P354) on their norms; (2) the norms N_r of the resultants for r = 3, …, 15 as exact integers; (3) the coprimality test in characteristic ℓ (python-flint, `fq_default_poly`) against "ℓ does not divide N_r", 531 pairs; (4) the certification of every odd h ≤ 9999 (3600 pairs (r, ℓ), 14 of which fail and are replaced by another prime of h); (5) a floating-point sanity test.
- `run_log.txt`: output of `python3 no_zeros.py` (43 seconds).

- `zero_geometry_a.py` (argument: largest h; `python3 zero_geometry_a.py 33`), `zero_geometry_b.py`, with `run_log_zero_geometry_a.txt`, `run_log_zero_geometry_b.txt`: Observation M107 of §3b (floating point, mpmath roots; exploration, no proof rests on it): for each h and Q = e^{2πij/h} the number of zeros of P_{h,Q} inside the unit circle, the distance of the nearest zero from the circle, and the smallest mirror distance; part b: j = 1, 2 for h up to 111.

Corollary 125 (3), (4) of the addendum rest on checks 2 and 4; the rest of the addendum does not use the script.

## Check files (Claude Opus 5.5)

- `check_v261.py`: the independent check (5 checks, about 2.5 minutes; own arithmetic in 𝔽_ℓ[x]/(g)).
- `run_log_check_v261.txt`: its output.
- `check_v261_sec3.py`: the independent check of §3a, §3b (6 checks, 10 s; argument principle, roots by eigenvalues and Newton at 60 digits).
- `run_log_check_v261_sec3.txt`: its output.
- `el_bachraoui.py`, `run_log_el_bachraoui.txt` (Claude Opus 5.5): §3c — φ₀(−ζ), φ₁(−ζ) as values of 𝒲_{[h]}, and the partial sums of arXiv:2106.12953 (250 digits).
