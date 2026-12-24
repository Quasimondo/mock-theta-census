# Stress test round 23d (own code)

Brief: `docs/psi-star-stress-test-brief-v23d.md`. Report: `docs/psi-star-stress-test-v23d.md`.
Nothing from `psi_star/v260`, `v261`, `v272`, `v273` (check scripts and Lean certificates included) is imported or copied.
Reused own code: `phib.py`, `contour.py`, `vr.py` from my round 23a (branch `stress-test-v23a`).

| script | what |
|---|---|
| `p1.py r_lo r_hi` | g_r = gcd_i Tr(R_r rho^{-i}) exactly, multi-modular (primes q = 1 mod r of 61 bits, resultants over F_q with python-flint nmod_poly, CRT up to the proved Hadamard bound), the conjugates by inverse DFT, log10 max |sigma(R_r)| |
| `p2.py` | 500 pairs (r <= 45, l < 10^4): l | R_r by the traces, by reducing R_r (power basis recovered exactly from the traces) modulo each prime above l, and by gcd(A_r, B_r) over F_{l^k}; Theorem 293 |
| `p3.py t291 t292` | v260: Theorem 291 (exact formula, 6 cases, own quadrature) with a negative control; Theorem 292 and Corollary 124 (k up to 1004) |

Seed: p2.py uses random.Random(23). `run_all.sh` runs everything (r up to 221 takes about 50 minutes on two cores).
