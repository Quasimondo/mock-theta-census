# psi_star/v145

Script of `docs/addendum-v145.md` (five open questions answered: Theorem 141 and Lemma P119, summability for every k; Theorem 142, k = 3; Corollary 22, k = 2; Observation M31, the homogeneous parts).

- `answers.py [order]` (default 150) — four groups. Group 1 is exact arithmetic; the others are power series over ℚ with python-flint.
  1. Theorem 141 (a): the closed forms of e₀, e₀′ and the exponent E ≥ 0 on random terms of the rules, k = 2, …, 7. Lemma P119: ord u_{−κ} ≥ κ; the degree bound and the integrality of X_L(r, s).
  2. Theorem 142, k = 3: (a) the finitized characters of M(3,4) as finite products; (b) Z_ℓ, ζ_ℓ of v125 against the numerators of M(4,7); (c) the collapsed sums of Theorem 125, with the lattice values, against Σ_ρ C_{ℓ,ρ}·𝔐_ρ (F₁) and −Q^{1/2}·Σ_ρ C_{ℓ,ρ}·𝔐³_ρ (F₃, through the row 𝔑_{4,ρ}).
  3. Corollary 22 (a), k = 2: Rogers' four series against the numerators of M(3,5).
  4. Observation M31: (a) k = 2, the twelve sums with a_κ, b_κ against the table of numerators of M(5,7); (b) k = 3, 4, 5, all rows: the size of the coefficients after one and two factors (Q)∞, below Q¹¹⁰; (c) the totals Σ_ρ C_{ℓ,ρ}·𝔑_{r,ρ}[a], [b] for k = 2, 3, 4.
- `run_log.txt` — order 150 (26 seconds).

The lattice values, the cone sums and the tuples of the rule are computed as in `psi_star/v144/middle.py` and `psi_star/v143/allk.py`.

Run from inside this folder. Needs python-flint.

Independent check of v144 and v145 (Claude Opus, 6 Dec 2026): `check_v144_145.py` (own code, exact; `python3 check_v144_145.py 60 2,3,4`, 43 seconds, log `run_log_check_v144_145.txt`; `python3 check_v144_145.py 30 5`, 13 seconds, log `run_log_check_v144_145_k5.txt`). Includes the rules of F₁, A₃, F₃ summed from the tuples of v101 against the row sums and the cone sums, which checks Corollary 27 of v151 end to end.
