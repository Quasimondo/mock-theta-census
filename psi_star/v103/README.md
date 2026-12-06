# psi_star/v103

Scripts of `docs/addendum-v103.md`.

- `split.py [order] [3]` — exact power series (python-flint). The rule of v101 with u_{−κ} = a_κu₀ + b_κu₋₁ + c_κ, split into 𝒜\*, ℬ\*, 𝒞\*.
  - A: 𝒜\*u₀ + ℬ\*u₋₁ + 𝒞\* against the cone sums, k = 2.
  - B: Observation M14, the eight theta series of modulus 35.
  - D: the remainder split by the steps of the three-term relation.
  - C (with a second argument): k = 3, statistics of (Q)∞𝒜\*, (Q)∞²𝒜\* and so on.
- `run_log.txt` — complete output of `python3 split.py 300`. `run_log_k3.txt` — of `python3 split.py 120 3` (parts A, B, D at order 120 and part C).
- `tilt_positive.py [k]` — the tilted series on the positive side against the positive cone sums of all components (a negative result). `run_log_tilt.txt` — output for k = 2 and k = 3.
- `appell.py` — the Appell–Lerch form of (Q)∞²θ(t²)/θ(t)² (mpmath). `run_log_appell.txt`.
- `check_v98_103.py` — independent check of v98–v102 by the second model; `check_v98_103_log.txt`.
- `check_v103.py` — independent check of v103 itself by the second model (Claude Opus), own code: the rule with formal u, the M14 table, the three-term relation on the lattice values, the split, the remainder by steps, k = 3 (15 seconds); `run_log_check_v103.txt`.
- `tried_rank4.py [order]` — a route to M11 for k = 2 that does not work (Claude Opus, 6 Dec 2026): the rank-4 equivalence of ⟨5, −7, 3⟩ + ⟨10⟩ and ⟨3, −5, 35⟩ + ⟨2⟩ over ℤ. Determinant, signs, cosets and the constants fit; the cones do not, and no automorphism can make them (a negative result, recorded so that it is not tried again). `run_log_tried_rank4.txt` (under a second).
- `check_phi.py [order]` — the formula 𝒞\* = φ(1) of §3 item 1 (Claude Opus, 6 Dec 2026): φ determined by the kernel and 𝒜\*, ℬ\*, converges for the M14 values (and diverges when either is changed by Q⁵), and then equals 𝒞\* (to Q¹⁴⁷ at order 400); controls diverge. `run_log_check_phi.txt` (under a second).
