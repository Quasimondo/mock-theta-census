# psi_star/v144

Script of `docs/addendum-v144.md` (the middle components: Observation M30, Corollary 21, Lemma P118).

- `middle.py [order] [list of k] [direct: 0 or 1]` (default `150 2,3,4,5,6,7,8 1`) — four groups, power series over ℚ with python-flint.
  1. The weights ψ_m, φ_α from the closed forms of Lemma P104 (v128) against the list of v105. Exact.
  2. Observation M30 (b): the collapsed rules of all components (α, β), both series A_α and B_α, against ∓𝒩⁻ plus the Laurent polynomial of Observation M15.
  3. Observation M30 (c): k = 5, the rule itself summed from its tuples (cut s ≤ 26, κ ≤ 30), F₁ and F₃, against the cone sums.
  4. Observation M30 (a): Σ_ρ C_{ℓ,ρ}·𝔑_{r,ρ} against −Q^{(r−1)/2}·𝒩⁻ for all components.
- `run_log.txt` — order 150, k = 2, …, 8 (82 seconds).
- `run_log_300.txt` — `python3 middle.py 300 2,3,4 0`: order 300, k = 2, 3, 4, without group 3 (4 seconds).

The lattice values u_j and the cone sums 𝒩⁻ are computed as in `psi_star/v105/components.py`; the tuples of the rule as in `psi_star/v143/allk.py`.

Run from inside this folder. Needs python-flint.

Independent check (Claude Opus, 6 Dec 2026): in `psi_star/v145/check_v144_145.py` (see there and the note at the top of the addendum).
