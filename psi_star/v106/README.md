# psi_star/v106

Scripts of `docs/addendum-v106.md` (Theorem 116: Observation M14 of v103; Theorem 117: the same for the components with α = 3).

- `m14.py [order]` — the finite computation of the proof, exact integers. 1. Rogers' products as unary theta series (quintuple product identity) and as (Q)∞ times Rogers' series, to Q³⁰⁰⁰ (this part needs python-flint). 2. The power of Q in front of every term of the eight identities, as exact fractions: equal within each identity. 3. The levels of the two binary lattices, the index of Γ(840), the bound Q¹⁸⁴³² of the valence formula. 4. The eight identities of Theorem 116 and the four of Theorem 117 from the theta series only, up to the given order (default 18500); the script refuses an order below the bound plus one.
- `run_log.txt` — complete output of `python3 m14.py`.
- `modularity_test.py [number of matrices]` — numerical test (mpmath, 40 digits) of the two outside inputs of the proof: (a) the theta series of the cosets of the two lattices are invariant in weight 1 under random matrices of Γ(840); (b) their transformation under τ ↦ −1/τ; (c) a control with matrices of Γ(420) and Γ(210) outside Γ(840). `run_log_modularity.txt` — output of `python3 modularity_test.py 16`.

- `check_zhu_weil.py` (Claude Opus, 6 Dec 2026): Theorem 7.2 of Zhu, arXiv:2512.15334, for the two lattices of the proof (Q = 15m² + 35s², 6m² + 70s²) and the action of Γ(840), from Shintani's formula as exact Gauss sums; control with Γ(420). Seconds. `run_log_zhu_weil.txt`.
