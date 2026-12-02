# psi_star/v106

Scripts of `docs/addendum-v106.md` (Theorem 116: Observation M14 of v103).

- `m14.py [order]` — the finite computation of the proof, exact integers. 1. Rogers' products as unary theta series (quintuple product identity) and as (Q)∞ times Rogers' series, to Q³⁰⁰⁰ (this part needs python-flint). 2. The power of Q in front of every term of the eight identities, as exact fractions: equal within each identity. 3. The levels of the two binary lattices, the index of Γ(840), the bound Q¹⁸⁴³² of the valence formula. 4. The eight identities from the theta series only, up to the given order (default 18500); the script refuses an order below the bound plus one.
- `run_log.txt` — complete output of `python3 m14.py`.
