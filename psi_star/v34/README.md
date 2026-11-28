# Scripts of addendum v34 (𝔉(z, y; q) for general y: the exact formula, one frame under S and T, the inverse matrix)

Python 3 with mpmath and numpy. Run from inside this folder. `run_log.txt` is the output of `python3 h1_geny.py` (about 8 minutes).

- `h1_geny.py [a b c d e]`
  - a: Theorem Y at six points, 25 digits: the series 𝔉(z, y; q) against ν·[J − w̃·I₋₁·𝔉(−T, w̃p; p²) + w̃pT·I₀·𝔉(−p²T, w̃p; p²)].
  - b: Theorem 26 (S): K·𝐉(S·P)·R·𝐒_y(P) against Δ_y(P)·𝐉(P) at four points; the arguments of the dual point.
  - c: Theorem 26 (T); the lattice shift (first row of 𝐉(Q⁺) against first row of 𝐉(Q)·𝐀_lat); the maps S∘S and (S∘T)³ on (z, y).
  - d: Proposition I: conj W(ρS̃Q)·W(Q)·𝐀_lat(Q) against the unit matrix at three points; the margins of admissibility of both points are printed.
  - e: Proposition E′ in double precision: the first row of 𝐒_y against the 20-digit quadrature, and Fourier modes on circles in x around real centres, for a fixed c₀ and for y = −q^{1.3}.
- `geny.py`: the series 𝔉 (`FF`), the kernel integral J(v; w) (`Jw`), the class `Pt` of a point (a, c₀, x) with ν and the dual point, the frame, 𝐒_y, R, K, Δ_y; `margin` and `best_delta` choose the line (the largest of the angles 0.4, 0.35, …, 0.1 that is admissible with a margin above |x|/20).
- `npint.py`, `fad.py`, `common.py`, `a1_formula.py`: from v30, unchanged.
