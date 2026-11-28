# Scripts of addendum v36 (the law of the fifth-order pair φ₀, φ₁ into itself; its kernel integrals are Mordell integrals)

Python 3 with mpmath and sympy. Run from inside this folder. `run_log.txt` is the output of `python3 e2_matrix.py` followed by `python3 m1_phi.py` (about 4 minutes, 25 digits).

- `m1_phi.py [a b c] [digits]`
  - a: the law Φ̃(τ) = (−iτ)^{−1/2}·𝒮·Φ̃(−1/τ) + N(τ) at five τ, with N from the two kernel integrals J(1/b; −1), J(b + 1/b; −1) at the modulus τ.
  - b: the matrix identity numerically, and N from the series against the Mordell form.
  - c: N(τ) = −(−iτ)^{−1/2}·𝒮·N(−1/τ), both sides from kernel integrals.
- `e2_matrix.py`: the matrix identity D₁·𝒮·D·𝒮·D₁ = e^{−πi/4}·𝒮, exactly, in the cyclotomic field of e^{2πi/240}.
- `lines.py`, `geny.py`: from v35 and v34, unchanged. `common.py`, `a1_formula.py`: from v30, unchanged.
