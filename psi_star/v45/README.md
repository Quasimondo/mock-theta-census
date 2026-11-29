# Scripts of addendum v45 (the constants in closed form: the formal expansions at q = 1 and q = −1, and the parity term of OE(n))

Python 3; `formal.py` needs no external module, `t1_test.py` needs mpmath and `../v44/o1_coeffs.py`. Run from inside this folder. `run_log.txt` is the output of `python3 formal.py 8` followed by `python3 t1_test.py` (5 seconds).

- `formal.py [order]` (default 8): the formal saddle-point expansion of Σ s^m Q^{Am²/2+Bm}/(Q;Q)_m in exact arithmetic over ℚ(√d).
  - the coefficients a_k and 2ᵏ·a_k at the saddles s = 1 (ℚ(√5)) and s = i (ℚ(√−3)) for A = ½, B = ¼;
  - a₁ against its closed formula;
  - the Rogers–Ramanujan functions (A = 2, B = 0 and 1): a_k = (−1/60)^k/k! and (11/60)^k/k!, k ≤ 6.
- `t1_test.py [a b]`
  - a: the truncated expansions against 𝒪(e^{−ε}) and G(i; e^{−ε}) summed directly, ε = 1/4 … 1/128, K = 2, 4, 8, 14 (the working precision grows with 1/ε).
  - b: exact OE(n) against M_K(n); (OE − M₁₄)/((−1)ⁿW₁₄); the remainder.
