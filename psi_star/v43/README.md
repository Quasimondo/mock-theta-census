# Scripts of addendum v43 (the odd-even partition function of Andrews and Jang: state-integral formula near q = 1, oscillation at q = −1)

Python 3 with mpmath; uses `../v12/common.py`. Run from inside this folder. `run_log.txt` is the output of `python3 j1_jang.py` (about 30 seconds).

- `j1_jang.py [a b]`
  - a: Proposition J at ε = 1/2, 1/4, 1/8 and k = 0, 1, −1, 20 digits: the state integral I(u_k) by quadrature against the series G(iᵏ; e^{−ε}), with the predicted size of the first correction term.
  - b: ε = 1/2 … 1/256, 140 digits, series only: O(e^{−ε}) against Jang's Corollary 3.3 and the first correction; modulus and phase of G(i; e^{−ε}); O(−e^{−ε}) against the cosine formula.
