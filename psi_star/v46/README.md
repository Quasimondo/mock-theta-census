# Scripts of addendum v46 (Ramanujan's four identities for the odd-even partition function, from Andrews' paper)

Python 3, no external modules. Run from inside this folder. `run_log.txt` is the output of `python3 a1_andrews.py 3000` (under a second).

- `a1_andrews.py [order]` (default 3000): exact integer power series.
  - identities (1.8), (1.9), (1.10), (1.11) of Andrews, Adv. Math. 53 (1984); (1.9) with both readings of the left side;
  - θ₄·𝒪 = v₁(−q) − 2P;
  - the growth log|a(n)|/√n of the coefficients of 𝒪, v₁, P and θ₄·𝒪.
