# Scripts of addendum v42 (Theorem 32: the single-sum formula for the whole family; the classical points; Ramanujan's identity)

Python 3; `m1_mock.py` needs no external module, the other two need mpmath. Run from inside this folder. `run_log.txt` is the output of `python3 g1_general.py`, `python3 m1_mock.py 240`, `python3 r1_ramanujan.py`, in this order (under a minute in total).

- `g1_general.py [a b]`
  - a: the finite identity behind Theorem 32 (a), in exact rational arithmetic, n = 0 … 7, three pairs (q, y).
  - b: 30 digits, five points (ζ, y, q), two of them with |q/y| > 1: the even-part formula, the half identity, the Casoratian of H, the first-order equation of 𝒯. The last point is the sign twist of v41.
- `m1_mock.py [order]` (default 240): exact integer power series in t: Rogers' products for P₀, P₁; their Casoratian; φ₀, φ₁, ψ₀, ψ₁ as even parts; the two half identities.
- `r1_ramanujan.py`: 30 digits, four points (q, a, b): Ramanujan's identity (R) as stated by Dixit and Kumar (arXiv:2411.06412, eq. (1.1)), Theorem 32 in the same variables (T), and their sum (B) for the bilateral series.
- `n1_nome.py [order]` (default 200): after reading the paper in full (§8 of the addendum): the sign twist in the nome q = −r (the sign patterns disappear; μ₊ and σ have positive coefficients), the identity of Andrews quoted in Dixit–Kumar §4.2, and their Corollary 1.8, as exact integer power series. Output in `nome_log.txt`.
