# Scripts of addendum v37 (the cocycle of SL₂(ℤ) with two Jacobi variables; Λ_g is multiplicative on Γ₀(2))

Python 3 with mpmath and numpy. Run from inside this folder. `run_log.txt` is the output of `python3 w1_words.py 120`, `python3 k1_cocycle.py`, `python3 c1_cov.py`, in this order (about 30 minutes; most of it is part a and the 20-digit reference values of part b of `k1_cocycle.py`).

- `w1_words.py [Cmax]`: Lemma W2 in exact integer arithmetic: the word of every g = (A B; C D), 0 < C ≤ Cmax, reproduces g, and all partial linear forms are positive on x > −D/C.
- `k1_cocycle.py [a b c]`
  - a: Theorem 29 (i) at nine (g, P), 20 digits: 𝐉(ĝ·P) against Λ_ĝ·𝐉(P)·Ω_ĝ, Ω_ĝ = W(P₁)⁻¹ ⋯ W(P_k)⁻¹ from the state integrals.
  - b: Theorem 29 (ii) in double precision: Ω_ĝ on circles in x around real points of the domain (negative Fourier modes, mean value), the double-precision code against 20 digits above the axis, and |det Ω_ĝ| near x = −1/4 for g = (1 0; 2 1), y = −q.
  - c: y = −q, g = (1 0; 2 1): Ω_ĝ against Ω_γ·M (Ω_γ from the frames, Theorem 21 of v30; M rational).
- `c1_cov.py`: section 4 of the addendum, with the code of `../v33` (it puts that folder on the module path): the dual shift matrices at P and Σ_m·P; Lemma C; the cocycle property for pairs whose product word is not the concatenated word.
- `cocy2.py`: `word`, `partials`, `points`, `CT`, `strip`, `Wcont` (W continued by the tail formula of v35), `LamS`, `cocycle`.
- `wnp.py`: `Wnp`, `Omega_np` (double precision; Φ_b from `fad.py`).
- `lines.py`, `geny.py` (v35, v34), `fad.py`, `common.py`, `a1_formula.py` (v30): unchanged.
