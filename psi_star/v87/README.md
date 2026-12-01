# psi_star/v87

Numerical checks for `docs/addendum-v87.md`: the law of the pair off the lattice with q-Borel sums on both sides (Theorem 88), the sign of the pairing of directions, and the steps of the proof.

Requires: Python 3 with mpmath. Uses `psi_star/v55/k1_below.py` and `psi_star/v56/y1_below.py` (the integrals I and J(·; −1) below the axis, Theorems 37, 38), `psi_star/v38` (their imports) and `psi_star/v72/cusp1.py` (the canonical solution G and V₊ of the pair at a nome).

| file | content | time |
|---|---|---|
| `pair_law.py` | 25 digits, x = 0.3 − 0.6i and −0.4 − 0.7i. (1) Theorem 88 at five a (two on the lattice) and four directions, with ν = e^{2πiα/x} and, as control, e^{−2πiα/x}. (2) Lemma P54: the six relations of j₀, i₀, i₁. (3) Lemma P55 with the constant κ♮; the flat solution. (4) The elliptic factors and the differences of the sums. (5) The lattice: Φ♮[G(P)] = G(R) and the rows of M on V₊. | 3 min |
| `run_log.txt` | complete output | |
