# Scripts of addendum v24 (z = 1 and z = q: Rogers–Ramanujan S-matrix, the fifth-order laws, the Mordell integral)

Python 3 with numpy and mpmath. Run from inside this folder: `sh run_all.sh > run_log.txt` (about 5 minutes).

- `s1_series.py [N]`: the series identities used, exact to order N = 300 in integer arithmetic: (R1)–(R4) between the fifth-order functions, (R5) Ramanujan's identity for G and H, (S1)–(S6) of Rogers–Slater type.
- `s2_law.py [a b c d e] [digits]`: at six points x, 30 digits:
  - a: the four state integrals against their closed forms (Proposition M);
  - b: the four laws of Theorem 16 against the q-series;
  - c: the kernel integrals against the Mordell integrals (Theorem 17);
  - d: the quoted law for χ₀, χ₁ on its own;
  - e: the steps of the proof of Proposition M (bilinear forms, transformation formulas, eta identity).
- `s3_real.py`: Theorem 17 on the unit circle, x = 1/X, double precision.
- `common.py`, `a1_formula.py`, `c2_z1.py` (from v18), `n1_zroots.py` (from v22), `fad.py` (from v16), `run_all.sh`, `run_log.txt`.

- `compare_andersen.py` (Claude Opus, 6 Dec 2026; 20 seconds): the law (Q2) of χ₀, χ₁ against Andersen–Anderson, arXiv:2509.02777, Lemma 2.4: the Weil-representation law of their two level-60 vectors (with the completion normalisation found by a fit, see the docstring), the reduction of ρ(S) to the matrix of (Q2), and the completed and holomorphic forms of (Q2). `run_log_compare_andersen.txt`.
- `check_aa_footnote.py` (Claude Opus, 6 Dec 2026; seconds): footnote 3 of Andersen–Anderson, R_{k/N,1/2}(Nτ/2) = −e(−k/2N)(V_{N,k} + V_{N,N−k}), against Zwegers' R (Definition 4.1 of his thesis, as quoted by Chen–Yin): holds with the printed V (ratio 1/2N to the i√(2N) version, for N = 60, 42, 6). `run_log_aa_footnote.txt`.
- `check_andersen2016.py` (Claude Opus, 6 Dec 2026; seconds): the completions that `compare_andersen.py` found Lemma 2.4 needs, against those printed in its source, N. Andersen, Res. Number Theory 2 (2016), arXiv:1604.05294, eqs. (2.3)–(2.6) with Zwegers' R: equal to 10⁻³⁰ for f₀, f₁, F₀, F₁; the halving for ψ, φ follows from (5.1)–(5.4) there (docstring). So both discrepancies are slips in Andersen–Anderson's restatement. `run_log_andersen2016.txt`.
