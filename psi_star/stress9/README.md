# Stress test, round 9 (brief `docs/psi-star-stress-test-brief-v9.md`)

Own code only. Nothing from `psi_star/v38`, `v45/formal.py`, `v48/roots.py`, `v50/habiro_lib.py`, `v49`–`v84` (including
the other instance's check scripts there) or `psi_star/resurgence/` is imported or read for numbers. Reused: my own code of
rounds 4, 6b, 7, 8:
- `stress4/`: the kernel and state integrals above the axis, and N, M of the pair (quadrature);
- `stress6b/`: Theorems 37, 38 below the axis, and the direct quadrature along b·L\*; V±, 𝔪, 𝔱, s₀;
- `stress7/`: s^h;
- `stress8/`: κ±, P₀, c_a, J and I (both methods), 𝒩, ℳ, G, the frame U±, and the exact series of X, Y, 2Ψ₁, 2Ψ₀.

Requirements: Python 3, mpmath (python-flint for the round-4 quadratures). No random sampling; all points are fixed.

| script | block | what |
|---|---|---|
| `borel9.py` | – | q-Borel sums of (E_{B,s}) (v79, v81 Theorem 78), f_μ for F and g_ν for the pair, Φ[g](a) of v83 with my own J, I, the flat solutions n_Q, n_P, S_B |
| `lattice9.py` | – | exact Laurent series with integer coefficients: ν_i, Υ_i, Ψ_i on all of ℤ (β, α extended to negative indices), 𝔑_I, Θ^{(I)} with θ_k on ℤ; the closed forms of Theorems 72, 73 |
| `p1.py a, a2, a3` | P1 | Theorem 82 for the three pairs and the mean form F° = Φ[U°], at the 12 points of round 8, a off the lattice and 10⁻⁶ from the poles; second method (quadrature); two rows again at 32 digits |
| `p1.py b` | P1 | Theorem 83 (v84) at 25 (x, α), including α within 0.003 of the lattice; the pairing of v81 as control |
| `p1.py c` | P1 | Lemma P49 (a)–(c) and Proposition Q (i) on its own |
| `p1.py d, d2` | P1 | Lemma P50, also 10⁻⁷ from the poles z = −Q^k; one cell again by quadrature and at 34 digits |
| `p1.py e, e2, e3` | P1 | Theorem 81 / Lemma P52 (b)–(e) for the three pairs and a generic direction, towards the cusp (\|Q\| down to 5·10⁻¹³); the direction −R at 1.7 − 0.1i again at 34 and 50 digits |
| `p1.py f, f2, f3` | P1 | Observation L1, k = −6 … 6, at the 12 points; the cells where my Theorem 37 lost accuracy, again by quadrature |
| `p1.py g` | P1 | Theorem 80 (D1) in full against my own G (W, 𝔱, V±) and s^h of round 7 |
| `p1.py h` | P1 | Theorem 84 with round 4's N, M of the pair |
| `p3.py a` | P1 | v75 Lemma P43 exactly to r³⁰⁰; ǔ, v̌ from the single sums |
| `p3.py b` | P1 | v75 Theorem 70 above the axis with round 4's N, M |
| `p3.py c` | P1 | v75 Theorem 71 (a)–(c) below the axis (both methods for ℳ) |
| `p2.py a` | P2 | Theorems 72 (a), (d) and 73 (a), (c) for all \|i\|, \|I\| ≤ 30, exact; L(ν) = L(Υ) = 0, L(Ψ) = σ on −30 … 30 |
| `p2.py b` | P2 | the generating functions of Theorems 72, 73, 74 (a) near \|z\| = \|q\| and \|z\| = 1, and below \|q\|; Lemma P45 off the annulus and next to zeros and poles |
| `p2.py c` | P2 | Theorem 75 (c) exactly for i = −8 … 8 to q⁶⁰; the Lambert form of 2Ψ₁°, 2Ψ₀° against round 8's exact series to Q³⁰ |
| `p2.py d` | P2 | Theorem 76 (b)–(d) |
| `p2.py e` | P2 | v79 Remark 2: the q-Borel sums of the series at z = 0 |
| `run_all.sh`, `merge.sh` | – | run everything; merge into `run_log.txt` |
