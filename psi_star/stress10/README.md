# Stress test, round 10 (brief `docs/psi-star-stress-test-brief-v10.md`)

Own code only. Nothing from `psi_star/v38`, `v45/formal.py`, `v48/roots.py`, `v50/habiro_lib.py`, `v49`–`v86` (including
the other instance's check scripts there) or `psi_star/resurgence/` is imported or read for numbers. Reused: my own code of
rounds 4–9:
- `stress4/`: kernel and state integrals above the axis (core4), N of (φ₀, φ₁) (t28);
- `stress5/`: direct summation of 𝒪 with measured loss, Chebyshev fits on rays, the primary series at odd N (extra.py);
- `stress6/`: the period integral P(τ) and Lemma P3 (core6);
- `stress6b/`: Theorems 37, 38 below the axis and the quadrature along b·L\* (thm3738), N, M of the sign twist (sign.NM37), μ, A;
- `stress8/`, `stress9/`: not needed here.

Requirements: Python 3, mpmath, numpy, sympy (for the field polynomials of the traces), python-flint (round-4 quadratures).
No random sampling; all points are fixed.

| script | block | what |
|---|---|---|
| `nahm10.py` | – | my own exact saddle series of Σ sⁿq^{An²/2+Bn}/(q;q)ₙ^λ (Euler–Maclaurin + Laplace, all derivatives rational in the saddle; exact over ℚ(θ)) |
| `sexact.py` | P1 | the primary series S(w) at q = 1 exactly to w¹²⁰ over ℚ(√5) (40 minutes); writes `q1_exact.pkl` |
| `q1.py a` | P1 | S from 𝒪 and S^σ from G(−1; q) fitted on the real axis; S^σ(w) = S(−w) |
| `q1.py b` | P1 | the residual of the complete expansion with exact A, B and exact S, rays ±1.45 … ±1.5655 |
| `q1.py c, c2` | P1 | A and B separately (all coefficients free, κ free); two designs; condition numbers |
| `q1.py d` | P1 | the extra term at ζ = e(p/N), N = 1 … 17 odd: its constant relative to i·conj(c₀(ζ)); the rule (`d 11,13`, `d 15,17` for the later rows) |
| `habiro.py a, b, c` | P1 | the Habiro test of v50 to order 50 (figure-eight, R₀, R₁, G(i), G(ir), 𝒪, control); traces N = 2 … 12 and 7 to order 16; the golden saddle to order 120 |
| `thm40.py a, b, c` | P1 | v59 Theorem 40 against two independent N of the sign twist; Lemma P13 against μ(½; τ) by quadrature; \|τ\| up to 20 near the real axis |
| `thm33.py` | P1 | v51 Theorem 33 directly below the negative real axis with two new evaluations of N |
| `w3.py` | P1 | (W3) of v54 against Zwegers 2001, Theorem 3.6 (as printed in arXiv:1003.4433, Theorem 4.1) |
| `m1.py` | P2 | v85 Observation M1 at 13 roots of unity, P from the cone sum |
| `m3.py a, a2, b` | P2 | v85 Theorem 86 and the rule on the lattice \|k\| ≤ 6; Observation M3 |
| `v86.py a–e2` | P2 | v86 Theorem 87; M5 and the group; M4 below the axis with an accurate B₀′; M6; z = 1 |
| `law_up.py a, b` | P2 | Theorem Y of v34 (conventions), and the law of the member above the axis (v86 §2) with an accurate B₀′ |
| `run_all.sh`, `merge.sh` | – | run everything; merge into `run_log.txt` |
