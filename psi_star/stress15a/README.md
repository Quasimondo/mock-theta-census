# Stress test, round 15a (brief `docs/psi-star-stress-test-brief-v15a.md`)

Own code only; nothing from `psi_star/v85` … `v99`. Reused: my Laurent polynomials of round 13d (`stress13d/lp.py`). Requirements: Python 3, python-flint, mpmath. No random sampling. `./run_all.sh` writes `run_log.txt` (about 3 minutes).

| script | what |
|---|---|
| `t94.py c` | Lemma P68 exactly (N ≤ 8, N ≤ L ≤ N + 6) |
| `t94.py a` | Theorem 94 (a): the coefficient of ζ^{2N} of the triple sum C(ζ) (Hi, t_k, Tt of v85) against the double sum, N = 0 … 24, exactly to Q⁶⁰⁰ (series in Q^{1/4}) |
| `t94.py b` | Theorem 94 (b), (c): Ĝ(−Q^k) from its definition (Theorem 86 (c) of v85 with the rule Θr(±1) = ∓½Q^{1/4}) against the double sums, k = −4 … 5, exactly to Q³⁰⁰; Ĝ(−1) = ½𝔐, C(1) = −½(𝔐 + 𝔇); control: weight 1 instead of ½ on the window |
| `t92.py` | Theorem 92 (Observation M7) at four Q, three directions d, two z, from the definitions of v89/v90 (Hickerson–Mortenson m, φ̂_E, K, R_μ, K₁); control λ_r(−d) for λ_r(d); Lemmas P64, P65 |
