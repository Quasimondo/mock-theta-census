# Stress test, round 13d (brief `docs/psi-star-stress-test-brief-v13d.md`)

Own code only. Nothing from `psi_star/v125`, `v131` … `v140` (including `check_v131_135.py`, `check_v136.py`) is imported or read for numbers. The rule terms are rebuilt from the definitions of v101 (1.1) at q = 1/Q, not from v140's rewritten form.

Requirements: Python 3, python-flint (exact Laurent polynomials), sympy (certificates, symbolic identities), mpmath. No random sampling; all points are fixed. `./run_all.sh` writes `run_log.txt` (about 45 s).

| script | what |
|---|---|
| `lp.py` | exact Laurent polynomials in Q (fmpz_poly with a shift), Gaussian binomials, (Q;Q)_n, Q → 1/Q |
| `sums.py` | K, L, J, K°, L°, J°, the family P^{(ε,δ)}_{M,κ}, P_{M,κ} of v136, all from their definitions |
| `t135.py` | Theorem 135 (v140): a exponent identity (sympy); b rule terms against the formula, exact, ℓ = 1…4, s, κ ≤ 16, with parity vanishing and two controls; c the same with Q a sympy symbol, s, κ ≤ 6; d full T at Q = 0.3, −0.6, 0.5i, 0.8·e(0.1) |
| `t131.py` | Theorem 131, Lemma P109 (v137): a P109 (b); b certificates (A), (B) generic in d and at d = 1…8, boundary terms, z-orders, the derivation of (c), the inhomogeneous terms; c P109 (a) as z-series; d Theorem 131 (a) incl. negative i; e (b)–(e), rank two and reflection for i, m ≤ 25; f Lemma P110 |
| `t132.py` | Theorem 132, Lemma P111 (v138): a the certificate with c₃, c₄ symbolic; b the "two-parameter family" by linear algebra over an ansatz box; c P111 (a); d Theorem 132 (a) incl. negative i; e (b)–(d) for i, m ≤ 25 |
| `t133.py` | Theorems 133, 134, Lemma P112 (v139): a (E), (O) termwise; b P112 (sums and z-series); c 133 (b), (c); d 134; e Corollaries 15, 16 against the rule; f Corollary 17 for ℓ = 1…4, s ≤ 15 |
| `t126.py` | Priority 2: Theorem 126 (v131): (e1)–(e3) and D(x) = −1 at x = Qᵐ, m = −5…5, and three complex x, four Q; Step 1 recurrences exactly |
| `t128.py` | Priority 2: Lemma P107 (generic sequence), Theorem 128 and the six-term identity (E_n) of v133, n ≤ 15 |
| `run_all.sh`, `run_log.txt` | run everything; complete output |
