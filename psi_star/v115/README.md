# psi_star/v115

Scripts of `docs/addendum-v115.md`.

- `common.py` — G′(1), G′(−1) of v114 as exact power series in p = Q^{1/2} (python-flint), from form (iii) of Lemma P96.
- `forms.py` — Lemma P96: the forms (ii) to (v) of the second solution ℱ̃ and of G′(±1), and both parts of (i), as exact power series to p³⁰⁰ against the definition of v114. The last line is `ALL CHECKS PASS` or `SOME CHECK FAILED`.
- `run_log_forms.txt` — complete output (about a minute).
- `cusps.py` — Observation M22 (i) to (iv): G′(±1) summed directly at p = e(h/k)·e^{−t} (form (iv), 300 bits). 0. The evaluator against the power series to p⁴⁰⁰⁰. 1. Radial fits at 24 cusps. 2. Slopes on tilted rays at 0/1, 1/3, 1/2, 1/4, 1/6 against (3/10)·cos α, cos α and (6/π²)·2Cl₂(π/3)·sin α.
- `run_log_cusps.txt` — complete output (about six minutes).
- `splus.py` — Observation M22 (v): the full series G(1) = S₊, G(−1) = −S₋ of v113, summed from their definition, on tilted rays at 1/2, 1/4, 0/1.
- `run_log_splus.txt` — complete output (half a minute).
- `coeffs.py` — the table of §3: the coefficients of M·G′(±1) to p⁴⁰⁰⁰ for six eta products M, the slope of their growth against the rate predicted from Observation M22, and where on a circle M·G′ is largest.
- `run_log_coeffs.txt` — complete output (about two minutes).
- `hecke.py` — the fit of §4: 40 targets against 1308 families of Hecke-type double sums and 220 families of Appell–Lerch sums, to p⁹⁰⁰, ranks modulo a prime, with two positive controls. The last line is `RESULT: no fit; both controls found`.
- `run_log_hecke.txt` — complete output (a minute and a half).
