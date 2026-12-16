# psi_star/v232

Script for `docs/addendum-v232.md`: the odd-even partitions, Conjecture 1 with the sharp exponent (Lemmas P303, P304, P305, Theorem 243, Corollary 97).

    python3 sharp.py > run_log.txt        # 15 checks; about 80 seconds; mpmath, numpy; imports psi_star/v214/large_orders.py

- A (Lemma P303; checks of statements that are proved in the text): the sign of arg(1 − z); the zero y(x) of Im Φ at 199 values of x, Φ real and decreasing on the graph; the ends; the end point u₁ of v210 on the graph; y(2.8) and the bound Cl₂(x)/(2x); H on the tail against the bound h.
- B (Lemma P305, numerical): g₁(τ) from its series against the cut series at 8 points with |σ| ≤ 3; |g₁(τ)| against e^{A₀ϰ} at 12 points with 3 ≤ σ ≤ 14.9.
- C (Theorem 243, numerical): the exact OE(n) for n ≤ 6500 against M_J + (−1)ⁿW_J + F₄ at 14 values of n; other cuts at n = 6400; F₄ against its leading form.
- D: the exponents of the proof (the table of §4), and the tail of M (Corollary 97 (c)).

Part C needs the constants A₀, V to 90 digits (M_J is of the size 10⁴⁹ at n = 6400, the difference tested 10¹⁴).
- `check_v232.py` (Claude Opus, 16 Dec 2026): independent check; output in `run_log_check_v232.txt`.
