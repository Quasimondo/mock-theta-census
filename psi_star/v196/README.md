# psi_star/v196

Script of `docs/addendum-v196.md` (the window sums of the rule as q-hypergeometric series; the rule for the second family of Bringmann, Lovejoy and Rolen).

- `rule2.py` — 34 checks, about 20 seconds, exact integer and rational power series, no libraries. Part 0: Lemma P208, Theorem 206 (a), (b) at several values of x, the form of P₁ (given Theorem 103), σ = (Q)∞ + 2ΣQ^{2n+1}(Q)_{2n}. Part 1: the family 𝒜_j from its definition (Lemma P209), 𝒜₀ = −σ\*(Q²), 𝒜₋₁ = −σ(−Q) (Theorem 206 (c)), Ramanujan's identity (Corollary 57 (b)), the chain z = −Q^j. Part 2: Observation M78, the rule for F₂(k, ℓ) and F₄(k, ℓ) against the cone sums of (p, p′) = (2k + 2, 2k + 1) for k ≤ 4 and all ℓ.
- `run_log.txt` — the complete output; ends with "all checks passed: True".

Run: `python3 rule2.py > run_log.txt`.

- `check_v196.py` (Claude Opus, 9 Dec 2026): independent check of the whole addendum; output in `run_log_check_v196.txt`.
