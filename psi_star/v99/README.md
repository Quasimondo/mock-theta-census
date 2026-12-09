# psi_star/v99

Scripts of `docs/addendum-v99.md`.

- `family.py` — the Maass forms of Bringmann, Lovejoy and Rolen for F₁(k, ℓ), F₃(k, ℓ), general k.
  - A: the matrix W_k = (4/√(pp′))·cos(παα′/2p)·cos(πββ′/2p′): W_k² = 1 for k ≤ 6; W₁ = N.
  - B: U_k(−1/τ) = W_k·U_k(τ) and the T-relation from the K-Bessel series, k = 2 (6 components) and k = 3 (12).
  - C: k = 2: the positive halves of four components against q^{Q(a)}F₁(2, ℓ; q), −q^{Q(a)}F₃(2, ℓ; q), exactly to q¹⁶⁰.
  - D: k = 2: the limits of both halves at x₀ = 0, 1/2, 1/3, 2/5 against the finite sums at the root of unity.
- `run_log.txt` — complete output (about two minutes; numpy, mpmath).

- `check_further_v99.py` (Claude Opus, 9 Dec 2026): further check of Theorem 109 and Corollary 6 (k = 2, 3); output in `check_further_v99_log.txt`.
