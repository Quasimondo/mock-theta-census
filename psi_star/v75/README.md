# psi_star/v75: script of `docs/addendum-v75.md`

The other halves: the bilateral sum of the pair u, v of the sign twist is 𝔣^{−2} times the homogeneous solution D₊ (Lemma P43); the other halves of the pair satisfy the law of the pair (Theorem 70); f₁\*, f₀\* through the same integrals as ψ₁\*, ψ₀\* (Lemma P44); the two halves below the axis (Theorem 71).

Requirements: Python 3, mpmath. Part a needs no library. Parts b, c import `psi_star/v39/twist.py` (N, M of the pair above the axis) and `psi_star/v38/other.py`; part d imports `psi_star/v72/cusp1.py`.

| script | what it does | run time |
|---|---|---|
| `halves.py [a b c d] [order]` | (a) exact power series to order 300: Lemma P43, the theta product, identities (I), (II). (b) above the axis, three τ, 20 digits: the law for w and for the other halves, 𝔟 = M·𝔟′, 𝔟 = 𝔣^{−2}D₊. (c) above the axis, two x: both halves of F at z = −1, −q through the same kernel and state integrals; ℳ·𝔟(−p) = ½θ₄·(R₁, −R₀/q). (d) below the axis, two x, 22 digits: 𝒩 + ℳ·G₁(−P) = (X + E(Z)σ^h)U₊ + Y·U₋ for E = 0, 1, Z; U₊ = (−Q;Q)∞(R₀(Q), −Q·R₁(Q)). | a: 2 s; b–d: 45 s |

`run_log.txt` is the complete output of `python3 halves.py`.
