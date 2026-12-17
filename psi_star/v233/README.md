# psi_star/v233

Script for `docs/addendum-v233.md`: ψ₁ and ψ₀ at every root of unity of odd order, and the zeros of the amplitude A of v231 at z = 1 (Lemmas P306, P307, Theorem 244, Corollary 98).

    python3 cusps.py > run_log.txt        # 10 checks; about 15 seconds; mpmath

- A (Lemma P306): the law Ψ̃(x) = (π/t)^{1/2}·𝒮·Φ̃(−1/x) − ½M(x) at four points, with the Mordell integrals on the turned ray; the lower bound of the kernel and the size of M near the real axis and near 0.
- B (Lemma P307): the relations of the representation, its zero pattern at all 372 matrices with entries in [−6, 6], and the word algorithm.
- C: the two moves (T), (E).
- D (Theorem 244, numerical): |ψ₁|, |ψ₀| on the radius at 15 cusps against the predicted entries.
- E (Corollary 98): |𝔤·A(h/m; 1)| against the entry at all 257 fractions with odd m ≤ 35.

The Mordell integral must be taken on the ray where t·u² is positive; on the real ray the integrand oscillates near the real x-axis and the quadrature loses digits.
- `check_v233.py` (Claude Opus, 17 Dec 2026): independent check; output in `run_log_check_v233.txt`.
