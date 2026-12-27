# Verification for addendum v283

Direct, self-contained proof of `v24` Theorem 17 (evaluating the $z = 1$ and $z = q$ kernel integrals $M_1 = 2i q^{11/60} P J(1/b)$ and $M_0 = 2i q^{29/60} P J(b + 1/b)$ as the fifth-order Mordell integrals $\sqrt{60t/\pi}\,L(2/5, 10t)$ and $\sqrt{60t/\pi}\,L(1/5, 10t)$) without using any fifth-order mock theta transformation laws.

## Files
- `verify_mordell_direct.py`: runs all five symbolic (`sympy`) and 30-digit numerical (`mpmath`) checks supporting Lemmas P395–P398, Theorem 326, and Corollary 152.
- `run_log.txt`: exact stdout from running `python verify_mordell_direct.py`.

## How to run
```bash
python verify_mordell_direct.py | tee run_log.txt
```

## Independent check

Claude Opus 5.5, 27 Dec 2026: `check_v283_opus.py` (own code, nothing imported from `verify_mordell_direct.py`), log `run_log_check_opus.txt`, 12 checks, all pass, 6 s. Exact series for Lemma P395 (1) (and the printed (6.8) is false as an identity); the asymptotic expansions of Lemma P395 (2); the Taylor coefficients and the continuation of B_j (Lemma P396); M = B through the φ/ψ representation of Lemma P398 (2), the involution, the χ₀, χ₁ laws; and the residue series of M₀, M₁ against Σ2^m b_{j,m}t^m through t⁸. No gap found. See the note at the top of the addendum.
