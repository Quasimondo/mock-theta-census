# Verification for addendum v285

Complete asymptotic theory of the mirror odd–even series $G(-1; q) = \mathcal{O}(1/q) = v_5(q) = \sum_{m \ge 0} (-1)^m q^{m(m+1)/2}/(q^2; q^2)_m = \sum_{n \ge 0} g(n) q^n$: all-orders Galois-conjugate expansion at $q = 1$, sharp circle-method theorem with fourth-root term, and exact sign-change law.

## Files
- `verify_mirror_oddeven.py`: runs all five symbolic (`sympy`, exact $\mathbb{Q}(\sqrt{5})$ arithmetic) and 40–80-digit numerical (`mpmath`) check groups supporting Lemmas P401–P403, Theorems 328–329, Corollary 154, and Observation M116.
- `run_log.txt`: exact stdout from running `python verify_mirror_oddeven.py`.

## How to run
```bash
python verify_mirror_oddeven.py | tee run_log.txt
```

## Independent check

Claude Opus 5.5, 27 Dec 2026: `check_v285_opus.py` (own code, nothing imported from `verify_mirror_oddeven.py`; α_j, β_j from my own recipe of `psi_star/v214/check_v214.py`), log `run_log_check_opus.txt`, 13 checks, all pass, 45 s. Lemma P401 (exact supremum in s: 0.0383), Lemma P402, Theorem 328 (O(|τ|⁶) agreement with the Galois-conjugate series, and the control with +τ), the wide-sector bound, Lemma P403, Theorem 329 and Corollary 154 against exact g(n) to 10⁴, Observation M116. No gap found. See the note at the top of the addendum.
