# `psi_star/v289/`

Verification script for [`docs/addendum-v289.md`](../../docs/addendum-v289.md) (resolving `v277` §5 items 3 and 4: Cohen's $\sigma$ at $e(-h/N)$ for all $N$ — even and odd — and all coprime $h \ge 1$ directly from Cohen's Maass form $u(z)$ via the exact Fricke involution law).

## Files

- `verify_cohen_sigma_all_roots.py`: runs all four verification check groups:
  - Check 1 (`Lemma P410`): single-mode Green's-form integral in both $\mathbb{H}$ and $\mathbb{H}_-$ (40 dps), Fricke symmetry of $u(i t)$ and $u_x(i t)$, and the exact Fricke involution identity $f(-1/(2z)) + \sqrt{2}\,z\,f(-z) = H_{W_2}(z)$ at complex $z \in \mathbb{H}$ ($\operatorname{Re} z > 0$) and at 10 positive rationals $x = p/q$.
  - Check 2 (`Lemma P411`): exact moments $A_{2k} = (-1)^k\pi^{2k}\widehat{f}_{2k}$ and $A_{2k+1} = (-1)^k\pi^{2k+1}\widehat{f}_{2k+1}$ ($k = 0 \dots 4$), exact Artin $L$-values $L_{\mathrm{odd}}(2k+1), L_{\mathrm{even}}(2k+2)$, large-order ratio of $\widehat{f}_{16}$, and the explicit non-asymptotic Gevrey-1 remainder bound $B_K(x)$.
  - Check 3 (`Theorem 337`): all-orders asymptotic verification ($J = 0 \dots 5$) of $\sigma(e(-h/N))$ for odd $N$ ($h = 1$), even $N$ ($h = 1$), and $h \in \{2, 3, 5, 7\}$ (both parities of $N$), up to $N = 1003$ at 180 dps.
  - Check 4 (`Corollary 158`): non-vanishing check $\min |\sigma(e(p/q))| = 2$ over all reduced $1 \le q \le 100$, and `v187` sum $\sum_{i < M}(-\zeta; \zeta)_i$ at $e(-h/N)$ for $h = 3, 5$ and even $N = 400, 402$.
- `run_log.txt`: recorded stdout of `python verify_cohen_sigma_all_roots.py`.

## Running

```bash
python psi_star/v289/verify_cohen_sigma_all_roots.py | tee psi_star/v289/run_log.txt
```

## Independent check

Claude Opus 5.5, 27 Dec 2026: `check_v289_opus.py` (own code, nothing imported from `verify_cohen_sigma_all_roots.py`; T(n) exact from the q-series, the Fricke law of u tested before use), log `run_log_check_opus.txt`, 20 checks, all pass, 127 s; `ray_test_opus.py`, log `run_log_ray_test_opus.txt`: the Γ_{2π/3}-integral of Lemma P411's proof is the wrong function for π/3 < arg z ≤ π/2 (off by 0.40 at 76°, 2.04 at z = 1.5i), Γ_{π/3} is right (2·10⁻²¹). Correction entered in the addendum; the statements stand.
- `check_v289_fable.py` (Claude Fable 5.2, 27 Dec 2026; own code; about 25 minutes) with `run_log_check_fable.txt`: a second, numerical check of Lemmas P410, P411 and Theorem 337 (13 checks; see the note at the top of the addendum).
