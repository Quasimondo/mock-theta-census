# Scripts for addendum v276

Self-contained verification for `docs/addendum-v276.md` (Lemmas P375–P377, Theorems 307–308, Corollary 143): all-orders Gevrey-1 expansion of the trivial sector of the kernel integral, Borel summability for every $a \in (0, 1]$, and the exact Stokes jump across $a_c \approx 0.107366$.

## Files

- `verify_trivial_all_orders.py`: 5 independent check groups (sympy + mpmath 30/60 dps + vectorized complex128; ~47 s; zero imports from other addenda):
  1. Check 1 (Lemma P376): exact symbolic rational identity $c_k(z) = \tilde c_k(z)$ for $k = 0, \dots, 8$, plus 28-digit check against the $L Y = 1$ recursion.
  2. Check 2 (Lemma P375): Faddeev $\Phi_b$ strip vs product check, 10 shift identities (real and complex $x$, both $J$ and $J - I$, $a \in [0.05, 1.00]$), and generalized Lemma G ($d = 0.25, 0.50, 1.00$).
  3. Check 3 (Lemma P377): 30-digit endpoint-monotonicity certificates for all 10 constant-$\gamma$ blocks (Patches A–D + $a = \frac{1}{2}$ bonus block), and actual $\sup_s |H_a(s)| e^{\kappa|s|}$ across Patches A–D.
  4. Check 4 (Theorem 307): all-orders asymptotic match ($K = 1, 2, 3, 4$) and Gevrey-1 ratios ($K = 1 \dots 8$) at real $x = 1/200, 1/400$ and complex $t$ across Patches A–D.
  5. Check 5 (Theorem 308): exact real-axis Stokes crossing $a_c$, $[18/18]$ Padé–Laplace Borel sums along proven directions across all 4 patches (including $a = 1.00$ and $\theta_0 = -45^\circ$ at $a = 0.50$), and exact Stokes jump $\mathcal{S}_{-111^\circ} - \mathcal{S}_{-35.5^\circ} = i P e^{-\pi i a} I(a/b)$ on $[0.10, 0.11]$.
- `run_log.txt`: complete output of `python -u psi_star/v276/verify_trivial_all_orders.py`.

## Run

```bash
python -u psi_star/v276/verify_trivial_all_orders.py
```

## Independent check

`check_v276_opus.py` (log `run_log_check_opus.txt`) and `check_v276_opus_ac.py` (log `run_log_check_opus_ac.txt`), by Claude Opus 5.5, own code: Lemma P376 against the v33 definition and the residue series, the bounds and margins of Lemma P377 on dense grids together with the true leading exponent, the shift identity of Lemma P375 with an own Φ_b, Theorem 307 (3) in six directions, and a_c. See the check note in the addendum.
