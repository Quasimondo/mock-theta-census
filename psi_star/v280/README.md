# Addendum v280 verification and Arb certificate (`psi_star/v280/`)

Supports [`docs/addendum-v280.md`](../../docs/addendum-v280.md) (extended Borel summability of $\Phi_1, \Phi_0$, and $\mathcal{F}(z; t)$, and exact Stokes jumps across $\arg t = \mp 17.15^\circ$ at $a = \frac{1}{2}$ and across $\arg\xi_{\mathrm{ker}}(a)$ on $a \in [0.05, 0.55]$).

## Files

- `certify_borel.py`: rigorous `python-flint` (Arb) ball-arithmetic certificate for Lemma P387 across all 12 patches (`J-half`, `JI-half`, `J-1`–`J-6`, `JI-1`–`JI-4`), covering straight rays $\Gamma_\gamma$, the one-bend left contour $L_1 \cup L_2$ for $J$ at $a = \frac{1}{2}$, and the one-bend right contour $R_1 \cup R_2$ for $J - I$ on $\varepsilon \in [-30^\circ, 0^\circ]$, including analytic tail bounds and four negative control tests.
- `certificate.json`: machine-readable summary of the 64-bit certified atlas (12 patches, 308,747 Arb boxes).
- `run_log_certify.txt`: full output of 64-bit certification + 4 negative controls + 128-bit re-certification.
- `verify_stokes_borel.py`: self-contained end-to-end numerical checks (homotopy, shift identity, and uniform integrand bounds directly on the bent contours; `[60/60]` Padé–Laplace Borel sums and exact Stokes jumps across $\mp 17.15^\circ$ for $\psi_1^*$ and $\psi_0^*$; `[22/22]`–`[26/26]` Padé–Laplace Borel sums and exact Stokes jumps across $a \in [0.06, 0.54]$ and $a = 1$).
- `run_log.txt`: full output of `verify_stokes_borel.py`.

## Reproduction

```bash
python certify_borel.py --bits 64 --negative-test
python certify_borel.py --bits 128 --no-write
python verify_stokes_borel.py
```

## Independent check

Claude Opus 5.5, 26 Dec 2026: `check_v280_opus.py` (own code; only the block parameters are read from `certificate.json`), log `run_log_check_opus.txt`, all pass. It recomputes the exponents of Lemma P387 on a dense grid for all 12 patches, the sector coverage and the Borel intervals, the position of every patch relative to arg ξ_ker(a), the choices (θ₋, θ₊) of Theorem 317 (2), and sup |H(s)| e^{κ|s|} with its own Φ_b on three bent contours. Correction: θ₊ = −13° (not −12°) on [0.35, 0.55] in Theorem 317 (2), and < −130.5° (not < −132°) in §6 item 2; see the note at the top of the addendum.
