# psi_star/v281 — Verification & Arb certificate for addendum v281

This directory contains the self-contained verification and rigorous ball-arithmetic
certification script for `docs/addendum-v281.md` (Lemmas P388–P391, Theorems 318–322,
Corollary 149, Observation M114).

## Files

- `verify_growth_law.py` — Runs six checks:
  1. **Lemma P388 & Theorem 318:** exact symbolic verification of the finite pentagonal
     $q$-binomial identities $A(N) = 1$, $S(N) = 1 - q^N$, Bailey pairs A and B, Watson's
     quintuple product reductions for $\alpha_+, \beta_+$, all four identities of
     `v113` Observation M21 to $p^{80}$, and exact modular cusp exponents for all even
     $2 \le k \le 28$, $\gcd(h, k) = 1$ (explaining $x_- = 1$, $x_+ = 5/7$, and the
     $1/14, 3/14, 1/28$ sign-change anomaly).
  2. **Lemma P389, Theorem 319 & Theorem 320:** pure-paper contour descent checks for
     $M_c$ and $N_c$ across $0^\circ < \arg x \le 90^\circ$, numerical verification of
     $\omega_0(1)$ on $45^\circ, 60^\circ, 75^\circ, 85^\circ$, and exact $k = 2$ radial
     asymptotics of $G(\pm 1)$ and $G'(\pm 1)$.
  3. **Lemma P390 (Arb certificate):** rigorous 64-bit `python-flint` Arb ball-arithmetic
     certification of $\Lambda(a, b; \varepsilon) \le \operatorname{Cl}_2\cos\varepsilon - 0.02$
     for all $\varepsilon \in [6^\circ, 60^\circ]$, $a \ge \frac{\pi}{2\cos\varepsilon}$,
     $b \ge 0$, plus the analytic bound on $[60^\circ, 90^\circ)$.
  4. **Theorem 321:** end-to-end verification of $G(\pm 1)$ and $G'(\pm 1)$ across all
     three crossover regimes ($10^\circ, 45^\circ, 55^\circ, 75^\circ$) with $O(|t|)$ error.
  5. **Lemma P391 & Theorem 322:** rigorous Arb non-vanishing check of $A_\varepsilon(h, k)$
     for all odd $1 \le k \le 45$, $\gcd(h, k) = 1$, end-to-end verification of $G'(\pm 1)$
     at $0/1, 1/3, 1/5, 2/5, 1/7$ for $\alpha = 0^\circ$ and $40^\circ$, and $G(+1)$ at $k = 1$.
  6. **Observation M114:** exact measurement of the termwise barrier
     $\max_{a \ge 1} \rho\log|c_r a_{-r-1}|$ near the tangent at $k = 2$ ($\varepsilon = 2^\circ$–$5^\circ$).
- `run_log.txt` — Captured output of `python psi_star/v281/verify_growth_law.py`.

## Usage

```bash
python psi_star/v281/verify_growth_law.py
```

Requires `sympy`, `numpy`, `mpmath`, and `python-flint`.

## Independent check

Claude Opus 5.5, 26 Dec 2026: `check_v281_opus.py` (own code, nothing imported from `verify_growth_law.py`), log `run_log_check_opus.txt`, 34 checks, all pass, 3.5 min. Exact series for Lemma P388 and every step of Theorem 318 (1); the cusp exponents of Theorem 318 (2) for all k ≤ 84; the constants of Lemma P389; the double sums G(±1), G′(±1) at the radius and on rays at 30°, 50°, 70°; Lemma P390 on a dense grid; Lemma P391 and Theorem 322 at odd cusps; A_ε ≠ 0 for k ≤ 45. Corrections: Lemma P391 (1) needs an additive error (B_{h,k}(n) vanishes, e.g. B_{1,5}(1) = 0); C_g = Cl₂(π/3), not 0.635, in the proof of Lemma P389 (3a) (conclusion unchanged). See the note at the top of the addendum.
