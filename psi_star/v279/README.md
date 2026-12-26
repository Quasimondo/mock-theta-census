# Verification script for addendum v279

Self-contained verification script for `docs/addendum-v279.md` (the $z$-family at an angle inside the disc, completed for all $0 < a \le 1$ and all $0 \le \arg x < 90^\circ$; Lemmas P382–P385, Theorems 313–315, Corollary 147).

## Files

- `verify_angle_full.py` — self-contained Python script (`sympy`, `numpy`, `mpmath`; no imports from other addenda) running all 5 check groups:
  1. **Check 1** (`Lemma P382`): Faddeev $\Phi_b$ strip integral vs product formula, Lemma F, and Lemma S ($K = 2$) at $\arg x = 70^\circ, 80^\circ, 85^\circ$.
  2. **Check 2** (`Theorem 313`): $K = T_{\mathrm{ker}}(1 + O(|x|))$ at $75^\circ$–$85^\circ$, lower-edge inequalities on $[\frac{1}{2}, 1]$, quadrature at $a = 1$ vs v24 Proposition M, and disjointness $\{r_g \ge 0\} \cap \{r_k \ge 0\} = \emptyset$.
  3. **Check 3** (`Lemma P383`, `Theorem 314 (1)`): exact constants at $a = 0.14$, sampling all 5 pieces of $C_{a,\varepsilon}$ across $a \in [10^{-4}, 0.14]$ and $\varepsilon \in [0^\circ, 85^\circ]$, and direct contour integration along $C_{a,\varepsilon}$ for $G/T_{\mathrm{grow}}$.
  4. **Check 4** (`Lemma P384`, `Theorem 314 (2)`): exact symbolic verification of $p_1, p_2, p_3, p_4$ and the Cassini identity, $f_{60^\circ}(\lambda_1(0.14)) < 0$, horizontal-line margins on $[0.14, 1]$, and high-angle quadrature for $G/T_{\mathrm{grow}}$.
  5. **Check 5** (`Lemma P385`, `Corollary 147`): block A-2 linear margins on $(0, 0.16]$ and direct $q$-series tests of $F(z; e^{2\pi i x})$ at 14 previously open points covering $a < 0.05$, $z \to 1$ at $\varepsilon < 40^\circ$, and $60^\circ < \varepsilon < 90^\circ$.
- `run_log.txt` — complete output (all 5 checks pass in ~10.5 s).

## Running

```bash
python psi_star/v279/verify_angle_full.py
```

## Independent check

`check_v279_opus.py` (log `run_log_check_opus.txt`), by Claude Opus 5.5, own code: saddle constants and endpoint values, the five-piece contour and the horizontal line on dense grids, the exact identities of Lemma P384, the margins of Lemma P385, and the law of F against its q-series at five new points. See the check note in the addendum.
