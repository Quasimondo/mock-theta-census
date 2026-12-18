# Addendum v238 code — Universal mock theta function g₃: Jang–Löbrich Conjecture 2.8 and unified radial limits

Verification script for [`docs/addendum-v238.md`](../../docs/addendum-v238.md) (Lemmas P317–P319, Theorems 250–251, Corollaries 102–103) and erratum item 14 in [`docs/errata.md`](../../docs/errata.md).

## Files

- `g3_radial_limits.py` — 5 self-contained checks:
  1. Exact symbolic verification (`sympy`) of the two telescoping polynomial identities of Lemma P318 in $\mathbb{Q}(x, q)$ for $m = 1, \dots, 6$.
  2. Four-way rational identity $G_m = F_m^{\mathrm{tail}} = F_m^{\mathrm{fwd}} = F_m^{\mathrm{Sch}}$ (Theorem 250), cyclic shift equation (Lemma P317), Kang 3-term cancellation $G_m(x) + G_m(\zeta_3 x) + G_m(\zeta_3^2 x) = 0$, and $3k$-reduction for all $m = 1, \dots, 12$, all primitive $m$-th roots of unity $q$, and three complex $x$.
  3. Corrected Conjecture 2.8 of Jang–Löbrich (`arXiv:1504.05365v3`, p. 5; Corollary 102) for $k = 1, \dots, 8$, all primitive $3k$-th roots $q$, and all $x = q^r$; plus explicit disproof of the printed misprint ($q$ for $q^j$) for $k = 2, \dots, 8$ (exact counterexample $k = 2, q = x = \zeta_6$: printed LHS $= -1 - \zeta_6 \neq -1 = \mathrm{RHS}$).
  4. Exact Lemma 3.6 / eq. (7) decomposition for both $\varepsilon = \pm 1$ at generic $(X, Q)$ (also confirming the $(q)_\infty$ for $(q)_\infty^2$ misprint in Lemma 3.6 of `arXiv:1504.05365v3`, p. 8).
  5. Unified radial limit $\lim_{t \to 0^+} (g_3(\zeta_b^a q^A, q^B) - M_{a,b,A,B}^{\varepsilon}(q)) = G_{k'}(X_0; Q_0)$ (Lemma P319, Theorem 251, Corollary 103) across four cases in Jang–Löbrich's previously open regime $3 \mid k'$, $\|\alpha\| < \frac{1}{6}$ (odd and even $k'$, odd and even $hB'$, $A > B$ and $A < B$, and $\alpha$ near $1/6$).
- `run_log.txt` — captured output of `python psi_star/v238/g3_radial_limits.py`.

## Running

```bash
python psi_star/v238/g3_radial_limits.py
```
- `check_v238.py` (Claude Opus, 18 Dec 2026): independent check; output in `run_log_check_v238.txt`.
- `check_v238b.py` (Claude Opus, 18 Dec 2026, a second session): further independent check (exact algebra modulo Φ_m, cusps with 3 ∤ k′, α = 0, α = 1/3; Kang's identity (1) of Jang–Löbrich: 3 for 3i); output in `run_log_check_v238b.txt`.
