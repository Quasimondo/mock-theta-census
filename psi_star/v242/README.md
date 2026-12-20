# Addendum v242 code — Complete resolution of the Jang–Löbrich boundary case ‖k'(a/b + Ah/k)‖ = 1/6 for radial limits of g₃(ζ_b^a q^A, q^B)

Verification script for [`docs/addendum-v242.md`](../../docs/addendum-v242.md) (Lemmas P326–P327, Theorem 260, Corollary 104).

## Files

- `g3_boundary_limits.py` — 4 self-contained high-precision checks (`mpmath` at 50–80 digits):
  1. Lemma P326(a): exact Fermat-curve product identity $T_m(x_1, x_2; q)^m \prod_{i=0}^{m-1} (1 - x_1 q^i)^i (1 - x_2 q^{i+1})^{i+1} = C_m(q) x_1^{m(m-3)/2} x_2^{m(m+1)/2}$ on $(1 - x_1^m)(1 - x_2^m) = 1$, exact evaluation of $C_m(q)$ and $|C_m(q)| = m^{m/2}$, and the two-variable reversal and telescoping identities across $m = 1, \dots, 10$ (18 pairs $(m, h)$).
  2. Lemma P326(b): exact algebraic identity $L_{\mathrm{EM}} = C_0(X_0; Q_0) + 3(\frac{1}{2} - \frac{A}{B}) R(X_0; Q_0)$ across 128 boundary tuples ($m = 1, \dots, 9$, both $\alpha \in \{1/6, 5/6\}$, multiple $A/B$), plus verification of the exact algebraic Laurent expansion $G_m(X_0 e^u; Q_0) = R/u + C_0 + O(u)$.
  3. Lemma P327: Poisson-summation exponential decay $|\mathrm{AL}_\varepsilon(X, Q)| = O(\exp(-\pi^2/(18 (k')^2 B t)))$ at $\|\alpha\| = 1/6$ across 6 diverse boundary cusps (odd/even $k'$, $3 \mid k'$, $hB' \not\equiv 1 \pmod{k'}$, $A < 0$).
  4. Theorem 260 & Corollary 104: direct numerical radial limits of $g_3(\zeta_b^a q^A, q^B) - \frac{1}{2} M_{a,b,A,B}^\varepsilon(q)$ across 11 diverse boundary cusps (odd/even $k'$, $3 \mid k'$, $hB' \equiv 1$ and $hB' \not\equiv 1 \pmod{k'}$, $A < 0$, $A = 0$, $0 < A < B$, $A > B$, $\alpha = 1/6$ and $\alpha = 5/6$), confirming $O(t)$ convergence and $X \leftrightarrow Q/X$ invariance.
- `run_log.txt` — captured output of `python psi_star/v242/g3_boundary_limits.py`.

## Running

```bash
python psi_star/v242/g3_boundary_limits.py
```
- `check_v242.py` (Claude Opus, 18 Dec 2026): independent check; output in `run_log_check_v242.txt`.
- `check_v242_jl44.py` (Claude Opus, 20 Dec 2026): Jang–Löbrich §4.4 against Theorem 260 (k′ = 1, 2, 4, 5, 7); output in `run_log_check_v242_jl44.txt`.
