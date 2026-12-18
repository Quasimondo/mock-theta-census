# Addendum v241 code — Unconditional non-vanishing of S'_{m-1}(1; ζ) for all odd 5 | m (resolving Observation M99 of v237) and complete radial asymptotic of ψ₀(q) = q F(q; q) at every root of unity

Verification script for [`docs/addendum-v241.md`](../../docs/addendum-v241.md) (Lemma P325, Theorems 258–259).

## Files

- `v241_verify.py` — 3 self-contained checks using `sympy` (symbolic verification over $\mathbb{F}_5$), exact arithmetic in $(\mathbb{F}_5[z]/(\Phi_r(z)))[\pi]/(\pi^{d_a + 1})$, and 50-digit `mpmath`:
  1. Lemma P325(a)–(b): exhaustive check of all 15 ordered-sum tuples in $\mathbb{F}_5$ with $k + \sum a_i \le 4$, length-4 column sums mod 5, and symbolic verification of the coordinate-free identity $K_r = -r t_B (UB) + (-r t_B^2 + 2 t_B t_C) U + 3 r t_B^2 I$ in $M_2(\mathbb{F}_5)$ for arbitrary nilpotent $U$, traceless $B$, and arbitrary $C$ (any $\operatorname{tr} C$).
  2. Lemma P325 & Theorem 258: exact verification of $N_{5^a r}(1; q) = 3I + \pi^{2 \cdot 5^{a-1}} D_r + O(\pi^{2 \cdot 5^{a-1}+1})$, $N'_{5^a r}(1; q) = \pi^{2 \cdot 5^{a-1}-1} K_r + O(\pi^{2 \cdot 5^{a-1}})$, and $v_{\mathfrak{p}_5}(S'_{m-1}(1; \zeta)) = 2 \cdot 5^{a-1} - 1$ for $m = 5, 15, 25, 35, 45, 55, 65, 75, 125, 175$.
  3. Theorem 259: verification of $|\mathfrak{g}(y) V_1|/(m/2)^{1/2}$ across all 257 primitive odd-order roots $m \le 35$ (error $\le 1.74 \times 10^{-48}$), direct `v234` identities for $5 \mid m, h \equiv \pm 2 \pmod 5$ (error $\le 6.81 \times 10^{-47}$), and direct radial asymptotics of $\psi_0(\zeta e^{-t})$ at 9 odd cusps (all 4 classes mod 5) and 6 even cusps.
- `run_log.txt` — captured output of `python psi_star/v241/v241_verify.py` (6.52s, all 3 checks passed).

## Running

```bash
python psi_star/v241/v241_verify.py
```
- `check_v241.py` (Claude Opus, 18 Dec 2026): independent check; output in `run_log_check_v241.txt`.
