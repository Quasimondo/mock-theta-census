# Addendum v248 Verification Scripts

All-orders Laplace asymptotics for the state integrals of the $z$-family, explicit first correction $s_1(W)$, four-fold all-orders symmetry of $\mathcal{B}_1, \dots, \mathcal{B}_4$, and unconditional proof of the second term $-2\pi i \bar{s}_1 / X$ (and all higher orders) in `v19` Theorems 6 & 8, `v20` Theorem 10, `v21` Theorem 12 (closing the open marker on Theorem 12), and `v23` Theorem 15 (documented in `docs/addendum-v248.md`).

## Files

- `proof_forward_second_term.py` — Complete verification of all six checks for Lemma P337, Theorems 271–272, and Corollary 112:
  1. Symbolic derivation of $c_1^{\mathrm{int}}(W; 0)$, $c_1^{\mathrm{int}}(W; 1)$, $s_1(W)$, $s_1^{(0)}(W)$ and exact $z = -1$ evaluations ($\bar{s}_1 = \frac{1}{4} + \frac{i\sqrt{3}}{54}$, $\bar{s}_1^{(0)} = -\frac{1}{12} + \frac{i\sqrt{3}}{54}$, $\beta_1(\mathcal{B}_{4,3,2,1}) = \pm\frac{1}{24} \pm \frac{i\sqrt{3}}{54}$).
  2. Exact $\mathbb{Q}(i\sqrt{3})$ computation of all coefficients to order $k = 10$ via the Eulerian-polynomial recurrence $P_{m+1}(u) = u(1-u)P_m'(u)$, verifying the four-fold symmetry of $\mathcal{B}_1, \dots, \mathcal{B}_4$ and $\bar{s}(t) = e^{5t/24}\beta(t)$, $\bar{s}^{(0)}(t) = e^{-t/24}\overline{\beta}(-t)$.
  3. Direct $q, p$-series verification of $\mathcal{B}_1, \dots, \mathcal{B}_4$ against the $7$-term expansion ($O(|t|^7)$ scaling at $|x| = 1/200, 1/400$, $\arg x = 5^\circ$), plus $\mathcal{B}_1(x) / \overline{\mathcal{B}_2(x)} \to 1$ as $\operatorname{Im} x \to 0^+$.
  4. Exact finite sums for $\psi_1^*$ and $\psi_0^*$ at even $X \in \{500, 1000, 2000\}$ and odd $X \in \{501, 1001, 2001\}$ against the $7$-term expansion (confirming $-2\pi i \bar{s}_1 / X$, $-2\pi i \bar{s}_1^{(0)} / X$, and $O(X^{-7})$ residuals down to $\sim 2.4 \times 10^{-18}$).
  5. General-$z$ volume rule (Corollary 112) at $a \in \{1/4, 1/3, 5/6, 1/20\}$ ($X = 400, 800$, $4$-term expansion, $O(X^{-4})$ scaling).
  6. Direct forward-law check inside the sector ($\arg x = 5^\circ$, $|x| = 1/150, 1/300$, $5$-term expansion, $O(|t|^5)$ scaling and leading remainder match).
- `run_log.txt` — Recorded output of `proof_forward_second_term.py`.

## Usage

```bash
python psi_star/v248/proof_forward_second_term.py
```
- `check_v248.py` (Claude Opus, 20 Dec 2026): independent check, 7 checks; output in `run_log_check_v248.txt`. Own formal Laplace expansion; the forward law against the exact finite sums.
