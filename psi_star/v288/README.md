# `psi_star/v288/`

Verification scripts for [`docs/addendum-v288.md`](../../docs/addendum-v288.md) (the two `g_2` census hits $\mathcal{C}_1(q) = H(-\omega; q)$ and $\mathcal{C}_2(q) = H(\omega; q)$ outside the unit disc via Bringmann–Folsom–Rhoades Theorem 4.2, their overpartition-rank companions, modular sum, Zwegers completion, pure-false-theta convergent-both-sides series, and radial asymptotics).

## Files

- `verify_g2_census_outside.py`: runs all five verification checks (45-dps complex evaluations + exact $\mathbb{Z}[[q]]$ series arithmetic through $q^{120}$):
  - Check 1 (`Lemma P408` & BFR Theorem 4.2 `(4.6)`–`(4.7)`): telescoping boundary correction for $H(x; 1/q)$, exact product difference $H^{(2)}(x; 1/q) - H(x; 1/q) = \frac{(-q;q)_\infty}{(xq, q/x; q)_\infty}$, and BFR `(4.6)`–`(4.7)` at generic complex $(x, q)$ and $x = \pm\omega$.
  - Check 2 (`Theorem 335`): exact $\mathbb{Z}[[q]]$ verification through $q^{120}$ of both outside closed forms for $\mathcal{C}_1(1/q), \mathcal{C}_2(1/q)$, the companion identities for $\mathcal{C}_1^{(2)}, \mathcal{C}_2^{(2)}$, and the vanishing imaginary-part cubic theta identity.
  - Check 3 (`Lemma P409`): exact $\mathbb{Z}[[q]]$ verification through $q^{120}$ of $\mathcal{C}_1(q) + \mathcal{C}_2(q) = 2 + 2\frac{(-q;q)_\infty (q^2;q^2)_\infty^3}{(q;q)_\infty (q^6;q^6)_\infty}$, plus 45-dps checks of the Appell–Lerch representation of $g_2(x; q)$, Zwegers $\mu$-representation of $\mathcal{C}_1 - \mathcal{C}_2$, and the Eichler-integral completion $\mathcal{R}_D(\tau)$.
  - Check 4 (`Theorem 336`): 45-dps checks inside and outside $|q| = 1$ of the pure-false-theta convergent-both-sides series $H^\star(x; q)$, $\mathcal{C}_1^\star(q)$, and $\mathcal{C}_2^\star(q)$.
  - Check 5 (`Corollary 157`): 6-term Bernoulli asymptotic matching at $q \to 1$ ($\mathcal{C}_2$) and $q \to -1$ ($\mathcal{C}_1, \mathcal{C}_2$), contrasting exponential growth of $\mathcal{C}_1(e^{\mp t})$ and $\mathcal{C}_1^{(2)}(e^{+t})$ at $q \to 1$, and cusp decay of $\widehat{\mathcal{C}_1}, \widehat{\mathcal{C}_2}$.
- `run_log.txt`: recorded stdout of `python verify_g2_census_outside.py`.

## Running

```bash
python psi_star/v288/verify_g2_census_outside.py | tee psi_star/v288/run_log.txt
```

## Independent check

Claude Opus 5.5, 27 Dec 2026: `check_v288_opus.py` (own code, nothing imported from `verify_g2_census_outside.py`; Zwegers' μ, ϑ, R from his general definitions; python-flint exact series to q²²⁰, mpmath at 35 digits), log `run_log_check_opus.txt`, 18 checks, all pass, 23 s. Every series is summed directly at the point, including at |q| > 1. No gap. Correction: in Corollary 157 (2) the outside prefactor of 𝒞₂ at q → −1 decays like e^{−5π²/(72t)}, not e^{−π²/(9t)}; the conclusion stands. Literature filed as L20.
