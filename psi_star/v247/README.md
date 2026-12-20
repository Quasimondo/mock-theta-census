# Addendum v247 Verification Scripts

Unconditional proofs of both parts of Observation M101 of `docs/addendum-v245.md` (documented in `docs/addendum-v247.md`).

## Files

- `proof_m101.py` — Complete verification of all six checks for Theorems 269–270, Lemma P336, and Corollaries 110–111:
  1. Exact $q$-series match for Theorem 269 to $M = 1000$ ($> 27\times$ valence bound $36$ on $\Gamma' = \Gamma_0(80) \cap \{d \equiv \pm 1 \pmod 5\}$), plus Corollary 110 vanishing classes and mod-8 representations of $\Phi_6, \Psi_0$.
  2. `mpmath` (30-digit) shadow cancellation ($\sim 10^{-31}$) and weight-$3/2$ modularity on $\Gamma'$ ($\sim 10^{-17}$) across 6 matrices covering all $d \bmod 20 \in \{1, 9, 11, 19\}$ and both $(2/d) = \pm 1$.
  3. Lemma P336 integrality and mod-2 Hurwitz parity $c_D(E_B) \equiv 3 H(D) \pmod 2$ for all $750$ values $D \equiv 3 \pmod 8$, $D \le 6000$.
  4. Theorem 270 exact integer formula for $3 c_D(F_{10})$ vs direct Pell-orbit sum ($\sim 10^{-29}$), Sturm mod-2 verification for all $750$ values $D \le 6000$ ($125\times$ threshold $D \le 48$ from bound $96$ on $h^2 \in M_4(\Gamma_0(160))$), and odd-$j$ Hurwitz parity identity on all $300$ values with $(D/5) = +1$.
  5. `mpmath` modularity of $h \in M_2(\Gamma_0(160), \chi_{40})$ and $h^2 \in M_4(\Gamma_0(160))$ ($\sim 10^{-18}$).
  6. Corollary 111 mod-8 Hurwitz congruence on $n = 8k + 2$ ($\phi_{10}$) and $n = 8k + 4$ ($\psi_{10}$) for $300$ values ($n < 1200$).
- `run_log.txt` — Recorded output of `proof_m101.py` (all 6 checks pass in ~2.9 s).

## Usage

```bash
python psi_star/v247/proof_m101.py
```

- `check_v247.py` (Claude Opus, 20 Dec 2026): independent check, 11 checks; output in `run_log_check_v247.txt`. Uses `../v244/hurwitz12.c`, which it compiles itself.
