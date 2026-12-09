# psi_star/v85

Numerical and exact checks for `docs/addendum-v85.md`: the member y = q of the family, 𝒢(z; q) = Σ zⁿq^{n(n+1)/2}(q;q)ₙ. At z = −1 it is the series F₁(1, 1; q) of Bringmann, Lovejoy and Rolen (arXiv:1603.01783), the positive half of a Maass waveform; the script tests that identification, the negative half P as the other side, a closed form for P, and the rule that produces it.

Requires: Python 3 with mpmath. No other file of the repository is used.

| file | content | time |
|---|---|---|
| `member_q.py` | (1) The equation of 𝒢, the shift y → yq of the family, Theorem 32 at y = q. (2) Exact coefficients to q³⁰⁰⁰: the Hecke-type double sum of Bringmann–Lovejoy–Rolen (Proposition 3.2, k = ℓ = 1) against the definition; sizes of the coefficients at z = ∓1. (3) The series P over the negative cone with weight ½ on the boundary; radial limits of 2P at seven roots of unity against −2𝒢(−1; 1/ζ). (4) Observation M2: the open cone as ½[Hi(−1)Tt(1) + Hi(1)Tt(−1)], exactly to Q⁴⁰ and at two complex Q; the boundary series as a product. (5) Theorem 86 (c) on the lattice z = −Qᵏ and its two lemmas; Observation M3 at ζ = 1 (360 digits) and ζ = −1 (497 digits). | 3 min |
| `member_q.py long` | additionally M3 at ζ = −1 (954 digits), e^{2πi/3} (1068 digits) and i (about 1300 digits) | about 40 min |
| `run_log.txt` | complete output of the short run | |
| `run_log_long.txt` | the lines of the long runs for ζ = −1 and e^{2πi/3}, from the session (same class `Side`, same parameters; the run for ζ = i was not finished) | |

The sums of tails lose about π²/(3ε·log 10) digits at distance ε from the unit circle; the working precision is set accordingly.

- `check_further_v85.py` (Claude Opus, 9 Dec 2026): further independent check of Theorem 86; output in `check_further_v85_log.txt`.
