# psi_star/v48: scripts of `docs/addendum-v48.md`

𝒪(q) = Σ q^{m(m+1)/2}/(q²;q²)_m (odd-even partitions) at every root of unity, and OE(n) as a sum over roots of unity with dual terms. Answers to stress test round 4 (`docs/psi-star-stress-test-v4.md`, F2, F3, F5).

Requirements: Python 3, mpmath, python-flint (ball arithmetic). `k1_dual.py` also uses `../v12/common.py`.

| script | what it does | run time |
|---|---|---|
| `roots.py` | Library. `series`: Laplace expansion at one saddle to any order. `candidates`: all saddles of all residue classes at ζ = e(p/N). `expansion`: the expansion of 𝒪(ζe^{−w}) with the selection rule. `direct`, `direct_auto`: direct summation. | – |
| `s1_select.py p N [order] [rays]` | Which saddles are present: least-squares fit of the partial sums over m ≡ r (mod L) by all saddles of the class, with free multipliers. | 5 s |
| `s2_rule.py [NMAX] [K] [NMIN]` | The expansion to w^K against direct sums for all roots of order ≤ NMAX, on five rays, at \|w\| = 1/100 and 1/400. | 25 s |
| `c1_closed.py` | Closed forms at N = 3, 4, 6 (PSLQ, 120 digits); table of E, c₀, \|c₀\|² for N ≤ 12; the integers for N odd. | 1 min |
| `b1_borel.py` | Large orders: the Borel singularity and Stokes constant at q = 1, −1, i, e(1/6). | 2 min |
| `k1_dual.py` | Proposition K (the exact dual formula at q = −1) with state integrals by quadrature. | 1 min |
| `n1_counts.py [NMAX] [QMAX]` | Exact OE(n), n ≤ 40 001, minus the primary terms Z_N (N ≤ 30) and the dual terms, in the order of their rates. Writes the expansions to `layers.pkl` (not in the repository). | 20 min, of which 10 for the 92 terms at N = 2 |
| `d1_dual.py` | The dual coefficients at q = −1 and q = ±i from the exact counts (reads `layers.pkl`; run `n1_counts.py` first). | 10 min |

`run_log.txt` is the complete output of

```
python3 s1_select.py 1 4 10 0.6,-0.6
python3 s1_select.py 1 2 10 0,0.6
python3 s2_rule.py 12 12
python3 c1_closed.py
python3 b1_borel.py
python3 k1_dual.py
python3 n1_counts.py
python3 d1_dual.py
```

Notes.
- All results except Proposition K are formal derivations or numerics; see the labels in the addendum.
- The selection rule in `expansion` (principal saddles only) is an empirical rule, tested by `s1_select.py` and `s2_rule.py`.
- `n1_counts.py` truncates every Bessel series at its smallest term.
