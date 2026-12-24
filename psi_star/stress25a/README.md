# Stress test round 25a

Brief: `docs/psi-star-stress-test-brief-v25a.md`. Report: `docs/psi-star-stress-test-v25a.md`.

Own code only. Nothing from `psi_star/v210` … `v232`, `stress23c`, `stress24a`, `stress24b` was imported, copied or opened. The eight exact values per series in `psi_star/v45/run_log.txt` are used as reference data. Tools: python-flint 0.9 (arb/acb balls, power series), mpmath, numpy. No random numbers.

| script | block | time |
|---|---|---|
| `cert_E.py` | P1: certificates of Lemma P275 (a), (b) (v220) and Lemma P278 (a)–(c) (v221), adaptive cells with rederived derivative bounds; true maxima; P275 (c) | ~4 min |
| `cert_P269.py` | P1: certificate of Lemma P269 (a)–(e) (v218), acb enclosures on whole boxes, adaptive bisection (no Lipschitz constants); true extremal values | ~3 min |
| `coeffs.py 162` | α_j, β_j for j < 162 from the recipe (S) of v213 (Gaussian change of variables, one Kronecker-packed power series exp); two precisions compared; against v45 for j ≤ 8; writes `coeffs_162.pkl` | ~7 min |
| `exact.py 160000` | exact OE(n), c(n), V₁(n), p(n), g(n) to n = 160 000 from their definitions, 32 primes + CRT, checked by (L1), a direct integer computation to 3000 and a second set of primes; writes `exact_160000.pkl` | ~8 min |
| `large_n.py` | P1: Theorems 231, 233, 243 at 20 n in [3·10⁴, 10⁵]; the remainder of Theorem 243 split by period on windows of 12 n | ~2 min |
| `p2_large_order.py` | P2: v214 Observation M86 to j = 161, the rate S from the coefficients alone, Lemma P255 | ~1 min |
| `p2_v221.py` | P2: v221 Corollary 88 (i), Corollary 87 (a), (b), Observation M88 (a)–(c) | ~9 min |
| `p3_v224.py` | P3: v224 Observations M90 (b), (c), M91, M92 to twice the ranges of the text | seconds |

`./run_all.sh` runs everything in this order and writes `run_log.txt`. The pickles are not committed.
