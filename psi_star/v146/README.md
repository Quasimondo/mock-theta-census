# psi_star/v146

Script of `docs/addendum-v146.md` (Observation M29 proved for every k: Theorem 143, Lemmas P120 to P122, Corollary 23).

- `paths.py [kmax] [nmax]` (default `8 20`) — five groups, exact arithmetic with Laurent polynomials in Q^(1/4); the paths are enumerated one by one. No packages needed.
  1. Lemma P120: the sum over the paths in the strip 1..k from ρ to r, with an up-step as tail and the positions of the straight vertices as weight, against Q^((r−ρ)(r−ρ+1)/4)·X_L(r, ρ) from the definition of X.
  2. Lemma P121: all cuttings of all words of length ≤ 5 into R ≤ 7 alternating blocks, by the sum of the cuts, against the Gaussian binomial coefficient.
  3. Lemma P122: the contraction of every path of length ≤ 11 in the strips 1..w+1, w ≤ 5, both kinds of end and both values of σ: the image is a path in 1..w with a cutting, the map is injective and onto (by counting), and the formula for W holds.
  4. Theorem 143 (a): Φ(m, N) and Φ³(m, N) summed from the tuples of the rule (e₀, e₀′ as in v101) against the path sums.
  5. Theorem 143 (b): Observation M29 (a), (b) from the tuples of the rule.
- `run_log.txt` — `python3 paths.py` (k ≤ 8, N ≤ 20; 11 seconds).
- `run_log_24.txt` — `python3 paths.py 8 24` (135 seconds).
- `check_v146.py` — independent check by the second model (Claude Opus): Lemmas P120, P121, Theorem 143 (a) from the tuples of v101 with e₀ as there, M29 at k = 9, 10; `run_log_check_v146.txt` (20 seconds).
- `compare_fw.py` — v146 against Foda–Welsh (arXiv:math/9811156) with their definitions as printed (Claude Opus): Theorem 143 (a) is their restricted generating function; Lemma P120 is their (3), (4) with the sign of the normaliser corrected; `run_log_compare_fw.txt` (a few seconds).

Run `paths.py` from inside this folder.
