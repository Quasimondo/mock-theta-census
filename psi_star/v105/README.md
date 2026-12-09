# psi_star/v105

Scripts of `docs/addendum-v105.md`.

- `components.py [order] [kmax]` — exact power series (python-flint; the weights by sympy). For every k from 2 to kmax, every ℓ, every odd α ≤ 2k + 1 and both families of series (A_α from the Bailey pair relative to 1, B_α from the pair relative to q):
  - the series against its Hecke form (Theorem 113);
  - the series against the positive cone sum of the component (α, β) plus the Laurent polynomial of Corollary 9;
  - the rule of v101 applied to the series against the negative cone sum plus the same Laurent polynomial at 1/Q (Observation M15).
  The last line of the output is `all equal` or the number of failures.
- `run_log.txt` — complete output of `python3 components.py 300 3` (about two minutes). `run_log_k4.txt` — `python3 components.py 100 4`.
- `alpha3.py [order]` — k = 2, the components with α = 3: A. the two components as Rogers' series times the single sums 𝔴_± (Theorem 114 with Observation M15) and the inverse form; B. Theorem 115 (the pairings as characters of M(5,7) with second index 2); C. the finite identities of Lemma P84; D. the weights as Taylor coefficients of one function. `run_log_alpha3.txt` — output at order 300.
- `ternary.py [R]` — §5: Rogers' products as theta series, the isometry of Lemma P85, and the comparison of the two lattice measures on the box |M|, |Y|, |X| ≤ R. `run_log_ternary.txt` — output for R = 60.

- `audit.py [ORD] [JMAX]` — audit of the proof of Theorem 113 and Corollary 9 (added 3 Dec 2026): 1. each specialised Bailey step separately as a power series, with the pairs of Lemma 3.1 of the paper; 2. the two bases and the symmetries of images and targets, symbolically; 3. the sets of Corollary 9 against the cones, for all components with k ≤ 8. `run_log_audit.txt` — output at the defaults.

Needs python-flint and sympy.
- `tried_bailey_a.py [n]` — the Bailey dual of Q^{−n}c_{2n}/(Q)_{2n} relative to a = Q^s, s = 0 … 3 (Claude Opus, 6 Dec 2026; a negative result: denser for s ≥ 1). `run_log_tried_bailey_a.txt` (about two minutes, sympy).
- `check_bailey_lattice.py` — Lemmas 1.1, 1.2 of Agarwal–Andrews–Bressoud, *The Bailey lattice*, at random numerical parameters (Claude Opus, 6 Dec 2026): Lemma 1.2 holds as printed; (1.7) needs aq/σ for ab/σ; the variant in (6.2) of Ding–Sun fails. `run_log_check_bailey_lattice.txt`.
- `check_hikami_lovejoy.py` — H_n(k, ℓ; 1; q) of Bringmann–Lovejoy–Rolen = q^{k−n}C^{(k,ℓ)}_{n−1}(q), the Habiro coefficients of Hikami–Lovejoy (5.10) (Claude Opus, 6 Dec 2026); `run_log_check_hikami_lovejoy.txt`.
- `check_lovejoy_pairs.py` — Lovejoy 2014, (1.8) with K = k, ℓ → k − ℓ, equals H_n(k, ℓ; 0; q) of Bringmann–Lovejoy–Rolen (Claude Opus, 6 Dec 2026); `run_log_check_lovejoy_pairs.txt` (a few minutes, sympy).
- `dual_remainder.py` — §6 item 1 again (6 Dec 2026): the sequence γ_ρ dual to Q^(−i)c_{2i}/(Q)_{2i} for ρ ≤ 18; γ_ρ/(Q^(ρ−1)(Q)_{2ρ}) begins with a sparse series with exponents linear in ρ (2 − 2Q − 2Q^(2ρ−6) + 2Q^(2ρ−3) − 2Q^(2ρ+1) + 2Q^(4ρ−17) − …); needs python-flint; `run_log_dual_remainder.txt`.

- `check_further_v105.py` (Claude Opus, 9 Dec 2026): further independent check of the results the first check left out that need no integrals; output in `check_further_v105_log.txt`.
