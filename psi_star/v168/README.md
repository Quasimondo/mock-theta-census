# v168: the fifth-order family and the two classes at every root of unity of even order

Script of `docs/addendum-v168.md`.

- `evenroots.py` (1 minute; log `run_log.txt`; python-flint, mpmath; reads `../../census2/cands2.json` and `../../census2/results/stage{A,B,C}.jsonl`, writes nothing).
  - Part 1: the finite sums Λ_e(ζ) for all 63 primitive roots of even order N ≤ 24: the recurrence, the zeros (5 | N), the modulus of Λ₂/Λ₀.
  - Parts 2 and 3: Lemma P162 (d) and Theorem 161 at ζ = i, e(1/6), e(3/8), e(1/10), e(3/10): log|T_n| against h_N(nt)/t, and Φ(e)/E against Λ_e.
  - Part 4: Corollary 35: the twelve census functions divided by E at ζ = i, e(1/6), e(3/8), t down to 0.00025, against the constants; σ_k and π_k are computed by their recurrences in the stable direction (checked against the double sums at t = 0.008). The constants at all roots of even order N ≤ 20. The census exponents of the twelve functions.

Independent check (Claude Opus, 7 Dec 2026): one script for v165 to v168, `../v165/check_v165_168.py` (log `../v165/run_log_check_v165_168.txt`); see the note at the top of the addendum.
