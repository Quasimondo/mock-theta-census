# psi_star/v206

Script of `docs/addendum-v206.md` (the companions of σ in ℚ(√2) and ℚ(√3): the rule gives the known companions in ℚ(√2); a one-parameter identity that joins σ\* with them).

- `quad.py` — 9 checks, 4 seconds, python-flint: Lemma P227 (l ≤ 10); Theorem 216 at five rational a (exact fractions, below Q⁴⁰) and at a = −1, −Q (below Q¹⁶⁰), in all three forms; Lemma P229; Lemma P230 (−6 ≤ j ≤ 6); Corollary 69; the facts of the literature that are used (LL(q) = L(−q), the double sums of Lovejoy, the cone sums of W₁ and W₂); Observation M83 for ℚ(√3).
- `run_log.txt` — the complete output; ends with "all checks passed: True".

Run: `python3 quad.py > run_log.txt`.

- `check_v206.py` (Claude Opus, 10 Dec 2026): independent check; output in `run_log_check_v206.txt`.
