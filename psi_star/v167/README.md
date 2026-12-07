# v167: f₀ and f₁ at q = −1, and the leading constants of the twelve census functions

Script of `docs/addendum-v167.md`.

- `limits.py` (10 seconds; log `run_log.txt`; python-flint, mpmath; reads `../../census2/cands2.json`, writes nothing).
  - Part 1: Lemma P161: the two-sided bound for a_n = |q^{n²}/(−q)_n| at q = −e^{−t}, the ratio of neighbours, the position of the largest term.
  - Parts 2 and 3: Theorem 159 (f₀ < 0, f₁ > 0, the bounds for |f₀|, f₁/f₀ against −φ) and Corollary 34 (𝔉/f₀ for the twelve census functions at t = 0.01, 0.005, 0.0025 against the limits ±2, ±2φ, ±2φ², ±2/φ).

Independent check (Claude Opus, 7 Dec 2026): one script for v165 to v168, `../v165/check_v165_168.py` (log `../v165/run_log_check_v165_168.txt`); see the note at the top of the addendum.
