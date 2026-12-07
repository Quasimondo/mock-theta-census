# v172: the class with (−q)_m at the roots of unity of odd order

Script of `docs/addendum-v172.md`.

- `classc_odd.py` (35 seconds; log `run_log.txt`; python-flint, mpmath; reads `../../census2/cands2.json`, writes nothing).
  - Part 1: the constants Ω_{d,e}(ζ): N = 1 gives 2φ/√5; the closed form of P_e(w); the smallest moduli at the primitive roots of odd order N ≤ 21 (no zero).
  - Part 2: Theorem 166 at ζ = 1, e(1/3), e(2/5), e(1/7), t down to 6.25·10⁻⁵: the six census functions divided by E_C against Ω; the bound of Lemma P166 (b). Φ(e) is computed by its recurrence downwards and checked against the series.

Independent check (Claude Opus, 7 Dec 2026): `check_v172.py` (own code; log `run_log_check_v172.txt`); see the note at the top of the addendum.
