# psi_star/v175

Scripts of `docs/addendum-v175.md`: the class of d1151, F(d,e) = sum q^{m^2-mn+n^2+(dm+en)/2}/((-q)_m (-q)_n).

- `constants.py` (20 seconds; python-flint; reads `../../census2/cands2.json`; writes nothing). Run: `python3 constants.py > run_log.txt`.
  - Part 1: the identities of Theorem 172 as Laurent series: (a) for k = -4, ..., 3; (c); and (b) for the 45 pairs with d + e <= 0, |d|, |e| <= 8, by replaying the proof with the single sums carried along.
  - Part 2: Lemma P169 and Theorem 173 in floating point at all primitive roots of even order N <= 16; the closed forms of Xi_{0,0} at -1 and i; the sign twist.
  - Part 3: the zeros of T_s(k; 1/zeta_N) exactly in Z[x]/(cyclotomic polynomial), for the even N <= 120.
  - Part 4: d1243 at q = -e^{-t} in ball arithmetic: the identity of Theorem 172 (c) to the working precision, and the limits of Theorem 174.
  - Part 5: how many members the relations leave free (linear algebra mod 2^61 - 1), for the class and for its sign twist.
- `module.py` (a few seconds; sympy). Run: `python3 module.py > module_log.txt`. The same reduction over Q(q) on the box |d|, |e| <= 8, with the coefficients printed; used for "What did not work" in the addendum.
- `run_log.txt`, `module_log.txt`: the complete outputs; both end with `all checks passed: True`.

Independent check (Claude Opus, 7 Dec 2026): `check_v175.py` (own code; log `run_log_check_v175.txt`); see the note at the top of the addendum.

Stress test (round 21, Gemini Neon (high), 11 Dec 2026): `stress_v21_neon.py` (standalone script covering all 59 results of `v159`–`v175`; log `run_log_stress_v21_neon.txt`, report `docs/psi-star-stress-test-v21_neon.md`).
