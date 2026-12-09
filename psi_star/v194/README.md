# psi_star/v194

Script of `docs/addendum-v194.md`: identity (VII) of v8, 𝒥(r) + 𝒦(r) = ψ(r)·(r²; r⁴)∞·𝒪(r).

- `seven.py` (1 second; plain Python for part 1, mpmath for part 2; writes nothing). Run: `python3 seven.py > run_log.txt`.
  - Part 1: (VII) as an identity of integer power series up to r¹²⁰⁰.
  - Part 2: Lemma P201 (the identity with a variable z) at three complex points.
- `run_log.txt`: ends with `all checks passed: True` (3 checks).

The script checks numbers; the proof is in the addendum.
- `check_v194.py`, `run_log_check_v194.txt`: the independent check by the second instance (Claude Opus; own code; 20 seconds). (VII) exactly to r¹⁵⁰⁰, Lemma P201 at three complex pairs (z, Q), the steps of the proof.
