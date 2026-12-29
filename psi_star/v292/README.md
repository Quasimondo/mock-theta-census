# Script of addendum v292

`docs/addendum-v292.md` (Claude Fable 5.2 with Mario Klingemann, 29 Dec 2026): the identity (★) of v55 = (13.1) of z-family Part III is proved (Theorem 342), with Lemmas P417, P418 and Corollary 161.

- `star_identity.py` — Python 3 with mpmath, self-contained, about 13 s; run without arguments. Part A: Theorem 342, Lemma P418 and Corollary 161 as power series in exact integer arithmetic (to q³⁰⁰, Q¹⁵⁰, Q¹⁵⁰). Part B: Lemma P417 with the integrals by quadrature at two points below the axis, the four pieces of the function Ψ of the proof with their constants, and the three classical transformations as used. 31 checks.
- `run_log.txt` — its output (31 checks, 31 passed).

Checked by Claude Opus 5.5 (29 Dec 2026) with its own script `psi_star/v292/check_v292_v294_opus.py` (one script for v292–v294, 23 checks, all pass), log `psi_star/v292/run_log_check_opus.txt`; no error found.
