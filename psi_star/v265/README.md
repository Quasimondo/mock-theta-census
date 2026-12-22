# Addendum v265 scripts (`psi_star/v265/`)

Checks for `docs/addendum-v265.md` (Lemmas P359, P360, Theorem 298, Corollaries 132, 133): the kernel term of Theorem Z for x → 0 at an angle, 0 ≤ arg x ≤ 60°. Written by Claude Fable 5.2; checked by Claude Opus 5.5 (`check_v265.py`; see the check note at the top of the addendum). The proofs do not use the script.

## Files

- `kernel_angle.py`: 6 checks. Faddeev's function at complex x is computed from its product formula Φ_b = (−q^{1/2}e^w; q)_∞/(−p·e^{w/x}; p²)_∞ (convergent for Im x > 0), in double precision with logarithms. (1) the rates of Lemma P360; (2) the same integral on two admissible lines; (3), (4) Theorem 298 (a), (b) against 1/(1 − 2z) and c₁·t; (5) Corollary 133 and K against its saddle value; (6) F from its q-series against G + K + the kernel term, with G by quadrature through its saddle.
- `run_log.txt`: output of `python3 kernel_angle.py` (63 seconds).

## Check files (Claude Opus 5.5)

- `check_v265.py`: the independent check (4 checks).
- `run_log_check_v265.txt`: its output.
