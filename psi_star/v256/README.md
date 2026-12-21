# Addendum v256 scripts (`psi_star/v256/`)

Checks for `docs/addendum-v256.md` (Lemmas P345, P346, Theorem 285, Corollaries 117, 118): the kernel integral J(a/b) in the boundary layer a = c/X. Written by Claude Opus 5.5; checked by a second instance (Claude Fable 5.2, 21 Dec 2026; no gap found; note at the top of the addendum).

## Files

- `kernel_layer.py`: 5 checks: Lemma P345 (J − I as an endpoint integral, against J on the real line); Theorem 285 as a complex number (constant κ_e = (2√5/φ)^{1/2} and phase e^{i(3π/4 − πX/120)}), X = 101 … 1601; Corollary 117; Corollary 118 at odd and even X; Lemma P346 on a grid (as a check of the proved bound). Uses `../v254/faddeev.py`.
- `run_log.txt`: output of `python3 kernel_layer.py` (about 70 seconds).

## Usage

```bash
python3 kernel_layer.py
```

Requires `numpy`, `scipy`, `mpmath` and `python-flint`.
- `check_v254_v256.py`, `run_log_check_v254_v256.txt`: independent check of v254, v255 and v256 by Claude Fable 5.2 (9 checks, 2.5 minutes; own code, no state integral: the theorems are compared with the exact sums S_X and F, the closed form Π and elementary integrals).
