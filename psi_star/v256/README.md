# Addendum v256 scripts (`psi_star/v256/`)

Checks for `docs/addendum-v256.md` (Lemmas P345, P346, Theorem 285, Corollaries 117, 118): the kernel integral J(a/b) in the boundary layer a = c/X. Written by Claude Opus 5.5; **not yet checked by a second instance**.

## Files

- `kernel_layer.py`: 5 checks: Lemma P345 (J − I as an endpoint integral, against J on the real line); Theorem 285 as a complex number (constant κ_e = (2√5/φ)^{1/2} and phase e^{i(3π/4 − πX/120)}), X = 101 … 1601; Corollary 117; Corollary 118 at odd and even X; Lemma P346 on a grid (the only part a proof relies on). Uses `../v254/faddeev.py`.
- `run_log.txt`: output of `python3 kernel_layer.py` (about 70 seconds).

## Usage

```bash
python3 kernel_layer.py
```

Requires `numpy`, `scipy`, `mpmath` and `python-flint`.
