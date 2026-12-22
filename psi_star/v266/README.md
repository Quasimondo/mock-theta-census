# Addendum v266 scripts (`psi_star/v266/`)

Exploration for `docs/addendum-v266.md` (Lemma P361, Observations M110, M111): the growing integral I((a−1)/b) for x → 0 at an angle. Written by Claude Fable 5.2; checked by Claude Opus 5.5 (`check_v266.py`; see the check note at the top of the addendum). No state integral is computed; the scripts study the height function of the integrand on a grid.

## Files

- `mountain_pass.py`, `run_log_mountain_pass.txt`: the minimax level between the two ends of the contour, by bisection with a flood fill, for 9 values of a and 8 angles from 0° to 85°; whether the ends are connected through a small disc at the saddle w₀ and whether they are connected below the saddle level without it (Observation M110).
- `quadrant_test.py`, `run_log_quadrant.txt`: the same question inside the set Q where Im V is above and Re V is below their values at w₀, with the potential changed in the wedge to the right of the ray of zeros of 1/Φ_b, for four wedge angles.
- `quadrant_sector.py`, `run_log_quadrant_sector.txt`: for 16 values of a, the largest angle ε_max for which the ends are connected inside Q with the wedge of angle ε_max forbidden, next to the angle at which the growing saddle stops growing (Observation M111).

## Check files (Claude Opus 5.5)

- `check_v266.py`: the independent check (3 checks).
- `run_log_check_v266.txt`: its output.
