# Addendum v268 scripts (`psi_star/v268/`)

For `docs/addendum-v268.md` (Lemma P363, Theorem 300, Corollary 135): the growing integral I((a−1)/b) at an angle for 0.05 ≤ a ≤ 0.30. Written by Claude Fable 5.2; **not yet checked by a second instance**.

## Files

- `certify_contour2.py`: **the certificate of Lemma P363.** Ball arithmetic (python-flint 0.9.0, Arb), the method of `psi_star/v267/certify_contour.py` with a contour of another shape: left ray, the ray of zeros, a step to a point X next to the branch point iπ, a segment to the core through the saddle, a bend down to the real axis. Wedge angles 15°, 20°, 30°, 40°, 50° on the five steps of a; constant 0.02. New piece type: a segment with one end moving with a. 1 s; writes `contours2.json`.
- `run_log_certify.txt`: its output. `contours2.json`: the table of the 25 contours.
- `check_theorem2.py`, `run_log_check.txt`: three numerical checks in floating point (the contours sampled; Theorem 300 against quadrature over the contour at twelve points; the certificate must refuse the constant 0.2). 14 s.
