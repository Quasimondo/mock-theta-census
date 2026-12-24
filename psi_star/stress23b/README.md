# Stress test round 23b (own code)

Brief: `docs/psi-star-stress-test-brief-v23b.md`. Report: `docs/psi-star-stress-test-v23b.md`.
Nothing from `psi_star/v12` … `v26` or `psi_star/v264` … `v270` is imported or copied; the certificate scripts of
v267–v270 were not opened. From the json files of v267–v270 only the contour data the text fixes are read
(per box of a: theta, eta_L, the case, s2, R, h, the step angle); everything else is computed here.
Reused own code: `phib.py`, `contour.py` from my round 23a (`psi_star/stress23a/`, branch `stress-test-v23a`).

| script | what |
|---|---|
| `cert.py` | the interval machinery (python-flint 0.9.0, Arb): W0 on a ball with a sqrt branch analytic on the ball, the core test (Im(rho d² V″) ≥ 2c), the mean value test on boxes of (parameter, a), the explicit branch-cut detector, a self-test |
| `c267.py self/v267/high/z1 [prec] [c] [sample]` | certificates for the contours of the v267 shape: v267 Lemma P362, v269 Lemma P364 (c), v270 Lemma P365; geometry; cover; floating-point sampling of the margin |
| `c268.py v268/v269b [prec] [c]`, `c268.py v268/v269b sample` | certificates for the seven-piece contours: v268 Lemma P363, v269 Lemma P364 (b) (both windows; also with s₂ as defined in v268 §1) |
| `p2.py t299 t300 t301 t302` | G/T_grow at arg x = 0 … 60°, \|x\| = 1/20 … 1/300, G by my own quadrature on straight lines in the y-plane |
| `p3.py c133 t298 F Fx` | Corollary 133 (one-dimensional scan, justified by linearity in tan ε), Theorem 298 at 10 points, F from its series against the decompositions (11 points), and one point in detail |

No random numbers are used. `run_all.sh` runs everything (about 25 minutes); `run_log.txt` is the concatenated output.
