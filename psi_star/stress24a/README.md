# Stress test round 24a

Brief: `docs/psi-star-stress-test-brief-v24a.md`. Report: `docs/psi-star-stress-test-v24a.md`.
Everything here is my own code. Nothing comes from `psi_star/v189` … `v232` or from their check scripts.
Reused own material:
- β_j from round 4b, with the parity-corrected loader of round 23c;
- α_j from round 5;
- the exact series P_ser, O_ser, theta4_times and C_J from `psi_star/stress23c/p1.py`.

Run `./run_all.sh`. It writes `run_log.txt` and takes a few minutes on two cores. No random numbers are used.

| script | block |
|---|---|
| `ivlib.py` | Interval library (python-flint, 80 bits). It has explicit branch-cut detectors for Li₂(e^{iû}) and log(1 − e^{iû}), with a self-test on boxes that cross the cut. Also: the continued branches of v228/v230, boundary certificates (|f| bound and winding number), and region bisection. |
| `c_rect.py` | Lemma P281 (v222) (a), (c) and the data at x₀; Lemma P285 (v225) (a), (b), (c); Lemma P299 (v230). |
| `c_283.py` | Lemma P283 (v223): the grid by adaptive bisection, the pieces outside the grid, and sampled maxima directly from Φ_i. |
| `c_285k.py` | Lemma P285 (e) (seven inequalities in σ), (f) and (d), the statement (K), by bisection over φ-intervals and boxes of G″. |
| `c_285f1.py` | Lemma P285 (f): γ < 0.3975 by bisection. Also the sampled true margins of (e1)–(e7). |
| `k_sample.py` | (K) sampled on the text's own node set with the text's function D. |
| `c_290_293.py` | Lemma P290 (v227) (b) certificate and readings of (a), (c), (d); Lemma P293 (v228) (i)–(iv). |
| `c_296.py` | Lemma P296 (v229): interval Newton for P±, the traced lifts, and (c) on both rays. |
| `p2_borel.py` | Theorem 235 (v222): where the singularities of 𝔟_i lie, by ratio test, Domb–Sykes and Padé. |
| `p2_K_lib.py`, `p2_K.py` | Theorems 237, 238 and 239; Corollaries 92, 93 and 94. G(±i; q) is summed directly on a grid with \|τ\| from 0.3 to 0.02 and arg τ from 0° to 89°. |
| `p2_236.py` | Theorem 236 and Corollary 91 (b), against exact p(n) up to n = 32 999. |
| `p2_alpha.py` | Theorem 240 and Corollary 95 (v230): the radius 1.95 against the singularity of the Borel function of α_j, and Theorem 240 (a) on the coefficients. |
| `p2_cor.py` | Corollary 90 (v224) against exact c(n) and −2p(n); the arithmetic of Corollary 89 (c). |
| `p3_borel.py` | Observations M94 and M95: lateral Padé–Borel sums along 45° and 135°. |
| `p3_m89.py` | Observation M89 (v223). |
| `p3_readings.py` | The constants used in the readings of Lemmas P294 and P297. |
