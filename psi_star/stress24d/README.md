# Stress test round 24d

Brief: `docs/psi-star-stress-test-brief-v24d.md`. Report: `docs/psi-star-stress-test-v24d.md`.
Subject: the paper `papers/zfamily-1-exact-formula/main.tex`, tested as written.
Own code throughout. Nothing comes from `papers/zfamily-1-exact-formula/anc/`, `review/`, `psi_star/v12` … `v27` or `v248` … `v270`.
Reused: Faddeev's function from my round-23a `psi_star/stress23a/phib.py`: the integral formula, trapezoid rule, double precision, with the functional equations outside the strip.

Run `./run_all.sh`. It writes `run_log.txt` and takes about 4 minutes. No random numbers are used.

| script | block |
|---|---|
| `realx.py` | The integrals I(a′/b) and J(a/b) of the paper, in the variable w = 2πby. I is taken on the line through the critical point w₀ or w₁, in the steepest direction, with a check that no zero of Φ_b lies between that line and L. J is taken on L = e^{−iδ}ℝ. The step is at most x/6, because the kernel and Φ_b vary on the scale x. P is computed as well. |
| `p1_edges.py` | Theorem 2.4 (X = 2 … 30, five a); Theorem 2.5 and Corollary 10.5 term by term (X = 2 … 200, eight a); Remarks 10.6 and 10.7; Theorem 2.3 at real x in (0, 2/3] and at complex x with arg x = π/6, π/3 up to the edge Re(1/x) = 3/2; Proposition 9.1. |
| `p2_consts.py` | Lemma 5.2 (i) (C₁) and (ii) (the O(\|t\|)); Lemma 5.3 (i) (C); the condition (8.1). |
