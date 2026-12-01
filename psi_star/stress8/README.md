# Stress test, round 8 (brief `docs/psi-star-stress-test-brief-v8.md`)

Own code only. Nothing from `psi_star/v38`, `v45/formal.py`, `v48/roots.py`, `v50/habiro_lib.py`, `v49`–`v74` (including
the other instance's check scripts there) or `psi_star/resurgence/` is imported or read for numbers. Reused: my own code of
rounds 4, 6b, 7 (`stress4/` kernel and state integrals above the axis, N, M of the pair; `stress6b/` Theorems 37, 38 below
the axis and the direct quadrature along b·L\*, tails, 𝔪, V±, Δ; `stress7/` Weber's functions, s^h, Z, W, ω, φ).

Requirements: Python 3, mpmath (python-flint for the round-4 quadratures). No random sampling; all points are fixed.

| script | block | what |
|---|---|---|
| `core8.py` | – | the law at the cusp 1: frame U±, sums of tails τ_n, 𝔰, 𝔨, 𝔐, X, Y and their second forms (v73), κ±, P₀, c_a, 𝒩, ℳ, Ψ from my J, I |
| `series8.py` | – | exact power series (Fractions) of X, Y, 2Ψ₁, 2Ψ₀ = 2(XU₊ + YU₋), with the tails taken far enough that negative shifts do not cost accuracy |
| `s3.py a, a2, a3` | P1 | Observation S3 = Theorem 67, Observation E = Theorem 64, κ₋ with principal Q^{−1/4} as a control, X, Y second forms, Theorem 63 (a), on a 12-point grid; second method (direct quadrature); the Im x = −2 row at 32 digits |
| `s3.py b, c` | P1 | periodicity Ψ(x + 1), Ψ(x + 2); Fourier coefficients of Ψ on Im x = −0.15 (64 points) against the exact series to Q³⁰ |
| `s3.py d` | P1 | Lemma P41 (i)–(iii) and the route of Proposition U: state integrals resolved in the frame |
| `s3.py e` | P1 | Theorem 63 (b) with my own Mordell integral, (c): σ^h, Z, X₁ = X + E(Z)σ^h from the law, the pole of Z |
| `s3.py f` | P1 | the defect D of v72 §3 Remark 1 with two independent N, M of the pair |
| `s3.py g` | P1 | Theorem 64 Step 1: Proposition Q (ii) at the four arguments (below the axis against above) |
| `growth8.py a–e` | P2 | Theorem 62: W at −1 with the constant and b₁, b₂ (Richardson); W at +1 and the exponent 1.1; the rows for 𝔪, ω, φ; off the radius; Theorem 61 at large \|Re w\| |
| `v70search.py` | P2 | Theorems 59, 60: numerical null space of (H_F), (H_Ψ) among truncated pairs of the shape |
| `run_all.sh`, `merge.sh` | – | run everything; merge into `run_log.txt` |
