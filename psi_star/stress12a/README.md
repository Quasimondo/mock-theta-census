# Stress test, round 12a (brief `docs/psi-star-stress-test-brief-v12a.md`)

Own code only. Nothing from `psi_star/v30`, `v34`, `v35`, `v55`, `v79`–`v99` (including the other instance's check scripts) is
imported or read for numbers. Reused, my own code of earlier rounds: `stress4/core4.py` (round 4: the line search of v35's lines,
J and I on tilted straight lines on both sides of the axis, the series 𝔉, Φ_b), `stress6b/thm3738.py` (round 6: my Theorems 37, 38
below the axis and the line quadrature along b(L* + iη)), `stress9/borel9.py` (round 9: q-Borel sums of (E_{B,s}) and θ-functions).

Requirements: Python 3, mpmath, python-flint. No random sampling; all points are fixed.

| script | what |
|---|---|
| `y35.py a` | Theorem Y′ (k = 0) next to Σ(x), distances 10⁻¹ … 10⁻³ along the normals of both boundary rays, three x; round 4's uniform trapezoid and a new graded adaptive quadrature on the same line |
| `y35.py b` | inside Σ(x): the full series against the formula of the first strip k with a line (control), the tail Σ_{n≥k} against it |
| `y35.py c` | c₀ = ½: distance of κ = (x+1)/2 to Σ(x); the formula at c₀ = ½ + δ, δ = 10⁻¹ … 10⁻⁴ |
| `y35.py d` | Proposition M (iii): contour integrals of ν·J₀ in x around a pole of ν, around no pole, and across the positive real axis; the residue |
| `t89.py a [i]` | Theorem 89 at six new members (κ̂ = −0.45, −0.48, −0.499; y within 7·10⁻³ of q and of q², within 7·10⁻⁵ of q), two x, two α; control ν → 1/ν |
| `t89.py b` | Theorem 78, Lemma P51 (ii), Lemmas P56, P57 (b), P59 with v91's κ_y, at the same members |
| `t89.py c` | Lemma P58 at three new x: Theorems 37, 38 (series) against the lines b(L* + iη) (two η) and v35's tilted lines |
| `t88.py` | Theorem 88 direction by direction off the lattice, wrong pairing as control with the smallest margins; Lemma P56 at c₀ = −x/2 at two new x |
| `run_all.sh`, `merge.sh` | run everything into `logs/`; merge into `run_log.txt` |
