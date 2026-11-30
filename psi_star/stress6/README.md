# Stress test, round 6 (brief `docs/psi-star-stress-test-brief-v6.md`)

Own code only. Nothing from `psi_star/v38`, `v45/formal.py`, `v48/roots.py`, `v50/habiro_lib.py` or `v51`–`v56`
(including their check scripts) is imported or read for numbers. Reused: my own code of earlier rounds,
`psi_star/stress4/` (kernel and state integrals, Φ_b, the round-4 formula for ψ, the series of φ₀, φ₁, ψ) and
`psi_star/stress5/` (direct sums, own fitted expansions `own_layers.pkl`, the Bessel transfer).
The five coefficients of S(w) in `pk.py` (b) are the ones confirmed independently in round 4.

Requirements: Python 3, mpmath. No random sampling is used (all points are fixed), so there are no seeds to set.

| script | block | what |
|---|---|---|
| `core6.py` | – | characters typed in from v38 §2; ĝ, g^{AB} by their series with Lemma P1 (ii) / P4 near the cusp; Θ̂, Θ^{AB}; period integrals: imaginary axis with the root continued by hand, plus twice the cut integral (termwise Γ(½) integral) when −τ is in the first quadrant; R of Corollary B; Y on a segment; Π^ρ |
| `p5.py a` | P5 | Theorem 33 (N = P) and Lemma P3 (ii) at the edges: kernel integrals (round 4) or q-series vs own period quadrature vs theta series |
| `p5.py c` | P5 | Corollary B: S-law, T-law, ∂/∂τ̄ by central differences |
| `p5.py d` | P5 | Theorem 34: second equality through Π^ρ; ψ° from the round-4 kernel formula against −½A(Q²), −½Q·B(Q²) |
| `p5.py d2` | P5/P6 | Lemma P5 (i), (ii) and Lemma P6 (ii) against M from the round-4 kernel integrals, x = a ± iε |
| `yconv.py` | P5 | the straight-segment quadrature of Y converges slowly near the axis (numerics, not the lemma) |
| `p6.py a–d` | P6 | the law (Q2) of the χ-pair from q-series against −3κJ₀Π(2u); Theorem 35 (i) below the axis; the q-series outside of χ₀, χ₁ (the 2/3); Theorem 35 (iii) for f₀, f₁ |
| `p6_order3.py` | P6 | Lemma P8, (W3) from q-series, Theorem 36 below the axis, f⋆ |
| `pk.py a, b` | P1 | Proposition K′ with J₀, J₂ by quadrature at the edges; principal P^{3/4} as a control; J₀, J₂ against S(w), S(−w) |
| `p7.py 1–3` | P7 (partial) | I(a/b) along b·L* against round 4's line; (M1), (M2); the identity (★) to q¹⁵⁰⁰ |
| `p4.py` | P4 | ratios of consecutive Bessel terms; the effect of the full sums on round 5's 31 rounding failures |
| `run_all.sh` | – | runs everything (blocks in parallel, about 30 min) and writes `run_log.txt` |

Precision: 20 digits for the period-integral blocks, 25–30 for K′ and P7. Each table entry in the report is a relative
difference unless stated otherwise.
