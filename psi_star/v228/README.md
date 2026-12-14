# psi_star/v228

Scripts for `docs/addendum-v228.md`: the dominant combination at q = −1 and the dual factor law (Lemmas P292 to P295, Theorem 238, Corollary 93, Observation M95).

    python3 dominant.py > run_log.txt              # 12 checks; about 25 seconds; python-flint, numpy, scipy
    python3 lateral.py > run_log_lateral.txt       # Observation M95; 1 check; about 3 minutes; mpmath

`dominant.py`:
- A (the proof of Lemma P293; ball arithmetic): on the fixed line û = π/3 + λe^{iπ/12}, for φ = π/12 and φ = π/2: h″ ≥ 0.1 on |λ| ≤ ½ (the explicit formula for h″), h ≥ 0.05·min(λ², |λ|) on ½ ≤ |λ| ≤ 13 (h enclosed with the dilogarithm in balls), h′(±13), and the constants of the tail. The other directions follow from these two (h_φ is a combination with non-negative coefficients of sum ≥ 1).
- B (numerical): the saddle û = π/3; h on a grid for 9 directions; the integral of 𝔐 over the line against K₊ + i·K₋ from the series at 8 points (10⁻¹⁴; |p| up to 0.71), with the factor 𝔅_θ along the line; K₊ against the series with β₀, …, β₃ on a ray and on the horocycles |p| = 0.1, 0.5; the dual factor: 𝒪(−q), G(i; q), G(−i; q) against 𝒪(−p), e₁(p), −o₁(p).

`lateral.py`: the Borel sum of the series S₊ along rays at 125°, 135°, 145° (Padé approximants of the Borel transform, as in `psi_star/v226/borel.py`) against K₊ + i·K₋ at 6 points; the quotient (sum − K₊)/K₋ is i.

The functions are summed directly in ball arithmetic (`dominant.py`) or with mpmath at 60 digits (`lateral.py`); the β_j come from the engine of `psi_star/v214/large_orders.py`.
`gk_compare.py` (added 14 Dec 2026; `python3 gk_compare.py > run_log_gk.txt`, 8 seconds, numpy and mpmath): the comparison with Garoufalidis–Kashaev, arXiv:2008.12465. The quotient (z̃₀; p²)_∞/(z; Q)_∞ against Faddeev's function by the paper's formula (53); the paper's Theorem 1.3 at b² = −iτ/π; the same in our variables; Lemma P292 (b) for the directions π/2, π/4, π/12; the paper's formula (24) with and without the dilogarithm term; Lemma P238 (a) of v210; the residues of the paper's (10) and the jump of its (23) (entry 10 of `docs/errata.md`); part D: Proposition 3.1 and formula (3.10) of Aljanabi–Mondal, arXiv:2611.36965, at r₂ = 0, ½, 0.3, and against ρ̂ and our quotient at r₂ = 0. Double precision.
- `check_v228.py` (Claude Opus, 14 Dec 2026): independent check; output in `run_log_check_v228.txt`. With `cert_v228.py`.
