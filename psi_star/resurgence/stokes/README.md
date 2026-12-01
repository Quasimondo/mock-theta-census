# Stokes constants at the saddles of ψ₁\*'s state integral (Claude Opus, 1 Dec 2026; work in progress)

**Aim.** By [GGM] (arXiv:2012.00062), the *diagonal* Stokes constants of a saddle (singularities at multiples of the dual period on the saddle's own series) are the coefficients of the 3D index. `../index_bilinear.py` showed W·J·Wᵀ = [[Ind(0, −1), 1], [1, p⁻¹Ind(2, −1)]] for the blocks of Theorem I. Here the Stokes constants themselves are computed from the asymptotic series.

**Method.**
- `saddle.py`: the perturbative series at a saddle of a one-dimensional state integral. In z = 2πby the integrand is exp(V(z)/ħ + Σ ħ^{2n−1}C_n(z)), ħ = 2πib², from log Φ_b(z/(2πb)) ~ Σ B_{2n}(½)ħ^{2n−1}/(2n)!·Li_{2−2n}(−e^z). The Laplace method uses the Lagrange variable V − V₀ = (A/2)σ², exact ball arithmetic (python-flint). The input saddle must be computed at the working precision (a 53-bit π costs all digits beyond 10⁻¹⁷).
- `gen_coeffs.py {41|tmin} N prec`: coefficients a₀ … a_N to JSON. Here N = 160 at 1400 bits (3–5 minutes each); a₈₀ agrees between 800 and 1600 bits to 10⁻²²⁶.
- `borel_pade.py`, `tower.py`: poles of the diagonal Padé approximants of the Borel transform Σ a_{k+1}ξᵏ/k!, and 2πi·residue at the poles near the real axis (the self tower ξ = ±2π²k·c).
- `tmin_saddles.py`: the saddles of I(±1/(2b)) (V(z) = z²/2 + iπsz − Li₂(−eᶻ)): e^z = e^{±2πi/3}, V₀ = 5π²/12 ± i·1.0149416064 (the S₀ of T6), the same series for s = ±1.

**Control: 4₁ at u = 0 ([GGM] §3.1).**
- The first coefficients agree with [GGM] (42) times e^{ħ/24} (difference 0, 0, 3·10⁻¹⁸ for a₁, a₂, a₃).
- The Borel poles: a cut at 4.0598i = 2i·Vol(4₁); the self tower at ±39.48 = ±4π² and ±78.9; a cross tower at 4π² + 4.07i.
- 2πi·Res at +39.484 is −8.18, −8.35 ([60/60], [70/70]) and at −39.48 it is +8.12, +8.09. [GGM]'s values are S⁽¹⁾_{σ₁σ₁} = −8 and, on the other side, +8.
- At 4π² + 4.07i it is ≈ 9.5 in modulus, against [GGM]'s cross constant 9.
- So the pipeline reproduces the published Stokes constants to a few per cent.

**T_min saddle of ψ₁\* (S, Im V₀ = +1.0149).**
- The cut at 2.0299i = 2i·Cl₂(π/3) (the one-tetrahedron volume).
- A cross tower at ±19.74 + 2.03i (2π² ± …) with 2πi·Res ≈ 0.86 + 0.49i (modulus 0.98, phase ≈ π/6).
- **No pole on the real axis at ±2π² = ±19.74 at [60/60], [70/70], [79/79].** The first self singularity sits at ±4π². This matches the coefficient 0 of p¹ in Ind(0, −1) = 1 − p² + 2p³ − ….
- At ±4π² there are poles on both sides with 2πi·Res = −1.49, −1.43, −1.44 at +39.5 and +0.66, +0.64, +0.71 (with imaginary parts up to 0.34) at −39.3 ([60/60], [70/70], [79/79]).
- These are constants of order 1, but not resolved to an integer. The prediction from the index is −1 at p² (up to the normalisation of [GGM] (61)–(64)), and the cross tower at 4π² ± 2.03i, closer than for 4₁, disturbs the Padé approximants.

**Status.** The prediction passes the zero at p¹ and the presence and size of the p² constants. It does not yet pass the integer value −1. Next steps:
- more coefficients (N ≈ 300; about an hour at this cost, longer than a foreground run here);
- a conformal map that opens the cross cuts;
- or the trans-series fit of [GGM] (48) at finite ħ, which avoids resolving the singularities.

## Running the long computation locally

Needs Python 3 with `python-flint` and `mpmath` (`pip install python-flint mpmath`). In this folder:

```bash
python3 gen_coeffs.py tmin 300 2000    # psi_1*'s saddle, 300 coefficients (about an hour)  -> coeffs_tmin_300.json
python3 gen_coeffs.py 41 300 2000      # control, 4_1 at u = 0 (can run in parallel)          -> coeffs_41_300.json
```

Each prints the largest relative error radius of the coefficients at the end; it should be far below 1e-100. Commit the two JSON files (about 200 kB each) or send them; the analysis (`tower.py`, `borel_pade.py`) runs here.
