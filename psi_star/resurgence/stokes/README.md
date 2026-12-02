# Stokes constants at the saddles of ψ₁\*'s state integral (Claude Opus, 1 Dec 2026)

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

## Result with 300 coefficients (run by Mario Klingemann locally; `coeffs_tmin_300.json`; analysis `tower2.py`, log `tower_tmin_300_log.txt`)

The 300-coefficient file agrees with the 160-coefficient one to 3·10⁻¹²⁰ in every common coefficient. `tower2.py` finds the poles of the [M/M] Borel–Padé approximant by Newton's method on its denominator near given points, and prints 2πi·residue.

| Borel position | [100/100] | [120/120] | [130/130] | [140/140] | [149/149] | p-power | coefficient in Ind(0, −1) − 1 |
|---|---|---|---|---|---|---|---|
| +2π² (19.74) | no pole | no pole | – | no pole | – | p¹ | 0 |
| +4π² (39.50) | −1.30 | −1.09 | −1.07 | −1.06 | −1.05 | p² | −1 |
| −4π² (−39.46) | +0.85 | +0.94 | – | +1.02 | +1.03 | | |
| +6π² (59.1) | – | +1.97 | +2.16 | +2.03 | – | p³ | +2 |
| −6π² (−59.1) | – | −1.93 | – | – | – | | |

(Imaginary parts are ≤ 0.13 except −6π² at [120/120], 0.31. "–": Newton did not converge from the starting point used there.)

**So the self Stokes constants of ψ₁\*'s saddle are 0, −1, +2 at 2π², 4π², 6π²** on the positive side, converging with the Padé order. They are the negatives on the other side, as for 4₁ in [GGM] (−8 and +8). These are the coefficients of Ind(0, −1) − 1 = −p² + 2p³ − 2p⁴ + … of T_min, the same normalisation as [GGM] (61), S_{σ₁σ₁} = Ind − 1. This is [GGM] Conjecture 4 for ψ₁\*'s state integral and T_min, at fugacity u = −1, in its first three coefficients. The next one (−2 at 8π² ≈ 79) is not resolved with 300 coefficients. The positions are p^k ↔ 2π²k because p = e^{2π²/ħ} in the normalisation of `saddle.py`.

### ψ₁\* with 450 coefficients (run by Mario Klingemann locally; `coeffs_tmin_450.json`; analysis `tower3.py`, log `tower_tmin_450_log.txt`)

`tower3.py` is `tower2.py` with eleven Newton starts around each target, keeping the converged pole nearest to it (`tower2.py` alone found too few poles at these orders).

| Borel position | [170/170] | [200/200] | [224/224] | prediction |
|---|---|---|---|---|
| +4π² | −1.042 + 0.064i | −1.024 + 0.052i | −1.015 + 0.037i | −1 |
| −4π² | +1.028 − 0.098i | +1.020 − 0.059i | +1.020 − 0.036i | +1 |
| +6π² | +2.01 − 0.09i | +2.16 − 0.26i | no pole | +2 |
| −6π² | −1.91 + 0.30i | no pole | – | −2 |
| ±8π² | no pole | no pole | no pole | ∓2 |

At 4π² the error falls further, from 5 % at [149/149] to 1.5 % at [224/224], now the accuracy of the 4₁ control. At 6π² the values scatter around ±2 as before. **With Newton's method 8π² was not found:** no pole converged within distance 2 of ±8π² from the starting points used; see the next section, where all poles are computed and it is found. More coefficients will probably not change this. The diagonal Padé approximant places poles first near the dominant singularities and the cuts that start there, and the tower beyond 6π² is shadowed by the cross singularities 2.03 off the axis. A method that removes the known singularities first (subtract the 4π² and 6π² contributions, or map the plane conformally to separate the cuts) is the next step, not a larger file.

### 8π² resolved: all poles of the approximant (`tower_roots.py`; logs `tower_roots_tmin_450_log.txt`, `tower_roots_41_300_log.txt`)

The Newton searches of `tower2.py`, `tower3.py` missed the pole at 8π² because it sits a little off the axis at some orders (Im up to 0.8). `tower_roots.py` factors the Padé denominator completely (python-flint, `acb_poly.roots`) and lists every pole within 1.5 of ±2π²k.

| [M/M] | +8π² (pole: 2πi·Res) | −8π² | +6π² | +4π² |
|---|---|---|---|---|
| 180 | 79.26 − 0.66i: −1.76 + 0.42i | none | +1.85 | −1.041 |
| 190 | 79.40 + 0.80i: −2.67 + 0.53i | none | +2.13 | −1.027 |
| 200 | 79.24 + 0.46i: −2.40 + 0.36i | none | +2.16 | −1.024 |
| 210 | 78.75 + 0.02i: **−2.03 + 0.06i** | −78.39 − 0.22i: +1.64 − 0.56i | +2.08 | −1.018 |
| 224 | 78.88 + 0.01i: **−2.06 + 0.16i** | −79.40 − 0.31i: +1.96 + 0.15i | +2.11 | −1.015 |

As the order grows, the pole moves onto the axis at 8π² = 78.96, and its constant settles near −2. On the other side it is near +2.

**The control at the same singularity.** [GGM] (61) gives −9 for 4₁ at 8π² (S⁺₁₁ − 1 = −8q − 9q² + 18q³ + …). The same script on the 300-coefficient 4₁ file gives −11.4, −11.5 at +8π² and +9.5, +9.6 at −8π² ([140/140], [149/149]). That is 25 % and 6 % off, in a case where the integer is known. So at 8π² this method is good to roughly ±25 %. It confirms the integer only together with the expected pattern: the sign, a size near 2 (not 1 or 3), and the opposite constant on the other side.

**The control with 450 coefficients** (`coeffs_41_450.json`, run by Mario Klingemann; log `tower_roots_41_450_log.txt`; [224/224] is numerically singular at 320 digits):

| [M/M] | 4₁ at +4π² | 4₁ at +8π² | 4₁ at −8π² |
|---|---|---|---|
| 180 | −8.049 | −11.45 + 0.90i | +10.01 + 2.28i |
| 200 | −8.052 | −11.41 + 1.08i | +9.74 + 2.21i |
| 210 | −8.038 | −13.23 + 0.20i | +8.92 + 2.06i |

At 4π² the control is good to 0.5 %. At 8π² it does not tighten: more coefficients leave 4₁'s value at about −11.4, not −9. So the method has a bias at 8π² that more coefficients do not remove.

A plausible source, not proved: a pole at 2ω on the Borel plane also receives the term of the singularity at ω continued through its own logarithm. That term is ±½·S_ω², depending on the sheet (log(1 − ξ/ω) = ±iπ at ξ = 2ω), and a Padé approximant mixes the two sheets. For 4₁ it is ±½·64 = ±32 around −9, and −11.4 means a 7 % imbalance. For ψ₁\* it is ±½·1 around −2, and the same imbalance gives −2.04, which is what is seen (−2.03, −2.06). If this is right, ψ₁\*'s −2 is far less exposed than 4₁'s −9, because its first constant is −1, not −8. But the control can then no longer calibrate the 8π² value. A clean test would subtract the continued 4π² singularity explicitly before reading off 8π².

**So ψ₁\*'s self Stokes constants at 2π², 4π², 6π², 8π² are 0, −1, +2, −2** (the last with the caveat of the control just above). These are the first four coefficients of Ind(0, −1) − 1 = −p² + 2p³ − 2p⁴ + … of T_min, all as [GGM] Conjecture 4 predicts. The values are in the same normalisation as GGM's (61), which the 4₁ control reproduces (−8, −9). They are not the coefficients of log Ind, which would give −5/2 at 8π².

### The 4₁ control at 300 coefficients (run by Mario Klingemann locally; `coeffs_41_300.json`; `tower_41_300_log.txt`)

Same method, same orders as for ψ₁\*:

| Borel position | [100/100] | [140/140] | [149/149] | [GGM] |
|---|---|---|---|---|
| +4π² | −8.17 | −8.08 | −8.07 | −8 |
| −4π² | +8.06 | +8.03 | +8.03 | +8 |
| 4π² + 2i·Vol | 0.07 − 8.96i | 0.18 − 9.13i | 0.15 − 9.12i | 9 (up to the phase of the normalisation) |

At [149/149] the published integers are reproduced to 0.4–1.3 %, and the error falls with the order. For ψ₁\* the same orders give −1.05, +1.03 (4π²) and +2.03 (6π²): an accuracy of 3–5 %, comparable once one allows for ψ₁\*'s cross singularities lying closer to the real axis (2.03 against 4.06). This supports reading those values as the integers −1, +1, +2.

## Running the long computation locally

Needs Python 3 with `python-flint` and `mpmath` (`pip install python-flint mpmath`). In this folder:

```bash
python3 gen_coeffs.py tmin 300 2000    # psi_1*'s saddle, 300 coefficients (about an hour)  -> coeffs_tmin_300.json
python3 gen_coeffs.py 41 300 2000      # control, 4_1 at u = 0 (can run in parallel)          -> coeffs_41_300.json
```

Each prints the largest relative error radius of the coefficients at the end; it should be far below 1e-100. Commit the two JSON files (about 200 kB each) or send them; the analysis (`tower.py`, `borel_pade.py`) runs here.
