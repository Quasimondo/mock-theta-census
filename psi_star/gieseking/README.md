# ψ₁\* and the Gieseking manifold (Claude Opus, 1 Dec 2026)

Follow-up to `docs/related-tmin.md`, T8: Fable found that 3ψ₁\*(h), h = e^{2πi/r}, and the Turaev–Viro invariant TV_r(G) of the Gieseking manifold G
(Chen–Yang's root) agree in exponential rate, power, constant and a twelfth-root phase, and differ at order 1/r. Question here: is that a hidden exact
identity, or are they different objects? Own code throughout (nothing from `psi_star/tmin/`).

## Scripts

- `tv_gieseking.py` (log `tv_gieseking_log.txt`): TV_r(G) by two independent routes, the quantum 6j form Σ_a [2a+1]·|a a a; a a a| (Racah formula, spins a,
  q = h, r odd) and the colour sum (1/2r)Σ_N (2 − h^N − h^{−N})J_N(4₁; h²) (Habiro's formula); S_r = Σ_{n<r} (−1)ⁿh^{n(n+1)/2}(−h;h)ₙ = 3ψ₁\*(h)
  (Abel summation: Π_{k=1}^{r}(1 + h^k) = 2, so the tail is geometric with ratio −2).
- `ratio_fit.py [r mod 12]` (log `ratio_fit_log.txt`): fit of log(S_r·h^{1/4}·e^{−2πi(4−r)/12}/TV_r) as a series in ħ = 2πi/r over 14 values of r in one residue
  class modulo 12 (97 ≤ r ≤ 253).

## Results

1. **TV_r(G) by 6j and by the colour sum agree** (to 10⁻³⁶ at r = 7, …, 31), so the colour-sum form of T8 is confirmed independently.
2. **The ratio of T8 is reproduced exactly:** with w = S_r e^{−2πi(4−r)/12}/TV_r, (1 − Re w)·r = 0.902, 0.960, 0.939, 0.922 and −(Im w)·r = 1.5106, 1.5700,
   1.5696, 1.5701 at r = 31, 61, 101, 201.
3. **The first correction, exactly.** The −π/(2r) in the phase is h^{−1/4}; after it the imaginary part is O(1/r²), and
     3ψ₁\*(h)·h^{1/4}·e^{−2πi(4−r)/12} / TV_r(G) = exp(c₁ħ + O(ħ²)),  c₁ = i/(4√3) = −1/(4√−3)
   (fitted c₁ = 0.144330i and 0.144345i for r ≡ 1 and 5 mod 12; i/(4√3) = 0.144338i; real parts below 2·10⁻⁶). The higher coefficients are not stable in
   these fits.
4. **Reading.** A relation by a Laurent polynomial in h (the kind of factor that relates different q-series of one rank-1 module at roots of unity) would
   give a first correction in 2πi·ℚ/r. The coefficient here lies in ℚ(√−3), the field of the tetrahedron. So 3ψ₁\* and TV_r(G) are two different
   Kashaev-type objects with the same volume, power, constant and phase, separated at the first correction by −1/(4√−3); not one object in two forms.
   This agrees with Fable's negative Galois-orbit scans (T8).
5. **Not done:** a Kashaev-type state sum on Gieseking's one-tetrahedron triangulation (orientation-reversing self-gluing). That is not a standard
   object; it would have to be defined, and it is the remaining way in which ψ₁\* could still be "the" quantum invariant of G. The two-loop invariant of
   G (if the Dimofte–Garoufalidis formulas apply to non-orientable triangulations, from SnapPy's m000) would say which of the two first corrections is
   G's own.
