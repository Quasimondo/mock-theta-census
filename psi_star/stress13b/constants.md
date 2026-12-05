# Round 13b: the constants, recomputed with directed rounding

Enclosures in ball arithmetic (python-flint arb, 96 bits; `cert103.py b`, log `logs/cert103_b.txt`), on the ray tan ε₁ = ½,
s = sin ε₁ = 5^{−1/2}. "Side": what the printed value is used as. "Right side" means: an upper bound is at least the true value,
a lower bound at most.

| where | quantity | printed | enclosure | used as | right side? |
|---|---|---|---|---|---|
| v121 §0, §4, §5 | Cl₂(π/3)·cos ε₁ | 0.9078 (and 0.90779) | 0.907791370050 ± 7e-14 | the rate of the main term, a lower bound against the others | **0.9078: no** (above by 8.6·10⁻⁶); 0.90779: yes. Harmless: margins ≥ 0.088 |
| v121 §5, Cor. 14 | (π²/6)·sin ε₁ | 0.7357 | 0.735636878396 ± 4e-13 | upper bound | yes |
| v121 §5, Cor. 14 | (11π²/60)·sin ε₁ | 0.8092 | 0.809200566235 ± 1e-13 | upper bound | **no** (below by 5.7·10⁻⁷). Harmless: margin 0.0986 |
| v121 P102 (iii) | max of h = −b²/4 + π²/6 − Li₂(e^{−b}) | π²/10 | h(b\*) − π²/10 = 0 ± 5e-28 | equality | yes (exact) |
| v121 P102 (ii) | 0.2·√5/2 (|c| ≤ 0.2237·cos ε/|t|) | 0.2237 | 0.223606797750 ± 2e-14 | upper bound | yes |
| v121 P102 (ii), v123 | 0.2237²/(4·0.3374) | 0.0371 | 0.0370789048607 ± 5e-16 | upper bound | yes |
| v121 P102 (ii) | 0.2237 − 0.3374 | −0.1137 | −0.1137 (exact) | upper bound | yes |
| v121 Step 3, v126 | λ₀ = (3 − √5)/4 | 0.19098 | 0.190983005625 ± 5e-14 | lower bound (eigenvalue) | yes |
| v121 Step 3, v122 (d), v127 | π²/(3s) − (s/2)·λ₀·12.5² | 0.683697 (and 0.68370, 0.6837) | 0.683697172630 ± 3e-14 | upper bound (then < 0.684) | **0.683697: no** (below by 1.7·10⁻⁷); 0.68370, 0.6837 and "< 0.684": yes |
| v121 Step 5 | (π²/12)·sin ε₁ | 0.3678 | 0.367818439198 ± 2e-13 | upper bound | **no** (below by 1.8·10⁻⁵). Harmless: 0.27 + 0.36782 = 0.63782 < 0.64 |
| v121 Step 5 | (2π²/3)·sin ε₁ | 2.942 | 2.94254751358 ± 2e-12 | lower bound (decay) | yes |
| v121 Step 5 | 0.27 + (π²/12)·sin ε₁ | < 0.64 | 0.637818439198 ± 2e-13 | upper bound | yes |
| v121 Step 5 | 1.6 − (2π²/3)·sin ε₁ | < 0.64 | −1.34254751358 ± 2e-12 | upper bound | yes |
| v122 (e) | T = e^{−6s}/(s(1 − e^{−6s})) | 0.16402 | 0.164018367723 ± 3e-13 | upper bound on Li₂(e^{−6s}) = 0.0695429535 | yes |
| v127 | T\* = e^{−6s}/(1 − e^{−6s}) | 0.07335 (v127 §0), 0.0733512 (§2) | 0.0733512439576 ± 5e-14 | upper bound on Li₂(e^{−6s}) | **0.07335: no** (below by 1.2·10⁻⁶), but it is not used as a bound; 0.0733512: yes |
| v122 (e) | −18s + 2T | −7.7218 (< −7.72) | −7.72180798355 ± 3e-12 | upper bound | yes |
| v122 (e) as corrected, v127 | −18s + (π²/4)s + 2T | −6.6183 (< −6.61) | −6.61835266596 ± 6e-13 | upper bound | yes |
| v127 | −18s + 2T\* | −7.9031 (< −7.90) | −7.90314223108 ± 4e-12 | upper bound | yes |
| v127 | −18s + (π²/4)s + 2T\* | −6.7996 (< −6.79) | −6.79968691349 ± 8e-13 | upper bound | yes |
| v121 §1 | the coefficient bound | 2^{−1/2} | 0.707106781187 | upper bound | yes (exact) |
| v121 Step 2 | (2r + 3)ρ·cos ε₁/2 at r = 0.4/ρ, ρ → 0 | ≤ 0.4 + 1.5ρ < π/2 | 0.35777 + O(ρ) | upper bound | yes |
| v121 | |𝔄₊|, |𝔄₋| | 1.1151, 0.7300 | 1.1151339 ± 2e-8, 0.73002651 ± 3e-9 | nonzero | yes |
| v122 Lemma P103 (I) | sup Λ on a ≥ 0.4, b ≥ 0 | ≤ 0.8168 (needed 0.82) | my certificate: ≤ 0.812921 | upper bound | yes |
| v122 Lemma P103 (I′) | sup J₁, sup J₂ on a ≥ 0 | ≤ 0.2650, ≤ 1.5116 (needed 0.27, 1.6) | my certificate: ≤ 0.261616, ≤ 1.499500 | upper bounds | yes |
| v124 §1 | A_β(t) ≥ ½·min(tan β, sin 2β) | – | grid of 40 299 points: min difference −2.5·10⁻³⁰ (rounding); the old ½ tan β fails from β = 45.2° on | lower bound | yes |
