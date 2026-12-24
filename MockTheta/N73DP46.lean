module

public import QSeries.AppellLerch.ThetaPairProduct
import Mathlib.Tactic

/-!
# v76 Lemma P46: the products of two theta functions

`j(z; q)·j(−z; q) = (q; q)∞(q; q²)∞·j(z²; q²)` and, with `q = t²`, the Laurent series of
`j(−z; q)·j(tz; q)` and `j(z; q)·j(−tz; q)` (`n73d_lemmaP46`), from
`QSeries.AppellLerch.ThetaPairProduct`.
-/

@[expose] public section

noncomputable section

namespace MockTheta.N73

open QSeries.AppellLerch QSeries.Identities

/-- **Lemma P46** (v76): (a) `j(z; q)·j(−z; q) = (q; q)∞(q; q²)∞·j(z²; q²)`; (b) with `q = t²`,
`j(−z; q)·j(tz; q) = ϑ(t)·Σ_{N∈ℤ} ε_N·t^{N(N−1)/2}·z^N` and
`j(z; q)·j(−tz; q) = ϑ(t)·Σ_{N∈ℤ} ε′_N·t^{N(N−1)/2}·z^N`, `ε_{2M} = ε_{2M+1} = (−1)^M`,
`ε′_N = (−1)^N ε_N`, `ϑ(t) = (t; t⁴)∞(t³; t⁴)∞(t⁴; t⁴)∞ = j(t; t⁴)`.

Scope: over `ℂ`; (a) for `|q| < 1` and all `z`; (b) for `0 < |t| < 1`, `z ≠ 0`, as `HasSum` of
the bilateral series. `j(z; q)` is `jTheta q z`, `ε_N = (−1)^{⌊N/2⌋}` is `thetaPairSign N`,
`N(N−1)/2` is `zChoose2 N`; `ϑ` is `jTheta (t⁴) t`, and its product form is stated.
[formalises: v76 Lemma P46] -/
theorem n73d_lemmaP46 :
    (∀ q z : ℂ, ‖q‖ < 1 → jTheta q z * jTheta q (-z) =
      qPochhammerInf q q * qPochhammerInf q (q ^ 2) * jTheta (q ^ 2) (z ^ 2)) ∧
    ∀ t z : ℂ, t ≠ 0 → ‖t‖ < 1 → z ≠ 0 →
      jTheta (t ^ 4) t =
          qPochhammerInf t (t ^ 4) * qPochhammerInf (t ^ 3) (t ^ 4) *
            qPochhammerInf (t ^ 4) (t ^ 4) ∧
      HasSum (fun N : ℤ ↦ jTheta (t ^ 4) t * (thetaPairSign N * t ^ zChoose2 N * z ^ N))
        (jTheta (t ^ 2) (-z) * jTheta (t ^ 2) (t * z)) ∧
      HasSum (fun N : ℤ ↦
          jTheta (t ^ 4) t * ((-1) ^ N * thetaPairSign N * t ^ zChoose2 N * z ^ N))
        (jTheta (t ^ 2) z * jTheta (t ^ 2) (-(t * z))) := by
  refine ⟨fun q z hq ↦ jTheta_mul_jTheta_neg hq z, fun t z ht0 ht hz ↦ ⟨?_,
    hasSum_jTheta_neg_mul_jTheta_mul ht0 ht hz, hasSum_jTheta_mul_jTheta_neg_mul ht0 ht hz⟩⟩
  rw [jTheta, show t ^ 4 / t = t ^ 3 by field_simp]

end MockTheta.N73
