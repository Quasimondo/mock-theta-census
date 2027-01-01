module

public import MockTheta.Z2Rogers
import Mathlib.Tactic

/-!
# v260 Corollary 124 (3): the amplitude `𝒲_{[3]}` on the unit circle

`𝒲_{[h]}(T; p) = Σ_{n ≤ (h−1)/2} (−T)ⁿp^{n(n+1)}(p; p²)ₙ` is `Z2.zf_W h p T`. For `h = 3`:
`𝒲_{[3]}(T; p) = 1 − T·p²(1 − p)`, `|p²(1 − p)| = √3` for both primitive cube roots of unity
`p`, and so `√3 − 1 ≤ |𝒲_{[3]}(T; p)| ≤ √3 + 1` on `|T| = 1`.
-/

@[expose] public section

open Complex Finset MockTheta.Z2
open scoped QTheory

noncomputable section

namespace MockTheta.N45

/-- `𝒲_{[3]}(T; p) = 1 − T·p²(1 − p)`. -/
lemma n45_W3 (p T : ℂ) : zf_W 3 p T = 1 - T * (p ^ 2 * (1 - p)) := by
  simp [zf_W, zf_c, qPochhammer, sum_range_succ]; ring

/-- `|1 − p| = √3` for a primitive cube root of unity `p`. -/
lemma n45_norm_one_sub_cube_root {p : ℂ} (hp : IsPrimitiveRoot p 3) : ‖1 - p‖ = √3 := by
  have h3 : p ^ 2 + p + 1 = 0 := by
    have := hp.isRoot_cyclotomic (by norm_num)
    simpa [Polynomial.cyclotomic_three, Polynomial.eval_add, Polynomial.eval_pow] using this
  have hn : ‖p‖ = 1 := hp.norm'_eq_one (by norm_num)
  -- `|1 − p|² = 2 − 2 Re p` and `Re p = −1/2`
  have hre : p.re = -1 / 2 := by
    have hc : starRingEnd ℂ p = p ^ 2 := by
      have hp0 : p ≠ 0 := hp.ne_zero (by norm_num)
      have : p * starRingEnd ℂ p = 1 := by
        rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, hn]; simp
      have hp3 : p ^ 3 = 1 := hp.pow_eq_one
      calc starRingEnd ℂ p = p ^ 3 * starRingEnd ℂ p := by rw [hp3, one_mul]
        _ = p ^ 2 * (p * starRingEnd ℂ p) := by ring
        _ = p ^ 2 := by rw [this, mul_one]
    have : p + starRingEnd ℂ p = -1 := by rw [hc]; linear_combination h3
    have := congrArg Complex.re this
    simp at this; linarith
  have hsq : ‖1 - p‖ ^ 2 = 3 := by
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
    have h1 : p.re ^ 2 + p.im ^ 2 = 1 := by
      have := Complex.normSq_eq_norm_sq p
      rw [hn, Complex.normSq_apply] at this; nlinarith
    simp; nlinarith
  rw [← Real.sqrt_sq (norm_nonneg _), hsq]

/-- **v260 Corollary 124 (3)**, the part about the amplitude: `𝒲_{[3]}(T; p) = 1 − T·p²(1 − p)`,
`|p²(1 − p)| = √3` for both primitive cube roots `p`, and `√3 − 1 ≤ |𝒲_{[3]}(T; p)| ≤ √3 + 1`
for `|T| = 1`.

[formalises: v260 Corollary 124 (3, the bounds on the amplitude)]

Scope: `𝒲_{[3]} = zf_W 3`. The consequences for `F_k(z)` (the volume rule for every `z ≠ 1` at
`h = 3`) need Theorem 292 and are not formalised. -/
theorem n45_corollary124_three {p T : ℂ} (hp : IsPrimitiveRoot p 3) (hT : ‖T‖ = 1) :
    zf_W 3 p T = 1 - T * (p ^ 2 * (1 - p)) ∧ ‖p ^ 2 * (1 - p)‖ = √3 ∧
    √3 - 1 ≤ ‖zf_W 3 p T‖ ∧ ‖zf_W 3 p T‖ ≤ √3 + 1 := by
  have hn : ‖p‖ = 1 := hp.norm'_eq_one (by norm_num)
  have hc : ‖p ^ 2 * (1 - p)‖ = √3 := by
    rw [norm_mul, norm_pow, hn, one_pow, one_mul, n45_norm_one_sub_cube_root hp]
  have hTc : ‖T * (p ^ 2 * (1 - p))‖ = √3 := by rw [norm_mul, hT, hc, one_mul]
  refine ⟨n45_W3 p T, hc, ?_, ?_⟩
  · rw [n45_W3]
    have := norm_sub_norm_le (T * (p ^ 2 * (1 - p))) 1
    rw [hTc, norm_one, norm_sub_rev] at this; linarith
  · rw [n45_W3]
    have := norm_sub_le (1 : ℂ) (T * (p ^ 2 * (1 - p)))
    rw [hTc, norm_one] at this; linarith

end MockTheta.N45
