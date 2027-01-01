module

public import MockTheta.N77Q13JI
import Mathlib.Tactic

/-!
# v280 Theorem 316 (1), the `J − I` part for `ψ₁*` (patch `JI-half`)

The patch `JI-half` (`a = ½`, `ε ∈ [−16°, 169.5°]`, `κ = 1/40`) with Q9's blocks: the one-bend
right contour `n77_q9_JIh_R0_blk` on `[−16°, 0°]` and V-shaped contours on `[−½°, 169.5°]`.
At `a = ½`, `iPe^{−πia}(J − I)(a/b) = P(J − I)(1/(2b))` and `z = e^{πi} = −1`, so the Borel
transform is `B₁(ξ) = B(−1; ξ)` of `Φ₁`.
-/

@[expose] public section

open Complex Set Filter Topology MeasureTheory QSeries.Analytic
open scoped Real Nat

noncomputable section

namespace MockTheta.N77

open MockTheta.Z9 MockTheta.N29 MockTheta.N33

/-- The parameter set `{½}`. -/
abbrev n77_q13_Sh : Set ℝ := {a : ℝ | 1 / 2 ≤ a ∧ a ≤ 1 / 2}

lemma n77_q13_remh : n77_q13_SecRem n77_q13_Sh (fun a ↦ a + 1) (1 / 40)
    ((-16) * π / 180) ((339 / 2) * π / 180) := by
  have b1 := n77_q13_sec_bent (S := n77_q13_Sh) (by norm_num) n77_q9_JIh_L0_blk n77_q9_JIh_R0_blk
    (e0 := -16) (e1 := 0) (fun a ha ↦ ⟨by linarith [ha.1], ha.2⟩) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num)
  have v1 := n77_q13_sec_V (S := n77_q13_Sh) (c := fun a ↦ a + 1) (by norm_num) n77_q9_JIh_L1_blk
    n77_q9_JIh_R1_blk (e0 := -1 / 2) (e1 := 5)
    (fun a ha ↦ ⟨by linarith [ha.1], by linarith [ha.2]⟩) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num)
  have v2 := n77_q13_sec_V (S := n77_q13_Sh) (c := fun a ↦ a + 1) (by norm_num) n77_q9_JIh_L1_blk
    n77_q9_JIh_R2a_blk (e0 := 2) (e1 := 90)
    (fun a ha ↦ ⟨by linarith [ha.1], by linarith [ha.2]⟩) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num)
  have v3 := n77_q13_sec_V (S := n77_q13_Sh) (c := fun a ↦ a + 1) (by norm_num) n77_q9_JIh_L1_blk
    n77_q9_JIh_R2b_blk (e0 := 179 / 2) (e1 := 168)
    (fun a ha ↦ ⟨by linarith [ha.1], by linarith [ha.2]⟩) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num)
  have v4 := n77_q13_sec_V (S := n77_q13_Sh) (c := fun a ↦ a + 1) (by norm_num) n77_q9_JIh_L2_blk
    n77_q9_JIh_R2b_blk (e0 := 166) (e1 := 339 / 2)
    (fun a ha ↦ ⟨by linarith [ha.1], by linarith [ha.2]⟩) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num)
  have u1 := n77_q13_SecRem_union b1 v1 (n77_q13_deg_le (by norm_num))
  have u2 := n77_q13_SecRem_union u1 v2 (n77_q13_deg_le (by norm_num))
  have u3 := n77_q13_SecRem_union u2 v3 (n77_q13_deg_le (by norm_num))
  exact n77_q13_SecRem_union u3 v4 (n77_q13_deg_le (by norm_num))

lemma n77_q13_T307FJIh :
    n77_q10_T307F (n77_q13_P (-32) 339) n77_q13_Sh (fun a ↦ a + 1) n77_m9_tgtJI (-32) 339 := by
  refine n77_q13_T307F_of (κ := 1 / 40) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) ?_
  rw [n77_q13_hd_two (r := -16) (by norm_num), n77_q13_hd_two (r := 339 / 2) (by norm_num)]
  exact n77_q13_remh

/-- At `a = ½`: `iPe^{−πia}(J − I)(a/b) = P(J − I)(1/(2b))`. -/
lemma n77_q13_tgtJI_half (x : ℝ) : n77_m9_tgtJI (1 / 2) x =
    n33_P x * (n29_FJ (π / 18) x (1 / (2 * z9_b x)) - n29_FI (π / 18) x (1 / (2 * z9_b x))) := by
  have e : cexp (-(π * I * ((1 / 2 : ℝ) : ℂ))) = -I := by
    rw [show -(π * I * ((1 / 2 : ℝ) : ℂ)) = -(π / 2 * I) by push_cast; ring, Complex.exp_neg,
      Complex.exp_pi_div_two_mul_I, inv_I]
  have e2 : ((1 / 2 : ℝ) : ℂ) / z9_b x = 1 / (2 * z9_b x) := by push_cast; ring
  rw [n77_m9_tgtJI, e, e2]
  have : I * n33_P x * -I = n33_P x := by
    rw [show I * n33_P x * -I = -(I * I) * n33_P x by ring, I_mul_I]; ring
  rw [this]

/-- **v280 Theorem 316 (1), `J − I` part for `ψ₁*`**: on the patch `JI-half` (`a = ½`), for
every `θ₀ ∈ [−16°, −10.5°]` the Borel transform `B₁` of `Φ₁` (`z = e^{2πi·½} = −1`) continues to
the strip of width `1/σ` around the ray with the Nevanlinna–Sokal bound, `F(½; t) = 𝒮_{θ₀}[B₁](t)`
on `C_R(θ₀)`, and `P(J − I)(1/(2b)) = 𝒮_{θ₀}[B₁](t)` at real `0 < 2πx < R cos(θ₀ + 90°)`
(`n77_q13_tgtJI_half`).
Scope: `F(½; ·) = n77_q10_Fp (n77_q13_P (−32) 339) (3/2)`; the `J` part on `[−164°, −19°]`
(one-bend left block), the `ψ₀*` identities and the Schwarz reflection are not covered here.
[formalises: v280 Theorem 316 (1, the J − I identity for ψ₁* on −16° to −10.5°)] -/
theorem n77_q13_thm316_one_JIh : n77_q10_T308F (n77_q13_P (-32) 339) n77_q13_Sh (fun a ↦ a + 1)
    n77_m9_tgtJI (n77_m9_deg (-16)) (n77_q10_hd (-21)) := by
  refine n77_q10_T308F_of (by norm_num) (by norm_num) n77_q13_T307FJIh
    (by rw [← n77_q10_hd_deg]; exact n77_q10_hd_le (by norm_num))
    (by rw [← n77_q10_hd_deg]; norm_num) ?_
  rw [← n77_q10_hd_360, ← n77_q10_hd_add]; norm_num

end MockTheta.N77
