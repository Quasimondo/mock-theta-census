module

public import MockTheta.N77Q14Jh
public import MockTheta.N77Q14Refl
import Mathlib.Tactic

/-!
# Theorem 316 (1) for `ψ₁*`: the four sectors at `a = ½`

The `J-half` patch on `[−164°, −19°]` (`n77_q14_thm316_one_Jh`), the `JI-half` patch on
`[−16°, −10.5°]` (`n77_q13_thm316_one_JIh`) and their Schwarz reflections on `[19°, 164°]` and
`[10.5°, 16°]` (`n77_q14_refl`, with the coefficients `c_k(−1)` real, `n77_q14_c_real_half`).
-/

@[expose] public section

open Complex Set
open scoped Real ComplexConjugate

noncomputable section

namespace MockTheta.N77

lemma n77_q14_Sh_half (a : ℝ) (ha : a ∈ n77_q13_Sh) : a = 1 / 2 := le_antisymm ha.2 ha.1

lemma n77_q14_c_real_Sh : ∀ a ∈ n77_q13_Sh, ∀ k, conj (n77_m9_c k (cexp (2 * π * I * a))) =
    n77_m9_c k (cexp (2 * π * I * a)) := fun a ha k ↦ by
  rw [n77_q14_Sh_half a ha]; exact n77_q14_c_real_half k

/-- The reflection of the `J-half` patch: directions `[19°, 164°]`. -/
theorem n77_q14_Jh_refl : n77_q14_T308R n77_q14_PJ n77_q13_Sh (fun a ↦ a)
    (n77_m9_deg 19) (n77_m9_deg 164) := by
  have h := n77_q14_refl n77_q14_thm316_one_Jh n77_q14_c_real_Sh
  have e1 : -n77_m9_deg (-19) = n77_m9_deg 19 := by unfold n77_m9_deg; push_cast; ring
  have e2 : -n77_m9_deg (-164) = n77_m9_deg 164 := by unfold n77_m9_deg; push_cast; ring
  rwa [e1, e2] at h

/-- The reflection of the `JI-half` patch: directions `[10.5°, 16°]`. -/
theorem n77_q14_JIh_refl : n77_q14_T308R (n77_q13_P (-32) 339) n77_q13_Sh (fun a ↦ a + 1)
    (n77_q10_hd 21) (n77_m9_deg 16) := by
  have h := n77_q14_refl n77_q13_thm316_one_JIh n77_q14_c_real_Sh
  have e1 : -n77_q10_hd (-21) = n77_q10_hd 21 := by unfold n77_q10_hd; push_cast; ring
  have e2 : -n77_m9_deg (-16) = n77_m9_deg 16 := by unfold n77_m9_deg; push_cast; ring
  rwa [e1, e2] at h

/-- **v280 Theorem 316 (1) for `ψ₁*`** (`Φ₁`, `a = ½`, `z = −1`): Borel summability of `Φ₁` to
`PJ` on `[−164°, −19°]` and to `P(J − I)` on `[−16°, −10.5°]` (Theorem 308 form: continuation of
the Borel transform to the strips around the rays, Nevanlinna–Sokal bound, `F = 𝒮_θ[B]` on
`C_R(θ)`, real-axis identification), and the Schwarz-reflected sectors `[10.5°, 16°]`,
`[19°, 164°]` (`B` real on the real axis since `c_k(−1)` is real; `conj F(t̄) = 𝒮_θ[B](t)`).
Scope: the `ψ₀*` (`Φ₀`, `H^{(0)}_{1/2}`) identities of the text are not covered.
[formalises: v280 Theorem 316 (1, the ψ₁* part)] -/
theorem n77_q14_thm316_one_psi1 :
    n77_q10_T308F n77_q14_PJ n77_q13_Sh (fun a ↦ a) n77_m9_tgtJ
      (n77_m9_deg (-164)) (n77_m9_deg (-19)) ∧
    n77_q10_T308F (n77_q13_P (-32) 339) n77_q13_Sh (fun a ↦ a + 1) n77_m9_tgtJI
      (n77_m9_deg (-16)) (n77_q10_hd (-21)) ∧
    n77_q14_T308R (n77_q13_P (-32) 339) n77_q13_Sh (fun a ↦ a + 1)
      (n77_q10_hd 21) (n77_m9_deg 16) ∧
    n77_q14_T308R n77_q14_PJ n77_q13_Sh (fun a ↦ a) (n77_m9_deg 19) (n77_m9_deg 164) ∧
    ∀ k, conj (n77_m9_c k (-1)) = n77_m9_c k (-1) :=
  ⟨n77_q14_thm316_one_Jh, n77_q13_thm316_one_JIh, n77_q14_JIh_refl, n77_q14_Jh_refl,
    fun k ↦ n77_q14_c_real (z := -1) (by simp) (by norm_num) k⟩

end MockTheta.N77
