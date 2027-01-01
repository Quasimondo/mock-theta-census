module

public import MockTheta.N73FT102C
public import MockTheta.N73FT104W
import Mathlib.Tactic

/-!
# v96 Corollary 4 on `ℂ′`, with Corollary 3 of v95

Corollary 3 of v95 (`n73f_cor3_v95`): the period function `Ψ = G⁺ − x⁻¹N·G⁺(−1/x)` of the Maass
vector `U₁` continues holomorphically to `ℂ′`, and below the axis it is `−f + x⁻¹N·f(−1/x)`,
`f = (Q^{−11/60}P₁(Q), Q^{1/60}P₃(Q))`, `Q = e(−x)`. This is Lemma P71 of v94 for `U₁` with
`s = ½`, `W = N` (`n73f_P71`, `n73f_setting_U`), and the halves `F = G⁺` above, `F = −f` below
(`n73f_F_eq`). Corollary 4 of v96 (`n73f_corollary4_slit`): `ψ = Ψ` on `ℂ′`, by the identity
theorem from the upper half-plane (`n73f_corollary4`), since `ψ` is holomorphic on `ℂ′`
(Theorem 102 (c), `n73f_theorem102c`).
-/

@[expose] public section

open Complex Set Filter Topology MockTheta.N65 MockTheta.N60 MockTheta.N64
open scoped Real

noncomputable section

namespace MockTheta.N73

open MockTheta.Z9 MockTheta.N33 MockTheta.N34 MockTheta.N37 QSeries.Modular

/-- `f₁(x) = Q^{−11/60}P₁(Q)`, `Q = e(−x)` (below the axis). -/
def n73f_fc1 (x : ℂ) : ℂ := cexp (2 * π * I * (-x) * (-(11 / 60))) * n60f_P1 (-x)

/-- `f₂(x) = Q^{1/60}P₃(Q)`, `Q = e(−x)`. -/
def n73f_fc2 (x : ℂ) : ℂ := cexp (2 * π * I * (-x) * (1 / 60)) * n60f_P3 (-x)

lemma n73f_cos_a :
    Real.cos (π * (2 * ((1 : Fin (1 + 1)) : ℕ) + 1) * (2 * ((1 : Fin (1 + 1)) : ℕ) + 1) /
      (2 * (2 * (1 : ℕ) + 3))) = -Real.sin (2 * π / 5) := by
  rw [← Real.cos_pi_div_two_sub, ← Real.cos_pi_sub]; congr 1; push_cast; simp; ring

lemma n73f_cos_b :
    Real.cos (π * (2 * ((1 : Fin (1 + 1)) : ℕ) + 1) * (2 * ((0 : Fin (1 + 1)) : ℕ) + 1) /
      (2 * (2 * (1 : ℕ) + 3))) = Real.sin (π / 5) := by
  rw [← Real.cos_pi_div_two_sub]; congr 1; push_cast; simp; ring

lemma n73f_cos_c :
    Real.cos (π * (2 * ((0 : Fin (1 + 1)) : ℕ) + 1) * (2 * ((1 : Fin (1 + 1)) : ℕ) + 1) /
      (2 * (2 * (1 : ℕ) + 3))) = Real.sin (π / 5) := by
  rw [← Real.cos_pi_div_two_sub]; congr 1; push_cast; simp; ring

lemma n73f_cos_d :
    Real.cos (π * (2 * ((0 : Fin (1 + 1)) : ℕ) + 1) * (2 * ((0 : Fin (1 + 1)) : ℕ) + 1) /
      (2 * (2 * (1 : ℕ) + 3))) = Real.sin (2 * π / 5) := by
  rw [← Real.cos_pi_div_two_sub]; congr 1; push_cast; simp; ring

lemma n73f_cos_e :
    Real.cos (π * (2 * ((0 : Fin 1) : ℕ) + 1) * (2 * ((0 : Fin 1) : ℕ) + 1) /
      (2 * (2 * (1 : ℕ) + 1))) = √3 / 2 := by
  rw [← Real.cos_pi_div_six]; congr 1; push_cast; simp; ring

lemma n73f_const4 : (4 / √((2 * (1 : ℕ) + 3) * (2 * (1 : ℕ) + 1) : ℝ)) * (√3 / 2) =
    2 / √5 := by
  have h := n73f_const
  have h' : ((4 / √((2 * (1 : ℕ) + 3) * (2 * (1 : ℕ) + 1) : ℝ) * (√3 / 2) : ℝ) : ℂ) =
      ((2 / √5 : ℝ) : ℂ) := by push_cast at h ⊢; exact h
  exact_mod_cast h'

/-- The entries of `W₁ = N`. -/
lemma n73f_WC1 :
    n73f_WC 1 n73f_i1 n73f_i1 = -(2 / (√5 : ℝ) * Real.sin (2 * π / 5)) ∧
    n73f_WC 1 n73f_i1 n73f_i3 = 2 / (√5 : ℝ) * Real.sin (π / 5) ∧
    n73f_WC 1 n73f_i3 n73f_i1 = 2 / (√5 : ℝ) * Real.sin (π / 5) ∧
    n73f_WC 1 n73f_i3 n73f_i3 = 2 / (√5 : ℝ) * Real.sin (2 * π / 5) := by
  have hc := n73f_const4
  simp only [n73f_WC, Matrix.map_apply, n73f_W, n73f_i1, n73f_i3]
  rw [n73f_cos_a, n73f_cos_b, n73f_cos_c, n73f_cos_d, n73f_cos_e]
  set c := 4 / √((2 * ((1 : ℕ) : ℝ) + 3) * (2 * ((1 : ℕ) : ℝ) + 1))
  have e : ∀ t : ℝ, c * t * (√3 / 2) = 2 / √5 * t := fun t ↦ by
    rw [← hc]; ring
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [e]; push_cast; ring
  · rw [e]; push_cast; ring
  · rw [e]; push_cast; ring
  · rw [e]; push_cast; ring

lemma n73f_sum_idx (g : Fin (1 + 1) × Fin 1 → ℂ) : ∑ j, g j = g n73f_i3 + g n73f_i1 := by
  rw [Fintype.sum_prod_type, Fin.sum_univ_two]
  simp [n73f_i1, n73f_i3]

lemma n73f_G_F (z q : ℂ) : n64_G z q = n37_F z q q := by
  unfold n64_G n37_F
  refine tsum_congr fun n ↦ ?_
  rw [Nat.choose_two_right, Nat.add_sub_cancel, mul_comm (n + 1) n]

/-- **Corollary 3** of v95: `Ψ` continues holomorphically to `ℂ′`; above the axis it is
`G⁺ − x⁻¹N·G⁺(−1/x)` (`n73f_Psi1`, `n73f_Psi2`), below it is `−f + x⁻¹N·f(−1/x)`, and it is
`O(|x|^{−1/2})` on `Re x ≥ 0`. (Not tagged: the result is not a node of the results graph.) -/
theorem n73f_cor3_v95 :
    ∃ Ψ₁ Ψ₂ : ℂ → ℂ, DifferentiableOn ℂ Ψ₁ slitPlane ∧ DifferentiableOn ℂ Ψ₂ slitPlane ∧
      (∀ x : ℂ, 0 < x.im → Ψ₁ x = n73f_Psi1 x ∧ Ψ₂ x = n73f_Psi2 x) ∧
      (∀ x : ℂ, x.im < 0 →
        Ψ₁ x = -n73f_fc1 x + x⁻¹ * (-(2 / (√5 : ℝ) * Real.sin (2 * π / 5)) * n73f_fc1 (-1 / x) +
          2 / (√5 : ℝ) * Real.sin (π / 5) * n73f_fc2 (-1 / x)) ∧
        Ψ₂ x = -n73f_fc2 x + x⁻¹ * (2 / (√5 : ℝ) * Real.sin (π / 5) * n73f_fc1 (-1 / x) +
          2 / (√5 : ℝ) * Real.sin (2 * π / 5) * n73f_fc2 (-1 / x))) ∧
      ∃ K : ℝ, ∀ x : ℂ, 0 ≤ x.re → x ≠ 0 →
        ‖Ψ₁ x‖ ≤ K * ‖x‖ ^ (-(1 / 2 : ℝ)) ∧ ‖Ψ₂ x‖ ≤ K * ‖x‖ ^ (-(1 / 2 : ℝ)) := by
  obtain ⟨Φ, hd, he, K, hK⟩ := n73f_P71 (n73f_setting_U (k := 1))
  obtain ⟨w11, w13, w31, w33⟩ := n73f_WC1
  refine ⟨Φ n73f_i1, Φ n73f_i3, hd _, hd _, fun x hx ↦ ?_, fun x hx ↦ ?_,
    K, fun x h1 h2 ↦ ⟨hK _ x h1 h2, hK _ x h1 h2⟩⟩
  · have hx' : 0 < (-1 / x).im := by
      have hx0 : x ≠ 0 := fun h ↦ by simp [h] at hx
      rw [neg_div, neg_im, one_div, inv_im, neg_div, neg_neg]
      exact div_pos hx (normSq_pos.2 hx0)
    obtain ⟨f1, f3⟩ := n73f_F_eq.1 x hx
    obtain ⟨g1, g3⟩ := n73f_F_eq.1 (-1 / x) hx'
    have eQ : cexp (2 * π * I * x) = z9_Q x := rfl
    have eQt : cexp (2 * π * I * (-1 / x)) = z9_Qt x := by
      unfold z9_Qt; congr 1; ring
    have q1 : ∀ e : ℂ, cexp (2 * π * I * x * e) = qOf (e * x) := fun e ↦ by
      unfold qOf; congr 1; ring
    have q2 : ∀ e : ℂ, cexp (2 * π * I * (-1 / x) * e) = qOf (-e / x) := fun e ↦ by
      unfold qOf; congr 1; ring
    rw [he _ x hx.ne', he _ x hx.ne', n73f_sum_idx, n73f_sum_idx]
    change n73f_F1 x - x⁻¹ * (n73f_WC 1 n73f_i1 n73f_i3 * n73f_F3 (-1 / x) +
        n73f_WC 1 n73f_i1 n73f_i1 * n73f_F1 (-1 / x)) = _ ∧
      n73f_F3 x - x⁻¹ * (n73f_WC 1 n73f_i3 n73f_i3 * n73f_F3 (-1 / x) +
        n73f_WC 1 n73f_i3 n73f_i1 * n73f_F1 (-1 / x)) = _
    rw [f1, f3, g1, g3, w11, w13, w31, w33, eQ, eQt, q1, q1, q2, q2]
    simp only [n73f_G_F]
    unfold n73f_Psi1 n73f_Psi2
    constructor
    · rw [show -(11 / 60 : ℂ) / x = -(11 / 60) / x from rfl]; ring
    · ring
  · have hx' : (-1 / x).im < 0 := by
      have hx0 : x ≠ 0 := fun h ↦ by simp [h] at hx
      rw [neg_div, neg_im, one_div, inv_im, neg_div, neg_neg]
      exact div_neg_of_neg_of_pos hx (normSq_pos.2 hx0)
    obtain ⟨f1, f3⟩ := n73f_F_eq.2 x hx
    obtain ⟨g1, g3⟩ := n73f_F_eq.2 (-1 / x) hx'
    rw [he _ x hx.ne, he _ x hx.ne, n73f_sum_idx, n73f_sum_idx]
    change n73f_F1 x - x⁻¹ * (n73f_WC 1 n73f_i1 n73f_i3 * n73f_F3 (-1 / x) +
        n73f_WC 1 n73f_i1 n73f_i1 * n73f_F1 (-1 / x)) = _ ∧
      n73f_F3 x - x⁻¹ * (n73f_WC 1 n73f_i3 n73f_i3 * n73f_F3 (-1 / x) +
        n73f_WC 1 n73f_i3 n73f_i1 * n73f_F1 (-1 / x)) = _
    rw [f1, f3, g1, g3, w11, w13, w31, w33]
    unfold n73f_fc1 n73f_fc2
    constructor <;> ring

/-- **v96 Corollary 4**: `ψ = Ψ` on `ℂ′`, where `Ψ` is the period function of the Maass vector
`U` of v95: `Ψ = G⁺ − x⁻¹N·G⁺(−1/x)` above the axis and `−f + x⁻¹N·f(−1/x)` below.

Scope: `ψ = (n73f_psiC (11/60) 0, n73f_psiC (59/60) 1)` of Theorem 102 (c); `Ψ` is the
continuation of Corollary 3 of v95 (`n73f_cor3_v95`, from Lemma P71 of v94 for `U₁`, `s = ½`),
`f = (Q^{−11/60}P₁(Q), Q^{1/60}P₃(Q))`, `Q = e(−x)` (`n73f_fc1`, `n73f_fc2`, with the cone sums
`n60f_P1`, `n60f_P3`).
[formalises: v96 Corollary 4] -/
theorem n73f_corollary4_slit :
    ∃ Ψ₁ Ψ₂ : ℂ → ℂ, DifferentiableOn ℂ Ψ₁ slitPlane ∧ DifferentiableOn ℂ Ψ₂ slitPlane ∧
      (∀ x : ℂ, 0 < x.im → Ψ₁ x = n73f_Psi1 x ∧ Ψ₂ x = n73f_Psi2 x) ∧
      (∀ x : ℂ, x.im < 0 →
        Ψ₁ x = -n73f_fc1 x + x⁻¹ * (-(2 / (√5 : ℝ) * Real.sin (2 * π / 5)) * n73f_fc1 (-1 / x) +
          2 / (√5 : ℝ) * Real.sin (π / 5) * n73f_fc2 (-1 / x)) ∧
        Ψ₂ x = -n73f_fc2 x + x⁻¹ * (2 / (√5 : ℝ) * Real.sin (π / 5) * n73f_fc1 (-1 / x) +
          2 / (√5 : ℝ) * Real.sin (2 * π / 5) * n73f_fc2 (-1 / x))) ∧
      ∀ x ∈ slitPlane, n73f_psiC (11 / 60) 0 x = Ψ₁ x ∧ n73f_psiC (59 / 60) 1 x = Ψ₂ x := by
  obtain ⟨Ψ₁, Ψ₂, h1, h2, hup, hlo, -⟩ := n73f_cor3_v95
  obtain ⟨d1, d2, pu, -⟩ := n73f_theorem102c
  have at1 : ∀ f : ℂ → ℂ, DifferentiableOn ℂ f slitPlane → ∀ x ∈ slitPlane,
      DifferentiableAt ℂ f x := fun f hf x hx ↦ hf.differentiableAt (isOpen_slitPlane.mem_nhds hx)
  refine ⟨Ψ₁, Ψ₂, h1, h2, hup, hlo, fun x hx ↦ ⟨?_, ?_⟩⟩
  · refine n73f_slit_ext (at1 _ d1) (at1 _ h1) (fun y hy ↦ ?_) hx
    obtain ⟨δ, h₀, ha⟩ := n73f_half_adm hy
    rw [(pu y δ h₀ hy ha).1, (n73f_corollary4 hy δ h₀ ha).1, (hup y hy).1]
  · refine n73f_slit_ext (at1 _ d2) (at1 _ h2) (fun y hy ↦ ?_) hx
    obtain ⟨δ, h₀, ha⟩ := n73f_half_adm hy
    rw [(pu y δ h₀ hy ha).2, (n73f_corollary4 hy δ h₀ ha).2, (hup y hy).2]

end MockTheta.N73
