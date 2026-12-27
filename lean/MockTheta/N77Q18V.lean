module

public import MockTheta.N77Q17Shift
public import MockTheta.N77Q16Shift
import Mathlib.Tactic

/-!
# v280 Lemma P386 (1)(a) for complex `a` and for the `ψ₀*` integrands

`H_a` for complex `a = α + iβ` is `H_α·G_β` with the entire factor `G_β(s) = e^{πβ + 2πiβs}`,
`|G_β(re)| ≤ e^{π|β|}e^{2π|β||r|}` on every ray (`n77_q18_Hc_eq`, `n77_q18_G_bd`), so the turning
lemma `n77_q17_rotate_le` for `H_α·G` applies:

* `n77_q18_hom`: the homotopy `∫_{Γ_{γ_L,γ_R}} H_a = ∫_{Γ_γ} H_a` for complex `a`;
* `n77_q18_shiftWc`, `n77_q18_shiftV`: the shift identity for complex `a` on a straight line and
  on a V-shaped contour under the text's condition on `N`;
* `n77_q18_P386_psi0` (tagged): (1)(a) for `H^{(0)}_{1/2} = H_{1/2}e^{w}` and
  `H̃^{(0)}_{1/2} = H̃_{1/2}e^{w}` (`w = its`) in the text's form (prefactor `e^{t/8 − t/2}`,
  `z = −1`, `τ⁰ₙ`, `D⁰_N = q^{−N}D_N`), from the complex-`a` identity at `a = ½ + x`, `3/2 + x`;
* `n77_q18_P386_onea` (tagged whole): (1)(a) for all four integrands.
-/

@[expose] public section

open Complex Set Filter Topology MeasureTheory QSeries.Analytic
open scoped Real

noncomputable section

namespace MockTheta.N77

open MockTheta.Z9 MockTheta.N34 MockTheta.N43 MockTheta.N49 MockTheta.N62 MockTheta.N69
  MockTheta.N63

/-- The factor `G_β(s) = e^{πβ + 2πiβs}`. -/
def n77_q18_G (β : ℝ) (s : ℂ) : ℂ := cexp (π * β + 2 * π * I * β * s)

/-- `H_a = H_{Re a}·G_{Im a}`. -/
lemma n77_q18_Hc_eq (x a s : ℂ) : n77_q16_Hc x a s = n77_m9_H x a.re s * n77_q18_G a.im s := by
  unfold n77_q16_Hc n77_m9_H n77_q18_G
  have ha : a = (a.re : ℂ) + (a.im : ℂ) * I := (re_add_im a).symm
  have e : cexp (-(π * I * a)) * cexp (n62_s_t x * s ^ 2 / 2 + 2 * π * a * s) =
      cexp (-(π * I * a.re)) * cexp (n62_s_t x * s ^ 2 / 2 + 2 * π * a.re * s) *
        cexp (π * a.im + 2 * π * I * a.im * s) := by
    rw [← Complex.exp_add, ← Complex.exp_add, ← Complex.exp_add]
    congr 1
    linear_combination (-(π * I) + 2 * π * s) * ha + (-(π * (a.im : ℂ))) * I_sq
  calc _ = I * n62_s_C0 x * (cexp (-(π * I * a)) *
        cexp (n62_s_t x * s ^ 2 / 2 + 2 * π * a * s)) *
        n34_e_iPhi x (z9_b x * s) / (1 + cexp (2 * π * s)) := by ring
    _ = _ := by rw [e]; ring

lemma n77_q18_G_diff (β : ℝ) : Differentiable ℂ (n77_q18_G β) := by
  unfold n77_q18_G; fun_prop

lemma n77_q18_G_bd (β : ℝ) {e : ℂ} (he : ‖e‖ = 1) (r : ℝ) :
    ‖n77_q18_G β ((r : ℂ) * e)‖ ≤ Real.exp (π * |β|) * Real.exp (2 * π * |β| * |r|) := by
  have hpi := Real.pi_pos
  rw [n77_q18_G, Complex.norm_exp, ← Real.exp_add]
  apply Real.exp_le_exp.2
  have hre : (π * β + 2 * π * I * β * (r * e) : ℂ).re = π * β - 2 * π * (β * r * e.im) := by
    simp [mul_re, mul_im]; ring
  have h1 : |e.im| ≤ 1 := he ▸ abs_im_le_norm e
  rw [hre]
  have h2 : |β * r * e.im| ≤ |β| * |r| := by
    rw [abs_mul, abs_mul]
    exact mul_le_of_le_one_right (by positivity) h1
  have h3 := le_abs_self β
  have h4 := neg_abs_le (β * r * e.im)
  nlinarith

/-- Turning a half-ray of `H_a·G` between any two rays of the box (any order), for `G` controlled
on every ray. -/
lemma n77_q18_rot {αm γm εm C0 x0 : ℝ} (hP : n77_q10_Par αm γm εm)
    (hC0 : 0 < C0) (hΦ : n77_q10_PhiProp αm γm εm C0 x0) {x : ℂ}
    (hx0 : x ≠ 0) (hxs : ‖x‖ ≤ x0) (hε : |arg x| ≤ εm) {δ₁ δ₂ : ℝ} (h1 : 0 < δ₁) (h2 : 0 < δ₂)
    (hα1 : |arg x / 2 - δ₁| ≤ αm) (hα2 : |arg x / 2 - δ₂| ≤ αm)
    (hγ1 : |arg x / 2 + δ₁| ≤ γm) (hγ2 : |arg x / 2 + δ₂| ≤ γm) (a : ℝ) {G : ℂ → ℂ} {B M : ℝ}
    (hG : ∀ δ : ℝ, ∀ r : ℝ, DifferentiableAt ℂ G ((r : ℂ) * n62_s_eg x δ) ∧
      ‖G ((r : ℂ) * n62_s_eg x δ)‖ ≤ B * Real.exp (M * |r|))
    (ε : ℝ) (hε1 : ε = 1 ∨ ε = -1) :
    IntegrableOn (fun r : ℝ ↦ n77_m9_H x a (0 + r * (ε * n62_s_eg x δ₁)) *
        G (0 + r * (ε * n62_s_eg x δ₁)) * (ε * n62_s_eg x δ₁)) (Ioi 0) ∧
      IntegrableOn (fun r : ℝ ↦ n77_m9_H x a (0 + r * (ε * n62_s_eg x δ₂)) *
        G (0 + r * (ε * n62_s_eg x δ₂)) * (ε * n62_s_eg x δ₂)) (Ioi 0) ∧
      ∫ r in Ioi (0 : ℝ), n77_m9_H x a (0 + r * (ε * n62_s_eg x δ₁)) *
          G (0 + r * (ε * n62_s_eg x δ₁)) * (ε * n62_s_eg x δ₁) =
        ∫ r in Ioi (0 : ℝ), n77_m9_H x a (0 + r * (ε * n62_s_eg x δ₂)) *
          G (0 + r * (ε * n62_s_eg x δ₂)) * (ε * n62_s_eg x δ₂) := by
  rcases le_total δ₁ δ₂ with h | h
  · exact n77_q17_rotate_le hP hC0 hΦ hx0 hxs hε h1 h hα1 hα2 hγ1 hγ2 a
      (fun δ _ _ r ↦ hG δ r) ε hε1
  · obtain ⟨i1, i2, e⟩ := n77_q17_rotate_le hP hC0 hΦ hx0 hxs hε h2 h hα2 hα1 hγ2 hγ1 a
      (fun δ _ _ r ↦ hG δ r) ε hε1
    exact ⟨i2, i1, e.symm⟩

/-- **The homotopy for complex `a`**: `∫_{Γ_{γ_L,γ_R}} H_a = ∫_{Γ_γ} H_a`. -/
theorem n77_q18_hom {αm γm εm C0 x0 : ℝ} (hP : n77_q10_Par αm γm εm) (hC0 : 0 < C0)
    (hΦ : n77_q10_PhiProp αm γm εm C0 x0) {x : ℂ} (hx0 : x ≠ 0) (hxs : ‖x‖ ≤ x0)
    (hε : |arg x| ≤ εm) {δL δR δ : ℝ} (hL1 : 0 < δL) (hL2 : |arg x / 2 - δL| ≤ αm)
    (hL3 : |arg x / 2 + δL| ≤ γm) (hR1 : 0 < δR) (hR2 : |arg x / 2 - δR| ≤ αm)
    (hR3 : |arg x / 2 + δR| ≤ γm) (h1 : 0 < δ) (h2 : |arg x / 2 - δ| ≤ αm)
    (h3 : |arg x / 2 + δ| ≤ γm) (a : ℂ) :
    n77_q10_IV (n77_q16_Hc x a) x δL δR =
      ∫ r : ℝ, n77_q16_Hc x a (r * n62_s_eg x δ) * n62_s_eg x δ := by
  set G := n77_q18_G a.im
  have hG : ∀ δ' : ℝ, ∀ r : ℝ, DifferentiableAt ℂ G ((r : ℂ) * n62_s_eg x δ') ∧
      ‖G ((r : ℂ) * n62_s_eg x δ')‖ ≤
        Real.exp (π * |a.im|) * Real.exp (2 * π * |a.im| * |r|) := fun δ' r ↦
    ⟨(n77_q18_G_diff _).differentiableAt, n77_q18_G_bd _ (n77_m9_norm_eg x δ') r⟩
  have e : n77_q16_Hc x a = fun s ↦ n77_m9_H x a.re s * G s := funext (n77_q18_Hc_eq x a)
  rw [e]
  obtain ⟨-, -, eR⟩ := n77_q18_rot hP hC0 hΦ hx0 hxs hε hR1 h1 hR2 h2 hR3 h3 a.re hG 1
    (Or.inl rfl)
  obtain ⟨-, -, eL⟩ := n77_q18_rot hP hC0 hΦ hx0 hxs hε hL1 h1 hL2 h2 hL3 h3 a.re hG (-1)
    (Or.inr rfl)
  obtain ⟨i1, -, -⟩ := n77_q18_rot hP hC0 hΦ hx0 hxs hε h1 h1 h2 h2 h3 h3 a.re hG 1
    (Or.inl rfl)
  obtain ⟨i2, -, -⟩ := n77_q18_rot hP hC0 hΦ hx0 hxs hε h1 h1 h2 h2 h3 h3 a.re hG (-1)
    (Or.inr rfl)
  simp only [ofReal_one, one_mul, ofReal_neg, neg_mul] at eR eL i1 i2
  have Lδ := n63_e_line_integrable (f := fun s ↦ n77_m9_H x a.re s * G s) i1 i2
  have sδ := integral_line_eq_rays (f := fun s ↦ n77_m9_H x a.re s * G s) (g := 0) Lδ
  simp only [zero_add] at sδ eR eL
  have hD : n77_q10_IV (fun s ↦ n77_m9_H x a.re s * G s) x δL δR =
      ∫ r : ℝ, n77_m9_H x a.re (r * n62_s_eg x δ) * G (r * n62_s_eg x δ) * n62_s_eg x δ := by
    rw [n77_q10_IV, sδ, eR, eL]
  exact hD

/-- **The shift identity for complex `a`** on a straight admissible line. -/
theorem n77_q18_shiftWc {x : ℂ} {δ : ℝ} (hx : x ∈ slitPlane) (hx4 : ‖x‖ ≤ 1 / 4)
    (hδ : 0 < δ) (hδ' : δ < π / 2 - |arg x / 2|) {N : ℕ} (hN : n69_a_cond x δ N) (a : ℂ) :
    cexp (n62_s_t x / 8) * ∫ r : ℝ, n77_q16_Hc x a (r * n62_s_eg x δ) * n62_s_eg x δ =
      ∑ n ∈ Finset.range N, -(cexp (2 * π * I * a))⁻¹ ^ (n + 1) * n43_tau n (n62_s_t x) +
        (cexp (2 * π * I * a))⁻¹ ^ N * cexp (n62_s_t x / 8) *
          ∫ r : ℝ, n77_q16_Hc x a (r * n62_s_eg x δ) *
            n43_D (n62_s_t x) (I * n62_s_t x * (r * n62_s_eg x δ)) N * n62_s_eg x δ := by
  have hα : |arg x / 2 - δ| < π / 2 := by
    rw [abs_lt]
    constructor <;> linarith [le_abs_self (arg x / 2), neg_abs_le (arg x / 2)]
  by_cases hi : x.im = 0
  · have hre : 0 < x.re := by
      rcases hx with h | h
      · exact h
      · exact absurd hi h
    have hxr : x = ((x.re : ℝ) : ℂ) := Complex.ext (by simp) (by simp [hi])
    have hinv : (1 / 2 : ℝ) < (x⁻¹).re := by
      have h1 : x.re ≤ 1 / 4 := (re_le_norm x).trans hx4
      rw [hxr, ← ofReal_inv, ofReal_re]
      rw [lt_inv_comm₀ (by norm_num) hre]; linarith
    exact (n77_q16_shift_r ⟨hre, hinv, hx4, hδ, hδ', hα⟩ hN a).2
  · exact (n77_q16_shift_i ⟨hi, hx4, hδ, hδ', hα⟩ hN a).2

/-- **The shift identity for complex `a` on V-shaped contours** under the text's condition
`(N − ½)|t| cos γ < π cos α` on both rays. -/
theorem n77_q18_shiftV {αm γm εm C0 x0 : ℝ} (hP : n77_q10_Par αm γm εm) (hC0 : 0 < C0)
    (hΦ : n77_q10_PhiProp αm γm εm C0 x0) {x : ℂ} (hx0 : x ≠ 0) (hxs : ‖x‖ ≤ x0)
    (hx4 : ‖x‖ ≤ 1 / 4) (hε : |arg x| ≤ εm) {δL δR : ℝ} (hL1 : 0 < δL)
    (hL2 : |arg x / 2 - δL| ≤ αm) (hL3 : |arg x / 2 + δL| ≤ γm) (hR1 : 0 < δR)
    (hR2 : |arg x / 2 - δR| ≤ αm) (hR3 : |arg x / 2 + δR| ≤ γm) (a : ℂ) {N : ℕ}
    (hcL : n69_a_cond x δL N) (hcR : n69_a_cond x δR N) :
    cexp (n62_s_t x / 8) * n77_q10_IV (n77_q16_Hc x a) x δL δR =
      ∑ n ∈ Finset.range N, -(cexp (2 * π * I * a))⁻¹ ^ (n + 1) * n43_tau n (n62_s_t x) +
        (cexp (2 * π * I * a))⁻¹ ^ N * cexp (n62_s_t x / 8) *
          n77_q10_IV (fun s ↦ n77_q16_Hc x a s * n43_D (n62_s_t x) (I * n62_s_t x * s) N)
            x δL δR := by
  have hpi := Real.pi_pos
  obtain ⟨hαp, hαm, hγp, hγm, -, hεm⟩ := id hP
  have hslit : x ∈ slitPlane := Complex.mem_slitPlane_iff_arg.2
    ⟨fun h ↦ by rw [h, abs_of_pos hpi] at hε; linarith, hx0⟩
  have hδ' : δR < π / 2 - |arg x / 2| := by
    have a1 := abs_le.1 hR2; have a2 := abs_le.1 hR3
    rcases abs_cases (arg x / 2) with ⟨h, -⟩ | ⟨h, -⟩ <;> rw [h] <;> linarith
  have hS := n77_q18_shiftWc hslit hx4 hR1 hδ' hcR a
  rw [n77_q18_hom hP hC0 hΦ hx0 hxs hε hL1 hL2 hL3 hR1 hR2 hR3 hR1 hR2 hR3 a]
  -- the margin and `D_N` on the sector between the rays
  set Bn := ((N : ℝ) - 1 / 2) * ‖n62_s_t x‖
  set A := arg x / 2
  have fL : 0 < n77_q17_f A Bn δL := by
    have := hcL; unfold n69_a_cond at this; simp only [n77_q17_f, Bn, A]; linarith
  have fR : 0 < n77_q17_f A Bn δR := by
    have := hcR; unfold n69_a_cond at this; simp only [n77_q17_f, Bn, A]; linarith
  set d := min 1 (min (n77_q17_f A Bn δL) (n77_q17_f A Bn δR))
  have hd0 : 0 < d := lt_min one_pos (lt_min fL fR)
  have hd1 : d ≤ 1 := min_le_left _ _
  set β := a.im
  set G : ℂ → ℂ := fun s ↦ n77_q18_G β s * n43_D (n62_s_t x) (I * n62_s_t x * s) N
  set BD := (1 / 2 * Real.exp (n77_m9_L d * (N * ‖n62_s_t x‖))) ^ N
  set MD := N * (n77_m9_L d * ‖n62_s_t x‖)
  have hBD : 0 ≤ BD := by positivity
  have hbox : ∀ δ₁ δ₂ : ℝ, |A - δ₁| ≤ αm → |A + δ₁| ≤ γm → |A - δ₂| ≤ αm → |A + δ₂| ≤ γm →
      ∀ δ, δ₁ ≤ δ → δ ≤ δ₂ → 0 ≤ Real.cos (A - δ) ∧ 0 ≤ Real.cos (A + δ) := by
    intro δ₁ δ₂ a1 b1 a2 b2 δ h h'
    have a1 := abs_le.1 a1; have a2 := abs_le.1 a2
    have b1 := abs_le.1 b1; have b2 := abs_le.1 b2
    exact ⟨Real.cos_nonneg_of_mem_Icc ⟨by linarith, by linarith⟩,
      Real.cos_nonneg_of_mem_Icc ⟨by linarith, by linarith⟩⟩
  have hG : ∀ δ₁ δ₂ : ℝ, (δ₁ = δL ∧ δ₂ = δR) ∨ (δ₁ = δR ∧ δ₂ = δL) → ∀ δ : ℝ, δ₁ ≤ δ →
      δ ≤ δ₂ → ∀ r : ℝ, DifferentiableAt ℂ G ((r : ℂ) * n62_s_eg x δ) ∧
      ‖G ((r : ℂ) * n62_s_eg x δ)‖ ≤
        (Real.exp (π * |β|) * BD) * Real.exp ((2 * π * |β| + MD) * |r|) := by
    intro δ₁ δ₂ hδ δ h h' r
    have hπ : δ₂ - δ₁ < π := by
      rcases hδ with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · have := abs_le.1 hL3; have := abs_le.1 hR3; linarith
      · have := abs_le.1 hL3; have := abs_le.1 hR3; linarith
    have hm : min (n77_q17_f A Bn δ₁) (n77_q17_f A Bn δ₂) =
        min (n77_q17_f A Bn δL) (n77_q17_f A Bn δR) := by
      rcases hδ with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · rfl
      · exact min_comm _ _
    have hmar := n77_q17_margin (A := A) (B := Bn) h h' hπ (by rw [hm]; exact (lt_min fL fR).le)
    rw [hm] at hmar
    obtain ⟨c1, c2⟩ : 0 ≤ Real.cos (A - δ) ∧ 0 ≤ Real.cos (A + δ) := by
      rcases hδ with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact hbox _ _ hL2 hL3 hR2 hR3 δ h h'
      · exact hbox _ _ hR2 hR3 hL2 hL3 δ h h'
    obtain ⟨hDd, hDb⟩ := n77_q17_DN_ray hd0 hd1 c1 c2 ((min_le_right _ _).trans hmar) r
    refine ⟨((n77_q18_G_diff β).differentiableAt).mul hDd, ?_⟩
    have hGb := n77_q18_G_bd β (n77_m9_norm_eg x δ) r
    simp only [G]
    rw [norm_mul]
    calc _ ≤ (Real.exp (π * |β|) * Real.exp (2 * π * |β| * |r|)) *
          (BD * Real.exp (MD * |r|)) := by gcongr
      _ = _ := by
        rw [show (2 * π * |β| + MD) * |r| = 2 * π * |β| * |r| + MD * |r| by ring,
          Real.exp_add]; ring
  -- turn the left half of `H_α·G` from `δ_L` to `δ_R`
  have eL : ∫ r in Ioi (0 : ℝ), n77_m9_H x a.re (0 + r * ((-1 : ℝ) * n62_s_eg x δL)) *
        G (0 + r * ((-1 : ℝ) * n62_s_eg x δL)) * ((-1 : ℝ) * n62_s_eg x δL) =
      ∫ r in Ioi (0 : ℝ), n77_m9_H x a.re (0 + r * ((-1 : ℝ) * n62_s_eg x δR)) *
        G (0 + r * ((-1 : ℝ) * n62_s_eg x δR)) * ((-1 : ℝ) * n62_s_eg x δR) := by
    rcases le_total δL δR with h | h
    · exact (n77_q17_rotate_le hP hC0 hΦ hx0 hxs hε hL1 h hL2 hR2 hL3 hR3 a.re
        (hG δL δR (Or.inl ⟨rfl, rfl⟩)) (-1) (Or.inr rfl)).2.2
    · exact (n77_q17_rotate_le hP hC0 hΦ hx0 hxs hε hR1 h hR2 hL2 hR3 hL3 a.re
        (hG δR δL (Or.inr ⟨rfl, rfl⟩)) (-1) (Or.inr rfl)).2.2.symm
  have hGR : ∀ δ : ℝ, δR ≤ δ → δ ≤ δR → ∀ r : ℝ, DifferentiableAt ℂ G ((r : ℂ) * n62_s_eg x δ) ∧
      ‖G ((r : ℂ) * n62_s_eg x δ)‖ ≤
        (Real.exp (π * |β|) * BD) * Real.exp ((2 * π * |β| + MD) * |r|) := fun δ h h' r ↦ by
    rcases le_total δL δR with hh | hh
    · exact hG δL δR (Or.inl ⟨rfl, rfl⟩) δ (by linarith) h' r
    · exact hG δR δL (Or.inr ⟨rfl, rfl⟩) δ h (by linarith) r
  obtain ⟨i1, -⟩ := n77_q17_rotate_le hP hC0 hΦ hx0 hxs hε hR1 le_rfl hR2 hR2 hR3 hR3 a.re hGR 1
    (Or.inl rfl)
  obtain ⟨i2, -⟩ := n77_q17_rotate_le hP hC0 hΦ hx0 hxs hε hR1 le_rfl hR2 hR2 hR3 hR3 a.re hGR
    (-1) (Or.inr rfl)
  simp only [ofReal_one, one_mul, ofReal_neg, neg_mul] at eL i1 i2
  have Lδ := n63_e_line_integrable (f := fun s ↦ n77_m9_H x a.re s * G s) i1 i2
  have sδ := integral_line_eq_rays (f := fun s ↦ n77_m9_H x a.re s * G s) (g := 0) Lδ
  simp only [zero_add] at sδ eL
  have hD : n77_q10_IV (fun s ↦ n77_m9_H x a.re s * G s) x δL δR =
      ∫ r : ℝ, n77_m9_H x a.re (r * n62_s_eg x δR) * G (r * n62_s_eg x δR) * n62_s_eg x δR := by
    rw [n77_q10_IV, sδ, eL]
  have e1 : (fun s ↦ n77_q16_Hc x a s * n43_D (n62_s_t x) (I * n62_s_t x * s) N) =
      fun s ↦ n77_m9_H x a.re s * G s := by
    funext s; simp only [G, β]; rw [n77_q18_Hc_eq]; ring
  rw [e1, hD, hS]
  congr 2
  refine integral_congr_ae (Eventually.of_forall fun r ↦ ?_)
  simp only [G, β]; rw [n77_q18_Hc_eq]; ring

/-! ### The `ψ₀*` integrands -/

lemma n77_q18_IV_const (k : ℂ) (f : ℂ → ℂ) (x : ℂ) (δL δR : ℝ) :
    n77_q10_IV (fun s ↦ k * f s) x δL δR = k * n77_q10_IV f x δL δR := by
  unfold n77_q10_IV
  simp_rw [mul_assoc k]
  rw [integral_const_mul, integral_const_mul, mul_sub]

/-- `−(z⁻¹)^{n+1}τₙ = (−1)ⁿe^{t}τ⁰ₙ` for `z⁻¹ = −e^{t}`. -/
lemma n77_q18_tau (t : ℂ) (n : ℕ) :
    cexp (-t) * (-(-cexp t) ^ (n + 1) * n43_tau n t) = (-1) ^ n * n43_tau0 n t := by
  unfold n43_tau n43_tau0
  have key : cexp (-t) * cexp (((n + 1 : ℕ) : ℂ) * t) * cexp (-(((n : ℂ) ^ 2 + n) * t)) =
      cexp (-((n : ℂ) ^ 2 * t)) := by
    rw [← Complex.exp_add, ← Complex.exp_add]; congr 1; push_cast; ring
  rw [neg_pow, ← Complex.exp_nat_mul, div_eq_mul_inv, div_eq_mul_inv, pow_succ]
  linear_combination ((-1 : ℂ) ^ n * (2 * n43_poch t n)⁻¹) * key

/-- The `ψ₀*` form of the V-shaped shift identity for `H_c·e^{its}` (`c` real, `e^{2πic} = −1`):
`e^{t/8 − t/2}∫H_cE = Σ_{n<N}(−1)ⁿτ⁰ₙ + (−1)ᴺe^{t/8 − t/2}e^{tN}∫H_cE·D_N`. -/
theorem n77_q18_shift0 {αm γm εm C0 x0 : ℝ} (hP : n77_q10_Par αm γm εm) (hC0 : 0 < C0)
    (hΦ : n77_q10_PhiProp αm γm εm C0 x0) {x : ℂ} (hx0 : x ≠ 0) (hxs : ‖x‖ ≤ x0)
    (hx4 : ‖x‖ ≤ 1 / 4) (hε : |arg x| ≤ εm) {δL δR : ℝ} (hL1 : 0 < δL)
    (hL2 : |arg x / 2 - δL| ≤ αm) (hL3 : |arg x / 2 + δL| ≤ γm) (hR1 : 0 < δR)
    (hR2 : |arg x / 2 - δR| ≤ αm) (hR3 : |arg x / 2 + δR| ≤ γm) {c : ℝ}
    (hc : cexp (2 * π * I * c) = -1) {N : ℕ}
    (hcL : n69_a_cond x δL N) (hcR : n69_a_cond x δR N) :
    cexp (n62_s_t x / 8 - n62_s_t x / 2) *
        n77_q10_IV (fun s ↦ n77_m9_H x c s * cexp (I * n62_s_t x * s)) x δL δR =
      ∑ n ∈ Finset.range N, (-1) ^ n * n43_tau0 n (n62_s_t x) +
        (-1) ^ N * cexp (n62_s_t x / 8 - n62_s_t x / 2) * cexp (n62_s_t x * N) *
          n77_q10_IV (fun s ↦ n77_m9_H x c s * cexp (I * n62_s_t x * s) *
            n43_D (n62_s_t x) (I * n62_s_t x * s) N) x δL δR := by
  have h := n77_q18_shiftV hP hC0 hΦ hx0 hxs hx4 hε hL1 hL2 hL3 hR1 hR2 hR3 ((c : ℂ) + x)
    hcL hcR
  set t := n62_s_t x with ht
  have hk : cexp (-(π * I * x)) = cexp (t / 2) := by rw [ht, n62_s_t]; congr 1; ring
  have e1 : n77_q16_Hc x ((c : ℂ) + x) =
      fun s ↦ cexp (t / 2) * (n77_m9_H x c s * cexp (I * t * s)) := by
    funext s; rw [n77_q16_Hc_shift, hk]
  have e2 : (fun s ↦ n77_q16_Hc x ((c : ℂ) + x) s * n43_D t (I * t * s) N) =
      fun s ↦ cexp (t / 2) * (n77_m9_H x c s * cexp (I * t * s) * n43_D t (I * t * s) N) := by
    funext s; rw [n77_q16_Hc_shift, hk]; ring
  rw [e2, e1, n77_q18_IV_const, n77_q18_IV_const] at h
  have hz : (cexp (2 * π * I * ((c : ℂ) + x)))⁻¹ = -cexp t := by
    rw [mul_add, Complex.exp_add, hc, ht, n62_s_t]
    rw [show 2 * π * I * x = -(-2 * π * I * x) by ring, Complex.exp_neg]
    rw [neg_one_mul, neg_inv, inv_inv]
  rw [hz] at h
  set V := n77_q10_IV (fun s ↦ n77_m9_H x c s * cexp (I * t * s)) x δL δR
  set W := n77_q10_IV (fun s ↦ n77_m9_H x c s * cexp (I * t * s) * n43_D t (I * t * s) N)
    x δL δR
  have hsum : ∑ n ∈ Finset.range N, (-1) ^ n * n43_tau0 n t =
      cexp (-t) * ∑ n ∈ Finset.range N, -(-cexp t) ^ (n + 1) * n43_tau n t := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun n _ ↦ (n77_q18_tau t n).symm
  have hE1 : cexp (t / 8 - t / 2) = cexp (-t) * (cexp (t / 8) * cexp (t / 2)) := by
    rw [← Complex.exp_add, ← Complex.exp_add]; congr 1; ring
  have hE2 : cexp (t * N) = cexp t ^ N := by
    rw [← Complex.exp_nat_mul]; congr 1; ring
  have hp := neg_pow (cexp t) N
  rw [hsum, hE1, hE2]
  linear_combination cexp (-t) * h + cexp (-t) * cexp (t / 8) * cexp (t / 2) * W * hp

/-- The homotopy for `H_c·e^{its}` (`c` real). -/
theorem n77_q18_hom0 {αm γm εm C0 x0 : ℝ} (hP : n77_q10_Par αm γm εm) (hC0 : 0 < C0)
    (hΦ : n77_q10_PhiProp αm γm εm C0 x0) {x : ℂ} (hx0 : x ≠ 0) (hxs : ‖x‖ ≤ x0)
    (hε : |arg x| ≤ εm) {δL δR δ : ℝ} (hL1 : 0 < δL) (hL2 : |arg x / 2 - δL| ≤ αm)
    (hL3 : |arg x / 2 + δL| ≤ γm) (hR1 : 0 < δR) (hR2 : |arg x / 2 - δR| ≤ αm)
    (hR3 : |arg x / 2 + δR| ≤ γm) (h1 : 0 < δ) (h2 : |arg x / 2 - δ| ≤ αm)
    (h3 : |arg x / 2 + δ| ≤ γm) (c : ℝ) :
    n77_q10_IV (fun s ↦ n77_m9_H x c s * cexp (I * n62_s_t x * s)) x δL δR =
      ∫ r : ℝ, n77_m9_H x c (r * n62_s_eg x δ) * cexp (I * n62_s_t x * (r * n62_s_eg x δ)) *
        n62_s_eg x δ := by
  have h := n77_q18_hom hP hC0 hΦ hx0 hxs hε hL1 hL2 hL3 hR1 hR2 hR3 h1 h2 h3 ((c : ℂ) + x)
  have e1 : n77_q16_Hc x ((c : ℂ) + x) =
      fun s ↦ cexp (-(π * I * x)) * (n77_m9_H x c s * cexp (I * n62_s_t x * s)) :=
    funext fun s ↦ n77_q16_Hc_shift x c s
  rw [e1, n77_q18_IV_const] at h
  simp_rw [mul_assoc (cexp (-(π * I * x)))] at h
  rw [integral_const_mul] at h
  have hk : cexp (-(π * I * x)) ≠ 0 := Complex.exp_ne_zero _
  have := mul_left_cancel₀ hk h
  rw [this]

lemma n77_q18_half : cexp (2 * π * I * ((1 / 2 : ℝ) : ℂ)) = -1 := by
  rw [show 2 * π * I * ((1 / 2 : ℝ) : ℂ) = π * I by push_cast; ring, Complex.exp_pi_mul_I]

lemma n77_q18_half1 : cexp (2 * π * I * ((1 / 2 + 1 : ℝ) : ℂ)) = -1 := by
  rw [show 2 * π * I * ((1 / 2 + 1 : ℝ) : ℂ) = π * I + 2 * π * I by push_cast; ring,
    Complex.exp_add, Complex.exp_pi_mul_I, Complex.exp_two_pi_mul_I, mul_one]

/-- **v280 Lemma P386 (1)(a) for the `ψ₀*` integrands**: for `0 < α_max, γ_max < 90°`,
`0 < ε_max < 180°` there is `x₀ > 0` such that for `0 < |x| ≤ x₀`, `|arg x| ≤ ε_max`, every
V-shaped contour `Γ_{γ_L,γ_R}` and straight `Γ_γ` with `|α|, |γ|` in the box and `α < γ`, the
integrands `H^{(0)}_{1/2} = H_{1/2}e^{w}` and `H̃^{(0)}_{1/2} = H̃_{1/2}e^{w}` (`w = its`) satisfy
`∫_{Γ_{γ_L,γ_R}} = ∫_{Γ_γ}`, and for every `N` with `(N − ½)|t| cos γ_{L,R} < π cos α_{L,R}`:
`e^{t/8 − t/2}∫_{Γ_{γ_L,γ_R}} H⁽⁰⁾ = Σ_{n<N}(−1)ⁿτ⁰ₙ(t) +
(−1)ᴺe^{t/8 − t/2}∫_{Γ_{γ_L,γ_R}} H⁽⁰⁾D⁰_N`
with `D⁰_N = q^{−N}D_N = e^{tN}D_N`, and the same for `H̃⁽⁰⁾`.
Scope: `|x| ≤ min(x₀, 1/4)`, `x₀` that of Lemma P377 (2); the V-integral is `n77_q10_IV`; proved
from the complex-`a` identity (`n77_q18_shiftV`) at `a = ½ + x` and `a = 3/2 + x`.
[formalises: v280 Lemma P386 (1a, the ψ₀* integrands)] -/
theorem n77_q18_P386_psi0 {αm γm εm : ℝ} (hP : n77_q10_Par αm γm εm) :
    ∃ x0 : ℝ, 0 < x0 ∧ ∀ x : ℂ, x ≠ 0 → ‖x‖ ≤ x0 → |arg x| ≤ εm →
      ∀ δL δR δ : ℝ, 0 < δL → |arg x / 2 - δL| ≤ αm → |arg x / 2 + δL| ≤ γm →
      0 < δR → |arg x / 2 - δR| ≤ αm → |arg x / 2 + δR| ≤ γm →
      0 < δ → |arg x / 2 - δ| ≤ αm → |arg x / 2 + δ| ≤ γm →
      (n77_q10_IV (fun s ↦ n77_m9_H x (1 / 2) s * cexp (I * n62_s_t x * s)) x δL δR =
        ∫ r : ℝ, n77_m9_H x (1 / 2) (r * n62_s_eg x δ) *
          cexp (I * n62_s_t x * (r * n62_s_eg x δ)) * n62_s_eg x δ) ∧
      (n77_q10_IV (fun s ↦ n77_m9_Ht x (1 / 2) s * cexp (I * n62_s_t x * s)) x δL δR =
        ∫ r : ℝ, n77_m9_Ht x (1 / 2) (r * n62_s_eg x δ) *
          cexp (I * n62_s_t x * (r * n62_s_eg x δ)) * n62_s_eg x δ) ∧
      ∀ N : ℕ, n69_a_cond x δL N → n69_a_cond x δR N →
      (cexp (n62_s_t x / 8 - n62_s_t x / 2) *
          n77_q10_IV (fun s ↦ n77_m9_H x (1 / 2) s * cexp (I * n62_s_t x * s)) x δL δR =
        ∑ n ∈ Finset.range N, (-1) ^ n * n43_tau0 n (n62_s_t x) +
          (-1) ^ N * cexp (n62_s_t x / 8 - n62_s_t x / 2) * cexp (n62_s_t x * N) *
            n77_q10_IV (fun s ↦ n77_m9_H x (1 / 2) s * cexp (I * n62_s_t x * s) *
              n43_D (n62_s_t x) (I * n62_s_t x * s) N) x δL δR) ∧
      (cexp (n62_s_t x / 8 - n62_s_t x / 2) *
          n77_q10_IV (fun s ↦ n77_m9_Ht x (1 / 2) s * cexp (I * n62_s_t x * s)) x δL δR =
        ∑ n ∈ Finset.range N, (-1) ^ n * n43_tau0 n (n62_s_t x) +
          (-1) ^ N * cexp (n62_s_t x / 8 - n62_s_t x / 2) * cexp (n62_s_t x * N) *
            n77_q10_IV (fun s ↦ n77_m9_Ht x (1 / 2) s * cexp (I * n62_s_t x * s) *
              n43_D (n62_s_t x) (I * n62_s_t x * s) N) x δL δR) := by
  obtain ⟨C0, x0, hC0, hx0, hΦ⟩ := n77_q10_PhiProp_ex hP
  refine ⟨min x0 (1 / 4), lt_min hx0 (by norm_num), fun x hx hxs hε δL δR δ hL1 hL2 hL3 hR1 hR2
    hR3 h1 h2 h3 ↦ ?_⟩
  have hx1 : ‖x‖ ≤ x0 := hxs.trans (min_le_left _ _)
  have hx4 : ‖x‖ ≤ 1 / 4 := hxs.trans (min_le_right _ _)
  have e1 : n77_m9_Ht x (1 / 2) = n77_m9_H x (1 / 2 + 1) := funext (n77_m9_Ht_eq x (1 / 2))
  simp only [e1]
  refine ⟨n77_q18_hom0 hP hC0 hΦ hx hx1 hε hL1 hL2 hL3 hR1 hR2 hR3 h1 h2 h3 _,
    n77_q18_hom0 hP hC0 hΦ hx hx1 hε hL1 hL2 hL3 hR1 hR2 hR3 h1 h2 h3 _, fun N hcL hcR ↦
    ⟨n77_q18_shift0 hP hC0 hΦ hx hx1 hx4 hε hL1 hL2 hL3 hR1 hR2 hR3 n77_q18_half hcL hcR,
     n77_q18_shift0 hP hC0 hΦ hx hx1 hx4 hε hL1 hL2 hL3 hR1 hR2 hR3 n77_q18_half1 hcL hcR⟩⟩

/-- **v280 Lemma P386 (1)(a)** (whole): for `0 < α_max, γ_max < 90°`, `0 < ε_max < 180°` there is
`x₀ > 0` such that for `0 < |x| ≤ x₀`, `|arg x| ≤ ε_max`, every V-shaped contour `Γ_{γ_L,γ_R}`
and straight `Γ_γ` with `|α|, |γ|` in the box and `α < γ`: the homotopy
`∫_{Γ_{γ_L,γ_R}} = ∫_{Γ_γ}` for `H_a`, `H̃_a` (real `a`), `H^{(0)}_{1/2}`, `H̃^{(0)}_{1/2}`, and
for every `N` with `(N − ½)|t| cos γ_{L,R} < π cos α_{L,R}` the shift identity for all four.
Scope: `|x| ≤ min(x₀, 1/4)`, `x₀` that of Lemma P377 (2); `H^{(0)}_{1/2} = H_{1/2}e^{w}` with
prefactor `e^{t/8 − t/2}`, `z = −1`, `τ⁰ₙ`, `D⁰_N = e^{tN}D_N`; combines `n77_q10_IV_hom`,
`n77_q17_P386_shift` and `n77_q18_P386_psi0`.
[formalises: v280 Lemma P386 (1a)] -/
theorem n77_q18_P386_onea {αm γm εm : ℝ} (hP : n77_q10_Par αm γm εm) :
    ∃ x0 : ℝ, 0 < x0 ∧ ∀ x : ℂ, x ≠ 0 → ‖x‖ ≤ x0 → |arg x| ≤ εm →
      ∀ δL δR δ : ℝ, 0 < δL → |arg x / 2 - δL| ≤ αm → |arg x / 2 + δL| ≤ γm →
      0 < δR → |arg x / 2 - δR| ≤ αm → |arg x / 2 + δR| ≤ γm →
      0 < δ → |arg x / 2 - δ| ≤ αm → |arg x / 2 + δ| ≤ γm →
      (∀ a : ℝ, n77_q10_IV (n77_m9_H x a) x δL δR =
          ∫ r : ℝ, n77_m9_H x a (r * n62_s_eg x δ) * n62_s_eg x δ ∧
        n77_q10_IV (n77_m9_Ht x a) x δL δR =
          ∫ r : ℝ, n77_m9_Ht x a (r * n62_s_eg x δ) * n62_s_eg x δ) ∧
      (n77_q10_IV (fun s ↦ n77_m9_H x (1 / 2) s * cexp (I * n62_s_t x * s)) x δL δR =
        ∫ r : ℝ, n77_m9_H x (1 / 2) (r * n62_s_eg x δ) *
          cexp (I * n62_s_t x * (r * n62_s_eg x δ)) * n62_s_eg x δ) ∧
      (n77_q10_IV (fun s ↦ n77_m9_Ht x (1 / 2) s * cexp (I * n62_s_t x * s)) x δL δR =
        ∫ r : ℝ, n77_m9_Ht x (1 / 2) (r * n62_s_eg x δ) *
          cexp (I * n62_s_t x * (r * n62_s_eg x δ)) * n62_s_eg x δ) ∧
      ∀ N : ℕ, n69_a_cond x δL N → n69_a_cond x δR N →
      (∀ a : ℝ, (cexp (n62_s_t x / 8) * n77_q10_IV (n77_m9_H x a) x δL δR =
        ∑ n ∈ Finset.range N, -(cexp (2 * π * I * a))⁻¹ ^ (n + 1) * n43_tau n (n62_s_t x) +
          (cexp (2 * π * I * a))⁻¹ ^ N * cexp (n62_s_t x / 8) *
            n77_q10_IV (fun s ↦ n77_m9_H x a s * n43_D (n62_s_t x) (I * n62_s_t x * s) N)
              x δL δR) ∧
      (cexp (n62_s_t x / 8) * n77_q10_IV (n77_m9_Ht x a) x δL δR =
        ∑ n ∈ Finset.range N, -(cexp (2 * π * I * a))⁻¹ ^ (n + 1) * n43_tau n (n62_s_t x) +
          (cexp (2 * π * I * a))⁻¹ ^ N * cexp (n62_s_t x / 8) *
            n77_q10_IV (fun s ↦ n77_m9_Ht x a s * n43_D (n62_s_t x) (I * n62_s_t x * s) N)
              x δL δR)) ∧
      (cexp (n62_s_t x / 8 - n62_s_t x / 2) *
          n77_q10_IV (fun s ↦ n77_m9_H x (1 / 2) s * cexp (I * n62_s_t x * s)) x δL δR =
        ∑ n ∈ Finset.range N, (-1) ^ n * n43_tau0 n (n62_s_t x) +
          (-1) ^ N * cexp (n62_s_t x / 8 - n62_s_t x / 2) * cexp (n62_s_t x * N) *
            n77_q10_IV (fun s ↦ n77_m9_H x (1 / 2) s * cexp (I * n62_s_t x * s) *
              n43_D (n62_s_t x) (I * n62_s_t x * s) N) x δL δR) ∧
      (cexp (n62_s_t x / 8 - n62_s_t x / 2) *
          n77_q10_IV (fun s ↦ n77_m9_Ht x (1 / 2) s * cexp (I * n62_s_t x * s)) x δL δR =
        ∑ n ∈ Finset.range N, (-1) ^ n * n43_tau0 n (n62_s_t x) +
          (-1) ^ N * cexp (n62_s_t x / 8 - n62_s_t x / 2) * cexp (n62_s_t x * N) *
            n77_q10_IV (fun s ↦ n77_m9_Ht x (1 / 2) s * cexp (I * n62_s_t x * s) *
              n43_D (n62_s_t x) (I * n62_s_t x * s) N) x δL δR) := by
  obtain ⟨C0, x0, hC0, hx0, hΦ⟩ := n77_q10_PhiProp_ex hP
  obtain ⟨y0, hy0, hψ⟩ := n77_q18_P386_psi0 hP
  refine ⟨min (min x0 (1 / 4)) y0, lt_min (lt_min hx0 (by norm_num)) hy0,
    fun x hx hxs hε δL δR δ hL1 hL2 hL3 hR1 hR2 hR3 h1 h2 h3 ↦ ?_⟩
  have hx1 : ‖x‖ ≤ x0 := hxs.trans ((min_le_left _ _).trans (min_le_left _ _))
  have hx4 : ‖x‖ ≤ 1 / 4 := hxs.trans ((min_le_left _ _).trans (min_le_right _ _))
  have hy : ‖x‖ ≤ y0 := hxs.trans (min_le_right _ _)
  obtain ⟨p1, p2, p3⟩ := hψ x hx hy hε δL δR δ hL1 hL2 hL3 hR1 hR2 hR3 h1 h2 h3
  have e1 : ∀ a : ℝ, n77_m9_Ht x a = n77_m9_H x (a + 1) := fun a ↦ funext (n77_m9_Ht_eq x a)
  refine ⟨fun a ↦ ⟨n77_q10_IV_hom hP hC0 hΦ hx hx1 hε hL1 hL2 hL3 hR1 hR2 hR3 h1 h2 h3 a, ?_⟩,
    p1, p2, fun N hcL hcR ↦ ⟨fun a ↦ n77_q17_P386_shift hP hC0 hΦ hx hx1 hx4 hε hL1 hL2 hL3 hR1 hR2
      hR3 a hcL hcR, (p3 N hcL hcR).1, (p3 N hcL hcR).2⟩⟩
  rw [e1]
  exact n77_q10_IV_hom hP hC0 hΦ hx hx1 hε hL1 hL2 hL3 hR1 hR2 hR3 h1 h2 h3 (a + 1)

end MockTheta.N77
