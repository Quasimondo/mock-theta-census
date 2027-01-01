module

public import MockTheta.N77Q16Gev
import Mathlib.Tactic

/-!
# The remainder `∫ H_c·E·D_N` on V-shaped contours (`ψ₀*`, `E(s) = e^{its}`)

Copies of `n77_q11_half_rem`, `n77_q11_IV_hom_D`, `n77_q11_rem_V`, `n77_q13_sec_V` for the
integrand `H_c·E`: on a ray, `|E(re)| ≤ e^{|t||r|}`, so `|H_c| ≤ Ce^{−κ|r|}` gives
`|H_c·E| ≤ Ce^{−(κ/2)|r|}` for `|t| ≤ κ/2`; the homotopies use `n77_q11_rotate_any_mul` with
`G = E·D_N`.

* `n77_q16_half_rem`: the half-ray remainder for any integrand `h` with `|h(re)| ≤ Ce^{−κr}`;
* `n77_q16_IV_hom`: `∫_{Γ_γ} H_c·E·D_N` equals the integral over a V-shaped contour;
* `n77_q16_rem_V`, `n77_q16_sec_V`: the remainder bound from a left and a right straight
  half-block (`n77_q16_SR c (κ/2)`).
-/

@[expose] public section

open Complex Set Filter Topology MeasureTheory QSeries.Analytic
open scoped Real

noncomputable section

namespace MockTheta.N77

open MockTheta.Z9 MockTheta.N29 MockTheta.N43 MockTheta.N49 MockTheta.N62 MockTheta.N63
  MockTheta.N69

/-- `|e^{it·re}| ≤ e^{|t||r|}` for `|e| = 1`. -/
lemma n77_q16_E_ray (x : ℂ) {e : ℂ} (he : ‖e‖ = 1) (r : ℝ) :
    ‖cexp (I * n62_s_t x * (r * e))‖ ≤ Real.exp (‖n62_s_t x‖ * |r|) := by
  refine (Complex.norm_exp_le_exp_norm _).trans (le_of_eq ?_)
  rw [norm_mul, norm_mul, norm_mul, norm_I, one_mul, he, mul_one, norm_real, Real.norm_eq_abs]

/-- `|H(re)| ≤ Ce^{−κ|r|}`, `|t| ≤ κ/2` give `|H(re)E(re)| ≤ Ce^{−(κ/2)|r|}`. -/
lemma n77_q16_HE {x : ℂ} {h : ℂ → ℂ} {e : ℂ} (he : ‖e‖ = 1) {C κ r : ℝ}
    (hH : ‖h (r * e)‖ ≤ C * Real.exp (-(κ * |r|))) (ht : ‖n62_s_t x‖ ≤ κ / 2) :
    ‖h (r * e) * cexp (I * n62_s_t x * (r * e))‖ ≤ C * Real.exp (-(κ / 2 * |r|)) := by
  have hC : 0 ≤ C := by
    have := (norm_nonneg _).trans hH
    exact nonneg_of_mul_nonneg_left this (Real.exp_pos _)
  rw [norm_mul]
  calc _ ≤ C * Real.exp (-(κ * |r|)) * Real.exp (‖n62_s_t x‖ * |r|) :=
        mul_le_mul hH (n77_q16_E_ray x he r) (norm_nonneg _) (by positivity)
    _ = C * Real.exp (-(κ * |r|) + ‖n62_s_t x‖ * |r|) := by rw [mul_assoc, ← Real.exp_add]
    _ ≤ _ := by
        gcongr
        nlinarith [abs_nonneg r]

/-- **The remainder over a half-ray** for any integrand `h` with `|h(re)| ≤ Ce^{−κr}`. -/
theorem n77_q16_half_rem {x : ℂ} (hx0 : x ≠ 0) {h : ℂ → ℂ} {C κ : ℝ} (hκ : 0 < κ) {e : ℂ}
    (he : ‖e‖ = 1) (hH : ∀ r : ℝ, 0 < r → ‖h (r * e)‖ ≤ C * Real.exp (-(κ * r)))
    {d : ℝ} (hd0 : 0 < d) (hd1 : d ≤ 1) {N : ℕ} {c₁ : ℝ} (hN : N * ‖n62_s_t x‖ ≤ c₁)
    (hLc : n77_m9_L d * c₁ ≤ κ / 2)
    (hseg : ∀ r : ℝ, 0 < r → ∀ j < N, ∀ s ∈ Icc (0 : ℝ) 1, ∀ m : ℤ, d ≤
      ‖(s : ℂ) * (I * n62_s_t x * (r * e) + n62_s_t x * ((j : ℂ) + 1 - 1 / 2)) -
        I * π * (2 * m + 1)‖) :
    ‖∫ r in Ioi (0 : ℝ), h (0 + r * e) *
        n43_D (n62_s_t x) (I * n62_s_t x * (0 + r * e)) N * e‖ ≤
      2 * C / κ * Real.exp (-((Real.log 2 - n77_m9_L d * c₁) * N)) := by
  have ht := n62_s_t_ne hx0
  have htn : 0 < ‖n62_s_t x‖ := norm_pos_iff.2 ht
  have hL := (n77_m9_L_pos hd0 hd1).le
  set ν := Real.log 2 - n77_m9_L d * c₁
  have hh := n77_q11_ioi_le (A := C * Real.exp (-(ν * N))) (b := κ / 2) (half_pos hκ)
    (g := fun r : ℝ ↦ h (0 + r * e) *
      n43_D (n62_s_t x) (I * n62_s_t x * (0 + r * e)) N * e) fun r hr ↦ by
    simp only [zero_add]
    rw [norm_mul, norm_mul, he, mul_one]
    have hD := n77_q11_D_le hd0 hd1 ht hN (hseg r hr)
    have hw : ‖I * n62_s_t x * ((r : ℂ) * e)‖ / ‖n62_s_t x‖ = r := by
      rw [norm_mul, norm_mul, norm_I, one_mul, norm_mul, he, mul_one, norm_real,
        Real.norm_of_nonneg hr.le]
      field_simp
    rw [hw] at hD
    have hC : 0 ≤ C := by
      have := (norm_nonneg _).trans (hH r hr)
      exact nonneg_of_mul_nonneg_left this (Real.exp_pos _)
    calc _ ≤ C * Real.exp (-(κ * r)) * Real.exp (-(ν * N) + n77_m9_L d * c₁ * r) :=
          mul_le_mul (hH r hr) hD (norm_nonneg _) (by positivity)
      _ = C * Real.exp (-(ν * N)) * Real.exp (-(κ * r) + n77_m9_L d * c₁ * r) := by
          rw [mul_assoc C, mul_assoc C, ← Real.exp_add, ← Real.exp_add]; ring_nf
      _ ≤ C * Real.exp (-(ν * N)) * Real.exp (-(κ / 2 * r)) := by
          gcongr
          nlinarith
  refine hh.trans (le_of_eq ?_)
  field_simp

/-- `G = E·D_N` on an admissible ray: holomorphic, `|G| ≤ e^{−νN}e^{(L(d)c₁ + |t|)|r|}`. -/
lemma n77_q16_EDN_ray {αm : ℝ} (hαm : αm < π / 2) {x : ℂ} (hx0 : x ≠ 0) {d : ℝ} (hd0 : 0 < d)
    (hd1 : d ≤ 1) {N : ℕ} {c₁ : ℝ} (hN : N * ‖n62_s_t x‖ ≤ c₁)
    (hdc : d ≤ π * Real.cos αm - c₁) {δ : ℝ} (hα : |arg x / 2 - δ| ≤ αm) (r : ℝ) :
    DifferentiableAt ℂ (fun s ↦ cexp (I * n62_s_t x * s) * n43_D (n62_s_t x) (I * n62_s_t x * s) N)
        ((r : ℂ) * n62_s_eg x δ) ∧
      ‖cexp (I * n62_s_t x * ((r : ℂ) * n62_s_eg x δ)) *
        n43_D (n62_s_t x) (I * n62_s_t x * ((r : ℂ) * n62_s_eg x δ)) N‖ ≤
        Real.exp (-((Real.log 2 - n77_m9_L d * c₁) * N)) *
          Real.exp ((n77_m9_L d * c₁ + ‖n62_s_t x‖) * |r|) := by
  obtain ⟨hD, hb⟩ := n77_q11_DN_ray hαm hx0 hd0 hd1 hN hdc hα r
  refine ⟨(DifferentiableAt.cexp (by fun_prop)).mul hD, ?_⟩
  rw [norm_mul]
  calc _ ≤ Real.exp (‖n62_s_t x‖ * |r|) * (Real.exp (-((Real.log 2 - n77_m9_L d * c₁) * N)) *
        Real.exp (n77_m9_L d * c₁ * |r|)) :=
        mul_le_mul (n77_q16_E_ray x (n77_m9_norm_eg x δ) r) hb (norm_nonneg _) (by positivity)
    _ = _ := by rw [mul_left_comm, ← Real.exp_add]; ring_nf

/-- **`∫_{Γ_γ} H_c·E·D_N = ∫_{Γ_{γ_L, γ_R}} H_c·E·D_N`**. -/
theorem n77_q16_IV_hom {αm γm εm C0 x0 : ℝ} (hP : n77_q10_Par αm γm εm) (hC0 : 0 < C0)
    (hΦ : n77_q10_PhiProp αm γm εm C0 x0) {x : ℂ} (hx0 : x ≠ 0) (hxs : ‖x‖ ≤ x0)
    (hε : |arg x| ≤ εm) {δL δR δ : ℝ} (hL1 : 0 < δL) (hL2 : |arg x / 2 - δL| ≤ αm)
    (hL3 : |arg x / 2 + δL| ≤ γm) (hR1 : 0 < δR) (hR2 : |arg x / 2 - δR| ≤ αm)
    (hR3 : |arg x / 2 + δR| ≤ γm) (h1 : 0 < δ) (h2 : |arg x / 2 - δ| ≤ αm)
    (h3 : |arg x / 2 + δ| ≤ γm) (a : ℝ) {d : ℝ} (hd0 : 0 < d) (hd1 : d ≤ 1) {N : ℕ} {c₁ : ℝ}
    (hN : N * ‖n62_s_t x‖ ≤ c₁) (hdc : d ≤ π * Real.cos αm - c₁) :
    n77_q10_IV (fun s ↦ n77_m9_H x a s * (cexp (I * n62_s_t x * s) *
      n43_D (n62_s_t x) (I * n62_s_t x * s) N)) x δL δR =
      ∫ r : ℝ, n77_m9_H x a (r * n62_s_eg x δ) * cexp (I * n62_s_t x * (r * n62_s_eg x δ)) *
        n43_D (n62_s_t x) (I * n62_s_t x * (r * n62_s_eg x δ)) N * n62_s_eg x δ := by
  set G : ℂ → ℂ := fun s ↦ cexp (I * n62_s_t x * s) * n43_D (n62_s_t x) (I * n62_s_t x * s) N
  have hG : ∀ δ' : ℝ, 0 < δ' → |arg x / 2 - δ'| ≤ αm → |arg x / 2 + δ'| ≤ γm → ∀ r : ℝ,
      DifferentiableAt ℂ G ((r : ℂ) * n62_s_eg x δ') ∧ ‖G ((r : ℂ) * n62_s_eg x δ')‖ ≤
        Real.exp (-((Real.log 2 - n77_m9_L d * c₁) * N)) *
          Real.exp ((n77_m9_L d * c₁ + ‖n62_s_t x‖) * |r|) := fun δ' _ hα _ r ↦
    n77_q16_EDN_ray hP.2.1 hx0 hd0 hd1 hN hdc hα r
  obtain ⟨-, eR⟩ := n77_q11_rotate_any_mul hP hC0 hΦ hx0 hxs hε hR1 h1 hR2 h2 hR3 h3 a hG 1
    (Or.inl rfl)
  obtain ⟨-, eL⟩ := n77_q11_rotate_any_mul hP hC0 hΦ hx0 hxs hε hL1 h1 hL2 h2 hL3 h3 a hG (-1)
    (Or.inr rfl)
  obtain ⟨i1, -⟩ := n77_q11_rotate_any_mul hP hC0 hΦ hx0 hxs hε h1 h1 h2 h2 h3 h3 a hG 1
    (Or.inl rfl)
  obtain ⟨i2, -⟩ := n77_q11_rotate_any_mul hP hC0 hΦ hx0 hxs hε h1 h1 h2 h2 h3 h3 a hG (-1)
    (Or.inr rfl)
  simp only [ofReal_one, one_mul, ofReal_neg, neg_mul] at eR eL i1 i2
  have Lδ := n63_e_line_integrable (f := fun s ↦ n77_m9_H x a s * G s) i1 i2
  have sδ := integral_line_eq_rays (f := fun s ↦ n77_m9_H x a s * G s) (g := 0) Lδ
  simp only [zero_add] at sδ eR eL
  rw [n77_q10_IV]
  have e : ∀ r : ℝ, n77_m9_H x a (r * n62_s_eg x δ) * cexp (I * n62_s_t x * (r * n62_s_eg x δ)) *
      n43_D (n62_s_t x) (I * n62_s_t x * (r * n62_s_eg x δ)) N * n62_s_eg x δ =
      n77_m9_H x a (r * n62_s_eg x δ) * G (r * n62_s_eg x δ) * n62_s_eg x δ := fun r ↦ by
    simp only [G]; ring
  simp_rw [e]
  simp only [G] at sδ eR eL ⊢
  rw [sδ, eR, eL]

/-- **The remainder of `H_c·E` on a V-shaped contour**: with `|H_c| ≤ Ce^{−κ|s|}` on the left half
of `Γ_{γ_L}` and the right half of `Γ_{γ_R}`, `|t| ≤ κ/2`, `N|t| ≤ c₁`, `L(d)c₁ ≤ κ/4`:
`|∫_{Γ_γ} H_c·E·D_N| ≤ (8C/κ)e^{−(log 2 − L(d)c₁)N}`. -/
theorem n77_q16_rem_V {αm γm εm C0 x0 : ℝ} (hP : n77_q10_Par αm γm εm) (hC0 : 0 < C0)
    (hΦ : n77_q10_PhiProp αm γm εm C0 x0) {x : ℂ} (hx0 : x ≠ 0) (hxs : ‖x‖ ≤ x0)
    (hε : |arg x| ≤ εm) {δL δR δ : ℝ} (hL1 : 0 < δL) (hL2 : |arg x / 2 - δL| ≤ αm)
    (hL3 : |arg x / 2 + δL| ≤ γm) (hR1 : 0 < δR) (hR2 : |arg x / 2 - δR| ≤ αm)
    (hR3 : |arg x / 2 + δR| ≤ γm) (h1 : 0 < δ) (h2 : |arg x / 2 - δ| ≤ αm)
    (h3 : |arg x / 2 + δ| ≤ γm) (a : ℝ) {C κ : ℝ} (hκ : 0 < κ) (ht : ‖n62_s_t x‖ ≤ κ / 2)
    (hHL : ∀ r : ℝ, r ≤ 0 → ‖n77_m9_H x a (r * n62_s_eg x δL)‖ ≤ C * Real.exp (-(κ * |r|)))
    (hHR : ∀ r : ℝ, 0 < r → ‖n77_m9_H x a (r * n62_s_eg x δR)‖ ≤ C * Real.exp (-(κ * |r|)))
    {d : ℝ} (hd0 : 0 < d) (hd1 : d ≤ 1) {N : ℕ} {c₁ : ℝ}
    (hN : N * ‖n62_s_t x‖ ≤ c₁) (hdc : d ≤ π * Real.cos αm - c₁)
    (hLc : n77_m9_L d * c₁ ≤ κ / 2 / 2) :
    ‖∫ r : ℝ, n77_m9_H x a (r * n62_s_eg x δ) * cexp (I * n62_s_t x * (r * n62_s_eg x δ)) *
        n43_D (n62_s_t x) (I * n62_s_t x * (r * n62_s_eg x δ)) N * n62_s_eg x δ‖ ≤
      4 * C / (κ / 2) * Real.exp (-((Real.log 2 - n77_m9_L d * c₁) * N)) := by
  rw [← n77_q16_IV_hom hP hC0 hΦ hx0 hxs hε hL1 hL2 hL3 hR1 hR2 hR3 h1 h2 h3 a hd0 hd1 hN hdc,
    n77_q10_IV]
  have hneg : ‖-n62_s_eg x δL‖ = 1 := by rw [norm_neg, n77_m9_norm_eg]
  have hκ2 : 0 < κ / 2 := half_pos hκ
  have hR := n77_q16_half_rem hx0 (h := fun s ↦ n77_m9_H x a s * cexp (I * n62_s_t x * s))
    hκ2 (n77_m9_norm_eg x δR)
    (fun r hr ↦ by
      have := n77_q16_HE (n77_m9_norm_eg x δR) (hHR r hr) ht
      rwa [abs_of_pos hr] at this) hd0 hd1 hN hLc
    (fun r _ j hj s hs m ↦ hdc.trans (n77_q10_seg_dist hP.2.1 hR2 hN r hj hs m))
  have hL := n77_q16_half_rem hx0 (h := fun s ↦ n77_m9_H x a s * cexp (I * n62_s_t x * s))
    hκ2 hneg
    (fun r hr ↦ by
      have h0 : ((r : ℂ) * -n62_s_eg x δL) = ((-r : ℝ) : ℂ) * n62_s_eg x δL := by push_cast; ring
      have := n77_q16_HE (n77_m9_norm_eg x δL) (hHL (-r) (by linarith)) ht
      rw [abs_neg, abs_of_pos hr] at this
      rwa [h0])
    hd0 hd1 hN hLc
    (fun r _ j hj s hs m ↦ by
      rw [show ((r : ℂ) * -n62_s_eg x δL) = ((-r : ℝ) : ℂ) * n62_s_eg x δL by push_cast; ring]
      exact hdc.trans (n77_q10_seg_dist hP.2.1 hL2 hN (-r) hj hs m))
  simp only [zero_add] at hR hL
  have e : ∀ v : ℂ, n77_m9_H x a v * (cexp (I * n62_s_t x * v) *
      n43_D (n62_s_t x) (I * n62_s_t x * v) N) =
      n77_m9_H x a v * cexp (I * n62_s_t x * v) * n43_D (n62_s_t x) (I * n62_s_t x * v) N :=
    fun v ↦ by ring
  simp_rw [e]
  refine (norm_sub_le _ _).trans ?_
  have : 4 * C / (κ / 2) = 2 * C / (κ / 2) + 2 * C / (κ / 2) := by ring
  rw [this, add_mul]
  exact add_le_add hR hL

/-- **The remainder bound for `H_c·E` from a left and a right straight half-block** on
`[e₀°, e₁°]` (`κ` the decay of the certified blocks, `κ/2` that of `H_c·E`). -/
theorem n77_q16_sec_V {c κ : ℝ} (hκ : 0 < κ)
    {γL e0L e1L c0L γR e0R e1R c0R : ℝ} (hL : n77_q9_LRay γL e0L e1L c0L κ)
    (hR : n77_q9_RRay γR e0R e1R c0R κ) {e0 e1 : ℝ} (hSc : c0L ≤ c ∧ c0R ≤ 1 - c)
    (he0L : e0L ≤ e0) (he1L : e1 ≤ e1L) (he0R : e0R ≤ e0) (he1R : e1 ≤ e1R)
    (he0 : -170 ≤ e0) (he1 : e1 ≤ 170)
    (hL1 : e1 < 2 * γL) (hL2 : -88 ≤ e0 - γL) (hL3 : e1 - γL ≤ 88) (hL4 : -88 ≤ γL)
    (hL5 : γL ≤ 88)
    (hR1 : e1 < 2 * γR) (hR2 : -88 ≤ e0 - γR) (hR3 : e1 - γR ≤ 88) (hR4 : -88 ≤ γR)
    (hR5 : γR ≤ 88) :
    n77_q16_SR c (κ / 2) (e0 * π / 180) (e1 * π / 180) := by
  have hpi := Real.pi_pos
  have hκ2 : 0 < κ / 2 := half_pos hκ
  obtain ⟨C0, x0, hC0, hx0, hΦ⟩ := n77_q10_Phi_ex
  obtain ⟨hc0, hc25, hLc, -, -⟩ := n77_m9_c1_props (d := 1 / 20) (by norm_num) (by norm_num) hκ2
  set C := C0 * n77_m9_cK n77_q10_A
  have hK0 : 0 < n77_m9_cK n77_q10_A := n77_m9_cK_pos (Real.cos_pos_of_mem_Ioo
    ⟨by linarith [n77_q10_par.1], n77_q10_A_lt⟩)
  have hA : n77_q10_A = 88 * π / 180 := by unfold n77_q10_A n77_q10_hd; push_cast; ring
  have hE : n77_q10_E = 170 * π / 180 := by unfold n77_q10_E n77_q10_hd; push_cast; ring
  refine ⟨4 * C / (κ / 2), min (min (n77_m9_c1 (1 / 20) (κ / 2) / 4)
      (min (2 * π * x0) (2 * π / 640))) (κ / 2),
    by positivity, lt_min (lt_min (by positivity) (lt_min (by positivity) (by positivity))) hκ2,
    fun x hx ht h1 h2 δ hδ hδ1 hδ2 ↦ ?_⟩
  obtain ⟨hxs, -, hN, -⟩ := n77_q13_small hκ2 hx (ht.trans (min_le_left _ _))
  have htk : ‖n62_s_t x‖ ≤ κ / 2 := ht.trans (min_le_right _ _)
  obtain ⟨hcL, hcR⟩ := hSc
  have mono : ∀ u v : ℝ, u ≤ v → u * π / 180 ≤ v * π / 180 := fun u v h ↦
    div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right h hpi.le) (by norm_num)
  have smono : ∀ u v : ℝ, u < v → u * π / 180 < v * π / 180 := fun u v h ↦
    div_lt_div_of_pos_right (mul_lt_mul_of_pos_right h hpi) (by norm_num)
  have hε : |arg x| ≤ n77_q10_E := by
    have := mono _ _ he0; have := mono _ _ he1
    rw [hE]; exact abs_le.2 ⟨by linarith, by linarith⟩
  have aux : ∀ γ : ℝ, e1 < 2 * γ → -88 ≤ e0 - γ → e1 - γ ≤ 88 → -88 ≤ γ → γ ≤ 88 →
      0 < γ * π / 180 - arg x / 2 ∧ |arg x / 2 - (γ * π / 180 - arg x / 2)| ≤ n77_q10_A ∧
        |arg x / 2 + (γ * π / 180 - arg x / 2)| ≤ n77_q10_A ∧
        |arg x - γ * π / 180| ≤ n77_q10_A ∧ |γ * π / 180| ≤ n77_q10_A := by
    intro γ g1 g2 g3 g4 g5
    have := smono _ _ g1; have := mono _ _ g2; have := mono _ _ g3; have := mono _ _ g4
    have := mono _ _ g5
    have k1 : |arg x - γ * π / 180| ≤ n77_q10_A := by
      rw [hA]; exact abs_le.2 ⟨by linarith, by linarith⟩
    have k2 : |γ * π / 180| ≤ n77_q10_A := by
      rw [hA]; exact abs_le.2 ⟨by linarith, by linarith⟩
    refine ⟨by linarith, ?_, ?_, k1, k2⟩
    · rwa [show arg x / 2 - (γ * π / 180 - arg x / 2) = arg x - γ * π / 180 by ring]
    · rwa [show arg x / 2 + (γ * π / 180 - arg x / 2) = γ * π / 180 by ring]
  obtain ⟨l1, l2, l3, l4, l5⟩ := aux γL hL1 hL2 hL3 hL4 hL5
  obtain ⟨r1, r2, r3, r4, r5⟩ := aux γR hR1 hR2 hR3 hR4 hR5
  have m1 := mono _ _ he0L; have m2 := mono _ _ he1L; have m3 := mono _ _ he0R
  have m4 := mono _ _ he1R
  have hdc : (1 / 20 : ℝ) ≤ π * Real.cos n77_q10_A - n77_m9_c1 (1 / 20) (κ / 2) := by
    have := n77_q10_cos88; linarith
  exact n77_q16_rem_V n77_q10_par hC0 hΦ hx hxs hε l1 l2 l3 r1 r2 r3 hδ hδ1 hδ2 c hκ htk
    (C := C)
    (fun r hr ↦ n77_q13_HL hC0 hΦ hL hcL hx hxs (by linarith) (by linarith) hε l1 l4 l5 hr)
    (fun r hr ↦ n77_q13_HR hC0 hΦ hR hcR hx hxs (by linarith) (by linarith) hε r1 r4 r5 hr)
    (d := 1 / 20) (by norm_num) (by norm_num) hN hdc hLc

end MockTheta.N77
