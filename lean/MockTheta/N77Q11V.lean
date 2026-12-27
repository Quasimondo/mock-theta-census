module

public import MockTheta.N77Q11Rot
public import MockTheta.N77Q10Gev
import Mathlib.Tactic

/-!
# v280 Lemma P386 (1)(a): the shift identity on V-shaped contours, and Gevrey bounds from a
remainder bound

* `n77_q11_ioi_le`, `n77_q11_half_rem`: the remainder `∫ H_a·D_N` over a half-ray with
  `|H_a| ≤ Ce^{−κ|s|}` and `[0, ω_j]` at distance `≥ d` from the poles;
* `n77_q11_gev_of_rem`: the Gevrey-1 bound of v276 Theorem 307 for `e^{t/8}∫_{Γ_γ} H_a` from a
  bound `E·e^{−(log 2 − L(d)c₁)N}` of `∫_{Γ_γ} H_a·D_N`, `N = ⌊c₁/|t|⌋`;
* `n77_q11_rem_V`: that bound on a V-shaped contour `Γ_{γ_L, γ_R}` with `E = 4C/κ`;
* `n77_q11_shiftV`, `n77_q11_P386_onea`: Lemma P386 (1)(a).
-/

@[expose] public section

open Complex Set Filter Topology MeasureTheory QSeries.Analytic
open scoped Real Nat

noncomputable section

namespace MockTheta.N77

open MockTheta.Z9 MockTheta.N43 MockTheta.N49 MockTheta.N62 MockTheta.N63 MockTheta.N69

/-- `|∫_{(0,∞)} g| ≤ A/b` when `|g(r)| ≤ Ae^{−br}`, `b > 0`. -/
lemma n77_q11_ioi_le {g : ℝ → ℂ} {A b : ℝ} (hb : 0 < b)
    (hg : ∀ r : ℝ, 0 < r → ‖g r‖ ≤ A * Real.exp (-(b * r))) :
    ‖∫ r in Ioi (0 : ℝ), g r‖ ≤ A / b := by
  have hint : IntegrableOn (fun r : ℝ ↦ A * Real.exp (-b * r)) (Ioi 0) :=
    (exp_neg_integrableOn_Ioi 0 hb).const_mul A
  have h := norm_integral_le_of_norm_le hint ((ae_restrict_iff' measurableSet_Ioi).2
    (Eventually.of_forall fun r hr ↦ by rw [neg_mul]; exact hg r hr))
  refine h.trans (le_of_eq ?_)
  rw [integral_const_mul, integral_exp_mul_Ioi (by linarith) 0]
  simp only [mul_zero, Real.exp_zero]
  field_simp

/-- **The remainder over a half-ray** `r ↦ re` (`|e| = 1`): if `|H_a(re)| ≤ Ce^{−κr}`, every
`[0, ω_j]` stays at distance `≥ d` from `iπ(2ℤ + 1)`, `N|t| ≤ c₁`, `L(d)c₁ ≤ κ/2`, then
`|∫₀^∞ H_a(re)D_N(itre)e dr| ≤ (2C/κ)e^{−(log 2 − L(d)c₁)N}`. -/
theorem n77_q11_half_rem {x : ℂ} (hx0 : x ≠ 0) {a C κ : ℝ} (hκ : 0 < κ) {e : ℂ}
    (he : ‖e‖ = 1) (hH : ∀ r : ℝ, 0 < r → ‖n77_m9_H x a (r * e)‖ ≤ C * Real.exp (-(κ * r)))
    {d : ℝ} (hd0 : 0 < d) (hd1 : d ≤ 1) {N : ℕ} {c₁ : ℝ} (hN : N * ‖n62_s_t x‖ ≤ c₁)
    (hLc : n77_m9_L d * c₁ ≤ κ / 2)
    (hseg : ∀ r : ℝ, 0 < r → ∀ j < N, ∀ s ∈ Icc (0 : ℝ) 1, ∀ m : ℤ, d ≤
      ‖(s : ℂ) * (I * n62_s_t x * (r * e) + n62_s_t x * ((j : ℂ) + 1 - 1 / 2)) -
        I * π * (2 * m + 1)‖) :
    ‖∫ r in Ioi (0 : ℝ), n77_m9_H x a (0 + r * e) *
        n43_D (n62_s_t x) (I * n62_s_t x * (0 + r * e)) N * e‖ ≤
      2 * C / κ * Real.exp (-((Real.log 2 - n77_m9_L d * c₁) * N)) := by
  have ht := n62_s_t_ne hx0
  have htn : 0 < ‖n62_s_t x‖ := norm_pos_iff.2 ht
  have hL := (n77_m9_L_pos hd0 hd1).le
  set ν := Real.log 2 - n77_m9_L d * c₁
  have h := n77_q11_ioi_le (A := C * Real.exp (-(ν * N))) (b := κ / 2) (half_pos hκ)
    (g := fun r : ℝ ↦ n77_m9_H x a (0 + r * e) *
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
  refine h.trans (le_of_eq ?_)
  field_simp

/-- **The Gevrey-1 bound from a remainder bound**: on a straight block with `π cos α ≥ 9/100`,
`|t| ≤ c₁/4` (`c₁ = n77_m9_c1 (1/20) κ`), if `|∫_{Γ_γ} H_a·D_N| ≤ E·e^{−(log 2 − L c₁)N}` for
`N = ⌊c₁/|t|⌋`, then `|e^{t/8}∫_{Γ_γ} H_a − Σ_{k<K} c_k(z)tᵏ| ≤ A·K!·(10|t|/c₁)ᴷ`. -/
theorem n77_q11_gev_of_rem {κ E : ℝ} (hκ : 0 < κ) (hE : 0 ≤ E) (a : ℝ) {x : ℂ} {δ : ℝ}
    (hx : x ∈ slitPlane) (hx4 : ‖x‖ ≤ 1 / 4) (hδ : 0 < δ) (hδ' : δ < π / 2 - |arg x / 2|)
    (hα : 9 / 100 ≤ π * Real.cos (arg x / 2 - δ)) (ht : ‖n62_s_t x‖ ≤ n77_m9_c1 (1 / 20) κ / 4)
    (hR : ‖∫ r : ℝ, n77_m9_H x a (r * n62_s_eg x δ) * n43_D (n62_s_t x)
        (I * n62_s_t x * (r * n62_s_eg x δ)) ⌊n77_m9_c1 (1 / 20) κ / ‖n62_s_t x‖⌋₊ *
          n62_s_eg x δ‖ ≤
      E * Real.exp (-((Real.log 2 - n77_m9_L (1 / 20) * n77_m9_c1 (1 / 20) κ) *
        ⌊n77_m9_c1 (1 / 20) κ / ‖n62_s_t x‖⌋₊))) (K : ℕ) :
    ‖(cexp (n62_s_t x / 8) * ∫ r : ℝ, n77_m9_H x a (r * n62_s_eg x δ) * n62_s_eg x δ) -
        ∑ k ∈ Finset.range K, n77_m9_c k (cexp (2 * π * I * a)) * n62_s_t x ^ k‖ ≤
      ((2 * E) * Real.exp 1 + 16 * (Real.exp (3 / 10) / 2)) * K ! *
        (10 / n77_m9_c1 (1 / 20) κ * ‖n62_s_t x‖) ^ K := by
  have hpi := Real.pi_pos
  obtain ⟨hc0, hc25, -, hν0, hν1⟩ := n77_m9_c1_props (d := 1 / 20) (by norm_num) (by norm_num) hκ
  set c₁ := n77_m9_c1 (1 / 20) κ
  have hxne : x ≠ 0 := slitPlane_ne_zero hx
  set N := ⌊c₁ / ‖n62_s_t x‖⌋₊
  have htn : ‖n62_s_t x‖ = 2 * π * ‖x‖ := n62_s_norm_t x
  have htp : 0 < ‖n62_s_t x‖ := by rw [htn]; have := norm_pos_iff.2 hxne; positivity
  have hN' : (N : ℝ) * ‖n62_s_t x‖ ≤ c₁ := by
    have := Nat.floor_le (a := c₁ / ‖n62_s_t x‖) (by positivity)
    rwa [le_div_iff₀ htp] at this
  have hcond : n69_a_cond x δ N := by
    unfold n69_a_cond
    have hcg : Real.cos (arg x / 2 + δ) ≤ 1 := Real.cos_le_one _
    have hcg0 : 0 ≤ Real.cos (arg x / 2 + δ) := Real.cos_nonneg_of_mem_Icc
      ⟨by linarith [neg_abs_le (arg x / 2)], by linarith [le_abs_self (arg x / 2)]⟩
    rcases le_or_gt ((N : ℝ) - 1 / 2) 0 with h0 | h0
    · have : ((N : ℝ) - 1 / 2) * ‖n62_s_t x‖ * Real.cos (arg x / 2 + δ) ≤ 0 :=
        mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonpos_of_nonneg h0 htp.le) hcg0
      nlinarith
    · have h1 : ((N : ℝ) - 1 / 2) * ‖n62_s_t x‖ * Real.cos (arg x / 2 + δ) ≤
          ((N : ℝ) - 1 / 2) * ‖n62_s_t x‖ :=
        mul_le_of_le_one_right (mul_nonneg h0.le htp.le) hcg
      nlinarith
  have hS := n77_m9_shiftW hx hx4 hδ hδ' hcond a
  have hz : ‖cexp (2 * π * I * a)‖ = 1 := by
    rw [Complex.norm_exp]; simp
  have hζ : ‖(cexp (2 * π * I * a))⁻¹ ^ N * cexp (n62_s_t x / 8)‖ ≤ 2 := by
    rw [norm_mul, norm_pow, norm_inv, hz, inv_one, one_pow, one_mul]
    refine (Complex.norm_exp_le_exp_norm _).trans ?_
    have h1 : ‖n62_s_t x / 8‖ ≤ 1 / 2 := by
      rw [norm_div, Complex.norm_ofNat]; linarith
    calc Real.exp ‖n62_s_t x / 8‖ ≤ Real.exp (1 / 2) := Real.exp_le_exp.2 h1
      _ ≤ 2 := by
        have := Real.exp_one_lt_d9
        have h2 : Real.exp (1 / 2) ^ 2 = Real.exp 1 := by
          rw [← Real.exp_nat_mul]; norm_num
        nlinarith [Real.exp_pos (1 / 2)]
  have hF : ‖(cexp (n62_s_t x / 8) * ∫ r : ℝ, n77_m9_H x a (r * n62_s_eg x δ) * n62_s_eg x δ) -
      ∑ n ∈ Finset.range N, -(cexp (2 * π * I * a))⁻¹ ^ (n + 1) * n43_tau n (n62_s_t x)‖ ≤
      (2 * E) * Real.exp (-((Real.log 2 - n77_m9_L (1 / 20) * c₁) * N)) := by
    rw [hS, add_sub_cancel_left, norm_mul]
    calc _ ≤ 2 * (E * Real.exp (-((Real.log 2 - n77_m9_L (1 / 20) * c₁) * N))) :=
          mul_le_mul hζ hR (norm_nonneg _) (by norm_num)
      _ = _ := by ring
  exact n77_m9_fact_w hz hc0 hc25 hν0 hν1 (by positivity) (n62_s_t_ne hxne) ht hF K

/-- **The remainder on a V-shaped contour**: with `|H_a| ≤ Ce^{−κ|s|}` on the left half of
`Γ_{γ_L}` and the right half of `Γ_{γ_R}`, `N|t| ≤ c₁`, `d ≤ π cos α_max − c₁`,
`L(d)c₁ ≤ κ/2`: `|∫_{Γ_γ} H_a·D_N| ≤ (4C/κ)e^{−(log 2 − L(d)c₁)N}`. -/
theorem n77_q11_rem_V {αm γm εm C0 x0 : ℝ} (hP : n77_q10_Par αm γm εm) (hC0 : 0 < C0)
    (hΦ : n77_q10_PhiProp αm γm εm C0 x0) {x : ℂ} (hx0 : x ≠ 0) (hxs : ‖x‖ ≤ x0)
    (hε : |arg x| ≤ εm) {δL δR δ : ℝ} (hL1 : 0 < δL) (hL2 : |arg x / 2 - δL| ≤ αm)
    (hL3 : |arg x / 2 + δL| ≤ γm) (hR1 : 0 < δR) (hR2 : |arg x / 2 - δR| ≤ αm)
    (hR3 : |arg x / 2 + δR| ≤ γm) (h1 : 0 < δ) (h2 : |arg x / 2 - δ| ≤ αm)
    (h3 : |arg x / 2 + δ| ≤ γm) (a : ℝ) {C κ : ℝ} (hκ : 0 < κ)
    (hHL : ∀ r : ℝ, r ≤ 0 → ‖n77_m9_H x a (r * n62_s_eg x δL)‖ ≤ C * Real.exp (-(κ * |r|)))
    (hHR : ∀ r : ℝ, 0 < r → ‖n77_m9_H x a (r * n62_s_eg x δR)‖ ≤ C * Real.exp (-(κ * |r|)))
    {d : ℝ} (hd0 : 0 < d) (hd1 : d ≤ 1) {N : ℕ} {c₁ : ℝ}
    (hN : N * ‖n62_s_t x‖ ≤ c₁) (hdc : d ≤ π * Real.cos αm - c₁)
    (hLc : n77_m9_L d * c₁ ≤ κ / 2) :
    ‖∫ r : ℝ, n77_m9_H x a (r * n62_s_eg x δ) *
        n43_D (n62_s_t x) (I * n62_s_t x * (r * n62_s_eg x δ)) N * n62_s_eg x δ‖ ≤
      4 * C / κ * Real.exp (-((Real.log 2 - n77_m9_L d * c₁) * N)) := by
  rw [← n77_q11_IV_hom_D hP hC0 hΦ hx0 hxs hε hL1 hL2 hL3 hR1 hR2 hR3 h1 h2 h3 a hd0 hd1 hN hdc,
    n77_q10_IV]
  have hneg : ‖-n62_s_eg x δL‖ = 1 := by rw [norm_neg, n77_m9_norm_eg]
  have hR := n77_q11_half_rem hx0 (a := a) hκ (n77_m9_norm_eg x δR)
    (fun r hr ↦ by have := hHR r hr; rwa [abs_of_pos hr] at this) hd0 hd1 hN hLc
    (fun r _ j hj s hs m ↦ hdc.trans (n77_q10_seg_dist hP.2.1 hR2 hN r hj hs m))
  have hL := n77_q11_half_rem hx0 (a := a) hκ hneg
    (fun r hr ↦ by
      have := hHL (-r) (by linarith)
      rw [abs_neg, abs_of_pos hr] at this
      rwa [show ((r : ℂ) * -n62_s_eg x δL) = ((-r : ℝ) : ℂ) * n62_s_eg x δL by push_cast; ring])
    hd0 hd1 hN hLc
    (fun r _ j hj s hs m ↦ by
      rw [show ((r : ℂ) * -n62_s_eg x δL) = ((-r : ℝ) : ℂ) * n62_s_eg x δL by push_cast; ring]
      exact hdc.trans (n77_q10_seg_dist hP.2.1 hL2 hN (-r) hj hs m))
  simp only [zero_add] at hR hL
  refine (norm_sub_le _ _).trans ?_
  have : 4 * C / κ = 2 * C / κ + 2 * C / κ := by ring
  rw [this, add_mul]
  exact add_le_add hR hL

/-- **The shift identity on V-shaped contours** (Lemma P386 (1)(a)) for `N|t| ≤ c₁`,
`0 < d ≤ π cos α_max − c₁`. -/
theorem n77_q11_shiftV {αm γm εm C0 x0 : ℝ} (hP : n77_q10_Par αm γm εm) (hC0 : 0 < C0)
    (hΦ : n77_q10_PhiProp αm γm εm C0 x0) {x : ℂ} (hx0 : x ≠ 0) (hxs : ‖x‖ ≤ x0)
    (hx4 : ‖x‖ ≤ 1 / 4) (hε : |arg x| ≤ εm) {δL δR : ℝ} (hL1 : 0 < δL)
    (hL2 : |arg x / 2 - δL| ≤ αm) (hL3 : |arg x / 2 + δL| ≤ γm) (hR1 : 0 < δR)
    (hR2 : |arg x / 2 - δR| ≤ αm) (hR3 : |arg x / 2 + δR| ≤ γm) (a : ℝ) {d : ℝ} (hd0 : 0 < d)
    (hd1 : d ≤ 1) {N : ℕ} {c₁ : ℝ} (hN : N * ‖n62_s_t x‖ ≤ c₁)
    (hdc : d ≤ π * Real.cos αm - c₁) :
    cexp (n62_s_t x / 8) * n77_q10_IV (n77_m9_H x a) x δL δR =
      ∑ n ∈ Finset.range N, -(cexp (2 * π * I * a))⁻¹ ^ (n + 1) * n43_tau n (n62_s_t x) +
        (cexp (2 * π * I * a))⁻¹ ^ N * cexp (n62_s_t x / 8) *
          n77_q10_IV (fun s ↦ n77_m9_H x a s * n43_D (n62_s_t x) (I * n62_s_t x * s) N)
            x δL δR := by
  have hpi := Real.pi_pos
  obtain ⟨hαp, hαm, hγp, hγm, -, hεm⟩ := id hP
  have hslit : x ∈ slitPlane := Complex.mem_slitPlane_iff_arg.2
    ⟨fun h ↦ by rw [h, abs_of_pos hpi] at hε; linarith, hx0⟩
  have hδ' : δR < π / 2 - |arg x / 2| := by
    have a1 := abs_le.1 hR2; have a2 := abs_le.1 hR3
    rcases abs_cases (arg x / 2) with ⟨h, -⟩ | ⟨h, -⟩ <;> rw [h] <;> linarith
  have htn : 0 < ‖n62_s_t x‖ := norm_pos_iff.2 (n62_s_t_ne hx0)
  have hcond : n69_a_cond x δR N := by
    unfold n69_a_cond
    have hcg : Real.cos (arg x / 2 + δR) ≤ 1 := Real.cos_le_one _
    have hcg0 : 0 < Real.cos (arg x / 2 + δR) :=
      Real.cos_pos_of_mem_Ioo ⟨by linarith [(abs_le.1 hR3).1], by linarith [(abs_le.1 hR3).2]⟩
    have hca : Real.cos αm ≤ Real.cos (arg x / 2 - δR) := by
      rw [← Real.cos_abs (arg x / 2 - δR)]
      exact Real.cos_le_cos_of_nonneg_of_le_pi (abs_nonneg _) (by linarith) hR2
    rcases le_or_gt ((N : ℝ) - 1 / 2) 0 with h0 | h0
    · have : ((N : ℝ) - 1 / 2) * ‖n62_s_t x‖ * Real.cos (arg x / 2 + δR) ≤ 0 :=
        mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonpos_of_nonneg h0 htn.le) hcg0.le
      nlinarith
    · have h1 : ((N : ℝ) - 1 / 2) * ‖n62_s_t x‖ * Real.cos (arg x / 2 + δR) ≤
          ((N : ℝ) - 1 / 2) * ‖n62_s_t x‖ :=
        mul_le_of_le_one_right (mul_nonneg h0.le htn.le) hcg
      nlinarith
  have hS := n77_m9_shiftW hslit hx4 hR1 hδ' hcond a
  rw [n77_q10_IV_hom hP hC0 hΦ hx0 hxs hε hL1 hL2 hL3 hR1 hR2 hR3 hR1 hR2 hR3 a,
    n77_q11_IV_hom_D hP hC0 hΦ hx0 hxs hε hL1 hL2 hL3 hR1 hR2 hR3 hR1 hR2 hR3 a hd0 hd1 hN hdc]
  exact hS

end MockTheta.N77
