module

public import MockTheta.N60ACorC
public import MockTheta.N16P306
public import QSeries.Modular.MordellPeriod
public import Mathlib.MeasureTheory.SpecificCodomains.Pi
import Mathlib.Tactic

/-!
# Corollary C (v51): the Mordell pair of v24 is a period integral

Notation: `𝐋(α) = (L(2/5, α), L(1/5, α))ᵀ` with `L(r, α) = N16.n16_L r α` (the Mordell integrals
of Theorem 17 of v24), `𝒮 = N26.n26_p4_S`, `g^{AB} = N26.n26_p4_gAB`,
`ϑ_c = QSeries.Modular.mordellTheta c`.

* `n65b_S_mulVec_S`: `𝒮² = 1`;
* `n65b_SgAB`: `𝒮·g^{AB}(z) = (4/√15)·(ϑ_{1/15} + ϑ_{−4/15}, ϑ_{−2/15} + ϑ_{−7/15})ᵀ(z/30)` for
  `Im z > 0` (the vector `𝐯(z) = (√15/2)𝒮g^{AB}(z)` of §2 in terms of `ϑ_c`, from (FB) in the
  form `N60.n60a_corC_v`);
* `n65b_L_formula`: **the integral formula of Corollary C**, for `Re α > 0`,
  `𝐋(α) = (π e^{−πi/4}/(6√2 α))·𝒮·∫₀^{i∞} g^{AB}(z)(z + 20πi/α)^{−1/2} dz`, from
  `QSeries.Modular.mordellInt_eq_period` (formula (2.1), through Lemma P2) and the substitution
  `z ↦ 30z`;
* `n65b_corollaryC`: the whole Corollary C (the finite identities `N60.n60_corollaryC` and the
  integral formula).
-/

@[expose] public section

open Complex Set MeasureTheory QSeries.Modular
open scoped Real

noncomputable section

namespace MockTheta.N65

open MockTheta.N26 MockTheta.N60 MockTheta.N16

/-! ## `𝒮² = 1` -/

theorem n65b_sin_sq : Real.sin (π / 5) ^ 2 + Real.sin (2 * π / 5) ^ 2 = 5 / 4 := by
  have h5 := Real.sq_sqrt (show (0 : ℝ) ≤ 5 by norm_num)
  have s1 : Real.sin (π / 5) ^ 2 = 1 - Real.cos (π / 5) ^ 2 := by
    rw [← Real.sin_sq_add_cos_sq (π / 5)]; ring
  have s2 : Real.sin (2 * π / 5) = 2 * Real.sin (π / 5) * Real.cos (π / 5) := by
    rw [show 2 * π / 5 = 2 * (π / 5) by ring, Real.sin_two_mul]
  rw [s2, mul_pow, mul_pow, s1, Real.cos_pi_div_five]
  linear_combination (-(√5) ^ 2 / 64 - √5 / 16 + 1 / 64) * h5

/-- `𝒮² = 1`. -/
theorem n65b_S_mulVec_S (v : Fin 2 → ℂ) : n26_p4_S.mulVec (n26_p4_S.mulVec v) = v := by
  have hs := n65b_sin_sq
  have h5 : (0 : ℝ) < √5 := by positivity
  have hk : ((2 / √5 : ℝ) : ℂ) ^ 2 * (((Real.sin (π / 5) : ℝ) : ℂ) ^ 2 +
      ((Real.sin (2 * π / 5) : ℝ) : ℂ) ^ 2) = 1 := by
    have : (2 / √5) ^ 2 * (Real.sin (π / 5) ^ 2 + Real.sin (2 * π / 5) ^ 2) = 1 := by
      rw [hs, div_pow, Real.sq_sqrt (by norm_num)]; norm_num
    exact_mod_cast this
  rw [n60a_S_mulVec, n60a_S_mulVec]
  ext i
  fin_cases i
  · simp only [Fin.zero_eta, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
    linear_combination v 0 * hk
  · simp only [Fin.mk_one, Matrix.cons_val_one, Matrix.cons_val_fin_one, Matrix.cons_val_zero]
    linear_combination v 1 * hk

/-! ## `𝒮·g^{AB}` in terms of `ϑ_c` -/

/-- `c₁ = (1/15, −2/15)`. -/
def n65b_c1 : Fin 2 → ℝ := ![1 / 15, -2 / 15]

/-- `c₂ = (−4/15, −7/15)`. -/
def n65b_c2 : Fin 2 → ℝ := ![-4 / 15, -7 / 15]

theorem n65b_chiAB_even {n : ℕ} (h : Even n) : n26_p4_chiAB n = 0 := by
  obtain ⟨k, rfl⟩ := h
  have hA : n26_p4_chiA ((k : ℤ) + k) = 0 := by
    unfold n26_p4_chiA; split_ifs <;> omega
  have hB : n26_p4_chiB ((k : ℤ) + k) = 0 := by
    unfold n26_p4_chiB; split_ifs <;> omega
  ext i; fin_cases i <;> simp [n26_p4_chiAB, hA, hB]

theorem n65b_summable_gAB {z : ℂ} (hz : 0 < z.im) (j : Fin 2) :
    Summable fun n : ℕ ↦ (n : ℂ) * n26_p4_chiAB n j * cexp (π * I * (n : ℂ) ^ 2 * z / 120) := by
  refine Summable.of_norm_bounded
    (summable_bound_nat (r := π * z.im / 120) (by positivity)) fun n ↦ ?_
  have hχ : ‖n26_p4_chiAB n j‖ ≤ 1 := by
    fin_cases j
    · simpa [n26_p4_chiAB, n26_p4_cA] using n26_p4_norm_cA_le n
    · simpa [n26_p4_chiAB, n26_p4_cB] using n26_p4_norm_cB_le n
  rw [norm_mul, norm_mul, Complex.norm_exp, Complex.norm_natCast]
  have hre : (π * I * (n : ℂ) ^ 2 * z / 120).re = -(π * n ^ 2 * z.im / 120) := by
    rw [show π * I * (n : ℂ) ^ 2 * z / 120 = ((π * n ^ 2 / 120 : ℝ) : ℂ) * (I * z) by
      push_cast; ring, re_ofReal_mul]
    simp; ring
  rw [hre]
  have h3 : Real.exp (-(π * n ^ 2 * z.im / 120)) ≤ Real.exp (-(π * z.im / 120) * n) := by
    refine Real.exp_le_exp.2 ?_
    have : (n : ℝ) ≤ n ^ 2 := by
      rcases Nat.eq_zero_or_pos n with h | h
      · simp [h]
      · have : (1 : ℝ) ≤ n := by exact_mod_cast h
        nlinarith
    have : 0 ≤ π * z.im := by positivity
    nlinarith
  calc (n : ℝ) * ‖n26_p4_chiAB n j‖ * Real.exp (-(π * n ^ 2 * z.im / 120))
      ≤ (n + 1) * 1 * Real.exp (-(π * z.im / 120) * n) := by gcongr; linarith
    _ = _ := by ring

theorem n65b_S_chiAB {n : ℕ} (hn : Odd n) :
    n26_p4_S.mulVec (n26_p4_chiAB n) = ((2 / √15 : ℝ) : ℂ) • n60a_v n := by
  rw [n60a_corC_v n hn, smul_smul]
  have h : (0 : ℝ) < √15 := by positivity
  have : ((2 / √15 : ℝ) : ℂ) * ((√15 / 2 : ℝ) : ℂ) = 1 := by
    rw [← ofReal_mul]; field_simp; simp
  rw [this, one_smul]

theorem n65b_cos_term (k : ℕ) (c : ℝ) (m : ℝ) (h : c = m / 15 ∨ c = -(m / 15)) :
    Real.cos (2 * π * c * (k + 1 / 2)) = Real.cos (π * m * ((2 * k + 1 : ℕ) : ℝ) / 15) := by
  rcases h with rfl | rfl
  · congr 1; push_cast; ring
  · rw [← Real.cos_neg]; congr 1; push_cast; ring

/-- `𝒮·g^{AB}(z) = (4/√15)·(ϑ_{c₁} + ϑ_{c₂})(z/30)` componentwise. -/
theorem n65b_SgAB {z : ℂ} (hz : 0 < z.im) (i : Fin 2) :
    n26_p4_S.mulVec (n26_p4_gAB z) i = ((4 / √15 : ℝ) : ℂ) *
      (mordellTheta (n65b_c1 i) (z / 30) + mordellTheta (n65b_c2 i) (z / 30)) := by
  have hz30 : 0 < (z / 30).im := by simp; linarith
  set f : ℕ → ℂ := fun n ↦ (n : ℂ) * cexp (π * I * (n : ℂ) ^ 2 * z / 120) *
    n26_p4_S.mulVec (n26_p4_chiAB n) i with hf
  have H : HasSum f (n26_p4_S.mulVec (n26_p4_gAB z) i) := by
    have h0 := ((n65b_summable_gAB hz 0).hasSum.mul_left (n26_p4_S i 0)).add
      ((n65b_summable_gAB hz 1).hasSum.mul_left (n26_p4_S i 1))
    simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_two, n26_p4_gAB]
    refine h0.congr_fun fun n ↦ ?_
    simp only [hf, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
    ring
  have hinj : Function.Injective fun k : ℕ ↦ 2 * k + 1 := fun a b h ↦ by simpa using h
  have hvan : ∀ n ∉ Set.range (fun k : ℕ ↦ 2 * k + 1), f n = 0 := by
    intro n hn
    have he : Even n := by
      rcases Nat.even_or_odd n with h | ⟨k, rfl⟩
      · exact h
      · exact absurd ⟨k, rfl⟩ hn
    simp only [hf, n65b_chiAB_even he, Matrix.mulVec_zero, Pi.zero_apply, mul_zero]
  have H2 : HasSum (fun k : ℕ ↦ f (2 * k + 1)) (n26_p4_S.mulVec (n26_p4_gAB z) i) :=
    (hinj.hasSum_iff hvan).2 H
  have T := (((summable_mordellTheta_term (n65b_c1 i) hz30).hasSum.add
    (summable_mordellTheta_term (n65b_c2 i) hz30).hasSum).mul_left ((4 / √15 : ℝ) : ℂ))
  refine H2.unique (T.congr_fun fun k ↦ ?_)
  have hodd : Odd (2 * k + 1) := ⟨k, rfl⟩
  have hk : (2 * k + 1 - 1) / 2 = k := by omega
  have he : cexp (π * I * ((2 * k + 1 : ℕ) : ℂ) ^ 2 * z / 120) =
      cexp (π * I * ((k : ℂ) + 1 / 2) ^ 2 * (z / 30)) := by congr 1; push_cast; ring
  have h15 : (0 : ℝ) < √15 := by positivity
  simp only [hf, n65b_S_chiAB hodd, Pi.smul_apply, smul_eq_mul, he]
  fin_cases i
  · simp only [Fin.zero_eta, n60a_v, Matrix.cons_val_zero, n60a_eps, hk, n65b_c1, n65b_c2]
    rw [n65b_cos_term k (1 / 15) 1 (Or.inl (by norm_num)),
      n65b_cos_term k (-4 / 15) 4 (Or.inr (by norm_num))]
    push_cast
    field_simp
    ring
  · simp only [Fin.mk_one, n60a_v, Matrix.cons_val_one, Matrix.cons_val_fin_one, n60a_eps, hk,
      n65b_c1, n65b_c2]
    rw [n65b_cos_term k (-2 / 15) 2 (Or.inr (by norm_num)),
      n65b_cos_term k (-7 / 15) 7 (Or.inr (by norm_num))]
    push_cast
    field_simp
    ring

/-! ## The integral formula -/

theorem n65b_c1_abs (i : Fin 2) : |n65b_c1 i| < 1 / 2 := by
  fin_cases i <;> simp [n65b_c1, abs_lt] <;> norm_num

theorem n65b_c2_abs (i : Fin 2) : |n65b_c2 i| < 1 / 2 := by
  fin_cases i <;> simp [n65b_c2, abs_lt] <;> norm_num

theorem n65b_im_u {α : ℂ} (hα : 0 < α.re) (r : ℝ) (hr : 0 < r) :
    0 < (r * π * I / α).im := by
  have hα0 : α ≠ 0 := fun h ↦ by simp [h] at hα
  rw [div_eq_mul_inv, show (r : ℂ) * π * I * α⁻¹ = ((r * π : ℝ) : ℂ) * (I * α⁻¹) by
    push_cast; ring, im_ofReal_mul]
  simp only [mul_im, I_re, inv_re, zero_mul, I_im, one_mul, zero_add]
  have : 0 < α.re / normSq α := div_pos hα (normSq_pos.2 hα0)
  positivity

theorem n65b_const : (4 / √15 : ℝ) * 30 * (30 : ℝ) ^ (-(1 / 2 : ℝ)) = 4 * √2 := by
  have h30 : (30 : ℝ) ^ (-(1 / 2 : ℝ)) = 1 / (√15 * √2) := by
    rw [Real.rpow_neg (by norm_num), ← Real.sqrt_eq_rpow, ← Real.sqrt_mul (by norm_num)]
    norm_num
  rw [h30]
  have h15 : (0 : ℝ) < √15 := by positivity
  have h2 : (0 : ℝ) < √2 := by positivity
  have hs : √2 * √2 = 2 := Real.mul_self_sqrt (by norm_num)
  field_simp
  nlinarith [Real.sq_sqrt (show (0 : ℝ) ≤ 15 by norm_num),
    Real.sq_sqrt (show (0 : ℝ) ≤ 2 by norm_num)]

/-- The substitution `z ↦ 30z` and the constant of Corollary C. -/
theorem n65b_scale {α : ℂ} (hα : 0 < α.re) {c₁ c₂ : ℝ} :
    π * cexp (-(π * I / 4)) / (6 * ((√2 : ℝ) : ℂ) * α) *
      ∫ t in Ioi (0 : ℝ), I * (I * t + 20 * π * I / α) ^ (-(1 / 2 : ℂ)) *
        (((4 / √15 : ℝ) : ℂ) * (mordellTheta c₁ (I * t / 30) + mordellTheta c₂ (I * t / 30))) =
    2 * π / (3 * α) * cexp (-(π * I / 4)) *
      ∫ t in Ioi (0 : ℝ), I * (I * t + 2 * π * I / (3 * α)) ^ (-(1 / 2 : ℂ)) *
        (mordellTheta c₁ (I * t) + mordellTheta c₂ (I * t)) := by
  have hα0 : α ≠ 0 := fun h ↦ by simp [h] at hα
  have h30 : (0 : ℝ) < 30 := by norm_num
  have hc := integral_comp_mul_left_Ioi' (fun t : ℝ ↦
    I * (I * t + 20 * π * I / α) ^ (-(1 / 2 : ℂ)) *
      (((4 / √15 : ℝ) : ℂ) * (mordellTheta c₁ (I * t / 30) + mordellTheta c₂ (I * t / 30)))) 0 h30
  rw [mul_zero] at hc
  rw [← hc]
  have e : ∀ s : ℝ, I * (I * ((30 * s : ℝ) : ℂ) + 20 * π * I / α) ^ (-(1 / 2 : ℂ)) *
      (((4 / √15 : ℝ) : ℂ) * (mordellTheta c₁ (I * ((30 * s : ℝ) : ℂ) / 30) +
        mordellTheta c₂ (I * ((30 * s : ℝ) : ℂ) / 30))) =
      (((4 / √15 : ℝ) : ℂ) * ((30 : ℝ) ^ (-(1 / 2 : ℝ)) : ℝ)) *
        (I * (I * s + 2 * π * I / (3 * α)) ^ (-(1 / 2 : ℂ)) *
          (mordellTheta c₁ (I * s) + mordellTheta c₂ (I * s))) := by
    intro s
    have e1 : I * ((30 * s : ℝ) : ℂ) + 20 * π * I / α =
        ((30 : ℝ) : ℂ) * (I * s + 2 * π * I / (3 * α)) := by
      push_cast; field_simp; ring
    have e2 : I * ((30 * s : ℝ) : ℂ) / 30 = I * s := by push_cast; ring
    rw [e1, e2, cpow_neg_half_ofReal_mul h30]
    ring
  simp_rw [e]
  rw [integral_const_mul, Complex.real_smul]
  have hk : ((4 / √15 : ℝ) : ℂ) * ((30 : ℝ) : ℂ) * (((30 : ℝ) ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ) =
      4 * ((√2 : ℝ) : ℂ) := by
    exact_mod_cast n65b_const
  have h2 : ((√2 : ℝ) : ℂ) ≠ 0 := by exact_mod_cast (show (0 : ℝ) < √2 by positivity).ne'
  linear_combination (π * cexp (-(π * I / 4)) / (6 * ((√2 : ℝ) : ℂ) * α) *
    ∫ t in Ioi (0 : ℝ), I * (I * t + 2 * π * I / (3 * α)) ^ (-(1 / 2 : ℂ)) *
      (mordellTheta c₁ (I * t) + mordellTheta c₂ (I * t))) * hk +
    (2 / 3 * π * cexp (-(π * I / 4)) * α⁻¹ *
      ∫ t in Ioi (0 : ℝ), I * (I * t + 2 * π * I / (3 * α)) ^ (-(1 / 2 : ℂ)) *
        (mordellTheta c₁ (I * t) + mordellTheta c₂ (I * t))) * mul_inv_cancel₀ h2

/-- The component `i` of the vector `𝒮·((it + u)^{−1/2}·g^{AB}(it))` after Corollary C. -/
def n65b_G (u : ℂ) (t : ℝ) (i : Fin 2) : ℂ :=
  I * (I * t + u) ^ (-(1 / 2 : ℂ)) * (((4 / √15 : ℝ) : ℂ) *
    (mordellTheta (n65b_c1 i) (I * t / 30) + mordellTheta (n65b_c2 i) (I * t / 30)))

theorem n65b_G_integrable {u : ℂ} (hu : 0 < u.im) (i : Fin 2) :
    IntegrableOn (fun t ↦ n65b_G u t i) (Ioi 0) := by
  have h1 := integrableOn_mordell_period_scale hu (n65b_c1_abs i) (l := 1 / 30) (by norm_num)
  have h2 := integrableOn_mordell_period_scale hu (n65b_c2_abs i) (l := 1 / 30) (by norm_num)
  refine IntegrableOn.congr_fun ((h1.add h2).const_mul ((4 / √15 : ℝ) : ℂ)) (fun t _ ↦ ?_)
    measurableSet_Ioi
  have e : I * (((1 / 30 : ℝ) : ℂ) * t) = I * t / 30 := by push_cast; ring
  simp only [n65b_G, Pi.add_apply, e]
  ring

/-- **Corollary C** of v51, the integral formula: for `Re α > 0`,
`𝐋(α) = (π e^{−πi/4}/(6√2 α))·𝒮·∫₀^{i∞} g^{AB}(z)(z + 20πi/α)^{−1/2} dz`. -/
theorem n65b_L_formula {α : ℂ} (hα : 0 < α.re) :
    ![n16_L (2 / 5) α, n16_L (1 / 5) α] =
      n26_p4_S.mulVec (eichlerN n26_p4_gAB
        (π * cexp (-(π * I / 4)) / (6 * ((√2 : ℝ) : ℂ) * α)) (20 * π * I / α) I) := by
  have hu : 0 < (20 * π * I / α).im := by
    have := n65b_im_u hα 20 (by norm_num); push_cast at this; exact this
  have hGi := n65b_G_integrable hu
  have hG : IntegrableOn (fun t i ↦ n65b_G (20 * π * I / α) t i) (Ioi 0) :=
    integrable_pi_iff.2 hGi
  have hSF : ∀ t ∈ Ioi (0 : ℝ), n26_p4_S.mulVec ((I * (I * t + 20 * π * I / α) ^ (-(1 / 2 : ℂ))) •
      n26_p4_gAB (I * t)) = fun i ↦ n65b_G (20 * π * I / α) t i := by
    intro t ht
    have ht' : 0 < (I * (t : ℂ)).im := by simpa using ht
    ext i
    rw [Matrix.mulVec_smul, Pi.smul_apply, smul_eq_mul, n65b_SgAB ht', n65b_G]
  have hF : IntegrableOn (fun t : ℝ ↦ (I * (I * t + 20 * π * I / α) ^ (-(1 / 2 : ℂ))) •
      n26_p4_gAB (I * t)) (Ioi 0) := by
    have hL := ((Matrix.toLin' n26_p4_S).toContinuousLinearMap).integrable_comp hG
    refine IntegrableOn.congr_fun hL (fun t ht ↦ ?_) measurableSet_Ioi
    simp only [LinearMap.coe_toContinuousLinearMap', Matrix.toLin'_apply]
    rw [← hSF t ht, n65b_S_mulVec_S]
  unfold eichlerN
  rw [Matrix.mulVec_smul, ← integral_mulVec hF, setIntegral_congr_fun measurableSet_Ioi hSF]
  ext i
  rw [Pi.smul_apply, eval_integral hGi i, smul_eq_mul]
  fin_cases i
  · have hL := mordellInt_eq_period (a := 3 * (2 / 5 - 1 / 2)) (by norm_num [abs_lt]) hα
    rw [show (3 * (2 / 5 - 1 / 2) + 1 / 2) / 3 = (1 / 15 : ℝ) by norm_num,
      show (3 * (2 / 5 - 1 / 2) - 1 / 2) / 3 = (-4 / 15 : ℝ) by norm_num] at hL
    have hS := n65b_scale hα (c₁ := 1 / 15) (c₂ := -4 / 15)
    simp only [Fin.zero_eta, Matrix.cons_val_zero, n16_L]
    rw [hL, ← hS]
    rfl
  · have hL := mordellInt_eq_period (a := 3 * (1 / 5 - 1 / 2)) (by norm_num [abs_lt]) hα
    rw [show (3 * (1 / 5 - 1 / 2) + 1 / 2) / 3 = (-2 / 15 : ℝ) by norm_num,
      show (3 * (1 / 5 - 1 / 2) - 1 / 2) / 3 = (-7 / 15 : ℝ) by norm_num] at hL
    have hS := n65b_scale hα (c₁ := -2 / 15) (c₂ := -7 / 15)
    simp only [Fin.mk_one, Matrix.cons_val_one, Matrix.cons_val_fin_one, n16_L]
    rw [hL, ← hS]
    rfl

/-- **Corollary C** of v51: `D₁⁻¹·e^{πin²/120}·χ̂(n) = χ^{AB}(n)`, so (FB) reads
`v(n) = (√15/2)·𝒮·χ^{AB}(n)`, and for `Re α > 0`
`𝐋(α) = (π e^{−πi/4}/(6√2 α))·𝒮·∫₀^{i∞} g^{AB}(z)·(z + 20πi/α)^{−1/2} dz`.

Scope: the finite identities are `N60.n60_corollaryC` (`n ∈ ℤ`, resp. odd `n ∈ ℕ`);
`𝐋(α) = (L(2/5, α), L(1/5, α))ᵀ` with `L = N16.n16_L`, `g^{AB} = N26.n26_p4_gAB`,
`𝒮 = N26.n26_p4_S`; the path is `z = it`, `t > 0` (`QSeries.Modular.eichlerN` with `ω = i`),
principal root; nothing of the text is omitted.

[formalises: v51 Corollary C] -/
theorem n65b_corollaryC :
    ((∀ n : ℤ, n60a_D1inv.mulVec (cexp (π * I * (n : ℂ) ^ 2 / 120) • n60a_chiHat n) =
      n26_p4_chiAB n) ∧
    (∀ n : ℕ, Odd n → n60a_v n = ((√15 / 2 : ℝ) : ℂ) • n26_p4_S.mulVec (n26_p4_chiAB n))) ∧
    ∀ α : ℂ, 0 < α.re → ![n16_L (2 / 5) α, n16_L (1 / 5) α] =
      n26_p4_S.mulVec (eichlerN n26_p4_gAB
        (π * cexp (-(π * I / 4)) / (6 * ((√2 : ℝ) : ℂ) * α)) (20 * π * I / α) I) :=
  ⟨n60_corollaryC, fun _ hα ↦ n65b_L_formula hα⟩

end MockTheta.N65

end
