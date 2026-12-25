module

public import MockTheta.Z10Thm241a
public import MockTheta.Z10P302b
import Mathlib.Tactic

/-!
# v231 Theorem 241 (b), and the whole Theorem 241

`Re V_α(X*) = Φ*(|α|)` (`z10_Phi_eq`, `z10_Phi_abs`), and the three regimes:
`|α| < a₀` (with `A ≠ 0`): `F = 𝔏(1 + O(t))` and the formula for `log|F|`; `|α| = a₀`:
`F = O(t^{−1/2})`; `a₀ < |α| ≤ ½`: `F = O(1)`. The case `α = ½` (`z10_half`) uses the
decomposition `z10_main` at the height `2π/3`, where `Re V_{1/2} ≤ −π²/3 − (2/5)s²`.
-/

@[expose] public section

open Complex Finset Set Filter Topology MeasureTheory intervalIntegral
open scoped Real Interval

noncomputable section

namespace MockTheta.Z10

open MockTheta.V231 MockTheta.V189 MockTheta.Z8 MockTheta.Z2 QSeries.Analytic

/-- **`α = ½`**: `F(z; ζe^{−t}) = O(1)`. -/
theorem z10_half {m : ℕ} (hodd : Odd m) {ζ : ℂ} (hζ : IsPrimitiveRoot ζ m) {z : ℂ}
    (hz : ‖z‖ = 1) (hzm : z ^ m = cexp (2 * π * I * ((1 / 2 : ℝ) : ℂ))) :
    ∃ C t₀ : ℝ, 0 < t₀ ∧ ∀ t : ℝ, 0 < t → t ≤ t₀ → ‖Fz z (ζ * cexp (-(t : ℂ)))‖ ≤ C := by
  have hm := hodd.pos
  obtain ⟨C₀, t₀₀, ht₀₀, hmain⟩ := z10_main hodd hζ
  obtain ⟨K', t₁, hK', ht₁, hV⟩ := z10_bound_V hodd hζ
  obtain ⟨K, t₂, hK, ht₂, hb⟩ := z10_bound_F hodd hζ
  set c : ℝ := 2 * π / 3 with hcd
  have hπ := Real.pi_gt_d2
  have hπ' := Real.pi_lt_d2
  have hc3 : |c| ≤ 3 := by rw [abs_of_pos (by positivity)]; linarith
  have hcπ : |c| < π := by rw [abs_of_pos (by positivity)]; linarith
  have hc1 : (z8_U1 (((0 : ℝ) : ℂ) + (c : ℂ) * I)).re = 0 := by
    rw [ofReal_zero, zero_add, hcd, z10_U1_half]; simp
  have hcos : -(1 / 2) ≤ Real.cos c := by rw [hcd, z10_cos_two_pi_div_three]
  have hUc : (z8_U ((c : ℂ) * I)).re = 3 * c ^ 2 / 4 := z10_re_U_I hcπ
  refine ⟨|C₀| + 3 * K' + K * Real.exp (1 / 2) / (π / 2),
    min (min t₀₀ t₁) (min t₂ (1 / (m : ℝ) ^ 2)), by
      refine lt_min (lt_min ht₀₀ ht₁) (lt_min ht₂ (by positivity)), fun t ht ht0 ↦ ?_⟩
  have htt₀ : t ≤ t₀₀ := ht0.trans ((min_le_left _ _).trans (min_le_left _ _))
  have htt₁ : t ≤ t₁ := ht0.trans ((min_le_left _ _).trans (min_le_right _ _))
  have htt₂ : t ≤ t₂ := ht0.trans ((min_le_right _ _).trans (min_le_left _ _))
  have ht1 : t ≤ 1 / (m : ℝ) ^ 2 := ht0.trans ((min_le_right _ _).trans (min_le_right _ _))
  set T := (m : ℝ) ^ 2 * t with hTd
  have hT : 0 < T := by positivity
  have hT1 : T ≤ 1 := by rw [le_div_iff₀ (by positivity)] at ht1; rw [hTd]; linarith
  have hTc : (m : ℂ) ^ 2 * (t : ℂ) = ((T : ℝ) : ℂ) := by rw [hTd]; push_cast; ring
  have hM := hmain t ht htt₀ z hz (1 / 2) (by rw [abs_of_pos (by norm_num)]) hzm c hc3
  clear hmain
  set J := ⌈7 / T⌉₊ with hJd
  have hJ8 : T * J ≤ 8 := by
    have := Nat.ceil_lt_add_one (show 0 ≤ 7 / T by positivity)
    rw [← hJd] at this
    have h2 : T * J < T * (7 / T + 1) := mul_lt_mul_of_pos_left this hT
    rw [mul_add, mul_div_cancel₀ _ hT.ne', mul_one] at h2
    linarith
  -- the horizontal integral
  have hH : ‖∫ x in (1 / 2 : ℝ)..(J + 1 / 2),
      z10_F m ζ t z (1 / 2) (x + ((c / T : ℝ) : ℂ) * I)‖ ≤ 3 * K' := by
    have hpt : ∀ x ∈ Ι (1 / 2 : ℝ) (J + 1 / 2),
        ‖z10_F m ζ t z (1 / 2) (x + ((c / T : ℝ) : ℂ) * I)‖ ≤ K' * (T / (π ^ 2 / 3)) := by
      intro x hx
      rw [uIoc_of_le (by linarith [(Nat.cast_nonneg J : (0 : ℝ) ≤ J)])] at hx
      have hx0 : 0 ≤ T * x := by nlinarith [hx.1]
      have e1 : (m : ℂ) ^ 2 * t * ((x : ℂ) + ((c / T : ℝ) : ℂ) * I) =
          ((T * x : ℝ) : ℂ) + (c : ℂ) * I := by
        rw [hTc]; apply Complex.ext <;> simp; field_simp
      have h := hV t ht htt₁ z hz (1 / 2) ((x : ℂ) + ((c / T : ℝ) : ℂ) * I)
        (by rw [e1]; simpa using hx0) (by rw [e1]; simpa using hc3)
      rw [e1, ← hTd] at h
      refine h.trans ?_
      gcongr
      have hcc := z10_concave hcπ hcos le_rfl hc1 hx0
      rw [ofReal_zero, zero_add, hUc] at hcc
      have hVre : (z10_V (1 / 2) (((T * x : ℝ) : ℂ) + (c : ℂ) * I)).re ≤ -(π ^ 2 / 3) := by
        rw [z10_V_re]
        simp only [add_im, ofReal_im, mul_im, ofReal_re, I_im, mul_one, I_re, mul_zero,
          zero_add]
        rw [hcd] at hcc ⊢
        nlinarith [sq_nonneg (T * x)]
      calc Real.exp ((z10_V (1 / 2) (((T * x : ℝ) : ℂ) + (c : ℂ) * I)).re / T) ≤
            Real.exp (-((π ^ 2 / 3) / T)) := by
            gcongr; rw [← neg_div]; exact div_le_div_of_nonneg_right hVre hT.le
        _ ≤ _ := z10_exp_neg_div_le (by positivity) hT
    refine (intervalIntegral.norm_integral_le_of_norm_le_const hpt).trans ?_
    rw [show (J : ℝ) + 1 / 2 - 1 / 2 = J by ring, abs_of_nonneg (Nat.cast_nonneg J)]
    have : K' * (T / (π ^ 2 / 3)) * J = 3 * K' * (T * J) / π ^ 2 := by field_simp
    rw [this, div_le_iff₀ (by positivity)]
    have : π ^ 2 ≥ 9 := by nlinarith
    nlinarith
  -- the vertical integral
  have hVt : ‖∫ y in (0 : ℝ)..(c / T), z10_F m ζ t z (1 / 2) (((1 / 2 : ℝ) : ℂ) + y * I)‖ ≤
      K * Real.exp (1 / 2) / (π / 2) := by
    refine z10_norm_integral_decay (by positivity) (by positivity) fun y hy ↦ ?_
    rw [uIoc_of_le (by positivity)] at hy
    have hTy : 0 < T * y := mul_pos hT hy.1
    have hTyc : T * y ≤ c := by have := hy.2; rwa [le_div_iff₀' hT] at this
    have hx3 : |(m : ℝ) ^ 2 * t * (((1 / 2 : ℝ) : ℂ) + y * I).im| ≤ 3 := by
      simp only [add_im, ofReal_im, mul_im, ofReal_re, I_im, mul_one, I_re, mul_zero, zero_add,
        add_zero]
      rw [← hTd, abs_of_pos hTy]; linarith
    have hb' := hb t ht htt₂ z hz (1 / 2) _ (by simp) hx3
    have e1 : (((1 / 2 : ℝ) : ℂ) + y * I).re = 1 / 2 := by simp
    have e2 : (((1 / 2 : ℝ) : ℂ) + y * I).im = y := by simp
    rw [e1, e2, ← hTd] at hb'
    refine hb'.trans ?_
    rw [mul_assoc K (Real.exp (1 / 2)), ← Real.exp_add, abs_of_pos hy.1]
    gcongr
    have h1 := z10_U_le_self (s := T * (1 / 2)) (by positivity)
    have key : (z8_U ((T * (1 / 2) : ℝ) : ℂ)).re + 3 * (T * y) ^ 2 / 4 -
        2 * π * (1 / 2) * (T * y) ≤ T / 2 + T * (-(π / 2 * y)) := by
      rw [hcd] at hTyc; nlinarith
    calc _ ≤ (T / 2 + T * (-(π / 2 * y))) / T := by gcongr
      _ = 1 / 2 + -(π / 2 * y) := by field_simp
  set F := Fz z (ζ * cexp (-(t : ℂ)))
  have h1 := norm_add_le (∫ x in (1 / 2 : ℝ)..(J + 1 / 2),
      z10_F m ζ t z (1 / 2) (x + ((c / T : ℝ) : ℂ) * I))
    (I * ∫ y in (0 : ℝ)..(c / T), z10_F m ζ t z (1 / 2) (((1 / 2 : ℝ) : ℂ) + y * I))
  rw [norm_mul, Complex.norm_I, one_mul] at h1
  have := le_abs_self C₀
  have h2 := norm_sub_norm_le F ((∫ x in (1 / 2 : ℝ)..(J + 1 / 2),
      z10_F m ζ t z (1 / 2) (x + ((c / T : ℝ) : ℂ) * I)) +
    I * ∫ y in (0 : ℝ)..(c / T), z10_F m ζ t z (1 / 2) (((1 / 2 : ℝ) : ℂ) + y * I))
  linarith

/-- The leading term `𝔏(t) = (2π/(m²tβ))^{1/2}e^{V_α(X*)/(m²t)}𝔤(y)A`. -/
def z10_L (m : ℕ) (ζ z : ℂ) (α : ℝ) (w : ℂ) (t : ℝ) : ℂ :=
  (2 * π / ((m : ℂ) ^ 2 * t * ((1 + 2 * w) / (1 + w)))) ^ (1 / 2 : ℂ) *
    cexp (z10_V α (z10_Xs w) / ((m : ℂ) ^ 2 * t)) *
    (zf_g m ζ (cexp (-z10_Xs w / m)) * zf_Wc m ζ z (cexp (-z10_Xs w / m)) 0)

/-- The constant `|(2π/(m²β))^{1/2}𝔤(y)A|`. -/
def z10_cL (m : ℕ) (ζ z w : ℂ) : ℝ :=
  ‖(2 * π / ((m : ℂ) ^ 2 * ((1 + 2 * w) / (1 + w)))) ^ (1 / 2 : ℂ) *
    (zf_g m ζ (cexp (-z10_Xs w / m)) * zf_Wc m ζ z (cexp (-z10_Xs w / m)) 0)‖

lemma z10_norm_L {m : ℕ} (ζ z : ℂ) (α : ℝ) {w : ℂ}
    (hβ : (2 * π / ((m : ℂ) ^ 2 * ((1 + 2 * w) / (1 + w)))) ≠ 0) {t : ℝ} (ht : 0 < t) :
    ‖z10_L m ζ z α w t‖ = z10_cL m ζ z w *
      Real.exp ((z10_V α (z10_Xs w)).re / ((m : ℝ) ^ 2 * t)) / √t := by
  have e1 : 2 * π / ((m : ℂ) ^ 2 * t * ((1 + 2 * w) / (1 + w))) =
      ((t⁻¹ : ℝ) : ℂ) * (2 * π / ((m : ℂ) ^ 2 * ((1 + 2 * w) / (1 + w)))) := by
    have : (t : ℂ) ≠ 0 := by exact_mod_cast ht.ne'
    push_cast; field_simp
  have e2 : (m : ℂ) ^ 2 * (t : ℂ) = (((m : ℝ) ^ 2 * t : ℝ) : ℂ) := by push_cast; ring
  rw [z10_L, e1, z10_cpow_half_mul (inv_pos.2 ht) hβ, e2, z10_cL]
  simp only [norm_mul, Complex.norm_real, Complex.norm_exp, div_ofReal_re, Real.sqrt_inv,
    norm_inv, Real.norm_of_nonneg (Real.sqrt_nonneg t)]
  field_simp

/-- Growth: from `|F − 𝔏| ≤ C(t^{1/2}e^{Φ/T} + 1)`, `|𝔏| = c₁e^{Φ/T}t^{−1/2}`, `Φ > 0`. -/
lemma z10_growth {m : ℕ} (hm : 0 < m) {c₁ Φ C t₀ : ℝ} (hc1 : 0 < c₁) (hΦ0 : 0 < Φ)
    (ht₀ : 0 < t₀) {F L : ℝ → ℂ}
    (hL : ∀ t : ℝ, 0 < t → ‖L t‖ = c₁ * Real.exp (Φ / ((m : ℝ) ^ 2 * t)) / √t)
    (hA : ∀ t : ℝ, 0 < t → t ≤ t₀ →
      ‖F t - L t‖ ≤ |C| * (√t * Real.exp (Φ / ((m : ℝ) ^ 2 * t)) + 1)) :
    ∃ D t₁ : ℝ, 0 < t₁ ∧ ∀ t : ℝ, 0 < t → t ≤ t₁ → ‖F t - L t‖ ≤ D * t * ‖L t‖ ∧
      |Real.log ‖F t‖ - (Φ / ((m : ℝ) ^ 2 * t) + 1 / 2 * Real.log (1 / t) + Real.log c₁)| ≤
        D * t := by
  have hm' : (0 : ℝ) < m := by exact_mod_cast hm
  set D := |C| * (1 + (m : ℝ) ^ 2 / Φ) / c₁ with hD
  have hD0 : 0 ≤ D := by positivity
  refine ⟨2 * D, min t₀ (min 1 (1 / (2 * (D + 1)))), lt_min ht₀ (lt_min one_pos
    (by positivity)), fun t ht htt ↦ ?_⟩
  have htt₀ : t ≤ t₀ := htt.trans (min_le_left _ _)
  have ht1 : t ≤ 1 := htt.trans ((min_le_right _ _).trans (min_le_left _ _))
  have htD : t ≤ 1 / (2 * (D + 1)) := htt.trans ((min_le_right _ _).trans (min_le_right _ _))
  set s := √t with hsd
  have hs : 0 < s := Real.sqrt_pos.2 ht
  have hs1 : s ≤ 1 := Real.sqrt_le_one.mpr ht1
  have hts : t = s ^ 2 := (Real.sq_sqrt ht.le).symm
  set E := Real.exp (Φ / ((m : ℝ) ^ 2 * t)) with hEd
  have hE : Φ / ((m : ℝ) ^ 2 * t) ≤ E := by
    have := Real.add_one_le_exp (Φ / ((m : ℝ) ^ 2 * t)); linarith
  have h1 : 1 ≤ (m : ℝ) ^ 2 / Φ * (s * E) := by
    have a : (m : ℝ) ^ 2 / Φ * (s * (Φ / ((m : ℝ) ^ 2 * t))) ≤ (m : ℝ) ^ 2 / Φ * (s * E) := by
      gcongr
    have b : (m : ℝ) ^ 2 / Φ * (s * (Φ / ((m : ℝ) ^ 2 * t))) = 1 / s := by
      rw [hts]; field_simp
    have c : 1 ≤ 1 / s := by rw [le_div_iff₀ hs]; linarith
    linarith
  have hmain : ‖F t - L t‖ ≤ D * t * ‖L t‖ := by
    refine (hA t ht htt₀).trans ?_
    rw [hL t ht, hD]
    have e : |C| * (1 + (m : ℝ) ^ 2 / Φ) / c₁ * t * (c₁ * E / s) =
        |C| * (s * E) + |C| * ((m : ℝ) ^ 2 / Φ * (s * E)) := by
      rw [hts]; field_simp
    rw [e]
    have := mul_le_mul_of_nonneg_left h1 (abs_nonneg C)
    linarith
  refine ⟨hmain.trans (by gcongr; linarith), ?_⟩
  have hLp : 0 < ‖L t‖ := by rw [hL t ht]; positivity
  have hε : D * t ≤ 1 / 2 := by
    rw [le_div_iff₀ (by positivity)] at htD; nlinarith
  have hr1 : |‖F t‖ / ‖L t‖ - 1| ≤ D * t := by
    rw [div_sub_one hLp.ne', abs_div, abs_of_pos hLp, div_le_iff₀ hLp]
    exact (abs_norm_sub_norm_le (F t) (L t)).trans hmain
  set r := ‖F t‖ / ‖L t‖ with hrd
  have hr : 1 / 2 ≤ r := by linarith [(abs_le.1 hr1).1]
  have hFp : 0 < ‖F t‖ := by
    have : 0 < r := by linarith
    rw [hrd] at this; exact (div_pos_iff_of_pos_right hLp).1 this
  have hlogL : Real.log ‖L t‖ = Φ / ((m : ℝ) ^ 2 * t) + 1 / 2 * Real.log (1 / t) +
      Real.log c₁ := by
    have hLt : ‖L t‖ = c₁ * E / s := hL t ht
    have hE0 : 0 < E := Real.exp_pos _
    have hE' : Real.log E = Φ / ((m : ℝ) ^ 2 * t) := by rw [hEd, Real.log_exp]
    have hs' : Real.log s = 1 / 2 * Real.log t := by rw [hsd, Real.log_sqrt ht.le]; ring
    have h1t : Real.log (1 / t) = -Real.log t := by rw [one_div, Real.log_inv]
    rw [hLt, Real.log_div (by positivity) hs.ne', Real.log_mul hc1.ne' hE0.ne', hE', hs', h1t]
    ring
  have hlog : |Real.log r| ≤ 2 * (D * t) := by
    have hr0 : 0 < r := by linarith
    have a1 := Real.log_le_sub_one_of_pos hr0
    have a2 := Real.one_sub_inv_le_log_of_pos hr0
    have a3 : 1 - r⁻¹ = (r - 1) / r := by field_simp
    have a4 : -(2 * (D * t)) ≤ (r - 1) / r := by
      rw [le_div_iff₀ hr0]; nlinarith [(abs_le.1 hr1).1, (abs_le.1 hr1).2]
    rw [abs_le]; constructor <;> linarith [(abs_le.1 hr1).2]
  rw [hrd, Real.log_div hFp.ne' hLp.ne', hlogL] at hlog
  linarith

/-- At the threshold `Φ = 0`: `F = O(t^{−1/2})`. -/
lemma z10_threshold {m : ℕ} {c₁ C t₀ : ℝ} (ht₀ : 0 < t₀) {F L : ℝ → ℂ}
    (hL : ∀ t : ℝ, 0 < t → ‖L t‖ = c₁ * Real.exp (0 / ((m : ℝ) ^ 2 * t)) / √t)
    (hA : ∀ t : ℝ, 0 < t → t ≤ t₀ →
      ‖F t - L t‖ ≤ |C| * (√t * Real.exp (0 / ((m : ℝ) ^ 2 * t)) + 1)) :
    ∃ D t₁ : ℝ, 0 < t₁ ∧ ∀ t : ℝ, 0 < t → t ≤ t₁ → ‖F t‖ ≤ D / √t := by
  refine ⟨c₁ + 2 * |C|, min t₀ 1, lt_min ht₀ one_pos, fun t ht htt ↦ ?_⟩
  have ht1 : t ≤ 1 := htt.trans (min_le_right _ _)
  have hs : 0 < √t := Real.sqrt_pos.2 ht
  have hs1 : √t ≤ 1 := Real.sqrt_le_one.mpr ht1
  have h1 := hA t ht (htt.trans (min_le_left _ _))
  have hLt := hL t ht
  simp only [zero_div, Real.exp_zero, mul_one] at h1 hLt
  have h2 := norm_le_norm_add_norm_sub' (F t) (L t)
  rw [hLt] at h2
  have h3 : |C| * (√t + 1) ≤ 2 * |C| / √t := by
    rw [le_div_iff₀ hs]
    have : √t * √t ≤ 1 := by nlinarith
    nlinarith [abs_nonneg C]
  calc ‖F t‖ ≤ c₁ / √t + 2 * |C| / √t := by linarith
    _ = (c₁ + 2 * |C|) / √t := by ring

/-- Decay: `Φ < 0` gives `F = O(1)`. -/
lemma z10_decay {m : ℕ} (hm : 0 < m) {c₁ Φ C t₀ : ℝ} (hc₁ : 0 ≤ c₁) (hΦ0 : Φ < 0)
    (ht₀ : 0 < t₀) {F L : ℝ → ℂ}
    (hL : ∀ t : ℝ, 0 < t → ‖L t‖ = c₁ * Real.exp (Φ / ((m : ℝ) ^ 2 * t)) / √t)
    (hA : ∀ t : ℝ, 0 < t → t ≤ t₀ →
      ‖F t - L t‖ ≤ |C| * (√t * Real.exp (Φ / ((m : ℝ) ^ 2 * t)) + 1)) :
    ∃ D t₁ : ℝ, 0 < t₁ ∧ ∀ t : ℝ, 0 < t → t ≤ t₁ → ‖F t‖ ≤ D := by
  refine ⟨c₁ * (m : ℝ) ^ 2 / (-Φ) + 2 * |C|, min t₀ 1, lt_min ht₀ one_pos, fun t ht htt ↦ ?_⟩
  have ht1 : t ≤ 1 := htt.trans (min_le_right _ _)
  have hs : 0 < √t := Real.sqrt_pos.2 ht
  have hs1 : √t ≤ 1 := Real.sqrt_le_one.mpr ht1
  have hsq : √t * √t = t := Real.mul_self_sqrt ht.le
  set T := (m : ℝ) ^ 2 * t with hTd
  have hT : 0 < T := by positivity
  have hE1 : Real.exp (Φ / T) ≤ 1 :=
    Real.exp_le_one_iff.2 (div_nonpos_of_nonpos_of_nonneg hΦ0.le hT.le)
  have hE2 : Real.exp (Φ / T) ≤ T / (-Φ) := by
    have := z10_exp_neg_div_le (u := -Φ) (by linarith) hT
    rwa [neg_div, neg_neg] at this
  have hK : 0 ≤ c₁ * (m : ℝ) ^ 2 / (-Φ) := by
    have : 0 < -Φ := by linarith
    positivity
  have hLb : ‖L t‖ ≤ c₁ * (m : ℝ) ^ 2 / (-Φ) := by
    rw [hL t ht, div_le_iff₀ hs]
    calc c₁ * Real.exp (Φ / T) ≤ c₁ * (T / (-Φ)) := by gcongr
      _ = c₁ * (m : ℝ) ^ 2 / (-Φ) * (√t * √t) := by rw [hsq, hTd]; ring
      _ ≤ c₁ * (m : ℝ) ^ 2 / (-Φ) * √t := by
          have : √t * √t ≤ √t := by nlinarith
          gcongr
  have h1 := hA t ht (htt.trans (min_le_left _ _))
  have h2 := norm_le_norm_add_norm_sub' (F t) (L t)
  have h3 : |C| * (√t * Real.exp (Φ / T) + 1) ≤ 2 * |C| := by
    have : √t * Real.exp (Φ / T) ≤ 1 := by
      calc √t * Real.exp (Φ / T) ≤ 1 * 1 := by gcongr
        _ = 1 := one_mul 1
    nlinarith [abs_nonneg C]
  linarith

/-- `|z| = 1` and `z^m = e^{2πiα}` for `z = e^{2πia}`, `α = m·a − N`. -/
lemma z10_z_facts (m : ℕ) (a : ℝ) (N : ℤ) :
    ‖cexp (2 * π * I * a)‖ = 1 ∧
      cexp (2 * π * I * a) ^ m = cexp (2 * π * I * ((m * a - N : ℝ) : ℂ)) := by
  refine ⟨by rw [show 2 * π * I * (a : ℂ) = ((2 * π * a : ℝ) : ℂ) * I by push_cast; ring,
    Complex.norm_exp_ofReal_mul_I], ?_⟩
  rw [← Complex.exp_nat_mul]
  have e : (m : ℂ) * (2 * π * I * a) = 2 * π * I * ((m * a - N : ℝ) : ℂ) + N * (2 * π * I) := by
    push_cast; ring
  rw [e, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]

/-- The regimes for `|α| < ½`, from (a), with the constant `Φ = Re V_α(X*)`. -/
lemma z10_hA {m : ℕ} (hodd : Odd m) {ζ : ℂ} (hζ : IsPrimitiveRoot ζ m) {α : ℝ}
    (hα : |α| < 1 / 2) {w : ℂ} (hw : w ^ 2 + w = cexp (-(2 * π * I * α))) (hw1 : ‖w‖ < 1)
    {z : ℂ} (hz : ‖z‖ = 1) (hzm : z ^ m = cexp (2 * π * I * α)) :
    ∃ C t₀ : ℝ, 0 < t₀ ∧
      (∀ t : ℝ, 0 < t → ‖z10_L m ζ z α w t‖ = z10_cL m ζ z w *
        Real.exp ((z10_V α (z10_Xs w)).re / ((m : ℝ) ^ 2 * t)) / √t) ∧
      ∀ t : ℝ, 0 < t → t ≤ t₀ → ‖Fz z (ζ * cexp (-(t : ℂ))) - z10_L m ζ z α w t‖ ≤
        |C| * (√t * Real.exp ((z10_V α (z10_Xs w)).re / ((m : ℝ) ^ 2 * t)) + 1) := by
  have hm := hodd.pos
  obtain ⟨C, t₀, ht₀, hA⟩ := z10_thm241a_aux hodd hζ hα hw hw1 hz hzm
  obtain ⟨-, -, -, h1w, hre2, -⟩ := z10_w_facts hw hw1
  have hβ : (2 * π / ((m : ℂ) ^ 2 * ((1 + 2 * w) / (1 + w)))) ≠ 0 := by
    have h1 : 1 + 2 * w ≠ 0 := fun h ↦ by rw [h] at hre2; simp at hre2
    have h2 : 1 + w ≠ 0 := fun h ↦ by rw [h, norm_zero] at h1w; linarith
    have h3 : (m : ℂ) ≠ 0 := by exact_mod_cast hm.ne'
    exact div_ne_zero (by simp [Real.pi_ne_zero]) (mul_ne_zero (pow_ne_zero _ h3)
      (div_ne_zero h1 h2))
  refine ⟨C, t₀, ht₀, fun t ht ↦ z10_norm_L ζ z α hβ ht, fun t ht htt ↦ ?_⟩
  exact (hA t ht htt).trans (mul_le_mul_of_nonneg_right (le_abs_self C) (by positivity))

/-- No root with `|w| < 1` at `α = ½`. -/
lemma z10_no_root_half {w : ℂ} (hw : w ^ 2 + w = cexp (-(2 * π * I * ((1 / 2 : ℝ) : ℂ)))) :
    ¬ ‖w‖ < 1 := by
  have e : cexp (-(2 * π * I * ((1 / 2 : ℝ) : ℂ))) = -1 := by
    rw [show -(2 * π * I * ((1 / 2 : ℝ) : ℂ)) = -(π * I) by push_cast; ring, Complex.exp_neg,
      Complex.exp_pi_mul_I]; norm_num
  rw [e] at hw
  have h3 : w ^ 3 = 1 := by linear_combination (w - 1) * hw
  have hn : ‖w‖ ^ 3 = 1 := by rw [← norm_pow, h3, norm_one]
  intro h
  have : ‖w‖ ^ 3 < 1 := pow_lt_one₀ (norm_nonneg _) h (by norm_num)
  linarith

/-- **Theorem 241 (b)** of v231. For odd `m`, `gcd(h, m) = 1`, `ζ = e^{2πih/m}`, `z = e^{2πia}`,
`α = m·a − N ∈ (−½, ½]`: `Φ*` (`z10_Phi`) is strictly decreasing on `[0, ½)` with
`Φ*(0) = π²/60` and one zero `a₀ ∈ (0, ½)` (`z10_a0`); `Re V_α(X*) = Φ*(|α|)`; for `|α| < a₀`
and `A ≠ 0`: `F = 𝔏(t)(1 + O(t))` and
`log|F| = Re V_α(X*)/(m²t) + ½·log(1/t) + log|(2π/(m²β))^{1/2}𝔤(y)A| + O(t)`; for
`|α| = a₀`: `F = O(t^{−1/2})`; for `a₀ < |α| ≤ ½`: `F = O(1)`.

[formalises: v231 Theorem 241 (b, with A ≠ 0 read as |𝔏| ≠ 0)]

Scope: `κ₁(m·a)` is `Re V_α(X*)/(4π²)` by the notation of v231, so `4π²κ₁(m·a)` is written
`Re V_α(X*)`; `𝔏(t)` is `z10_L` and `|(2π/(m²β))^{1/2}𝔤(y)A|` is `z10_cL`; `A ≠ 0` is stated as
`z10_cL ≠ 0` (the same, as `𝔤(y) ≠ 0` and `(2π/(m²β))^{1/2} ≠ 0`, but not shown here);
`F = 𝔏(1 + O(t))` as `|F − 𝔏| ≤ Ct|𝔏|`. The value `a₀ = 0.1073658418` is not formalised (only
`0 < a₀ < 9/20`), nor the limit `Φ*(½⁻) = −π²/3` of Lemma P302 (b) (only `Φ*(9/20) < 0`). -/
theorem theorem241_b {m h : ℕ} {ζ : ℂ} (hodd : Odd m) (hcop : h.Coprime m)
    (hζd : ζ = Complex.exp (2 * Real.pi * Complex.I * (h / m))) {a : ℝ} {N : ℤ}
    (hα1 : -(1 / 2) < m * a - N) (hα2 : m * a - N ≤ 1 / 2) :
    (StrictAntiOn z10_Phi (Ico 0 (1 / 2)) ∧ z10_Phi 0 = π ^ 2 / 60 ∧ 0 < z10_a0 ∧
      z10_a0 < 1 / 2 ∧ z10_Phi z10_a0 = 0) ∧
    (∀ w : ℂ, w ^ 2 + w = cexp (-(2 * π * I * ((m * a - N : ℝ) : ℂ))) → ‖w‖ < 1 →
      (z10_V (m * a - N) (z10_Xs w)).re = z10_Phi |m * a - N|) ∧
    (|m * a - N| < z10_a0 → ∀ w : ℂ, w ^ 2 + w = cexp (-(2 * π * I * ((m * a - N : ℝ) : ℂ))) →
      ‖w‖ < 1 → z10_cL m ζ (cexp (2 * π * I * a)) w ≠ 0 → ∃ C t₀ : ℝ, 0 < t₀ ∧
      ∀ t : ℝ, 0 < t → t ≤ t₀ →
        ‖Fz (cexp (2 * π * I * a)) (ζ * cexp (-(t : ℂ))) -
          z10_L m ζ (cexp (2 * π * I * a)) (m * a - N) w t‖ ≤
          C * t * ‖z10_L m ζ (cexp (2 * π * I * a)) (m * a - N) w t‖ ∧
        |Real.log ‖Fz (cexp (2 * π * I * a)) (ζ * cexp (-(t : ℂ)))‖ -
          ((z10_V (m * a - N) (z10_Xs w)).re / ((m : ℝ) ^ 2 * t) + 1 / 2 * Real.log (1 / t) +
            Real.log (z10_cL m ζ (cexp (2 * π * I * a)) w))| ≤ C * t) ∧
    (|m * a - N| = z10_a0 → ∃ C t₀ : ℝ, 0 < t₀ ∧ ∀ t : ℝ, 0 < t → t ≤ t₀ →
      ‖Fz (cexp (2 * π * I * a)) (ζ * cexp (-(t : ℂ)))‖ ≤ C / √t) ∧
    (z10_a0 < |m * a - N| → ∃ C t₀ : ℝ, 0 < t₀ ∧ ∀ t : ℝ, 0 < t → t ≤ t₀ →
      ‖Fz (cexp (2 * π * I * a)) (ζ * cexp (-(t : ℂ)))‖ ≤ C) := by
  have hm := hodd.pos
  have hζ : IsPrimitiveRoot ζ m :=
    hζd ▸ Complex.isPrimitiveRoot_exp_of_coprime h m hm.ne' hcop
  obtain ⟨hz, hzm⟩ := z10_z_facts m a N
  obtain ⟨ha0, ha1, ha2⟩ := z10_a0_spec
  set α : ℝ := m * a - N with hαd
  have hb1 : ∀ w : ℂ, w ^ 2 + w = cexp (-(2 * π * I * (α : ℂ))) → ‖w‖ < 1 →
      (z10_V α (z10_Xs w)).re = z10_Phi |α| := fun w hw hw1 ↦ by
    rcases lt_or_eq_of_le hα2 with h2 | h2
    · have hα : |α| < 1 / 2 := abs_lt.2 ⟨hα1, h2⟩
      rw [z10_Phi_eq hα hw hw1, z10_Phi_abs hα]
    · exact absurd hw1 (z10_no_root_half (by rw [← h2]; exact hw))
  refine ⟨⟨z10_Phi_strictAntiOn, z10_Phi_zero, ha0, by linarith, ha2⟩, hb1, ?_, ?_, ?_⟩
  · intro hlt w hw hw1 hc
    have hα : |α| < 1 / 2 := by linarith
    obtain ⟨C, t₀, ht₀, hL, hA⟩ := z10_hA hodd hζ hα hw hw1 hz hzm
    have hΦ : 0 < (z10_V α (z10_Xs w)).re := by
      rw [hb1 w hw hw1, ← z10_Phi_abs hα]; exact ((z10_Phi_sign hα).1).2 hlt
    exact z10_growth hm (lt_of_le_of_ne (norm_nonneg _) (Ne.symm hc)) hΦ ht₀ hL hA
  · intro heq
    have hα : |α| < 1 / 2 := by linarith
    obtain ⟨w, hw, hw1⟩ := z10_w_exists hα
    obtain ⟨C, t₀, ht₀, hL, hA⟩ := z10_hA hodd hζ hα hw hw1 hz hzm
    have hΦ : (z10_V α (z10_Xs w)).re = 0 := by
      rw [hb1 w hw hw1, ← z10_Phi_abs hα]; exact ((z10_Phi_sign hα).2.1).2 heq
    rw [hΦ] at hL hA
    exact z10_threshold ht₀ hL hA
  · intro hgt
    rcases lt_or_eq_of_le hα2 with h2 | h2
    · have hα : |α| < 1 / 2 := abs_lt.2 ⟨hα1, h2⟩
      obtain ⟨w, hw, hw1⟩ := z10_w_exists hα
      obtain ⟨C, t₀, ht₀, hL, hA⟩ := z10_hA hodd hζ hα hw hw1 hz hzm
      have hΦ : (z10_V α (z10_Xs w)).re < 0 := by
        rw [hb1 w hw hw1, ← z10_Phi_abs hα]; exact ((z10_Phi_sign hα).2.2).2 hgt
      exact z10_decay hm (norm_nonneg _) hΦ ht₀ hL hA
    · rw [h2] at hzm
      exact z10_half hodd hζ hz hzm

/-- **Theorem 241** of v231: parts (a) (`theorem241_a`) and (b) (`theorem241_b`).

[formalises: v231 Theorem 241 (a, and b with A ≠ 0 read as |𝔏| ≠ 0)]

Scope: as in `theorem241_a` and `theorem241_b`: `m` odd, `ζ = e^{2πih/m}`, `gcd(h, m) = 1`,
`z = e^{2πia}`, `α = m·a − N ∈ (−½, ½]`; (a) for `|α| < ½` and every root `w` of
`w² + w = e^{−2πiα}` with `|w| < 1` (at `α = ½` there is none, `z10_no_root_half`); the case
`z = 1` is also `theorem241_a_one` (real form). The numerical value of `a₀` and the limit
`Φ*(½⁻) = −π²/3` are not formalised (see `theorem241_b`). -/
theorem theorem241 {m h : ℕ} {ζ : ℂ} (hodd : Odd m) (hcop : h.Coprime m)
    (hζd : ζ = Complex.exp (2 * Real.pi * Complex.I * (h / m))) {a : ℝ} {N : ℤ}
    (hα1 : -(1 / 2) < m * a - N) (hα2 : m * a - N ≤ 1 / 2) :
    (|m * a - N| < 1 / 2 → ∀ w : ℂ, w ^ 2 + w = cexp (-(2 * π * I * ((m * a - N : ℝ) : ℂ))) →
      ‖w‖ < 1 → ∃ C t₀ : ℝ, 0 < t₀ ∧ ∀ t : ℝ, 0 < t → t ≤ t₀ →
        ‖Fz (cexp (2 * π * I * a)) (ζ * cexp (-(t : ℂ))) -
          z10_L m ζ (cexp (2 * π * I * a)) (m * a - N) w t‖ ≤
          C * (√t * Real.exp ((z10_V (m * a - N) (z10_Xs w)).re / ((m : ℝ) ^ 2 * t)) + 1)) ∧
    (StrictAntiOn z10_Phi (Ico 0 (1 / 2)) ∧ z10_Phi 0 = π ^ 2 / 60 ∧ 0 < z10_a0 ∧
      z10_a0 < 1 / 2 ∧ z10_Phi z10_a0 = 0) ∧
    (∀ w : ℂ, w ^ 2 + w = cexp (-(2 * π * I * ((m * a - N : ℝ) : ℂ))) → ‖w‖ < 1 →
      (z10_V (m * a - N) (z10_Xs w)).re = z10_Phi |m * a - N|) ∧
    (|m * a - N| < z10_a0 → ∀ w : ℂ, w ^ 2 + w = cexp (-(2 * π * I * ((m * a - N : ℝ) : ℂ))) →
      ‖w‖ < 1 → z10_cL m ζ (cexp (2 * π * I * a)) w ≠ 0 → ∃ C t₀ : ℝ, 0 < t₀ ∧
      ∀ t : ℝ, 0 < t → t ≤ t₀ →
        ‖Fz (cexp (2 * π * I * a)) (ζ * cexp (-(t : ℂ))) -
          z10_L m ζ (cexp (2 * π * I * a)) (m * a - N) w t‖ ≤
          C * t * ‖z10_L m ζ (cexp (2 * π * I * a)) (m * a - N) w t‖ ∧
        |Real.log ‖Fz (cexp (2 * π * I * a)) (ζ * cexp (-(t : ℂ)))‖ -
          ((z10_V (m * a - N) (z10_Xs w)).re / ((m : ℝ) ^ 2 * t) + 1 / 2 * Real.log (1 / t) +
            Real.log (z10_cL m ζ (cexp (2 * π * I * a)) w))| ≤ C * t) ∧
    (|m * a - N| = z10_a0 → ∃ C t₀ : ℝ, 0 < t₀ ∧ ∀ t : ℝ, 0 < t → t ≤ t₀ →
      ‖Fz (cexp (2 * π * I * a)) (ζ * cexp (-(t : ℂ)))‖ ≤ C / √t) ∧
    (z10_a0 < |m * a - N| → ∃ C t₀ : ℝ, 0 < t₀ ∧ ∀ t : ℝ, 0 < t → t ≤ t₀ →
      ‖Fz (cexp (2 * π * I * a)) (ζ * cexp (-(t : ℂ)))‖ ≤ C) :=
  ⟨fun hα _ hw hw1 ↦ theorem241_a hodd hcop hζd hα hw hw1,
    theorem241_b hodd hcop hζd hα1 hα2⟩

end MockTheta.Z10
