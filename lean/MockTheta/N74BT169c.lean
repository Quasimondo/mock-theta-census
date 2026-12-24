module

public import MockTheta.N74BT169b
import Mathlib.Tactic

/-!
# v174 Theorem 169, part 3: the inner sums converge uniformly

`Φ(t, w) = Σ_m s₁^m·q^{(am²+dm)/2}e^{wm}/(−q)_m` at `q = e^{−t}`. For `a ≥ 1` and `w ≤ w₀ < log 2`
the terms are at most `ρ^m` with `ρ < 1` for `0 ≤ t ≤ t₁`; so `Φ` is continuous on the compact
set `[0, t₁] × [w₋, w₀]`, hence uniformly continuous, and `Φ(t, w) → Φ(0, w) = 1/(1 − s₁e^w/2)`
uniformly in `w` as `t → 0`.
-/

@[expose] public section

open Finset Complex Real Filter Topology Set

noncomputable section

namespace MockTheta.N74

open MockTheta.N55 MockTheta.N57 MockTheta.V189 MockTheta.K159 QSeries.Analytic

/-- `Φ(t, w) = Σ_m s₁^m·J(t, w, m)`. -/
def n74_b_Phi (s₁ : ℂ) (a d : ℤ) (t w : ℝ) : ℂ :=
  ∑' m : ℕ, s₁ ^ m * ((n74_b_J a d t w m : ℝ) : ℂ)

lemma n74_b_J_pos (a d : ℤ) (t w : ℝ) (m : ℕ) : 0 < n74_b_J a d t w m :=
  div_pos (Real.exp_pos _) (n74_b_P_pos t m)

lemma n74_b_J_succ (a d : ℤ) (t w : ℝ) (m : ℕ) :
    n74_b_J a d t w (m + 1) = n74_b_J a d t w m *
      (Real.exp (-(t * (a * (2 * m + 1) + d)) / 2 + w) / (1 + Real.exp (-t) ^ (m + 1))) := by
  simp only [n74_b_J, n74_b_P, prod_range_succ]
  rw [div_mul_div_comm, ← Real.exp_add]
  congr 2; push_cast; ring

/-- One factor is at most `e^{w}e^{(|d|/2 + 1)t}/2`. -/
lemma n74_b_factor_le {a d : ℤ} (ha : 0 < a) {t w : ℝ} (ht : 0 ≤ t) (m : ℕ) :
    Real.exp (-(t * (a * (2 * m + 1) + d)) / 2 + w) / (1 + Real.exp (-t) ^ (m + 1)) ≤
      Real.exp w * Real.exp ((|(d : ℝ)| / 2 + 1) * t) / 2 := by
  have har : (1 : ℝ) ≤ a := by exact_mod_cast ha
  set x := Real.exp (-t) ^ m
  have hx0 : 0 < x := by positivity
  have hx1 : x ≤ 1 := pow_le_one₀ (Real.exp_pos _).le (Real.exp_le_one_iff.2 (by linarith))
  have hxe : x = Real.exp (-(t * m)) := by
    simp only [x]; rw [← Real.exp_nat_mul]; congr 1; ring
  have hq : Real.exp (-t) ^ (m + 1) = Real.exp (-t) * x := by rw [pow_succ, mul_comm]
  rw [hq, div_le_iff₀ (by positivity)]
  have h1 : Real.exp (-(t * (a * (2 * m + 1) + d)) / 2 + w) ≤
      Real.exp w * Real.exp (|(d : ℝ)| / 2 * t) * x := by
    rw [hxe, ← Real.exp_add, ← Real.exp_add, Real.exp_le_exp]
    have : (0 : ℝ) ≤ t * m := by positivity
    have : t * m ≤ t * (a * (2 * m + 1)) / 2 := by
      have : (m : ℝ) ≤ a * (2 * m + 1) / 2 := by nlinarith
      nlinarith
    have : -(t * d) ≤ |(d : ℝ)| * t := by nlinarith [neg_abs_le (d : ℝ)]
    nlinarith
  have h2 : x * 2 * Real.exp (-t) ≤ 1 + Real.exp (-t) * x := by
    have : Real.exp (-t) ≤ 1 := Real.exp_le_one_iff.2 (by linarith)
    nlinarith
  have h3 : Real.exp ((|(d : ℝ)| / 2 + 1) * t) = Real.exp (|(d : ℝ)| / 2 * t) / Real.exp (-t) := by
    rw [← Real.exp_sub]; congr 1; ring
  rw [h3]
  calc Real.exp (-(t * (a * (2 * m + 1) + d)) / 2 + w)
      ≤ Real.exp w * Real.exp (|(d : ℝ)| / 2 * t) * x := h1
    _ = Real.exp w * (Real.exp (|(d : ℝ)| / 2 * t) / Real.exp (-t)) / 2 *
        (x * 2 * Real.exp (-t)) := by field_simp
    _ ≤ Real.exp w * (Real.exp (|(d : ℝ)| / 2 * t) / Real.exp (-t)) / 2 *
        (1 + Real.exp (-t) * x) := by gcongr

/-- `J(t, w, m) ≤ ρ^m` for `0 ≤ t ≤ t₁`, `w ≤ w₀`. -/
lemma n74_b_J_le {a d : ℤ} (ha : 0 < a) {t₁ w₀ ρ : ℝ}
    (hρ : Real.exp w₀ * Real.exp ((|(d : ℝ)| / 2 + 1) * t₁) / 2 ≤ ρ) {t w : ℝ} (ht : 0 ≤ t)
    (ht1 : t ≤ t₁) (hw : w ≤ w₀) (m : ℕ) : n74_b_J a d t w m ≤ ρ ^ m := by
  have hρ0 : 0 ≤ ρ := le_trans (by positivity) hρ
  induction m with
  | zero => simp [n74_b_J, n74_b_P]
  | succ m ih =>
    rw [n74_b_J_succ, pow_succ]
    refine mul_le_mul ih ((n74_b_factor_le ha ht m).trans (le_trans ?_ hρ))
      (div_nonneg (Real.exp_pos _).le (by positivity)) (pow_nonneg hρ0 _)
    gcongr

lemma n74_b_J_zero (a d : ℤ) (w : ℝ) (m : ℕ) :
    n74_b_J a d 0 w m = (Real.exp w / 2) ^ m := by
  simp only [n74_b_J, n74_b_P, neg_zero, Real.exp_zero, one_pow, zero_mul, neg_div, zero_div,
    neg_zero, zero_add]
  rw [prod_const, card_range, div_pow, ← Real.exp_nat_mul, mul_comm]; norm_num

lemma n74_b_Phi_zero {s₁ : ℂ} (hs₁ : s₁ = 1 ∨ s₁ = -1) (a d : ℤ) {w : ℝ}
    (hw : w < Real.log 2) :
    n74_b_Phi s₁ a d 0 w = 1 / (1 - s₁ * (Real.exp w / 2 : ℝ)) := by
  have hn : ‖s₁ * ((Real.exp w / 2 : ℝ) : ℂ)‖ < 1 := by
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
    have : ‖s₁‖ = 1 := by rcases hs₁ with rfl | rfl <;> simp
    rw [this, one_mul, div_lt_one two_pos]
    calc Real.exp w < Real.exp (Real.log 2) := Real.exp_lt_exp.2 hw
      _ = 2 := Real.exp_log two_pos
  rw [n74_b_Phi, one_div, ← tsum_geometric_of_norm_lt_one hn]
  refine tsum_congr fun m ↦ ?_
  rw [n74_b_J_zero, mul_pow]; push_cast; ring

/-- A choice of `t₁ ∈ (0, 1]` and `ρ < 1`. -/
lemma n74_b_choose_t1 (d : ℤ) {w₀ : ℝ} (hw₀ : w₀ < Real.log 2) :
    ∃ t₁ ρ : ℝ, 0 < t₁ ∧ t₁ ≤ 1 ∧ 0 < ρ ∧ ρ < 1 ∧
      Real.exp w₀ * Real.exp ((|(d : ℝ)| / 2 + 1) * t₁) / 2 ≤ ρ := by
  set γ := Real.exp w₀ / 2
  have hγ0 : 0 < γ := by positivity
  have hγ1 : γ < 1 := by
    rw [div_lt_one two_pos]
    calc Real.exp w₀ < Real.exp (Real.log 2) := Real.exp_lt_exp.2 hw₀
      _ = 2 := Real.exp_log two_pos
  set κ := |(d : ℝ)| / 2 + 1
  have hκ : 0 < κ := by positivity
  have hr : 1 < (1 + γ) / (2 * γ) := by rw [lt_div_iff₀ (by positivity)]; linarith
  set t₂ := Real.log ((1 + γ) / (2 * γ)) / κ
  have ht₂ : 0 < t₂ := div_pos (Real.log_pos hr) hκ
  refine ⟨min 1 t₂, (1 + γ) / 2, lt_min one_pos ht₂, min_le_left _ _, by positivity,
    by linarith, ?_⟩
  have h1 : Real.exp (κ * min 1 t₂) ≤ (1 + γ) / (2 * γ) := by
    calc Real.exp (κ * min 1 t₂) ≤ Real.exp (κ * t₂) :=
          Real.exp_le_exp.2 (mul_le_mul_of_nonneg_left (min_le_right _ _) hκ.le)
      _ = (1 + γ) / (2 * γ) := by
          simp only [t₂]; rw [mul_div_cancel₀ _ hκ.ne', Real.exp_log (by positivity)]
  calc Real.exp w₀ * Real.exp (κ * min 1 t₂) / 2 = γ * Real.exp (κ * min 1 t₂) := by
        simp only [γ]; ring
    _ ≤ γ * ((1 + γ) / (2 * γ)) := mul_le_mul_of_nonneg_left h1 hγ0.le
    _ = (1 + γ) / 2 := by field_simp

lemma n74_b_P_cont (m : ℕ) : Continuous (fun t : ℝ ↦ n74_b_P t m) := by
  unfold n74_b_P
  exact continuous_finsetProd _ fun i _ ↦ by fun_prop

/-- The uniform convergence `Φ(t, w) → 1/(1 − s₁e^w/2)` on `w ∈ [w₋, w₀]`, with the bound
`|Φ(t, w)| ≤ 1/(1 − ρ)` and the summability of the inner series. -/
lemma n74_b_Phi_unif {s₁ : ℂ} (hs₁ : s₁ = 1 ∨ s₁ = -1) {a : ℤ} (d : ℤ) (ha : 0 < a)
    {wl w₀ : ℝ} (hw₀ : w₀ < Real.log 2) :
    ∃ t₁ CI : ℝ, 0 < t₁ ∧ t₁ ≤ 1 ∧ 0 < CI ∧
      (∀ t w : ℝ, 0 ≤ t → t ≤ t₁ → w ≤ w₀ →
        Summable (fun m : ℕ ↦ s₁ ^ m * ((n74_b_J a d t w m : ℝ) : ℂ)) ∧
        ‖n74_b_Phi s₁ a d t w‖ ≤ CI) ∧
      ∀ η : ℝ, 0 < η → ∃ δ : ℝ, 0 < δ ∧ ∀ t w : ℝ, 0 < t → t < δ → wl ≤ w → w ≤ w₀ →
        ‖n74_b_Phi s₁ a d t w - 1 / (1 - s₁ * (Real.exp w / 2 : ℝ))‖ < η := by
  obtain ⟨t₁, ρ, ht₁, ht₁1, hρ0, hρ1, hρ⟩ := n74_b_choose_t1 d hw₀
  have hs : ∀ m : ℕ, ‖s₁ ^ m‖ = 1 := fun m ↦ by rcases hs₁ with rfl | rfl <;> simp
  have hgeo : Summable (fun m : ℕ ↦ ρ ^ m) := summable_geometric_of_lt_one hρ0.le hρ1
  have hnorm : ∀ t w : ℝ, 0 ≤ t → t ≤ t₁ → w ≤ w₀ → ∀ m : ℕ,
      ‖s₁ ^ m * ((n74_b_J a d t w m : ℝ) : ℂ)‖ ≤ ρ ^ m := by
    intro t w ht ht1 hw m
    rw [norm_mul, hs, one_mul, Complex.norm_real, Real.norm_of_nonneg (n74_b_J_pos a d t w m).le]
    exact n74_b_J_le ha hρ ht ht1 hw m
  refine ⟨t₁, (1 - ρ)⁻¹, ht₁, ht₁1, inv_pos.2 (by linarith), fun t w ht ht1 hw ↦ ?_, ?_⟩
  · have hsm : Summable (fun m : ℕ ↦ s₁ ^ m * ((n74_b_J a d t w m : ℝ) : ℂ)) :=
      Summable.of_norm_bounded hgeo (hnorm t w ht ht1 hw)
    refine ⟨hsm, ?_⟩
    rw [← tsum_geometric_of_lt_one hρ0.le hρ1, n74_b_Phi]
    exact tsum_of_norm_bounded hgeo.hasSum (hnorm t w ht ht1 hw)
  · intro η hη
    set X : Set (ℝ × ℝ) := Set.Icc 0 t₁ ×ˢ Set.Icc wl w₀
    have hX : IsCompact X := isCompact_Icc.prod isCompact_Icc
    have hcont : ContinuousOn (fun p : ℝ × ℝ ↦ n74_b_Phi s₁ a d p.1 p.2) X := by
      refine continuousOn_tsum (u := fun m ↦ ρ ^ m) (fun m ↦ ?_) hgeo ?_
      · refine Continuous.continuousOn ?_
        refine continuous_const.mul (Complex.continuous_ofReal.comp ?_)
        unfold n74_b_J
        refine Continuous.div (by fun_prop) ((n74_b_P_cont m).comp continuous_fst) fun p ↦
          (n74_b_P_pos _ _).ne'
      · rintro m ⟨t, w⟩ ⟨⟨ht, ht1⟩, ⟨-, hw⟩⟩
        exact hnorm t w ht ht1 hw m
    obtain ⟨δ, hδ, hδX⟩ := Metric.uniformContinuousOn_iff.1
      (hX.uniformContinuousOn_of_continuous hcont) η hη
    refine ⟨min δ t₁, lt_min hδ ht₁, fun t w ht htδ hwl hw ↦ ?_⟩
    have hw2 : w < Real.log 2 := lt_of_le_of_lt hw hw₀
    rw [← n74_b_Phi_zero hs₁ a d hw2, ← dist_eq_norm]
    refine hδX (t, w) ⟨⟨ht.le, (htδ.trans_le (min_le_right _ _)).le⟩, hwl, hw⟩ (0, w)
      ⟨⟨le_rfl, ht₁.le⟩, hwl, hw⟩ ?_
    rw [Prod.dist_eq, dist_self, Real.dist_eq, sub_zero, abs_of_pos ht, max_eq_left ht.le]
    exact htδ.trans_le (min_le_left _ _)

end MockTheta.N74
