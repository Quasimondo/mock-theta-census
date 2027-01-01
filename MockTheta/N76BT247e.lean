module

public import MockTheta.N76BT247d
import Mathlib.Tactic

/-!
# v236 Theorem 247: the three vertical integrals together

With `T = m²t`, `η = 1/(10T)`, `λ = log 2 + 2πiα` and the pieces of `n76_dec`
(`V = ∫_0^{c/T} F_z(½ + iy) dy`, `E₄ = ∫_{−η}^0 F_zK`, `E₅ = ∫_0^η F_z(K + 1)`):
`iV − iE₄ − iE₅ = F_{[m]}(z; ζ)e^λ/(1 − e^λ) + O(T(1 + e^{M₀/T}))`, for `0 < α ≤ ½`, `c > 0`
(`n76_vert_pos`, with `n76_lin`) and for `−½ ≤ α < 0`, `c < 0` (`n76_vert_neg`, with
`n76_lin2`). This is the evaluation of the three vertical integrals in the proof of Theorem 247
of v236 (there by Euler's partial fraction for `1/(2 sinh(λ/2))`).
-/

@[expose] public section

open Complex Finset Set Filter Topology MeasureTheory intervalIntegral
open scoped Real Interval

noncomputable section

namespace MockTheta.N76

open MockTheta.V231 MockTheta.V189 MockTheta.Z8 MockTheta.Z10 QSeries.Analytic

lemma n76_lam_re (α : ℝ) : (((Real.log 2 : ℝ) : ℂ) + 2 * π * I * α).re = Real.log 2 := by
  rw [Complex.add_re, Complex.ofReal_re, show (2 * π * I * (α : ℂ)).re = 0 by simp, add_zero]

lemma n76_lam_im (α : ℝ) : (((Real.log 2 : ℝ) : ℂ) + 2 * π * I * α).im = 2 * π * α := by
  rw [Complex.add_im, Complex.ofReal_im, show (2 * π * I * (α : ℂ)).im = 2 * π * α by simp,
    zero_add]

/-- `e^{−u/T}`-type bound: `e^{−(b/T)} ≤ (4/b²)T²`. -/
lemma n76_exp_div {b T : ℝ} (hb : 0 < b) (hT : 0 < T) :
    Real.exp (-(b / T)) ≤ 4 / b ^ 2 * T ^ 2 := by
  refine (z10_exp_neg_le_sq (by positivity)).trans_eq ?_
  field_simp

set_option maxHeartbeats 1000000 in
-- one context for the whole linear algebra of the pieces
/-- **The vertical pieces for `0 < α ≤ ½`** (height `0 < c ≤ 3`). -/
theorem n76_vert_pos {m : ℕ} (hodd : Odd m) {ζ : ℂ} (hζ : IsPrimitiveRoot ζ m) (z : ℂ)
    (hz : ‖z‖ = 1) {α : ℝ} (hα0 : 0 < α) (hα : α ≤ 1 / 2) {c M₀ c₀ : ℝ} (hc0 : 0 < c)
    (hc3 : c ≤ 3) (hc₀ : 0 < c₀) (hμ : 3 * c ^ 2 / 4 - 2 * π * α * c ≤ M₀ - c₀) :
    ∃ C t₀ : ℝ, 0 < t₀ ∧ ∀ t : ℝ, 0 < t → t ≤ t₀ →
      ‖I * (∫ y in (0 : ℝ)..(c / ((m : ℝ) ^ 2 * t)),
            z10_F m ζ t z α (((1 / 2 : ℝ) : ℂ) + y * I)) -
          I * (∫ y in (-(1 / (10 * ((m : ℝ) ^ 2 * t))))..0,
            z10_F m ζ t z α (((1 / 2 : ℝ) : ℂ) + y * I) * sumKer (((1 / 2 : ℝ) : ℂ) + y * I)) -
          I * (∫ y in (0 : ℝ)..(1 / (10 * ((m : ℝ) ^ 2 * t))),
            z10_F m ζ t z α (((1 / 2 : ℝ) : ℂ) + y * I) *
              (sumKer (((1 / 2 : ℝ) : ℂ) + y * I) + 1)) -
          n76_Fm m ζ z * (cexp (((Real.log 2 : ℝ) : ℂ) + 2 * π * I * α) /
            (1 - cexp (((Real.log 2 : ℝ) : ℂ) + 2 * π * I * α)))‖ ≤
        C * ((m : ℝ) ^ 2 * t) * (1 + Real.exp (M₀ / ((m : ℝ) ^ 2 * t))) := by
  have hm := hodd.pos
  have hm2 : (0 : ℝ) < (m : ℝ) ^ 2 := by positivity
  have hπ := Real.pi_gt_three
  obtain ⟨Cd, td, htd, hd⟩ := n76_vdiff hodd hζ z hz (α := α) (by rw [abs_of_pos hα0]; exact hα)
    hα0.ne' (c := c) (by positivity) (by rw [abs_of_pos hc0]; exact hc3) hc₀ hμ
  set Fm := n76_Fm m ζ z with hFmd
  set F0 := ‖Fm‖ with hF0d
  have hF0 : 0 ≤ F0 := norm_nonneg _
  set m₀ := min (1 / 10 : ℝ) c with hm₀d
  have hm₀ : 0 < m₀ := lt_min (by norm_num) hc0
  set K1 := 32 * F0 / (2 * π * α * m₀) ^ 2 with hK1d
  set K2 := 1600 * F0 / (π * α) ^ 2 with hK2d
  have hK1 : 0 ≤ K1 := by positivity
  have hK2 : 0 ≤ K2 := by positivity
  refine ⟨3 * |Cd| + K1 + K2, min td (1 / (2 * (m : ℝ) ^ 2)), lt_min htd (by positivity),
    fun t ht htt ↦ ?_⟩
  have htd' : t ≤ td := htt.trans (min_le_left _ _)
  have htm : t ≤ 1 / (2 * (m : ℝ) ^ 2) := htt.trans (min_le_right _ _)
  obtain ⟨hd1, hd2, hd3⟩ := hd t ht htd'
  set T := (m : ℝ) ^ 2 * t with hTd
  have hT : 0 < T := by positivity
  have hT2 : T ≤ 1 / 2 := by
    rw [le_div_iff₀ (by positivity)] at htm; rw [hTd]; linarith
  set E := Real.exp (M₀ / T) with hEd
  have hE : 0 < E := Real.exp_pos _
  set η := 1 / (10 * T) with hηd
  have hη : 0 < η := by positivity
  set lam : ℂ := ((Real.log 2 : ℝ) : ℂ) + 2 * π * I * α with hlamd
  obtain ⟨hl2, hl1⟩ := n76_lam_facts α
  rw [← hlamd] at hl2 hl1
  have hl : cexp lam ≠ 1 := fun h ↦ by rw [h, norm_one] at hl2; norm_num at hl2
  -- continuity
  have hFc := n76_cont_F hm hζ.pow_eq_one ht z α
  have hKc := n76_cont_ker
  have hEc : Continuous fun y : ℝ ↦ cexp (lam * (((1 / 2 : ℝ) : ℂ) + y * I)) := by fun_prop
  have hFlc : Continuous fun y : ℝ ↦ Fm * cexp (lam * (((1 / 2 : ℝ) : ℂ) + y * I)) := by
    fun_prop
  -- the differences
  rw [intervalIntegral.integral_sub (hFc.intervalIntegrable _ _)
    (hFlc.intervalIntegrable _ _)] at hd1
  simp only [sub_mul] at hd2 hd3
  have hFK : Continuous fun y : ℝ ↦ z10_F m ζ t z α (((1 / 2 : ℝ) : ℂ) + y * I) *
      sumKer (((1 / 2 : ℝ) : ℂ) + y * I) := hFc.mul hKc
  have hFlK : Continuous fun y : ℝ ↦ Fm * cexp (lam * (((1 / 2 : ℝ) : ℂ) + y * I)) *
      sumKer (((1 / 2 : ℝ) : ℂ) + y * I) := hFlc.mul hKc
  have hFK1 : Continuous fun y : ℝ ↦ z10_F m ζ t z α (((1 / 2 : ℝ) : ℂ) + y * I) *
      (sumKer (((1 / 2 : ℝ) : ℂ) + y * I) + 1) := hFc.mul (hKc.add continuous_const)
  have hFlK1 : Continuous fun y : ℝ ↦ Fm * cexp (lam * (((1 / 2 : ℝ) : ℂ) + y * I)) *
      (sumKer (((1 / 2 : ℝ) : ℂ) + y * I) + 1) := hFlc.mul (hKc.add continuous_const)
  rw [intervalIntegral.integral_sub (hFK.intervalIntegrable _ _)
    (hFlK.intervalIntegrable _ _)] at hd2
  rw [intervalIntegral.integral_sub (hFK1.intervalIntegrable _ _)
    (hFlK1.intervalIntegrable _ _)] at hd3
  -- the linear identities
  have h1 : (∫ y in (0 : ℝ)..(c / T), Fm * cexp (lam * (((1 / 2 : ℝ) : ℂ) + y * I))) =
      (∫ y in (0 : ℝ)..η, Fm * cexp (lam * (((1 / 2 : ℝ) : ℂ) + y * I))) +
        ∫ y in η..(c / T), Fm * cexp (lam * (((1 / 2 : ℝ) : ℂ) + y * I)) :=
    (intervalIntegral.integral_add_adjacent_intervals (hFlc.intervalIntegrable _ _)
      (hFlc.intervalIntegrable _ _)).symm
  have h3 : (∫ y in (0 : ℝ)..η, Fm * cexp (lam * (((1 / 2 : ℝ) : ℂ) + y * I)) *
      (sumKer (((1 / 2 : ℝ) : ℂ) + y * I) + 1)) =
      (∫ y in (0 : ℝ)..η, Fm * cexp (lam * (((1 / 2 : ℝ) : ℂ) + y * I)) *
        sumKer (((1 / 2 : ℝ) : ℂ) + y * I)) +
      ∫ y in (0 : ℝ)..η, Fm * cexp (lam * (((1 / 2 : ℝ) : ℂ) + y * I)) := by
    rw [← intervalIntegral.integral_add (hFlK.intervalIntegrable _ _)
      (hFlc.intervalIntegrable _ _)]
    exact intervalIntegral.integral_congr fun y _ ↦ by ring
  have h2 : (∫ y in (-η)..0, Fm * cexp (lam * (((1 / 2 : ℝ) : ℂ) + y * I)) *
      sumKer (((1 / 2 : ℝ) : ℂ) + y * I)) +
      (∫ y in (0 : ℝ)..η, Fm * cexp (lam * (((1 / 2 : ℝ) : ℂ) + y * I)) *
        sumKer (((1 / 2 : ℝ) : ℂ) + y * I)) =
      Fm * ∫ y in (-η)..η, cexp (lam * (((1 / 2 : ℝ) : ℂ) + y * I)) *
        sumKer (((1 / 2 : ℝ) : ℂ) + y * I) := by
    rw [intervalIntegral.integral_add_adjacent_intervals (hFlK.intervalIntegrable _ _)
      (hFlK.intervalIntegrable _ _), ← intervalIntegral.integral_const_mul]
    exact intervalIntegral.integral_congr fun y _ ↦ by ring
  have h4 := n76_lin hl hη
  set S := (∫ x : ℝ in (1 / 2 : ℝ)..(3 / 2), cexp (lam * (x + (-η : ℝ) * I)) *
      sumKer (x + (-η : ℝ) * I)) -
    ∫ x : ℝ in (1 / 2 : ℝ)..(3 / 2), cexp (lam * (x + η * I)) * sumKer (x + η * I) with hSd
  set V := ∫ y in (0 : ℝ)..(c / T), z10_F m ζ t z α (((1 / 2 : ℝ) : ℂ) + y * I)
  set E4 := ∫ y in (-η)..0, z10_F m ζ t z α (((1 / 2 : ℝ) : ℂ) + y * I) *
    sumKer (((1 / 2 : ℝ) : ℂ) + y * I)
  set E5 := ∫ y in (0 : ℝ)..η, z10_F m ζ t z α (((1 / 2 : ℝ) : ℂ) + y * I) *
    (sumKer (((1 / 2 : ℝ) : ℂ) + y * I) + 1)
  set L1 := ∫ y in (0 : ℝ)..(c / T), Fm * cexp (lam * (((1 / 2 : ℝ) : ℂ) + y * I))
  set L2 := ∫ y in (-η)..0, Fm * cexp (lam * (((1 / 2 : ℝ) : ℂ) + y * I)) *
    sumKer (((1 / 2 : ℝ) : ℂ) + y * I)
  set L3 := ∫ y in (0 : ℝ)..η, Fm * cexp (lam * (((1 / 2 : ℝ) : ℂ) + y * I)) *
    (sumKer (((1 / 2 : ℝ) : ℂ) + y * I) + 1)
  set Lt := ∫ y in η..(c / T), Fm * cexp (lam * (((1 / 2 : ℝ) : ℂ) + y * I))
  set Lk := ∫ y in (-η)..η, cexp (lam * (((1 / 2 : ℝ) : ℂ) + y * I)) *
    sumKer (((1 / 2 : ℝ) : ℂ) + y * I)
  have key : I * V - I * E4 - I * E5 - Fm * (cexp lam / (1 - cexp lam)) =
      I * (V - L1) - I * (E4 - L2) - I * (E5 - L3) + I * Lt + Fm * (S / (cexp lam - 1)) := by
    linear_combination I * h1 - I * h3 - I * h2 + Fm * h4
  rw [key]
  -- the bounds
  have bt : ‖Lt‖ ≤ K1 * T := by
    have hp : α * m₀ / T ≤ α * η := by
      have : m₀ / T ≤ η := by
        change m₀ / T ≤ 1 / (10 * T)
        rw [div_le_div_iff₀ hT (by positivity)]
        nlinarith [min_le_left (1 / 10 : ℝ) c]
      calc α * m₀ / T = α * (m₀ / T) := by ring
        _ ≤ α * η := by gcongr
    have hq : α * m₀ / T ≤ α * (c / T) := by
      rw [mul_div_assoc]; gcongr; exact min_le_right _ _
    refine (n76_Fl_int Fm hp hq).trans ?_
    have hl : |c / T - η| ≤ 4 / T := by
      have h1 : c / T ≤ 3 / T := div_le_div_of_nonneg_right hc3 hT.le
      have h2 : η ≤ 4 / T := by
        change 1 / (10 * T) ≤ 4 / T
        rw [div_le_div_iff₀ (by positivity) hT]; nlinarith
      have h3 : 3 / T ≤ 4 / T := div_le_div_of_nonneg_right (by norm_num) hT.le
      have h4 : 0 ≤ c / T := by positivity
      exact abs_le.2 ⟨by linarith, by linarith⟩
    have he := n76_exp_div (b := 2 * π * α * m₀) (by positivity) hT
    calc 2 * F0 * Real.exp (-(2 * π * (α * m₀ / T))) * |c / T - η| ≤
        2 * F0 * (4 / (2 * π * α * m₀) ^ 2 * T ^ 2) * (4 / T) := by
          gcongr
          rw [show -(2 * π * (α * m₀ / T)) = -(2 * π * α * m₀ / T) by ring]; exact he
      _ = K1 * T := by simp only [K1]; field_simp; ring
  have bs : ‖Fm * (S / (cexp lam - 1))‖ ≤ K2 * T := by
    have hsb := n76_side_bounds (lam := lam) (by rw [hlamd, n76_lam_re]) (ε := 2 * π * α)
      (by rw [hlamd, n76_lam_im]) (by rw [hlamd, n76_lam_im]; nlinarith)
      (η := η) (by
        change 1 ≤ 2 * π * (1 / (10 * T))
        rw [show 2 * π * (1 / (10 * T)) = π / (5 * T) by ring, le_div_iff₀ (by positivity)]
        nlinarith)
    have hS : ‖S‖ ≤ 16 * Real.exp (-(2 * π * α * η)) := by
      refine (norm_sub_le _ _).trans ?_; linarith [hsb.1, hsb.2]
    have he := n76_exp_div (b := π * α / 5) (by positivity) hT
    have e : 2 * π * α * η = π * α / 5 / T := by rw [hηd]; field_simp; ring
    rw [e] at hS
    rw [norm_mul, norm_div]
    calc F0 * (‖S‖ / ‖cexp lam - 1‖) ≤ F0 * (‖S‖ / 1) := by gcongr
      _ ≤ F0 * (16 * (4 / (π * α / 5) ^ 2 * T ^ 2)) := by
          rw [div_one]; gcongr; exact hS.trans (by gcongr)
      _ = K2 * T * T := by simp only [K2]; field_simp; ring
      _ ≤ K2 * T * 1 := by gcongr; linarith
      _ = K2 * T := mul_one _
  have n1 : ‖I * (V - L1)‖ ≤ |Cd| * T * (1 + E) := by
    rw [norm_mul, Complex.norm_I, one_mul]
    exact hd1.trans (by gcongr; exact le_abs_self _)
  have n2 : ‖I * (E4 - L2)‖ ≤ |Cd| * T * (1 + E) := by
    rw [norm_mul, Complex.norm_I, one_mul]
    refine hd2.trans ?_
    have : Cd * T ≤ |Cd| * T := by gcongr; exact le_abs_self _
    have h0 : 0 ≤ |Cd| * T * E := by positivity
    have e : |Cd| * T * (1 + E) = |Cd| * T + |Cd| * T * E := by ring
    linarith
  have n3 : ‖I * (E5 - L3)‖ ≤ |Cd| * T * (1 + E) := by
    rw [norm_mul, Complex.norm_I, one_mul]
    refine hd3.trans ?_
    have : Cd * T ≤ |Cd| * T := by gcongr; exact le_abs_self _
    have h0 : 0 ≤ |Cd| * T * E := by positivity
    have e : |Cd| * T * (1 + E) = |Cd| * T + |Cd| * T * E := by ring
    linarith
  have n4 : ‖I * Lt‖ ≤ K1 * T := by rw [norm_mul, Complex.norm_I, one_mul]; exact bt
  have t1 := norm_add_le (I * (V - L1) - I * (E4 - L2) - I * (E5 - L3) + I * Lt)
    (Fm * (S / (cexp lam - 1)))
  have t2 := norm_add_le (I * (V - L1) - I * (E4 - L2) - I * (E5 - L3)) (I * Lt)
  have t3 := norm_sub_le (I * (V - L1) - I * (E4 - L2)) (I * (E5 - L3))
  have t4 := norm_sub_le (I * (V - L1)) (I * (E4 - L2))
  have hKE : 0 ≤ (K1 + K2) * T * E := by positivity
  have e : (3 * |Cd| + K1 + K2) * T * (1 + E) =
      3 * (|Cd| * T * (1 + E)) + K1 * T + K2 * T + (K1 + K2) * T * E := by ring
  rw [e]
  linarith

set_option maxHeartbeats 1000000 in
-- one context for the whole linear algebra of the pieces
/-- **The vertical pieces for `−½ ≤ α < 0`** (height `−3 ≤ c < 0`). -/
theorem n76_vert_neg {m : ℕ} (hodd : Odd m) {ζ : ℂ} (hζ : IsPrimitiveRoot ζ m) (z : ℂ)
    (hz : ‖z‖ = 1) {α : ℝ} (hα0 : α < 0) (hα : -(1 / 2) ≤ α) {c M₀ c₀ : ℝ} (hc0 : c < 0)
    (hc3 : -3 ≤ c) (hc₀ : 0 < c₀) (hμ : 3 * c ^ 2 / 4 - 2 * π * α * c ≤ M₀ - c₀) :
    ∃ C t₀ : ℝ, 0 < t₀ ∧ ∀ t : ℝ, 0 < t → t ≤ t₀ →
      ‖I * (∫ y in (0 : ℝ)..(c / ((m : ℝ) ^ 2 * t)),
            z10_F m ζ t z α (((1 / 2 : ℝ) : ℂ) + y * I)) -
          I * (∫ y in (-(1 / (10 * ((m : ℝ) ^ 2 * t))))..0,
            z10_F m ζ t z α (((1 / 2 : ℝ) : ℂ) + y * I) * sumKer (((1 / 2 : ℝ) : ℂ) + y * I)) -
          I * (∫ y in (0 : ℝ)..(1 / (10 * ((m : ℝ) ^ 2 * t))),
            z10_F m ζ t z α (((1 / 2 : ℝ) : ℂ) + y * I) *
              (sumKer (((1 / 2 : ℝ) : ℂ) + y * I) + 1)) -
          n76_Fm m ζ z * (cexp (((Real.log 2 : ℝ) : ℂ) + 2 * π * I * α) /
            (1 - cexp (((Real.log 2 : ℝ) : ℂ) + 2 * π * I * α)))‖ ≤
        C * ((m : ℝ) ^ 2 * t) * (1 + Real.exp (M₀ / ((m : ℝ) ^ 2 * t))) := by
  have hm := hodd.pos
  have hm2 : (0 : ℝ) < (m : ℝ) ^ 2 := by positivity
  have hπ := Real.pi_gt_three
  obtain ⟨Cd, td, htd, hd⟩ := n76_vdiff hodd hζ z hz (α := α) (by rw [abs_of_neg hα0]; linarith)
    hα0.ne (c := c) (mul_pos_of_neg_of_neg hα0 hc0) (by rw [abs_of_neg hc0]; linarith) hc₀ hμ
  set Fm := n76_Fm m ζ z with hFmd
  set F0 := ‖Fm‖ with hF0d
  have hF0 : 0 ≤ F0 := norm_nonneg _
  set m₀ := min (1 / 10 : ℝ) (-c) with hm₀d
  have hm₀ : 0 < m₀ := lt_min (by norm_num) (by linarith)
  have ha : 0 < -α := by linarith
  set K1 := 32 * F0 / (2 * π * (-α) * m₀) ^ 2 with hK1d
  set K2 := 6400 * F0 / (π * (-α)) ^ 2 with hK2d
  have hK1 : 0 ≤ K1 := by positivity
  have hK2 : 0 ≤ K2 := by positivity
  refine ⟨3 * |Cd| + K1 + K2, min td (1 / (2 * (m : ℝ) ^ 2)), lt_min htd (by positivity),
    fun t ht htt ↦ ?_⟩
  have htd' : t ≤ td := htt.trans (min_le_left _ _)
  have htm : t ≤ 1 / (2 * (m : ℝ) ^ 2) := htt.trans (min_le_right _ _)
  obtain ⟨hd1, hd2, hd3⟩ := hd t ht htd'
  set T := (m : ℝ) ^ 2 * t with hTd
  have hT : 0 < T := by positivity
  have hT2 : T ≤ 1 / 2 := by
    rw [le_div_iff₀ (by positivity)] at htm; rw [hTd]; linarith
  set E := Real.exp (M₀ / T) with hEd
  have hE : 0 < E := Real.exp_pos _
  set η := 1 / (10 * T) with hηd
  have hη : 0 < η := by positivity
  set lam : ℂ := ((Real.log 2 : ℝ) : ℂ) + 2 * π * I * α with hlamd
  obtain ⟨hl2, hl1⟩ := n76_lam_facts α
  obtain ⟨hn2, hn1⟩ := n76_lam_facts_neg α
  rw [← hlamd] at hl2 hl1 hn2 hn1
  have hl : cexp lam ≠ 1 := fun h ↦ by rw [h, norm_one] at hl2; norm_num at hl2
  -- continuity
  have hFc := n76_cont_F hm hζ.pow_eq_one ht z α
  have hKc := n76_cont_ker
  have hEc : Continuous fun y : ℝ ↦ cexp (lam * (((1 / 2 : ℝ) : ℂ) + y * I)) := by fun_prop
  have hFlc : Continuous fun y : ℝ ↦ Fm * cexp (lam * (((1 / 2 : ℝ) : ℂ) + y * I)) := by
    fun_prop
  -- the differences
  rw [intervalIntegral.integral_sub (hFc.intervalIntegrable _ _)
    (hFlc.intervalIntegrable _ _)] at hd1
  simp only [sub_mul] at hd2 hd3
  have hFK : Continuous fun y : ℝ ↦ z10_F m ζ t z α (((1 / 2 : ℝ) : ℂ) + y * I) *
      sumKer (((1 / 2 : ℝ) : ℂ) + y * I) := hFc.mul hKc
  have hFlK : Continuous fun y : ℝ ↦ Fm * cexp (lam * (((1 / 2 : ℝ) : ℂ) + y * I)) *
      sumKer (((1 / 2 : ℝ) : ℂ) + y * I) := hFlc.mul hKc
  have hFK1 : Continuous fun y : ℝ ↦ z10_F m ζ t z α (((1 / 2 : ℝ) : ℂ) + y * I) *
      (sumKer (((1 / 2 : ℝ) : ℂ) + y * I) + 1) := hFc.mul (hKc.add continuous_const)
  have hFlK1 : Continuous fun y : ℝ ↦ Fm * cexp (lam * (((1 / 2 : ℝ) : ℂ) + y * I)) *
      (sumKer (((1 / 2 : ℝ) : ℂ) + y * I) + 1) := hFlc.mul (hKc.add continuous_const)
  rw [intervalIntegral.integral_sub (hFK.intervalIntegrable _ _)
    (hFlK.intervalIntegrable _ _)] at hd2
  rw [intervalIntegral.integral_sub (hFK1.intervalIntegrable _ _)
    (hFlK1.intervalIntegrable _ _)] at hd3
  -- the linear identities
  have g1 : (∫ y in (-η)..0, Fm * cexp (lam * (((1 / 2 : ℝ) : ℂ) + y * I)) *
      (sumKer (((1 / 2 : ℝ) : ℂ) + y * I) + 1)) =
      (∫ y in (-η)..0, Fm * cexp (lam * (((1 / 2 : ℝ) : ℂ) + y * I)) *
        sumKer (((1 / 2 : ℝ) : ℂ) + y * I)) +
      ∫ y in (-η)..0, Fm * cexp (lam * (((1 / 2 : ℝ) : ℂ) + y * I)) := by
    rw [← intervalIntegral.integral_add (hFlK.intervalIntegrable _ _)
      (hFlc.intervalIntegrable _ _)]
    exact intervalIntegral.integral_congr fun y _ ↦ by ring
  have g2 : (∫ y in (-η)..(c / T), Fm * cexp (lam * (((1 / 2 : ℝ) : ℂ) + y * I))) =
      (∫ y in (-η)..0, Fm * cexp (lam * (((1 / 2 : ℝ) : ℂ) + y * I))) +
        ∫ y in (0 : ℝ)..(c / T), Fm * cexp (lam * (((1 / 2 : ℝ) : ℂ) + y * I)) :=
    (intervalIntegral.integral_add_adjacent_intervals (hFlc.intervalIntegrable _ _)
      (hFlc.intervalIntegrable _ _)).symm
  have g3 : (∫ y in (-η)..0, Fm * cexp (lam * (((1 / 2 : ℝ) : ℂ) + y * I)) *
      (sumKer (((1 / 2 : ℝ) : ℂ) + y * I) + 1)) +
      (∫ y in (0 : ℝ)..η, Fm * cexp (lam * (((1 / 2 : ℝ) : ℂ) + y * I)) *
        (sumKer (((1 / 2 : ℝ) : ℂ) + y * I) + 1)) =
      Fm * ∫ y in (-η)..η, cexp (lam * (((1 / 2 : ℝ) : ℂ) + y * I)) *
        (sumKer (((1 / 2 : ℝ) : ℂ) + y * I) + 1) := by
    rw [intervalIntegral.integral_add_adjacent_intervals (hFlK1.intervalIntegrable _ _)
      (hFlK1.intervalIntegrable _ _), ← intervalIntegral.integral_const_mul]
    exact intervalIntegral.integral_congr fun y _ ↦ by ring
  have g4 := n76_lin2 hl hη
  set S := (∫ x : ℝ in (1 / 2 : ℝ)..(3 / 2), cexp (-lam * (x + (-η : ℝ) * I)) *
      sumKer (x + (-η : ℝ) * I)) -
    ∫ x : ℝ in (1 / 2 : ℝ)..(3 / 2), cexp (-lam * (x + η * I)) * sumKer (x + η * I) with hSd
  set V := ∫ y in (0 : ℝ)..(c / T), z10_F m ζ t z α (((1 / 2 : ℝ) : ℂ) + y * I)
  set E4 := ∫ y in (-η)..0, z10_F m ζ t z α (((1 / 2 : ℝ) : ℂ) + y * I) *
    sumKer (((1 / 2 : ℝ) : ℂ) + y * I)
  set E5 := ∫ y in (0 : ℝ)..η, z10_F m ζ t z α (((1 / 2 : ℝ) : ℂ) + y * I) *
    (sumKer (((1 / 2 : ℝ) : ℂ) + y * I) + 1)
  set L1 := ∫ y in (0 : ℝ)..(c / T), Fm * cexp (lam * (((1 / 2 : ℝ) : ℂ) + y * I))
  set L2 := ∫ y in (-η)..0, Fm * cexp (lam * (((1 / 2 : ℝ) : ℂ) + y * I)) *
    sumKer (((1 / 2 : ℝ) : ℂ) + y * I)
  set L3 := ∫ y in (0 : ℝ)..η, Fm * cexp (lam * (((1 / 2 : ℝ) : ℂ) + y * I)) *
    (sumKer (((1 / 2 : ℝ) : ℂ) + y * I) + 1)
  set Lt := ∫ y in (-η)..(c / T), Fm * cexp (lam * (((1 / 2 : ℝ) : ℂ) + y * I))
  have key : I * V - I * E4 - I * E5 - Fm * (cexp lam / (1 - cexp lam)) =
      I * (V - L1) - I * (E4 - L2) - I * (E5 - L3) + I * Lt -
        Fm * (cexp lam * (S / (cexp (-lam) - 1))) := by
    linear_combination (-I) * g2 + I * g1 - I * g3 + Fm * g4
  rw [key]
  -- the bounds
  have bt : ‖Lt‖ ≤ K1 * T := by
    have hp : -α * m₀ / T ≤ α * -η := by
      have : m₀ / T ≤ η := by
        change m₀ / T ≤ 1 / (10 * T)
        rw [div_le_div_iff₀ hT (by positivity)]
        nlinarith [min_le_left (1 / 10 : ℝ) (-c)]
      calc -α * m₀ / T = -α * (m₀ / T) := by ring
        _ ≤ -α * η := by gcongr
        _ = α * -η := by ring
    have hq : -α * m₀ / T ≤ α * (c / T) := by
      calc -α * m₀ / T = -α * (m₀ / T) := by ring
        _ ≤ -α * (-c / T) := by gcongr; exact min_le_right _ _
        _ = α * (c / T) := by ring
    refine (n76_Fl_int Fm hp hq).trans ?_
    have hl : |c / T - -η| ≤ 4 / T := by
      have h1 : -3 / T ≤ c / T := div_le_div_of_nonneg_right hc3 hT.le
      have h2 : η ≤ 4 / T := by
        change 1 / (10 * T) ≤ 4 / T
        rw [div_le_div_iff₀ (by positivity) hT]; nlinarith
      have h3 : -3 / T = -(3 / T) := by ring
      have h3' : 3 / T ≤ 4 / T := div_le_div_of_nonneg_right (by norm_num) hT.le
      have h4 : c / T ≤ 0 := div_nonpos_of_nonpos_of_nonneg hc0.le hT.le
      exact abs_le.2 ⟨by linarith, by linarith⟩
    have he := n76_exp_div (b := 2 * π * (-α) * m₀) (by positivity) hT
    calc 2 * F0 * Real.exp (-(2 * π * (-α * m₀ / T))) * |c / T - -η| ≤
        2 * F0 * (4 / (2 * π * (-α) * m₀) ^ 2 * T ^ 2) * (4 / T) := by
          gcongr
          rw [show -(2 * π * (-α * m₀ / T)) = -(2 * π * (-α) * m₀ / T) by ring]; exact he
      _ = K1 * T := by simp only [K1]; field_simp; ring
  have bs : ‖Fm * (cexp lam * (S / (cexp (-lam) - 1)))‖ ≤ K2 * T := by
    have hre : (-lam).re ≤ Real.log 2 := by
      rw [Complex.neg_re, hlamd, n76_lam_re]
      linarith [Real.log_pos (by norm_num : (1 : ℝ) < 2)]
    have him : (-lam).im = 2 * π * (-α) := by rw [Complex.neg_im, hlamd, n76_lam_im]; ring
    have hsb := n76_side_bounds (lam := -lam) hre (ε := 2 * π * (-α))
      (by rw [him]) (by rw [him]; nlinarith)
      (η := η) (by
        change 1 ≤ 2 * π * (1 / (10 * T))
        rw [show 2 * π * (1 / (10 * T)) = π / (5 * T) by ring, le_div_iff₀ (by positivity)]
        nlinarith)
    have hS : ‖S‖ ≤ 16 * Real.exp (-(2 * π * (-α) * η)) := by
      refine (norm_sub_le _ _).trans ?_; linarith [hsb.1, hsb.2]
    have he := n76_exp_div (b := π * (-α) / 5) (by positivity) hT
    have e : 2 * π * (-α) * η = π * (-α) / 5 / T := by rw [hηd]; field_simp; ring
    rw [e] at hS
    rw [norm_mul, norm_mul, norm_div, hl2]
    calc F0 * (2 * (‖S‖ / ‖cexp (-lam) - 1‖)) ≤ F0 * (2 * (‖S‖ / (1 / 2))) := by gcongr
      _ ≤ F0 * (2 * ((16 * (4 / (π * (-α) / 5) ^ 2 * T ^ 2)) / (1 / 2))) := by
          gcongr; exact hS.trans (by gcongr)
      _ = K2 * T * T := by simp only [K2]; field_simp; ring
      _ ≤ K2 * T * 1 := by gcongr; linarith
      _ = K2 * T := mul_one _
  have n1 : ‖I * (V - L1)‖ ≤ |Cd| * T * (1 + E) := by
    rw [norm_mul, Complex.norm_I, one_mul]
    exact hd1.trans (by gcongr; exact le_abs_self _)
  have n2 : ‖I * (E4 - L2)‖ ≤ |Cd| * T * (1 + E) := by
    rw [norm_mul, Complex.norm_I, one_mul]
    refine hd2.trans ?_
    have : Cd * T ≤ |Cd| * T := by gcongr; exact le_abs_self _
    have h0 : 0 ≤ |Cd| * T * E := by positivity
    have e : |Cd| * T * (1 + E) = |Cd| * T + |Cd| * T * E := by ring
    linarith
  have n3 : ‖I * (E5 - L3)‖ ≤ |Cd| * T * (1 + E) := by
    rw [norm_mul, Complex.norm_I, one_mul]
    refine hd3.trans ?_
    have : Cd * T ≤ |Cd| * T := by gcongr; exact le_abs_self _
    have h0 : 0 ≤ |Cd| * T * E := by positivity
    have e : |Cd| * T * (1 + E) = |Cd| * T + |Cd| * T * E := by ring
    linarith
  have n4 : ‖I * Lt‖ ≤ K1 * T := by rw [norm_mul, Complex.norm_I, one_mul]; exact bt
  have t1 := norm_sub_le (I * (V - L1) - I * (E4 - L2) - I * (E5 - L3) + I * Lt)
    (Fm * (cexp lam * (S / (cexp (-lam) - 1))))
  have t2 := norm_add_le (I * (V - L1) - I * (E4 - L2) - I * (E5 - L3)) (I * Lt)
  have t3 := norm_sub_le (I * (V - L1) - I * (E4 - L2)) (I * (E5 - L3))
  have t4 := norm_sub_le (I * (V - L1)) (I * (E4 - L2))
  have hKE : 0 ≤ (K1 + K2) * T * E := by positivity
  have e : (3 * |Cd| + K1 + K2) * T * (1 + E) =
      3 * (|Cd| * T * (1 + E)) + K1 * T + K2 * T + (K1 + K2) * T * E := by ring
  rw [e]
  linarith

end MockTheta.N76
