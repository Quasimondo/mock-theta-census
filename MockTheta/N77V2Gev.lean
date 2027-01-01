module

public import MockTheta.N77V2P396
public import QSeries.Analytic.TaylorBall
public import QSeries.Analytic.GevreyTail
import Mathlib.Tactic

/-!
# v283 Lemma P396 (3): Gevrey-1 remainder bounds for the continued Mordell integrals

`B̃_j = n77_v2_Bc j` (Lemma P396 (1)), `T_N(z) = Σ_{m<N} K_j^{(2m)}(0)z^{2m}/(2m)!` (`n77_v2_T`).

* `n77_v2_rem`: `|K_j(z) − T_N(z)| ≤ M₁(|z|/(π/8))^{2N}` on a sector `m|z| ≤ Re z`, from the
  Taylor bound on `|z| ≤ π/8` (`QSeries.Analytic.norm_sub_taylor_le_of_sphere` on the disc
  `|z| ≤ π/4`, odd terms zero) and Cauchy's estimates for `|z| ≥ π/8`;
* `n77_v2_p396_three`: **Lemma P396 (3)**, integrating against the Gaussian with the even moments
  `QSeries.Analytic.integral_Ioi_pow_two_mul_mul_exp_neg_mul_sq`;
* `n77_v2_p396`: **Lemma P396**.
-/

@[expose] public section

open Complex Set Filter Topology Metric MeasureTheory QSeries.Analytic
open scoped Real Nat

noncomputable section

namespace MockTheta.N77

/-- The even Taylor polynomial `T_N(z) = Σ_{m<N} K_j^{(2m)}(0)z^{2m}/(2m)!`. -/
def n77_v2_T (j : Fin 2) (N : ℕ) (z : ℂ) : ℂ :=
  ∑ m ∈ Finset.range N, iteratedDeriv (2 * m) (n77_v2_K j) 0 / ((2 * m)! : ℂ) * z ^ (2 * m)

lemma n77_v2_even_sum (j : Fin 2) (N : ℕ) (z : ℂ) :
    ∑ n ∈ Finset.range (2 * N), iteratedDeriv n (n77_v2_K j) 0 / (n ! : ℂ) * z ^ n =
      n77_v2_T j N z := by
  induction N with
  | zero => simp [n77_v2_T]
  | succ N ih =>
    rw [show 2 * (N + 1) = 2 * N + 1 + 1 by ring, Finset.sum_range_succ, Finset.sum_range_succ,
      ih, n77_v2_iteratedDeriv_K_odd, zero_div, zero_mul, add_zero, n77_v2_T, n77_v2_T,
      Finset.sum_range_succ]

lemma n77_v2_line_mem_U {α : ℝ} (hα : 0 < Real.cos α) (r : ℝ) :
    (r : ℂ) * cexp (α * I) ∈ n77_v2_U := by
  intro h
  have := n77_v2_re_eq_zero_of_den h
  rw [re_ofReal_mul, exp_ofReal_mul_I_re] at this
  rcases mul_eq_zero.1 this with h0 | h0
  · rw [h0] at h; simp at h; norm_num at h
  · linarith

/-- The remainder of the even Taylor polynomial on a sector. -/
lemma n77_v2_rem (j : Fin 2) {m0 : ℝ} (hm0 : 0 < m0) :
    ∃ M1, 0 ≤ M1 ∧ ∀ z : ℂ, m0 * ‖z‖ ≤ z.re → ∀ N : ℕ,
      ‖n77_v2_K j z - n77_v2_T j N z‖ ≤ M1 * (‖z‖ / (π / 8)) ^ (2 * N) := by
  have hπ := Real.pi_pos
  have hρ : (0 : ℝ) < π / 4 := by positivity
  have hD : DifferentiableOn ℂ (n77_v2_K j) (closedBall 0 (π / 4)) :=
    (n77_v2_K_diffOn j).mono fun z hz ↦ n77_v2_mem_U_ball (by simpa using hz)
  obtain ⟨B, hB⟩ := (isCompact_closedBall (0 : ℂ) (π / 4)).exists_bound_of_continuousOn
    hD.continuousOn
  have hB0 : 0 ≤ B := (norm_nonneg _).trans (hB 0 (mem_closedBall_self hρ.le))
  have hS : ∀ z ∈ sphere (0 : ℂ) (π / 4), ‖n77_v2_K j z‖ ≤ B := fun z hz ↦
    hB z (sphere_subset_closedBall hz)
  have hDc : DiffContOnCl ℂ (n77_v2_K j) (ball 0 (π / 4)) := by
    apply DifferentiableOn.diffContOnCl
    rw [closure_ball _ hρ.ne']; exact hD
  have hcau : ∀ n, ‖iteratedDeriv n (n77_v2_K j) 0‖ ≤ n ! * B / (π / 4) ^ n := fun n ↦
    Complex.norm_iteratedDeriv_le_of_forall_mem_sphere_norm_le n hρ hDc hS
  obtain ⟨C, hC0, hC⟩ := n77_v2_K_bdd j hm0
  refine ⟨2 * B + C + 4 / 3 * B, by positivity, fun z hz N ↦ ?_⟩
  set w := (‖z‖ / (π / 8)) ^ (2 * N) with hw_def
  have hw0 : 0 ≤ w := by positivity
  rcases le_or_gt ‖z‖ (π / 4 / 2) with hz2 | hz2
  · have h := norm_sub_taylor_le_of_sphere hρ hD hS (2 * N) hz2
    rw [n77_v2_even_sum] at h
    have hle : (‖z‖ / (π / 4)) ^ (2 * N) ≤ w :=
      pow_le_pow_left₀ (by positivity)
        (div_le_div_of_nonneg_left (norm_nonneg _) (by positivity) (by linarith)) _
    calc _ ≤ 2 * B * (‖z‖ / (π / 4)) ^ (2 * N) := h
      _ ≤ 2 * B * w := by gcongr
      _ ≤ _ := by nlinarith
  · set u := (‖z‖ / (π / 4)) ^ 2 with hu_def
    have hq : 1 / 2 ≤ ‖z‖ / (π / 4) := by rw [le_div_iff₀ hρ]; linarith
    have hu : 1 / 4 ≤ u := by rw [hu_def]; nlinarith
    have hw1 : 1 ≤ w := one_le_pow₀ (by rw [le_div_iff₀ (by positivity)]; linarith)
    have hwu : w = (u / (1 / 4)) ^ N := by
      rw [hw_def, hu_def, pow_mul]; congr 1; ring
    have hT : ‖n77_v2_T j N z‖ ≤ B * ∑ m ∈ Finset.range N, u ^ m := by
      unfold n77_v2_T
      rw [Finset.mul_sum]
      refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun m _ ↦ ?_)
      rw [norm_mul, norm_div, norm_pow, Complex.norm_natCast]
      have hf : (0 : ℝ) < ((2 * m)! : ℝ) := by positivity
      have h1 : ‖iteratedDeriv (2 * m) (n77_v2_K j) 0‖ / ((2 * m)! : ℝ) ≤
          B / (π / 4) ^ (2 * m) := by
        rw [div_le_iff₀ hf]
        calc _ ≤ _ := hcau (2 * m)
          _ = B / (π / 4) ^ (2 * m) * ((2 * m)! : ℝ) := by ring
      calc ‖iteratedDeriv (2 * m) (n77_v2_K j) 0‖ / ((2 * m)! : ℝ) * ‖z‖ ^ (2 * m)
          ≤ B / (π / 4) ^ (2 * m) * ‖z‖ ^ (2 * m) := mul_le_mul_of_nonneg_right h1 (by positivity)
        _ = B * u ^ m := by
          have key : ∀ ρ x : ℝ, B / ρ ^ (2 * m) * x ^ (2 * m) = B * ((x / ρ) ^ 2) ^ m :=
            fun ρ x ↦ by rw [← pow_mul, div_pow]; ring
          exact key _ _
    have hsum := sum_range_pow_le_of_le (by norm_num : (0 : ℝ) < 1 / 4) (by norm_num) hu N
    calc ‖n77_v2_K j z - n77_v2_T j N z‖ ≤ ‖n77_v2_K j z‖ + ‖n77_v2_T j N z‖ := norm_sub_le _ _
      _ ≤ C + B * ((u / (1 / 4)) ^ N / (1 - 1 / 4)) :=
          add_le_add (hC z hz) (hT.trans (mul_le_mul_of_nonneg_left hsum hB0))
      _ = C + 4 / 3 * B * w := by rw [hwu]; ring
      _ ≤ _ := by nlinarith

/-- `(2N)!/N! ≤ 4^N·N!`. -/
lemma n77_v2_fact_two_mul_le (N : ℕ) : ((2 * N)! : ℝ) / N ! ≤ 4 ^ N * N ! := by
  have h := Nat.choose_mul_factorial_mul_factorial (n := 2 * N) (k := N) (by omega)
  rw [show 2 * N - N = N by omega] at h
  have hc : (2 * N).choose N ≤ 4 ^ N := by
    rw [← Nat.centralBinom_eq_two_mul_choose]; exact Nat.centralBinom_le_four_pow N
  have hf : (0 : ℝ) < N ! := by positivity
  rw [div_le_iff₀ hf, ← h]
  push_cast
  have : ((2 * N).choose N : ℝ) ≤ 4 ^ N := by exact_mod_cast hc
  have h2 : (0 : ℝ) ≤ N ! * N ! := by positivity
  calc ((2 * N).choose N : ℝ) * N ! * N ! = ((2 * N).choose N : ℝ) * (N ! * N !) := by ring
    _ ≤ 4 ^ N * (N ! * N !) := mul_le_mul_of_nonneg_right this h2
    _ = _ := by ring

/-- **v283 Lemma P396 (3)**: for every `θ₀ ∈ (0, π)`, with `δ = (π − θ₀)/2` and
`r = (π/12)sin δ`, there is `M_δ > 0` such that for both `j`, all `t ∈ ℂ ∖ (−∞, 0]` with
`|arg t| ≤ θ₀` and all `N ≥ 0`, `|B_j(t) − Σ_{m<N} 2^m b_{j,m}t^m| ≤ M_δ·N!·(20|t|/(3r²))^N`.

Scope: `B_j` is the continuation `n77_v2_Bc j` of Lemma P396 (1). The proof uses the Taylor
bound of `K_j` on `|z| ≤ π/8` and Cauchy's estimates on `|z| = π/4` instead of Cauchy's
estimates on discs of radius `r` along the ray; this gives the bound with `π/8 ≥ r` in place of
`r`, which implies the stated one.
[formalises: v283 Lemma P396 (3)] -/
theorem n77_v2_p396_three {θ₀ : ℝ} (h0 : 0 < θ₀) (h1 : θ₀ < π) :
    ∃ M : ℝ, 0 < M ∧ ∀ j : Fin 2, ∀ t : ℂ, t ∈ slitPlane → |arg t| ≤ θ₀ → ∀ N : ℕ,
      ‖n77_v2_Bc j t - ∑ m ∈ Finset.range N, 2 ^ m * (n77_v2_b j m : ℂ) * t ^ m‖ ≤
        M * N ! * (20 * ‖t‖ / (3 * (π / 12 * Real.sin ((π - θ₀) / 2)) ^ 2)) ^ N := by
  have hπ := Real.pi_pos
  set m0 := Real.cos (θ₀ / 2)
  have hm0 : 0 < m0 := Real.cos_pos_of_mem_Ioo ⟨by linarith, by linarith⟩
  obtain ⟨A0, hA0, hR0⟩ := n77_v2_rem 0 hm0
  obtain ⟨A1, hA1, hR1⟩ := n77_v2_rem 1 hm0
  refine ⟨A0 + A1 + 1, by positivity, fun j t ht hθ N ↦ ?_⟩
  obtain ⟨M1, hM1, hR, hMle⟩ : ∃ M1, 0 ≤ M1 ∧ (∀ z : ℂ, m0 * ‖z‖ ≤ z.re → ∀ N : ℕ,
      ‖n77_v2_K j z - n77_v2_T j N z‖ ≤ M1 * (‖z‖ / (π / 8)) ^ (2 * N)) ∧
      M1 ≤ A0 + A1 + 1 := by
    fin_cases j
    · exact ⟨A0, hA0, hR0, by linarith⟩
    · exact ⟨A1, hA1, hR1, by linarith⟩
  have h0t := (mem_slitPlane_iff_arg.1 ht).2
  set s := ‖t‖ with hs_def
  have hs : 0 < s := norm_pos_iff.2 h0t
  set e := cexp ((arg t / 2 : ℝ) * I) with he_def
  set a := 3 / (20 * s) with ha_def
  have ha : 0 < a := by positivity
  set P := √(3 / (5 * π * s)) with hP_def
  have hP0 : 0 ≤ P := Real.sqrt_nonneg _
  have hφ : |arg t / 2| < π / 2 := by rw [abs_div, abs_two]; linarith
  have hcos : 0 < Real.cos (arg t / 2) := Real.cos_pos_of_mem_Ioo
    ⟨by linarith [neg_abs_le (arg t / 2)], by linarith [le_abs_self (arg t / 2)]⟩
  -- the Gaussian
  have hg : ∀ u : ℝ, cexp (-(3 * (u : ℂ) ^ 2 / (20 * (s : ℂ)))) =
      ((Real.exp (-a * u ^ 2) : ℝ) : ℂ) := by
    intro u; rw [ofReal_exp]; congr 1; rw [ha_def]; push_cast; ring
  have hz : ∀ u : ℝ, 0 ≤ u → m0 * ‖(u : ℂ) * e‖ ≤ ((u : ℂ) * e).re := by
    intro u hu
    rw [norm_mul, Complex.norm_real, he_def, Complex.norm_exp_ofReal_mul_I, mul_one,
      Real.norm_of_nonneg hu, re_ofReal_mul, exp_ofReal_mul_I_re]
    have : m0 ≤ Real.cos (arg t / 2) := by
      rw [← Real.cos_abs (arg t / 2)]
      exact Real.cos_le_cos_of_nonneg_of_le_pi (abs_nonneg _) (by linarith)
        (by rw [abs_div, abs_two]; linarith)
    nlinarith
  -- moments
  have hmomR : ∀ m : ℕ, P * ((2 * m)! / (m ! * (4 * a) ^ m) * (√π / (2 * √a))) =
      (2 * m)! / m ! * (5 * s / 3) ^ m := by
    intro m
    have hsa : 0 < √a := Real.sqrt_pos.2 ha
    have hPa : P * √π = 2 * √a := by
      calc P * √π = √(3 / (5 * π * s) * π) := (Real.sqrt_mul (by positivity) π).symm
        _ = √(4 * a) := by congr 1; rw [ha_def]; field_simp; ring
        _ = √4 * √a := Real.sqrt_mul (by norm_num) a
        _ = 2 * √a := by rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
    have h4a : 4 * a = (5 * s / 3)⁻¹ := by rw [ha_def]; field_simp; ring
    calc P * ((2 * m)! / (m ! * (4 * a) ^ m) * (√π / (2 * √a)))
        = (2 * m)! / (m ! * (4 * a) ^ m) * ((P * √π) / (2 * √a)) := by ring
      _ = (2 * m)! / (m ! * (4 * a) ^ m) := by rw [hPa, div_self (by positivity), mul_one]
      _ = _ := by rw [h4a, inv_pow]; field_simp
  have hint : ∀ k : ℕ, IntegrableOn (fun u : ℝ ↦ u ^ k * Real.exp (-a * u ^ 2)) (Ioi 0) := by
    intro k
    refine (integrableOn_rpow_mul_exp_neg_mul_sq ha (s := (k : ℝ))
      (by have := Nat.cast_nonneg (α := ℝ) k; linarith)).congr_fun (fun u _ ↦ ?_)
      measurableSet_Ioi
    simp only [Real.rpow_natCast]
  have hmom : ∀ m : ℕ, (P : ℂ) * ∫ u in Ioi (0 : ℝ), ((Real.exp (-a * u ^ 2) : ℝ) : ℂ) *
      (u : ℂ) ^ (2 * m) = (((2 * m)! / m ! * (5 * s / 3) ^ m : ℝ) : ℂ) := by
    intro m
    rw [← hmomR, ← integral_Ioi_pow_two_mul_mul_exp_neg_mul_sq ha m, ofReal_mul,
      ← integral_complex_ofReal]
    congr 1
    refine integral_congr_ae (Eventually.of_forall fun u ↦ ?_)
    simp only [ofReal_mul, ofReal_pow]; ring
  have hintC : ∀ k : ℕ, IntegrableOn (fun u : ℝ ↦ ((Real.exp (-a * u ^ 2) : ℝ) : ℂ) *
      (u : ℂ) ^ k) (Ioi 0) := by
    intro k
    refine ((hint k).ofReal (𝕜 := ℂ)).congr_fun (fun u _ ↦ ?_) measurableSet_Ioi
    change ((u ^ k * Real.exp (-a * u ^ 2) : ℝ) : ℂ) = _
    rw [ofReal_mul, ofReal_pow]; ring
  -- the polynomial part
  have hTsplit : ∀ u : ℝ, ((Real.exp (-a * u ^ 2) : ℝ) : ℂ) * n77_v2_T j N (u * e) =
      ∑ m ∈ Finset.range N, (iteratedDeriv (2 * m) (n77_v2_K j) 0 / ((2 * m)! : ℂ) *
        e ^ (2 * m)) * (((Real.exp (-a * u ^ 2) : ℝ) : ℂ) * (u : ℂ) ^ (2 * m)) := by
    intro u; unfold n77_v2_T; rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun m _ ↦ ?_; ring
  have hintT : IntegrableOn (fun u : ℝ ↦ ((Real.exp (-a * u ^ 2) : ℝ) : ℂ) *
      n77_v2_T j N (u * e)) (Ioi 0) := by
    simp_rw [hTsplit]
    exact integrable_finsetSum _ fun m _ ↦ (hintC (2 * m)).const_mul _
  have hte : (s : ℂ) * e ^ 2 = t := by
    rw [he_def, n77_v2_exp_half_sq]; exact norm_mul_exp_arg_mul_I t
  have hsumid : ∑ m ∈ Finset.range N, 2 ^ m * (n77_v2_b j m : ℂ) * t ^ m =
      (P : ℂ) * ∫ u in Ioi (0 : ℝ), ((Real.exp (-a * u ^ 2) : ℝ) : ℂ) * n77_v2_T j N (u * e) := by
    simp_rw [hTsplit]
    rw [integral_finsetSum _ fun m _ ↦ (hintC (2 * m)).const_mul _, Finset.mul_sum]
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    rw [integral_const_mul, mul_left_comm, hmom, ← (n77_v2_p396_two j m).1, ← hte]
    have hf1 : ((2 * m)! : ℂ) ≠ 0 := by exact_mod_cast (Nat.factorial_ne_zero _)
    have hf2 : (m ! : ℂ) ≠ 0 := by exact_mod_cast (Nat.factorial_ne_zero _)
    push_cast
    field_simp
    ring
  -- the kernel part
  obtain ⟨CK, hCK0, hCK⟩ := n77_v2_K_line_bdd j hφ
  have hKc : Continuous fun u : ℝ ↦ n77_v2_K j (u * e) :=
    (n77_v2_K_diffOn j).continuousOn.comp_continuous (by fun_prop)
      (n77_v2_line_mem_U hcos)
  have hintK : IntegrableOn (fun u : ℝ ↦ ((Real.exp (-a * u ^ 2) : ℝ) : ℂ) *
      n77_v2_K j (u * e)) (Ioi 0) := by
    refine Integrable.mono' (((integrable_exp_neg_mul_sq ha).const_mul CK).integrableOn)
      ((by fun_prop : Continuous fun u : ℝ ↦ ((Real.exp (-a * u ^ 2) : ℝ) : ℂ)).mul
        hKc).aestronglyMeasurable (Eventually.of_forall fun u ↦ ?_)
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le, mul_comm CK]
    exact mul_le_mul_of_nonneg_left (hCK u) (Real.exp_pos _).le
  have hBc : n77_v2_Bc j t = (P : ℂ) * ∫ u in Ioi (0 : ℝ), ((Real.exp (-a * u ^ 2) : ℝ) : ℂ) *
      n77_v2_K j (u * e) := by
    unfold n77_v2_Bc
    congr 1
    refine integral_congr_ae (Eventually.of_forall fun u ↦ ?_)
    simp only
    rw [hg]
  rw [hBc, hsumid, ← mul_sub, ← integral_sub hintK hintT]
  simp_rw [← mul_sub]
  -- the bound
  have hbd : IntegrableOn (fun u : ℝ ↦ M1 / (π / 8) ^ (2 * N) * (u ^ (2 * N) *
      Real.exp (-a * u ^ 2))) (Ioi 0) := (hint (2 * N)).const_mul _
  have hle : ‖∫ u in Ioi (0 : ℝ), ((Real.exp (-a * u ^ 2) : ℝ) : ℂ) *
      (n77_v2_K j (u * e) - n77_v2_T j N (u * e))‖ ≤
      ∫ u in Ioi (0 : ℝ), M1 / (π / 8) ^ (2 * N) * (u ^ (2 * N) * Real.exp (-a * u ^ 2)) := by
    refine norm_integral_le_of_norm_le hbd ((ae_restrict_iff' measurableSet_Ioi).2
      (Eventually.of_forall fun u hu ↦ ?_))
    have hu : 0 ≤ u := le_of_lt hu
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le]
    have h := hR _ (hz u hu) N
    rw [norm_mul, Complex.norm_real, he_def, Complex.norm_exp_ofReal_mul_I, mul_one,
      Real.norm_of_nonneg hu] at h
    calc Real.exp (-a * u ^ 2) * ‖n77_v2_K j (u * e) - n77_v2_T j N (u * e)‖
        ≤ Real.exp (-a * u ^ 2) * (M1 * (u / (π / 8)) ^ (2 * N)) :=
          mul_le_mul_of_nonneg_left h (Real.exp_pos _).le
      _ = _ := by rw [div_pow]; ring
  rw [integral_const_mul, integral_Ioi_pow_two_mul_mul_exp_neg_mul_sq ha N] at hle
  rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hP0]
  have hr0 : 0 < π / 12 * Real.sin ((π - θ₀) / 2) :=
    mul_pos (by positivity) (Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith))
  have hr1 : π / 12 * Real.sin ((π - θ₀) / 2) ≤ π / 8 := by
    have := Real.sin_le_one ((π - θ₀) / 2); nlinarith
  calc P * ‖∫ u in Ioi (0 : ℝ), ((Real.exp (-a * u ^ 2) : ℝ) : ℂ) *
        (n77_v2_K j (u * e) - n77_v2_T j N (u * e))‖
      ≤ P * (M1 / (π / 8) ^ (2 * N) * ((2 * N)! / (N ! * (4 * a) ^ N) * (√π / (2 * √a)))) :=
        mul_le_mul_of_nonneg_left hle hP0
    _ = M1 / (π / 8) ^ (2 * N) * ((2 * N)! / N ! * (5 * s / 3) ^ N) := by
        rw [← hmomR N]; ring
    _ ≤ M1 / (π / 8) ^ (2 * N) * (4 ^ N * N ! * (5 * s / 3) ^ N) := by
        gcongr; exact n77_v2_fact_two_mul_le N
    _ = M1 * N ! * (20 * s / (3 * (π / 8) ^ 2)) ^ N := by
        rw [pow_mul]
        generalize (π / 8) ^ 2 = X
        rw [show 20 * s / (3 * X) = 4 * (5 * s / 3) / X by ring, div_pow (4 * (5 * s / 3)) X N,
          mul_pow (4 : ℝ) (5 * s / 3) N]
        ring
    _ ≤ (A0 + A1 + 1) * N ! * (20 * s / (3 * (π / 12 * Real.sin ((π - θ₀) / 2)) ^ 2)) ^ N := by
        gcongr

/-- **v283 Lemma P396**: (1) the Gaussian form of `B_j` on `Re t > 0` and its continuation `B̃_j`
to `ℂ ∖ (−∞, 0]`, (2) `K_j^{(2m)}(0)/m!·(5/3)^m = 2^m b_{j,m}`, (3) the uniform Gevrey-1
remainder bounds of `B̃_j` on `|arg t| ≤ θ₀ < π`.

Scope: as in `n77_v2_p396_one`, `n77_v2_p396_two`, `n77_v2_p396_three`.
[formalises: v283 Lemma P396] -/
theorem n77_v2_p396 :
    (∀ j : Fin 2, (∀ t : ℂ, 0 < t.re → n77_v2_B j t = (3 / (5 * π * t)) ^ (1 / 2 : ℂ) *
      ∫ v in Ioi (0 : ℝ), cexp (-(3 * (v : ℂ) ^ 2 / (20 * t))) * n77_v2_K j v) ∧
      DifferentiableOn ℂ (n77_v2_Bc j) slitPlane ∧
      ∀ t : ℂ, 0 < t.re → n77_v2_Bc j t = n77_v2_B j t) ∧
    (∀ j : Fin 2, ∀ m : ℕ,
      iteratedDeriv (2 * m) (n77_v2_K j) 0 / m ! * (5 / 3) ^ m = 2 ^ m * (n77_v2_b j m : ℂ) ∧
      2 ^ m * (n77_v2_b j m : ℂ) = -(60 ^ m / (m ! * (2 * m + 1))) *
        ∑ a ∈ Finset.range 60, (n77_v2_chi j a : ℂ) *
          (((Polynomial.bernoulli (2 * m + 1)).eval ((a : ℚ) / 60) : ℚ) : ℂ)) ∧
    ∀ θ₀ : ℝ, 0 < θ₀ → θ₀ < π →
      ∃ M : ℝ, 0 < M ∧ ∀ j : Fin 2, ∀ t : ℂ, t ∈ slitPlane → |arg t| ≤ θ₀ → ∀ N : ℕ,
        ‖n77_v2_Bc j t - ∑ m ∈ Finset.range N, 2 ^ m * (n77_v2_b j m : ℂ) * t ^ m‖ ≤
          M * N ! * (20 * ‖t‖ / (3 * (π / 12 * Real.sin ((π - θ₀) / 2)) ^ 2)) ^ N :=
  ⟨n77_v2_p396_one, n77_v2_p396_two, fun _ h0 h1 ↦ n77_v2_p396_three h0 h1⟩

end MockTheta.N77
