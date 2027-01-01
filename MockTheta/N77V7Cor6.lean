module

public import MockTheta.N77V7Lim
public import MockTheta.N77YRK2
import Mathlib.Tactic

/-!
# Statement (R) of v99 Corollary 6 at `ξ = 1` for every `k`, and the corollary at `ζ = 1`

For `1 ≤ ℓ ≤ k`: `F₁(k, ℓ; ρ) → 1 = F₁(k, ℓ; 1)` and `F₃(k, ℓ; ρ) → −ℓ = F₃(k, ℓ; 1)` as
`ρ → 1⁻` (`n77_v7_R1_int`, `n77_v7_R3_int`; the finite sums at `ξ = 1` are `H₀(k, ℓ; 0; 1) = 1`
and `−H₁(k, ℓ; 1; 1) = −ℓ`, the latter from the Bailey pair of Lemma 3.1 of the paper). With the
argument of `N73.n73f_corollary6`, which uses (R) only at the root `ζ⁻¹`, this gives v99
Corollary 6 at `ζ = 1` (`w₀ ∈ ℤ`) for every `k` (`n77_v7_corollary6_int`).
-/

@[expose] public section

open Complex Filter Topology Finset QSeries.Analytic MockTheta.N60 MockTheta.N65 MockTheta.N73
open scoped Real QTheory

noncomputable section

namespace MockTheta.N77

/-! ## The finite sums at `ξ = 1` -/

lemma n77_v7_cs_zero (x : ℂ) (ℓ : ℕ) (r i c : ℕ) :
    N6.n6_t278_cs (N6.n6_t278_facH x 0) 0 ℓ 0 (fun m c ↦ qChoose x (0 - m + c) (0 - m)) r i 0 c =
      1 := by
  induction r generalizing i c with
  | zero => simp [N6.n6_t278_cs, qChoose_zero]
  | succ r ih =>
    simp only [N6.n6_t278_cs, Icc_self, sum_singleton, zero_le, ite_true, ih, mul_one,
      N6.n6_t278_facH]
    simp [qChoose_zero]

lemma n77_v7_H0 (x : ℂ) (k ℓ : ℕ) : N6.n6_t278_H x k ℓ 0 0 = 1 :=
  n77_v7_cs_zero x ℓ (k - 1) 0 0

/-- `H₁(k, ℓ; 1; ρ) = ρ^k(ρ^{−ℓ} − 1)/(1 − ρ)` for `0 < ρ < 1` (Bailey pair of Lemma 3.1). -/
lemma n77_v7_H1_real {k ℓ : ℕ} (h1 : 1 ≤ ℓ) (h2 : ℓ ≤ k) {ρ : ℝ} (h0 : 0 < ρ) (hρ : ρ < 1) :
    N6.n6_t278_H (ρ : ℂ) k ℓ 1 1 = ((ρ ^ k * (ρ⁻¹ ^ ℓ - 1) / (1 - ρ) : ℝ) : ℂ) := by
  have hq0 : (ρ : ℂ) ≠ 0 := by exact_mod_cast h0.ne'
  have hq : ‖(ρ : ℂ)‖ < 1 := by rw [Complex.norm_real, Real.norm_of_nonneg h0.le]; exact hρ
  have hpair := N75.n75_n_lemma31one k ℓ h1 h2 (ρ : ℂ) hq0 hq 1 le_rfl
  have hin := n77_v7_inner3 h2 ρ 1
  have hh0 : n77_v7_h k ℓ ρ 0 = ρ⁻¹ ^ ℓ - 1 := by simp [n77_v7_h, n77_v7_Em, n77_v7_Ep]
  simp only [range_one, sum_singleton, pow_zero, one_mul, hh0] at hin
  have hne1 := n77_v7_q_ne h0 hρ 1 one_pos
  have hne2 := n77_v7_q_ne h0 hρ 2 two_pos
  rw [pow_one] at hne1
  have ha0 : N75.n75_l_alpha1 (ρ : ℂ) k ℓ 0 = 0 := by simp [N75.n75_l_alpha1]
  simp only [Nat.cast_one] at hin
  rw [hpair, sum_range_succ, sum_range_succ, sum_range_zero, ha0, zero_div, zero_add,
    zero_add, N75.n75_l_alpha1, Nat.cast_one, hin]
  simp only [qPochhammer, Nat.sub_self, range_zero, prod_empty, prod_range_succ, one_mul,
    pow_zero, pow_one, mul_one, one_pow]
  rw [Nat.add_sub_cancel]
  have hne1' : (1 : ℂ) - ρ * ρ ≠ 0 := by rw [← sq]; exact hne2
  push_cast
  field_simp

lemma n77_v7_H1 {k ℓ : ℕ} (h1 : 1 ≤ ℓ) (h2 : ℓ ≤ k) : N6.n6_t278_H (1 : ℂ) k ℓ 1 1 = ℓ := by
  have hc : Tendsto (fun ρ : ℝ ↦ N6.n6_t278_H (ρ : ℂ) k ℓ 1 1) (𝓝[<] 1)
      (𝓝 (N6.n6_t278_H ((1 : ℝ) : ℂ) k ℓ 1 1)) :=
    ((n77_yy_H_cont k ℓ 1 1).tendsto _ |>.comp (continuous_ofReal.tendsto 1)).mono_left
      nhdsWithin_le_nhds
  have hg : Tendsto (fun ρ : ℝ ↦ ((ρ ^ k * ρ⁻¹ ^ ℓ * ∑ i ∈ range ℓ, ρ ^ i : ℝ) : ℂ)) (𝓝[<] 1)
      (𝓝 (((1 : ℝ) ^ k * (1 : ℝ)⁻¹ ^ ℓ * ∑ i ∈ range ℓ, (1 : ℝ) ^ i : ℝ) : ℂ)) := by
    have : ContinuousAt (fun ρ : ℝ ↦ ((ρ ^ k * ρ⁻¹ ^ ℓ * ∑ i ∈ range ℓ, ρ ^ i : ℝ) : ℂ)) 1 := by
      have : ContinuousAt (fun ρ : ℝ ↦ ρ⁻¹) 1 := continuousAt_inv₀ one_ne_zero
      fun_prop
    exact this.tendsto.mono_left nhdsWithin_le_nhds
  have heq : (fun ρ : ℝ ↦ N6.n6_t278_H (ρ : ℂ) k ℓ 1 1) =ᶠ[𝓝[<] 1]
      fun ρ : ℝ ↦ ((ρ ^ k * ρ⁻¹ ^ ℓ * ∑ i ∈ range ℓ, ρ ^ i : ℝ) : ℂ) := by
    filter_upwards [eventually_Ioo_one] with ρ ⟨h0, hρ⟩
    rw [n77_v7_H1_real h1 h2 h0 hρ]
    congr 1
    have hg := geom_sum_mul_neg ρ ℓ
    have hne : 1 - ρ ≠ 0 := by linarith
    rw [div_eq_iff hne, mul_assoc, hg, mul_sub, mul_one, mul_sub, mul_one, mul_assoc,
      ← mul_pow, inv_mul_cancel₀ h0.ne', one_pow, mul_one]
  have := tendsto_nhds_unique (hc.congr' heq) hg
  simpa using this

lemma n77_v7_F1fin_one (k ℓ : ℕ) : n77_xx_F1fin k ℓ 1 = 1 := by
  simp [n77_xx_F1fin, n77_v7_H0]

lemma n77_v7_F3fin_one {k ℓ : ℕ} (h1 : 1 ≤ ℓ) (h2 : ℓ ≤ k) : n77_xx_F3fin k ℓ 1 = -ℓ := by
  simp [n77_xx_F3fin, n77_v7_H1 h1 h2]

/-! ## (R) at `ξ = 1` -/

lemma n77_v7_exp_int (x₀ : ℤ) : cexp (2 * π * I * ((x₀ : ℚ) : ℂ)) = 1 := by
  rw [show 2 * π * I * ((x₀ : ℚ) : ℂ) = x₀ * (2 * π * I) by push_cast; ring]
  exact Complex.exp_int_mul_two_pi_mul_I x₀

/-- **(R) for `F₁(k, ℓ; q)` at `ξ = 1`**: `F₁(k, ℓ; ρ) → F₁(k, ℓ; 1) = 1` as `ρ → 1⁻`. -/
theorem n77_v7_R1_int {k ℓ : ℕ} (h1 : 1 ≤ ℓ) (h2 : ℓ ≤ k) (x₀ : ℤ) :
    Tendsto (fun ρ : ℝ ↦ n77_xx_F1 k ℓ ((ρ : ℂ) * cexp (2 * π * I * ((x₀ : ℚ) : ℂ))))
      (𝓝[<] 1) (𝓝 (n77_xx_F1fin k ℓ (cexp (2 * π * I * ((x₀ : ℚ) : ℂ))))) := by
  rw [n77_v7_exp_int, n77_v7_F1fin_one]
  have h := (continuous_ofReal.tendsto _).comp (n77_v7_lim1 (k := k) h2)
  rw [ofReal_one] at h
  refine h.congr' ?_
  filter_upwards [eventually_Ioo_one] with ρ ⟨h0, hρ⟩
  rw [mul_one, n77_v7_F1_real h1 h2 h0 hρ]; rfl

/-- **(R) for `F₃(k, ℓ; q)` at `ξ = 1`**: `F₃(k, ℓ; ρ) → F₃(k, ℓ; 1) = −ℓ` as `ρ → 1⁻`. -/
theorem n77_v7_R3_int {k ℓ : ℕ} (h1 : 1 ≤ ℓ) (h2 : ℓ ≤ k) (x₀ : ℤ) :
    Tendsto (fun ρ : ℝ ↦ n77_xx_F3 k ℓ ((ρ : ℂ) * cexp (2 * π * I * ((x₀ : ℚ) : ℂ))))
      (𝓝[<] 1) (𝓝 (n77_xx_F3fin k ℓ (cexp (2 * π * I * ((x₀ : ℚ) : ℂ))))) := by
  rw [n77_v7_exp_int, n77_v7_F3fin_one h1 h2]
  have h := (continuous_ofReal.tendsto _).comp (n77_v7_lim3 (k := k) h2)
  rw [ofReal_neg, ofReal_natCast] at h
  refine h.congr' ?_
  filter_upwards [eventually_Ioo_one] with ρ ⟨h0, hρ⟩
  rw [mul_one, n77_v7_F3_real h1 h2 h0 hρ]; rfl

/-! ## The corollary at `ζ = 1` -/

/-- `N73.n73f_corollary6` with (R) only at the root `e(−w₀) = ζ⁻¹` (the only one its proof
uses). -/
theorem n77_v7_cor6_at {k : ℕ} (x : Fin (k + 1) × Fin k) (s : ℂ) (f c : ℂ → ℂ)
    (hP : ∀ z : ℂ, 0 < z.im → ∑' n, n73f_gp k (n73f_cls k x) z n =
      s * (cexp (2 * π * I * z * n73f_kap k x) * f (cexp (2 * π * I * z))))
    (w₀ : ℚ)
    (hR : Tendsto (fun ρ : ℝ ↦ f ((ρ : ℂ) * cexp (2 * π * I * ((-w₀ : ℚ) : ℂ)))) (𝓝[<] 1)
      (𝓝 (c (cexp (2 * π * I * ((-w₀ : ℚ) : ℂ)))))) (K : ℝ) :
    Tendsto (fun w ↦ cexp (2 * π * I * w * n73f_kap k x) * n73f_Nminus k (n73f_cls k x) w)
      (𝓝[ntCone K w₀ ∩ {w | 0 < w.im}] ((w₀ : ℝ) : ℂ))
      (𝓝 (-(s * c (cexp (2 * π * I * (w₀ : ℂ)))⁻¹))) := by
  set x₀ : ℚ := -w₀
  obtain ⟨ℓ, hℓ⟩ := (n73f_theorem109 (k := k)).2.2.2 x₀
  have hp : Tendsto (fun s : ℝ ↦ (x₀ : ℂ) + s * I) (𝓝[>] 0)
      (𝓝[ntCone 0 x₀] ((x₀ : ℝ) : ℂ)) := by
    have := (n73f_path x₀).mono_right (nhdsWithin_mono _ Set.inter_subset_left)
    simpa using this
  have hrad := (n73f_radial_gen x₀ f hR (n73f_kap k x)).const_mul s
  have hup : (fun s' : ℝ ↦ s * (cexp (2 * π * I * ((x₀ : ℂ) + s' * I) * n73f_kap k x) *
      f (cexp (2 * π * I * ((x₀ : ℂ) + s' * I))))) =ᶠ[𝓝[>] 0]
      fun s' ↦ n65fF (n73f_kap k) (n73f_AU k) (1 / 2) x ((x₀ : ℂ) + s' * I) := by
    filter_upwards [self_mem_nhdsWithin] with s' hs'
    have hz : 0 < ((x₀ : ℂ) + s' * I).im := by simpa using hs'
    rw [n73f_theorem109.1 x _ hz, hP _ hz]
  have e := tendsto_nhds_unique ((hℓ x 0).comp hp) (hrad.congr' hup)
  have hlim := e ▸ hℓ x K
  have hn := n73f_neg_cone w₀ K
  have hξ : cexp (2 * π * I * ((x₀ : ℚ) : ℂ)) = (cexp (2 * π * I * (w₀ : ℂ)))⁻¹ := by
    rw [← Complex.exp_neg]; congr 1; simp only [x₀]; push_cast; ring
  rw [hξ] at hlim
  have hc : Tendsto (fun w ↦ cexp (2 * π * I * w * n73f_kap k x))
      (𝓝[ntCone K w₀ ∩ {w | 0 < w.im}] ((w₀ : ℝ) : ℂ))
      (𝓝 (cexp (2 * π * I * (w₀ : ℂ) * n73f_kap k x))) := by
    have h : Continuous fun w : ℂ ↦ cexp (2 * π * I * w * n73f_kap k x) := by fun_prop
    have := h.tendsto ((w₀ : ℝ) : ℂ)
    rw [ofReal_ratCast] at this
    exact this.mono_left nhdsWithin_le_nhds
  have hup2 : ∀ᶠ w in 𝓝[ntCone K w₀ ∩ {w | 0 < w.im}] ((w₀ : ℝ) : ℂ),
      -(cexp (2 * π * I * w * n73f_kap k x) * n65fF (n73f_kap k) (n73f_AU k) (1 / 2) x (-w)) =
        cexp (2 * π * I * w * n73f_kap k x) * n73f_Nminus k (n73f_cls k x) w := by
    filter_upwards [eventually_nhdsWithin_of_forall fun w (hw : w ∈ ntCone K w₀ ∩ _) ↦ hw.2]
      with w hw
    have hz : (-w).im < 0 := by simpa using hw
    rw [n73f_theorem109.2.1 x _ hz, n73f_Nminus]; ring
  refine ((hc.mul (hlim.comp hn)).neg.congr' hup2).trans ?_
  have hE : cexp (2 * π * I * (w₀ : ℂ) * n73f_kap k x) *
      cexp (2 * π * I * ((x₀ : ℚ) : ℂ) * n73f_kap k x) = 1 := by
    rw [← Complex.exp_add, ← Complex.exp_zero]; congr 1; simp only [x₀]; push_cast; ring
  refine le_of_eq (congrArg _ ?_)
  linear_combination (-(s * c (cexp (2 * π * I * (w₀ : ℂ)))⁻¹)) * hE

/-- **v99 Corollary 6 at `ζ = 1`, for every `k`**: for `1 ≤ ℓ ≤ k` and `w₀ ∈ ℤ`, as
`Q = e(w) → 1` with `w → w₀` inside every cone in the upper half-plane:
`Q^{Q(a)}·N_a^−(Q) → −F₁(k, ℓ; 1) = −1` for `(α, β) = (2k + 1, 2k − 2ℓ + 1)` and
`Q^{Q(a)}·N_a^−(Q) → +F₃(k, ℓ; 1) = −ℓ` for `(α, β) = (1, 2k − 2ℓ + 1)`, with `F_j(k, ℓ; 1)` the
finite sums (`n77_v7_F1fin_one`, `n77_v7_F3fin_one`).

Scope: every `k ≥ 1`, but only at the root of unity `ζ = 1`; (P) is `n77_xx_P1`, `n77_xx_P3` and
(R) at `ξ = 1` is `n77_v7_R1_int`, `n77_v7_R3_int` (the Hecke-type double sums of Bailey's lemma,
whose inner alternating sums have convex terms, not Tannery's theorem); (R) at the other roots of
unity is not formalised for `k ≥ 7`; `N_a^−` and the cone filter are those of
`N73.n73f_corollary6`.
[formalises: v99 Corollary 6 (ζ = 1)] -/
theorem n77_v7_corollary6_int (k ℓ : ℕ) (h1 : 1 ≤ ℓ) (h2 : ℓ ≤ k) (w₀ : ℤ) (K : ℝ) :
    Tendsto (fun w ↦ cexp (2 * π * I * w * n73f_kap k (n77_xx_i1 k ℓ h1 h2)) *
        n73f_Nminus k (n73f_cls k (n77_xx_i1 k ℓ h1 h2)) w)
      (𝓝[ntCone K (w₀ : ℚ) ∩ {w | 0 < w.im}] (((w₀ : ℚ) : ℝ) : ℂ))
      (𝓝 (-n77_xx_F1fin k ℓ (cexp (2 * π * I * ((w₀ : ℚ) : ℂ)))⁻¹)) ∧
    Tendsto (fun w ↦ cexp (2 * π * I * w * n73f_kap k (n77_xx_i3 k ℓ h1 h2)) *
        n73f_Nminus k (n73f_cls k (n77_xx_i3 k ℓ h1 h2)) w)
      (𝓝[ntCone K (w₀ : ℚ) ∩ {w | 0 < w.im}] (((w₀ : ℚ) : ℝ) : ℂ))
      (𝓝 (n77_xx_F3fin k ℓ (cexp (2 * π * I * ((w₀ : ℚ) : ℂ)))⁻¹)) := by
  have hw : ((-(w₀ : ℚ) : ℚ)) = ((-w₀ : ℤ) : ℚ) := by push_cast; ring
  constructor
  · have h := n77_v7_cor6_at (n77_xx_i1 k ℓ h1 h2) 1 (n77_xx_F1 k ℓ) (n77_xx_F1fin k ℓ)
      (n77_xx_P1 k ℓ h1 h2) (w₀ : ℚ) (by rw [hw]; exact n77_v7_R1_int h1 h2 (-w₀)) K
    simpa using h
  · have h := n77_v7_cor6_at (n77_xx_i3 k ℓ h1 h2) (-1) (n77_xx_F3 k ℓ) (n77_xx_F3fin k ℓ)
      (n77_xx_P3 k ℓ h1 h2) (w₀ : ℚ) (by rw [hw]; exact n77_v7_R3_int h1 h2 (-w₀)) K
    simpa using h

end MockTheta.N77
