module

public import MockTheta.N77EGLift
public import MockTheta.N76KP285b
import Mathlib.Tactic

/-!
# v225 Lemma P286, step 5: the distance `ℓ_φ` from (K)

As `N71GP270K` (v218) for `G″`, `0.35 ≤ σ ≤ 20`, `γ` of v225 and (K) of Lemma P285 (d):

* `n77_e_hell_of_K`: `ℓ_φ(u) > 0.004` for `u ∈ G″` with `f(u) ∈ Y⁽¹⁾_φ ∪ Y⁽²⁾_φ`;
* `n77_e_hell_of_im`: `ℓ_φ(u) ≥ 0.0101` for `u ∈ G″`, `Im u ≤ 0` (Lemma P285 (f));
* `n77_e_hgood_of_ell`: points of `G″` with `ℓ_φ ≥ 0.003`, moved up by `s ≤ 0.001`, are good;
* `n77_e_hmem_Y`: membership in `Y⁽¹⁾_φ ∪ Y⁽²⁾_φ` from the argument.
-/

@[expose] public section

open Complex Set Metric
open scoped Real

noncomputable section

namespace MockTheta.N77

open MockTheta.N71 MockTheta.N76

lemma n77_e_hgam_pos (σ : ℝ) : 0 < n76_ss_gam σ := lt_of_lt_of_le (by norm_num) (n77_e_gam_ge σ)

lemma n77_e_hgam_le {σ : ℝ} (hσ0 : 0.35 ≤ σ) (hσ1 : σ ≤ 20) : n76_ss_gam σ ≤ 0.3975 :=
  (n76_ss_gam_lt hσ0 hσ1).le

lemma n77_e_hell_eq76 (σ : ℝ) (u : ℂ) : n71_gp_ell σ u = n76_ss_ell σ u := by
  rw [n77_e_ell_eq, n71_gp_ell]

lemma n77_e_hGpp_re {u : ℂ} (hu : u ∈ n76_kk_Gpp) :
    0.03 ≤ u.re + π / 2 ∧ u.re + π / 2 ≤ 2.33 := by
  obtain ⟨h1, h2, -, -⟩ := hu
  have := Real.pi_gt_d6
  have := Real.pi_lt_d6
  constructor <;> linarith

lemma n77_e_hGppc {u : ℂ} (hu : u ∈ n76_kk_Gpp) : u ∈ n76_kk_Gppc :=
  ⟨hu.1.le, hu.2.1.le, hu.2.2.1.le, hu.2.2.2.le⟩

theorem n77_e_hell_of_K {σ : ℝ} (hσ0 : 0.35 ≤ σ) (hσ1 : σ ≤ 20) {u : ℂ}
    (hu : u ∈ n76_kk_Gpp) (hY : n71_fi u ∈ n76_ss_Y1 σ ∪ n76_ss_Y2 σ) :
    0.004 < n71_gp_ell σ u := by
  by_contra h
  push_neg at h
  rw [n77_e_hell_eq76] at h
  exact n76_lemP285_d hσ0 hσ1 (n77_e_hGppc hu) (by norm_num at h ⊢; linarith) hY

lemma n77_e_hell_of_im {σ : ℝ} (hσ0 : 0.35 ≤ σ) {u : ℂ} (hu : u ∈ n76_kk_Gpp)
    (him : u.im ≤ 0) : 0.0101 ≤ n71_gp_ell σ u := by
  rw [n77_e_hell_eq76]
  exact n76_lemP285_f.2.2.2 σ hσ0 u (n77_e_hGppc hu) him

/-- `ℓ(x) ≥ 0.03` on the real axis where `x̂ ≥ 0.1`. -/
lemma n77_e_hell_real {σ : ℝ} (hσ0 : 0.35 ≤ σ) {x : ℝ} (hx : 0.1 ≤ x + π / 2) :
    0.03 ≤ n71_gp_ell σ x := by
  have hm : 0 < √(1 + σ ^ 2) := Real.sqrt_pos.2 (by positivity)
  have hm1 : √(1 + σ ^ 2) ≤ 1 + σ := by rw [Real.sqrt_le_left (by linarith)]; nlinarith
  have hsq := Real.sq_sqrt (show (0 : ℝ) ≤ 1 + σ ^ 2 by positivity)
  have h3 : 0.03 * √(1 + σ ^ 2) ≤ 0.1 * σ := by
    by_contra h
    push_neg at h
    have h4 : (0.1 * σ) ^ 2 < (0.03 * √(1 + σ ^ 2)) ^ 2 :=
      pow_lt_pow_left₀ h (by positivity) (by norm_num)
    nlinarith
  rw [n71_gp_ell_eq, le_div_iff₀ hm]
  simp only [ofReal_re, ofReal_im, sub_zero]
  nlinarith

/-- Points with `ℓ ≥ 0.003` and `Re û ∈ [0.03, 2.33]`, `Im û ∈ [−1.2, 1.2]`, moved up by
`0 ≤ s ≤ 0.001`, are good. -/
lemma n77_e_hgood_of_ell0 {σ : ℝ} (hσ0 : 0.35 ≤ σ) {u : ℂ} (hre : 0.03 ≤ u.re + π / 2)
    (hre1 : u.re + π / 2 ≤ 2.33) (him : -1.2 ≤ u.im) (him1 : u.im ≤ 1.2)
    (hℓ : 0.003 ≤ n71_gp_ell σ u) {s : ℝ} (hs0 : 0 ≤ s) (hs1 : s ≤ 0.001) :
    n77_e_good σ (u + s * I) := by
  have hm : 0 < √(1 + σ ^ 2) := Real.sqrt_pos.2 (by positivity)
  have hm1 : 1 ≤ √(1 + σ ^ 2) := by
    rw [Real.le_sqrt (by norm_num) (by positivity)]; nlinarith
  have hsm : s / √(1 + σ ^ 2) ≤ s := div_le_self hs0 hm1
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · simpa using hre
  · simpa using hre1
  · simp; linarith
  · simp; linarith
  · have := n71_gp_ell_shift σ u s
    rw [n71_gp_ell] at this
    linarith

lemma n77_e_hgood_of_ell {σ : ℝ} (hσ0 : 0.35 ≤ σ) {u : ℂ} (hu : u ∈ n76_kk_Gpp)
    (hℓ : 0.003 ≤ n71_gp_ell σ u) {s : ℝ} (hs0 : 0 ≤ s) (hs1 : s ≤ 0.001) :
    n77_e_good σ (u + s * I) := by
  obtain ⟨h1, h2⟩ := n77_e_hGpp_re hu
  obtain ⟨-, -, h3, h4⟩ := hu
  exact n77_e_hgood_of_ell0 hσ0 h1 h2 h3.le h4.le hℓ hs0 hs1

/-! ### `θ*` and membership in `Y⁽¹⁾_φ ∪ Y⁽²⁾_φ` -/

lemma n77_e_hth_bounds : |n76_ss_th - π / 3| < 1e-9 := n76_lemP285_b.2.2.2.2.2.2.2.1

lemma n77_e_hXi_norm : |‖n77_e_Xi‖ - 0.47| < 1e-9 := n76_lemP285_b.2.2.2.2.2.2.1

lemma n77_e_hth_mem : 1 < n76_ss_th ∧ n76_ss_th < 1.1 := by
  have := n77_e_hth_bounds
  have := Real.pi_gt_d2
  have := Real.pi_lt_d2
  rw [abs_lt] at *
  constructor <;> norm_num at * <;> nlinarith

lemma n77_e_hth_lt : n76_ss_th < π / 2 := by
  have := n77_e_hth_mem
  have := Real.pi_gt_three
  linarith

lemma n77_e_harctan_bounds {σ : ℝ} (hσ0 : 0.35 ≤ σ) :
    0 < Real.arctan σ ∧ Real.arctan σ < π / 2 :=
  ⟨Real.arctan_pos.2 (by linarith), Real.arctan_lt_pi_div_two σ⟩

/-- An argument between `φ` and `θ*` and `Re(e^{−iφ}Ξ) ≤ γ` give `Ξ ∈ Y⁽¹⁾_φ ∪ Y⁽²⁾_φ`. -/
lemma n77_e_hmem_Y {σ : ℝ} {Ξ : ℂ} (hΞ : Ξ ≠ 0)
    (ha : min (Real.arctan σ) n76_ss_th ≤ arg Ξ) (hb : arg Ξ ≤ max (Real.arctan σ) n76_ss_th)
    (hre : (cexp (-((Real.arctan σ : ℝ) : ℂ) * I) * Ξ).re ≤ n76_ss_gam σ) :
    Ξ ∈ n76_ss_Y1 σ ∪ n76_ss_Y2 σ := by
  have hφ := Real.arctan_lt_pi_div_two σ
  have hθ := n77_e_hth_lt
  rcases le_or_gt (Real.arctan σ) (arg Ξ) with h | h
  · refine Or.inl ⟨hΞ, h, ?_, hre⟩
    exact hb.trans (max_le hφ.le hθ.le)
  · refine Or.inr ⟨hΞ, ?_, h.le, hre⟩
    rcases min_choice (Real.arctan σ) n76_ss_th with hm | hm
    · rw [hm] at ha; linarith
    · rwa [hm] at ha

/-- `ℓ_φ ≥ 0.003` on the lifts of `[0, v]` (from (K); `n77_e_GeomLift_of` has `ℓ = 0.002`). -/
theorem n77_e_hell_lift {ρ : ℝ} (hρ : 0.482 ≤ ρ) (M : n77_e_MorseInv ρ) {σ : ℝ}
    (hσ0 : 0.35 ≤ σ) (hσ1 : σ ≤ 20) {y : ℝ} (hy : |y| ≤ √(2 * n76_ss_gam σ)) :
    0.003 ≤ n71_gp_ell σ (M.u (y * cexp ((Real.arctan σ / 2 : ℝ) * I))) ∧
      M.u (y * cexp ((Real.arctan σ / 2 : ℝ) * I)) ∈ n76_kk_Gpp := by
  set s : ℂ := y * cexp ((Real.arctan σ / 2 : ℝ) * I) with hs
  have hγ := n76_ss_gam_lt hσ0 hσ1
  have hγ0 := n76_ss_gam_nonneg σ
  have hsn : ‖s‖ = |y| := by
    rw [hs, norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one, Complex.norm_real,
      Real.norm_eq_abs]
  have hball : s ∈ ball (0 : ℂ) √(2 * ρ) := by
    rw [mem_ball_zero_iff, hsn]
    exact hy.trans_lt (Real.sqrt_lt_sqrt (by linarith) (by linarith))
  have hG := M.mapsTo hball
  refine ⟨?_, hG⟩
  have hσpos : 0 < σ := by linarith
  have hm : 0 < √(1 + σ ^ 2) := Real.sqrt_pos.2 (by positivity)
  have hm1 : √(1 + σ ^ 2) ≤ 1 + σ := by rw [Real.sqrt_le_left (by linarith)]; nlinarith
  rcases eq_or_ne y 0 with hy0 | hy0
  · have : s = 0 := by rw [hs, hy0]; simp
    rw [this, M.zero, n77_e_hell_eq76, n76_ss_ell, Real.sin_arctan, Real.cos_arctan]
    have hpi := Real.pi_gt_three
    simp only [add_re, add_im, div_ofNat_re, div_ofNat_im, ofReal_re, ofReal_im, zero_mul,
      sub_zero]
    rw [show (-(π / 6) + π / 2) * (σ / √(1 + σ ^ 2)) - (0 + 0 / 2) * (1 / √(1 + σ ^ 2)) =
      π / 3 * σ / √(1 + σ ^ 2) by ring, le_div_iff₀ hm]
    nlinarith
  have hf : n71_fi (M.u s) = ((y ^ 2 / 2 : ℝ) : ℂ) * cexp ((Real.arctan σ : ℝ) * I) := by
    rw [M.eq s hball, hs, mul_pow, ← Complex.exp_nat_mul]
    push_cast; ring_nf
  have hφ : 0 < Real.arctan σ ∧ Real.arctan σ < π / 2 :=
    ⟨Real.arctan_pos.2 hσpos, Real.arctan_lt_pi_div_two σ⟩
  have hy2 : 0 < y ^ 2 / 2 := by positivity
  refine le_trans (by norm_num) (n77_e_hell_of_K hσ0 hσ1 hG (Or.inl ⟨?_, ?_, ?_, ?_⟩)).le
  · rw [hf]; exact mul_ne_zero (by exact_mod_cast hy2.ne') (Complex.exp_ne_zero _)
  · rw [hf, n71_gp_arg_polar hy2 (by linarith [Real.pi_pos]) (by linarith [Real.pi_pos])]
  · rw [hf, n71_gp_arg_polar hy2 (by linarith [Real.pi_pos]) (by linarith [Real.pi_pos])]
    exact hφ.2.le
  · rw [n76_ss_rot, hf, mul_left_comm, ← Complex.exp_add,
      show -((Real.arctan σ : ℝ) : ℂ) * I + (Real.arctan σ : ℝ) * I = 0 by ring,
      Complex.exp_zero, mul_one, ofReal_re]
    have : y ^ 2 ≤ 2 * n76_ss_gam σ := by
      have h := sq_le_sq' (abs_le.1 hy).1 (abs_le.1 hy).2
      rwa [Real.sq_sqrt (by linarith)] at h
    linarith

end MockTheta.N77
