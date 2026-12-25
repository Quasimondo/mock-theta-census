module

public import MockTheta.N77EHReal
public import MockTheta.N77EP285
import Mathlib.Tactic

/-!
# v225, Lemma P286, step 5: the paths of `N` and of the polygon `𝔓` are good

With `Ξ* = |Ξ*|e^{iθ*}` and (e2) (`n71_c3_e2`): `cos(θ* − φ) ≥ (γ + 0.04)/|Ξ*| > 0`, so
`Ξ⁺ = (γ/cos(θ* − φ))e^{iθ*}` has `|Ξ⁺| < |Ξ*|`, `Re(e^{−iφ}Ξ⁺) = γ` and `y⁺ ≤ y*`
(`n77_e_hgp_Xp_facts`). On `Λ_R`, `f(u(y·e^{iθ*/2})) = (y²/2)e^{iθ*}` (`n77_e_hgp_f_lam`).

Good points (`n77_e_good`, so in `D_φ` with the line condition `ℓ = 0.002`):

* `n77_e_hgp_good_real`: `x + is`, `x_♭ ≤ x ≤ x₀`, `0 ≤ s ≤ 0.001` (the real part of `N` and the
  vertical piece at `x⁻`);
* `n77_e_hgp_good_lam`: `u(y·e^{iθ*/2}) + is`, `0 ≤ y ≤ y⁺` (the part of `Λ_R` in `N` and the
  vertical piece at `P⁺`), by (K);
* `n77_e_hgp_good_plus`: the lift `u_+([v, Ξ⁺])`, by (K);
* `n77_e_hgp_good_minus`: the lift `u_−([w, v])`, by (K) when `arg w ≥ φ`, and given that the
  lift lies in `Im u ≤ 0` when `arg w < φ` (the other case of the text).
-/

@[expose] public section

open Complex Set Metric
open scoped Real

noncomputable section

namespace MockTheta.N77

open MockTheta.N71 MockTheta.N75 MockTheta.N76

/-! ### Square roots and lifts -/

lemma n77_e_hgp_sq_half (z : ℂ) : (z ^ (1 / 2 : ℂ)) ^ 2 = z := by
  have h := Complex.cpow_nat_inv_pow z (n := 2) two_ne_zero
  rwa [show ((2 : ℕ) : ℂ)⁻¹ = 1 / 2 by norm_num] at h

lemma n77_e_hgp_norm_of_sq {s ξ : ℂ} (hs : s ^ 2 = 2 * ξ) : ‖s‖ = √(2 * ‖ξ‖) := by
  have h : ‖s‖ ^ 2 = 2 * ‖ξ‖ := by
    rw [← norm_pow, hs, norm_mul, Complex.norm_ofNat]
  rw [← h, Real.sqrt_sq (norm_nonneg _)]

/-- A point `s` with `s² = 2ξ`, `|ξ| ≤ 0.4790`, lies in the disc of `M`, and `f(u(s)) = ξ`. -/
lemma n77_e_hgp_lift_pt {ρ : ℝ} (hρ : 0.482 ≤ ρ) (M : n77_e_MorseInv ρ) {ξ s : ℂ}
    (hξ : ‖ξ‖ ≤ 0.4790) (hs : s ^ 2 = 2 * ξ) :
    s ∈ ball (0 : ℂ) √(2 * ρ) ∧ M.u s ∈ n76_kk_Gpp ∧ n71_fi (M.u s) = ξ := by
  have hb : s ∈ ball (0 : ℂ) √(2 * ρ) := by
    rw [mem_ball_zero_iff, n77_e_hgp_norm_of_sq hs]
    exact Real.sqrt_lt_sqrt (by positivity) (by linarith)
  refine ⟨hb, M.mapsTo hb, ?_⟩
  rw [M.eq s hb, hs]; ring

/-- `‖a + λ(b − a)‖ ≤ max(‖a‖, ‖b‖)`-type bound. -/
lemma n77_e_hgp_norm_seg {a b : ℂ} {c : ℝ} (ha : ‖a‖ ≤ c) (hb : ‖b‖ ≤ c) {l : ℝ} (hl0 : 0 ≤ l)
    (hl1 : l ≤ 1) : ‖a + l * (b - a)‖ ≤ c := by
  have e : a + l * (b - a) = ((1 - l : ℝ) : ℂ) * a + (l : ℂ) * b := by push_cast; ring
  rw [e]
  refine (norm_add_le _ _).trans ?_
  rw [norm_mul, norm_mul, Complex.norm_real, Complex.norm_real, Real.norm_of_nonneg hl0,
    Real.norm_of_nonneg (by linarith)]
  nlinarith

/-- `Re(e^{−iφ}(a + λ(b − a)))` is the affine combination. -/
lemma n77_e_hgp_rot_seg (σ : ℝ) (a b : ℂ) (l : ℝ) :
    (cexp (-((Real.arctan σ : ℝ) : ℂ) * I) * (a + l * (b - a))).re =
      (1 - l) * (cexp (-((Real.arctan σ : ℝ) : ℂ) * I) * a).re +
        l * (cexp (-((Real.arctan σ : ℝ) : ℂ) * I) * b).re := by
  have e : cexp (-((Real.arctan σ : ℝ) : ℂ) * I) * (a + l * (b - a)) =
      ((1 - l : ℝ) : ℂ) * (cexp (-((Real.arctan σ : ℝ) : ℂ) * I) * a) +
        (l : ℂ) * (cexp (-((Real.arctan σ : ℝ) : ℂ) * I) * b) := by push_cast; ring
  rw [e, add_re, re_ofReal_mul, re_ofReal_mul]

/-- `Re(e^{−iφ}·re^{iθ}) = r·cos(θ − φ)`. -/
lemma n77_e_hgp_rot_polar (σ r θ : ℝ) :
    (cexp (-((Real.arctan σ : ℝ) : ℂ) * I) * ((r : ℂ) * cexp (θ * I))).re =
      r * Real.cos (θ - Real.arctan σ) := by
  have e : cexp (-((Real.arctan σ : ℝ) : ℂ) * I) * ((r : ℂ) * cexp (θ * I)) =
      (r : ℂ) * cexp (((θ - Real.arctan σ : ℝ) : ℂ) * I) := by
    rw [mul_left_comm, ← Complex.exp_add]; push_cast; ring_nf
  rw [e, re_ofReal_mul, Complex.exp_ofReal_mul_I_re]

/-! ### `Ξ*`, `Ξ⁺`, `y⁺` -/

lemma n77_e_hgp_Xi_eq : n77_e_Xi = (‖n77_e_Xi‖ : ℂ) * cexp (n76_ss_th * I) :=
  (Complex.norm_mul_exp_arg_mul_I _).symm

lemma n77_e_hgp_Xi_norm : 0.4699 ≤ ‖n77_e_Xi‖ ∧ ‖n77_e_Xi‖ ≤ 0.4701 := by
  have := n77_e_hXi_norm
  rw [abs_lt] at this
  constructor <;> norm_num at this ⊢ <;> linarith

/-- (e2) at `Ξ*`: `γ + 0.06 ≤ |Ξ*|cos(θ* − φ)`. -/
lemma n77_e_hgp_e2 {σ : ℝ} (hσ0 : 0.35 ≤ σ) (hσ1 : σ ≤ 20) :
    n76_ss_gam σ + 0.06 ≤ ‖n77_e_Xi‖ * Real.cos (n76_ss_th - Real.arctan σ) :=
  n77_e_e2 hσ0 hσ1

lemma n77_e_hgp_Xp_facts {σ : ℝ} (hσ0 : 0.35 ≤ σ) (hσ1 : σ ≤ 20) :
    0 < Real.cos (n76_ss_th - Real.arctan σ) ∧
    (cexp (-((Real.arctan σ : ℝ) : ℂ) * I) * n77_e_Xp σ).re = n76_ss_gam σ ∧
    ‖n77_e_Xp σ‖ ≤ 0.4790 ∧ arg (n77_e_Xp σ) = n76_ss_th ∧ 0 < (n77_e_Xp σ).re ∧
    0 < n77_e_yp σ ∧ n77_e_yp σ ≤ n77_e_ys ∧
    (((n77_e_yp σ) ^ 2 / 2 : ℝ) : ℂ) * cexp (n76_ss_th * I) = n77_e_Xp σ := by
  have he2 := n77_e_hgp_e2 hσ0 hσ1
  obtain ⟨hX1, hX2⟩ := n77_e_hgp_Xi_norm
  have hγ0 := n77_e_hgam_pos σ
  set c := Real.cos (n76_ss_th - Real.arctan σ) with hc
  have hc0 : 0 < c := by
    by_contra h; push_neg at h
    have : ‖n77_e_Xi‖ * c ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (by linarith) h
    linarith
  have hq : 0 < n76_ss_gam σ / c := div_pos hγ0 hc0
  have hqle : n76_ss_gam σ / c ≤ ‖n77_e_Xi‖ := by
    rw [div_le_iff₀ hc0]; linarith
  have hth := n77_e_hth_mem
  have hpi := Real.pi_gt_three
  have hXn : ‖n77_e_Xp σ‖ = n76_ss_gam σ / c := by
    rw [n77_e_Xp, norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one, Complex.norm_real,
      Real.norm_of_nonneg hq.le]
  have hsq : n77_e_yp σ ^ 2 / 2 = n76_ss_gam σ / c := by
    rw [n77_e_yp, Real.sq_sqrt (by positivity)]; ring
  refine ⟨hc0, ?_, by rw [hXn]; linarith, ?_, ?_, ?_, ?_, ?_⟩
  · rw [n77_e_Xp, n77_e_hgp_rot_polar, ← hc]; field_simp
  · rw [n77_e_Xp]
    exact n71_gp_arg_polar hq (by linarith) (by linarith)
  · rw [n77_e_Xp, re_ofReal_mul, Complex.exp_ofReal_mul_I_re]
    exact mul_pos hq (Real.cos_pos_of_mem_Ioo ⟨by linarith, by linarith⟩)
  · rw [n77_e_yp]; positivity
  · rw [n77_e_yp, n77_e_ys]
    exact Real.sqrt_le_sqrt (by linarith)
  · rw [hsq, n77_e_Xp]

/-- On `Λ_R`: `y·e^{iθ*/2}` lies in the disc and `f(u(y·e^{iθ*/2})) = (y²/2)e^{iθ*}`. -/
lemma n77_e_hgp_f_lam {ρ : ℝ} (hρ : 0.482 ≤ ρ) (M : n77_e_MorseInv ρ) {y : ℝ} (hy0 : 0 ≤ y)
    (hy : y ≤ n77_e_ys) :
    (y : ℂ) * n77_e_eh ∈ ball (0 : ℂ) √(2 * ρ) ∧ M.u (y * n77_e_eh) ∈ n76_kk_Gpp ∧
      n71_fi (M.u (y * n77_e_eh)) = ((y ^ 2 / 2 : ℝ) : ℂ) * cexp (n76_ss_th * I) := by
  obtain ⟨-, hX2⟩ := n77_e_hgp_Xi_norm
  have hb : (y : ℂ) * n77_e_eh ∈ ball (0 : ℂ) √(2 * ρ) := by
    rw [mem_ball_zero_iff, n77_e_eh, norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one,
      Complex.norm_real, Real.norm_of_nonneg hy0]
    exact hy.trans_lt (Real.sqrt_lt_sqrt (by positivity) (by linarith))
  refine ⟨hb, M.mapsTo hb, ?_⟩
  rw [M.eq _ hb, n77_e_eh, mul_pow, ← Complex.exp_nat_mul]
  push_cast; ring_nf

/-! ### Good points -/

lemma n77_e_hgp_good_real {σ : ℝ} (hσ0 : 0.35 ≤ σ) {x : ℝ} (h1 : n77_e_xb ≤ x)
    (h2 : x ≤ n71_gp_x0) {s : ℝ} (hs0 : 0 ≤ s) (hs1 : s ≤ 0.001) :
    n77_e_good σ ((x : ℂ) + s * I) := by
  have hpi := Real.pi_gt_d2
  have hpi2 := Real.pi_lt_d2
  rw [n77_e_xb] at h1; rw [n71_gp_x0] at h2
  refine n77_e_hgood_of_ell0 hσ0 (by simp; linarith) (by simp; linarith) (by simp; norm_num)
    (by simp; norm_num) (le_trans (by norm_num) (n77_e_hell_real hσ0 (by linarith))) hs0 hs1

theorem n77_e_hgp_good_lam {ρ : ℝ} (hρ : 0.482 ≤ ρ) (M : n77_e_MorseInv ρ)
    {σ : ℝ} (hσ0 : 0.35 ≤ σ) (hσ1 : σ ≤ 20) {y : ℝ} (hy0 : 0 ≤ y) (hy : y ≤ n77_e_yp σ)
    {s : ℝ} (hs0 : 0 ≤ s) (hs1 : s ≤ 0.001) :
    n77_e_good σ (M.u (y * n77_e_eh) + s * I) := by
  obtain ⟨hc, -, -, -, -, hyp0, hyps, hXp⟩ := n77_e_hgp_Xp_facts hσ0 hσ1
  obtain ⟨-, hG, hf⟩ := n77_e_hgp_f_lam hρ M hy0 (hy.trans hyps)
  rcases hy0.eq_or_lt with h | h
  · subst h
    simp only [ofReal_zero, zero_mul, M.zero]
    have := n77_e_hgp_good_real hσ0 (x := n71_gp_x0) (by
      rw [n77_e_xb, n71_gp_x0]; linarith [Real.pi_lt_d2]) le_rfl hs0 hs1
    simpa [n71_gp_x0] using this
  refine n77_e_hgood_of_ell hσ0 hG (le_trans (by norm_num)
    (n77_e_hell_of_K hσ0 hσ1 hG ?_).le) hs0 hs1
  have hy2 : 0 < y ^ 2 / 2 := by positivity
  have hth := n77_e_hth_mem
  have hpi := Real.pi_gt_three
  have harg : arg (n71_fi (M.u (y * n77_e_eh))) = n76_ss_th := by
    rw [hf]; exact n71_gp_arg_polar hy2 (by linarith) (by linarith)
  refine n77_e_hmem_Y ?_ (by rw [harg]; exact min_le_right _ _)
    (by rw [harg]; exact le_max_right _ _) ?_
  · rw [hf]; exact mul_ne_zero (by exact_mod_cast hy2.ne') (Complex.exp_ne_zero _)
  · rw [hf, n77_e_hgp_rot_polar]
    have h2 : y ^ 2 / 2 ≤ n77_e_yp σ ^ 2 / 2 := by
      have := pow_le_pow_left₀ hy0 hy 2; linarith
    have h3 : n77_e_yp σ ^ 2 / 2 * Real.cos (n76_ss_th - Real.arctan σ) = n76_ss_gam σ := by
      rw [n77_e_yp, Real.sq_sqrt (by have := n77_e_hgam_pos σ; positivity)]; field_simp
    nlinarith

theorem n77_e_hgp_good_plus {ρ : ℝ} (hρ : 0.482 ≤ ρ) (M : n77_e_MorseInv ρ)
    {σ : ℝ} (hσ0 : 0.35 ≤ σ) (hσ1 : σ ≤ 20) {l : ℝ} (hl0 : 0 ≤ l) (hl1 : l ≤ 1) :
    n77_e_good σ
      (M.u ((2 * (n77_e_v σ + l * (n77_e_Xp σ - n77_e_v σ))) ^ (1 / 2 : ℂ))) := by
  obtain ⟨hc, hXre, hXn, hXarg, hXr, -, -, -⟩ := n77_e_hgp_Xp_facts hσ0 hσ1
  set ξ := n77_e_v σ + l * (n77_e_Xp σ - n77_e_v σ) with hξ
  have hγ := n77_e_hgam_le hσ0 hσ1
  have hγ0 := n77_e_hgam_pos σ
  have hφ := n77_e_harctan_bounds hσ0
  have hpi := Real.pi_gt_three
  have hth := n77_e_hth_mem
  have hvn : ‖n77_e_v σ‖ ≤ 0.4790 := by
    rw [n77_e_v, norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one, Complex.norm_real,
      Real.norm_of_nonneg hγ0.le]; linarith
  have hvarg : arg (n77_e_v σ) = Real.arctan σ := by
    rw [n77_e_v]; exact n71_gp_arg_polar hγ0 (by linarith) (by linarith)
  have hvre : 0 < (n77_e_v σ).re := by
    rw [n77_e_v, re_ofReal_mul, Complex.exp_ofReal_mul_I_re]
    exact mul_pos hγ0 (Real.cos_pos_of_mem_Ioo ⟨by linarith, hφ.2⟩)
  have hvrot : (cexp (-((Real.arctan σ : ℝ) : ℂ) * I) * n77_e_v σ).re = n76_ss_gam σ := by
    rw [n77_e_v, n77_e_hgp_rot_polar, sub_self, Real.cos_zero, mul_one]
  obtain ⟨-, hG, hf⟩ := n77_e_hgp_lift_pt hρ M (n77_e_hgp_norm_seg hvn hXn hl0 hl1)
    (n77_e_hgp_sq_half _)
  have hY : n71_fi (M.u ((2 * ξ) ^ (1 / 2 : ℂ))) ∈ n76_ss_Y1 σ ∪ n76_ss_Y2 σ := by
    rw [hf]
    have hs := n71_gp_arg_seg (a := n77_e_v σ) (b := n77_e_Xp σ)
      (α := min (Real.arctan σ) n76_ss_th) (β := max (Real.arctan σ) n76_ss_th)
      (by rw [lt_min_iff]; constructor <;> linarith)
      (by rw [max_lt_iff]; constructor <;> linarith) hvre hXr
      (by rw [hvarg]; exact min_le_left _ _) (by rw [hvarg]; exact le_max_left _ _)
      (by rw [hXarg]; exact min_le_right _ _) (by rw [hXarg]; exact le_max_right _ _) hl0 hl1
    obtain ⟨hre, ha1, ha2⟩ := hs
    refine n77_e_hmem_Y (fun h ↦ by rw [h, zero_re] at hre; exact lt_irrefl _ hre) ha1 ha2 ?_
    rw [n77_e_hgp_rot_seg, hvrot, hXre]; nlinarith
  have hg := n77_e_hgood_of_ell hσ0 hG (le_trans (by norm_num)
    (n77_e_hell_of_K hσ0 hσ1 hG hY).le) le_rfl (by norm_num : (0 : ℝ) ≤ 0.001)
  simpa using hg

lemma n77_e_hgp_v_facts {σ : ℝ} (hσ0 : 0.35 ≤ σ) (hσ1 : σ ≤ 20) :
    ‖n77_e_v σ‖ ≤ 0.4790 ∧ arg (n77_e_v σ) = Real.arctan σ ∧ 0 < (n77_e_v σ).re ∧
      (cexp (-((Real.arctan σ : ℝ) : ℂ) * I) * n77_e_v σ).re = n76_ss_gam σ := by
  have hγ := n77_e_hgam_le hσ0 hσ1
  have hγ0 := n77_e_hgam_pos σ
  have hφ := n77_e_harctan_bounds hσ0
  have hpi := Real.pi_gt_three
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [n77_e_v, norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one, Complex.norm_real,
      Real.norm_of_nonneg hγ0.le]; linarith
  · rw [n77_e_v]; exact n71_gp_arg_polar hγ0 (by linarith) (by linarith)
  · rw [n77_e_v, re_ofReal_mul, Complex.exp_ofReal_mul_I_re]
    exact mul_pos hγ0 (Real.cos_pos_of_mem_Ioo ⟨by linarith, hφ.2⟩)
  · rw [n77_e_v, n77_e_hgp_rot_polar, sub_self, Real.cos_zero, mul_one]

theorem n77_e_hgp_good_minus {ρ : ℝ} (hρ : 0.482 ≤ ρ) (M : n77_e_MorseInv ρ)
    {σ : ℝ} (hσ0 : 0.35 ≤ σ) (hσ1 : σ ≤ 20) {a : ℝ} (ha1 : n77_e_xb ≤ a) (ha2 : a < n71_gp_x0)
    (hga : n71_gp_g σ a = n76_ss_gam σ) (hw : ‖n71_fi a‖ ≤ 0.4790)
    (hlow : arg (n71_fi a) < Real.arctan σ → ∀ l ∈ Icc (0 : ℝ) 1,
      (M.u (-(2 * (n71_fi a + l * (n77_e_v σ - n71_fi a))) ^ (1 / 2 : ℂ))).im ≤ 0)
    {l : ℝ} (hl0 : 0 ≤ l) (hl1 : l ≤ 1) :
    n77_e_good σ (M.u (-(2 * (n71_fi a + l * (n77_e_v σ - n71_fi a))) ^ (1 / 2 : ℂ))) := by
  obtain ⟨hvn, hvarg, hvre, hvrot⟩ := n77_e_hgp_v_facts hσ0 hσ1
  set ξ := n71_fi a + l * (n77_e_v σ - n71_fi a) with hξ
  have hsq : (-(2 * ξ) ^ (1 / 2 : ℂ)) ^ 2 = 2 * ξ := by rw [neg_sq, n77_e_hgp_sq_half]
  obtain ⟨-, hG, hf⟩ := n77_e_hgp_lift_pt hρ M (n77_e_hgp_norm_seg hw hvn hl0 hl1) hsq
  have hpi := Real.pi_gt_d2
  have hpi2 := Real.pi_lt_d2
  have hφ := n77_e_harctan_bounds hσ0
  have hth := n77_e_hth_mem
  rw [n77_e_xb] at ha1; rw [n71_gp_x0] at ha2
  have hℓ : 0.004 ≤ n71_gp_ell σ (M.u (-(2 * ξ) ^ (1 / 2 : ℂ))) := by
    by_cases harg : arg (n71_fi a) < Real.arctan σ
    · exact le_trans (by norm_num) (n77_e_hell_of_im hσ0 hG (hlow harg l ⟨hl0, hl1⟩))
    push_neg at harg
    have hargl := (n77_e_harg_left (x := a) (by norm_num at ha1 ⊢; linarith) ha2).2
    have hare : 0 < (n71_fi a).re := by
      rw [(n71_c2_fi_re_im (by linarith) (by linarith)).1]
      have : a + π / 6 ≠ 0 := by intro h; linarith
      positivity
    obtain ⟨hre, h1, h2⟩ := n71_gp_arg_seg (a := n71_fi a) (b := n77_e_v σ)
      (α := Real.arctan σ) (β := arg (n71_fi a)) (by linarith) (by linarith) hare hvre harg
      le_rfl hvarg.ge (by rw [hvarg]; exact harg) hl0 hl1
    refine (n77_e_hell_of_K hσ0 hσ1 hG ?_).le
    rw [hf]
    refine n77_e_hmem_Y (fun h ↦ by rw [h, zero_re] at hre; exact lt_irrefl _ hre)
      ((min_le_left _ _).trans h1) (h2.trans (le_trans (by linarith) (le_max_right _ _))) ?_
    rw [n77_e_hgp_rot_seg, hvrot]
    rw [n71_gp_g] at hga
    rw [hga]; nlinarith
  have hg := n77_e_hgood_of_ell hσ0 hG (le_trans (by norm_num) hℓ) le_rfl
    (by norm_num : (0 : ℝ) ≤ 0.001)
  simpa using hg

end MockTheta.N77
