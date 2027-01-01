module

public import MockTheta.N71GP270K
public import MockTheta.N71C3E
import Mathlib.Tactic

/-!
# v218, Lemma P270, step 5: the paths of `N` and of the polygon `𝔓` are good

With `Ξ* = |Ξ*|e^{iθ*}` and (e2) (`n71_c3_e2`): `cos(θ* − φ) ≥ (γ + 0.04)/|Ξ*| > 0`, so
`Ξ⁺ = (γ/cos(θ* − φ))e^{iθ*}` has `|Ξ⁺| < |Ξ*|`, `Re(e^{−iφ}Ξ⁺) = γ` and `y⁺ ≤ y*`
(`n71_gp_Xp_facts`). On `Λ_R`, `f(u(y·e^{iθ*/2})) = (y²/2)e^{iθ*}` (`n71_gp_f_lam`).

Good points (`n71_gp_good`, so in `D_φ` with the line condition `ℓ = 0.002`):

* `n71_gp_good_real`: `x + is`, `x_♭ ≤ x ≤ x₀`, `0 ≤ s ≤ 0.001` (the real part of `N` and the
  vertical piece at `x⁻`);
* `n71_gp_good_lam`: `u(y·e^{iθ*/2}) + is`, `0 ≤ y ≤ y⁺` (the part of `Λ_R` in `N` and the
  vertical piece at `P⁺`), given (K);
* `n71_gp_good_plus`: the lift `u_+([v, Ξ⁺])`, given (K);
* `n71_gp_good_minus`: the lift `u_−([w, v])`, given (K) when `arg w ≥ φ`, and given that the
  lift lies in `Im u ≤ 0` when `arg w < φ` (the other case of the text).
-/

@[expose] public section

open Complex Set Metric
open scoped Real

noncomputable section

namespace MockTheta.N71

/-! ### Square roots and lifts -/

lemma n71_gp_sq_half (z : ℂ) : (z ^ (1 / 2 : ℂ)) ^ 2 = z := by
  have h := Complex.cpow_nat_inv_pow z (n := 2) two_ne_zero
  rwa [show ((2 : ℕ) : ℂ)⁻¹ = 1 / 2 by norm_num] at h

lemma n71_gp_norm_of_sq {s ξ : ℂ} (hs : s ^ 2 = 2 * ξ) : ‖s‖ = √(2 * ‖ξ‖) := by
  have h : ‖s‖ ^ 2 = 2 * ‖ξ‖ := by
    rw [← norm_pow, hs, norm_mul, Complex.norm_ofNat]
  rw [← h, Real.sqrt_sq (norm_nonneg _)]

/-- A point `s` with `s² = 2ξ`, `|ξ| ≤ 0.3752`, lies in the disc of `M`, and `f(u(s)) = ξ`. -/
lemma n71_gp_lift_pt {ρ : ℝ} (hρ : 0.3855 ≤ ρ) (M : n71_MorseInv ρ) {ξ s : ℂ}
    (hξ : ‖ξ‖ ≤ 0.3752) (hs : s ^ 2 = 2 * ξ) :
    s ∈ ball (0 : ℂ) √(2 * ρ) ∧ M.u s ∈ n71_Gi ∧ n71_fi (M.u s) = ξ := by
  have hb : s ∈ ball (0 : ℂ) √(2 * ρ) := by
    rw [mem_ball_zero_iff, n71_gp_norm_of_sq hs]
    exact Real.sqrt_lt_sqrt (by positivity) (by linarith)
  refine ⟨hb, M.mapsTo hb, ?_⟩
  rw [M.eq s hb, hs]; ring

/-- `‖a + λ(b − a)‖ ≤ max(‖a‖, ‖b‖)`-type bound. -/
lemma n71_gp_norm_seg {a b : ℂ} {c : ℝ} (ha : ‖a‖ ≤ c) (hb : ‖b‖ ≤ c) {l : ℝ} (hl0 : 0 ≤ l)
    (hl1 : l ≤ 1) : ‖a + l * (b - a)‖ ≤ c := by
  have e : a + l * (b - a) = ((1 - l : ℝ) : ℂ) * a + (l : ℂ) * b := by push_cast; ring
  rw [e]
  refine (norm_add_le _ _).trans ?_
  rw [norm_mul, norm_mul, Complex.norm_real, Complex.norm_real, Real.norm_of_nonneg hl0,
    Real.norm_of_nonneg (by linarith)]
  nlinarith

/-- `Re(e^{−iφ}(a + λ(b − a)))` is the affine combination. -/
lemma n71_gp_rot_seg (σ : ℝ) (a b : ℂ) (l : ℝ) :
    (cexp (-((Real.arctan σ : ℝ) : ℂ) * I) * (a + l * (b - a))).re =
      (1 - l) * (cexp (-((Real.arctan σ : ℝ) : ℂ) * I) * a).re +
        l * (cexp (-((Real.arctan σ : ℝ) : ℂ) * I) * b).re := by
  have e : cexp (-((Real.arctan σ : ℝ) : ℂ) * I) * (a + l * (b - a)) =
      ((1 - l : ℝ) : ℂ) * (cexp (-((Real.arctan σ : ℝ) : ℂ) * I) * a) +
        (l : ℂ) * (cexp (-((Real.arctan σ : ℝ) : ℂ) * I) * b) := by push_cast; ring
  rw [e, add_re, re_ofReal_mul, re_ofReal_mul]

/-- `Re(e^{−iφ}·re^{iθ}) = r·cos(θ − φ)`. -/
lemma n71_gp_rot_polar (σ r θ : ℝ) :
    (cexp (-((Real.arctan σ : ℝ) : ℂ) * I) * ((r : ℂ) * cexp (θ * I))).re =
      r * Real.cos (θ - Real.arctan σ) := by
  have e : cexp (-((Real.arctan σ : ℝ) : ℂ) * I) * ((r : ℂ) * cexp (θ * I)) =
      (r : ℂ) * cexp (((θ - Real.arctan σ : ℝ) : ℂ) * I) := by
    rw [mul_left_comm, ← Complex.exp_add]; push_cast; ring_nf
  rw [e, re_ofReal_mul, Complex.exp_ofReal_mul_I_re]

/-! ### `Ξ*`, `Ξ⁺`, `y⁺` -/

lemma n71_gp_Xi_eq : n71_c_Xi = (‖n71_c_Xi‖ : ℂ) * cexp (n71_gp_th * I) :=
  (Complex.norm_mul_exp_arg_mul_I _).symm

lemma n71_gp_Xi_norm : 0.3749 ≤ ‖n71_c_Xi‖ ∧ ‖n71_c_Xi‖ ≤ 0.3751 := by
  have := n71_c_Xi_polar.1
  rw [abs_lt] at this
  constructor <;> nlinarith

lemma n71_gp_th_mem : 1 < n71_gp_th ∧ n71_gp_th < 1.1 := by
  have := n71_gp_th_bounds
  have := Real.pi_gt_d2
  have := Real.pi_lt_d2
  rw [abs_lt] at *
  constructor <;> nlinarith

/-- (e2) at `Ξ*`: `γ + 0.04 ≤ |Ξ*|cos(θ* − φ)`. -/
lemma n71_gp_e2 {σ : ℝ} (hσ0 : 0.4 ≤ σ) (hσ1 : σ ≤ 8) :
    n71_gam σ + 0.04 ≤ ‖n71_c_Xi‖ * Real.cos (n71_gp_th - Real.arctan σ) := by
  obtain ⟨h1, -, h3, -⟩ := n71_c_Xi_re_im
  have h := n71_c3_e2 ⟨hσ0, hσ1⟩ (Ξ := n71_c_Xi) (by linarith) (by linarith)
  rwa [n71_gp_Xi_eq, n71_gp_rot_polar] at h

lemma n71_gp_Xp_facts {σ : ℝ} (hσ0 : 0.4 ≤ σ) (hσ1 : σ ≤ 8) :
    0 < Real.cos (n71_gp_th - Real.arctan σ) ∧
    (cexp (-((Real.arctan σ : ℝ) : ℂ) * I) * n71_gp_Xp σ).re = n71_gam σ ∧
    ‖n71_gp_Xp σ‖ ≤ 0.3752 ∧ arg (n71_gp_Xp σ) = n71_gp_th ∧ 0 < (n71_gp_Xp σ).re ∧
    0 < n71_gp_yp σ ∧ n71_gp_yp σ ≤ n71_gp_ys ∧
    (((n71_gp_yp σ) ^ 2 / 2 : ℝ) : ℂ) * cexp (n71_gp_th * I) = n71_gp_Xp σ := by
  have he2 := n71_gp_e2 hσ0 hσ1
  obtain ⟨hX1, hX2⟩ := n71_gp_Xi_norm
  have hγ0 := n71_e_gam_pos σ
  set c := Real.cos (n71_gp_th - Real.arctan σ) with hc
  have hc0 : 0 < c := by
    by_contra h; push_neg at h
    have : ‖n71_c_Xi‖ * c ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (by linarith) h
    linarith
  have hq : 0 < n71_gam σ / c := div_pos hγ0 hc0
  have hqle : n71_gam σ / c ≤ ‖n71_c_Xi‖ := by
    rw [div_le_iff₀ hc0]; linarith
  have hth := n71_gp_th_mem
  have hpi := Real.pi_gt_three
  have hXn : ‖n71_gp_Xp σ‖ = n71_gam σ / c := by
    rw [n71_gp_Xp, norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one, Complex.norm_real,
      Real.norm_of_nonneg hq.le]
  have hsq : n71_gp_yp σ ^ 2 / 2 = n71_gam σ / c := by
    rw [n71_gp_yp, Real.sq_sqrt (by positivity)]; ring
  refine ⟨hc0, ?_, by rw [hXn]; linarith, ?_, ?_, ?_, ?_, ?_⟩
  · rw [n71_gp_Xp, n71_gp_rot_polar, ← hc]; field_simp
  · rw [n71_gp_Xp]
    exact n71_gp_arg_polar hq (by linarith) (by linarith)
  · rw [n71_gp_Xp, re_ofReal_mul, Complex.exp_ofReal_mul_I_re]
    exact mul_pos hq (Real.cos_pos_of_mem_Ioo ⟨by linarith, by linarith⟩)
  · rw [n71_gp_yp]; positivity
  · rw [n71_gp_yp, n71_gp_ys]
    exact Real.sqrt_le_sqrt (by linarith)
  · rw [hsq, n71_gp_Xp]

/-- On `Λ_R`: `y·e^{iθ*/2}` lies in the disc and `f(u(y·e^{iθ*/2})) = (y²/2)e^{iθ*}`. -/
lemma n71_gp_f_lam {ρ : ℝ} (hρ : 0.3855 ≤ ρ) (M : n71_MorseInv ρ) {y : ℝ} (hy0 : 0 ≤ y)
    (hy : y ≤ n71_gp_ys) :
    (y : ℂ) * n71_gp_eh ∈ ball (0 : ℂ) √(2 * ρ) ∧ M.u (y * n71_gp_eh) ∈ n71_Gi ∧
      n71_fi (M.u (y * n71_gp_eh)) = ((y ^ 2 / 2 : ℝ) : ℂ) * cexp (n71_gp_th * I) := by
  obtain ⟨-, hX2⟩ := n71_gp_Xi_norm
  have hb : (y : ℂ) * n71_gp_eh ∈ ball (0 : ℂ) √(2 * ρ) := by
    rw [mem_ball_zero_iff, n71_gp_eh, norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one,
      Complex.norm_real, Real.norm_of_nonneg hy0]
    exact hy.trans_lt (Real.sqrt_lt_sqrt (by positivity) (by linarith))
  refine ⟨hb, M.mapsTo hb, ?_⟩
  rw [M.eq _ hb, n71_gp_eh, mul_pow, ← Complex.exp_nat_mul]
  push_cast; ring_nf

/-! ### Good points -/

lemma n71_gp_good_real {σ : ℝ} (hσ0 : 0.4 ≤ σ) {x : ℝ} (h1 : n71_gp_xb ≤ x)
    (h2 : x ≤ n71_gp_x0) {s : ℝ} (hs0 : 0 ≤ s) (hs1 : s ≤ 0.001) :
    n71_gp_good σ ((x : ℂ) + s * I) := by
  have hpi := Real.pi_gt_d2
  have hpi2 := Real.pi_lt_d2
  rw [n71_gp_xb] at h1; rw [n71_gp_x0] at h2
  refine n71_gp_good_of_ell0 hσ0 (by simp; linarith) (by simp; linarith) (by simp; norm_num)
    (by simp; norm_num) (le_trans (by norm_num) (n71_gp_ell_real hσ0 (by linarith))) hs0 hs1

theorem n71_gp_good_lam (hK : n71_gp_K) {ρ : ℝ} (hρ : 0.3855 ≤ ρ) (M : n71_MorseInv ρ)
    {σ : ℝ} (hσ0 : 0.4 ≤ σ) (hσ1 : σ ≤ 8) {y : ℝ} (hy0 : 0 ≤ y) (hy : y ≤ n71_gp_yp σ)
    {s : ℝ} (hs0 : 0 ≤ s) (hs1 : s ≤ 0.001) :
    n71_gp_good σ (M.u (y * n71_gp_eh) + s * I) := by
  obtain ⟨hc, -, -, -, -, hyp0, hyps, hXp⟩ := n71_gp_Xp_facts hσ0 hσ1
  obtain ⟨-, hG, hf⟩ := n71_gp_f_lam hρ M hy0 (hy.trans hyps)
  rcases hy0.eq_or_lt with h | h
  · subst h
    simp only [ofReal_zero, zero_mul, M.zero]
    have := n71_gp_good_real hσ0 (x := n71_gp_x0) (by
      rw [n71_gp_xb, n71_gp_x0]; linarith [Real.pi_gt_three]) le_rfl hs0 hs1
    simpa [n71_gp_x0] using this
  refine n71_gp_good_of_ell hσ0 hG (le_trans (by norm_num)
    (n71_gp_ell_of_K hK hσ0 hσ1 hG ?_)) hs0 hs1
  have hy2 : 0 < y ^ 2 / 2 := by positivity
  have hth := n71_gp_th_mem
  have hpi := Real.pi_gt_three
  have harg : arg (n71_fi (M.u (y * n71_gp_eh))) = n71_gp_th := by
    rw [hf]; exact n71_gp_arg_polar hy2 (by linarith) (by linarith)
  refine n71_gp_mem_Y ?_ (by rw [harg]; exact min_le_right _ _)
    (by rw [harg]; exact le_max_right _ _) ?_
  · rw [hf]; exact mul_ne_zero (by exact_mod_cast hy2.ne') (Complex.exp_ne_zero _)
  · rw [hf, n71_gp_rot_polar]
    have h2 : y ^ 2 / 2 ≤ n71_gp_yp σ ^ 2 / 2 := by
      have := pow_le_pow_left₀ hy0 hy 2; linarith
    have h3 : n71_gp_yp σ ^ 2 / 2 * Real.cos (n71_gp_th - Real.arctan σ) = n71_gam σ := by
      rw [n71_gp_yp, Real.sq_sqrt (by have := n71_e_gam_pos σ; positivity)]; field_simp
    nlinarith

theorem n71_gp_good_plus (hK : n71_gp_K) {ρ : ℝ} (hρ : 0.3855 ≤ ρ) (M : n71_MorseInv ρ)
    {σ : ℝ} (hσ0 : 0.4 ≤ σ) (hσ1 : σ ≤ 8) {l : ℝ} (hl0 : 0 ≤ l) (hl1 : l ≤ 1) :
    n71_gp_good σ
      (M.u ((2 * (n71_gp_v σ + l * (n71_gp_Xp σ - n71_gp_v σ))) ^ (1 / 2 : ℂ))) := by
  obtain ⟨hc, hXre, hXn, hXarg, hXr, -, -, -⟩ := n71_gp_Xp_facts hσ0 hσ1
  set ξ := n71_gp_v σ + l * (n71_gp_Xp σ - n71_gp_v σ) with hξ
  have hγ := n71_e_gam_le σ
  have hγ0 := n71_e_gam_pos σ
  have hφ := n71_gp_arctan_bounds hσ0
  have hpi := Real.pi_gt_three
  have hth := n71_gp_th_mem
  have hvn : ‖n71_gp_v σ‖ ≤ 0.3752 := by
    rw [n71_gp_v, norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one, Complex.norm_real,
      Real.norm_of_nonneg hγ0.le]; linarith
  have hvarg : arg (n71_gp_v σ) = Real.arctan σ := by
    rw [n71_gp_v]; exact n71_gp_arg_polar hγ0 (by linarith) (by linarith)
  have hvre : 0 < (n71_gp_v σ).re := by
    rw [n71_gp_v, re_ofReal_mul, Complex.exp_ofReal_mul_I_re]
    exact mul_pos hγ0 (Real.cos_pos_of_mem_Ioo ⟨by linarith, hφ.2⟩)
  have hvrot : (cexp (-((Real.arctan σ : ℝ) : ℂ) * I) * n71_gp_v σ).re = n71_gam σ := by
    rw [n71_gp_v, n71_gp_rot_polar, sub_self, Real.cos_zero, mul_one]
  obtain ⟨-, hG, hf⟩ := n71_gp_lift_pt hρ M (n71_gp_norm_seg hvn hXn hl0 hl1)
    (n71_gp_sq_half _)
  have hY : n71_fi (M.u ((2 * ξ) ^ (1 / 2 : ℂ))) ∈ n71_gp_Y1 σ ∪ n71_gp_Y2 σ := by
    rw [hf]
    have hs := n71_gp_arg_seg (a := n71_gp_v σ) (b := n71_gp_Xp σ)
      (α := min (Real.arctan σ) n71_gp_th) (β := max (Real.arctan σ) n71_gp_th)
      (by rw [lt_min_iff]; constructor <;> linarith)
      (by rw [max_lt_iff]; constructor <;> linarith) hvre hXr
      (by rw [hvarg]; exact min_le_left _ _) (by rw [hvarg]; exact le_max_left _ _)
      (by rw [hXarg]; exact min_le_right _ _) (by rw [hXarg]; exact le_max_right _ _) hl0 hl1
    obtain ⟨hre, ha1, ha2⟩ := hs
    refine n71_gp_mem_Y (fun h ↦ by rw [h, zero_re] at hre; exact lt_irrefl _ hre) ha1 ha2 ?_
    rw [n71_gp_rot_seg, hvrot, hXre]; nlinarith
  have hg := n71_gp_good_of_ell hσ0 hG (le_trans (by norm_num)
    (n71_gp_ell_of_K hK hσ0 hσ1 hG hY)) le_rfl (by norm_num : (0 : ℝ) ≤ 0.001)
  simpa using hg

lemma n71_gp_v_facts {σ : ℝ} (hσ0 : 0.4 ≤ σ) :
    ‖n71_gp_v σ‖ ≤ 0.3752 ∧ arg (n71_gp_v σ) = Real.arctan σ ∧ 0 < (n71_gp_v σ).re ∧
      (cexp (-((Real.arctan σ : ℝ) : ℂ) * I) * n71_gp_v σ).re = n71_gam σ := by
  have hγ := n71_e_gam_le σ
  have hγ0 := n71_e_gam_pos σ
  have hφ := n71_gp_arctan_bounds hσ0
  have hpi := Real.pi_gt_three
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [n71_gp_v, norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one, Complex.norm_real,
      Real.norm_of_nonneg hγ0.le]; linarith
  · rw [n71_gp_v]; exact n71_gp_arg_polar hγ0 (by linarith) (by linarith)
  · rw [n71_gp_v, re_ofReal_mul, Complex.exp_ofReal_mul_I_re]
    exact mul_pos hγ0 (Real.cos_pos_of_mem_Ioo ⟨by linarith, hφ.2⟩)
  · rw [n71_gp_v, n71_gp_rot_polar, sub_self, Real.cos_zero, mul_one]

theorem n71_gp_good_minus (hK : n71_gp_K) {ρ : ℝ} (hρ : 0.3855 ≤ ρ) (M : n71_MorseInv ρ)
    {σ : ℝ} (hσ0 : 0.4 ≤ σ) (hσ1 : σ ≤ 8) {a : ℝ} (ha1 : n71_gp_xb ≤ a) (ha2 : a < n71_gp_x0)
    (hga : n71_gp_g σ a = n71_gam σ) (hw : ‖n71_fi a‖ ≤ 0.3752)
    (hlow : arg (n71_fi a) < Real.arctan σ → ∀ l ∈ Icc (0 : ℝ) 1,
      (M.u (-(2 * (n71_fi a + l * (n71_gp_v σ - n71_fi a))) ^ (1 / 2 : ℂ))).im ≤ 0)
    {l : ℝ} (hl0 : 0 ≤ l) (hl1 : l ≤ 1) :
    n71_gp_good σ (M.u (-(2 * (n71_fi a + l * (n71_gp_v σ - n71_fi a))) ^ (1 / 2 : ℂ))) := by
  obtain ⟨hvn, hvarg, hvre, hvrot⟩ := n71_gp_v_facts hσ0
  set ξ := n71_fi a + l * (n71_gp_v σ - n71_fi a) with hξ
  have hsq : (-(2 * ξ) ^ (1 / 2 : ℂ)) ^ 2 = 2 * ξ := by rw [neg_sq, n71_gp_sq_half]
  obtain ⟨-, hG, hf⟩ := n71_gp_lift_pt hρ M (n71_gp_norm_seg hw hvn hl0 hl1) hsq
  have hpi := Real.pi_gt_d2
  have hpi2 := Real.pi_lt_d2
  have hφ := n71_gp_arctan_bounds hσ0
  have hth := n71_gp_th_mem
  rw [n71_gp_xb] at ha1; rw [n71_gp_x0] at ha2
  have hℓ : 0.0045 ≤ n71_gp_ell σ (M.u (-(2 * ξ) ^ (1 / 2 : ℂ))) := by
    by_cases harg : arg (n71_fi a) < Real.arctan σ
    · exact n71_gp_ell_of_im hσ0 hG (hlow harg l ⟨hl0, hl1⟩)
    push_neg at harg
    have haG : (a : ℂ) ∈ n71_Gi := ⟨by simp; linarith, by simp; linarith, by simp; norm_num,
      by simp; norm_num⟩
    have hargl := (n71_c2_arg_left haG ha2).2
    have hare : 0 < (n71_fi a).re := by
      rw [(n71_c2_fi_re_im (by linarith) (by linarith)).1]
      have : a + π / 6 ≠ 0 := by intro h; linarith
      positivity
    obtain ⟨hre, h1, h2⟩ := n71_gp_arg_seg (a := n71_fi a) (b := n71_gp_v σ)
      (α := Real.arctan σ) (β := arg (n71_fi a)) (by linarith) (by linarith) hare hvre harg
      le_rfl hvarg.ge (by rw [hvarg]; exact harg) hl0 hl1
    refine n71_gp_ell_of_K hK hσ0 hσ1 hG ?_
    rw [hf]
    refine n71_gp_mem_Y (fun h ↦ by rw [h, zero_re] at hre; exact lt_irrefl _ hre)
      ((min_le_left _ _).trans h1) (h2.trans (le_trans (by linarith) (le_max_right _ _))) ?_
    rw [n71_gp_rot_seg, hvrot]
    rw [n71_gp_g] at hga
    rw [hga]; nlinarith
  have hg := n71_gp_good_of_ell hσ0 hG (le_trans (by norm_num) hℓ) le_rfl
    (by norm_num : (0 : ℝ) ≤ 0.001)
  simpa using hg

end MockTheta.N71
