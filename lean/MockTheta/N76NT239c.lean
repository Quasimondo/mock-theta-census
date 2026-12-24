module

public import MockTheta.N76NT239b
import Mathlib.Tactic

/-!
# v229 Theorem 239 (b), (c), given Lemma P297

* `n76_nl_MJ_le_max`: `x ↦ Γ(x + ½)(R𝗄)^{−x}` is logarithmically convex (`n71_f_g_le_max`), so
  `𝔐_J` is at most the larger of its values at the ends;
* `n76_nl_gx0`: at `x₀ = 0.9γ₀𝗄`: `Γ(x₀ + ½)(R𝗄)^{−x₀} ≤ 800e³·e^{−γ₀𝗄}` (Stirling,
  `V210.gamma_stirling`; `0.9γ₀(1 − log(0.9γ₀/R)) ≥ 0.445 > γ₀ + 0.05`);
* `n76_nl_exp_le`: `e^{−K} ≤ 2J·Γ(J + ½)K^{−J}`;
* (b) `n76_T239b`, (c) `n76_T239c` with `J₀ = ⌊0.9γ₀𝗄⌋` (`n76_nl_J0`), and `n76_T239`.
-/

@[expose] public section

open Complex Set Filter Topology MeasureTheory Metric
open scoped Real Interval

noncomputable section

namespace MockTheta.N76

open MockTheta.V210 MockTheta.N71 MockTheta.N75 MockTheta.V189

/-- `J₀ = ⌊0.9γ₀𝗄⌋`. -/
def n76_nl_J0 (ρ φ : ℝ) : ℕ := ⌊0.9 * 0.39 * n76_nl_k ρ φ⌋₊

lemma n76_nl_rpow_eq {κ : ℝ} (hκ : 0 < κ) (x : ℝ) :
    (0.48 * κ) ^ (-x) = (1 / (0.48 * κ)) ^ x := by
  rw [Real.rpow_neg (by positivity), one_div, Real.inv_rpow (by positivity)]

lemma n76_nl_MJ_le_max {J : ℕ} {κ : ℝ} (hκ : 0 < κ) :
    n76_nl_MJ J κ ≤ max (n71_f_g (1 / (0.48 * κ)) (min (J : ℝ) (0.9 * 0.39 * κ)))
      (n71_f_g (1 / (0.48 * κ)) J) := by
  have hm : 0 ≤ min (J : ℝ) (0.9 * 0.39 * κ) := le_min (Nat.cast_nonneg J) (by positivity)
  refine csSup_le ⟨_, mem_image_of_mem _ ⟨min_le_left _ _, le_rfl⟩⟩ ?_
  rintro y ⟨x, hx, rfl⟩
  show Real.Gamma (x + 1 / 2) * (0.48 * κ) ^ (-x) ≤ _
  rw [n76_nl_rpow_eq hκ]
  exact n71_f_g_le_max (by positivity) hm hx

lemma n76_nl_sq_exp (y : ℝ) (hy : 0 ≤ y) : y ^ 2 ≤ 800 * Real.exp (0.05 * y) := by
  have h := Real.pow_div_factorial_le_exp (x := 0.05 * y) (by positivity) 2
  norm_num [Nat.factorial] at h
  nlinarith

lemma n76_nl_cube_exp (y : ℝ) (hy : 0 ≤ y) : y ^ 3 ≤ 48000 * Real.exp (0.05 * y) := by
  have h := Real.pow_div_factorial_le_exp (x := 0.05 * y) (by positivity) 3
  norm_num [Nat.factorial] at h
  nlinarith

lemma n76_nl_log_le : Real.log (0.9 * 0.39 / 0.48) - 1 ≤ -1.26875 := by
  have h := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 0.9 * 0.39 / 0.48 by norm_num)
  norm_num at h ⊢; linarith

/-- The end `x₀ = 0.9γ₀𝗄` of `𝔐_J`. -/
lemma n76_nl_gx0 {κ : ℝ} (hκ : 1.5 ≤ κ) :
    n71_f_g (1 / (0.48 * κ)) (0.9 * 0.39 * κ) ≤
      Real.exp 3 * 800 * Real.exp (-(0.39 * κ)) := by
  have hκ0 : 0 < κ := by linarith
  set x := 0.9 * 0.39 * κ with hxdef
  have hx0 : 0 < x := by positivity
  have hx : 1 / 2 ≤ x := by simp only [x]; linarith
  have hG := gamma_stirling hx
  have hxp : x * (1 / (0.48 * κ)) = 0.9 * 0.39 / 0.48 := by simp only [x]; field_simp
  have h1 : Real.exp (x * Real.log x - x) * (1 / (0.48 * κ)) ^ x ≤ Real.exp (-(0.44 * κ)) := by
    rw [Real.rpow_def_of_pos (by positivity), ← Real.exp_add]
    refine Real.exp_le_exp.2 ?_
    have e : x * Real.log x - x + Real.log (1 / (0.48 * κ)) * x =
        x * (Real.log (x * (1 / (0.48 * κ))) - 1) := by
      rw [Real.log_mul hx0.ne' (by positivity)]; ring
    rw [e, hxp]
    have h3 := mul_le_mul_of_nonneg_left n76_nl_log_le hx0.le
    simp only [x] at h3 ⊢
    nlinarith
  have hsq : (x + 1 / 2) ^ 2 ≤ 800 * Real.exp (0.05 * κ) := by
    have h := n76_nl_sq_exp κ hκ0.le
    have : x + 1 / 2 ≤ κ := by simp only [x]; linarith
    calc (x + 1 / 2) ^ 2 ≤ κ ^ 2 := by gcongr
      _ ≤ _ := h
  calc n71_f_g (1 / (0.48 * κ)) x = Real.Gamma (x + 1 / 2) * (1 / (0.48 * κ)) ^ x := rfl
    _ ≤ Real.exp 3 * (x + 1 / 2) ^ 2 * Real.exp (x * Real.log x - x) *
          (1 / (0.48 * κ)) ^ x := by gcongr
    _ = Real.exp 3 * (x + 1 / 2) ^ 2 *
          (Real.exp (x * Real.log x - x) * (1 / (0.48 * κ)) ^ x) := by ring
    _ ≤ Real.exp 3 * (800 * Real.exp (0.05 * κ)) * Real.exp (-(0.44 * κ)) := by gcongr
    _ = Real.exp 3 * 800 * Real.exp (-(0.39 * κ)) := by
        rw [show Real.exp 3 * (800 * Real.exp (0.05 * κ)) * Real.exp (-(0.44 * κ)) =
          Real.exp 3 * 800 * (Real.exp (0.05 * κ) * Real.exp (-(0.44 * κ))) by ring,
          ← Real.exp_add]
        ring_nf

/-- `e^{−K} ≤ 2J·Γ(J + ½)K^{−J}`. -/
lemma n76_nl_exp_le {K : ℝ} (hK : 0 < K) {J : ℕ} (hJ : 1 ≤ J) :
    Real.exp (-K) ≤ 2 * J * Real.Gamma ((J : ℝ) + 1 / 2) * (1 / K) ^ J := by
  have h := Real.pow_div_factorial_le_exp (x := K) hK.le J
  have hf : (0 : ℝ) < J.factorial := by exact_mod_cast J.factorial_pos
  have h1 : Real.exp (-K) ≤ J.factorial * (1 / K) ^ J := by
    rw [div_le_iff₀ hf] at h
    rw [Real.exp_neg, one_div_pow, ← div_eq_mul_one_div, inv_eq_one_div,
      div_le_div_iff₀ (Real.exp_pos K) (by positivity)]
    linarith
  have hJ1 : (1 : ℝ) ≤ J := by exact_mod_cast hJ
  have h2 := fact_le_gamma J
  have h3 : √((J : ℝ) + 1 / 2) ≤ 2 * J := by
    rw [Real.sqrt_le_left (by positivity)]; nlinarith
  have hG := Real.Gamma_pos_of_pos (half_pos' J)
  calc Real.exp (-K) ≤ J.factorial * (1 / K) ^ J := h1
    _ ≤ √((J : ℝ) + 1 / 2) * Real.Gamma ((J : ℝ) + 1 / 2) * (1 / K) ^ J := by gcongr
    _ ≤ 2 * J * Real.Gamma ((J : ℝ) + 1 / 2) * (1 / K) ^ J := by gcongr

lemma n76_nl_k_ge {ρ φ : ℝ} (hρ : 0 < ρ) (h1 : n76_nl_psi ≤ φ) (h2 : φ ≤ π / 2) :
    0.92847 / ρ ≤ n76_nl_k ρ φ :=
  div_le_div_of_nonneg_right (n76_nl_cos_ge h1 h2) hρ.le

/-- `𝔐_J(𝗄) ≤ (1 + 1600e³)·J·Γ(J + ½)(γ₀𝗄)^{−J}` for `𝗄 ≥ 1.5`. -/
lemma n76_nl_MJ_le {κ : ℝ} (hκ : 1.5 ≤ κ) {J : ℕ} (hJ : 1 ≤ J) :
    n76_nl_MJ J κ ≤ (1 + 1600 * Real.exp 3) * J * Real.Gamma ((J : ℝ) + 1 / 2) *
      (1 / (0.39 * κ)) ^ J := by
  have hκ0 : 0 < κ := by linarith
  have hJ1 : (1 : ℝ) ≤ J := by exact_mod_cast hJ
  set T := Real.Gamma ((J : ℝ) + 1 / 2) * (1 / (0.39 * κ)) ^ J
  have hG := Real.Gamma_pos_of_pos (half_pos' J)
  have hT : 0 ≤ T := by positivity
  have hgJ : n71_f_g (1 / (0.48 * κ)) J ≤ T := by
    rw [n71_f_g, Real.rpow_natCast]
    have h : 1 / (0.48 * κ) ≤ 1 / (0.39 * κ) :=
      one_div_le_one_div_of_le (by positivity) (by linarith)
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) h J) hG.le
  have hgx : n71_f_g (1 / (0.48 * κ)) (0.9 * 0.39 * κ) ≤ 1600 * Real.exp 3 * J * T := by
    refine (n76_nl_gx0 hκ).trans ?_
    have h := n76_nl_exp_le (K := 0.39 * κ) (by positivity) hJ
    calc Real.exp 3 * 800 * Real.exp (-(0.39 * κ)) ≤ Real.exp 3 * 800 * (2 * J * T) := by
          gcongr; simp only [T]; linarith
      _ = 1600 * Real.exp 3 * J * T := by ring
  have hgJ0 := n71_f_g_pos (p := 1 / (0.48 * κ)) (by positivity) (Nat.cast_nonneg J)
  have hgx0 := n71_f_g_pos (p := 1 / (0.48 * κ)) (x := 0.9 * 0.39 * κ) (by positivity)
    (by positivity)
  refine (n76_nl_MJ_le_max hκ0).trans ?_
  have hJT : T ≤ J * T := le_mul_of_one_le_left hT hJ1
  have e : (1 + 1600 * Real.exp 3) * J * Real.Gamma ((J : ℝ) + 1 / 2) *
      (1 / (0.39 * κ)) ^ J = J * T + 1600 * Real.exp 3 * J * T := by simp only [T]; ring
  rw [e]
  have h0 : 0 ≤ 1600 * Real.exp 3 * J * T := by positivity
  rcases le_total (J : ℝ) (0.9 * 0.39 * κ) with h | h
  · rw [min_eq_left h, max_self]; linarith
  · rw [min_eq_right h]
    exact max_le (by linarith) (by linarith)

/-- **Theorem 239 (b)** of v229: for `τ ∈ 𝒰₀` and every `J ≥ 1`,
`|𝔯_J|, |𝔯′_J| ≤ C·J²·Γ(J + ½)·(γ₀𝗄)^{−J} ≤ C·J²·Γ(J + ½)·(|τ|/0.3621)^J`.

Scope: setting of `n76_T239a`; Lemma P297 is the hypothesis `n76_nl_P297`.

[formalises: v229 Theorem 239 (b, given Lemma P297)] -/
theorem n76_T239b (hP : n76_nl_P297) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ ρ φ : ℝ, ∀ J : ℕ, 0 < ρ → ρ ≤ 1 / 2 → n76_nl_psi ≤ φ → φ < π / 2 →
      1 ≤ J →
      ‖n76_nl_r J (ρ * cexp (φ * I))‖ ≤
        C * J ^ 2 * Real.Gamma ((J : ℝ) + 1 / 2) * (1 / (0.39 * n76_nl_k ρ φ)) ^ J ∧
      ‖n76_nl_r2 J (ρ * cexp (φ * I))‖ ≤
        C * J ^ 2 * Real.Gamma ((J : ℝ) + 1 / 2) * (1 / (0.39 * n76_nl_k ρ φ)) ^ J ∧
      C * J ^ 2 * Real.Gamma ((J : ℝ) + 1 / 2) * (1 / (0.39 * n76_nl_k ρ φ)) ^ J ≤
        C * J ^ 2 * Real.Gamma ((J : ℝ) + 1 / 2) * (ρ / 0.3621) ^ J := by
  obtain ⟨C, hC0, hC⟩ := n76_T239a hP
  set C3 := 1 + 1600 * Real.exp 3
  have hC3 : 0 ≤ C3 := by positivity
  refine ⟨C * (2 + C3), by positivity, fun ρ φ J hρ hρ2 hφ1 hφ2 hJ ↦ ?_⟩
  set κ := n76_nl_k ρ φ
  have hκ : 1.5 ≤ κ := by
    have h := n76_nl_k_ge hρ hφ1 hφ2.le
    have : 0.92847 / (1 / 2) ≤ 0.92847 / ρ := by gcongr
    linarith
  have hκ0 : 0 < κ := by linarith
  have hJ1 : (1 : ℝ) ≤ J := by exact_mod_cast hJ
  set T := Real.Gamma ((J : ℝ) + 1 / 2) * (1 / (0.39 * κ)) ^ J
  have hG := Real.Gamma_pos_of_pos (half_pos' J)
  have hT : 0 ≤ T := by positivity
  have hE := n76_nl_exp_le (K := 0.39 * κ) (by positivity) hJ
  have hM := n76_nl_MJ_le hκ hJ
  have hsum : Real.exp (-(0.39 * κ)) + J * n76_nl_MJ J κ ≤ (2 + C3) * (J ^ 2 * T) := by
    have h1 : Real.exp (-(0.39 * κ)) ≤ 2 * J * T := by simp only [T]; linarith
    have h2 : (J : ℝ) * n76_nl_MJ J κ ≤ J * (C3 * J * T) := by
      gcongr; simp only [T, C3]; linarith
    have h3 : 2 * J * T ≤ 2 * (J ^ 2 * T) := by
      have : (J : ℝ) ≤ J ^ 2 := by nlinarith
      nlinarith
    nlinarith
  obtain ⟨h1, h2⟩ := hC ρ φ J hρ hρ2 hφ1 hφ2 hJ
  have e : C * (2 + C3) * J ^ 2 * Real.Gamma ((J : ℝ) + 1 / 2) * (1 / (0.39 * κ)) ^ J =
      C * ((2 + C3) * (J ^ 2 * T)) := by simp only [T]; ring
  refine ⟨?_, ?_, ?_⟩
  · rw [e]; exact h1.trans (by gcongr)
  · rw [e]; exact h2.trans (by gcongr)
  · have h0 := n76_nl_gk_ge hρ hφ1 hφ2.le
    rw [div_le_iff₀ hρ] at h0
    have h : 1 / (0.39 * κ) ≤ ρ / 0.3621 := by
      rw [div_le_div_iff₀ (by positivity) (by norm_num)]; linarith
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) h J) (by positivity)

/-- **Theorem 239 (c)** of v229: for `τ ∈ 𝒰₀` with `|τ| ≤ 0.3` and `J₀ = ⌊0.9γ₀𝗄⌋`: `J₀ ≥ 1`
and `|𝔯_{J₀}|, |𝔯′_{J₀}| ≤ C·e^{−γ₀𝗄} ≤ C·e^{−0.3621/|τ|}`.

Scope: setting of `n76_T239a`; Lemma P297 is the hypothesis `n76_nl_P297`.

[formalises: v229 Theorem 239 (c, given Lemma P297)] -/
theorem n76_T239c (hP : n76_nl_P297) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ ρ φ : ℝ, 0 < ρ → ρ ≤ 0.3 → n76_nl_psi ≤ φ → φ < π / 2 →
      1 ≤ n76_nl_J0 ρ φ ∧
      ‖n76_nl_r (n76_nl_J0 ρ φ) (ρ * cexp (φ * I))‖ ≤
        C * Real.exp (-(0.39 * n76_nl_k ρ φ)) ∧
      ‖n76_nl_r2 (n76_nl_J0 ρ φ) (ρ * cexp (φ * I))‖ ≤
        C * Real.exp (-(0.39 * n76_nl_k ρ φ)) ∧
      C * Real.exp (-(0.39 * n76_nl_k ρ φ)) ≤ C * Real.exp (-(0.3621 / ρ)) := by
  obtain ⟨C, hC0, hC⟩ := n76_T239a hP
  set C4 := 1 + 4 * Real.exp 3 * 48000
  refine ⟨C * C4, by positivity, fun ρ φ hρ hρ3 hφ1 hφ2 ↦ ?_⟩
  set κ := n76_nl_k ρ φ with hκdef
  have hκ : 3 ≤ κ := by
    have h := n76_nl_k_ge hρ hφ1 hφ2.le
    have : 0.92847 / 0.3 ≤ 0.92847 / ρ := by gcongr
    linarith
  have hκ0 : 0 < κ := by linarith
  set J₀ := n76_nl_J0 ρ φ with hJ0def
  set x := 0.9 * 0.39 * κ with hxdef
  have hJx : (J₀ : ℝ) ≤ x := Nat.floor_le (by positivity)
  have hxJ : x < J₀ + 1 := Nat.lt_floor_add_one x
  have hJ : 1 ≤ J₀ := Nat.le_floor (by push_cast; linarith)
  have hJ1 : (1 : ℝ) ≤ J₀ := by exact_mod_cast hJ
  set Ex := Real.exp (-(0.39 * κ))
  have hEx : 0 ≤ Ex := (Real.exp_pos _).le
  -- `J₀·𝔐_{J₀} ≤ 4e³·48000·e^{−γ₀𝗄}`
  have hM : (J₀ : ℝ) * n76_nl_MJ J₀ κ ≤ 4 * Real.exp 3 * 48000 * Ex := by
    have hm := n76_nl_MJ_le_max (J := J₀) hκ0
    rw [min_eq_left hJx, max_self] at hm
    have hJt : (J₀ : ℝ) * (1 / κ) ≤ 0.9 * 0.39 := by
      rw [mul_one_div, div_le_iff₀ hκ0]; linarith
    have hJ' : 0.9 * 0.39 / (1 / κ) - 1 ≤ J₀ := by
      rw [div_div_eq_mul_div, div_one]; linarith
    have hκc : 0.9 * 0.39 * (1 / 0.48) ≤ Real.exp 1 := by
      have := Real.exp_one_gt_d9; norm_num at this ⊢; linarith
    have hg := n71_f_gamJ hJ (t := 1 / κ) (κ := 0.9 * 0.39) (c := 1 / 0.48) (by positivity)
      (by norm_num) (by norm_num) hJt hJ' hκc
    have ep : 1 / κ * (1 / 0.48) = 1 / (0.48 * κ) := by field_simp
    rw [ep] at hg
    have hl : 0.9 * 0.39 / (1 / κ) * (Real.log (0.9 * 0.39 * (1 / 0.48)) - 1) ≤
        -(0.44 * κ) := by
      have h := n76_nl_log_le
      rw [show (0.9 * 0.39 * (1 / 0.48) : ℝ) = 0.9 * 0.39 / 0.48 by norm_num,
        div_div_eq_mul_div, div_one]
      nlinarith
    have he : Real.exp 1 / (0.9 * 0.39 * (1 / 0.48)) ≤ 4 := by
      rw [div_le_iff₀ (by norm_num)]
      have := Real.exp_one_lt_d9; norm_num at this ⊢; linarith
    have hJk : (J₀ : ℝ) + 1 / 2 ≤ κ := by simp only [x] at hJx; linarith
    have hJk' : (J₀ : ℝ) ≤ κ := by linarith
    have hcube := n76_nl_cube_exp κ hκ0.le
    calc (J₀ : ℝ) * n76_nl_MJ J₀ κ ≤ J₀ * n71_f_g (1 / (0.48 * κ)) J₀ := by gcongr
      _ ≤ J₀ * (Real.exp 3 * ((J₀ : ℝ) + 1 / 2) ^ 2 * 4 * Real.exp (-(0.44 * κ))) := by
          gcongr
          refine hg.trans ?_
          gcongr
      _ ≤ κ * (Real.exp 3 * κ ^ 2 * 4 * Real.exp (-(0.44 * κ))) := by gcongr
      _ = 4 * Real.exp 3 * κ ^ 3 * Real.exp (-(0.44 * κ)) := by ring
      _ ≤ 4 * Real.exp 3 * (48000 * Real.exp (0.05 * κ)) * Real.exp (-(0.44 * κ)) := by
          gcongr
      _ = 4 * Real.exp 3 * 48000 * Ex := by
          show _ = 4 * Real.exp 3 * 48000 * Real.exp (-(0.39 * κ))
          rw [show 4 * Real.exp 3 * (48000 * Real.exp (0.05 * κ)) * Real.exp (-(0.44 * κ)) =
            4 * Real.exp 3 * 48000 * (Real.exp (0.05 * κ) * Real.exp (-(0.44 * κ))) by ring,
            ← Real.exp_add]
          ring_nf
  obtain ⟨h1, h2⟩ := hC ρ φ J₀ hρ (by linarith) hφ1 hφ2 hJ
  have hs : C * (Ex + J₀ * n76_nl_MJ J₀ κ) ≤ C * C4 * Ex := by
    have := mul_le_mul_of_nonneg_left (add_le_add (le_refl Ex) hM) hC0
    calc C * (Ex + J₀ * n76_nl_MJ J₀ κ) ≤ C * (Ex + 4 * Real.exp 3 * 48000 * Ex) := this
      _ = C * C4 * Ex := by simp only [C4]; ring
  refine ⟨hJ, h1.trans hs, h2.trans hs, ?_⟩
  exact mul_le_mul_of_nonneg_left
    (Real.exp_le_exp.2 (by linarith [n76_nl_gk_ge hρ hφ1 hφ2.le])) (by positivity)

/-- **Theorem 239** of v229, given Lemma P297: (a), (b) and (c).

Scope: setting of `n76_T239a`; Lemma P297 is the hypothesis `n76_nl_P297`.

[formalises: v229 Theorem 239 (given Lemma P297)] -/
theorem n76_T239 (hP : n76_nl_P297) :
    type_of% (n76_T239a hP) ∧ type_of% (n76_T239b hP) ∧ type_of% (n76_T239c hP) :=
  ⟨n76_T239a hP, n76_T239b hP, n76_T239c hP⟩

end MockTheta.N76
