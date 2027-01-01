module

public import MockTheta.N74DC12
public import MockTheta.N74DP102iv
import Mathlib.Tactic

/-!
# v120 Corollary 13, given Theorems 122 and 123

Notation of `MockTheta.N74DC12` and `MockTheta.N74DP102iv`: `t = −2πix`, `A_c`, `B_c`, `M_c`,
`N_c` (`cA`, `cB`, `cM`, `n74_d_N`), `Q̃^{1/4} = crt x`, `κ`, `Cl₂ = Cl₂(π/3)`,
`exp(i·Cl₂/t) = n74_d_eC x`, `exp(−i·Cl₂/t) = n74_d_fC x`.

* `n74_d_thm123`: the statement of Theorem 123 of v120 (`N_c = κ·e^{iπc/3}·exp(−i·Cl₂/t)·
  (1 + O(|t|))` uniformly on `0 < arg x ≤ arctan ½`), used as a hypothesis;
* `n74_d_not_modGrowth`: a function with `|f| ≥ c·exp(Cl₂·cos ε/|t|)` on every ray
  `0 < ε ≤ arctan ½` does not have modular growth at the cusp;
* `n74_d_cor13` (part tag): (i), (ii), (iii) on every sector `ε₁ ≤ arg x ≤ arctan ½`, from the
  exact solution of the system (Lemma P102 (iv), `n74_d_lemmaP102_iv`) and the expansions of
  `Ẽ`, `Õ` at small `Q̃` (`n74_d_cE_approx`, `n74_d_cO_approx`).
-/

@[expose] public section

open Complex Filter Topology
open scoped Real

noncomputable section

namespace MockTheta.N74

open MockTheta.V118C MockTheta.V189

/-- `exp(−i·Cl₂(π/3)/t)`. -/
def n74_d_fC (x : ℂ) : ℂ := cexp (-(I * (Cl2 (π / 3) : ℂ) / n74_d_t x))

/-- **Theorem 123 of v120** (used as a hypothesis): for every real `c`, uniformly for
`0 < arg x ≤ arctan ½`, `N_c = κ·e^{iπc/3}·exp(−i·Cl₂/t)·(1 + O(|t|))`. -/
def n74_d_thm123 : Prop :=
  ∀ c : ℝ, ∃ C r₀ : ℝ, 0 < r₀ ∧ ∀ x : ℂ, x ≠ 0 → 0 < arg x → arg x ≤ Real.arctan (1 / 2) →
    ‖x‖ ≤ r₀ → ‖n74_d_N x c - n74_d_κ * cexp (π * I * c / 3) * n74_d_fC x‖ ≤
      C * ‖n74_d_t x‖ * ‖n74_d_fC x‖

lemma n74_d_fC_norm {x : ℂ} (hx : x ≠ 0) :
    ‖n74_d_fC x‖ = Real.exp (Cl2 (π / 3) * Real.cos (arg x) / (2 * π * ‖x‖)) := by
  have e : n74_d_fC x = (n74_d_eC x)⁻¹ := by rw [n74_d_fC, n74_d_eC, Complex.exp_neg]
  rw [e, norm_inv, n74_d_eC_norm hx, Real.exp_neg, inv_inv]

lemma n74_d_norm_exp_c' (c : ℝ) : ‖cexp (π * I * c / 3)‖ = 1 := by
  rw [norm_exp]; simp

lemma n74_d_cN_le (h : n74_d_thm123) (c : ℝ) : ∃ C r₀ : ℝ, 0 ≤ C ∧ 0 < r₀ ∧ ∀ x : ℂ, x ≠ 0 →
    0 < arg x → arg x ≤ Real.arctan (1 / 2) → ‖x‖ ≤ r₀ →
      ‖n74_d_N x c - n74_d_κ * cexp (π * I * c / 3) * n74_d_fC x‖ ≤
        C * ‖n74_d_t x‖ * ‖n74_d_fC x‖ ∧
      ‖n74_d_N x c‖ ≤ (n74_d_κ + C * ‖n74_d_t x‖) * ‖n74_d_fC x‖ := by
  obtain ⟨C, r₀, hr₀, hC⟩ := h c
  refine ⟨|C|, r₀, abs_nonneg _, hr₀, fun x hx h1 h2 h3 ↦ ?_⟩
  have h4 := hC x hx h1 h2 h3
  have hC' : C * ‖n74_d_t x‖ * ‖n74_d_fC x‖ ≤ |C| * ‖n74_d_t x‖ * ‖n74_d_fC x‖ := by
    gcongr; exact le_abs_self C
  refine ⟨h4.trans hC', ?_⟩
  have hm := norm_sub_norm_le (n74_d_N x c) (n74_d_κ * cexp (π * I * c / 3) * n74_d_fC x)
  rw [norm_mul, norm_mul, n74_d_norm_exp_c', Complex.norm_real,
    Real.norm_of_nonneg n74_d_κ_pos.le, mul_one] at hm
  nlinarith

lemma n74_d_cM_le' (h : n74_d_thm122) (c : ℝ) : ∃ C r₀ : ℝ, 0 ≤ C ∧ 0 < r₀ ∧ ∀ x : ℂ, x ≠ 0 →
    0 < arg x → arg x ≤ Real.arctan (1 / 2) → ‖x‖ ≤ r₀ →
      ‖cM x c - n74_d_κ * cexp (-(π * I * c / 3)) * n74_d_eC x‖ ≤
        C * ‖n74_d_t x‖ * ‖n74_d_eC x‖ ∧
      ‖cM x c‖ ≤ (n74_d_κ + C * ‖n74_d_t x‖) * ‖n74_d_eC x‖ := by
  obtain ⟨C, r₀, hr₀, hC⟩ := h c
  refine ⟨|C|, r₀, abs_nonneg _, hr₀, fun x hx h1 h2 h3 ↦ ?_⟩
  have h4 := hC x hx h1 h2 h3
  have hC' : C * ‖n74_d_t x‖ * ‖n74_d_eC x‖ ≤ |C| * ‖n74_d_t x‖ * ‖n74_d_eC x‖ := by
    gcongr; exact le_abs_self C
  refine ⟨h4.trans hC', ?_⟩
  have hm := norm_sub_norm_le (cM x c) (n74_d_κ * cexp (-(π * I * c / 3)) * n74_d_eC x)
  rw [norm_mul, norm_mul, n74_d_norm_exp_c, Complex.norm_real,
    Real.norm_of_nonneg n74_d_κ_pos.le, mul_one] at hm
  nlinarith

lemma n74_d_cYt_norm (x : ℂ) (c : ℝ) : ‖cYt x c‖ = ‖crt x‖ := by
  rw [cYt, norm_mul, norm_mul, norm_neg, norm_I, norm_exp]
  simp

/-! ### A lower bound on every ray excludes modular growth -/

/-- If `|f(y·e^{iε})| ≥ c·exp(Cl₂·cos ε/(2πy))` for small `y` on every ray `0 < ε ≤ arctan ½`,
then `f` does not have modular growth at the cusp. -/
theorem n74_d_not_modGrowth {f : ℂ → ℂ} (hlow : ∀ ε : ℝ, 0 < ε → ε ≤ Real.arctan (1 / 2) →
    ∃ c r₀ : ℝ, 0 < c ∧ 0 < r₀ ∧ ∀ y : ℝ, 0 < y → y ≤ r₀ →
      c * Real.exp (Cl2 (π / 3) * Real.cos ε / (2 * π * y)) ≤ ‖f ((y : ℂ) * cexp (ε * I))‖) :
    ¬ n74_d_modGrowth f := by
  rintro ⟨D, hD⟩
  have hpi := Real.pi_pos
  obtain ⟨ε, hε0, hε1, hgood⟩ := n74_d_good_ray D
  have hεπ : ε < π / 2 := hε1.trans_lt n74_d_arctan_lt
  set a := Cl2 (π / 3) * Real.cos ε / (2 * π) - 2 * D * Real.sin ε
  have ha : 0 < a := by simp only [a]; linarith
  obtain ⟨C, B, s, hs, hb⟩ := hD ε hε0
  obtain ⟨M, hM, hm⟩ := n74_d_absorb C B (half_pos ha)
  obtain ⟨c, r₀, hc, hr₀, hl⟩ := hlow ε hε0 hε1
  set y := min (min r₀ s) (min 1 (a / (2 * (M / c + 1))))
  have hy : 0 < y := lt_min (lt_min hr₀ hs) (lt_min one_pos (div_pos ha (by positivity)))
  have hyr : y ≤ r₀ := (min_le_left _ _).trans (min_le_left _ _)
  have hys : y ≤ s := (min_le_left _ _).trans (min_le_right _ _)
  have hy1 : y ≤ 1 := (min_le_right _ _).trans (min_le_left _ _)
  have hya : y ≤ a / (2 * (M / c + 1)) := (min_le_right _ _).trans (min_le_right _ _)
  set x : ℂ := (y : ℂ) * cexp (ε * I)
  have hxn : ‖x‖ = y := n74_d_ray_norm hy ε
  have hxa : arg x = ε := n74_d_ray_arg hy (by linarith) (by linarith)
  have hx0 : x ≠ 0 := by rw [← norm_pos_iff, hxn]; exact hy
  have hxim : x.im = y * Real.sin ε := n74_d_ray_im y ε
  have h1 := hb x hx0 (by rw [hxa]) (by rw [hxa]; linarith) (by rw [hxn]; exact hys)
  rw [hxn, hxim] at h1
  have h0 : 0 ≤ C * y ^ (-B) :=
    (mul_nonneg_iff_of_pos_right (Real.exp_pos _)).1 ((norm_nonneg _).trans h1)
  have h2 := hl y hy hyr
  have e1 : 2 * D * (y * Real.sin ε) / y ^ 2 = 2 * D * Real.sin ε / y := by field_simp
  have e2 : Cl2 (π / 3) * Real.cos ε / (2 * π * y) = a / 2 / y + a / 2 / y +
      2 * D * Real.sin ε / y := by simp only [a]; field_simp; ring
  rw [e1] at h1
  rw [e2, Real.exp_add, Real.exp_add] at h2
  have h3 : c * (Real.exp (a / 2 / y) * Real.exp (a / 2 / y)) * Real.exp (2 * D * Real.sin ε / y)
      ≤ M * Real.exp (a / 2 / y) * Real.exp (2 * D * Real.sin ε / y) := by
    calc _ = c * (Real.exp (a / 2 / y) * Real.exp (a / 2 / y) *
          Real.exp (2 * D * Real.sin ε / y)) := by ring
      _ ≤ _ := h2.trans h1
      _ ≤ _ := mul_le_mul_of_nonneg_right (hm y hy hy1) (Real.exp_pos _).le
  have h4 := le_of_mul_le_mul_right h3 (Real.exp_pos _)
  rw [← mul_assoc] at h4
  have h5 := le_of_mul_le_mul_right h4 (Real.exp_pos _)
  have h6 : Real.exp (a / 2 / y) ≤ M / c := by rw [le_div_iff₀ hc]; linarith
  have hbig : M / c + 1 ≤ a / 2 / y := by
    rw [le_div_iff₀ hy]
    rw [le_div_iff₀ (by positivity)] at hya
    linarith [show (M / c + 1) * y = y * (2 * (M / c + 1)) / 2 by ring]
  have := Real.add_one_le_exp (a / 2 / y)
  linarith

/-! ### Corollary 13 -/

/-- The common estimates on a sector `ε₁ ≤ arg x ≤ arctan ½`. -/
lemma n74_d_sector {ε₁ : ℝ} (hε₁ : 0 < ε₁) : ∃ R₁ K₂ r₁ : ℝ, 0 ≤ R₁ ∧ 0 ≤ K₂ ∧ 0 < r₁ ∧
    ∀ x : ℂ, x ≠ 0 → ε₁ ≤ arg x → arg x ≤ Real.arctan (1 / 2) → ‖x‖ ≤ r₁ →
      0 < arg x ∧ 0 < x.im ∧ ‖n74_d_t x‖ ≤ 1 ∧ ‖crt x‖ ≤ 1 / 2 ∧
      ‖crt x‖ ≤ R₁ * ‖n74_d_t x‖ ∧ ‖n74_d_eC x‖ ≤ K₂ * ‖n74_d_t x‖ ∧
      ‖n74_d_eC x‖ ≤ 1 ∧ ‖n74_d_eC x‖ * ‖n74_d_fC x‖ = 1 := by
  have hpi := Real.pi_pos
  set ε₂ := min ε₁ 1
  have hε₂ : 0 < ε₂ := lt_min hε₁ one_pos
  have hs1 : 0 < Real.sin ε₂ :=
    Real.sin_pos_of_pos_of_lt_pi hε₂ (by linarith [min_le_right ε₁ 1, Real.pi_gt_three])
  have hca : 0 < Real.cos (Real.arctan (1 / 2)) := Real.cos_arctan_pos _
  set c₀ := Cl2 (π / 3) * Real.cos (Real.arctan (1 / 2)) / (2 * π)
  have hc₀ : 0 < c₀ := by have := n74_d_Cl2_ge; positivity
  refine ⟨1 / (π ^ 2 * Real.sin ε₂), 1 / (2 * π * c₀),
    min (1 / (2 * π)) (π * Real.sin ε₂ / 4), by positivity, by positivity, by positivity,
    fun x hx he1 he2 hxr ↦ ?_⟩
  have hx0 : 0 < ‖x‖ := norm_pos_iff.2 hx
  have ha0 : 0 < arg x := lt_of_lt_of_le hε₁ he1
  have haπ : arg x < π / 2 := he2.trans_lt n74_d_arctan_lt
  have him : 0 < x.im := by
    rw [← Complex.norm_mul_sin_arg]
    exact mul_pos hx0 (Real.sin_pos_of_pos_of_lt_pi ha0 (by linarith))
  have hT := n74_d_t_norm x
  have hr := n74_d_crt_le hx hε₂ ((min_le_left _ _).trans he1) haπ.le
  have hxr1 : ‖x‖ ≤ 1 / (2 * π) := hxr.trans (min_le_left _ _)
  have hxr2 : ‖x‖ ≤ π * Real.sin ε₂ / 4 := hxr.trans (min_le_right _ _)
  have hcos : Real.cos (Real.arctan (1 / 2)) ≤ Real.cos (arg x) :=
    Real.cos_le_cos_of_nonneg_of_le_pi ha0.le (by linarith [n74_d_arctan_lt]) he2
  have hcos0 : 0 ≤ Real.cos (arg x) := Real.cos_nonneg_of_mem_Icc ⟨by linarith, by linarith⟩
  have hCl := n74_d_Cl2_ge
  refine ⟨ha0, him, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [hT]; rw [le_div_iff₀ (by positivity)] at hxr1; linarith
  · refine hr.trans ?_
    rw [div_le_iff₀ (by positivity)]; linarith
  · rw [hT]; refine hr.trans (le_of_eq ?_); field_simp
  · rw [n74_d_eC_norm hx, hT]
    calc Real.exp (-(Cl2 (π / 3) * Real.cos (arg x) / (2 * π * ‖x‖)))
        ≤ Real.exp (-(c₀ / ‖x‖)) := by
          apply Real.exp_le_exp.2
          have h' : c₀ ≤ Cl2 (π / 3) * Real.cos (arg x) / (2 * π) := by
            simp only [c₀]; gcongr
          have : c₀ / ‖x‖ ≤ Cl2 (π / 3) * Real.cos (arg x) / (2 * π * ‖x‖) := by
            rw [← div_div]; gcongr
          linarith
      _ ≤ ‖x‖ / c₀ := n74_d_exp_neg_div_le hc₀ hx0
      _ = 1 / (2 * π * c₀) * (2 * π * ‖x‖) := by field_simp
  · rw [n74_d_eC_norm hx]
    apply Real.exp_le_one_iff.2
    have : 0 ≤ Cl2 (π / 3) * Real.cos (arg x) / (2 * π * ‖x‖) := by positivity
    linarith
  · rw [n74_d_eC_norm hx, n74_d_fC_norm hx, ← Real.exp_add]; simp

/-- **(i)**: `B_c = κ·e^{iπc/3}·exp(−i·Cl₂/t)·(1 + O(|t|))`. -/
theorem n74_d_cor13_i (h122 : n74_d_thm122) (h123 : n74_d_thm123) (c : ℝ) {ε₁ : ℝ}
    (hε₁ : 0 < ε₁) : ∃ C r₀ : ℝ, 0 ≤ C ∧ 0 < r₀ ∧ ∀ x : ℂ, x ≠ 0 → ε₁ ≤ arg x →
      arg x ≤ Real.arctan (1 / 2) → ‖x‖ ≤ r₀ →
      ‖cB x c - n74_d_κ * cexp (π * I * c / 3) * n74_d_fC x‖ ≤
        C * ‖n74_d_t x‖ * ‖n74_d_fC x‖ := by
  obtain ⟨C₁, r₁, hC₁, hr₁, h1⟩ := n74_d_cM_le' h122 c
  obtain ⟨C₂, r₂, hC₂, hr₂, h2⟩ := n74_d_cN_le h123 c
  obtain ⟨R₁, K₂, r₃, hR₁, hK₂, hr₃, h3⟩ := n74_d_sector hε₁
  have hL := n74_d_L_pos
  have hκ := n74_d_κ_pos
  set K := 2 + 2 / n74_d_L
  have hK : 0 ≤ K := by positivity
  refine ⟨K * R₁ * (2 * n74_d_κ + C₁ + C₂) + C₂, min (min r₁ r₂) r₃, by positivity,
    lt_min (lt_min hr₁ hr₂) hr₃, fun x hx he1 he2 hxr ↦ ?_⟩
  have hxr1 : ‖x‖ ≤ r₁ := hxr.trans ((min_le_left _ _).trans (min_le_left _ _))
  have hxr2 : ‖x‖ ≤ r₂ := hxr.trans ((min_le_left _ _).trans (min_le_right _ _))
  have hxr3 : ‖x‖ ≤ r₃ := hxr.trans (min_le_right _ _)
  obtain ⟨ha0, him, hT1, hrh, hrT, -, he1', hef⟩ := h3 x hx he1 he2 hxr3
  obtain ⟨-, hM⟩ := h1 x hx ha0 he2 hxr1
  obtain ⟨hNm, hN⟩ := h2 x hx ha0 he2 hxr2
  set T := ‖n74_d_t x‖
  set r := crt x
  set e := ‖n74_d_eC x‖
  set F := ‖n74_d_fC x‖
  have hT0 : 0 ≤ T := norm_nonneg _
  have hF0 : 0 ≤ F := norm_nonneg _
  have heF : e ≤ F := by
    have h0 : 0 ≤ e := norm_nonneg _
    nlinarith
  have hr0 : r ≠ 0 := crt_ne_zero x
  have hY : ‖cYt x c‖ ≤ 1 := by rw [n74_d_cYt_norm]; linarith
  have hY2 : ‖r ^ 2 * cYt x c‖ ≤ 1 := by
    rw [norm_mul, norm_pow, n74_d_cYt_norm]
    have : ‖r‖ ^ 2 * ‖r‖ ≤ 1 := by
      have := norm_nonneg r; nlinarith
    exact this
  have hr4 : ‖r‖ ^ 4 ≤ R₁ * T := by
    have := norm_nonneg r
    have : ‖r‖ ^ 4 ≤ ‖r‖ := by
      have h3 : ‖r‖ ^ 3 ≤ 1 := pow_le_one₀ (norm_nonneg _) (by linarith)
      nlinarith
    linarith
  -- `Ẽ(Ỹ) − 1` and `Õ(Q̃^{1/2}Ỹ)`
  have hE1 := n74_d_cE_approx hr0 hrh hY
  have hO2 : ‖cO r (r ^ 2 * cYt x c)‖ ≤ K * ‖r‖ ^ 4 := by
    have h4 := n74_d_cO_approx hr0 hrh hY2
    have h5 : ‖r * (r ^ 2 * cYt x c) / (1 - r ^ 4)‖ ≤ 2 * ‖r‖ ^ 4 := by
      rw [norm_div, norm_mul, norm_mul, norm_pow, n74_d_cYt_norm]
      have h6 : 1 / 2 ≤ ‖1 - r ^ 4‖ := by
        have := norm_sub_norm_le (1 : ℂ) (r ^ 4)
        rw [norm_one, norm_pow] at this
        have : ‖r‖ ^ 4 ≤ 1 / 2 := by
          have := norm_nonneg r
          calc ‖r‖ ^ 4 ≤ (1 / 2) ^ 4 := by gcongr
            _ ≤ 1 / 2 := by norm_num
        linarith
      rw [div_le_iff₀ (by linarith)]
      have : 0 ≤ ‖r‖ * (‖r‖ ^ 2 * ‖r‖) := by positivity
      nlinarith
    have h7 : ‖r‖ ^ 9 ≤ ‖r‖ ^ 4 := pow_le_pow_of_le_one (norm_nonneg _) (by linarith) (by norm_num)
    have := norm_le_insert' (cO r (r ^ 2 * cYt x c)) (r * (r ^ 2 * cYt x c) / (1 - r ^ 4))
    calc ‖cO r (r ^ 2 * cYt x c)‖ ≤ ‖r * (r ^ 2 * cYt x c) / (1 - r ^ 4)‖ +
          ‖cO r (r ^ 2 * cYt x c) - r * (r ^ 2 * cYt x c) / (1 - r ^ 4)‖ := by
          have := norm_add_le (r * (r ^ 2 * cYt x c) / (1 - r ^ 4))
            (cO r (r ^ 2 * cYt x c) - r * (r ^ 2 * cYt x c) / (1 - r ^ 4))
          rwa [add_sub_cancel] at this
      _ ≤ 2 * ‖r‖ ^ 4 + 2 * ‖r‖ ^ 4 / n74_d_L := by
          gcongr
          exact h4.trans (by gcongr)
      _ = K * ‖r‖ ^ 4 := by simp only [K]; ring
  -- the exact solution
  have hsol := (n74_d_lemmaP102_iv him c).2.2
  have key : cB x c - n74_d_κ * cexp (π * I * c / 3) * n74_d_fC x =
      (cE r (cYt x c) - 1) * n74_d_N x c +
        (n74_d_N x c - n74_d_κ * cexp (π * I * c / 3) * n74_d_fC x) -
        cO r (r ^ 2 * cYt x c) * cM x c := by
    rw [hsol]; ring
  rw [key]
  have b1 : ‖(cE r (cYt x c) - 1) * n74_d_N x c‖ ≤ K * (R₁ * T) * ((n74_d_κ + C₂) * F) := by
    rw [norm_mul]
    refine mul_le_mul ?_ (hN.trans ?_) (norm_nonneg _) (by positivity)
    · refine hE1.trans ?_
      calc 2 * ‖r‖ ^ 4 / n74_d_L ≤ 2 * ‖r‖ ^ 4 / n74_d_L + 2 * ‖r‖ ^ 4 :=
            le_add_of_nonneg_right (by positivity)
        _ = K * ‖r‖ ^ 4 := by simp only [K]; ring
        _ ≤ K * (R₁ * T) := by gcongr
    · exact mul_le_mul_of_nonneg_right (by linarith [mul_le_of_le_one_right hC₂ hT1]) hF0
  have b3 : ‖cO r (r ^ 2 * cYt x c) * cM x c‖ ≤ K * (R₁ * T) * ((n74_d_κ + C₁) * F) := by
    rw [norm_mul]
    refine mul_le_mul (hO2.trans (by gcongr)) (hM.trans ?_) (norm_nonneg _) (by positivity)
    have : n74_d_κ + C₁ * T ≤ n74_d_κ + C₁ := by
      linarith [mul_le_of_le_one_right hC₁ hT1]
    calc (n74_d_κ + C₁ * T) * e ≤ (n74_d_κ + C₁) * e :=
          mul_le_mul_of_nonneg_right this (norm_nonneg _)
      _ ≤ (n74_d_κ + C₁) * F := mul_le_mul_of_nonneg_left heF (by positivity)
  have := norm_sub_le ((cE r (cYt x c) - 1) * n74_d_N x c +
    (n74_d_N x c - n74_d_κ * cexp (π * I * c / 3) * n74_d_fC x))
    (cO r (r ^ 2 * cYt x c) * cM x c)
  have := norm_add_le ((cE r (cYt x c) - 1) * n74_d_N x c)
    (n74_d_N x c - n74_d_κ * cexp (π * I * c / 3) * n74_d_fC x)
  have e3 : (K * R₁ * (2 * n74_d_κ + C₁ + C₂) + C₂) * T * F =
      K * (R₁ * T) * ((n74_d_κ + C₂) * F) + C₂ * T * F +
        K * (R₁ * T) * ((n74_d_κ + C₁) * F) := by ring
  rw [e3]
  linarith

lemma n74_d_one_sub_r4 {r : ℂ} (hr : ‖r‖ ≤ 1 / 2) : 1 / 2 ≤ ‖1 - r ^ 4‖ := by
  have := norm_sub_norm_le (1 : ℂ) (r ^ 4)
  rw [norm_one, norm_pow] at this
  have : ‖r‖ ^ 4 ≤ 1 / 2 := by
    have := norm_nonneg r
    calc ‖r‖ ^ 4 ≤ (1 / 2) ^ 4 := by gcongr
      _ ≤ 1 / 2 := by norm_num
  linarith

/-- **(ii)**: `A_c = κ·e^{−iπc/3}·exp(i·Cl₂/t) + i·κ·e^{7πic/3}·Q̃^{1/2}·exp(−i·Cl₂/t)` with an
error `O(|t|)` relative to each of the two terms (`Q̃^{1/2} = crt x ^ 2`). -/
theorem n74_d_cor13_ii (h122 : n74_d_thm122) (h123 : n74_d_thm123) (c : ℝ) {ε₁ : ℝ}
    (hε₁ : 0 < ε₁) : ∃ C r₀ : ℝ, 0 ≤ C ∧ 0 < r₀ ∧ ∀ x : ℂ, x ≠ 0 → ε₁ ≤ arg x →
      arg x ≤ Real.arctan (1 / 2) → ‖x‖ ≤ r₀ →
      ‖cA x c - n74_d_κ * cexp (-(π * I * c / 3)) * n74_d_eC x -
          I * n74_d_κ * cexp (7 * π * I * c / 3) * (crt x ^ 2 * n74_d_fC x)‖ ≤
        C * ‖n74_d_t x‖ * (‖n74_d_eC x‖ + ‖crt x ^ 2 * n74_d_fC x‖) := by
  obtain ⟨C₁, r₁, hC₁, hr₁, h1⟩ := n74_d_cM_le' h122 c
  obtain ⟨C₂, r₂, hC₂, hr₂, h2⟩ := n74_d_cN_le h123 c
  obtain ⟨R₁, K₂, r₃, hR₁, hK₂, hr₃, h3⟩ := n74_d_sector hε₁
  have hL := n74_d_L_pos
  have hκ := n74_d_κ_pos
  set K := 2 + 2 / n74_d_L
  have hK : 0 ≤ K := by positivity
  set Ca := K * R₁ * (n74_d_κ + C₁) + C₁
  set Cb := K * R₁ * (n74_d_κ + C₂) + 2 * C₂ + 2 * n74_d_κ * R₁
  refine ⟨Ca + Cb, min (min r₁ r₂) r₃, by positivity, lt_min (lt_min hr₁ hr₂) hr₃,
    fun x hx he1 he2 hxr ↦ ?_⟩
  have hxr1 : ‖x‖ ≤ r₁ := hxr.trans ((min_le_left _ _).trans (min_le_left _ _))
  have hxr2 : ‖x‖ ≤ r₂ := hxr.trans ((min_le_left _ _).trans (min_le_right _ _))
  have hxr3 : ‖x‖ ≤ r₃ := hxr.trans (min_le_right _ _)
  obtain ⟨ha0, him, hT1, hrh, hrT, -, he1', hef⟩ := h3 x hx he1 he2 hxr3
  obtain ⟨hMm, hM⟩ := h1 x hx ha0 he2 hxr1
  obtain ⟨hNm, hN⟩ := h2 x hx ha0 he2 hxr2
  set T := ‖n74_d_t x‖
  set r := crt x
  set e := ‖n74_d_eC x‖
  set F := ‖n74_d_fC x‖
  set Y := cYt x c
  have hT0 : 0 ≤ T := norm_nonneg _
  have hF0 : 0 ≤ F := norm_nonneg _
  have he0 : 0 ≤ e := norm_nonneg _
  have hr0 : r ≠ 0 := crt_ne_zero x
  have hrn := norm_nonneg r
  have hY : ‖Y‖ ≤ 1 := by rw [n74_d_cYt_norm]; linarith
  have hY2 : ‖r ^ 2 * Y‖ ≤ 1 := by
    rw [norm_mul, norm_pow, n74_d_cYt_norm]
    have : ‖r‖ ^ 2 * ‖r‖ ≤ 1 := by nlinarith
    exact this
  have hr1 : ‖r‖ ≤ 1 := by linarith
  have hr4 : ‖r‖ ^ 4 ≤ R₁ * T := by
    have : ‖r‖ ^ 4 ≤ ‖r‖ := by
      have h3 : ‖r‖ ^ 3 ≤ 1 := pow_le_one₀ hrn hr1
      nlinarith
    linarith
  have h14 := n74_d_one_sub_r4 hrh
  have h1r : (1 : ℂ) - r ^ 4 ≠ 0 := by
    intro h0; rw [h0, norm_zero] at h14; linarith
  set u := r * Y / (1 - r ^ 4)
  set mB := n74_d_κ * cexp (π * I * c / 3) * n74_d_fC x
  set m1 := n74_d_κ * cexp (-(π * I * c / 3)) * n74_d_eC x
  set m2 := I * n74_d_κ * cexp (7 * π * I * c / 3) * (r ^ 2 * n74_d_fC x)
  have hrY : r * Y = -I * cexp (2 * π * I * c) * r ^ 2 := by simp only [Y, cYt]; ring
  have hm2 : m2 = -(r * Y) * mB := by
    rw [hrY]; simp only [m2, mB]
    have : cexp (7 * π * I * c / 3) = cexp (2 * π * I * c) * cexp (π * I * c / 3) := by
      rw [← Complex.exp_add]; ring_nf
    rw [this]; ring
  have hum : u * mB + m2 = r * Y * mB * (r ^ 4 / (1 - r ^ 4)) := by
    rw [hm2]; simp only [u]; field_simp; ring
  have hsol := (n74_d_lemmaP102_iv him c).2.1
  have key : cA x c - m1 - m2 = (cE r (r ^ 2 * Y) - 1) * cM x c + (cM x c - m1) -
      (cO r Y - u) * n74_d_N x c - u * (n74_d_N x c - mB) - (u * mB + m2) := by
    rw [hsol]; ring
  rw [key]
  have hrYn : ‖r * Y‖ = ‖r‖ ^ 2 := by rw [norm_mul, n74_d_cYt_norm]; ring
  have hun : ‖u‖ ≤ 2 * ‖r‖ ^ 2 := by
    simp only [u]; rw [norm_div, hrYn, div_le_iff₀ (by linarith)]; nlinarith
  have hmBn : ‖mB‖ = n74_d_κ * F := by
    simp only [mB]; rw [norm_mul, norm_mul, n74_d_norm_exp_c', Complex.norm_real,
      Real.norm_of_nonneg hκ.le, mul_one]
  have hNle : ‖n74_d_N x c‖ ≤ (n74_d_κ + C₂) * F :=
    hN.trans (mul_le_mul_of_nonneg_right (by linarith [mul_le_of_le_one_right hC₂ hT1]) hF0)
  have hMle : ‖cM x c‖ ≤ (n74_d_κ + C₁) * e :=
    hM.trans (mul_le_mul_of_nonneg_right (by linarith [mul_le_of_le_one_right hC₁ hT1]) he0)
  have b1 : ‖(cE r (r ^ 2 * Y) - 1) * cM x c‖ ≤ K * R₁ * (n74_d_κ + C₁) * T * e := by
    rw [norm_mul]
    have hE := n74_d_cE_approx hr0 hrh hY2
    have : ‖cE r (r ^ 2 * Y) - 1‖ ≤ K * (R₁ * T) := by
      refine hE.trans ?_
      calc 2 * ‖r‖ ^ 4 / n74_d_L ≤ 2 * ‖r‖ ^ 4 / n74_d_L + 2 * ‖r‖ ^ 4 :=
            le_add_of_nonneg_right (by positivity)
        _ = K * ‖r‖ ^ 4 := by simp only [K]; ring
        _ ≤ K * (R₁ * T) := by gcongr
    calc _ ≤ K * (R₁ * T) * ((n74_d_κ + C₁) * e) :=
          mul_le_mul this hMle (norm_nonneg _) (by positivity)
      _ = _ := by ring
  have b3 : ‖(cO r Y - u) * n74_d_N x c‖ ≤ K * R₁ * (n74_d_κ + C₂) * T * (‖r‖ ^ 2 * F) := by
    rw [norm_mul]
    have hO := n74_d_cO_approx hr0 hrh hY
    have h9 : ‖r‖ ^ 9 ≤ ‖r‖ ^ 2 * ‖r‖ ^ 4 := by
      rw [← pow_add]; exact pow_le_pow_of_le_one hrn hr1 (by norm_num)
    have : ‖cO r Y - u‖ ≤ K * ‖r‖ ^ 2 * (R₁ * T) := by
      refine hO.trans ?_
      calc 2 * ‖r‖ ^ 9 / n74_d_L ≤ 2 * (‖r‖ ^ 2 * ‖r‖ ^ 4) / n74_d_L := by gcongr
        _ ≤ 2 * (‖r‖ ^ 2 * ‖r‖ ^ 4) / n74_d_L + 2 * (‖r‖ ^ 2 * ‖r‖ ^ 4) :=
            le_add_of_nonneg_right (by positivity)
        _ = K * ‖r‖ ^ 2 * ‖r‖ ^ 4 := by simp only [K]; ring
        _ ≤ K * ‖r‖ ^ 2 * (R₁ * T) := by gcongr
    calc _ ≤ K * ‖r‖ ^ 2 * (R₁ * T) * ((n74_d_κ + C₂) * F) :=
          mul_le_mul this hNle (norm_nonneg _) (by positivity)
      _ = _ := by ring
  have b4 : ‖u * (n74_d_N x c - mB)‖ ≤ 2 * C₂ * T * (‖r‖ ^ 2 * F) := by
    rw [norm_mul]
    calc _ ≤ 2 * ‖r‖ ^ 2 * (C₂ * T * F) := mul_le_mul hun hNm (norm_nonneg _) (by positivity)
      _ = _ := by ring
  have b5 : ‖u * mB + m2‖ ≤ 2 * n74_d_κ * R₁ * T * (‖r‖ ^ 2 * F) := by
    rw [hum, norm_mul, norm_mul, hrYn, hmBn, norm_div, norm_pow]
    rw [div_eq_mul_inv]
    have hinv : ‖1 - r ^ 4‖⁻¹ ≤ 2 := by
      rw [inv_le_comm₀ (by linarith) (by norm_num)]; linarith
    calc ‖r‖ ^ 2 * (n74_d_κ * F) * (‖r‖ ^ 4 * ‖1 - r ^ 4‖⁻¹)
        ≤ ‖r‖ ^ 2 * (n74_d_κ * F) * (R₁ * T * 2) := by gcongr
      _ = _ := by ring
  have hr2F : ‖r ^ 2 * n74_d_fC x‖ = ‖r‖ ^ 2 * F := by rw [norm_mul, norm_pow]
  rw [hr2F]
  have t1 := norm_sub_le ((cE r (r ^ 2 * Y) - 1) * cM x c + (cM x c - m1) -
      (cO r Y - u) * n74_d_N x c - u * (n74_d_N x c - mB)) (u * mB + m2)
  have t2 := norm_sub_le ((cE r (r ^ 2 * Y) - 1) * cM x c + (cM x c - m1) -
      (cO r Y - u) * n74_d_N x c) (u * (n74_d_N x c - mB))
  have t3 := norm_sub_le ((cE r (r ^ 2 * Y) - 1) * cM x c + (cM x c - m1))
      ((cO r Y - u) * n74_d_N x c)
  have t4 := norm_add_le ((cE r (r ^ 2 * Y) - 1) * cM x c) (cM x c - m1)
  have hfin : K * R₁ * (n74_d_κ + C₁) * T * e + C₁ * T * e +
      K * R₁ * (n74_d_κ + C₂) * T * (‖r‖ ^ 2 * F) + 2 * C₂ * T * (‖r‖ ^ 2 * F) +
      2 * n74_d_κ * R₁ * T * (‖r‖ ^ 2 * F) ≤ (Ca + Cb) * T * (e + ‖r‖ ^ 2 * F) := by
    have h0 : 0 ≤ ‖r‖ ^ 2 * F := by positivity
    have hCa : 0 ≤ Ca := by positivity
    have hCb : 0 ≤ Cb := by positivity
    have : (Ca + Cb) * T * (e + ‖r‖ ^ 2 * F) = Ca * T * e + Cb * T * (‖r‖ ^ 2 * F) +
        (Cb * T * e + Ca * T * (‖r‖ ^ 2 * F)) := by ring
    rw [this]
    have : 0 ≤ Cb * T * e + Ca * T * (‖r‖ ^ 2 * F) := by positivity
    have e5 : K * R₁ * (n74_d_κ + C₁) * T * e + C₁ * T * e +
      K * R₁ * (n74_d_κ + C₂) * T * (‖r‖ ^ 2 * F) + 2 * C₂ * T * (‖r‖ ^ 2 * F) +
      2 * n74_d_κ * R₁ * T * (‖r‖ ^ 2 * F) = Ca * T * e + Cb * T * (‖r‖ ^ 2 * F) := by
      simp only [Ca, Cb]; ring
    linarith
  linarith

/-- The identities of Corollary 12 (ii) at `σ = (−1)^{n+1}`: `ω₀(σ·p₀^{n+1}) =
½[(1 − σi)·B + (1 + σi)·A]` and `ω₀(−σ·p₀^{n+1}) = ½[(1 + σi)·B + (1 − σi)·A]` at the nome
`p = −p₀`, i.e. at `±p^{n+1}`. -/
lemma n74_d_omega_AB {x : ℂ} (hx : 0 < x.im) (n : ℤ) :
    cω (n74_d_p x) (n74_d_p x ^ (n + 1)) = ((1 - (-1) ^ (n + 1) * I) * cB x (((n : ℝ) + 1) / 2) +
      (1 + (-1) ^ (n + 1) * I) * cA x (((n : ℝ) + 1) / 2)) / 2 ∧
    cω (n74_d_p x) (-(n74_d_p x ^ (n + 1))) =
      ((1 + (-1) ^ (n + 1) * I) * cB x (((n : ℝ) + 1) / 2) +
        (1 - (-1) ^ (n + 1) * I) * cA x (((n : ℝ) + 1) / 2)) / 2 := by
  set P := cp0 x ^ (n + 1)
  have hA : cA x (((n : ℝ) + 1) / 2) = cω (cp0 x) (I * P) := by rw [cA, cQc_half]
  have hB : cB x (((n : ℝ) + 1) / 2) = cω (cp0 x) (-I * P) := by rw [cB, cQc_half]
  have hp : n74_d_p x = -cp0 x := rfl
  have hneg := n74_d_cω_neg (norm_cp0_lt_one hx)
  have hpow : n74_d_p x ^ (n + 1) = (-1) ^ (n + 1) * P := by
    rw [hp, neg_eq_neg_one_mul, mul_zpow]
  rw [hpow]
  rcases neg_one_zpow_cases (n + 1) with hs | hs
  · rw [hs, one_mul, hp, hneg, hneg, hA, hB,
      show I * -P = -I * P by ring, show -I * -P = I * P by ring]
    constructor <;> ring
  · rw [hs, neg_one_mul, neg_neg, hp, hneg, hneg, hA, hB,
      show I * -P = -I * P by ring, show -I * -P = I * P by ring]
    constructor <;> ring

lemma n74_d_norm_one_pm {σ : ℂ} (hσ : σ = 1 ∨ σ = -1) :
    ‖(1 - σ * I) / 2‖ = √2 / 2 ∧ ‖(1 + σ * I) / 2‖ = √2 / 2 := by
  rcases hσ with rfl | rfl
  · rw [one_mul, norm_div, norm_div, n74_d_norm_one_sub_I, n74_d_norm_one_add_I,
      Complex.norm_ofNat]
    exact ⟨rfl, rfl⟩
  · rw [neg_one_mul, sub_neg_eq_add, ← sub_eq_add_neg, norm_div, norm_div, n74_d_norm_one_sub_I,
      n74_d_norm_one_add_I, Complex.norm_ofNat]
    exact ⟨rfl, rfl⟩

lemma n74_d_sqrt2_half : √2 / 2 ≤ 1 := by
  have h2 : √2 ≤ 2 := by rw [Real.sqrt_le_left (by norm_num)]; norm_num
  linarith

/-- **(iii)**: at `p = −e^{−t/2}`, `ω₀(±p^{n+1}) = ½(1 ∓ si)·κ·e^{iπ(n+1)/6}·exp(−i·Cl₂/t)·
(1 + O(|t|))` with `s = (−1)^{n+1}`. -/
theorem n74_d_cor13_iii (h122 : n74_d_thm122) (h123 : n74_d_thm123) (n : ℤ) {ε₁ : ℝ}
    (hε₁ : 0 < ε₁) : ∃ C r₀ : ℝ, 0 ≤ C ∧ 0 < r₀ ∧ ∀ x : ℂ, x ≠ 0 → ε₁ ≤ arg x →
      arg x ≤ Real.arctan (1 / 2) → ‖x‖ ≤ r₀ →
      ‖cω (n74_d_p x) (n74_d_p x ^ (n + 1)) - (1 - (-1) ^ (n + 1) * I) / 2 * n74_d_κ *
          cexp (π * I * ((n : ℂ) + 1) / 6) * n74_d_fC x‖ ≤ C * ‖n74_d_t x‖ * ‖n74_d_fC x‖ ∧
      ‖cω (n74_d_p x) (-(n74_d_p x ^ (n + 1))) - (1 + (-1) ^ (n + 1) * I) / 2 * n74_d_κ *
          cexp (π * I * ((n : ℂ) + 1) / 6) * n74_d_fC x‖ ≤ C * ‖n74_d_t x‖ * ‖n74_d_fC x‖ := by
  set c : ℝ := ((n : ℝ) + 1) / 2
  obtain ⟨Cb, rb, hCb, hrb, hb⟩ := n74_d_cor13_i h122 h123 c hε₁
  obtain ⟨Ca, ra, hCa, hra, ha⟩ := n74_d_cor13_ii h122 h123 c hε₁
  obtain ⟨R₁, K₂, r₃, hR₁, hK₂, hr₃, h3⟩ := n74_d_sector hε₁
  have hκ := n74_d_κ_pos
  set C := Cb + (Ca + n74_d_κ) * (K₂ + R₁)
  refine ⟨C, min (min rb ra) r₃, by positivity, lt_min (lt_min hrb hra) hr₃,
    fun x hx he1 he2 hxr ↦ ?_⟩
  have hxb : ‖x‖ ≤ rb := hxr.trans ((min_le_left _ _).trans (min_le_left _ _))
  have hxa : ‖x‖ ≤ ra := hxr.trans ((min_le_left _ _).trans (min_le_right _ _))
  have hx3 : ‖x‖ ≤ r₃ := hxr.trans (min_le_right _ _)
  obtain ⟨ha0, him, hT1, hrh, hrT, heT, he1', hef⟩ := h3 x hx he1 he2 hx3
  have hB := hb x hx he1 he2 hxb
  have hA := ha x hx he1 he2 hxa
  set T := ‖n74_d_t x‖
  set r := crt x
  set e := ‖n74_d_eC x‖
  set F := ‖n74_d_fC x‖
  have hT0 : 0 ≤ T := norm_nonneg _
  have hF0 : 0 ≤ F := norm_nonneg _
  have he0 : 0 ≤ e := norm_nonneg _
  have hrn := norm_nonneg r
  have hcexp : cexp (π * I * ((n : ℂ) + 1) / 6) = cexp (π * I * (c : ℂ) / 3) := by
    congr 1; simp only [c]; push_cast; ring
  rw [hcexp]
  set mB := n74_d_κ * cexp (π * I * (c : ℂ) / 3) * n74_d_fC x
  -- `|A_c| ≤ (Ca + κ)(K₂ + R₁)·T·F`
  have hm1 : ‖n74_d_κ * cexp (-(π * I * c / 3)) * n74_d_eC x‖ = n74_d_κ * e := by
    rw [norm_mul, norm_mul, n74_d_norm_exp_c, Complex.norm_real,
      Real.norm_of_nonneg hκ.le, mul_one]
  have hm2 : ‖I * n74_d_κ * cexp (7 * π * I * c / 3) * (r ^ 2 * n74_d_fC x)‖ =
      n74_d_κ * ‖r ^ 2 * n74_d_fC x‖ := by
    rw [norm_mul, norm_mul, norm_mul, norm_I, Complex.norm_real, Real.norm_of_nonneg hκ.le,
      norm_exp]
    simp
  have hr2F : ‖r ^ 2 * n74_d_fC x‖ = ‖r‖ ^ 2 * F := by rw [norm_mul, norm_pow]
  have heF : e ≤ K₂ * T * F := by
    have : e * e ≤ K₂ * T := by nlinarith
    calc e = e * e * F := by rw [mul_assoc, hef, mul_one]
      _ ≤ K₂ * T * F := by gcongr
  have hrF : ‖r‖ ^ 2 * F ≤ R₁ * T * F := by
    have : ‖r‖ ^ 2 ≤ ‖r‖ := by nlinarith
    gcongr; linarith
  have hsum : e + ‖r ^ 2 * n74_d_fC x‖ ≤ (K₂ + R₁) * T * F := by rw [hr2F]; linarith
  have hAn : ‖cA x c‖ ≤ (Ca + n74_d_κ) * (K₂ + R₁) * T * F := by
    have t1 := norm_le_insert' (cA x c) (n74_d_κ * cexp (-(π * I * c / 3)) * n74_d_eC x +
      I * n74_d_κ * cexp (7 * π * I * c / 3) * (r ^ 2 * n74_d_fC x))
    have t2 := norm_add_le (n74_d_κ * cexp (-(π * I * c / 3)) * n74_d_eC x)
      (I * n74_d_κ * cexp (7 * π * I * c / 3) * (r ^ 2 * n74_d_fC x))
    rw [hm1, hm2] at t2
    rw [sub_sub] at hA
    have h4 : Ca * T * (e + ‖r ^ 2 * n74_d_fC x‖) ≤ Ca * ((K₂ + R₁) * T * F) := by
      have := mul_le_mul_of_nonneg_left hsum hCa
      calc Ca * T * (e + ‖r ^ 2 * n74_d_fC x‖) ≤ Ca * 1 * (e + ‖r ^ 2 * n74_d_fC x‖) := by
            gcongr
        _ ≤ _ := by rw [mul_one]; exact this
    have h5 : n74_d_κ * e + n74_d_κ * ‖r ^ 2 * n74_d_fC x‖ ≤ n74_d_κ * ((K₂ + R₁) * T * F) := by
      rw [← mul_add]; exact mul_le_mul_of_nonneg_left hsum hκ.le
    nlinarith
  obtain ⟨e1, e2⟩ := n74_d_omega_AB him n
  have hσ : ((-1 : ℂ)) ^ (n + 1) = 1 ∨ ((-1 : ℂ)) ^ (n + 1) = -1 := neg_one_zpow_cases (n + 1)
  obtain ⟨n1', n2'⟩ := n74_d_norm_one_pm hσ
  have n1 : ‖(1 - (-1) ^ (n + 1) * I) / 2‖ ≤ 1 := n1'.trans_le n74_d_sqrt2_half
  have n2 : ‖(1 + (-1) ^ (n + 1) * I) / 2‖ ≤ 1 := n2'.trans_le n74_d_sqrt2_half
  have hCe : C * T * F = Cb * T * F + (Ca + n74_d_κ) * (K₂ + R₁) * T * F := by
    simp only [C]; ring
  set σ := ((-1 : ℂ)) ^ (n + 1)
  constructor
  · rw [e1]
    have key : ((1 - σ * I) * cB x c + (1 + σ * I) * cA x c) / 2 - (1 - σ * I) / 2 * mB =
        (1 - σ * I) / 2 * (cB x c - mB) + (1 + σ * I) / 2 * cA x c := by ring
    simp only [mB] at key ⊢
    rw [show (1 - σ * I) / 2 * n74_d_κ * cexp (π * I * (c : ℂ) / 3) * n74_d_fC x =
      (1 - σ * I) / 2 * (n74_d_κ * cexp (π * I * (c : ℂ) / 3) * n74_d_fC x) by ring, key]
    refine (norm_add_le _ _).trans ?_
    rw [norm_mul, norm_mul]
    have := mul_le_mul n1 hB (norm_nonneg _) zero_le_one
    have := mul_le_mul n2 hAn (norm_nonneg _) zero_le_one
    linarith
  · rw [e2]
    have key : ((1 + σ * I) * cB x c + (1 - σ * I) * cA x c) / 2 - (1 + σ * I) / 2 * mB =
        (1 + σ * I) / 2 * (cB x c - mB) + (1 - σ * I) / 2 * cA x c := by ring
    simp only [mB] at key ⊢
    rw [show (1 + σ * I) / 2 * n74_d_κ * cexp (π * I * (c : ℂ) / 3) * n74_d_fC x =
      (1 + σ * I) / 2 * (n74_d_κ * cexp (π * I * (c : ℂ) / 3) * n74_d_fC x) by ring, key]
    refine (norm_add_le _ _).trans ?_
    rw [norm_mul, norm_mul]
    have := mul_le_mul n2 hB (norm_nonneg _) zero_le_one
    have := mul_le_mul n1 hAn (norm_nonneg _) zero_le_one
    linarith

/-- **(iii), the growth statement**: each of `ω₀(p^{n+1})`, `ω₀(−p^{n+1})` (as functions of `x`,
`p = −e^{πix}`) lacks modular growth at the cusp `p = −1`. -/
theorem n74_d_cor13_iii_growth (h122 : n74_d_thm122) (h123 : n74_d_thm123) (n : ℤ) :
    ¬ n74_d_modGrowth (fun x ↦ cω (n74_d_p x) (n74_d_p x ^ (n + 1))) ∧
    ¬ n74_d_modGrowth (fun x ↦ cω (n74_d_p x) (-(n74_d_p x ^ (n + 1)))) := by
  have hκ := n74_d_κ_pos
  have hpi := Real.pi_pos
  have hσ : ((-1 : ℂ)) ^ (n + 1) = 1 ∨ ((-1 : ℂ)) ^ (n + 1) = -1 := neg_one_zpow_cases (n + 1)
  obtain ⟨n1, n2⟩ := n74_d_norm_one_pm hσ
  have hs2 : 0 < √2 := by positivity
  -- the common lower bound
  have low : ∀ (g : ℂ → ℂ) (w : ℂ), ‖w‖ = √2 / 2 → (∀ ε₁ : ℝ, 0 < ε₁ → ∃ C r₀ : ℝ, 0 ≤ C ∧
      0 < r₀ ∧ ∀ x : ℂ, x ≠ 0 → ε₁ ≤ arg x → arg x ≤ Real.arctan (1 / 2) → ‖x‖ ≤ r₀ →
      ‖g x - w * n74_d_κ * cexp (π * I * ((n : ℂ) + 1) / 6) * n74_d_fC x‖ ≤
        C * ‖n74_d_t x‖ * ‖n74_d_fC x‖) → ¬ n74_d_modGrowth g := by
    intro g w hw hg
    refine n74_d_not_modGrowth fun ε hε0 hε1 ↦ ?_
    obtain ⟨C, r₀, hC, hr₀, hb⟩ := hg ε hε0
    refine ⟨√2 * n74_d_κ / 4, min r₀ (√2 * n74_d_κ / (8 * π * (C + 1))), by positivity,
      lt_min hr₀ (by positivity), fun y hy hyr ↦ ?_⟩
    have hεπ : ε < π / 2 := hε1.trans_lt n74_d_arctan_lt
    set x : ℂ := (y : ℂ) * cexp (ε * I)
    have hxn : ‖x‖ = y := n74_d_ray_norm hy ε
    have hxa : arg x = ε := n74_d_ray_arg hy (by linarith) (by linarith)
    have hx0 : x ≠ 0 := by rw [← norm_pos_iff, hxn]; exact hy
    have h1 := hb x hx0 (by rw [hxa]) (by rw [hxa]; exact hε1)
      (by rw [hxn]; exact hyr.trans (min_le_left _ _))
    rw [n74_d_t_norm, hxn] at h1
    have hF := n74_d_fC_norm hx0
    rw [hxn, hxa] at hF
    have hmain : ‖w * n74_d_κ * cexp (π * I * ((n : ℂ) + 1) / 6) * n74_d_fC x‖ =
        √2 / 2 * n74_d_κ * ‖n74_d_fC x‖ := by
      rw [norm_mul, norm_mul, norm_mul, hw, Complex.norm_real, Real.norm_of_nonneg hκ.le,
        norm_exp]
      simp
    have h2 := norm_sub_norm_le (w * n74_d_κ * cexp (π * I * ((n : ℂ) + 1) / 6) * n74_d_fC x)
      (w * n74_d_κ * cexp (π * I * ((n : ℂ) + 1) / 6) * n74_d_fC x - g x)
    rw [sub_sub_cancel, norm_sub_rev, hmain] at h2
    have hy2 : C * (2 * π * y) ≤ √2 * n74_d_κ / 4 := by
      have h3 : y ≤ √2 * n74_d_κ / (8 * π * (C + 1)) := hyr.trans (min_le_right _ _)
      rw [le_div_iff₀ (by positivity)] at h3
      nlinarith
    have hF0 : 0 ≤ ‖n74_d_fC x‖ := norm_nonneg _
    rw [← hF]
    have h4 : C * (2 * π * y) * ‖n74_d_fC x‖ ≤ √2 * n74_d_κ / 4 * ‖n74_d_fC x‖ :=
      mul_le_mul_of_nonneg_right hy2 hF0
    nlinarith
  exact ⟨low _ _ n1 fun ε₁ hε₁ ↦ by
      obtain ⟨C, r₀, hC, hr₀, hb⟩ := n74_d_cor13_iii h122 h123 n hε₁
      exact ⟨C, r₀, hC, hr₀, fun x hx h1 h2 h3 ↦ (hb x hx h1 h2 h3).1⟩,
    low _ _ n2 fun ε₁ hε₁ ↦ by
      obtain ⟨C, r₀, hC, hr₀, hb⟩ := n74_d_cor13_iii h122 h123 n hε₁
      exact ⟨C, r₀, hC, hr₀, fun x hx h1 h2 h3 ↦ (hb x hx h1 h2 h3).2⟩⟩

/-- **v120 Corollary 13, given Theorems 122 and 123.** Let `0 < ε₁ ≤ arg x ≤ arctan ½`,
`x → 0`, `c` real and `n` an integer. Then (i) `W(−i·Q^c) = κ·e^{iπc/3}·exp(−i·Cl₂/t)·
(1 + O(|t|))`; (ii) `W(i·Q^c) = κ·e^{−iπc/3}·exp(i·Cl₂/t)·(1 + O(|t|)) +
i·κ·e^{7πic/3}·Q̃^{1/2}·exp(−i·Cl₂/t)·(1 + O(|t|))`; (iii) at `p = −e^{−t/2}`,
`ω₀(±p^{n+1}) = ½(1 ∓ si)·κ·e^{iπ(n+1)/6}·exp(−i·Cl₂/t)·(1 + O(|t|))` with `s = (−1)^{n+1}`, and
each of `ω₀(p^{n+1})`, `ω₀(−p^{n+1})` lacks modular growth at `p = −1`. The errors are uniform
for `ε₁ ≤ arg x ≤ arctan ½`.

Scope: Theorems 122 and 123 are the hypotheses `n74_d_thm122`, `n74_d_thm123`; `A_c = cA x c`,
`B_c = cB x c`, `Q̃^{1/2} = crt x ^ 2`, `ω₀ = cω p`, `p = −e^{πix}`; (ii) is stated with one
error term `O(|t|)·(|first term| + |second term|)`, which is equivalent to the two relative
errors. The determinant of the system is used in the exact form of Lemma P102 (iv) of v121.
Not formalised: the conclusion of (iii) about the classes of functions (Lemma of v28).
[formalises: v120 Corollary 13 (i, ii and the growth statement of iii, given Theorems 122, 123)] -/
theorem n74_d_cor13 (h122 : n74_d_thm122) (h123 : n74_d_thm123) :
    (∀ (c : ℝ) {ε₁ : ℝ}, 0 < ε₁ → ∃ C r₀ : ℝ, 0 ≤ C ∧ 0 < r₀ ∧ ∀ x : ℂ, x ≠ 0 → ε₁ ≤ arg x →
      arg x ≤ Real.arctan (1 / 2) → ‖x‖ ≤ r₀ →
      ‖cB x c - n74_d_κ * cexp (π * I * c / 3) * n74_d_fC x‖ ≤
        C * ‖n74_d_t x‖ * ‖n74_d_fC x‖ ∧
      ‖cA x c - n74_d_κ * cexp (-(π * I * c / 3)) * n74_d_eC x -
          I * n74_d_κ * cexp (7 * π * I * c / 3) * (crt x ^ 2 * n74_d_fC x)‖ ≤
        C * ‖n74_d_t x‖ * (‖n74_d_eC x‖ + ‖crt x ^ 2 * n74_d_fC x‖)) ∧
    (∀ (n : ℤ) {ε₁ : ℝ}, 0 < ε₁ → ∃ C r₀ : ℝ, 0 ≤ C ∧ 0 < r₀ ∧ ∀ x : ℂ, x ≠ 0 → ε₁ ≤ arg x →
      arg x ≤ Real.arctan (1 / 2) → ‖x‖ ≤ r₀ →
      ‖cω (n74_d_p x) (n74_d_p x ^ (n + 1)) - (1 - (-1) ^ (n + 1) * I) / 2 * n74_d_κ *
          cexp (π * I * ((n : ℂ) + 1) / 6) * n74_d_fC x‖ ≤ C * ‖n74_d_t x‖ * ‖n74_d_fC x‖ ∧
      ‖cω (n74_d_p x) (-(n74_d_p x ^ (n + 1))) - (1 + (-1) ^ (n + 1) * I) / 2 * n74_d_κ *
          cexp (π * I * ((n : ℂ) + 1) / 6) * n74_d_fC x‖ ≤ C * ‖n74_d_t x‖ * ‖n74_d_fC x‖) ∧
    (∀ n : ℤ, ¬ n74_d_modGrowth (fun x ↦ cω (n74_d_p x) (n74_d_p x ^ (n + 1))) ∧
      ¬ n74_d_modGrowth (fun x ↦ cω (n74_d_p x) (-(n74_d_p x ^ (n + 1))))) := by
  refine ⟨fun c ε₁ hε₁ ↦ ?_, fun n ε₁ hε₁ ↦ n74_d_cor13_iii h122 h123 n hε₁,
    fun n ↦ n74_d_cor13_iii_growth h122 h123 n⟩
  obtain ⟨C₁, r₁, hC₁, hr₁, h1⟩ := n74_d_cor13_i h122 h123 c hε₁
  obtain ⟨C₂, r₂, hC₂, hr₂, h2⟩ := n74_d_cor13_ii h122 h123 c hε₁
  refine ⟨C₁ + C₂, min r₁ r₂, by positivity, lt_min hr₁ hr₂, fun x hx he1 he2 hxr ↦ ⟨?_, ?_⟩⟩
  · refine (h1 x hx he1 he2 (hxr.trans (min_le_left _ _))).trans ?_
    have := mul_nonneg (norm_nonneg (n74_d_t x)) (norm_nonneg (n74_d_fC x))
    nlinarith
  · refine (h2 x hx he1 he2 (hxr.trans (min_le_right _ _))).trans ?_
    have := mul_nonneg (norm_nonneg (n74_d_t x))
      (add_nonneg (norm_nonneg (n74_d_eC x)) (norm_nonneg (crt x ^ 2 * n74_d_fC x)))
    nlinarith

end MockTheta.N74
