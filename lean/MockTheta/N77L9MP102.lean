module

public import MockTheta.N74MP102
public import MockTheta.N74MMid
public import MockTheta.N77L9MMc
public import MockTheta.N77L9MNc
public import MockTheta.N77L9DC13
import Mathlib.Tactic

/-!
# v121 Lemma P102 (ii) for `0 < arg x ≤ arctan(4/5)` and `−0.3/|t| ≤ c ≤ 0`

Copies of `n74_m_Mc_fC`, `n74_m_AB_le`, `n74_m_a_le` (`MockTheta.N74MP102`) and of `n74_m_c_le`
(`MockTheta.N74MMid`) with the range `arg x ≤ arctan(4/5)` and the middle range
`0 ≤ r ≤ 0.6/|t|` (in place of `arctan ½`, `0.4/|t|`), as needed for Theorem 124 on the ray
`α = 0.9` (`arg x = π/2 − 0.9 = 0.6708 ≤ arctan(4/5) = 0.6747`), where the bulk must start at
`r = 0.6/|t|`.

* `n77_l9_m_Mc_fC`: `|M_c| ≤ C·exp(Cl₂·cos ε/|t|)` (from `n77_l9_m_Mc_le`);
* `n77_l9_m_AB_le`: `|A_c| + |B_c| ≤ C·exp(Cl₂·cos ε/|t|)` on every sector
  `ε₁ ≤ arg x ≤ arctan(4/5)`, `−0.3/|t| ≤ c ≤ 0`;
* `n77_l9_m_a_le`: `|a_{−r−1}| ≤ C·exp(Cl₂·cos ε/|t|)` for `0 ≤ r ≤ 0.6/|t|`;
* `n77_l9_m_c_le`: `|c_r| ≤ 2^{−r/2}` for `r·|t| ≤ 0.6`.
-/

@[expose] public section

open Complex Set Filter Topology Finset
open scoped Real

noncomputable section

namespace MockTheta.N77

open MockTheta.V189 MockTheta.V118C MockTheta.N74

/-- `|M_c| ≤ C·exp(Cl₂·cos ε/|t|)` uniformly. -/
theorem n77_l9_m_Mc_fC : ∃ C ρ₀ : ℝ, 0 ≤ C ∧ 0 < ρ₀ ∧ ∀ x : ℂ, x ≠ 0 → 0 < arg x →
    arg x ≤ Real.arctan (4 / 5) → ‖x‖ ≤ ρ₀ → ∀ c : ℝ, c ≤ 0 → -c * ‖n74_d_t x‖ ≤ 0.3 →
    ‖cM x c‖ ≤ C * ‖n74_d_fC x‖ := by
  obtain ⟨C, ρ₀, hC, hρ₀, h⟩ := n77_l9_m_Mc_le
  have hpi := Real.pi_pos
  refine ⟨C, min ρ₀ (1 / (2 * π)), hC, lt_min hρ₀ (by positivity),
    fun x hx0 h0 h1 hxρ c hc hcT ↦ ?_⟩
  obtain ⟨hxi, hxr, ha, hb, hba, hab, harg, h89, hcone⟩ := n77_l9_sector hx0 h0 h1
  refine (h x hx0 h0 h1 (hxρ.trans (min_le_left _ _)) c hc hcT).trans ?_
  have htn := n74_d_t_norm x
  set T := ‖n74_d_t x‖ with hTdef
  have hxn : 0 < ‖x‖ := norm_pos_iff.2 hx0
  have hT0 : 0 < T := by rw [htn]; positivity
  have hT1 : T ≤ 1 := by
    rw [htn]; have := hxρ.trans (min_le_right _ _)
    rw [le_div_iff₀ (by positivity)] at this; linarith
  set K := Cl2 (π / 3) * Real.cos (arg x) with hKdef
  have hcos : Real.cos (arg x) = x.re / ‖x‖ := Complex.cos_arg hx0
  have hK : 0.78 ≤ K := by
    have := n74_d_Cl2_ge
    rw [hKdef, hcos]; nlinarith
  have heC : ‖n74_d_eC x‖ = Real.exp (-(K / T)) := by rw [n74_d_eC_norm hx0, htn]
  have hfC : ‖n74_d_fC x‖ = Real.exp (K / T) := by rw [n74_d_fC_norm hx0, htn]
  rw [heC, hfC]
  -- `T^{−1/2} ≤ e^{1/T} ≤ e^{(2K − (9 / 40))/T}`
  have hsT : 1 / √T ≤ Real.exp ((2 * K - (9 / 40)) / T) := by
    have h1 : 1 / √T ≤ 1 / T := by
      have hs : T ≤ √T := by rw [Real.le_sqrt' hT0]; nlinarith
      exact one_div_le_one_div_of_le hT0 hs
    have h2 : 1 / T ≤ Real.exp (1 / T) := by
      have := Real.add_one_le_exp (1 / T); linarith
    have h3 : Real.exp (1 / T) ≤ Real.exp ((2 * K - (9 / 40)) / T) :=
      Real.exp_le_exp.2 (div_le_div_of_nonneg_right (by linarith) hT0.le)
    linarith
  have e : Real.exp ((9 / 40) / T) * Real.exp (-(K / T)) * Real.exp ((2 * K - (9 / 40)) / T) =
      Real.exp (K / T) := by
    rw [← Real.exp_add, ← Real.exp_add]; congr 1; field_simp; ring
  have hE := Real.exp_pos ((9 / 40) / T)
  have hE2 := Real.exp_pos (-(K / T))
  calc C / √T * Real.exp ((9 / 40) / T) * Real.exp (-(K / T))
      = C * (1 / √T) * (Real.exp ((9 / 40) / T) * Real.exp (-(K / T))) := by ring
    _ ≤ C * Real.exp ((2 * K - (9 / 40)) / T) *
          (Real.exp ((9 / 40) / T) * Real.exp (-(K / T))) := by
        gcongr
    _ = C * Real.exp (K / T) := by rw [← e]; ring

/-- On a sector `ε₁ ≤ arg x ≤ arctan(4/5)`: `|A_c| + |B_c| ≤ C·exp(Cl₂·cos ε/|t|)` for
`−0.3/|t| ≤ c ≤ 0`. -/
theorem n77_l9_m_AB_le {ε₁ : ℝ} (hε₁ : 0 < ε₁) : ∃ C ρ₀ : ℝ, 0 ≤ C ∧ 0 < ρ₀ ∧ ∀ x : ℂ, x ≠ 0 →
    ε₁ ≤ arg x → arg x ≤ Real.arctan (4 / 5) → ‖x‖ ≤ ρ₀ → ∀ c : ℝ, c ≤ 0 →
    -c * ‖n74_d_t x‖ ≤ 0.3 → ‖cA x c‖ + ‖cB x c‖ ≤ C * ‖n74_d_fC x‖ := by
  obtain ⟨CM, ρM, hCM, hρM, hM⟩ := n77_l9_m_Mc_fC
  obtain ⟨CN, ρN, hCN, hρN, hN⟩ := n77_l9_m_Nc_le
  obtain ⟨R₁, K₂, r₁, hR₁, hK₂, hr₁, hS⟩ := n77_l9_d_sector hε₁
  have hL := n74_d_L_pos
  set E := 1 + 2 / n74_d_L
  have hE0 : 0 ≤ E := by positivity
  refine ⟨2 * E * (CM + CN), min (min ρM ρN) r₁, by positivity,
    lt_min (lt_min hρM hρN) hr₁, fun x hx0 he1 he2 hxρ c hc hcT ↦ ?_⟩
  have hxM : ‖x‖ ≤ ρM := hxρ.trans ((min_le_left _ _).trans (min_le_left _ _))
  have hxN : ‖x‖ ≤ ρN := hxρ.trans ((min_le_left _ _).trans (min_le_right _ _))
  have hx1 : ‖x‖ ≤ r₁ := hxρ.trans (min_le_right _ _)
  obtain ⟨ha0, him, hT1, hr2, -, -, -, -⟩ := hS x hx0 he1 he2 hx1
  have hMb := hM x hx0 ha0 he2 hxM c hc hcT
  have hNb := hN x hx0 ha0 he2 hxN c hc hcT
  obtain ⟨-, hA, hB⟩ := n74_d_lemmaP102_iv him c
  have hr0 := crt_ne_zero x
  have hY : ‖cYt x c‖ ≤ 1 := by rw [n74_d_cYt_norm]; linarith
  have hY2 : ‖crt x ^ 2 * cYt x c‖ ≤ 1 := by
    rw [norm_mul, norm_pow, n74_d_cYt_norm]
    have h0 := norm_nonneg (crt x)
    have : ‖crt x‖ ^ 2 * ‖crt x‖ ≤ 1 := by
      have h3 : ‖crt x‖ ^ 2 ≤ 1 := pow_le_one₀ h0 (by linarith)
      nlinarith
    linarith
  obtain ⟨hE1, hO1⟩ := n74_m_EO_le hr0 hr2 hY
  obtain ⟨hE2, hO2⟩ := n74_m_EO_le hr0 hr2 hY2
  have hMn := norm_nonneg (cM x c)
  have hNn := norm_nonneg (n74_d_N x c)
  have hAle : ‖cA x c‖ ≤ E * ‖cM x c‖ + E * ‖n74_d_N x c‖ := by
    rw [hA]
    refine (norm_sub_le _ _).trans ?_
    rw [norm_mul, norm_mul]
    gcongr
  have hBle : ‖cB x c‖ ≤ E * ‖n74_d_N x c‖ + E * ‖cM x c‖ := by
    rw [hB]
    refine (norm_sub_le _ _).trans ?_
    rw [norm_mul, norm_mul]
    gcongr
  have hfC := norm_nonneg (n74_d_fC x)
  have h1 : E * ‖cM x c‖ ≤ E * (CM * ‖n74_d_fC x‖) := mul_le_mul_of_nonneg_left hMb hE0
  have h2 : E * ‖n74_d_N x c‖ ≤ E * (CN * ‖n74_d_fC x‖) := mul_le_mul_of_nonneg_left hNb hE0
  nlinarith

/-- `|a_{−r−1}| ≤ C·exp(Cl₂·cos ε/|t|)` for `0 ≤ r ≤ 0.6/|t|` on a sector. -/
theorem n77_l9_m_a_le {ε₁ : ℝ} (hε₁ : 0 < ε₁) : ∃ C ρ₀ : ℝ, 0 ≤ C ∧ 0 < ρ₀ ∧ ∀ x : ℂ, x ≠ 0 →
    ε₁ ≤ arg x → arg x ≤ Real.arctan (4 / 5) → ‖x‖ ≤ ρ₀ → ∀ r : ℕ,
    (r : ℝ) * ‖n74_d_t x‖ ≤ 0.6 →
    ‖n74_d_a (n74_d_p x) (-(r : ℤ) - 1)‖ ≤ C * ‖n74_d_fC x‖ := by
  obtain ⟨C, ρ₀, hC, hρ₀, h⟩ := n77_l9_m_AB_le hε₁
  refine ⟨C, ρ₀, hC, hρ₀, fun x hx0 he1 he2 hxρ r hr ↦ ?_⟩
  have ha0 : 0 < arg x := lt_of_lt_of_le hε₁ he1
  obtain ⟨hxi, -⟩ := n77_l9_sector hx0 ha0 he2
  have hcast : (((-(r : ℤ) - 1 : ℤ) : ℝ) + 1) / 2 = -((r : ℝ) / 2) := by push_cast; ring
  obtain ⟨e1, -⟩ := n74_d_omega_AB hxi (-(r : ℤ) - 1)
  rw [hcast] at e1
  have hAB := h x hx0 he1 he2 hxρ (-((r : ℝ) / 2)) (by have := r.cast_nonneg (α := ℝ); linarith)
    (by rw [neg_neg]; linarith)
  rw [n74_d_a, e1]
  have hσ : ((-1 : ℂ)) ^ (-(r : ℤ) - 1 + 1) = 1 ∨ ((-1 : ℂ)) ^ (-(r : ℤ) - 1 + 1) = -1 :=
    neg_one_zpow_cases _
  obtain ⟨n1, n2⟩ := n74_d_norm_one_pm hσ
  have hs := n74_d_sqrt2_half
  set σ := ((-1 : ℂ)) ^ (-(r : ℤ) - 1 + 1)
  set A := cA x (-((r : ℝ) / 2))
  set B := cB x (-((r : ℝ) / 2))
  have e : ((1 - σ * I) * B + (1 + σ * I) * A) / 2 = (1 - σ * I) / 2 * B + (1 + σ * I) / 2 * A := by
    ring
  rw [e]
  refine (norm_add_le _ _).trans ?_
  rw [norm_mul, norm_mul, n1, n2]
  have hA0 := norm_nonneg A
  have hB0 := norm_nonneg B
  nlinarith

/-- **Step 2 of Theorem 124**: for `Im x ≥ 0`, `Re x ≥ 0`, `|t| ≤ 1` and `r·|t| ≤ 0.6`,
`|c_r| ≤ 2^{−r/2}`. -/
theorem n77_l9_m_c_le {x : ℂ} (him : 0 ≤ x.im) (hre : 0 ≤ x.re) (hT : 2 * π * ‖x‖ ≤ 1) {r : ℕ}
    (hr : (r : ℝ) * (2 * π * ‖x‖) ≤ 0.6) :
    ‖n74_d_c (n74_d_p x) r‖ ≤ (1 / √2) ^ r := by
  have hpi := Real.pi_pos
  set p₀ := cexp (π * I * x) with hp₀
  have hp : n74_d_p x = -p₀ := rfl
  have hp₀n : ‖p₀‖ ≤ 1 := by
    rw [hp₀, Complex.norm_exp]
    have : (π * I * x).re = -(π * x.im) := by simp
    rw [this, Real.exp_le_one_iff]
    nlinarith
  have hp₀0 : 0 < ‖p₀‖ := norm_pos_iff.2 (Complex.exp_ne_zero _)
  -- the factors
  have hfac : ∀ j : ℕ, 1 - (-p₀) ^ 3 * ((-p₀) ^ 2) ^ j = 1 + p₀ ^ (2 * j + 3) := by
    intro j
    rw [← pow_mul, ← pow_add, show 3 + 2 * j = 2 * j + 3 by ring,
      Odd.neg_pow ⟨j + 1, by ring⟩]
    ring
  have hre_pos : ∀ j : ℕ, j < r → 0 ≤ (p₀ ^ (2 * j + 3)).re := by
    intro j hj
    rw [hp₀, ← Complex.exp_nat_mul, Complex.exp_re]
    refine mul_nonneg (Real.exp_pos _).le (Real.cos_nonneg_of_mem_Icc ⟨?_, ?_⟩)
    · have : ((((2 * j + 3 : ℕ) : ℂ) * (π * I * x)).im) = (2 * j + 3) * π * x.re := by
        simp; ring
      rw [this]; have : (0 : ℝ) ≤ (2 * j + 3) * π * x.re := by positivity
      linarith
    · have : ((((2 * j + 3 : ℕ) : ℂ) * (π * I * x)).im) = (2 * j + 3) * π * x.re := by
        simp; ring
      rw [this]
      have hj' : (j : ℝ) + 1 ≤ r := by exact_mod_cast hj
      have hxr : x.re ≤ ‖x‖ := (le_abs_self _).trans (Complex.abs_re_le_norm x)
      have h1 : (2 * j + 3) * π * x.re ≤ (2 * r + 1) * π * ‖x‖ := by
        have : (2 * (j : ℝ) + 3) ≤ 2 * r + 1 := by linarith
        have h0 : 0 ≤ π * x.re := by positivity
        calc (2 * j + 3) * π * x.re = (2 * (j : ℝ) + 3) * (π * x.re) := by ring
          _ ≤ (2 * r + 1) * (π * x.re) := by gcongr
          _ ≤ (2 * r + 1) * (π * ‖x‖) := by gcongr
          _ = _ := by ring
      have h2 : (2 * r + 1) * π * ‖x‖ = (r : ℝ) * (2 * π * ‖x‖) + 2 * π * ‖x‖ / 2 := by ring
      have := Real.pi_gt_three
      linarith
  -- the product
  have hprod : ∀ k : ℕ, k ≤ r → 2 ^ k * ‖p₀‖ ^ (k ^ 2 + 2 * k) ≤
      ‖∏ j ∈ range k, (1 + p₀ ^ (2 * j + 3))‖ ^ 2 := by
    intro k
    induction k with
    | zero => intro; simp
    | succ k ih =>
      intro hk
      have h1 := ih (by omega)
      have h2 := n74_m_one_add_sq (hre_pos k (by omega))
      rw [norm_pow] at h2
      rw [prod_range_succ, norm_mul, mul_pow]
      have e : 2 ^ (k + 1) * ‖p₀‖ ^ ((k + 1) ^ 2 + 2 * (k + 1)) =
          (2 ^ k * ‖p₀‖ ^ (k ^ 2 + 2 * k)) * (2 * ‖p₀‖ ^ (2 * k + 3)) := by
        rw [show (k + 1) ^ 2 + 2 * (k + 1) = (k ^ 2 + 2 * k) + (2 * k + 3) by ring, pow_add,
          pow_succ]; ring
      rw [e]
      exact mul_le_mul h1 h2 (by positivity) (by positivity)
  have hP := hprod r le_rfl
  have hqp : qPochhammer ((-p₀) ^ 3) ((-p₀) ^ 2) r = ∏ j ∈ range r, (1 + p₀ ^ (2 * j + 3)) := by
    simp only [qPochhammer, hfac]
  have hPpos : 0 < ‖∏ j ∈ range r, (1 + p₀ ^ (2 * j + 3))‖ := by
    have : 0 < 2 ^ r * ‖p₀‖ ^ (r ^ 2 + 2 * r) := by positivity
    nlinarith [norm_nonneg (∏ j ∈ range r, (1 + p₀ ^ (2 * j + 3)))]
  have hc : ‖n74_d_c (n74_d_p x) r‖ = ‖p₀‖ ^ (r ^ 2 + r) /
      ‖∏ j ∈ range r, (1 + p₀ ^ (2 * j + 3))‖ := by
    rw [n74_d_c, hp, hqp, norm_div, norm_pow, norm_neg]
  -- `|c_r|² ≤ 2^{−r}`
  have hsq : ‖n74_d_c (n74_d_p x) r‖ ^ 2 ≤ ((1 / √2) ^ r) ^ 2 := by
    rw [hc, div_pow, ← pow_mul, div_le_iff₀ (by positivity)]
    have e1 : ((1 / √2) ^ r) ^ 2 = 1 / 2 ^ r := by
      have h2 : (1 / √2) ^ 2 = (1 / 2 : ℝ) := by
        rw [div_pow, one_pow, Real.sq_sqrt (by norm_num)]
      calc ((1 / √2) ^ r) ^ 2 = ((1 / √2) ^ 2) ^ r := by rw [← pow_mul, ← pow_mul, mul_comm]
        _ = 1 / 2 ^ r := by rw [h2, one_div_pow]
    rw [e1]
    have e2 : ‖p₀‖ ^ ((r ^ 2 + r) * 2) = ‖p₀‖ ^ (r ^ 2) * ‖p₀‖ ^ (r ^ 2 + 2 * r) := by
      rw [← pow_add]; congr 1; ring
    rw [e2]
    have h3 : ‖p₀‖ ^ (r ^ 2) ≤ 1 := pow_le_one₀ hp₀0.le hp₀n
    have h4 : 0 < (2 : ℝ) ^ r := by positivity
    calc ‖p₀‖ ^ (r ^ 2) * ‖p₀‖ ^ (r ^ 2 + 2 * r) ≤ 1 * ‖p₀‖ ^ (r ^ 2 + 2 * r) := by gcongr
      _ = 1 / 2 ^ r * (2 ^ r * ‖p₀‖ ^ (r ^ 2 + 2 * r)) := by field_simp
      _ ≤ _ := by gcongr
  exact (pow_le_pow_iff_left₀ (norm_nonneg _) (by positivity) two_ne_zero).1 hsq


end MockTheta.N77
