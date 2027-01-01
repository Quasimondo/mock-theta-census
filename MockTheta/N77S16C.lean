module

public import MockTheta.N77S16B
public import MockTheta.N77TCusp
import Mathlib.Tactic

/-!
# v281 Theorem 319 (2): Corollary 13 of v120 on every ray, uniformly in `n`

Notation of v118/v120 (`MockTheta.N74DC13`): `t = −2πix`, `A_c = W(iQ^c)`, `B_c = W(−iQ^c)`
(`cA`, `cB`), `M_c`, `N_c`, `Q̃^{1/4} = crt x`, `exp(±i·Cl₂/t)`, `p = −e^{πix}`.

* `n77_s16_sector`: the estimates of `N74.n74_d_sector` on `ε₁ ≤ arg x ≤ ε_max < 90°`;
* `n77_s16_ptB`, `n77_s16_ptA`, `n77_s16_ptW`: the proofs of `n74_d_cor13_i`, `n74_d_cor13_ii`,
  `n74_d_cor13_iii` at one point `x`, from bounds `D|t|` for `M_c`, `N_c` with `D|t| ≤ 1`, with
  constants linear in `D`;
* `n77_s16_T319_2` (tagged): Theorem 319 (2) — Corollary 13 (i), (ii) uniformly for real
  `|c| ≤ C₀ log(1/|t|)` with error `O((1 + c²)|t|)`, (iii) uniformly for integers
  `|n| ≤ C₀ log(1/|t|)` with error `O((1 + n²)|t|)`, on `ε₀ ≤ arg x ≤ ε_max`, and the growth
  clause of (iii);
* `n77_s16_T319` (tagged): Theorem 319 whole.
-/

@[expose] public section

open Complex Filter Topology QSeries.Analytic
open scoped Real

noncomputable section

namespace MockTheta.N77

open MockTheta.V189 MockTheta.Z9 MockTheta.Z7 MockTheta.V118C MockTheta.N74 MockTheta.N46

/-- The estimates of `n74_d_sector` on a sector `ε₁ ≤ arg x ≤ ε_max < 90°`. -/
lemma n77_s16_sector {ε₁ εm : ℝ} (hε₁ : 0 < ε₁) (hεm0 : 0 < εm) (hεm : εm < π / 2) :
    ∃ R₁ K₂ r₁ : ℝ, 0 ≤ R₁ ∧ 0 ≤ K₂ ∧ 0 < r₁ ∧
    ∀ x : ℂ, x ≠ 0 → ε₁ ≤ arg x → arg x ≤ εm → ‖x‖ ≤ r₁ →
      0 < arg x ∧ 0 < x.im ∧ ‖n74_d_t x‖ ≤ 1 ∧ ‖crt x‖ ≤ 1 / 2 ∧
      ‖crt x‖ ≤ R₁ * ‖n74_d_t x‖ ∧ ‖n74_d_eC x‖ ≤ K₂ * ‖n74_d_t x‖ ∧
      ‖n74_d_eC x‖ ≤ 1 ∧ ‖n74_d_eC x‖ * ‖n74_d_fC x‖ = 1 := by
  have hpi := Real.pi_pos
  set ε₂ := min ε₁ 1
  have hε₂ : 0 < ε₂ := lt_min hε₁ one_pos
  have hε₂1 : ε₂ ≤ 1 := min_le_right _ _
  have hs1 : 0 < Real.sin ε₂ :=
    Real.sin_pos_of_pos_of_lt_pi hε₂ (by linarith [Real.pi_gt_three])
  have hca : 0 < Real.cos εm := Real.cos_pos_of_mem_Ioo ⟨by linarith, hεm⟩
  set c₀ := Cl2 (π / 3) * Real.cos εm / (2 * π)
  have hc₀ : 0 < c₀ := by have := n74_d_Cl2_ge; positivity
  refine ⟨1 / (π ^ 2 * Real.sin ε₂), 1 / (2 * π * c₀),
    min (1 / (2 * π)) (π * Real.sin ε₂ / 4), by positivity, by positivity, by positivity,
    fun x hx he1 he2 hxr ↦ ?_⟩
  have hx0 : 0 < ‖x‖ := norm_pos_iff.2 hx
  have ha0 : 0 < arg x := lt_of_lt_of_le hε₁ he1
  have haπ : arg x < π / 2 := he2.trans_lt hεm
  have him : 0 < x.im := by
    rw [← Complex.norm_mul_sin_arg]
    exact mul_pos hx0 (Real.sin_pos_of_pos_of_lt_pi ha0 (by linarith))
  have hT := n74_d_t_norm x
  have hr := n74_d_crt_le hx hε₂ ((min_le_left _ _).trans he1) haπ.le
  have hxr1 : ‖x‖ ≤ 1 / (2 * π) := hxr.trans (min_le_left _ _)
  have hxr2 : ‖x‖ ≤ π * Real.sin ε₂ / 4 := hxr.trans (min_le_right _ _)
  have hcos : Real.cos εm ≤ Real.cos (arg x) :=
    Real.cos_le_cos_of_nonneg_of_le_pi ha0.le (by linarith) he2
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

/-- **(i) at one point**: from `|M_c − m₁| ≤ D|t||e^{iCl₂/t}|`, `|N_c − m_B| ≤ D|t||e^{−iCl₂/t}|`,
`D|t| ≤ 1`: `|B_c − m_B| ≤ (KR₁(2κ + 2) + D)|t||e^{−iCl₂/t}|`, `K = 2 + 2/L`. -/
lemma n77_s16_ptB {x : ℂ} (him : 0 < x.im) (c : ℝ) {R₁ D : ℝ} (hR₁ : 0 ≤ R₁)
    (hT1 : ‖n74_d_t x‖ ≤ 1) (hrh : ‖crt x‖ ≤ 1 / 2) (hrT : ‖crt x‖ ≤ R₁ * ‖n74_d_t x‖)
    (hef : ‖n74_d_eC x‖ * ‖n74_d_fC x‖ = 1) (he1 : ‖n74_d_eC x‖ ≤ 1)
    (hDT : D * ‖n74_d_t x‖ ≤ 1)
    (hM : ‖cM x c - n74_d_κ * cexp (-(π * I * c / 3)) * n74_d_eC x‖ ≤
      D * ‖n74_d_t x‖ * ‖n74_d_eC x‖)
    (hN : ‖n74_d_N x c - n74_d_κ * cexp (π * I * c / 3) * n74_d_fC x‖ ≤
      D * ‖n74_d_t x‖ * ‖n74_d_fC x‖) :
    ‖cB x c - n74_d_κ * cexp (π * I * c / 3) * n74_d_fC x‖ ≤
      ((2 + 2 / n74_d_L) * R₁ * (2 * n74_d_κ + 2) + D) * ‖n74_d_t x‖ * ‖n74_d_fC x‖ := by
  have hL := n74_d_L_pos
  have hκ := n74_d_κ_pos
  set K := 2 + 2 / n74_d_L
  have hK : 0 ≤ K := by positivity
  set T := ‖n74_d_t x‖
  set r := crt x
  set e := ‖n74_d_eC x‖
  set F := ‖n74_d_fC x‖
  have hT0 : 0 ≤ T := norm_nonneg _
  have hF0 : 0 ≤ F := norm_nonneg _
  have he0 : 0 ≤ e := norm_nonneg _
  have heF : e ≤ F := by nlinarith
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
  have hE1 := n74_d_cE_approx hr0 hrh hY
  have hO2 : ‖cO r (r ^ 2 * cYt x c)‖ ≤ K * ‖r‖ ^ 4 := by
    have h4 := n74_d_cO_approx hr0 hrh hY2
    have h5 : ‖r * (r ^ 2 * cYt x c) / (1 - r ^ 4)‖ ≤ 2 * ‖r‖ ^ 4 := by
      rw [norm_div, norm_mul, norm_mul, norm_pow, n74_d_cYt_norm]
      have h6 : 1 / 2 ≤ ‖1 - r ^ 4‖ := n74_d_one_sub_r4 hrh
      rw [div_le_iff₀ (by linarith)]
      have : 0 ≤ ‖r‖ * (‖r‖ ^ 2 * ‖r‖) := by positivity
      nlinarith
    have h7 : ‖r‖ ^ 9 ≤ ‖r‖ ^ 4 := pow_le_pow_of_le_one (norm_nonneg _) (by linarith) (by norm_num)
    calc ‖cO r (r ^ 2 * cYt x c)‖ ≤ ‖r * (r ^ 2 * cYt x c) / (1 - r ^ 4)‖ +
          ‖cO r (r ^ 2 * cYt x c) - r * (r ^ 2 * cYt x c) / (1 - r ^ 4)‖ := by
          have := norm_add_le (r * (r ^ 2 * cYt x c) / (1 - r ^ 4))
            (cO r (r ^ 2 * cYt x c) - r * (r ^ 2 * cYt x c) / (1 - r ^ 4))
          rwa [add_sub_cancel] at this
      _ ≤ 2 * ‖r‖ ^ 4 + 2 * ‖r‖ ^ 4 / n74_d_L := by
          gcongr
          exact h4.trans (by gcongr)
      _ = K * ‖r‖ ^ 4 := by simp only [K]; ring
  have hsol := (n74_d_lemmaP102_iv him c).2.2
  have key : cB x c - n74_d_κ * cexp (π * I * c / 3) * n74_d_fC x =
      (cE r (cYt x c) - 1) * n74_d_N x c +
        (n74_d_N x c - n74_d_κ * cexp (π * I * c / 3) * n74_d_fC x) -
        cO r (r ^ 2 * cYt x c) * cM x c := by
    rw [hsol]; ring
  rw [key]
  have hNle : ‖n74_d_N x c‖ ≤ (n74_d_κ + 1) * F := by
    have := norm_le_insert' (n74_d_N x c) (n74_d_κ * cexp (π * I * c / 3) * n74_d_fC x)
    rw [norm_mul, norm_mul, n74_d_norm_exp_c', Complex.norm_real,
      Real.norm_of_nonneg hκ.le, mul_one] at this
    have : D * T * F ≤ F := by nlinarith
    linarith
  have hMle : ‖cM x c‖ ≤ (n74_d_κ + 1) * F := by
    have := norm_le_insert' (cM x c) (n74_d_κ * cexp (-(π * I * c / 3)) * n74_d_eC x)
    rw [norm_mul, norm_mul, n74_d_norm_exp_c, Complex.norm_real,
      Real.norm_of_nonneg hκ.le, mul_one] at this
    have : D * T * e ≤ e := by nlinarith
    nlinarith
  have b1 : ‖(cE r (cYt x c) - 1) * n74_d_N x c‖ ≤ K * (R₁ * T) * ((n74_d_κ + 1) * F) := by
    rw [norm_mul]
    refine mul_le_mul ?_ hNle (norm_nonneg _) (by positivity)
    refine hE1.trans ?_
    calc 2 * ‖r‖ ^ 4 / n74_d_L ≤ 2 * ‖r‖ ^ 4 / n74_d_L + 2 * ‖r‖ ^ 4 :=
          le_add_of_nonneg_right (by positivity)
      _ = K * ‖r‖ ^ 4 := by simp only [K]; ring
      _ ≤ K * (R₁ * T) := by gcongr
  have b3 : ‖cO r (r ^ 2 * cYt x c) * cM x c‖ ≤ K * (R₁ * T) * ((n74_d_κ + 1) * F) := by
    rw [norm_mul]
    exact mul_le_mul (hO2.trans (by gcongr)) hMle (norm_nonneg _) (by positivity)
  have := norm_sub_le ((cE r (cYt x c) - 1) * n74_d_N x c +
    (n74_d_N x c - n74_d_κ * cexp (π * I * c / 3) * n74_d_fC x))
    (cO r (r ^ 2 * cYt x c) * cM x c)
  have := norm_add_le ((cE r (cYt x c) - 1) * n74_d_N x c)
    (n74_d_N x c - n74_d_κ * cexp (π * I * c / 3) * n74_d_fC x)
  have e3 : (K * R₁ * (2 * n74_d_κ + 2) + D) * T * F =
      K * (R₁ * T) * ((n74_d_κ + 1) * F) + D * T * F +
        K * (R₁ * T) * ((n74_d_κ + 1) * F) := by ring
  rw [e3]
  linarith

/-- **(ii) at one point**: `|A_c − m₁ − m₂| ≤ (2KR₁(κ + 1) + 2κR₁ + 3D)|t|(|e^{iCl₂/t}| +
|Q̃^{1/2}e^{−iCl₂/t}|)`. -/
lemma n77_s16_ptA {x : ℂ} (him : 0 < x.im) (c : ℝ) {R₁ D : ℝ} (hR₁ : 0 ≤ R₁) (hD : 0 ≤ D)
    (hT1 : ‖n74_d_t x‖ ≤ 1) (hrh : ‖crt x‖ ≤ 1 / 2) (hrT : ‖crt x‖ ≤ R₁ * ‖n74_d_t x‖)
    (hDT : D * ‖n74_d_t x‖ ≤ 1)
    (hM : ‖cM x c - n74_d_κ * cexp (-(π * I * c / 3)) * n74_d_eC x‖ ≤
      D * ‖n74_d_t x‖ * ‖n74_d_eC x‖)
    (hN : ‖n74_d_N x c - n74_d_κ * cexp (π * I * c / 3) * n74_d_fC x‖ ≤
      D * ‖n74_d_t x‖ * ‖n74_d_fC x‖) :
    ‖cA x c - n74_d_κ * cexp (-(π * I * c / 3)) * n74_d_eC x -
        I * n74_d_κ * cexp (7 * π * I * c / 3) * (crt x ^ 2 * n74_d_fC x)‖ ≤
      (2 * (2 + 2 / n74_d_L) * R₁ * (n74_d_κ + 1) + 2 * n74_d_κ * R₁ + 3 * D) *
        ‖n74_d_t x‖ * (‖n74_d_eC x‖ + ‖crt x ^ 2 * n74_d_fC x‖) := by
  have hL := n74_d_L_pos
  have hκ := n74_d_κ_pos
  set K := 2 + 2 / n74_d_L
  have hK : 0 ≤ K := by positivity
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
  have hNle : ‖n74_d_N x c‖ ≤ (n74_d_κ + 1) * F := by
    have := norm_le_insert' (n74_d_N x c) mB
    rw [hmBn] at this
    have : D * T * F ≤ F := by nlinarith
    linarith
  have hMle : ‖cM x c‖ ≤ (n74_d_κ + 1) * e := by
    have := norm_le_insert' (cM x c) m1
    rw [norm_mul, norm_mul, n74_d_norm_exp_c, Complex.norm_real,
      Real.norm_of_nonneg hκ.le, mul_one] at this
    have : D * T * e ≤ e := by nlinarith
    linarith
  have b1 : ‖(cE r (r ^ 2 * Y) - 1) * cM x c‖ ≤ K * R₁ * (n74_d_κ + 1) * T * e := by
    rw [norm_mul]
    have hE := n74_d_cE_approx hr0 hrh hY2
    have : ‖cE r (r ^ 2 * Y) - 1‖ ≤ K * (R₁ * T) := by
      refine hE.trans ?_
      calc 2 * ‖r‖ ^ 4 / n74_d_L ≤ 2 * ‖r‖ ^ 4 / n74_d_L + 2 * ‖r‖ ^ 4 :=
            le_add_of_nonneg_right (by positivity)
        _ = K * ‖r‖ ^ 4 := by simp only [K]; ring
        _ ≤ K * (R₁ * T) := by gcongr
    calc _ ≤ K * (R₁ * T) * ((n74_d_κ + 1) * e) :=
          mul_le_mul this hMle (norm_nonneg _) (by positivity)
      _ = _ := by ring
  have b3 : ‖(cO r Y - u) * n74_d_N x c‖ ≤ K * R₁ * (n74_d_κ + 1) * T * (‖r‖ ^ 2 * F) := by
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
    calc _ ≤ K * ‖r‖ ^ 2 * (R₁ * T) * ((n74_d_κ + 1) * F) :=
          mul_le_mul this hNle (norm_nonneg _) (by positivity)
      _ = _ := by ring
  have b4 : ‖u * (n74_d_N x c - mB)‖ ≤ 2 * D * T * (‖r‖ ^ 2 * F) := by
    rw [norm_mul]
    calc _ ≤ 2 * ‖r‖ ^ 2 * (D * T * F) := mul_le_mul hun hN (norm_nonneg _) (by positivity)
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
  have h0 : 0 ≤ ‖r‖ ^ 2 * F := by positivity
  have hfin : K * R₁ * (n74_d_κ + 1) * T * e + D * T * e +
      K * R₁ * (n74_d_κ + 1) * T * (‖r‖ ^ 2 * F) + 2 * D * T * (‖r‖ ^ 2 * F) +
      2 * n74_d_κ * R₁ * T * (‖r‖ ^ 2 * F) ≤
      (2 * K * R₁ * (n74_d_κ + 1) + 2 * n74_d_κ * R₁ + 3 * D) * T * (e + ‖r‖ ^ 2 * F) := by
    have : 0 ≤ (K * R₁ * (n74_d_κ + 1) + 2 * n74_d_κ * R₁ + 2 * D) * T * e +
        (K * R₁ * (n74_d_κ + 1) + D) * T * (‖r‖ ^ 2 * F) := by positivity
    nlinarith
  linarith

/-- **(iii) at one point**, from (i), (ii) with constants `C_b`, `C_a`, `|e^{iCl₂/t}| ≤ K₂|t|`. -/
lemma n77_s16_ptW {x : ℂ} (him : 0 < x.im) (n : ℤ) {c : ℝ} (hc : c = ((n : ℝ) + 1) / 2)
    {R₁ K₂ Ca Cb : ℝ} (hR₁ : 0 ≤ R₁) (hK₂ : 0 ≤ K₂) (hCa : 0 ≤ Ca) (hCb : 0 ≤ Cb)
    (hT1 : ‖n74_d_t x‖ ≤ 1) (hrh : ‖crt x‖ ≤ 1 / 2) (hrT : ‖crt x‖ ≤ R₁ * ‖n74_d_t x‖)
    (heT : ‖n74_d_eC x‖ ≤ K₂ * ‖n74_d_t x‖) (he1 : ‖n74_d_eC x‖ ≤ 1)
    (hef : ‖n74_d_eC x‖ * ‖n74_d_fC x‖ = 1)
    (hB : ‖cB x c - n74_d_κ * cexp (π * I * c / 3) * n74_d_fC x‖ ≤
      Cb * ‖n74_d_t x‖ * ‖n74_d_fC x‖)
    (hA : ‖cA x c - n74_d_κ * cexp (-(π * I * c / 3)) * n74_d_eC x -
        I * n74_d_κ * cexp (7 * π * I * c / 3) * (crt x ^ 2 * n74_d_fC x)‖ ≤
      Ca * ‖n74_d_t x‖ * (‖n74_d_eC x‖ + ‖crt x ^ 2 * n74_d_fC x‖)) :
    ‖cω (n74_d_p x) (n74_d_p x ^ (n + 1)) - (1 - (-1) ^ (n + 1) * I) / 2 * n74_d_κ *
        cexp (π * I * ((n : ℂ) + 1) / 6) * n74_d_fC x‖ ≤
      (Cb + (Ca + n74_d_κ) * (K₂ + R₁)) * ‖n74_d_t x‖ * ‖n74_d_fC x‖ ∧
    ‖cω (n74_d_p x) (-(n74_d_p x ^ (n + 1))) - (1 + (-1) ^ (n + 1) * I) / 2 * n74_d_κ *
        cexp (π * I * ((n : ℂ) + 1) / 6) * n74_d_fC x‖ ≤
      (Cb + (Ca + n74_d_κ) * (K₂ + R₁)) * ‖n74_d_t x‖ * ‖n74_d_fC x‖ := by
  subst hc
  set c : ℝ := ((n : ℝ) + 1) / 2
  have hκ := n74_d_κ_pos
  set C := Cb + (Ca + n74_d_κ) * (K₂ + R₁)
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

/-- `(1 + c²)T ≤ 2/M` from `(M|c|)³T ≤ 1`, `T ≤ 1/M`, `M ≥ 1`. -/
lemma n77_s16_sq_le {c T M : ℝ} (hM : 1 ≤ M) (hT : 0 ≤ T) (hTM : T ≤ 1 / M)
    (h : (M * |c|) ^ 3 * T ≤ 1) : (1 + c ^ 2) * T ≤ 2 / M := by
  have hM0 : 0 < M := by linarith
  have hc0 := abs_nonneg c
  have h1M : 1 / M ≤ 1 := by rw [div_le_one hM0]; exact hM
  have hc3 : |c| ^ 3 * T ≤ 1 / M := by
    have e : (M * |c|) ^ 3 * T = M ^ 3 * (|c| ^ 3 * T) := by ring
    rw [e] at h
    have hM3 : M ≤ M ^ 3 := by
      have h1 : 1 ≤ M ^ 2 := by nlinarith
      nlinarith
    rw [le_div_iff₀ hM0]
    have : 0 ≤ |c| ^ 3 * T := by positivity
    nlinarith
  rcases le_total |c| 1 with h1 | h1
  · have : c ^ 2 ≤ 1 := by rw [← sq_abs]; nlinarith
    have : (1 + c ^ 2) * T ≤ 2 * T := by nlinarith
    calc (1 + c ^ 2) * T ≤ 2 * T := this
      _ ≤ 2 * (1 / M) := by gcongr
      _ = 2 / M := by ring
  · have : c ^ 2 ≤ |c| ^ 3 := by rw [← sq_abs]; nlinarith
    have : c ^ 2 * T ≤ |c| ^ 3 * T := by gcongr
    calc (1 + c ^ 2) * T = T + c ^ 2 * T := by ring
      _ ≤ 1 / M + 1 / M := by linarith
      _ = 2 / M := by ring

set_option maxHeartbeats 1000000 in
-- the uniform constants
/-- **v281 Theorem 319 (2)**: for `0 < ε₀ ≤ ε_max < 90°` and `C₀ ≥ 0`, uniformly for
`ε₀ ≤ arg x ≤ ε_max` as `|t| → 0`: v120 Corollary 13 (i), (ii) with error `O((1 + c²)|t|)` for
all real `|c| ≤ C₀ log(1/|t|)`, and (iii)
`ω₀(±p^{n+1}) = ½(1 ∓ (−1)^{n+1}i)κe^{iπ(n+1)/6}exp(−i·Cl₂/t)(1 + O((1 + n²)|t|))` for all
integers `|n| ≤ C₀ log(1/|t|)`; each `ω₀(±p^{n+1})` lacks modular growth at `p = −1` and is not
in the classes of the Lemma of v28.

Scope: `t = −2πix`, `p = −e^{πix}`, notation of `N74.n74_d_cor13_i`–`n74_d_cor13_iii`; errors as
`K(1 + c²)|t|` resp. `K(1 + n²)|t|` times the sizes of the main terms for `0 < |x| ≤ r₀`; the
growth clause is that of `n77_tt_cor13` (it already holds from the rays below `arctan ½`).
[formalises: v281 Theorem 319 (2)] -/
theorem n77_s16_T319_2 {ε₀ εm : ℝ} (hε₀ : 0 < ε₀) (hεm : εm < π / 2) {C₀ : ℝ} (hC₀ : 0 ≤ C₀) :
    (∃ K r₀ : ℝ, 0 < r₀ ∧ ∀ x : ℂ, x ≠ 0 → ε₀ ≤ arg x → arg x ≤ εm → ‖x‖ ≤ r₀ →
      (∀ c : ℝ, |c| ≤ C₀ * Real.log (1 / ‖n74_d_t x‖) →
        ‖cB x c - n74_d_κ * cexp (π * I * c / 3) * n74_d_fC x‖ ≤
          K * (1 + c ^ 2) * ‖n74_d_t x‖ * ‖n74_d_fC x‖ ∧
        ‖cA x c - n74_d_κ * cexp (-(π * I * c / 3)) * n74_d_eC x -
            I * n74_d_κ * cexp (7 * π * I * c / 3) * (crt x ^ 2 * n74_d_fC x)‖ ≤
          K * (1 + c ^ 2) * ‖n74_d_t x‖ * (‖n74_d_eC x‖ + ‖crt x ^ 2 * n74_d_fC x‖)) ∧
      (∀ n : ℤ, |(n : ℝ)| ≤ C₀ * Real.log (1 / ‖n74_d_t x‖) →
        ‖cω (n74_d_p x) (n74_d_p x ^ (n + 1)) - (1 - (-1) ^ (n + 1) * I) / 2 * n74_d_κ *
            cexp (π * I * ((n : ℂ) + 1) / 6) * n74_d_fC x‖ ≤
          K * (1 + (n : ℝ) ^ 2) * ‖n74_d_t x‖ * ‖n74_d_fC x‖ ∧
        ‖cω (n74_d_p x) (-(n74_d_p x ^ (n + 1))) - (1 + (-1) ^ (n + 1) * I) / 2 * n74_d_κ *
            cexp (π * I * ((n : ℂ) + 1) / 6) * n74_d_fC x‖ ≤
          K * (1 + (n : ℝ) ^ 2) * ‖n74_d_t x‖ * ‖n74_d_fC x‖)) ∧
    (∀ n : ℤ, (¬ n74_d_modGrowth (fun x ↦ cω (n74_d_p x) (n74_d_p x ^ (n + 1))) ∧
        ¬ n77_nn_Mixed (fun X ↦ cω (cexp (2 * π * I * X)) (cexp (2 * π * I * X) ^ (n + 1)))) ∧
      (¬ n74_d_modGrowth (fun x ↦ cω (n74_d_p x) (-(n74_d_p x ^ (n + 1)))) ∧
        ¬ n77_nn_Mixed
          (fun X ↦ cω (cexp (2 * π * I * X)) (-(cexp (2 * π * I * X) ^ (n + 1)))))) := by
  refine ⟨?_, n77_tt_cor13.2.2⟩
  have hpi := Real.pi_pos
  have hκ := n74_d_κ_pos
  have hL := n74_d_L_pos
  have hε0m : 0 < εm ∨ εm ≤ 0 := lt_or_ge 0 εm
  rcases hε0m with hεm0 | hεm0
  swap
  · refine ⟨0, 1, one_pos, fun x _ h0 h1 _ ↦ absurd (h0.trans h1) (not_le.2 (by linarith))⟩
  set C₁ := C₀ + 1 with hC₁
  have hC₁0 : 0 ≤ C₁ := by positivity
  obtain ⟨K₁, r₁, hr₁, h319⟩ := n77_s16_T319_1 hεm0 hεm hC₁0
  obtain ⟨R₁, K₂, r₃, hR₁, hK₂, hr₃, hsec⟩ := n77_s16_sector hε₀ hεm0 hεm
  set A₁ := |K₁| with hA₁
  set M := 2 * (A₁ + 1) with hM
  have hM1 : 1 ≤ M := by rw [hM]; linarith [abs_nonneg K₁]
  have hM0 : 0 < M := by linarith
  obtain ⟨T₁, hT₁, hlog⟩ := lhu_log_cube (C₀ := M * C₁) (by positivity)
  set K := 2 + 2 / n74_d_L with hKdef
  have hK0 : 0 ≤ K := by positivity
  set Cb₀ := K * R₁ * (2 * n74_d_κ + 2) with hCb₀
  set Ca₀ := 2 * K * R₁ * (n74_d_κ + 1) + 2 * n74_d_κ * R₁ with hCa₀
  set Kf := 2 * ((Cb₀ + A₁) + (Ca₀ + 3 * A₁ + n74_d_κ) * (K₂ + R₁) + (Ca₀ + 3 * A₁))
    with hKf
  have hCb₀0 : 0 ≤ Cb₀ := by positivity
  have hCa₀0 : 0 ≤ Ca₀ := by positivity
  set ρ := min (min T₁ (1 / M)) (Real.exp (-1)) with hρ
  have hρ0 : 0 < ρ := lt_min (lt_min hT₁ (by positivity)) (Real.exp_pos _)
  refine ⟨Kf, min (min r₁ r₃) (ρ / (2 * π)),
    lt_min (lt_min hr₁ hr₃) (by positivity), fun x hx0 h0 h1 hxr ↦ ?_⟩
  have hxr₁ : ‖x‖ ≤ r₁ := hxr.trans ((min_le_left _ _).trans (min_le_left _ _))
  have hxr₃ : ‖x‖ ≤ r₃ := hxr.trans ((min_le_left _ _).trans (min_le_right _ _))
  have hxρ : ‖x‖ ≤ ρ / (2 * π) := hxr.trans (min_le_right _ _)
  obtain ⟨ha0, him, hT1, hrh, hrT, heT, he1, hef⟩ := hsec x hx0 h0 h1 hxr₃
  set T := ‖n74_d_t x‖ with hT
  have hTρ : T ≤ ρ := by
    rw [hT, n74_d_t_norm]; rwa [le_div_iff₀ (by positivity), mul_comm] at hxρ
  have hT0 : 0 < T := by rw [hT, n74_d_t_norm]; have := norm_pos_iff.2 hx0; positivity
  have hTT₁ : T ≤ T₁ := hTρ.trans ((min_le_left _ _).trans (min_le_left _ _))
  have hTM : T ≤ 1 / M := hTρ.trans ((min_le_left _ _).trans (min_le_right _ _))
  have hTe : T ≤ Real.exp (-1) := hTρ.trans (min_le_right _ _)
  have hlog1 : 1 ≤ Real.log (1 / T) := by
    rw [Real.le_log_iff_exp_le (by positivity), le_div_iff₀ hT0]
    calc Real.exp 1 * T ≤ Real.exp 1 * Real.exp (-1) := by gcongr
      _ = 1 := by rw [← Real.exp_add]; simp
  -- the pointwise bounds for every admissible `c`
  have hpt : ∀ c : ℝ, |c| ≤ C₁ * Real.log (1 / T) →
      ‖cB x c - n74_d_κ * cexp (π * I * c / 3) * n74_d_fC x‖ ≤
        (Cb₀ + A₁ * (1 + c ^ 2)) * T * ‖n74_d_fC x‖ ∧
      ‖cA x c - n74_d_κ * cexp (-(π * I * c / 3)) * n74_d_eC x -
          I * n74_d_κ * cexp (7 * π * I * c / 3) * (crt x ^ 2 * n74_d_fC x)‖ ≤
        (Ca₀ + 3 * (A₁ * (1 + c ^ 2))) * T * (‖n74_d_eC x‖ + ‖crt x ^ 2 * n74_d_fC x‖) := by
    intro c hc
    obtain ⟨hM', hN'⟩ := h319 x hx0 ha0 h1 hxr₁ c hc
    have hMc : |M * c| ≤ M * C₁ * Real.log (1 / T) := by
      rw [abs_mul, abs_of_pos hM0]
      calc M * |c| ≤ M * (C₁ * Real.log (1 / T)) := mul_le_mul_of_nonneg_left hc hM0.le
        _ = M * C₁ * Real.log (1 / T) := by ring
    have hcube : (M * |c|) ^ 3 * T ≤ 1 := by
      have := hlog T hT0 hTT₁
      calc (M * |c|) ^ 3 * T = |M * c| ^ 3 * T := by rw [abs_mul, abs_of_pos hM0]
        _ ≤ (M * C₁ * Real.log (1 / T)) ^ 3 * T := by gcongr
        _ ≤ 1 := this
    have hsq := n77_s16_sq_le hM1 hT0.le hTM hcube
    set D := A₁ * (1 + c ^ 2) with hD
    have hD0 : 0 ≤ D := by positivity
    have hDT : D * T ≤ 1 := by
      have : D * T = A₁ * ((1 + c ^ 2) * T) := by rw [hD]; ring
      rw [this]
      calc A₁ * ((1 + c ^ 2) * T) ≤ A₁ * (2 / M) := by gcongr
        _ ≤ 1 := by
          rw [hM, mul_div_assoc', div_le_one (by positivity)]; linarith
    have hM'' : ‖cM x c - n74_d_κ * cexp (-(π * I * c / 3)) * n74_d_eC x‖ ≤ D * T *
        ‖n74_d_eC x‖ := hM'.trans (by
          have := le_abs_self K₁
          have h0' : 0 ≤ (1 + c ^ 2) * T * ‖n74_d_eC x‖ := by positivity
          rw [hD]; nlinarith)
    have hN'' : ‖n74_d_N x c - n74_d_κ * cexp (π * I * c / 3) * n74_d_fC x‖ ≤ D * T *
        ‖n74_d_fC x‖ := hN'.trans (by
          have := le_abs_self K₁
          have h0' : 0 ≤ (1 + c ^ 2) * T * ‖n74_d_fC x‖ := by positivity
          rw [hD]; nlinarith)
    exact ⟨n77_s16_ptB him c hR₁ hT1 hrh hrT hef he1 hDT hM'' hN'',
      n77_s16_ptA him c hR₁ hD0 hT1 hrh hrT hDT hM'' hN''⟩
  have hX0 : 0 ≤ (Ca₀ + 3 * A₁ + n74_d_κ) * (K₂ + R₁) := by positivity
  have hA₁0 : 0 ≤ A₁ := abs_nonneg K₁
  have hKfb : Cb₀ + A₁ ≤ Kf := by rw [hKf]; linarith
  have hKfa : Ca₀ + 3 * A₁ ≤ Kf := by rw [hKf]; linarith
  have hlin : ∀ (a b u : ℝ), 0 ≤ a → 0 ≤ b → 1 ≤ u → a + b * u ≤ (a + b) * u := by
    intro a b u ha hb hu; nlinarith
  constructor
  · intro c hc
    have hL0 : 0 ≤ Real.log (1 / T) := by linarith
    have hc' : |c| ≤ C₁ * Real.log (1 / T) :=
      hc.trans (mul_le_mul_of_nonneg_right (show C₀ ≤ C₁ by rw [hC₁]; linarith) hL0)
    obtain ⟨hB, hA⟩ := hpt c hc'
    have h1c : (1 : ℝ) ≤ 1 + c ^ 2 := by have := sq_nonneg c; linarith
    have hTF : 0 ≤ T * ‖n74_d_fC x‖ := by positivity
    have hTS : 0 ≤ T * (‖n74_d_eC x‖ + ‖crt x ^ 2 * n74_d_fC x‖) := by positivity
    constructor
    · refine hB.trans ?_
      have e1 : Cb₀ + A₁ * (1 + c ^ 2) ≤ Kf * (1 + c ^ 2) :=
        (hlin _ _ _ hCb₀0 hA₁0 h1c).trans (mul_le_mul_of_nonneg_right hKfb (by linarith))
      calc (Cb₀ + A₁ * (1 + c ^ 2)) * T * ‖n74_d_fC x‖ =
          (Cb₀ + A₁ * (1 + c ^ 2)) * (T * ‖n74_d_fC x‖) := by ring
        _ ≤ Kf * (1 + c ^ 2) * (T * ‖n74_d_fC x‖) := mul_le_mul_of_nonneg_right e1 hTF
        _ = _ := by ring
    · refine hA.trans ?_
      have e1 : Ca₀ + 3 * (A₁ * (1 + c ^ 2)) ≤ Kf * (1 + c ^ 2) := by
        have := (hlin _ _ _ hCa₀0 (by positivity : (0 : ℝ) ≤ 3 * A₁) h1c).trans
          (mul_le_mul_of_nonneg_right hKfa (by linarith))
        linarith [show 3 * (A₁ * (1 + c ^ 2)) = 3 * A₁ * (1 + c ^ 2) by ring]
      calc (Ca₀ + 3 * (A₁ * (1 + c ^ 2))) * T * (‖n74_d_eC x‖ + ‖crt x ^ 2 * n74_d_fC x‖) =
          (Ca₀ + 3 * (A₁ * (1 + c ^ 2))) * (T * (‖n74_d_eC x‖ + ‖crt x ^ 2 * n74_d_fC x‖)) := by
            ring
        _ ≤ Kf * (1 + c ^ 2) * (T * (‖n74_d_eC x‖ + ‖crt x ^ 2 * n74_d_fC x‖)) :=
            mul_le_mul_of_nonneg_right e1 hTS
        _ = _ := by ring
  · intro n hn
    obtain ⟨c, hcdef⟩ : ∃ c : ℝ, c = ((n : ℝ) + 1) / 2 := ⟨_, rfl⟩
    have hc' : |c| ≤ C₁ * Real.log (1 / T) := by
      rw [hcdef, abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
      have := abs_add_le (n : ℝ) 1
      rw [abs_one] at this
      have h2 : |(n : ℝ) + 1| ≤ C₀ * Real.log (1 / T) + Real.log (1 / T) := by linarith
      rw [div_le_iff₀ (by norm_num : (0 : ℝ) < 2), hC₁]
      have hC0L : 0 ≤ C₀ * Real.log (1 / T) := mul_nonneg hC₀ (by linarith)
      nlinarith
    obtain ⟨hB, hA⟩ := hpt c hc'
    have hcn : 1 + c ^ 2 ≤ 2 * (1 + (n : ℝ) ^ 2) := by
      rw [hcdef]
      have e : 2 * (1 + (n : ℝ) ^ 2) - (1 + (((n : ℝ) + 1) / 2) ^ 2) =
          (6 * (n : ℝ) ^ 2 + ((n : ℝ) - 1) ^ 2 + 2) / 4 := by ring
      have := sq_nonneg ((n : ℝ) - 1)
      have := sq_nonneg (n : ℝ)
      linarith
    have h1c : (1 : ℝ) ≤ 1 + c ^ 2 := by have := sq_nonneg c; linarith
    have hCa : 0 ≤ Ca₀ + 3 * (A₁ * (1 + c ^ 2)) := by positivity
    have hCb : 0 ≤ Cb₀ + A₁ * (1 + c ^ 2) := by positivity
    obtain ⟨w1, w2⟩ := n77_s16_ptW him n hcdef hR₁ hK₂ hCa hCb hT1 hrh hrT heT he1 hef hB hA
    have hKR : 0 ≤ K₂ + R₁ := by positivity
    have hC : Cb₀ + A₁ * (1 + c ^ 2) + (Ca₀ + 3 * (A₁ * (1 + c ^ 2)) + n74_d_κ) * (K₂ + R₁) ≤
        Kf * (1 + (n : ℝ) ^ 2) := by
      have e1 : Cb₀ + A₁ * (1 + c ^ 2) ≤ (Cb₀ + A₁) * (1 + c ^ 2) :=
        hlin _ _ _ hCb₀0 hA₁0 h1c
      have e2' : Ca₀ + n74_d_κ + 3 * A₁ * (1 + c ^ 2) ≤
          (Ca₀ + n74_d_κ + 3 * A₁) * (1 + c ^ 2) :=
        hlin _ _ _ (by positivity) (by positivity) h1c
      have e2 : (Ca₀ + 3 * (A₁ * (1 + c ^ 2)) + n74_d_κ) * (K₂ + R₁) ≤
          (Ca₀ + 3 * A₁ + n74_d_κ) * (K₂ + R₁) * (1 + c ^ 2) := by
        have : Ca₀ + 3 * (A₁ * (1 + c ^ 2)) + n74_d_κ ≤
            (Ca₀ + 3 * A₁ + n74_d_κ) * (1 + c ^ 2) := by
          linarith [show Ca₀ + 3 * (A₁ * (1 + c ^ 2)) + n74_d_κ =
            Ca₀ + n74_d_κ + 3 * A₁ * (1 + c ^ 2) by ring,
            show (Ca₀ + 3 * A₁ + n74_d_κ) * (1 + c ^ 2) =
            (Ca₀ + n74_d_κ + 3 * A₁) * (1 + c ^ 2) by ring]
        calc (Ca₀ + 3 * (A₁ * (1 + c ^ 2)) + n74_d_κ) * (K₂ + R₁) ≤
            (Ca₀ + 3 * A₁ + n74_d_κ) * (1 + c ^ 2) * (K₂ + R₁) :=
              mul_le_mul_of_nonneg_right this hKR
          _ = _ := by ring
      set Y := (Cb₀ + A₁) + (Ca₀ + 3 * A₁ + n74_d_κ) * (K₂ + R₁) + (Ca₀ + 3 * A₁) with hY
      have hY0 : 0 ≤ Y := by positivity
      have e3 : Y * (1 + c ^ 2) ≤ Y * (2 * (1 + (n : ℝ) ^ 2)) :=
        mul_le_mul_of_nonneg_left hcn hY0
      have e4 : Kf = 2 * Y := by rw [hKf, hY]
      calc Cb₀ + A₁ * (1 + c ^ 2) + (Ca₀ + 3 * (A₁ * (1 + c ^ 2)) + n74_d_κ) * (K₂ + R₁)
          ≤ (Cb₀ + A₁) * (1 + c ^ 2) + (Ca₀ + 3 * A₁ + n74_d_κ) * (K₂ + R₁) * (1 + c ^ 2) :=
            add_le_add e1 e2
        _ ≤ Y * (1 + c ^ 2) := by
            have h0 : 0 ≤ (Ca₀ + 3 * A₁) * (1 + c ^ 2) :=
              mul_nonneg (by positivity) (by linarith)
            rw [hY]; linarith [show ((Cb₀ + A₁) + (Ca₀ + 3 * A₁ + n74_d_κ) * (K₂ + R₁) +
              (Ca₀ + 3 * A₁)) * (1 + c ^ 2) = (Cb₀ + A₁) * (1 + c ^ 2) +
              (Ca₀ + 3 * A₁ + n74_d_κ) * (K₂ + R₁) * (1 + c ^ 2) +
              (Ca₀ + 3 * A₁) * (1 + c ^ 2) by ring]
        _ ≤ Y * (2 * (1 + (n : ℝ) ^ 2)) := e3
        _ = Kf * (1 + (n : ℝ) ^ 2) := by rw [e4]; ring
    have hTF : 0 ≤ T * ‖n74_d_fC x‖ := by positivity
    have hfin : (Cb₀ + A₁ * (1 + c ^ 2) + (Ca₀ + 3 * (A₁ * (1 + c ^ 2)) + n74_d_κ) * (K₂ + R₁)) *
        T * ‖n74_d_fC x‖ ≤ Kf * (1 + (n : ℝ) ^ 2) * T * ‖n74_d_fC x‖ := by
      calc _ = (Cb₀ + A₁ * (1 + c ^ 2) + (Ca₀ + 3 * (A₁ * (1 + c ^ 2)) + n74_d_κ) *
            (K₂ + R₁)) * (T * ‖n74_d_fC x‖) := by ring
        _ ≤ Kf * (1 + (n : ℝ) ^ 2) * (T * ‖n74_d_fC x‖) := mul_le_mul_of_nonneg_right hC hTF
        _ = _ := by ring
    exact ⟨w1.trans hfin, w2.trans hfin⟩

/-- **v281 Theorem 319**: (1) and (2) — see `n77_s16_T319_1` and `n77_s16_T319_2`.

Scope: as in `n77_s16_T319_1` and `n77_s16_T319_2` (stated for `0 < ε_max < 90°`,
`0 < ε₀`, `C₀ ≥ 0`).
[formalises: v281 Theorem 319] -/
theorem n77_s16_T319 {ε₀ εm : ℝ} (hε₀ : 0 < ε₀) (hεm0 : 0 < εm) (hεm : εm < π / 2) {C₀ : ℝ}
    (hC₀ : 0 ≤ C₀) :
    (∃ K r₀ : ℝ, 0 < r₀ ∧ ∀ x : ℂ, x ≠ 0 → 0 < arg x → arg x ≤ εm →
      ‖x‖ ≤ r₀ → ∀ c : ℝ, |c| ≤ C₀ * Real.log (1 / ‖n74_d_t x‖) →
        ‖cM x c - n74_d_κ * cexp (-(π * I * c / 3)) * n74_d_eC x‖ ≤
          K * (1 + c ^ 2) * ‖n74_d_t x‖ * ‖n74_d_eC x‖ ∧
        ‖n74_d_N x c - n74_d_κ * cexp (π * I * c / 3) * n74_d_fC x‖ ≤
          K * (1 + c ^ 2) * ‖n74_d_t x‖ * ‖n74_d_fC x‖) ∧
    (∃ K r₀ : ℝ, 0 < r₀ ∧ ∀ x : ℂ, x ≠ 0 → ε₀ ≤ arg x → arg x ≤ εm → ‖x‖ ≤ r₀ →
      (∀ c : ℝ, |c| ≤ C₀ * Real.log (1 / ‖n74_d_t x‖) →
        ‖cB x c - n74_d_κ * cexp (π * I * c / 3) * n74_d_fC x‖ ≤
          K * (1 + c ^ 2) * ‖n74_d_t x‖ * ‖n74_d_fC x‖ ∧
        ‖cA x c - n74_d_κ * cexp (-(π * I * c / 3)) * n74_d_eC x -
            I * n74_d_κ * cexp (7 * π * I * c / 3) * (crt x ^ 2 * n74_d_fC x)‖ ≤
          K * (1 + c ^ 2) * ‖n74_d_t x‖ * (‖n74_d_eC x‖ + ‖crt x ^ 2 * n74_d_fC x‖)) ∧
      (∀ n : ℤ, |(n : ℝ)| ≤ C₀ * Real.log (1 / ‖n74_d_t x‖) →
        ‖cω (n74_d_p x) (n74_d_p x ^ (n + 1)) - (1 - (-1) ^ (n + 1) * I) / 2 * n74_d_κ *
            cexp (π * I * ((n : ℂ) + 1) / 6) * n74_d_fC x‖ ≤
          K * (1 + (n : ℝ) ^ 2) * ‖n74_d_t x‖ * ‖n74_d_fC x‖ ∧
        ‖cω (n74_d_p x) (-(n74_d_p x ^ (n + 1))) - (1 + (-1) ^ (n + 1) * I) / 2 * n74_d_κ *
            cexp (π * I * ((n : ℂ) + 1) / 6) * n74_d_fC x‖ ≤
          K * (1 + (n : ℝ) ^ 2) * ‖n74_d_t x‖ * ‖n74_d_fC x‖)) ∧
    (∀ n : ℤ, (¬ n74_d_modGrowth (fun x ↦ cω (n74_d_p x) (n74_d_p x ^ (n + 1))) ∧
        ¬ n77_nn_Mixed (fun X ↦ cω (cexp (2 * π * I * X)) (cexp (2 * π * I * X) ^ (n + 1)))) ∧
      (¬ n74_d_modGrowth (fun x ↦ cω (n74_d_p x) (-(n74_d_p x ^ (n + 1)))) ∧
        ¬ n77_nn_Mixed
          (fun X ↦ cω (cexp (2 * π * I * X)) (-(cexp (2 * π * I * X) ^ (n + 1)))))) :=
  ⟨n77_s16_T319_1 hεm0 hεm hC₀, (n77_s16_T319_2 hε₀ hεm hC₀).1,
    (n77_s16_T319_2 hε₀ hεm hC₀).2⟩

end MockTheta.N77
