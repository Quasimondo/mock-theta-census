module

public import MockTheta.N77U2T325a
public import MockTheta.N77U2P394
public import MockTheta.N77P9C6
import Mathlib.Tactic

/-!
# v282 Theorem 325 (1): ray asymptotics and growth law of `𝓑(e^{2πia}; e^{2πix})`

For `a ∈ (0, 1)` and `10° ≤ ε < 90°`, along `x = re^{iε}`, `r → 0⁺`:
`𝓑 = F + f(q/z)/(2z)` (Lemma P392 (1)) with `|f(q/z)/(2z)| = O(r^{−1/2})` (Lemma P394), and
`v279` Corollary 147 gives the law of `F`.
-/

@[expose] public section

open Complex Filter Topology Set
open scoped Real Nat ComplexConjugate

noncomputable section

namespace MockTheta.N77

open MockTheta.N21 MockTheta.N46 MockTheta.N53 QSeries.Modular

lemma n77_u2_norm_z (a : ℝ) : ‖cexp (2 * π * I * a)‖ = 1 := by
  rw [show 2 * π * I * (a : ℂ) = ((2 * π * a : ℝ) : ℂ) * I by push_cast; ring,
    Complex.norm_exp_ofReal_mul_I]

lemma n77_u2_norm_q {ε r : ℝ} : ‖qOf (n77_p9_ray ε r)‖ = Real.exp (-(2 * π * r * Real.sin ε)) := by
  rw [norm_qOf, n77_p9_ray]
  congr 1
  simp [Complex.mul_im, Complex.exp_ofReal_mul_I_im, Complex.exp_ofReal_mul_I_re]; ring

/-- `|𝓑 − F| ≤ K/√r` on the ray, for `0 < r ≤ 1`. -/
lemma n77_u2_BB_sub_F {ε : ℝ} (hε0 : π / 18 ≤ ε) (hε1 : ε < π / 2) (a : ℝ) :
    ∃ K : ℝ, ∀ r : ℝ, 0 < r → r ≤ 1 →
      ‖n77_u1_BB (cexp (2 * π * I * a)) (qOf (n77_p9_ray ε r)) -
        n21_F (qOf (n77_p9_ray ε r)) (cexp (2 * π * I * a))‖ ≤ K / Real.sqrt r := by
  have hpi := Real.pi_pos
  have hε0' : 0 < ε := lt_of_lt_of_le (by positivity) hε0
  have hs : 0 < Real.sin ε := Real.sin_pos_of_pos_of_lt_pi hε0' (by linarith)
  refine ⟨Real.exp (n77_u2_V ε) * (1 + Real.sqrt 5 / (2 * Real.sqrt (Real.sin ε))) / 2,
    fun r hr hr1 ↦ ?_⟩
  set z := cexp (2 * π * I * a)
  set q := qOf (n77_p9_ray ε r)
  have hz : ‖z‖ = 1 := n77_u2_norm_z a
  have hz0 : z ≠ 0 := Complex.exp_ne_zero _
  have hqn : ‖q‖ = Real.exp (-(2 * π * r * Real.sin ε)) := n77_u2_norm_q
  have hq1 : ‖q‖ < 1 := by
    rw [hqn]; exact (Real.exp_lt_exp.2 (by nlinarith [mul_pos hr hs])).trans_eq Real.exp_zero
  have hq0 : q ≠ 0 := Complex.exp_ne_zero _
  rw [n77_u1_BB_eq hq0 hq1 hz0, add_sub_cancel_left, norm_mul, norm_div, norm_one, norm_mul,
    hz, show ‖(2 : ℂ)‖ = 2 by simp]
  have hw : ‖q / z‖ ≤ 1 := by rw [norm_div, hz, div_one]; exact hq1.le
  have hP := (n77_u2_lemmaP394.1 ε r hε0 hε1.le hr (q / z) hw)
  have hsr : Real.sqrt r ≤ 1 := (Real.sqrt_le_sqrt hr1).trans_eq Real.sqrt_one
  have hs0 : 0 < Real.sqrt r := Real.sqrt_pos.2 hr
  have hss : 0 < Real.sqrt (Real.sin ε) := Real.sqrt_pos.2 hs
  have hb : 1 + Real.sqrt 5 / (2 * Real.sqrt (r * Real.sin ε)) ≤
      (1 + Real.sqrt 5 / (2 * Real.sqrt (Real.sin ε))) / Real.sqrt r := by
    rw [Real.sqrt_mul hr.le, le_div_iff₀ hs0, add_mul, one_mul]
    have : Real.sqrt 5 / (2 * (Real.sqrt r * Real.sqrt (Real.sin ε))) * Real.sqrt r =
        Real.sqrt 5 / (2 * Real.sqrt (Real.sin ε)) := by field_simp
    rw [this]; linarith
  calc 1 / (2 * 1) * ‖n77_u1_f (q / z) q‖
      ≤ 1 / 2 * (Real.exp (n77_u2_V ε) * (1 + Real.sqrt 5 / (2 * Real.sqrt (r * Real.sin ε)))) := by
        norm_num; exact hP
    _ ≤ 1 / 2 * (Real.exp (n77_u2_V ε) *
          ((1 + Real.sqrt 5 / (2 * Real.sqrt (Real.sin ε))) / Real.sqrt r)) := by
        gcongr
    _ = _ := by ring

/-- The growth law of `𝓑` on the ray from that of `F` (`v279` Corollary 147 (3)). -/
theorem n77_u2_T325_lim {a ε : ℝ} (ha0 : 0 < a) (ha1 : a < 1) (hε0 : π / 18 ≤ ε)
    (hε1 : ε < π / 2) :
    (0 < max (n77_p9_rg a ε) (n77_p9_rk a ε) →
      Tendsto (fun r : ℝ ↦ 2 * π * r *
          Real.log ‖n77_u1_BB (cexp (2 * π * I * a)) (qOf (n77_p9_ray ε r))‖) (𝓝[>] 0)
        (𝓝 (max (n77_p9_rg a ε) (n77_p9_rk a ε)))) ∧
    (max (n77_p9_rg a ε) (n77_p9_rk a ε) ≤ 0 → ∀ η > 0, ∀ᶠ r in 𝓝[>] 0,
      2 * π * r * Real.log ‖n77_u1_BB (cexp (2 * π * I * a)) (qOf (n77_p9_ray ε r))‖ ≤ η) := by
  have hpi := Real.pi_pos
  have hε0' : 0 < ε := lt_of_lt_of_le (by positivity) hε0
  have hF := n77_p9_cor147.2.2.1 a ε ha0 ha1 hε0' hε1
  obtain ⟨K, hK⟩ := n77_u2_BB_sub_F hε0 hε1 a
  have hG : ∀ᶠ r in 𝓝[>] (0 : ℝ),
      ‖n77_u1_BB (cexp (2 * π * I * a)) (qOf (n77_p9_ray ε r)) -
        n21_F (qOf (n77_p9_ray ε r)) (cexp (2 * π * I * a))‖ ≤ K / Real.sqrt r := by
    filter_upwards [Ioo_mem_nhdsGT (show (0 : ℝ) < 1 by norm_num)] with r hr
    exact hK r hr.1 hr.2.le
  refine ⟨fun hm ↦ ?_, fun hm ↦ ?_⟩
  · rw [max_eq_left hm.le] at hF
    exact n77_u2_lim_transfer hm hF hG
  · rw [max_eq_right hm] at hF
    exact n77_u2_limsup_transfer hF hG

/-- From `F = T(1 + η) + E₁` to `𝓑 = T(1 + η′)` when `|T| ≥ (p/√r)e^{g/(2πr)}`, `g > 0`. -/
lemma n77_u2_BB_absorb {a ε : ℝ} (hε0 : π / 18 ≤ ε) (hε1 : ε < π / 2) {T : ℝ → ℂ} {p g : ℝ}
    (hp : 0 < p) (hg : 0 < g) {C K₁ x₀ : ℝ} (hx₀ : 0 < x₀)
    (hT : ∀ r, 0 < r → r ≤ x₀ → p / Real.sqrt r * Real.exp (g / (2 * π * r)) ≤ ‖T r‖)
    (hF : ∀ r, 0 < r → r ≤ x₀ → ∃ η E : ℂ,
      n21_F (qOf (n77_p9_ray ε r)) (cexp (2 * π * I * a)) = T r * (1 + η) + E ∧
      ‖η‖ ≤ C * r ∧ ‖E‖ ≤ K₁ / Real.sqrt r) :
    ∃ C' x₁ : ℝ, 0 < x₁ ∧ ∀ r, 0 < r → r ≤ x₁ → ∃ η : ℂ,
      n77_u1_BB (cexp (2 * π * I * a)) (qOf (n77_p9_ray ε r)) = T r * (1 + η) ∧
      ‖η‖ ≤ C' * r := by
  obtain ⟨K, hK⟩ := n77_u2_BB_sub_F hε0 hε1 a
  refine ⟨C + (K₁ + K) / p * (2 * π / g), min x₀ 1, lt_min hx₀ one_pos, fun r hr hrx ↦ ?_⟩
  have hr0 := hrx.trans (min_le_left _ _)
  have hr1 := hrx.trans (min_le_right _ _)
  obtain ⟨η, E, hFe, hη, hE⟩ := hF r hr hr0
  set B := n77_u1_BB (cexp (2 * π * I * a)) (qOf (n77_p9_ray ε r))
  set Fv := n21_F (qOf (n77_p9_ray ε r)) (cexp (2 * π * I * a))
  have hB : B = T r * (1 + η) + (E + (B - Fv)) := by rw [← add_assoc, ← hFe]; ring
  have hE' : ‖E + (B - Fv)‖ ≤ (K₁ + K) / Real.sqrt r := by
    rw [add_div]; exact (norm_add_le _ _).trans (add_le_add hE (hK r hr hr1))
  exact n77_u2_absorb hp hg hr (hT r hr hr0) hB hη hE'

/-- `|T_grow| = (p_G/√r)e^{r_g/(2πr)}` on the ray. -/
lemma n77_u2_Tgrow_norm {a ε r : ℝ} (ha0 : 0 < a) (ha1 : a < 1) (hε0 : 0 < ε) (hε1 : ε < π / 2)
    (hr : 0 < r) :
    ‖n77_kk_Tgrow a (n46_W a) (n77_p9_ray ε r)‖ =
      n77_p9_pG (n46_W a) / Real.sqrt r * Real.exp (n77_p9_rg a ε / (2 * π * r)) := by
  rw [n77_p9_Tgrow_norm hε0 hε1 hr (n46_W_ne ha0 ha1), n77_p9_gA_eq]

/-- `T_ker(1 + δ)` and `T_grow(1 + η)` are `O(r^{−1/2})` when their exponent is negative. -/
lemma n77_u2_small_terms {a ε : ℝ} (ha0 : 0 < a) (ha1 : a < 1) (hε0 : 0 < ε) (hε1 : ε < π / 2)
    {r C : ℝ} (hr : 0 < r) (hr1 : r ≤ 1) (hCr : C * r ≤ 1) {δ : ℂ} (hδ : ‖δ‖ ≤ C * r) :
    (n77_p9_rk a ε < 0 → ‖n77_mm_Tker a (n77_p9_ray ε r) * (1 + δ)‖ ≤
      2 * Real.exp (π / 3) * n77_p9_pK a / Real.sqrt r) ∧
    (n77_p9_rg a ε < 0 → ‖n77_kk_Tgrow a (n46_W a) (n77_p9_ray ε r) * (1 + δ)‖ ≤
      2 * n77_p9_pG (n46_W a) / Real.sqrt r) := by
  have hpi := Real.pi_pos
  have h1d : ‖1 + δ‖ ≤ 2 := (norm_add_le _ _).trans (by rw [norm_one]; linarith)
  have hs1 := Real.sin_le_one ε
  have hs0 : 0 ≤ Real.sin ε := Real.sin_nonneg_of_nonneg_of_le_pi hε0.le (by linarith)
  have hsq := Real.sqrt_pos.2 hr
  have hpK := (n77_p9_pK_pos ha0 ha1).le
  have hpG := (n77_p9_pG_pos ha0 ha1).le
  refine ⟨fun hk ↦ ?_, fun hg ↦ ?_⟩
  · rw [norm_mul, n77_p9_Tker_norm ha0 ha1 hε0 hε1 hr]
    have e1 : Real.exp (π * (r * Real.sin ε) / 3) ≤ Real.exp (π / 3) := by
      rw [Real.exp_le_exp]
      have : r * Real.sin ε ≤ 1 := by nlinarith
      nlinarith
    have e2 : Real.exp (n77_p9_rk a ε / (2 * π * r)) ≤ 1 :=
      (Real.exp_le_exp.2 (div_nonpos_of_nonpos_of_nonneg hk.le (by positivity))).trans_eq
        Real.exp_zero
    calc Real.exp (π * (r * Real.sin ε) / 3) * n77_p9_pK a / Real.sqrt r *
          Real.exp (n77_p9_rk a ε / (2 * π * r)) * ‖1 + δ‖
        ≤ Real.exp (π / 3) * n77_p9_pK a / Real.sqrt r * 1 * 2 := by gcongr
      _ = _ := by ring
  · rw [norm_mul, n77_u2_Tgrow_norm ha0 ha1 hε0 hε1 hr]
    have e2 : Real.exp (n77_p9_rg a ε / (2 * π * r)) ≤ 1 :=
      (Real.exp_le_exp.2 (div_nonpos_of_nonpos_of_nonneg hg.le (by positivity))).trans_eq
        Real.exp_zero
    calc n77_p9_pG (n46_W a) / Real.sqrt r * Real.exp (n77_p9_rg a ε / (2 * π * r)) * ‖1 + δ‖
        ≤ n77_p9_pG (n46_W a) / Real.sqrt r * 1 * 2 := by gcongr
      _ = _ := by ring

/-- `R` with `‖R‖ ≤ A` is at most `|A|/√r` for `r ≤ 1`. -/
lemma n77_u2_const_le {A r : ℝ} (hr : 0 < r) (hr1 : r ≤ 1) {R : ℂ} (hR : ‖R‖ ≤ A) :
    ‖R‖ ≤ |A| / Real.sqrt r := by
  have hsq := Real.sqrt_pos.2 hr
  have : Real.sqrt r ≤ 1 := (Real.sqrt_le_sqrt hr1).trans_eq Real.sqrt_one
  rw [le_div_iff₀ hsq]
  calc ‖R‖ * Real.sqrt r ≤ ‖R‖ * 1 := by gcongr
    _ ≤ |A| := by rw [mul_one]; exact hR.trans (le_abs_self A)

/-- **Theorem 325 (1)**, growing case: `r_g > 0` gives `𝓑 = T_grow(1 + O(r))`. -/
theorem n77_u2_T325_grow {a ε : ℝ} (ha0 : 0 < a) (ha1 : a < 1) (hε0 : π / 18 ≤ ε)
    (hε1 : ε < π / 2) (hg : 0 < n77_p9_rg a ε) :
    ∃ C x₀ : ℝ, 0 < x₀ ∧ ∀ r, 0 < r → r ≤ x₀ → ∃ η : ℂ,
      n77_u1_BB (cexp (2 * π * I * a)) (qOf (n77_p9_ray ε r)) =
        n77_kk_Tgrow a (n46_W a) (n77_p9_ray ε r) * (1 + η) ∧ ‖η‖ ≤ C * r := by
  have hpi := Real.pi_pos
  have hε0' : 0 < ε := lt_of_lt_of_le (by positivity) hε0
  have hT : ∀ r, 0 < r → r ≤ 1 → n77_p9_pG (n46_W a) / Real.sqrt r *
      Real.exp (n77_p9_rg a ε / (2 * π * r)) ≤ ‖n77_kk_Tgrow a (n46_W a) (n77_p9_ray ε r)‖ :=
    fun r hr _ ↦ (n77_u2_Tgrow_norm ha0 ha1 hε0' hε1 hr).ge
  rcases le_or_gt a (16 / 100) with h16 | h16
  · -- Corollary 147 (1): `F = T_grow(1 + η) + T_ker(1 + δ) + R`
    obtain ⟨C, A, B, x₀, hx₀, H⟩ := n77_p9_cor147_1 (a0 := a) (ε0 := ε) (εm := ε) ha0 hε0'
      le_rfl hε1
    have hk : n77_p9_rk a ε < 0 := by
      have := (n77_p9_thm313_3.choose_spec).2.2.2.2.2.2.1 a ε ha0 ha1 hε0' hε1
      by_contra h; exact this ⟨hg.le, not_lt.1 h⟩
    set x₁ := min (min x₀ 1) (1 / (|C| + 1)) with hx₁
    have hx1 : 0 < x₁ := lt_min (lt_min hx₀ one_pos) (by positivity)
    refine n77_u2_BB_absorb hε0 hε1 (n77_p9_pG_pos ha0 ha1) hg hx1
      (fun r hr hrx ↦ hT r hr (hrx.trans ((min_le_left _ _).trans (min_le_right _ _))))
      (C := C) (K₁ := 2 * Real.exp (π / 3) * n77_p9_pK a + |A|) fun r hr hrx ↦ ?_
    have hr0 : r ≤ x₀ := hrx.trans ((min_le_left _ _).trans (min_le_left _ _))
    have hr1 : r ≤ 1 := hrx.trans ((min_le_left _ _).trans (min_le_right _ _))
    have hrC : r ≤ 1 / (|C| + 1) := hrx.trans (min_le_right _ _)
    obtain ⟨hx0, hn, harg, -, -⟩ := n77_p9_ray_facts hε0' hε1 hr
    obtain ⟨η, δ, R, hFe, hη, hδ, hR⟩ := H a ⟨le_rfl, h16⟩ (n77_p9_ray ε r) hx0 harg.ge
      harg.le (by rw [hn]; exact hr0) 0
    rw [hn] at hη hδ
    simp only [Finset.range_zero, Finset.sum_empty, add_zero, pow_zero, mul_one,
      Nat.factorial_zero, Nat.cast_one] at hFe hR
    have hCr : C * r ≤ 1 := by
      have : C * r ≤ |C| * r := mul_le_mul_of_nonneg_right (le_abs_self C) hr.le
      have h2 : |C| * r ≤ |C| * (1 / (|C| + 1)) :=
        mul_le_mul_of_nonneg_left hrC (abs_nonneg C)
      have h3 : |C| * (1 / (|C| + 1)) ≤ 1 := by
        rw [mul_one_div, div_le_one (by positivity)]; linarith
      linarith
    refine ⟨η, n77_mm_Tker a (n77_p9_ray ε r) * (1 + δ) + R, by rw [hFe]; ring, hη, ?_⟩
    rw [add_div]
    exact (norm_add_le _ _).trans (add_le_add
      ((n77_u2_small_terms ha0 ha1 hε0' hε1 hr hr1 hCr hδ).1 hk) (n77_u2_const_le hr hr1 hR))
  · -- Corollary 147 (2) with `a₁ = 0.16`: `F = T_grow(1 + η) + R`
    obtain ⟨ac, -, hac, -, -, H2⟩ := n77_p9_cor147.2.1
    obtain ⟨C, A, B, x₀, hx₀, H⟩ := H2 (16 / 100) ε ε (by linarith) (by norm_num) hε0' le_rfl
      hε1
    have hW : n77_p9_W0 a = n46_W a := by unfold n77_p9_W0; simp [ha1]
    set x₁ := min x₀ 1 with hx₁
    have hx1 : 0 < x₁ := lt_min hx₀ one_pos
    refine n77_u2_BB_absorb hε0 hε1 (n77_p9_pG_pos ha0 ha1) hg hx1
      (fun r hr hrx ↦ hT r hr (hrx.trans (min_le_right _ _)))
      (C := C) (K₁ := |A|) fun r hr hrx ↦ ?_
    have hr0 : r ≤ x₀ := hrx.trans (min_le_left _ _)
    have hr1 : r ≤ 1 := hrx.trans (min_le_right _ _)
    obtain ⟨hx0, hn, harg, -, -⟩ := n77_p9_ray_facts hε0' hε1 hr
    obtain ⟨η, R, hFe, hη, hR⟩ := H a ⟨h16.le, ha1.le⟩ (n77_p9_ray ε r) hx0 harg.ge
      harg.le (by rw [hn]; exact hr0) 0
    rw [hn] at hη
    rw [hW] at hFe
    simp only [Finset.range_zero, Finset.sum_empty, add_zero, pow_zero, mul_one,
      Nat.factorial_zero, Nat.cast_one] at hFe hR
    exact ⟨η, R, hFe, hη, n77_u2_const_le hr hr1 hR⟩

/-- **Theorem 325 (1)**, kernel case: `r_k > 0` gives `𝓑 = T_ker(1 + O(r))`. -/
theorem n77_u2_T325_ker {a ε : ℝ} (ha0 : 0 < a) (ha1 : a < 1) (hε0 : π / 18 ≤ ε)
    (hε1 : ε < π / 2) (hk : 0 < n77_p9_rk a ε) :
    ∃ C x₀ : ℝ, 0 < x₀ ∧ ∀ r, 0 < r → r ≤ x₀ → ∃ η : ℂ,
      n77_u1_BB (cexp (2 * π * I * a)) (qOf (n77_p9_ray ε r)) =
        n77_mm_Tker a (n77_p9_ray ε r) * (1 + η) ∧ ‖η‖ ≤ C * r := by
  have hpi := Real.pi_pos
  have hε0' : 0 < ε := lt_of_lt_of_le (by positivity) hε0
  have hc : 0 < Real.cos ε := Real.cos_pos_of_mem_Ioo ⟨by linarith, hε1⟩
  have hs : 0 < Real.sin ε := Real.sin_pos_of_pos_of_lt_pi hε0' (by linarith)
  -- `r_k > 0` forces `R_k(a) > 0`, hence `a < a_c < 0.11`
  have h16 : a ≤ 16 / 100 := by
    obtain ⟨ac, hac0, hac, hRk, -, -⟩ := n77_p9_cor147.2.1
    have hV := n53_vv_Vol_pos ha0 ha1
    have hR : 0 < n77_p9_Rk a := by
      unfold n77_p9_rk at hk
      by_contra h
      nlinarith [mul_pos hc hV, mul_nonpos_of_nonneg_of_nonpos hs.le (not_lt.1 h)]
    by_contra h
    have := n77_p9_Rk_strictAntiOn ⟨hac0, by linarith⟩ ⟨ha0, ha1⟩ (show ac < a by linarith)
    linarith
  have hg : n77_p9_rg a ε < 0 := by
    have := (n77_p9_thm313_3.choose_spec).2.2.2.2.2.2.1 a ε ha0 ha1 hε0' hε1
    by_contra h; exact this ⟨not_lt.1 h, hk.le⟩
  obtain ⟨C, A, B, x₀, hx₀, H⟩ := n77_p9_cor147_1 (a0 := a) (ε0 := ε) (εm := ε) ha0 hε0'
    le_rfl hε1
  set x₁ := min (min x₀ 1) (1 / (|C| + 1)) with hx₁
  have hx1 : 0 < x₁ := lt_min (lt_min hx₀ one_pos) (by positivity)
  have hT : ∀ r, 0 < r → r ≤ x₁ → n77_p9_pK a / Real.sqrt r *
      Real.exp (n77_p9_rk a ε / (2 * π * r)) ≤ ‖n77_mm_Tker a (n77_p9_ray ε r)‖ := by
    intro r hr _
    rw [n77_p9_Tker_norm ha0 ha1 hε0' hε1 hr]
    have : 1 ≤ Real.exp (π * (r * Real.sin ε) / 3) := Real.one_le_exp (by positivity)
    have h2 := (n77_p9_pK_pos ha0 ha1).le
    calc n77_p9_pK a / Real.sqrt r * Real.exp (n77_p9_rk a ε / (2 * π * r))
        = 1 * n77_p9_pK a / Real.sqrt r * Real.exp (n77_p9_rk a ε / (2 * π * r)) := by ring
      _ ≤ _ := by gcongr
  refine n77_u2_BB_absorb hε0 hε1 (n77_p9_pK_pos ha0 ha1) hk hx1 hT
    (C := C) (K₁ := 2 * n77_p9_pG (n46_W a) + |A|) fun r hr hrx ↦ ?_
  have hr0 : r ≤ x₀ := hrx.trans ((min_le_left _ _).trans (min_le_left _ _))
  have hr1 : r ≤ 1 := hrx.trans ((min_le_left _ _).trans (min_le_right _ _))
  have hrC : r ≤ 1 / (|C| + 1) := hrx.trans (min_le_right _ _)
  obtain ⟨hx0, hn, harg, -, -⟩ := n77_p9_ray_facts hε0' hε1 hr
  obtain ⟨η, δ, R, hFe, hη, hδ, hR⟩ := H a ⟨le_rfl, h16⟩ (n77_p9_ray ε r) hx0 harg.ge
    harg.le (by rw [hn]; exact hr0) 0
  rw [hn] at hη hδ
  simp only [Finset.range_zero, Finset.sum_empty, add_zero, pow_zero, mul_one,
    Nat.factorial_zero, Nat.cast_one] at hFe hR
  have hCr : C * r ≤ 1 := by
    have : C * r ≤ |C| * r := mul_le_mul_of_nonneg_right (le_abs_self C) hr.le
    have h2 : |C| * r ≤ |C| * (1 / (|C| + 1)) := mul_le_mul_of_nonneg_left hrC (abs_nonneg C)
    have h3 : |C| * (1 / (|C| + 1)) ≤ 1 := by
      rw [mul_one_div, div_le_one (by positivity)]; linarith
    linarith
  refine ⟨δ, n77_kk_Tgrow a (n46_W a) (n77_p9_ray ε r) * (1 + η) + R, by rw [hFe]; ring, hδ, ?_⟩
  rw [add_div]
  exact (norm_add_le _ _).trans (add_le_add
    ((n77_u2_small_terms ha0 ha1 hε0' hε1 hr hr1 hCr hη).2 hg) (n77_u2_const_le hr hr1 hR))

lemma n77_u2_P_conj (q : ℂ) (n : ℤ) : n77_u1_P (conj q) n = conj (n77_u1_P q n) := by
  cases n with
  | ofNat n =>
    simp only [n77_u1_P, n77_u1_negpoch, map_prod, map_add, map_one, map_pow]
  | negSucc m =>
    simp only [n77_u1_P, map_inv₀, map_prod, map_add, map_one, map_zpow₀]

/-- `𝓑(z̄; q̄) = conj 𝓑(z; q)`. -/
lemma n77_u2_BB_conj (z q : ℂ) : n77_u1_BB (conj z) (conj q) = conj (n77_u1_BB z q) := by
  unfold n77_u1_BB n77_u1_Bt
  rw [Complex.conj_tsum]
  congr 1
  funext n
  rw [map_mul, map_mul, map_zpow₀, map_zpow₀, n77_u2_P_conj]

/-- On the conjugate ray `arg x = 180° − ε`: `𝓑(e^{2πia}; q) = conj 𝓑(e^{2πi(1−a)}; q̄)`. -/
lemma n77_u2_BB_conj_ray (a ε r : ℝ) :
    n77_u1_BB (cexp (2 * π * I * a)) (qOf (n77_p9_ray (π - ε) r)) =
      conj (n77_u1_BB (cexp (2 * π * I * ((1 - a : ℝ) : ℂ))) (qOf (n77_p9_ray ε r))) := by
  have hz : cexp (2 * π * I * a) = conj (cexp (2 * π * I * ((1 - a : ℝ) : ℂ))) := by
    rw [← Complex.exp_conj]
    have : conj (2 * π * I * ((1 - a : ℝ) : ℂ)) = 2 * π * I * a - 2 * π * I := by
      rw [map_mul, map_mul, map_mul, Complex.conj_ofReal, Complex.conj_ofReal, Complex.conj_I,
        map_ofNat]; push_cast; ring
    rw [this, Complex.exp_sub, Complex.exp_two_pi_mul_I, div_one]
  rw [hz, show n77_p9_ray (π - ε) r = (r : ℂ) * cexp (((π - ε : ℝ) : ℂ) * I) from rfl,
    n77_u2_qOf_conj, n77_u2_BB_conj]
  rfl

/-- The three statements of Theorem 325 (1) on the ray `arg x = ε`. -/
theorem n77_u2_T325_ray {a ε : ℝ} (ha0 : 0 < a) (ha1 : a < 1) (hε0 : π / 18 ≤ ε)
    (hε1 : ε < π / 2) :
    (0 < n77_p9_rg a ε →
      (∃ C x₀ : ℝ, 0 < x₀ ∧ ∀ r, 0 < r → r ≤ x₀ → ∃ η : ℂ,
        n77_u1_BB (cexp (2 * π * I * a)) (qOf (n77_p9_ray ε r)) =
          n77_kk_Tgrow a (n46_W a) (n77_p9_ray ε r) * (1 + η) ∧ ‖η‖ ≤ C * r) ∧
      Tendsto (fun r : ℝ ↦ 2 * π * r *
          Real.log ‖n77_u1_BB (cexp (2 * π * I * a)) (qOf (n77_p9_ray ε r))‖) (𝓝[>] 0)
        (𝓝 (n77_p9_rg a ε))) ∧
    (0 < n77_p9_rk a ε →
      (∃ C x₀ : ℝ, 0 < x₀ ∧ ∀ r, 0 < r → r ≤ x₀ → ∃ η : ℂ,
        n77_u1_BB (cexp (2 * π * I * a)) (qOf (n77_p9_ray ε r)) =
          n77_mm_Tker a (n77_p9_ray ε r) * (1 + η) ∧ ‖η‖ ≤ C * r) ∧
      Tendsto (fun r : ℝ ↦ 2 * π * r *
          Real.log ‖n77_u1_BB (cexp (2 * π * I * a)) (qOf (n77_p9_ray ε r))‖) (𝓝[>] 0)
        (𝓝 (n77_p9_rk a ε))) ∧
    (max (n77_p9_rg a ε) (n77_p9_rk a ε) ≤ 0 → ∀ η > 0, ∀ᶠ r in 𝓝[>] 0,
      2 * π * r * Real.log ‖n77_u1_BB (cexp (2 * π * I * a)) (qOf (n77_p9_ray ε r))‖ ≤ η) := by
  have hpi := Real.pi_pos
  have hε0' : 0 < ε := lt_of_lt_of_le (by positivity) hε0
  have hdis := (n77_p9_thm313_3.choose_spec).2.2.2.2.2.2.1 a ε ha0 ha1 hε0' hε1
  obtain ⟨hL1, hL2⟩ := n77_u2_T325_lim ha0 ha1 hε0 hε1
  refine ⟨fun hg ↦ ⟨n77_u2_T325_grow ha0 ha1 hε0 hε1 hg, ?_⟩,
    fun hk ↦ ⟨n77_u2_T325_ker ha0 ha1 hε0 hε1 hk, ?_⟩, hL2⟩
  · have hk : n77_p9_rk a ε < n77_p9_rg a ε := by
      by_contra h; exact hdis ⟨hg.le, by linarith [not_lt.1 h]⟩
    have := hL1 (lt_max_of_lt_left hg)
    rwa [max_eq_left hk.le] at this
  · have hg : n77_p9_rg a ε < n77_p9_rk a ε := by
      by_contra h; exact hdis ⟨by linarith [not_lt.1 h], hk.le⟩
    have := hL1 (lt_max_of_lt_right hk)
    rwa [max_eq_right hg.le] at this

/-- **v282 Theorem 325 (1).** For `a ∈ (0, 1)` and `10° ≤ ε < 90°`, along `x = re^{iε}`:
if `r_g > 0` then `𝓑(e^{2πia}; e^{2πix}) = T_grow(1 + O(r))` and `2πr log|𝓑| → r_g`; if
`r_k > 0` then `𝓑 = T_ker(1 + O(r))` and `2πr log|𝓑| → r_k`; if `max(r_g, r_k) ≤ 0` then
`limsup 2πr log|𝓑| ≤ 0`. On the ray `arg x = 180° − ε` the same holds with `a` replaced by
`1 − a` (and `T` by its complex conjugate).

Scope: `𝓑 = n77_u1_BB`, `T_grow = n77_kk_Tgrow a (n46_W a)`, `T_ker = n77_mm_Tker a`,
`r_g = n77_p9_rg`, `r_k = n77_p9_rk`, the ray `x = n77_p9_ray ε r`, `r = |x| → 0⁺`; the
`limsup` is stated as `∀ η > 0`, eventually `2πr log|𝓑| ≤ η`.
[formalises: v282 Theorem 325 (1)] -/
theorem n77_u2_theorem325_1 {a ε : ℝ} (ha0 : 0 < a) (ha1 : a < 1) (hε0 : π / 18 ≤ ε)
    (hε1 : ε < π / 2) :
    (0 < n77_p9_rg a ε →
      (∃ C x₀ : ℝ, 0 < x₀ ∧ ∀ r, 0 < r → r ≤ x₀ → ∃ η : ℂ,
        n77_u1_BB (cexp (2 * π * I * a)) (qOf (n77_p9_ray ε r)) =
          n77_kk_Tgrow a (n46_W a) (n77_p9_ray ε r) * (1 + η) ∧ ‖η‖ ≤ C * r) ∧
      Tendsto (fun r : ℝ ↦ 2 * π * r *
          Real.log ‖n77_u1_BB (cexp (2 * π * I * a)) (qOf (n77_p9_ray ε r))‖) (𝓝[>] 0)
        (𝓝 (n77_p9_rg a ε))) ∧
    (0 < n77_p9_rk a ε →
      (∃ C x₀ : ℝ, 0 < x₀ ∧ ∀ r, 0 < r → r ≤ x₀ → ∃ η : ℂ,
        n77_u1_BB (cexp (2 * π * I * a)) (qOf (n77_p9_ray ε r)) =
          n77_mm_Tker a (n77_p9_ray ε r) * (1 + η) ∧ ‖η‖ ≤ C * r) ∧
      Tendsto (fun r : ℝ ↦ 2 * π * r *
          Real.log ‖n77_u1_BB (cexp (2 * π * I * a)) (qOf (n77_p9_ray ε r))‖) (𝓝[>] 0)
        (𝓝 (n77_p9_rk a ε))) ∧
    (max (n77_p9_rg a ε) (n77_p9_rk a ε) ≤ 0 → ∀ η > 0, ∀ᶠ r in 𝓝[>] 0,
      2 * π * r * Real.log ‖n77_u1_BB (cexp (2 * π * I * a)) (qOf (n77_p9_ray ε r))‖ ≤ η) ∧
    (0 < n77_p9_rg (1 - a) ε →
      (∃ C x₀ : ℝ, 0 < x₀ ∧ ∀ r, 0 < r → r ≤ x₀ → ∃ η : ℂ,
        n77_u1_BB (cexp (2 * π * I * a)) (qOf (n77_p9_ray (π - ε) r)) =
          conj (n77_kk_Tgrow (1 - a) (n46_W (1 - a)) (n77_p9_ray ε r)) * (1 + η) ∧
          ‖η‖ ≤ C * r) ∧
      Tendsto (fun r : ℝ ↦ 2 * π * r *
          Real.log ‖n77_u1_BB (cexp (2 * π * I * a)) (qOf (n77_p9_ray (π - ε) r))‖) (𝓝[>] 0)
        (𝓝 (n77_p9_rg (1 - a) ε))) ∧
    (0 < n77_p9_rk (1 - a) ε →
      (∃ C x₀ : ℝ, 0 < x₀ ∧ ∀ r, 0 < r → r ≤ x₀ → ∃ η : ℂ,
        n77_u1_BB (cexp (2 * π * I * a)) (qOf (n77_p9_ray (π - ε) r)) =
          conj (n77_mm_Tker (1 - a) (n77_p9_ray ε r)) * (1 + η) ∧ ‖η‖ ≤ C * r) ∧
      Tendsto (fun r : ℝ ↦ 2 * π * r *
          Real.log ‖n77_u1_BB (cexp (2 * π * I * a)) (qOf (n77_p9_ray (π - ε) r))‖) (𝓝[>] 0)
        (𝓝 (n77_p9_rk (1 - a) ε))) ∧
    (max (n77_p9_rg (1 - a) ε) (n77_p9_rk (1 - a) ε) ≤ 0 → ∀ η > 0, ∀ᶠ r in 𝓝[>] 0,
      2 * π * r *
        Real.log ‖n77_u1_BB (cexp (2 * π * I * a)) (qOf (n77_p9_ray (π - ε) r))‖ ≤ η) := by
  obtain ⟨A1, A2, A3⟩ := n77_u2_T325_ray ha0 ha1 hε0 hε1
  obtain ⟨B1, B2, B3⟩ := n77_u2_T325_ray (a := 1 - a) (by linarith) (by linarith) hε0 hε1
  have hn : ∀ r : ℝ, ‖n77_u1_BB (cexp (2 * π * I * a)) (qOf (n77_p9_ray (π - ε) r))‖ =
      ‖n77_u1_BB (cexp (2 * π * I * ((1 - a : ℝ) : ℂ))) (qOf (n77_p9_ray ε r))‖ := fun r ↦ by
    rw [n77_u2_BB_conj_ray, Complex.norm_conj]
  have hconj : ∀ {T : ℝ → ℂ}, (∃ C x₀ : ℝ, 0 < x₀ ∧ ∀ r, 0 < r → r ≤ x₀ → ∃ η : ℂ,
      n77_u1_BB (cexp (2 * π * I * ((1 - a : ℝ) : ℂ))) (qOf (n77_p9_ray ε r)) =
        T r * (1 + η) ∧ ‖η‖ ≤ C * r) →
      ∃ C x₀ : ℝ, 0 < x₀ ∧ ∀ r, 0 < r → r ≤ x₀ → ∃ η : ℂ,
        n77_u1_BB (cexp (2 * π * I * a)) (qOf (n77_p9_ray (π - ε) r)) =
          conj (T r) * (1 + η) ∧ ‖η‖ ≤ C * r := by
    rintro T ⟨C, x₀, hx₀, H⟩
    refine ⟨C, x₀, hx₀, fun r hr hrx ↦ ?_⟩
    obtain ⟨η, hη, hηC⟩ := H r hr hrx
    refine ⟨conj η, ?_, by rwa [Complex.norm_conj]⟩
    rw [n77_u2_BB_conj_ray, hη, map_mul, map_add, map_one]
  refine ⟨A1, A2, A3, fun hg ↦ ⟨hconj (B1 hg).1, ?_⟩, fun hk ↦ ⟨hconj (B2 hk).1, ?_⟩,
    fun hm ↦ ?_⟩
  · simp_rw [hn]; exact (B1 hg).2
  · simp_rw [hn]; exact (B2 hk).2
  · simp_rw [hn]; exact B3 hm

end MockTheta.N77
