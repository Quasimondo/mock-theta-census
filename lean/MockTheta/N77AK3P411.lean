module

public import MockTheta.N77AK3P410
public import QSeries.Analytic.AsymptoticPolyUnique
import Mathlib.Tactic

/-!
# v289 Lemma P411 (1): the expansion of `H_{W₂}` at infinity

* `n77_ak3_sig_real`: `σ(e^{−t}) = σ̂_J(t) + O(t^J)` for real `t ↓ 0` (Andrews' series, the tail
  bounded by `(e^{−t}; e^{−t})_{J+1} ≤ ((J+1)t)^{J+1}`), hence
  `e^{−t/24}σ(e^{−t}) = f̂_J(t) + O(t^J)` (`n77_ak3_fsig_real`);
* `n77_ak3_Phi1_inv`: `Φ₁(z) = z⁻¹Φ₁(1/z)` on `ℂ ∖ (−∞, 0]` for the period function of
  `N77AK2Maass`, so `H_{W₂}(z) = −Φ₁(1/(√2z))` (`n77_ak3_HW_eq`) and the expansion of `Φ₁` at `0`
  (`maass_period_expansion`) is an expansion of `H_{W₂}` at `∞` on `|arg z| ≤ π − δ`;
* `n77_ak3_res_eq`: on the imaginary axis the Fricke law gives
  `H_{W₂}(πi/t) = e^{−t/24}σ(e^{−t}) + O(e^{−c/t})`, so by uniqueness of asymptotic expansions
  the coefficients are `R_j = −f̂_j(√2πi)^j`;
* `n77_ak3_P411_one`: `H_{W₂}(z) = f̂_N(πi/z) + O(|z|^{−N})` on `|arg z| ≤ π − δ`, `|z| ≥ 1/2`;
* `n77_ak3_H_est`: with Lemma P410 (3), `|f(−1/(2x)) + √2x·conj f(x) − f̂_J(πi/x)| ≤ C_J/x^J`
  for rational `x ≥ 1/2`.
-/

@[expose] public section

open Complex Set Filter Topology Finset QSeries.Analytic
open scoped Real Nat QTheory

noncomputable section

namespace MockTheta.N77

open MockTheta.N6

/-! ### `σ(e^{−t})` for real `t ↓ 0` -/

lemma n77_ak3_one_sub_exp_le (x : ℝ) : 1 - Real.exp (-x) ≤ x := by
  linarith [Real.add_one_le_exp (-x)]

/-- **`σ(e^{−t}) = σ̂_J(t) + O(t^J)`** for `0 < t ≤ 1`. -/
theorem n77_ak3_sig_real (J : ℕ) : ∃ C : ℝ, ∀ t : ℝ, 0 < t → t ≤ 1 →
    ‖n6_sigA (Real.exp (-t)) - n77_n9_sigHat J t‖ ≤ C * t ^ J := by
  obtain ⟨C1, hC1, h1⟩ := n77_n9_entire_rem (n77_ae1_G_diff (J + 1)) J one_pos
  set A : ℝ := ((J + 1 : ℕ) : ℝ) ^ (J + 1)
  have hA : 0 ≤ A := by positivity
  refine ⟨C1 + 3 * A, fun t ht ht1 ↦ ?_⟩
  set r := Real.exp (-t)
  set Q : ℂ := (r : ℂ)
  set P : ℕ → ℝ := fun n ↦ ∏ l ∈ range n, (1 - Real.exp (-((l + 1) * t)))
  have hQl : ∀ l : ℕ, Q * Q ^ l = ((Real.exp (-((l + 1) * t)) : ℝ) : ℂ) := fun l ↦ by
    rw [← pow_succ', ← Complex.ofReal_pow, ← Real.exp_nat_mul]; congr 2; push_cast; ring
  have hpoch : ∀ n, (Q; Q)_n = (P n : ℂ) := fun n ↦ by
    unfold qPochhammer
    simp only [P]
    rw [Complex.ofReal_prod]
    exact prod_congr rfl fun l _ ↦ by rw [hQl]; push_cast; ring
  have hfac0 : ∀ l : ℕ, 0 ≤ 1 - Real.exp (-((l + 1) * t)) := fun l ↦ by
    have : Real.exp (-((l + 1) * t)) ≤ 1 := Real.exp_le_one_iff.2 (by nlinarith)
    linarith
  have hfac1 : ∀ l : ℕ, 1 - Real.exp (-((l + 1) * t)) ≤ 1 := fun l ↦ by
    linarith [Real.exp_pos (-((l + 1) * t))]
  have hP0 : ∀ n, 0 ≤ P n := fun n ↦ prod_nonneg fun l _ ↦ hfac0 l
  have hP1 : ∀ n, P n ≤ 1 := fun n ↦ prod_le_one₀ (fun l _ ↦ hfac0 l) fun l _ ↦ hfac1 l
  have hPJ : ∀ n, J + 1 ≤ n → P n ≤ A * t ^ (J + 1) := by
    intro n hn
    have e : P n = P (J + 1) * ∏ l ∈ Ico (J + 1) n, (1 - Real.exp (-((l + 1) * t))) :=
      (prod_range_mul_prod_Ico _ hn).symm
    have h2 : ∏ l ∈ Ico (J + 1) n, (1 - Real.exp (-((l + 1) * t))) ≤ 1 :=
      prod_le_one₀ (fun l _ ↦ hfac0 l) fun l _ ↦ hfac1 l
    have h3 : P (J + 1) ≤ ∏ _l ∈ range (J + 1), (((J + 1 : ℕ) : ℝ) * t) := by
      refine prod_le_prod₀ (fun l _ ↦ hfac0 l) fun l hl ↦ ?_
      refine (n77_ak3_one_sub_exp_le _).trans ?_
      have : (l : ℝ) + 1 ≤ ((J + 1 : ℕ) : ℝ) := by
        have := mem_range.1 hl; push_cast; exact_mod_cast this
      nlinarith
    rw [prod_const, card_range, mul_pow] at h3
    rw [e]
    calc P (J + 1) * _ ≤ P (J + 1) * 1 := by gcongr; exact prod_nonneg fun l _ ↦ hfac0 l
      _ ≤ A * t ^ (J + 1) := by rw [mul_one]; exact h3
  have hr0 : 0 < r := Real.exp_pos _
  have hr1 : r < 1 := Real.exp_lt_one_iff.2 (by linarith)
  have hrt : r * (1 + t) ≤ 1 := by
    have := Real.add_one_le_exp t
    have e : r * Real.exp t = 1 := by rw [← Real.exp_add]; simp [r]
    nlinarith
  have h1r : t / 2 ≤ 1 - r := by nlinarith
  -- the series
  set b : ℕ → ℂ := fun n ↦ (-1) ^ n * Q ^ (n + 1) * (Q; Q)_n
  have hQn : ‖Q‖ = r := by simp only [Q, Complex.norm_real, Real.norm_of_nonneg hr0.le]
  have hb : ∀ n, ‖b n‖ = r ^ (n + 1) * P n := fun n ↦ by
    simp only [b, norm_mul, norm_pow, norm_neg, norm_one, one_pow, one_mul, hpoch, hQn,
      Complex.norm_real, Real.norm_of_nonneg (hP0 n)]
  have hbs : Summable b := by
    refine Summable.of_norm_bounded ((summable_geometric_of_lt_one hr0.le hr1).mul_left r)
      fun n ↦ ?_
    rw [hb]
    calc r ^ (n + 1) * P n ≤ r ^ (n + 1) * 1 := by gcongr; exact hP1 n
      _ = r * r ^ n := by ring
  have hsplit : n6_sigA Q = (1 + ∑ n ∈ range (J + 1), b n) + ∑' n, b (n + (J + 1)) := by
    rw [n6_sigA]
    change 1 + ∑' n, b n = _
    rw [← hbs.sum_add_tsum_nat_add (J + 1)]; ring
  have hg : ∀ m, n77_n9_g m (t : ℂ) = (Q; Q)_m := fun m ↦ by
    unfold n77_n9_g qPochhammer
    refine prod_congr rfl fun l _ ↦ ?_
    rw [hQl]; push_cast; ring_nf
  have hM : 1 + ∑ n ∈ range (J + 1), b n =
      n77_ae1_G (J + 1) t + (-1) ^ (J + 1) * (Q; Q)_(J + 1) := by
    have := n77_ae1_sigM_tele Q (J + 1)
    rw [n6_sigM] at this
    rw [n77_ae1_G]
    simp_rw [hg]
    rw [← this]
  have hT : n77_n9_sigHat J t = n77_n9_T (n77_ae1_G (J + 1)) J t := by
    unfold n77_n9_sigHat n77_n9_T
    exact sum_congr rfl fun j hj ↦ by rw [n77_ae1_G_coeff (by simp at hj; omega)]
  have htail : ‖∑' n, b (n + (J + 1))‖ ≤ (1 - r)⁻¹ * (A * t ^ (J + 1)) := by
    have hgeo := (hasSum_geometric_of_lt_one hr0.le hr1).mul_right (A * t ^ (J + 1))
    refine tsum_of_norm_bounded (hgeo.congr_fun fun n ↦ rfl) fun n ↦ ?_
    rw [hb]
    calc r ^ (n + (J + 1) + 1) * P (n + (J + 1)) ≤ r ^ n * (A * t ^ (J + 1)) := by
          exact mul_le_mul (pow_le_pow_of_le_one hr0.le hr1.le (show n ≤ n + (J + 1) + 1 by omega))
            (hPJ _ (by omega)) (hP0 _) (by positivity)
      _ = _ := by ring
  have htail2 : (1 - r)⁻¹ * (A * t ^ (J + 1)) ≤ 2 * A * t ^ J := by
    rw [inv_mul_eq_div, div_le_iff₀ (by linarith), pow_succ]
    have : 0 ≤ A * t ^ J := by positivity
    nlinarith
  have hrem := h1 (t : ℂ) (by rw [Complex.norm_real, Real.norm_of_nonneg ht.le]; exact ht1)
  rw [Complex.norm_real, Real.norm_of_nonneg ht.le] at hrem
  have hlast : ‖(-1 : ℂ) ^ (J + 1) * (Q; Q)_(J + 1)‖ ≤ A * t ^ J := by
    rw [norm_mul, norm_pow, norm_neg, norm_one, one_pow, one_mul, hpoch, Complex.norm_real,
      Real.norm_of_nonneg (hP0 _)]
    refine (hPJ _ le_rfl).trans ?_
    rw [pow_succ]
    have : 0 ≤ A * t ^ J := by positivity
    nlinarith
  rw [hsplit, hM, hT]
  calc ‖n77_ae1_G (J + 1) t + (-1) ^ (J + 1) * (Q; Q)_(J + 1) + ∑' n, b (n + (J + 1)) -
        n77_n9_T (n77_ae1_G (J + 1)) J t‖
      = ‖(n77_ae1_G (J + 1) t - n77_n9_T (n77_ae1_G (J + 1)) J t) +
          (-1) ^ (J + 1) * (Q; Q)_(J + 1) + ∑' n, b (n + (J + 1))‖ := by ring_nf
    _ ≤ C1 * t ^ J + A * t ^ J + 2 * A * t ^ J :=
        (norm_add_le _ _).trans (add_le_add ((norm_add_le _ _).trans (add_le_add hrem hlast))
          (htail.trans htail2))
    _ = (C1 + 3 * A) * t ^ J := by ring

/-- **`e^{−t/24}σ(e^{−t}) = f̂_J(t) + O(t^J)`** for `0 < t ≤ 1`. -/
theorem n77_ak3_fsig_real (J : ℕ) : ∃ C : ℝ, ∀ t : ℝ, 0 < t → t ≤ 1 →
    ‖cexp (-(t : ℂ) / 24) * n6_sigA (Real.exp (-t)) - n77_ae1_fHat J t‖ ≤ C * t ^ J := by
  obtain ⟨C1, h1⟩ := n77_ak3_sig_real J
  obtain ⟨C2, -, h2⟩ := n77_ae1_fHat_sigHat J (r := 1) one_pos
  refine ⟨C1 + C2, fun t ht ht1 ↦ ?_⟩
  have hn : ‖(t : ℂ)‖ = t := by rw [Complex.norm_real, Real.norm_of_nonneg ht.le]
  have he : ‖cexp (-(t : ℂ) / 24)‖ ≤ 1 := by
    rw [Complex.norm_exp]; exact Real.exp_le_one_iff.2 (by simp; linarith)
  have e1 : cexp (-(t : ℂ) / 24) * cexp ((t : ℂ) / 24) = 1 := by
    rw [← Complex.exp_add]; ring_nf; exact Complex.exp_zero
  have e : cexp (-(t : ℂ) / 24) * n6_sigA (Real.exp (-t)) - n77_ae1_fHat J t =
      cexp (-(t : ℂ) / 24) * (n6_sigA (Real.exp (-t)) - n77_n9_sigHat J t) -
        cexp (-(t : ℂ) / 24) * (cexp ((t : ℂ) / 24) * n77_ae1_fHat J t - n77_n9_sigHat J t) := by
    linear_combination (n77_ae1_fHat J t) * e1
  rw [e]
  have b1 := h1 t ht ht1
  have b2 := h2 t (by rw [hn]; exact ht1)
  rw [hn] at b2
  calc _ ≤ ‖cexp (-(t : ℂ) / 24) * (n6_sigA (Real.exp (-t)) - n77_n9_sigHat J t)‖ +
        ‖cexp (-(t : ℂ) / 24) * (cexp ((t : ℂ) / 24) * n77_ae1_fHat J t -
          n77_n9_sigHat J t)‖ := norm_sub_le _ _
    _ ≤ 1 * (C1 * t ^ J) + 1 * (C2 * t ^ J) := by
        rw [norm_mul, norm_mul]
        gcongr
    _ = _ := by ring

/-! ### The inversion `Φ₁(z) = z⁻¹Φ₁(1/z)` -/

lemma n77_ak3_Phi1_off (h : n77_ak2_Cohen) {z : ℂ} (hz : z.im ≠ 0) :
    n77_ak2_Phi h 1 z = z⁻¹ * n77_ak2_Phi h 1 (1 / z) := by
  have hz0 : z ≠ 0 := fun h0 ↦ hz (by simp [h0])
  have hz' : (1 / z).im ≠ 0 := by
    rw [one_div, Complex.inv_im]
    exact div_ne_zero (neg_ne_zero.2 hz) (Complex.normSq_pos.2 hz0).ne'
  have r1 := n77_ak3_G_rel h 1 hz
  have r2 := n77_ak3_G_rel h 1 hz'
  simp only [n77_ak2_W, Fin.sum_univ_two, Fin.isValue, Matrix.of_apply, Matrix.cons_val',
    Matrix.cons_val_one, Matrix.cons_val_zero, Matrix.empty_val', Matrix.cons_val_fin_one,
    zero_mul, one_mul, add_zero, zero_add, Matrix.head_cons] at r1 r2
  have g1 : n77_ak3_G 1 (1 / z) = -n77_ak3_G 0 (-1 / z) := by
    simp only [n77_ak3_G, Fin.isValue, one_ne_zero, if_false, if_true]
    congr 2; ring
  have g2 : n77_ak3_G 0 (-1 / (1 / z)) = -n77_ak3_G 1 z := by
    simp only [n77_ak3_G, Fin.isValue, one_ne_zero, if_false, if_true, neg_neg]
    congr 2; field_simp
  rw [g1, g2, one_div, inv_inv] at r2
  rw [show n77_ak2_Phi h 1 z = n77_ak3_G 1 z - z⁻¹ * n77_ak3_G 0 (-1 / z) by
    rw [r1]; ring]
  have hP : n77_ak2_Phi h 1 z⁻¹ = -n77_ak3_G 0 (-1 / z) + z * n77_ak3_G 1 z := by
    linear_combination -r2
  rw [one_div, hP]
  field_simp
  ring

lemma n77_ak3_Phi_cont (h : n77_ak2_Cohen) {z : ℂ} (hz : z ∈ slitPlane) :
    ContinuousAt (n77_ak2_Phi h 1) z :=
  ((n77_ak2_Phi_spec h).1 1).differentiableAt (isOpen_slitPlane.mem_nhds hz) |>.continuousAt

lemma n77_ak3_inv_mem {z : ℂ} (hz : z ∈ slitPlane) : 1 / z ∈ slitPlane := by
  rw [one_div]
  rw [mem_slitPlane_iff_arg] at hz ⊢
  refine ⟨?_, inv_ne_zero hz.2⟩
  rw [arg_inv, if_neg hz.1]
  intro h
  have := neg_pi_lt_arg z
  linarith [Real.pi_pos]

/-- **`Φ₁(z) = z⁻¹Φ₁(1/z)`** on `ℂ ∖ (−∞, 0]`. -/
theorem n77_ak3_Phi1_inv (h : n77_ak2_Cohen) {z : ℂ} (hz : z ∈ slitPlane) :
    n77_ak2_Phi h 1 z = z⁻¹ * n77_ak2_Phi h 1 (1 / z) := by
  by_cases him : z.im ≠ 0
  · exact n77_ak3_Phi1_off h him
  push_neg at him
  have hz0 : z ≠ 0 := slitPlane_ne_zero hz
  set w : ℝ → ℂ := fun ε ↦ z + ε * I
  have hw : Tendsto w (𝓝[>] 0) (𝓝 z) := by
    have : Tendsto w (𝓝 0) (𝓝 (z + (0 : ℝ) * I)) := ((by fun_prop : Continuous w)).tendsto 0
    simpa using this.mono_left nhdsWithin_le_nhds
  have hL := (n77_ak3_Phi_cont h hz).tendsto.comp hw
  have hc : ContinuousAt (fun v : ℂ ↦ v⁻¹ * n77_ak2_Phi h 1 (1 / v)) z := by
    refine (continuousAt_inv₀ hz0).mul ?_
    exact (n77_ak3_Phi_cont h (n77_ak3_inv_mem hz)).comp
      (continuousAt_const.div continuousAt_id hz0)
  have hR := hc.tendsto.comp hw
  refine tendsto_nhds_unique hL (hR.congr' ?_)
  filter_upwards [self_mem_nhdsWithin] with ε hε
  simp only [Function.comp]
  exact (n77_ak3_Phi1_off h (by simp [w, him]; exact ne_of_gt hε)).symm

lemma n77_ak3_sqrt2_mul_mem {z : ℂ} (hz : z ∈ slitPlane) : (√2 : ℂ) * z ∈ slitPlane := by
  rw [mem_slitPlane_iff_arg] at hz ⊢
  refine ⟨?_, mul_ne_zero n77_ak3_sqrt2_ne hz.2⟩
  rw [show (√2 : ℂ) = ((√2 : ℝ) : ℂ) from rfl, arg_real_mul _ (Real.sqrt_pos.2 two_pos)]
  exact hz.1

/-- **`H_{W₂}(z) = −Φ₁(1/(√2z))`** on `ℂ ∖ (−∞, 0]`. -/
theorem n77_ak3_HW_eq (h : n77_ak2_Cohen) {z : ℂ} (hz : z ∈ slitPlane) :
    n77_ak2_HW h z = -n77_ak2_Phi h 1 (1 / (√2 * z)) := by
  have hm := n77_ak3_sqrt2_mul_mem hz
  rw [n77_ak2_HW, n77_ak3_Phi1_inv h hm]
  have : (√2 : ℂ) * z ≠ 0 := slitPlane_ne_zero hm
  rw [neg_mul, ← mul_assoc, mul_inv_cancel₀ this, one_mul]

/-! ### The expansion of `Φ₁` at `0` up to `|w| ≤ 2` -/

lemma n77_ak3_Phi1_exp (h : n77_ak2_Cohen) {δ : ℝ} (hδ : 0 < δ) (N : ℕ) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ w : ℂ, w ≠ 0 → |arg w| ≤ π - δ → ‖w‖ ≤ 2 →
      ‖n77_ak2_Phi h 1 w - ∑ j ∈ range N, maassRes n77_ak2_DD 1 j * w ^ j‖ ≤ M * ‖w‖ ^ N := by
  obtain ⟨M1, hM1⟩ := maass_period_expansion (n77_ak2_maassFE h) n77_ak2_W_sq
    (n77_ak2_Phi_spec h).1 (n77_ak3_Phi_psi h) hδ N
  obtain ⟨M2, hM2⟩ := maass_period_bound_sector (n77_ak2_maassFE h) n77_ak2_W_sq
    (n77_ak2_Phi_spec h).1 (n77_ak3_Phi_psi h) hδ (C := 1 / 2) (by norm_num) (by norm_num)
  set S := ∑ j ∈ range N, ‖maassRes n77_ak2_DD 1 j‖ * 2 ^ j
  have hS : 0 ≤ S := sum_nonneg fun j _ ↦ by positivity
  refine ⟨|M1| + |M2| + S, by positivity, fun w hw harg hw2 ↦ ?_⟩
  rcases le_or_gt ‖w‖ 1 with hw1 | hw1
  · refine (hM1 1 w hw harg hw1).trans ?_
    have : 0 ≤ ‖w‖ ^ N := by positivity
    have : M1 ≤ |M1| + |M2| + S := by
      linarith [le_abs_self M1, abs_nonneg M2]
    exact mul_le_mul_of_nonneg_right this (by positivity)
  · have hpow : 1 ≤ ‖w‖ ^ N := one_le_pow₀ hw1.le
    have b1 : ‖n77_ak2_Phi h 1 w‖ ≤ |M2| := by
      refine (hM2 1 w hw harg).trans ?_
      have : ‖w‖ ^ (-(1 / 2 : ℝ)) ≤ 1 :=
        Real.rpow_le_one_of_one_le_of_nonpos hw1.le (by norm_num)
      calc M2 * ‖w‖ ^ (-(1 / 2 : ℝ)) ≤ |M2| * ‖w‖ ^ (-(1 / 2 : ℝ)) := by
            gcongr; exact le_abs_self M2
        _ ≤ |M2| * 1 := by gcongr
        _ = |M2| := mul_one _
    have b2 : ‖∑ j ∈ range N, maassRes n77_ak2_DD 1 j * w ^ j‖ ≤ S := by
      refine (norm_sum_le _ _).trans (sum_le_sum fun j _ ↦ ?_)
      rw [norm_mul, norm_pow]; gcongr
    calc _ ≤ ‖n77_ak2_Phi h 1 w‖ + ‖∑ j ∈ range N, maassRes n77_ak2_DD 1 j * w ^ j‖ :=
          norm_sub_le _ _
      _ ≤ (|M1| + |M2| + S) * 1 := by linarith [abs_nonneg M1]
      _ ≤ _ := by gcongr

/-! ### The coefficients -/

lemma n77_ak3_exp_bound {a : ℝ} (ha : 0 < a) (N : ℕ) {s : ℝ} (hs : 0 < s) :
    s⁻¹ * Real.exp (-(a / s)) ≤ ((N + 1)! / a ^ (N + 1)) * s ^ N := by
  have h := Real.pow_div_factorial_le_exp (x := a / s) (by positivity) (N + 1)
  have he : Real.exp (-(a / s)) = (Real.exp (a / s))⁻¹ := Real.exp_neg _
  rw [he]
  have hpos : 0 < (a / s) ^ (N + 1) / (N + 1)! := by positivity
  calc s⁻¹ * (Real.exp (a / s))⁻¹ ≤ s⁻¹ * ((a / s) ^ (N + 1) / (N + 1)!)⁻¹ := by
        gcongr
    _ = _ := by
        rw [div_pow, pow_succ s]
        field_simp

lemma n77_ak3_f_eq_G (z : ℂ) : n77_ak2_f z = n77_ak3_G 0 (√2 * z) := by
  simp only [n77_ak3_G, Fin.isValue, if_true]
  congr 1; field_simp

/-- `H_{W₂}(i/s) = f̂_N(πs) + O(s^N)` for `0 < s ≤ 1/π`. -/
lemma n77_ak3_HW_imag (h : n77_ak2_Cohen) (N : ℕ) : ∃ C : ℝ, ∀ s : ℝ, 0 < s → s ≤ 1 / π →
    ‖n77_ak2_HW h (I / s) - n77_ae1_fHat N (π * s : ℝ)‖ ≤ C * s ^ N := by
  obtain ⟨C1, h1⟩ := n77_ak3_fsig_real N
  obtain ⟨C, c, hc, hC⟩ := n77_ak3_G_dec
  set a := c * √2
  have ha : 0 < a := by positivity
  refine ⟨|C1| * π ^ N + √2 * |C| * ((N + 1)! / a ^ (N + 1)), fun s hs hs1 ↦ ?_⟩
  have hpi := Real.pi_gt_three
  have hs1' : s ≤ 1 := hs1.trans (by rw [div_le_one Real.pi_pos]; linarith)
  have hs0 : (s : ℂ) ≠ 0 := by exact_mod_cast hs.ne'
  have hz : (I / s).im ≠ 0 := by
    rw [show I / (s : ℂ) = ((1 / s : ℝ) : ℂ) * I by push_cast; ring]; simp [hs.ne']
  have hF := (n77_ak2_P410_two h).2 _ hz
  rw [← hF]
  -- the first term
  have e1 : -1 / (2 * (I / s)) = ((s / 2 : ℝ) : ℂ) * I := by
    push_cast; field_simp; ring_nf; rw [I_sq]; try ring
  have hup : 0 < (((s / 2 : ℝ) : ℂ) * I).im := by simp; positivity
  have ht : 0 < π * s := by positivity
  have ht1 : π * s ≤ 1 := by rwa [le_div_iff₀ Real.pi_pos, mul_comm] at hs1
  have e2 : n77_ak2_f (((s / 2 : ℝ) : ℂ) * I) =
      cexp (-((π * s : ℝ) : ℂ) / 24) * n6_sigA (Real.exp (-(π * s))) := by
    rw [n77_ak3_f_upper hup]
    congr 1
    · congr 1; push_cast; ring_nf; rw [I_sq]; ring
    · congr 1; rw [Complex.ofReal_exp]; congr 1; push_cast; ring_nf; rw [I_sq]; ring
  -- the second term
  have e3 : n77_ak2_f (-(I / s)) = n77_ak3_G 0 (((-(√2 / s)) : ℝ) * I) := by
    rw [n77_ak3_f_eq_G]; congr 1; push_cast; field_simp
  have hG : ‖n77_ak2_f (-(I / s))‖ ≤ |C| * Real.exp (-(a / s)) := by
    rw [e3]
    have him : |((((-(√2 / s)) : ℝ) : ℂ) * I).im| = √2 / s := by
      simp; try positivity
    have h1s : 1 ≤ √2 / s := by
      rw [le_div_iff₀ hs, one_mul]
      exact hs1'.trans (by
        rw [show (1 : ℝ) = √1 by simp]; exact Real.sqrt_le_sqrt (by norm_num))
    refine (hC 0 _ (by rw [him]; exact h1s)).trans ?_
    rw [him, show c * (√2 / s) = a / s by simp only [a]; ring]
    gcongr; exact le_abs_self C
  have hnorm : ‖(√2 : ℂ) * (I / s)‖ = √2 * s⁻¹ := by
    rw [norm_mul, norm_div, Complex.norm_I, Complex.norm_real, Complex.norm_real,
      Real.norm_of_nonneg hs.le, Real.norm_of_nonneg (Real.sqrt_nonneg _)]; ring
  rw [e1, e2]
  have b1 := h1 (π * s) ht ht1
  calc ‖cexp (-((π * s : ℝ) : ℂ) / 24) * n6_sigA (Real.exp (-(π * s))) +
        (√2 : ℂ) * (I / s) * n77_ak2_f (-(I / s)) - n77_ae1_fHat N ((π * s : ℝ) : ℂ)‖
      ≤ ‖cexp (-((π * s : ℝ) : ℂ) / 24) * n6_sigA (Real.exp (-(π * s))) -
          n77_ae1_fHat N ((π * s : ℝ) : ℂ)‖ + ‖(√2 : ℂ) * (I / s) * n77_ak2_f (-(I / s))‖ := by
        rw [show ∀ p q r : ℂ, p + q - r = (p - r) + q from fun p q r ↦ by ring]
        exact norm_add_le _ _
    _ ≤ |C1| * (π * s) ^ N + √2 * s⁻¹ * (|C| * Real.exp (-(a / s))) := by
        refine add_le_add (b1.trans (by gcongr; exact le_abs_self C1)) ?_
        rw [norm_mul, hnorm]; gcongr
    _ = |C1| * π ^ N * s ^ N + √2 * |C| * (s⁻¹ * Real.exp (-(a / s))) := by ring
    _ ≤ |C1| * π ^ N * s ^ N + √2 * |C| * (((N + 1)! / a ^ (N + 1)) * s ^ N) := by
        exact add_le_add le_rfl (mul_le_mul_of_nonneg_left (n77_ak3_exp_bound ha N hs)
          (by positivity))
    _ = _ := by ring

/-- **The coefficients of the expansion**: `R_j = −f̂_j(√2πi)^j`. -/
theorem n77_ak3_res_eq (h : n77_ak2_Cohen) (j : ℕ) :
    maassRes n77_ak2_DD 1 j = -(n77_ae1_fc j * (√2 * π * I) ^ j) := by
  set u : ℂ := (√2 * I)⁻¹
  have hu : u ≠ 0 := inv_ne_zero (mul_ne_zero n77_ak3_sqrt2_ne I_ne_zero)
  have hs2 : (√2 : ℂ) ≠ 0 := n77_ak3_sqrt2_ne
  obtain ⟨M, hM0, hM⟩ := n77_ak3_Phi1_exp h (δ := π / 2) (by positivity) (j + 1)
  obtain ⟨C', hC'⟩ := n77_ak3_HW_imag h (j + 1)
  have key := apu_coeff_eq (F := fun s : ℝ ↦ n77_ak2_HW h (I / s))
    (d := fun k ↦ -maassRes n77_ak2_DD 1 k) (e := fun k ↦ n77_ae1_fc k * (π / u) ^ k)
    (L := j + 1) (L' := j + 1) (n := j + 1) le_rfl le_rfl hu (C := M) (C' := C')
    (x₁ := 1) (x₁' := 1 / π) one_pos (by positivity) ?_ ?_ j (Nat.lt_succ_self j)
  · have e : π / u = √2 * π * I := by simp only [u]; field_simp
    rw [e] at key
    linear_combination -key
  · intro s hs hs1
    have hmem : I / (s : ℂ) ∈ slitPlane := by
      refine mem_slitPlane_iff.2 (Or.inr ?_)
      rw [show I / (s : ℂ) = ((1 / s : ℝ) : ℂ) * I by push_cast; ring]; simp [hs.ne']
    have hw : 1 / (√2 * (I / (s : ℂ))) = u * s := by
      simp only [u]; field_simp
    have hus : u * (s : ℂ) = ((s / √2 : ℝ) : ℂ) * (-I) := by
      simp only [u]; push_cast; field_simp; ring_nf; rw [I_sq]; ring
    have hus0 : u * (s : ℂ) ≠ 0 := mul_ne_zero hu (by exact_mod_cast hs.ne')
    have harg : |arg (u * (s : ℂ))| ≤ π - π / 2 := by
      rw [hus, arg_real_mul _ (by positivity), arg_neg_I, abs_neg,
        abs_of_pos (by positivity)]; linarith
    have hnu : ‖u * (s : ℂ)‖ = s / √2 := by
      rw [hus, norm_mul, norm_neg, Complex.norm_I, mul_one, Complex.norm_real,
        Real.norm_of_nonneg (by positivity)]
    have h2 : s / √2 ≤ s := div_le_self hs.le (by
      rw [show (1 : ℝ) = √1 by simp]; exact Real.sqrt_le_sqrt (by norm_num))
    have hb := hM (u * s) hus0 harg (by rw [hnu]; linarith)
    rw [n77_ak3_HW_eq h hmem, hw]
    calc ‖-n77_ak2_Phi h 1 (u * s) - ∑ k ∈ range (j + 1), -maassRes n77_ak2_DD 1 k * (u * s) ^ k‖
        = ‖n77_ak2_Phi h 1 (u * s) - ∑ k ∈ range (j + 1), maassRes n77_ak2_DD 1 k *
            (u * s) ^ k‖ := by
          rw [← norm_neg]; congr 1; simp only [neg_mul, sum_neg_distrib]; ring
      _ ≤ M * ‖u * (s : ℂ)‖ ^ (j + 1) := hb
      _ ≤ M * s ^ (j + 1) := by rw [hnu]; gcongr
  · intro s hs hs1
    have hb := hC' s hs hs1
    have e : n77_ae1_fHat (j + 1) ((π * s : ℝ) : ℂ) =
        ∑ k ∈ range (j + 1), n77_ae1_fc k * (π / u) ^ k * (u * s) ^ k := by
      unfold n77_ae1_fHat
      refine sum_congr rfl fun k _ ↦ ?_
      rw [mul_assoc, ← mul_pow]
      congr 2
      push_cast; field_simp
    rw [← e]; exact hb

/-! ### Lemma P411 (1) -/

/-- **Lemma P411 (1)** (given Cohen's symmetry): `H_{W₂}` is holomorphic on `ℂ ∖ (−∞, 0]`
(in particular across `iℝ_{>0}`), and on every sector `|arg z| ≤ π − δ`,
`H_{W₂}(z) = Σ_{m<N} f̂_m(πi/z)^m + O(|z|^{−N})` for `|z| ≥ 1/2`, every `N`.

Scope: `H_{W₂}` is `n77_ak2_HW` (`−√2z·Φ₁(√2z)` with the Lewis–Zagier period function of
`N77AK2Maass`, Cohen's symmetry `n77_ak2_Cohen` as a hypothesis), not the integral of the text;
the expansion holds on the larger sectors `|arg z| ≤ π − δ` and comes from the expansion of the
period function at `0` via `H_{W₂}(z) = −Φ₁(1/(√2z))`, the coefficients being identified on
the imaginary axis (`n77_ak3_res_eq`); no ray deformation is used.
[formalises: v289 Lemma P411 (1, given Cohen 1988 symmetry)] -/
theorem n77_ak3_P411_one (h : n77_ak2_Cohen) :
    DifferentiableOn ℂ (n77_ak2_HW h) slitPlane ∧ ∀ δ : ℝ, 0 < δ → ∀ N : ℕ, ∃ M : ℝ,
      ∀ z ∈ slitPlane, |arg z| ≤ π - δ → 1 / 2 ≤ ‖z‖ →
        ‖n77_ak2_HW h z - n77_ae1_fHat N (π * I / z)‖ ≤ M / ‖z‖ ^ N := by
  refine ⟨n77_ak2_HW_diff h, fun δ hδ N ↦ ?_⟩
  obtain ⟨M, hM0, hM⟩ := n77_ak3_Phi1_exp h hδ N
  refine ⟨M, fun z hz harg hz2 ↦ ?_⟩
  have hz0 : z ≠ 0 := slitPlane_ne_zero hz
  have hs2 := n77_ak3_sqrt2_ne
  have hsq : (0 : ℝ) < √2 := Real.sqrt_pos.2 two_pos
  set w := 1 / ((√2 : ℂ) * z)
  have hw0 : w ≠ 0 := one_div_ne_zero (mul_ne_zero hs2 hz0)
  have hnw : ‖w‖ = 1 / (√2 * ‖z‖) := by
    rw [norm_div, norm_one, norm_mul, Complex.norm_real, Real.norm_of_nonneg hsq.le]
  have hargw : |arg w| ≤ π - δ := by
    have ha := (mem_slitPlane_iff_arg.1 (n77_ak3_sqrt2_mul_mem hz)).1
    simp only [w]
    rw [one_div, arg_inv, if_neg ha, abs_neg,
      show (√2 : ℂ) = ((√2 : ℝ) : ℂ) from rfl, arg_real_mul _ hsq]
    exact harg
  have hw2 : ‖w‖ ≤ 2 := by
    rw [hnw, div_le_iff₀ (by positivity)]
    have : (1 : ℝ) ≤ √2 := by
      rw [show (1 : ℝ) = √1 by simp]; exact Real.sqrt_le_sqrt (by norm_num)
    nlinarith
  have hb := hM w hw0 hargw hw2
  have e : n77_ae1_fHat N (π * I / z) =
      -∑ j ∈ range N, maassRes n77_ak2_DD 1 j * w ^ j := by
    unfold n77_ae1_fHat
    rw [← sum_neg_distrib]
    refine sum_congr rfl fun j _ ↦ ?_
    rw [n77_ak3_res_eq h j, neg_mul, neg_neg, mul_assoc, ← mul_pow]
    congr 2
    simp only [w]; field_simp
  rw [n77_ak3_HW_eq h hz, e, show ∀ p q : ℂ, -p - -q = -(p - q) from fun p q ↦ by ring,
    norm_neg]
  refine hb.trans ?_
  rw [hnw, div_pow, one_pow, mul_pow, mul_one_div]
  gcongr
  calc ‖z‖ ^ N = 1 * ‖z‖ ^ N := (one_mul _).symm
    _ ≤ √2 ^ N * ‖z‖ ^ N := by
        gcongr
        exact one_le_pow₀ (by
          rw [show (1 : ℝ) = √1 by simp]; exact Real.sqrt_le_sqrt (by norm_num))

/-- **The estimate used for Theorem 337**: `|f(−1/(2x)) + √2x·conj f(x) − f̂_J(πi/x)| ≤ C_J/x^J`
for every rational `x ≥ 1/2` (Lemmas P410 (3) and P411 (1), given Cohen's symmetry). -/
theorem n77_ak3_H_est (h : n77_ak2_Cohen) (J : ℕ) : ∃ C : ℝ, ∀ x : ℚ, 1 / 2 ≤ x →
    ‖n77_ae1_H x - n77_ae1_fHat J (π * I / (x : ℂ))‖ ≤ C / (x : ℝ) ^ J := by
  obtain ⟨M, hM⟩ := (n77_ak3_P411_one h).2 π Real.pi_pos J
  refine ⟨M, fun x hx ↦ ?_⟩
  have hxr : (1 / 2 : ℝ) ≤ x := by
    have := (Rat.cast_le (K := ℝ)).2 hx; push_cast at this; linarith
  have hx0 : (0 : ℝ) < x := by linarith
  have hxq : (0 : ℚ) < x := by exact_mod_cast hx0
  have hmem : (x : ℂ) ∈ slitPlane := by
    rw [show ((x : ℚ) : ℂ) = ((x : ℝ) : ℂ) by push_cast; rfl]
    exact ofReal_mem_slitPlane.2 hx0
  have hn : ‖(x : ℂ)‖ = x := by
    rw [show ((x : ℚ) : ℂ) = ((x : ℝ) : ℂ) by push_cast; rfl, Complex.norm_real,
      Real.norm_of_nonneg hx0.le]
  have harg : |arg (x : ℂ)| ≤ π - π := by
    rw [show ((x : ℚ) : ℂ) = ((x : ℝ) : ℂ) by push_cast; rfl, arg_ofReal_of_nonneg hx0.le]
    simp
  have hb := hM _ hmem harg (by rw [hn]; exact hxr)
  rw [hn] at hb
  rw [n77_ak3_P410_three h x hxq]
  exact hb

end MockTheta.N77
