module

public import MockTheta.N77IM42
import Mathlib.Tactic
import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog

/-!
# v164 Observation M42, all four parts

Assembled from `N77IM42` ((a), the identity of (b)), `N77IM42E` (the power `t^{−1/2}`) and the
earlier `n74_a_C34`, `n74_a_T159`, `n74_a_T161` (`X/f₀ → 3 + √5`, `f₀ < 0`, `f₀/E → Λ₀ ≠ 0`).
-/

@[expose] public section

open Finset Complex QSeries.Analytic Filter Topology

noncomputable section

namespace MockTheta.N77

open MockTheta.N55 MockTheta.N57 MockTheta.N74 MockTheta.RK MockTheta.V189

/-! ### Reality of `d259` at `q = −e^{−t}` -/

lemma n77_ii_G_real (qr zr : ℝ) :
    n55d_G (qr : ℂ) (zr : ℂ) =
      ((∑' m : ℕ, zr ^ m * qr ^ m.choose 2 / qPochhammer (-qr) qr m : ℝ) : ℂ) := by
  unfold n55d_G
  rw [Complex.ofReal_tsum]
  refine tsum_congr fun m ↦ ?_
  simp only [qPochhammer]
  push_cast; rfl

lemma n77_ii_X_real (t : ℝ) : ∃ xr : ℝ, n74_a_FB (-1) t 1 0 = xr := by
  refine ⟨∑' n : ℕ, n57b_T t 0 n * ∑' m : ℕ, ((-Real.exp (-t)) ^ (1 + n)) ^ m *
      (-Real.exp (-t)) ^ m.choose 2 / qPochhammer (-(-Real.exp (-t))) (-Real.exp (-t)) m, ?_⟩
  rw [n74_a_FB, Complex.ofReal_tsum]
  refine tsum_congr fun n ↦ ?_
  rw [n74_a_T_neg_one, n74_a_q_neg_one, show ((-Real.exp (-t) : ℝ) : ℂ) ^ (1 + n) =
    (((-Real.exp (-t)) ^ (1 + n) : ℝ) : ℂ) by push_cast; rfl, n77_ii_G_real]
  push_cast; rfl

/-! ### Size bounds give the exponent -/

lemma n77_ii_tlog_of_bounds {F : ℝ → ℂ} {c C A : ℝ} (hc : 0 < c)
    (h : ∀ᶠ t in 𝓝[>] (0 : ℝ), c / √t * Real.exp (A / t) ≤ ‖F t‖ ∧
      ‖F t‖ ≤ C / √t * Real.exp (A / t)) :
    Tendsto (fun t ↦ t * Real.log ‖F t‖) (𝓝[>] 0) (𝓝 A) := by
  have hml : Tendsto (fun t : ℝ ↦ t * Real.log t) (𝓝[>] 0) (𝓝 0) := by
    have := (Real.continuous_mul_log.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Set.Ioi 0))
    simpa using this
  have hC : 0 < C := by
    obtain ⟨t, ⟨h1, h2⟩, ht⟩ := (h.and self_mem_nhdsWithin).exists
    have ht' : (0 : ℝ) < t := ht
    have : 0 < c / √t * Real.exp (A / t) := by positivity
    by_contra hC; have hC := not_lt.1 hC
    have : C / √t * Real.exp (A / t) ≤ 0 :=
      mul_nonpos_of_nonpos_of_nonneg (div_nonpos_of_nonpos_of_nonneg hC (Real.sqrt_nonneg _))
        (Real.exp_pos _).le
    linarith
  have hlim : ∀ K : ℝ, Tendsto (fun t : ℝ ↦ t * Real.log K - t * Real.log t / 2 + A) (𝓝[>] 0)
      (𝓝 A) := by
    intro K
    have h1 : Tendsto (fun t : ℝ ↦ t * Real.log K) (𝓝[>] 0) (𝓝 0) := by
      have := ((continuous_id.mul continuous_const).tendsto (0 : ℝ)).mono_left
        (nhdsWithin_le_nhds (s := Set.Ioi 0)) (f := fun t : ℝ ↦ t * Real.log K)
      simpa using this
    simpa using (h1.sub (hml.div_const 2)).add_const A
  have hform : ∀ K t : ℝ, 0 < K → 0 < t →
      t * Real.log (K / √t * Real.exp (A / t)) = t * Real.log K - t * Real.log t / 2 + A := by
    intro K t hK ht
    rw [Real.log_mul (by positivity) (Real.exp_pos _).ne', Real.log_div hK.ne'
      (Real.sqrt_pos.2 ht).ne', Real.log_exp, Real.log_sqrt ht.le]
    field_simp
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' (hlim c) (hlim C) ?_ ?_
  · filter_upwards [h, self_mem_nhdsWithin] with t ht ht0
    have ht0 : (0 : ℝ) < t := ht0
    rw [← hform c t hc ht0]
    exact mul_le_mul_of_nonneg_left (Real.log_le_log (by positivity) ht.1) ht0.le
  · filter_upwards [h, self_mem_nhdsWithin] with t ht ht0
    have ht0 : (0 : ℝ) < t := ht0
    rw [← hform C t hC ht0]
    have hF : 0 < ‖F t‖ := lt_of_lt_of_le (by positivity) ht.1
    exact mul_le_mul_of_nonneg_left (Real.log_le_log hF ht.2) ht0.le

/-! ### The sizes of `f₀` and `X` -/

lemma n77_ii_sizes : ∃ c C : ℝ, 0 < c ∧ ∀ᶠ t in 𝓝[>] (0 : ℝ),
    (c / √t * Real.exp (Real.pi ^ 2 / 60 / t) ≤ ‖n74_a_Phi (-1) t 0‖ ∧
      ‖n74_a_Phi (-1) t 0‖ ≤ C / √t * Real.exp (Real.pi ^ 2 / 60 / t)) ∧
    (c / √t * Real.exp (Real.pi ^ 2 / 60 / t) ≤ ‖n74_a_FB (-1) t 1 0‖ ∧
      ‖n74_a_FB (-1) t 1 0‖ ≤ C / √t * Real.exp (Real.pi ^ 2 / 60 / t)) := by
  obtain ⟨c, C, t₀, hc, ht₀, hE⟩ := n77_ii_E_bounds
  set L := n74_a_Lam 1 (-1) 0
  have hL : L ≠ 0 := n74_a_Lam_neg_one_ne
  have hLn : 0 < ‖L‖ := norm_pos_iff.2 hL
  have hfE : Tendsto (fun t ↦ ‖n74_a_Phi (-1) t 0 / n74_a_E 1 (-1) t‖) (𝓝[>] 0) (𝓝 ‖L‖) := by
    have := ((n74_a_T161 n74_a_neg_one_prim one_pos).2.1 0).norm
    simpa using this
  have hXf : Tendsto (fun t ↦ ‖n74_a_FB (-1) t 1 0 / n74_a_Phi (-1) t 0‖) (𝓝[>] 0)
      (𝓝 ‖((3 + √5 : ℝ) : ℂ)‖) := n74_a_C34.1.1.norm
  have h35 : ‖((3 + √5 : ℝ) : ℂ)‖ = 3 + √5 := by
    rw [Complex.norm_real, Real.norm_of_nonneg (by positivity)]
  rw [h35] at hXf
  have h5 : √5 < 3 := by
    rw [Real.sqrt_lt' (by norm_num)]; norm_num
  have ev1 := hfE.eventually (Ioo_mem_nhds (show ‖L‖ / 2 < ‖L‖ by linarith)
    (show ‖L‖ < 2 * ‖L‖ by linarith))
  have ev2 := hXf.eventually (Ioo_mem_nhds (show (1 : ℝ) < 3 + √5 by
    linarith [Real.sqrt_nonneg 5])
    (show 3 + √5 < 10 by linarith))
  refine ⟨c * (‖L‖ / 2), C * (2 * ‖L‖) * 10, by positivity, ?_⟩
  filter_upwards [ev1, ev2, self_mem_nhdsWithin,
    Ioo_mem_nhdsGT (show (0 : ℝ) < t₀ by linarith)] with t h1 h2 ht ht'
  have ht0 : (0 : ℝ) < t := ht
  obtain ⟨hE1, hE2⟩ := hE t ht0 ht'.2.le
  have hEn : ‖n74_a_E 1 (-1) t‖ = ∑' b : ℕ, n57b_a t (2 * b) := by
    rw [n74_a_E_neg_one ht0, Complex.norm_real, Real.norm_of_nonneg
      (tsum_nonneg fun b ↦ (n57b_a_pos ht0 _).le)]
  have hEpos : 0 < ‖n74_a_E 1 (-1) t‖ := by
    rw [hEn]; exact lt_of_lt_of_le (by positivity) hE1
  set f := n74_a_Phi (-1) t 0
  set X := n74_a_FB (-1) t 1 0
  set E := n74_a_E 1 (-1) t
  have hf : ‖f‖ = ‖f / E‖ * ‖E‖ := by
    rw [norm_div, div_mul_cancel₀ _ hEpos.ne']
  have hfpos : 0 < ‖f‖ := by rw [hf]; exact mul_pos (by linarith [h1.1]) hEpos
  have hX : ‖X‖ = ‖X / f‖ * ‖f‖ := by
    rw [norm_div, div_mul_cancel₀ _ hfpos.ne']
  have hS : 0 < c / √t * Real.exp (Real.pi ^ 2 / 60 / t) := by positivity
  have hfl : c * (‖L‖ / 2) / √t * Real.exp (Real.pi ^ 2 / 60 / t) ≤ ‖f‖ := by
    rw [hf, hEn]
    calc c * (‖L‖ / 2) / √t * Real.exp (Real.pi ^ 2 / 60 / t)
        = (‖L‖ / 2) * (c / √t * Real.exp (Real.pi ^ 2 / 60 / t)) := by ring
      _ ≤ ‖f / E‖ * ∑' b : ℕ, n57b_a t (2 * b) :=
          mul_le_mul h1.1.le hE1 hS.le (norm_nonneg _)
  have hfu : ‖f‖ ≤ C * (2 * ‖L‖) / √t * Real.exp (Real.pi ^ 2 / 60 / t) := by
    rw [hf, hEn]
    calc ‖f / E‖ * ∑' b : ℕ, n57b_a t (2 * b)
        ≤ (2 * ‖L‖) * (C / √t * Real.exp (Real.pi ^ 2 / 60 / t)) :=
          mul_le_mul h1.2.le hE2 (tsum_nonneg fun b ↦ (n57b_a_pos ht0 _).le) (by positivity)
      _ = C * (2 * ‖L‖) / √t * Real.exp (Real.pi ^ 2 / 60 / t) := by ring
  have hCp : 0 ≤ C * (2 * ‖L‖) / √t * Real.exp (Real.pi ^ 2 / 60 / t) := hfpos.le.trans hfu
  have h10 : C * (2 * ‖L‖) / √t * Real.exp (Real.pi ^ 2 / 60 / t) ≤
      C * (2 * ‖L‖) * 10 / √t * Real.exp (Real.pi ^ 2 / 60 / t) := by
    have e : C * (2 * ‖L‖) * 10 / √t * Real.exp (Real.pi ^ 2 / 60 / t) =
        10 * (C * (2 * ‖L‖) / √t * Real.exp (Real.pi ^ 2 / 60 / t)) := by ring
    rw [e]; linarith
  have hcL : 0 ≤ c * (‖L‖ / 2) / √t * Real.exp (Real.pi ^ 2 / 60 / t) := by positivity
  refine ⟨⟨hfl, hfu.trans h10⟩, ⟨?_, ?_⟩⟩
  · rw [hX]
    calc c * (‖L‖ / 2) / √t * Real.exp (Real.pi ^ 2 / 60 / t)
        = 1 * (c * (‖L‖ / 2) / √t * Real.exp (Real.pi ^ 2 / 60 / t)) := by ring
      _ ≤ ‖X / f‖ * ‖f‖ := mul_le_mul h2.1.le hfl hcL (norm_nonneg _)
  · rw [hX]
    calc ‖X / f‖ * ‖f‖ ≤ 10 * (C * (2 * ‖L‖) / √t * Real.exp (Real.pi ^ 2 / 60 / t)) :=
          mul_le_mul h2.2.le hfu (norm_nonneg _) (by norm_num)
      _ = C * (2 * ‖L‖) * 10 / √t * Real.exp (Real.pi ^ 2 / 60 / t) := by ring

/-! ### `X` is negative -/

lemma n77_ii_X_neg : ∀ᶠ t in 𝓝[>] (0 : ℝ),
    (n74_a_FB (-1) t 1 0).im = 0 ∧ (n74_a_FB (-1) t 1 0).re < 0 := by
  obtain ⟨-, c, t₀, hc, ht₀, h159⟩ := n74_a_T159
  have hre := (Complex.continuous_re.tendsto _).comp n74_a_C34.1.1
  have h35 : (((3 + √5 : ℝ) : ℂ)).re = 3 + √5 := Complex.ofReal_re _
  rw [h35] at hre
  have ev := hre.eventually (lt_mem_nhds (show (0 : ℝ) < 3 + √5 by positivity))
  filter_upwards [ev, self_mem_nhdsWithin, Ioo_mem_nhdsGT ht₀] with t h1 ht ht'
  obtain ⟨xr, hx⟩ := n77_ii_X_real t
  obtain ⟨hfi, hfr, -⟩ := h159 t ht ht'.2.le
  obtain ⟨fr, hfr'⟩ : ∃ fr : ℝ, n74_a_Phi (-1) t 0 = fr :=
    ⟨_, Complex.ext rfl (by simpa using hfi)⟩
  simp only [Function.comp] at h1
  rw [hx, hfr', ← Complex.ofReal_div, Complex.ofReal_re] at h1
  rw [hfr', Complex.ofReal_re] at hfr
  rw [hx, Complex.ofReal_im, Complex.ofReal_re]
  refine ⟨rfl, ?_⟩
  by_contra hxr; have hxr := not_lt.1 hxr
  have : xr / fr ≤ 0 := div_nonpos_of_nonneg_of_nonpos hxr hfr.le
  linarith

/-! ### (b): the remainder cancels the first term -/

lemma n77_ii_ratio_tendsto :
    Tendsto (fun t ↦ n74_a_FB (-1) t 1 0 / (n77_ii_P t * n77_ii_sigma t)) (𝓝[>] 0) (𝓝 0) := by
  obtain ⟨c, C, hc, hs⟩ := n77_ii_sizes
  have hσ := n77_ii_sigma_tendsto.norm
  rw [norm_neg, show ‖(2 : ℂ)‖ = 2 by norm_num] at hσ
  have evσ := hσ.eventually (lt_mem_nhds (show (1 : ℝ) < 2 by norm_num))
  have hlo : Tendsto (fun t ↦ -n57b_Fg t / 2) (𝓝[>] 0) (𝓝 (Real.pi ^ 2 / 24)) := by
    have hc0 : ContinuousWithinAt n57b_Fg (Set.Ici 0) 0 :=
      n57b_continuousOn_Fg 0 (Set.mem_Ici.2 le_rfl)
    have := ((hc0.tendsto.mono_left (nhdsWithin_mono _ Set.Ioi_subset_Ici_self)).neg).div_const 2
    rw [n77_ii_Fg_zero] at this
    convert this using 2; ring
  have evF := hlo.eventually (lt_mem_nhds (show Real.pi ^ 2 / 30 < Real.pi ^ 2 / 24 by
    have := Real.pi_pos; nlinarith))
  have hb : Tendsto (fun t : ℝ ↦ C * (60 / Real.pi ^ 2) * √t) (𝓝[>] 0) (𝓝 0) := by
    have := ((continuous_const.mul Real.continuous_sqrt).tendsto (0 : ℝ)).mono_left
      (nhdsWithin_le_nhds (s := Set.Ioi 0)) (f := fun t : ℝ ↦ C * (60 / Real.pi ^ 2) * √t)
    simpa using this
  rw [tendsto_zero_iff_norm_tendsto_zero]
  refine squeeze_zero' (Eventually.of_forall fun t ↦ norm_nonneg _) ?_ hb
  filter_upwards [hs, evσ, evF, self_mem_nhdsWithin] with t h1 h2 h3 ht
  have ht0 : (0 : ℝ) < t := ht
  obtain ⟨hPR, hlog, -⟩ := n77_ii_PR_bounds ht0
  have hPR2 : Real.exp (Real.pi ^ 2 / 30 / t) ≤ n77_ii_PR t := by
    rw [← Real.exp_log hPR]
    refine Real.exp_le_exp.2 (le_trans ?_ hlog)
    rw [show -n57b_Fg t / (2 * t) = (-n57b_Fg t / 2) / t by field_simp]
    exact div_le_div_of_nonneg_right h3.le ht0.le
  have hden : Real.exp (Real.pi ^ 2 / 30 / t) ≤ ‖n77_ii_P t * n77_ii_sigma t‖ := by
    rw [norm_mul, n77_ii_P_eq ht0, Complex.norm_real, Real.norm_of_nonneg hPR.le]
    nlinarith [Real.exp_pos (Real.pi ^ 2 / 30 / t)]
  have hpos : 0 < Real.exp (Real.pi ^ 2 / 30 / t) := Real.exp_pos _
  have hexp := n74_a_exp_neg_div_le_pow (c := Real.pi ^ 2 / 60) (by positivity) ht0 1
  simp only [Nat.factorial_one, Nat.cast_one, pow_one] at hexp
  rw [norm_div, div_le_iff₀ (lt_of_lt_of_le hpos hden)]
  have hsq : √t * √t = t := Real.mul_self_sqrt ht0.le
  have hs0 : 0 < √t := Real.sqrt_pos.2 ht0
  have e : Real.exp (Real.pi ^ 2 / 60 / t) =
      Real.exp (-(Real.pi ^ 2 / 60) / t) * Real.exp (Real.pi ^ 2 / 30 / t) := by
    rw [← Real.exp_add]; congr 1; field_simp; ring
  have hC0 : 0 ≤ C := by
    have := h1.2.1.trans h1.2.2
    by_contra hC; have hC := not_le.1 hC
    have : C / √t * Real.exp (Real.pi ^ 2 / 60 / t) < 0 :=
      mul_neg_of_neg_of_pos (div_neg_of_neg_of_pos hC hs0) (Real.exp_pos _)
    have : 0 < c / √t * Real.exp (Real.pi ^ 2 / 60 / t) := by positivity
    linarith
  calc ‖n74_a_FB (-1) t 1 0‖ ≤ C / √t * Real.exp (Real.pi ^ 2 / 60 / t) := h1.2.2
    _ = C / √t * Real.exp (-(Real.pi ^ 2 / 60) / t) * Real.exp (Real.pi ^ 2 / 30 / t) := by
        rw [e]; ring
    _ ≤ C / √t * (1 / (Real.pi ^ 2 / 60) * t) * Real.exp (Real.pi ^ 2 / 30 / t) := by
        gcongr
    _ = C * (60 / Real.pi ^ 2) * (t / √t) * Real.exp (Real.pi ^ 2 / 30 / t) := by
        field_simp
    _ = C * (60 / Real.pi ^ 2) * √t * Real.exp (Real.pi ^ 2 / 30 / t) := by
        rw [Real.div_sqrt]
    _ ≤ C * (60 / Real.pi ^ 2) * √t * ‖n77_ii_P t * n77_ii_sigma t‖ := by gcongr

/-! ### The observation -/

/-- **v164 Observation M42.** At `q = −e^{−t}`, `t → 0+`, with `σ = G(q)`,
`X = d259 = 𝔉_B(1, 0)` and `Rem = Σ_{n≥1} (−1)^n q^{n²}Q_n/(q²; q²)_n`:
(a) `σ → −2`, and `|(q; q²)_∞·σ| ≈ e^{π²/(24t)}`: `t·log|(q; q²)_∞σ| → π²/24`;
(b) `X = (q; q²)_∞σ − 2·Rem` (Theorem 154) and `2·Rem/((q; q²)_∞σ) → 1`;
(c) `X` grows like `t^{−1/2}e^{π²/(60t)}`: `t·log|X| → π²/60` and `|X|` lies between constant
multiples of `t^{−1/2}e^{π²/(60t)}`; `X` is real and negative for small `t`;
(d) `X/f₀ → 3 + √5`, where `f₀` has the exponent `π²/60` and the power `t^{−1/2}` (same bounds).

Scope: `X = n74_a_FB (-1) t 1 0`, `f₀ = n74_a_Phi (-1) t 0`, `σ = n77_ii_sigma`,
`(q; q²)_∞ = n77_ii_P`, `Rem = n77_ii_Rem`; "grows like" is stated as two-sided bounds for
`0 < t ≤ t₀`. Not formalised: the fitted exponents and powers and the sizes `10⁵⁹`, `10²⁵` at
`t = 0.003` (numerical illustrations).
[formalises: v164 Observation M42] -/
theorem n77_ii_obsM42 :
    (Tendsto n77_ii_sigma (𝓝[>] 0) (𝓝 (-2)) ∧
      Tendsto (fun t ↦ t * Real.log ‖n77_ii_P t * n77_ii_sigma t‖) (𝓝[>] 0)
        (𝓝 (Real.pi ^ 2 / 24))) ∧
    ((∀ t : ℝ, 0 < t →
        n74_a_FB (-1) t 1 0 = n77_ii_P t * n77_ii_sigma t - 2 * n77_ii_Rem t) ∧
      Tendsto (fun t ↦ 2 * n77_ii_Rem t / (n77_ii_P t * n77_ii_sigma t)) (𝓝[>] 0) (𝓝 1)) ∧
    (Tendsto (fun t ↦ t * Real.log ‖n74_a_FB (-1) t 1 0‖) (𝓝[>] 0) (𝓝 (Real.pi ^ 2 / 60)) ∧
      ∃ c C t₀ : ℝ, 0 < c ∧ 0 < t₀ ∧ ∀ t : ℝ, 0 < t → t ≤ t₀ →
        c / √t * Real.exp (Real.pi ^ 2 / 60 / t) ≤ ‖n74_a_FB (-1) t 1 0‖ ∧
        ‖n74_a_FB (-1) t 1 0‖ ≤ C / √t * Real.exp (Real.pi ^ 2 / 60 / t) ∧
        (n74_a_FB (-1) t 1 0).im = 0 ∧ (n74_a_FB (-1) t 1 0).re < 0 ∧
        c / √t * Real.exp (Real.pi ^ 2 / 60 / t) ≤ ‖n74_a_Phi (-1) t 0‖ ∧
        ‖n74_a_Phi (-1) t 0‖ ≤ C / √t * Real.exp (Real.pi ^ 2 / 60 / t)) ∧
    (Tendsto (fun t ↦ n74_a_FB (-1) t 1 0 / n74_a_Phi (-1) t 0) (𝓝[>] 0)
        (𝓝 ((3 + √5 : ℝ) : ℂ)) ∧
      Tendsto (fun t ↦ t * Real.log ‖n74_a_Phi (-1) t 0‖) (𝓝[>] 0) (𝓝 (Real.pi ^ 2 / 60))) := by
  obtain ⟨c, C, hc, hs⟩ := n77_ii_sizes
  have hσ := n77_ii_sigma_tendsto
  -- (a)
  have ha : Tendsto (fun t ↦ t * Real.log ‖n77_ii_P t * n77_ii_sigma t‖) (𝓝[>] 0)
      (𝓝 (Real.pi ^ 2 / 24)) := by
    have hn := hσ.norm
    rw [norm_neg, show ‖(2 : ℂ)‖ = 2 by norm_num] at hn
    have hl : Tendsto (fun t ↦ Real.log ‖n77_ii_sigma t‖) (𝓝[>] 0) (𝓝 (Real.log 2)) :=
      (Real.continuousAt_log (by norm_num)).tendsto.comp hn
    have ht : Tendsto (fun t : ℝ ↦ t) (𝓝[>] 0) (𝓝 0) :=
      tendsto_nhdsWithin_of_tendsto_nhds (continuous_id.tendsto 0)
    have h2 := n77_ii_tlog_P.add (ht.mul hl)
    rw [zero_mul, add_zero] at h2
    refine h2.congr' ?_
    filter_upwards [hn.eventually (lt_mem_nhds (show (1 : ℝ) < 2 by norm_num)),
      self_mem_nhdsWithin] with t h1 ht0
    have ht0 : (0 : ℝ) < t := ht0
    obtain ⟨hPR, -, -⟩ := n77_ii_PR_bounds ht0
    rw [norm_mul, n77_ii_P_eq ht0, Complex.norm_real, Real.norm_of_nonneg hPR.le,
      Real.log_mul hPR.ne' (by linarith)]
    ring
  -- (b)
  have hb : Tendsto (fun t ↦ 2 * n77_ii_Rem t / (n77_ii_P t * n77_ii_sigma t)) (𝓝[>] 0)
      (𝓝 1) := by
    have := (tendsto_const_nhds (x := (1 : ℂ))).sub n77_ii_ratio_tendsto
    rw [sub_zero] at this
    refine this.congr' ?_
    have hn := hσ.norm
    rw [norm_neg, show ‖(2 : ℂ)‖ = 2 by norm_num] at hn
    filter_upwards [hn.eventually (lt_mem_nhds (show (1 : ℝ) < 2 by norm_num)),
      self_mem_nhdsWithin] with t h1 ht0
    have ht0 : (0 : ℝ) < t := ht0
    obtain ⟨hPR, -, -⟩ := n77_ii_PR_bounds ht0
    have hP : n77_ii_P t ≠ 0 := by rw [n77_ii_P_eq ht0]; exact_mod_cast hPR.ne'
    have hσ0 : n77_ii_sigma t ≠ 0 := fun h ↦ by rw [h, norm_zero] at h1; linarith
    rw [n77_ii_T154 ht0]
    field_simp
    ring
  -- (c)
  obtain ⟨t₀, ht₀, hall⟩ := n74_a_ev_t0 (hs.and n77_ii_X_neg)
  refine ⟨⟨hσ, ha⟩, ⟨fun t ht ↦ n77_ii_T154 ht, hb⟩,
    ⟨n77_ii_tlog_of_bounds hc (hs.mono fun t h ↦ h.2), c, C, t₀, hc, ht₀, fun t ht htt ↦ ?_⟩,
    ⟨n74_a_C34.1.1, n77_ii_tlog_of_bounds hc (hs.mono fun t h ↦ h.1)⟩⟩
  obtain ⟨⟨⟨hf1, hf2⟩, ⟨hX1, hX2⟩⟩, hi, hr⟩ := hall t ht htt
  exact ⟨hX1, hX2, hi, hr, hf1, hf2⟩

end MockTheta.N77
