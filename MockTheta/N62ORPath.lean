module

public import MockTheta.N62ORFa
public import QSeries.Analytic.PsiNegExp
public import QSeries.Analytic.RootOfUnityLower
import Mathlib.Tactic

/-!
# v21 Lemma R2′, second part: `ψ·P_± → 0` at `p = −1`, and the path

Notation as in `N62ORFa.lean`: `p = −e^{−w}`, `ℓ = Re w`, `w → 0` in `R`.

* `n62_o_series_le`: for `|p| = e^{−ℓ} < 1` and exponents `e(k) ≥ k`,
  `|Σ_k p^{e(k)}/(p²; p²)_k| ≤ (1 − e^{−ℓ})^{−1}·e^{π²/(12ℓ)}` (the text: the Rogers–Ramanujan
  bound `2δ^{−2}e^{π²/(30δ)}`; here `|(p²; p²)_k| ≥ (Q; Q)_∞ ≥ e^{−π²/(6·2ℓ)}`, `Q = e^{−2ℓ}`,
  `QSeries.Analytic.norm_qPochhammerInf_self_ge`, which suffices);
* `n62_o_psi_series_tendsto`: `ψ(p)·Σ_k p^{e(k)}/(p²; p²)_k → 0` as `w → 0` in `R`, from
  `|ψ(p)| ≤ K ℓ^{−1/2} e^{−π²ℓ/(8|w|²)}` (`QSeries.Analytic.exists_norm_psi_neg_exp_le`, the theta
  transformation of the text) and `π²/10 > π²/12`;
* `n62_o_p_path`, `n62_o_w_tendsto`: on the path `x = 1/X + iε` (`X` odd), `p = e^{−πi/x} = −e^{−w}`
  with `w = λ − iφ`, `λ = πεX²/(1 + ε²X²)`, `φ = πε²X³/(1 + ε²X²)`, and `w → 0` in `R` as
  `ε → 0⁺` (`φ = λ·εX ≤ λ²`).
-/

@[expose] public section

open Complex Finset Filter Topology
open scoped QTheory Real

noncomputable section

namespace MockTheta.N62

open MockTheta.N21 MockTheta.N47 QSeries.Analytic QSeries.Modular

/-! ### The bound for `P_±` -/

lemma n62_o_qPoch_ofReal (r : ℝ) (n : ℕ) : ((r : ℂ); (r : ℂ))_n = (((r; r)_n : ℝ) : ℂ) := by
  unfold qPochhammer; push_cast; rfl

/-- `‖(r; r)_∞‖` over `ℂ` is the real `(r; r)_∞`. -/
lemma n62_o_norm_qPochInf_real {r : ℝ} (h0 : 0 ≤ r) (h1 : r < 1) :
    ‖((r : ℂ); (r : ℂ))_∞‖ = (r; r)_∞ := by
  have hc : ‖(r : ℂ)‖ < 1 := by rwa [Complex.norm_real, Real.norm_of_nonneg h0]
  have hr : ‖r‖ < 1 := by rwa [Real.norm_of_nonneg h0]
  have t1 := (tendsto_qPochhammer_qPochhammerInf (r : ℂ) hc).norm
  have t2 := tendsto_qPochhammer_qPochhammerInf r hr
  refine tendsto_nhds_unique t1 (t2.congr fun n ↦ ?_)
  rw [n62_o_qPoch_ofReal, Complex.norm_real,
    Real.norm_of_nonneg (qPochhammer_real_mem h0 h1.le h0 h1.le n).1]

/-- `|Σ_k p^{e(k)}/(p²; p²)_k| ≤ (1 − e^{−ℓ})^{−1}·e^{π²/(12ℓ)}` for `|p| = e^{−ℓ}`, `e(k) ≥ k`. -/
lemma n62_o_series_le {w : ℂ} (hw : 0 < w.re) (e : ℕ → ℕ) (he : ∀ k, k ≤ e k) :
    ‖∑' k : ℕ, n62_o_pw w ^ e k / (n62_o_pw w ^ 2; n62_o_pw w ^ 2)_k‖ ≤
      (1 - Real.exp (-w.re))⁻¹ * Real.exp (π ^ 2 / (12 * w.re)) := by
  have hpi := Real.pi_pos
  set p := n62_o_pw w
  set ρ := Real.exp (-w.re) with hρ
  have hpn : ‖p‖ = ρ := n62_o_norm_pw w
  have hρ0 : 0 < ρ := Real.exp_pos _
  have hρ1 : ρ < 1 := Real.exp_lt_one_iff.2 (by linarith)
  set Q : ℝ := Real.exp (-(2 * w.re)) with hQ
  have hQ0 : 0 ≤ Q := (Real.exp_pos _).le
  have hQ1 : Q < 1 := Real.exp_lt_one_iff.2 (by linarith)
  have hp2 : ‖p ^ 2‖ = Q := by
    rw [norm_pow, hpn, hρ, hQ, ← Real.exp_nat_mul]; push_cast; ring_nf
  have hp2l : ‖p ^ 2‖ < 1 := by rw [hp2]; exact hQ1
  set A : ℝ := (Q; Q)_∞ with hA
  -- `A ≥ e^{−π²/(12ℓ)}`
  have hAge : Real.exp (-(π ^ 2 / (12 * w.re))) ≤ A := by
    have h := norm_qPochhammerInf_self_ge (m := 1) one_pos IsPrimitiveRoot.one
      (t := 2 * w.re) (by linarith)
    simp only [rootGapConst, ↓reduceIte, zero_mul, add_zero, one_mul, Nat.cast_one, one_pow]
      at h
    rw [hA, ← n62_o_norm_qPochInf_real hQ0 hQ1]
    refine le_trans (le_of_eq ?_) h
    congr 2; ring
  have hA0 : 0 < A := (Real.exp_pos _).trans_le hAge
  -- the terms
  have hterm : ∀ k, ‖p ^ e k / (p ^ 2; p ^ 2)_k‖ ≤ ρ ^ k / A := fun k ↦ by
    rw [norm_div, norm_pow, hpn]
    have h1 : A ≤ ‖(p ^ 2; p ^ 2)_k‖ := by
      have := norm_qPochhammer_ge_of_norm_le hp2l (le_refl ‖p ^ 2‖) k
      rw [hp2] at this
      exact (qPochhammerInf_le_qPochhammer_real hQ0 hQ1 k).trans this
    have h2 : ρ ^ e k ≤ ρ ^ k := pow_le_pow_of_le_one hρ0.le hρ1.le (he k)
    calc ρ ^ e k / ‖(p ^ 2; p ^ 2)_k‖ ≤ ρ ^ k / ‖(p ^ 2; p ^ 2)_k‖ := by gcongr
      _ ≤ ρ ^ k / A := by gcongr
  have hs := (hasSum_geometric_of_lt_one hρ0.le hρ1).div_const A
  have hinv : A⁻¹ ≤ Real.exp (π ^ 2 / (12 * w.re)) := by
    rw [inv_le_comm₀ hA0 (Real.exp_pos _), ← Real.exp_neg]; exact hAge
  have h1ρ : 0 < 1 - ρ := by linarith
  refine (tsum_of_norm_bounded hs hterm).trans ?_
  rw [div_eq_mul_inv, ← one_div, one_div]
  gcongr

/-! ### `ψ·P_± → 0` -/

lemma n62_o_exp_neg_le {y : ℝ} (hy : 0 < y) : Real.exp (-y) ≤ 6 / y ^ 3 := by
  have h := Real.pow_div_factorial_le_exp y hy.le 3
  rw [Real.exp_neg, inv_le_comm₀ (Real.exp_pos _) (by positivity), inv_div]
  norm_num [Nat.factorial] at h
  linarith

/-- `|ψ(p)·Σ_k p^{e(k)}/(p²; p²)_k| ≤ C·ℓ` for `w ∈ R`, `ℓ ≤ 1/2`. -/
lemma n62_o_psi_series_le : ∃ C : ℝ, ∀ w ∈ n62_o_R, w.re ≤ 1 / 2 → ∀ (e : ℕ → ℕ),
    (∀ k, k ≤ e k) →
    ‖(∑' n : ℕ, n62_o_pw w ^ (n * (n + 1) / 2)) *
      ∑' k : ℕ, n62_o_pw w ^ e k / (n62_o_pw w ^ 2; n62_o_pw w ^ 2)_k‖ ≤ C * w.re := by
  have hpi := Real.pi_pos
  obtain ⟨K, hK⟩ := exists_norm_psi_neg_exp_le
  refine ⟨|K| * 2 * 6 / (π ^ 2 / 60) ^ 3, fun w hw hw2 e he ↦ ?_⟩
  obtain ⟨hl, hi⟩ := hw
  set l := w.re with hldef
  have hn2 : ‖w‖ ^ 2 ≤ 5 / 4 * l ^ 2 := by
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
    have : w.im ^ 2 ≤ l ^ 4 := by
      have := sq_le_sq' (neg_le_of_abs_le hi) (le_of_abs_le hi); nlinarith
    have hre2 : w.re * w.re = l ^ 2 := by rw [hldef]; ring
    have him2 : w.im * w.im = w.im ^ 2 := by ring
    have hl2 : l ^ 2 ≤ 1 / 4 := by nlinarith
    have h4 : l ^ 4 ≤ l ^ 2 / 4 := by nlinarith [mul_le_mul_of_nonneg_left hl2 (sq_nonneg l)]
    linarith
  have hnl : l ≤ ‖w‖ := (le_abs_self _).trans (Complex.abs_re_le_norm w)
  have hn1 : ‖w‖ ≤ 1 := by
    have : ‖w‖ ^ 2 ≤ 1 := by nlinarith
    nlinarith [norm_nonneg w]
  have hcond : 2 * ‖w‖ ^ 2 ≤ π * l := by
    nlinarith [Real.pi_gt_three, mul_le_mul_of_nonneg_left hw2 hl.le]
  have hψ := hK w hl hn1 hcond
  have hP := n62_o_series_le hl e he
  have hw0 : 0 < ‖w‖ := hl.trans_le hnl
  -- the exponent
  have hex : -(π ^ 2 * l / (8 * ‖w‖ ^ 2)) ≤ -(π ^ 2 / (10 * l)) := by
    rw [neg_le_neg_iff, div_le_div_iff₀ (by positivity) (by positivity)]
    have h8 : 8 * ‖w‖ ^ 2 ≤ 10 * l ^ 2 := by linarith
    have := mul_le_mul_of_nonneg_left h8 (sq_nonneg π)
    nlinarith
  have hrp : l ^ (-(1 / 2 : ℝ)) ≤ 1 / l := by
    rw [Real.rpow_neg hl.le, one_div l]
    apply inv_anti₀ hl
    calc l = l ^ (1 : ℝ) := (Real.rpow_one l).symm
      _ ≤ l ^ (1 / 2 : ℝ) := Real.rpow_le_rpow_of_exponent_ge hl (by linarith) (by norm_num)
  have h1e : (1 - Real.exp (-l))⁻¹ ≤ 2 / l := by
    rw [inv_le_comm₀ (by have := Real.exp_lt_one_iff.2 (by linarith : -l < 0); linarith)
      (by positivity)]
    have := n47_one_sub_exp_neg_ge hl.le (by linarith)
    rw [inv_div]; linarith
  have hy := n62_o_exp_neg_le (y := π ^ 2 / (60 * l)) (by positivity)
  have hcomb : Real.exp (-(π ^ 2 / (10 * l))) * Real.exp (π ^ 2 / (12 * l)) =
      Real.exp (-(π ^ 2 / (60 * l))) := by
    rw [← Real.exp_add]; congr 1; field_simp; ring
  rw [norm_mul]
  have hψ' : ‖∑' n : ℕ, n62_o_pw w ^ (n * (n + 1) / 2)‖ ≤
      |K| * (1 / l) * Real.exp (-(π ^ 2 / (10 * l))) := by
    refine hψ.trans ?_
    have := Real.exp_le_exp.2 hex
    have h0 : 0 ≤ l ^ (-(1 / 2 : ℝ)) := Real.rpow_nonneg hl.le _
    calc K * l ^ (-(1 / 2 : ℝ)) * Real.exp (-(π ^ 2 * l / (8 * ‖w‖ ^ 2))) ≤
        |K| * l ^ (-(1 / 2 : ℝ)) * Real.exp (-(π ^ 2 * l / (8 * ‖w‖ ^ 2))) := by
          gcongr; exact le_abs_self K
      _ ≤ |K| * (1 / l) * Real.exp (-(π ^ 2 / (10 * l))) := by gcongr
  calc ‖∑' n : ℕ, n62_o_pw w ^ (n * (n + 1) / 2)‖ *
        ‖∑' k : ℕ, n62_o_pw w ^ e k / (n62_o_pw w ^ 2; n62_o_pw w ^ 2)_k‖
      ≤ (|K| * (1 / l) * Real.exp (-(π ^ 2 / (10 * l)))) *
        ((1 - Real.exp (-l))⁻¹ * Real.exp (π ^ 2 / (12 * l))) :=
        mul_le_mul hψ' hP (norm_nonneg _) (by positivity)
    _ ≤ (|K| * (1 / l) * Real.exp (-(π ^ 2 / (10 * l)))) *
        (2 / l * Real.exp (π ^ 2 / (12 * l))) := by gcongr
    _ = |K| * 2 / l ^ 2 * Real.exp (-(π ^ 2 / (60 * l))) := by
        rw [← hcomb]; field_simp
    _ ≤ |K| * 2 / l ^ 2 * (6 / (π ^ 2 / (60 * l)) ^ 3) := by gcongr
    _ = |K| * 2 * 6 / (π ^ 2 / 60) ^ 3 * l := by field_simp

/-- **`ψ(p)·Σ_k p^{e(k)}/(p²; p²)_k → 0`** as `w → 0` in `R`, for exponents `e(k) ≥ k`. -/
theorem n62_o_psi_series_tendsto (e : ℕ → ℕ) (he : ∀ k, k ≤ e k) :
    Tendsto (fun w ↦ (∑' n : ℕ, n62_o_pw w ^ (n * (n + 1) / 2)) *
      ∑' k : ℕ, n62_o_pw w ^ e k / (n62_o_pw w ^ 2; n62_o_pw w ^ 2)_k) (𝓝[n62_o_R] 0)
      (𝓝 0) := by
  obtain ⟨C, hC⟩ := n62_o_psi_series_le
  have hre : Tendsto (fun w : ℂ ↦ C * w.re) (𝓝[n62_o_R] 0) (𝓝 0) := by
    have : Continuous fun w : ℂ ↦ C * w.re := by fun_prop
    simpa using (this.tendsto 0).mono_left nhdsWithin_le_nhds
  have h2 : ∀ᶠ w in 𝓝[n62_o_R] (0 : ℂ), w ∈ n62_o_R ∧ w.re ≤ 1 / 2 := by
    have h1 : ∀ᶠ w in 𝓝 (0 : ℂ), w.re < 1 / 2 :=
      continuous_re.continuousAt.eventually (gt_mem_nhds (by simp))
    filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds h1] with w hw h
    exact ⟨hw, h.le⟩
  refine squeeze_zero_norm' ?_ hre
  filter_upwards [h2] with w ⟨hw, hw2⟩
  exact hC w hw hw2 e he

/-! ### The path -/

/-- `w = λ − iφ` on the path `x = 1/X + iε`. -/
def n62_o_wpath (X : ℕ) (ε : ℝ) : ℂ :=
  ((π * ε * X ^ 2 / (1 + ε ^ 2 * X ^ 2) : ℝ) : ℂ) -
    ((π * ε ^ 2 * X ^ 3 / (1 + ε ^ 2 * X ^ 2) : ℝ) : ℂ) * I

/-- On the path `x = 1/X + iε`, `X` odd: `p = e^{−πi/x} = −e^{−w}`. -/
lemma n62_o_p_path {X : ℕ} (hX : Odd X) (ε : ℝ) :
    n21_p (n47_xe (1 / X) ε) = n62_o_pw (n62_o_wpath X ε) := by
  obtain ⟨m, hm⟩ := hX
  have hXm : (X : ℝ) = 2 * m + 1 := by rw [hm]; push_cast; ring
  have hX0 : (0 : ℝ) < X := by rw [hXm]; positivity
  have hD0 : 0 < 1 + ε ^ 2 * (X : ℝ) ^ 2 := by positivity
  have hx0 : n47_xe (1 / X) ε ≠ 0 := fun h ↦ by
    have := congrArg Complex.re h
    simp only [n47_xe_re, zero_re] at this
    have : 0 < 1 / (X : ℝ) := by positivity
    linarith
  have key : 2 * π * I * (-1 / n47_xe (1 / X) ε / 2) =
      -n62_o_wpath X ε + ((-(m : ℤ) : ℤ) : ℂ) * (2 * π * I) + (-(π * I)) := by
    have e1 : 2 * π * I * (-1 / n47_xe (1 / X) ε / 2) = -(π * I) / n47_xe (1 / X) ε := by
      field_simp
    rw [e1, div_eq_iff hx0]
    simp only [n62_o_wpath]
    set L : ℝ := π * ε * X ^ 2 / (1 + ε ^ 2 * X ^ 2) with hL
    set φ : ℝ := π * ε ^ 2 * X ^ 3 / (1 + ε ^ 2 * X ^ 2) with hφ
    apply Complex.ext
    · simp [n47_xe]
      rw [hL, hφ]
      field_simp
      rw [hXm]; ring
    · simp [n47_xe]
      rw [hL, hφ]
      field_simp
      rw [hXm]; ring
  simp only [n21_p, qOf]
  rw [key, Complex.exp_add, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one,
    Complex.exp_neg (π * I), Complex.exp_pi_mul_I, n62_o_pw]
  ring

/-- On the path, `w → 0` inside `R` as `ε → 0⁺`. -/
lemma n62_o_w_tendsto {X : ℕ} (hX : Odd X) :
    Tendsto (n62_o_wpath X) (𝓝[>] 0) (𝓝[n62_o_R] 0) := by
  have hpi := Real.pi_pos
  have hX1 : (1 : ℝ) ≤ X := by exact_mod_cast hX.pos
  refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
  · have : Continuous (n62_o_wpath X) := by
      unfold n62_o_wpath
      refine Continuous.sub ?_ ?_
      · refine continuous_ofReal.comp (Continuous.div (by fun_prop) (by fun_prop) fun ε ↦ ?_)
        positivity
      · refine Continuous.mul (continuous_ofReal.comp
          (Continuous.div (by fun_prop) (by fun_prop) fun ε ↦ ?_)) continuous_const
        positivity
    have h := this.tendsto 0
    simp only [n62_o_wpath, mul_zero, zero_mul, zero_div, ofReal_zero, sub_zero, ne_eq,
      OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow] at h
    exact h.mono_left nhdsWithin_le_nhds
  · have c1 : (0 : ℝ) < 1 / X := by positivity
    filter_upwards [n47_ev_pos, n47_ev_lt c1] with ε hε h1
    have hεX : ε * X < 1 := by
      have := (lt_div_iff₀ (by positivity : (0 : ℝ) < X)).1 h1; linarith
    set D : ℝ := 1 + ε ^ 2 * X ^ 2 with hD
    have hD0 : 0 < D := by positivity
    have hre : (n62_o_wpath X ε).re = π * ε * X ^ 2 / D := by
      simp only [n62_o_wpath, Complex.sub_re, Complex.mul_re, Complex.ofReal_re,
        Complex.ofReal_im, Complex.I_re, Complex.I_im, hD]
      ring
    have him : (n62_o_wpath X ε).im = -(π * ε ^ 2 * X ^ 3 / D) := by
      simp only [n62_o_wpath, Complex.sub_im, Complex.mul_im, Complex.ofReal_re,
        Complex.ofReal_im, Complex.I_re, Complex.I_im, hD]
      ring
    refine ⟨by rw [hre]; positivity, ?_⟩
    rw [hre, him, abs_neg, abs_of_nonneg (by positivity), div_pow,
      div_le_div_iff₀ hD0 (by positivity)]
    have hD2 : D ≤ π * X := by
      have h0 : 0 < ε * X := by positivity
      have : ε ^ 2 * X ^ 2 < 1 := by nlinarith
      nlinarith [Real.pi_gt_three]
    have h0 : 0 ≤ π * ε ^ 2 * X ^ 3 := by positivity
    calc π * ε ^ 2 * X ^ 3 * D ^ 2 = (π * ε ^ 2 * X ^ 3) * D * D := by ring
      _ ≤ (π * ε ^ 2 * X ^ 3) * D * (π * X) := by gcongr
      _ = (π * ε * X ^ 2) ^ 2 * D := by ring

end MockTheta.N62
