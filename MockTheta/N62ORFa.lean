module

public import MockTheta.N47T9
public import MockTheta.N21Z
import Mathlib.Tactic

/-!
# v21 Lemma R2′, first part: `F_a`, `F_b` at `p = −1`

Notation of v21 §1: `p = −e^{−w}` with `ℓ = Re w > 0` (`ρ = |p| = e^{−ℓ}`), and the region
`R = {w : Re w > 0, |Im w| ≤ (Re w)²}` (`n62_o_R`), in which `p → −1` tangentially (the text:
`p = −ρe^{iφ}` with `0 < φ ≤ δ²`, `δ = 1 − ρ`). `F_a(p) = Σ_{n≥1} p^{2n²−n}/(p; p²)_n`,
`F_b(p) = Σ_{n≥1} p^{2n²−3n+1}/(p; p²)_n` (`n21_Fa`, `n21_Fb`).

* `n62_o_factor_ge`, `n62_o_factor_half`: `|1 + e^{−kw}| ≥ 7/6` for `kℓ ≤ 1` and `≥ ½` always
  (for `w ∈ R`, `ℓ ≤ 1`); so `|(p; p²)_n| ≥ (7/6)ⁿ` if `(2n − 1)ℓ ≤ 1` and `≥ 2^{−n}` always;
* `n62_o_Fa_tendsto`, `n62_o_Fb_tendsto`: `F_a(p) → −⅓`, `F_b(p) → ⅓` as `w → 0` in `R`
  (Tannery's theorem with the bound `2·(6/7)^k` for the terms);

The lower bound for the Pochhammer symbol replaces the bound `e^{−0.3/δ}` of the text for the
factors with `kℓ > 1` by `2^{−n}`: in that range `|p|^{2n²−n}` and `|p|^{2n²−3n+1}` are already at
most `e^{−n}`, `e^{1−n}`.
-/

@[expose] public section

open Complex Finset Filter Topology
open scoped QTheory Real

noncomputable section

namespace MockTheta.N62

open MockTheta.N21 MockTheta.N47

/-- The region `R = {w : Re w > 0, |Im w| ≤ (Re w)²}`. -/
def n62_o_R : Set ℂ := {w : ℂ | 0 < w.re ∧ |w.im| ≤ w.re ^ 2}

/-- `p = −e^{−w}`. -/
def n62_o_pw (w : ℂ) : ℂ := -cexp (-w)

lemma n62_o_norm_pw (w : ℂ) : ‖n62_o_pw w‖ = Real.exp (-w.re) := by
  rw [n62_o_pw, norm_neg, Complex.norm_exp, neg_re]

lemma n62_o_pw_odd (w : ℂ) (k : ℕ) :
    n62_o_pw w ^ (2 * k + 1) = -cexp (-(((2 * k + 1 : ℕ) : ℂ) * w)) := by
  have hodd : (-1 : ℂ) ^ (2 * k + 1) = -1 := Odd.neg_one_pow ⟨k, rfl⟩
  rw [n62_o_pw, neg_pow, hodd, ← Complex.exp_nat_mul, mul_neg, neg_one_mul]

lemma n62_o_pw_ne (w : ℂ) : n62_o_pw w ≠ 0 := by
  rw [n62_o_pw, neg_ne_zero]; exact Complex.exp_ne_zero _

lemma n62_o_norm_pw_lt {w : ℂ} (hw : 0 < w.re) : ‖n62_o_pw w‖ < 1 := by
  rw [n62_o_norm_pw]; exact Real.exp_lt_one_iff.2 (by linarith)

/-! ### The factors `1 − p^k = 1 + e^{−kw}`, `k` odd -/

lemma n62_o_exp_one_le_three : Real.exp 1 ≤ 3 := by
  have := Real.exp_one_lt_d9; linarith

lemma n62_o_two_le_exp_one : 2 ≤ Real.exp 1 := by
  have := Real.add_one_le_exp (1 : ℝ); linarith

/-- `|1 + e^{−kw}| ≥ 7/6` for `w ∈ R`, `ℓ = Re w ≤ 1` and `kℓ ≤ 1`. -/
lemma n62_o_factor_ge {w : ℂ} (hw : w ∈ n62_o_R) (hw1 : w.re ≤ 1) {k : ℕ}
    (hk : (k : ℝ) * w.re ≤ 1) : 7 / 6 ≤ ‖1 + cexp (-((k : ℂ) * w))‖ := by
  obtain ⟨hl, hi⟩ := hw
  refine le_trans ?_ (Complex.re_le_norm _)
  rw [add_re, one_re, Complex.exp_re]
  have hre : (-((k : ℂ) * w)).re = -((k : ℝ) * w.re) := by simp
  have him : (-((k : ℂ) * w)).im = -((k : ℝ) * w.im) := by simp
  rw [hre, him, Real.cos_neg]
  have hk0 : (0 : ℝ) ≤ k := Nat.cast_nonneg k
  have h1 : Real.exp (-1) ≤ Real.exp (-((k : ℝ) * w.re)) := Real.exp_le_exp.2 (by linarith)
  have h2 : 1 / 3 ≤ Real.exp (-1) := by
    rw [Real.exp_neg, one_div]
    exact inv_anti₀ (Real.exp_pos 1) n62_o_exp_one_le_three
  have h3 : |(k : ℝ) * w.im| ≤ 1 := by
    rw [abs_mul, abs_of_nonneg hk0]
    calc (k : ℝ) * |w.im| ≤ k * w.re ^ 2 := by gcongr
      _ = (k * w.re) * w.re := by ring
      _ ≤ 1 * 1 := by gcongr
      _ = 1 := by ring
  have h4 : 1 / 2 ≤ Real.cos ((k : ℝ) * w.im) := by
    have := Real.one_sub_sq_div_two_le_cos (x := (k : ℝ) * w.im)
    have h5 : ((k : ℝ) * w.im) ^ 2 ≤ 1 := by
      rw [← sq_abs]; nlinarith [abs_nonneg ((k : ℝ) * w.im)]
    linarith
  have h6 : 1 / 3 * (1 / 2) ≤ Real.exp (-((k : ℝ) * w.re)) * Real.cos ((k : ℝ) * w.im) := by
    apply mul_le_mul (h2.trans h1) h4 (by norm_num) (Real.exp_pos _).le
  linarith

/-- `|1 + e^{−kw}| ≥ ½` for `w ∈ R`, `ℓ ≤ 1`, every `k`. -/
lemma n62_o_factor_half {w : ℂ} (hw : w ∈ n62_o_R) (hw1 : w.re ≤ 1) (k : ℕ) :
    1 / 2 ≤ ‖1 + cexp (-((k : ℂ) * w))‖ := by
  rcases le_or_gt ((k : ℝ) * w.re) 1 with hk | hk
  · have := n62_o_factor_ge hw hw1 hk; linarith
  · have h := norm_sub_norm_le (1 : ℂ) (-cexp (-((k : ℂ) * w)))
    rw [sub_neg_eq_add, norm_one, norm_neg, Complex.norm_exp] at h
    have hre : (-((k : ℂ) * w)).re = -((k : ℝ) * w.re) := by simp
    rw [hre] at h
    have h1 : Real.exp (-((k : ℝ) * w.re)) ≤ Real.exp (-1) := Real.exp_le_exp.2 (by linarith)
    have h2 : Real.exp (-1) ≤ 1 / 2 := by
      rw [Real.exp_neg, one_div]
      exact inv_anti₀ (by norm_num) n62_o_two_le_exp_one
    linarith

/-- `(p; p²)_n = Π_{i<n}(1 + e^{−(2i+1)w})`. -/
lemma n62_o_poch_eq (w : ℂ) (n : ℕ) :
    (n62_o_pw w; n62_o_pw w ^ 2)_n =
      ∏ i ∈ range n, (1 + cexp (-(((2 * i + 1 : ℕ) : ℂ) * w))) := by
  rw [n47_poch_odd]
  refine prod_congr rfl fun i _ ↦ ?_
  rw [n62_o_pw_odd]; ring

/-- `|(p; p²)_n| ≥ 2^{−n}`. -/
lemma n62_o_poch_ge_half {w : ℂ} (hw : w ∈ n62_o_R) (hw1 : w.re ≤ 1) (n : ℕ) :
    (1 / 2 : ℝ) ^ n ≤ ‖(n62_o_pw w; n62_o_pw w ^ 2)_n‖ := by
  rw [n62_o_poch_eq, norm_prod]
  calc (1 / 2 : ℝ) ^ n = ∏ _i ∈ range n, (1 / 2 : ℝ) := by simp
    _ ≤ _ := prod_le_prod₀ (fun _ _ ↦ by norm_num) fun i _ ↦ n62_o_factor_half hw hw1 _

/-- `|(p; p²)_n| ≥ (7/6)ⁿ` if `(2n − 1)ℓ ≤ 1`, written for `n = k + 1`. -/
lemma n62_o_poch_ge {w : ℂ} (hw : w ∈ n62_o_R) (hw1 : w.re ≤ 1) {k : ℕ}
    (hk : (2 * k + 1 : ℝ) * w.re ≤ 1) :
    (7 / 6 : ℝ) ^ (k + 1) ≤ ‖(n62_o_pw w; n62_o_pw w ^ 2)_(k + 1)‖ := by
  rw [n62_o_poch_eq, norm_prod]
  calc (7 / 6 : ℝ) ^ (k + 1) = ∏ _i ∈ range (k + 1), (7 / 6 : ℝ) := by
        rw [prod_const, card_range]
    _ ≤ _ := prod_le_prod₀ (fun _ _ ↦ by norm_num) fun i hi ↦ by
      refine n62_o_factor_ge hw hw1 ?_
      have hi' : (i : ℝ) ≤ k := by exact_mod_cast Nat.lt_succ_iff.1 (mem_range.1 hi)
      push_cast
      have := hw.1
      nlinarith

/-! ### The term bounds -/

lemma n62_o_two_div_e : 2 / Real.exp 1 ≤ 6 / 7 := by
  have := Real.exp_one_gt_d9
  rw [div_le_div_iff₀ (Real.exp_pos 1) (by norm_num)]; linarith

/-- The general bound `|p^e/(p; p²)_{k+1}| ≤ 2·(6/7)^k` when `ℓ·e ≥ k` whenever `(2k+1)ℓ > 1`. -/
lemma n62_o_term_le {w : ℂ} (hw : w ∈ n62_o_R) (hw1 : w.re ≤ 1) (k e : ℕ)
    (he : 1 < (2 * k + 1 : ℝ) * w.re → (k : ℝ) ≤ w.re * e) :
    ‖n62_o_pw w ^ e / (n62_o_pw w; n62_o_pw w ^ 2)_(k + 1)‖ ≤ 2 * (6 / 7 : ℝ) ^ k := by
  have hl := hw.1
  rw [norm_div, norm_pow, n62_o_norm_pw]
  have hpe : Real.exp (-w.re) ^ e = Real.exp (-(w.re * e)) := by
    rw [← Real.exp_nat_mul]; ring_nf
  have hp1 : Real.exp (-w.re) ^ e ≤ 1 := pow_le_one₀ (Real.exp_pos _).le
    (Real.exp_le_one_iff.2 (by linarith))
  have h67 : (0 : ℝ) ≤ (6 / 7) ^ k := by positivity
  rcases le_or_gt ((2 * k + 1 : ℝ) * w.re) 1 with hk | hk
  · have hP := n62_o_poch_ge hw hw1 hk
    have hP0 : 0 < (7 / 6 : ℝ) ^ (k + 1) := by positivity
    rw [div_le_iff₀ (hP0.trans_le hP)]
    have key : (6 / 7 : ℝ) ^ k * (7 / 6) ^ (k + 1) = 7 / 6 := by
      rw [pow_succ, ← mul_assoc, ← mul_pow]; norm_num
    calc Real.exp (-w.re) ^ e ≤ 1 := hp1
      _ ≤ 2 * (6 / 7) ^ k * (7 / 6) ^ (k + 1) := by nlinarith [key]
      _ ≤ 2 * (6 / 7) ^ k * ‖(n62_o_pw w; n62_o_pw w ^ 2)_(k + 1)‖ := by gcongr
  · have hP := n62_o_poch_ge_half hw hw1 (k + 1)
    have hP0 : 0 < (1 / 2 : ℝ) ^ (k + 1) := by positivity
    rw [div_le_iff₀ (hP0.trans_le hP)]
    have h1 : Real.exp (-w.re) ^ e ≤ Real.exp (-(k : ℝ)) := by
      rw [hpe]; exact Real.exp_le_exp.2 (by linarith [he hk])
    have h2 : Real.exp (-(k : ℝ)) = (Real.exp 1)⁻¹ ^ k := by
      rw [← Real.exp_neg, ← Real.exp_nat_mul]; ring_nf
    have h3 : (2 / Real.exp 1) ^ k ≤ (6 / 7 : ℝ) ^ k :=
      pow_le_pow_left₀ (by positivity) n62_o_two_div_e k
    calc Real.exp (-w.re) ^ e ≤ (Real.exp 1)⁻¹ ^ k := h1.trans h2.le
      _ = 2 * (2 / Real.exp 1) ^ k * (1 / 2) ^ (k + 1) := by
          rw [pow_succ, div_eq_mul_inv 2, mul_pow]
          have h22 : (2 : ℝ) ^ k * (1 / 2) ^ k = 1 := by rw [← mul_pow]; norm_num
          calc (Real.exp 1)⁻¹ ^ k = (2 ^ k * (1 / 2) ^ k) * (Real.exp 1)⁻¹ ^ k := by
                rw [h22, one_mul]
            _ = _ := by ring
      _ ≤ 2 * (6 / 7) ^ k * (1 / 2) ^ (k + 1) := by gcongr
      _ ≤ 2 * (6 / 7) ^ k * ‖(n62_o_pw w; n62_o_pw w ^ 2)_(k + 1)‖ := by gcongr

/-! ### The limits of `F_a`, `F_b` -/

lemma n62_o_tendsto_pw : Tendsto n62_o_pw (𝓝 0) (𝓝 (-1)) := by
  have : Continuous n62_o_pw := by unfold n62_o_pw; fun_prop
  simpa [n62_o_pw] using this.tendsto 0

lemma n62_o_ev_R : ∀ᶠ w in 𝓝[n62_o_R] (0 : ℂ), w ∈ n62_o_R ∧ w.re ≤ 1 := by
  have h1 : ∀ᶠ w in 𝓝 (0 : ℂ), w.re < 1 := by
    have : Continuous fun w : ℂ ↦ w.re := continuous_re
    exact this.continuousAt.eventually (gt_mem_nhds (by simp : (0 : ℂ).re < 1))
  filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds h1] with w hw h
  exact ⟨hw, h.le⟩

/-- The terms `p^e/(p; p²)_{k+1}` are continuous at `p = −1`. -/
lemma n62_o_term_tendsto (k e : ℕ) :
    Tendsto (fun w ↦ n62_o_pw w ^ e / (n62_o_pw w; n62_o_pw w ^ 2)_(k + 1)) (𝓝 0)
      (𝓝 ((-1) ^ e / 2 ^ (k + 1))) := by
  have hv : ∏ i ∈ range (k + 1), (1 - (-1 : ℂ) ^ (2 * i + 1)) = 2 ^ (k + 1) := by
    have : ∀ i : ℕ, (1 : ℂ) - (-1) ^ (2 * i + 1) = 2 := fun i ↦ by
      rw [pow_succ, pow_mul]; norm_num
    simp [this]
  have hne : ∏ i ∈ range (k + 1), (1 - (-1 : ℂ) ^ (2 * i + 1)) ≠ 0 := by
    rw [hv]; exact pow_ne_zero _ two_ne_zero
  have hca : ContinuousAt (fun p : ℂ ↦ p ^ e / ∏ i ∈ range (k + 1), (1 - p ^ (2 * i + 1)))
      (-1) := by
    exact ContinuousAt.div (f := fun p : ℂ ↦ p ^ e)
      (g := fun p : ℂ ↦ ∏ i ∈ range (k + 1), (1 - p ^ (2 * i + 1))) (by fun_prop) (by fun_prop) hne
  have := hca.tendsto.comp n62_o_tendsto_pw
  rw [hv] at this
  refine this.congr fun w ↦ ?_
  simp only [Function.comp_apply, n47_poch_odd]

/-- **`F_a(p) → −⅓`** as `w → 0` in `R`. -/
theorem n62_o_Fa_tendsto :
    Tendsto (fun w ↦ n21_Fa (n62_o_pw w)) (𝓝[n62_o_R] 0) (𝓝 (-(1 / 3))) := by
  have hval : ∑' k : ℕ, (-1 : ℂ) ^ (2 * k ^ 2 + 3 * k + 1) / 2 ^ (k + 1) = -(1 / 3) := by
    have e : ∀ k : ℕ, (-1 : ℂ) ^ (2 * k ^ 2 + 3 * k + 1) / 2 ^ (k + 1) =
        (-(1 / 2)) * (-(1 / 2)) ^ k := fun k ↦ by
      have : 2 * k ^ 2 + 3 * k + 1 = 2 * (k ^ 2 + k) + (k + 1) := by ring
      rw [this, pow_add, pow_mul, neg_one_sq, one_pow, one_mul, div_eq_mul_inv, ← inv_pow,
        ← mul_pow, pow_succ]
      ring
    simp_rw [e]
    rw [tsum_mul_left, tsum_geometric_of_norm_lt_one (by norm_num)]
    norm_num
  rw [← hval]
  refine tendsto_tsum_of_dominated_convergence (bound := fun k ↦ 2 * (6 / 7 : ℝ) ^ k)
    ((summable_geometric_of_lt_one (by norm_num) (by norm_num)).mul_left 2)
    (fun k ↦ (n62_o_term_tendsto k _).mono_left nhdsWithin_le_nhds) ?_
  filter_upwards [n62_o_ev_R] with w ⟨hw, hw1⟩ k
  refine n62_o_term_le hw hw1 k _ fun hk ↦ ?_
  have hl := hw.1
  push_cast
  have hk0 : (0 : ℝ) ≤ k := Nat.cast_nonneg k
  nlinarith

/-- **`F_b(p) → ⅓`** as `w → 0` in `R`. -/
theorem n62_o_Fb_tendsto :
    Tendsto (fun w ↦ n21_Fb (n62_o_pw w)) (𝓝[n62_o_R] 0) (𝓝 (1 / 3)) := by
  have hval : ∑' k : ℕ, (-1 : ℂ) ^ (2 * k ^ 2 + k) / 2 ^ (k + 1) = 1 / 3 := by
    have e : ∀ k : ℕ, (-1 : ℂ) ^ (2 * k ^ 2 + k) / 2 ^ (k + 1) =
        (1 / 2) * (-(1 / 2)) ^ k := fun k ↦ by
      have h1 : (-1 : ℂ) ^ (2 * k ^ 2 + k) = (-1) ^ k := by
        rw [pow_add, pow_mul, neg_one_sq, one_pow, one_mul]
      rw [h1, show (-(1 / 2 : ℂ)) = (-1) / 2 by ring, div_pow, pow_succ]
      ring
    simp_rw [e]
    rw [tsum_mul_left, tsum_geometric_of_norm_lt_one (by norm_num)]
    norm_num
  rw [← hval]
  refine tendsto_tsum_of_dominated_convergence (bound := fun k ↦ 2 * (6 / 7 : ℝ) ^ k)
    ((summable_geometric_of_lt_one (by norm_num) (by norm_num)).mul_left 2)
    (fun k ↦ (n62_o_term_tendsto k _).mono_left nhdsWithin_le_nhds) ?_
  filter_upwards [n62_o_ev_R] with w ⟨hw, hw1⟩ k
  refine n62_o_term_le hw hw1 k _ fun hk ↦ ?_
  have hl := hw.1
  push_cast
  have hk0 : (0 : ℝ) ≤ k := Nat.cast_nonneg k
  nlinarith

end MockTheta.N62
