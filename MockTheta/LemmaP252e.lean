module

public import MockTheta.LemmaP252c
public import MockTheta.LemmaP252d
import Mathlib.Tactic

/-!
# v213 Lemma P252, part 5: the amplitude near the saddle

For `μ = μ* + v`, `x = e^{−μ} = (1 − w₀)e^{−v}`:
`𝒢(μ, h) = e^{g(v)}·e^{Σ_m q_m(x)h^m}·e^{−R}/(Q̃; Q̃)_∞`
with `g(v) = −μ/4 − ½log(1 − x)` (Lemma P191 with `τ = h/2`), so
`𝒢(μ* + v, h) = Σ_{k<K} 𝔞_k(v)h^k + O(h^K)` uniformly for `|v| ≤ μ*/4`.
-/

@[expose] public section

open Complex Real Set Filter Topology MeasureTheory

noncomputable section

namespace MockTheta.V213.P252

open MockTheta.V190 MockTheta.V213 MockTheta.V213.P251

variable {w0 : ℝ}

/-! ### The exponent `Σ_m q_m(x)h^m` -/

/-- The truncation `Σ_{m<2N} q_m(w)z^m`. -/
def QG (N : ℕ) (w z : ℂ) : ℂ := ∑ m ∈ Finset.range (2 * N), qg w m * z ^ m

lemma qg_zero (w : ℂ) : qg w 0 = 0 := by simp [qg]

lemma qg_even (w : ℂ) (j : ℕ) : qg w (2 * j) = 0 := by
  have e1 : 2 * j ≠ 1 := by omega
  have e2 : 2 * j % 2 ≠ 1 := by omega
  simp only [qg, e1, e2, ite_false]; ring

lemma qg_odd (w : ℂ) (j : ℕ) : qg w (2 * j + 1) = (if j = 0 then -1 / 24 else 0) +
    -bc (j + 1) * Lneg (2 * j) w := by
  have e1 : (2 * j + 1 = 1) ↔ j = 0 := by omega
  have e2 : (2 * j + 1) % 2 = 1 := by omega
  have e3 : (2 * j + 1 + 1) / 2 = j + 1 := by omega
  have e4 : 2 * j + 1 - 1 = 2 * j := by omega
  simp only [qg, e1, e2, e3, e4, ite_true]

lemma QG_eq (K : ℕ) (w z : ℂ) : QG (K + 1) w z = -z / 24 -
    ∑ j ∈ Finset.range (K + 1), bc (j + 1) * z ^ (2 * j + 1) * Lneg (2 * j) w := by
  rw [QG, sum_range_two_mul]
  simp only [qg_even, qg_odd, zero_mul, zero_add]
  have e : ∀ j ∈ Finset.range (K + 1), ((if j = 0 then (-1 / 24 : ℂ) else 0) +
      -bc (j + 1) * Lneg (2 * j) w) * z ^ (2 * j + 1) =
      (if j = 0 then -z / 24 else 0) - bc (j + 1) * z ^ (2 * j + 1) * Lneg (2 * j) w :=
    fun j _ ↦ by split_ifs with hj <;> simp [hj] <;> ring
  rw [Finset.sum_congr rfl e, Finset.sum_sub_distrib, Finset.sum_ite_eq' (Finset.range (K + 1)) 0,
    ite_eq_left (Finset.mem_range.2 (Nat.succ_pos K))]

lemma iteratedDeriv_expQG (N : ℕ) (w : ℂ) {k : ℕ} (hk : k < 2 * N) :
    iteratedDeriv k (fun z ↦ cexp (QG N w z)) 0 = k.factorial * eRec (qg w) k := by
  have h := iteratedDeriv_exp (Q := QG N w) (by unfold QG; fun_prop)
    (q := fun m ↦ if m < 2 * N then qg w m else 0) (fun k ↦ iteratedDeriv_poly _ _ k)
    (by split_ifs <;> simp [qg_zero]) k
  rw [h, eRec_congr k fun m hm ↦ ite_eq_left (show m < 2 * N by omega)]

/-! ### The phase and the amplitude in `v = μ − μ*` -/

/-- `x₀ = 1 − w₀`. -/
def x0c (w0 : ℝ) : ℂ := ((1 - w0 : ℝ) : ℂ)

/-- `g(v) = −(μ* + v)/4 − ½·log(1 − x₀e^{−v})`. -/
def gA (w0 : ℝ) (v : ℂ) : ℂ := -(μs w0 + v) / 4 - Complex.log (1 - x0c w0 * cexp (-v)) / 2

/-- `𝔞_k(v) = e^{g(v)}·e_k(q(x₀e^{−v}))`. -/
def aq (w0 : ℝ) (k : ℕ) (v : ℂ) : ℂ := cexp (gA w0 v) * eRec (qg (x0c w0 * cexp (-v))) k

lemma cexp_μs_add (hw1 : w0 < 1) (v : ℂ) :
    cexp (-((μs w0 : ℂ) + v)) = x0c w0 * cexp (-v) := by
  rw [neg_add, Complex.exp_add, x0c, ← exp_neg_μs hw1, ofReal_exp, ofReal_neg]

lemma x_real (v : ℝ) : x0c w0 * cexp (-(v : ℂ)) = (((1 - w0) * Real.exp (-v) : ℝ) : ℂ) := by
  rw [x0c, ofReal_mul, ofReal_exp, ofReal_neg]

/-- `𝒢(μ* + v, h) = e^{g(v)}·e^{Q(x, h)}·e^{−R}/(Q̃; Q̃)_∞`. -/
lemma Gq_eq (hw1 : w0 < 1) {h : ℝ} (hh : 0 < h) (K : ℕ) {v : ℂ}
    (hx : ‖x0c w0 * cexp (-v)‖ < 1) :
    Gq h (μs w0 + v) = cexp (gA w0 v) * cexp (QG (K + 1) (x0c w0 * cexp (-v)) h) *
      cexp (-RK (K + 2) (x0c w0 * cexp (-v)) ((h : ℂ) / 2)) * (Qt h)⁻¹ := by
  set x := x0c w0 * cexp (-v)
  have hτ : ((h : ℂ) / 2) ∈ V189.Sec := by
    have e1 : ((h : ℂ) / 2).re = h / 2 := by rw [Complex.div_ofNat_re, ofReal_re]
    have e2 : ((h : ℂ) / 2).im = 0 := by rw [Complex.div_ofNat_im, ofReal_im, zero_div]
    refine ⟨?_, ?_⟩
    · rw [e1]; positivity
    · rw [e1, e2, abs_zero]; positivity
  have hhc : (h : ℂ) ≠ 0 := ofReal_ne_zero.2 hh.ne'
  have hR : V189.Rrem x ((h : ℂ) / 2) = ∑ j ∈ Finset.range (K + 1),
      bc (j + 1) * (2 * ((h : ℂ) / 2)) ^ (2 * j + 1) * Lneg (2 * j) x +
        RK (K + 2) x ((h : ℂ) / 2) := by
    simp only [RK, show K + 2 - 1 = K + 1 by omega]; ring
  rw [Gq, cexp_μs_add hw1, V189.logPoch_formula hτ hx, hR, QG_eq, gA, div_eq_mul_inv,
    ← Complex.exp_add, ← Complex.exp_add]
  congr 2
  simp only [show 2 * ((h : ℂ) / 2) = h by ring]
  field_simp
  ring

/-! ### Bounds for `|v| ≤ μ*/4` -/

/-- `ρ = (1 − w₀)e^{μ*/4} = e^{−3μ*/4}`, the largest `x`. -/
def ρq (w0 : ℝ) : ℝ := (1 - w0) * Real.exp (δ0 w0)

lemma ρq_pos (hw1 : w0 < 1) : 0 < ρq w0 := mul_pos (by linarith) (Real.exp_pos _)

lemma ρq_lt (hw : 0 < w0) (hw1 : w0 < 1) : ρq w0 < 1 := by
  rw [ρq, δ0_eq hw hw1, ← exp_neg_μs hw1, ← Real.exp_add]
  exact Real.exp_lt_one_iff.2 (by linarith [μs_pos hw hw1])

lemma x_bounds (hw1 : w0 < 1) {v : ℝ} (hv : |v| ≤ δ0 w0) :
    0 < (1 - w0) * Real.exp (-v) ∧ (1 - w0) * Real.exp (-v) ≤ ρq w0 := by
  refine ⟨mul_pos (by linarith) (Real.exp_pos _), ?_⟩
  exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 (by linarith [neg_abs_le v]))
    (by linarith)

lemma norm_x_le (hw1 : w0 < 1) {v : ℝ} (hv : |v| ≤ δ0 w0) :
    ‖x0c w0 * cexp (-(v : ℂ))‖ ≤ ρq w0 := by
  obtain ⟨h0, h1⟩ := x_bounds hw1 hv
  rw [x_real, Complex.norm_real, Real.norm_eq_abs, abs_of_pos h0]; exact h1

lemma one_sub_x_ge (hw1 : w0 < 1) {v : ℝ} (hv : |v| ≤ δ0 w0) :
    1 - ρq w0 ≤ ‖1 - x0c w0 * cexp (-(v : ℂ))‖ := by
  have := norm_sub_norm_le (1 : ℂ) (x0c w0 * cexp (-(v : ℂ)))
  rw [norm_one] at this
  linarith [norm_x_le hw1 hv]

/-- The bound of `Li_{−n}` for `x ≤ ρ`. -/
def LBq (w0 : ℝ) (n : ℕ) : ℝ := ∑ i ∈ Finset.range (n + 1),
  (ρq w0 / (1 - ρq w0)) ^ (i + 1) * ‖DN i (fun x ↦ x ^ n) 1‖

lemma norm_Lneg_le_q (hw : 0 < w0) (hw1 : w0 < 1) (n : ℕ) {v : ℝ} (hv : |v| ≤ δ0 w0) :
    ‖Lneg n (x0c w0 * cexp (-(v : ℂ)))‖ ≤ LBq w0 n := by
  have hρ := ρq_lt hw hw1
  have hy : ‖x0c w0 * cexp (-(v : ℂ)) / (1 - x0c w0 * cexp (-(v : ℂ)))‖ ≤
      ρq w0 / (1 - ρq w0) := by
    rw [norm_div]
    exact div_le_div₀ (ρq_pos hw1).le (norm_x_le hw1 hv) (by linarith)
      (one_sub_x_ge hw1 hv)
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ ↦ ?_)
  rw [norm_mul, norm_pow]
  gcongr

lemma LBq_nonneg (hw : 0 < w0) (hw1 : w0 < 1) (n : ℕ) : 0 ≤ LBq w0 n :=
  Finset.sum_nonneg fun i _ ↦ by
    have : 0 ≤ ρq w0 / (1 - ρq w0) := div_nonneg (ρq_pos hw1).le (by linarith [ρq_lt hw hw1])
    positivity

/-- The bound of `q_m`. -/
def QBq (w0 : ℝ) (m : ℕ) : ℝ := 1 / 24 + ‖bc ((m + 1) / 2)‖ * LBq w0 (m - 1)

lemma norm_qg_le (hw : 0 < w0) (hw1 : w0 < 1) (m : ℕ) {v : ℝ} (hv : |v| ≤ δ0 w0) :
    ‖qg (x0c w0 * cexp (-(v : ℂ))) m‖ ≤ QBq w0 m := by
  refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
  · split_ifs <;> norm_num
  · rw [norm_mul]
    split_ifs
    · rw [norm_neg]; gcongr; exact norm_Lneg_le_q hw hw1 _ hv
    · rw [norm_zero, zero_mul]
      have := LBq_nonneg hw hw1 (m - 1)
      positivity

/-- The bound of `Σ_{m<2N} q_mz^m` for `‖z‖ ≤ 2`. -/
def SQq (w0 : ℝ) (N : ℕ) : ℝ := ∑ m ∈ Finset.range (2 * N), QBq w0 m * 2 ^ m

lemma norm_QG_le (hw : 0 < w0) (hw1 : w0 < 1) (N : ℕ) {v : ℝ} (hv : |v| ≤ δ0 w0) {z : ℂ}
    (hz : ‖z‖ ≤ 2) : ‖QG N (x0c w0 * cexp (-(v : ℂ))) z‖ ≤ SQq w0 N := by
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun m _ ↦ ?_)
  rw [norm_mul, norm_pow]
  gcongr
  · exact (norm_nonneg _).trans (norm_qg_le hw hw1 m hv)
  · exact norm_qg_le hw hw1 m hv

lemma norm_gA_le (hw : 0 < w0) (hw1 : w0 < 1) {v : ℝ} (hv : |v| ≤ δ0 w0) :
    ‖cexp (gA w0 v)‖ ≤ Real.exp (-Real.log (1 - ρq w0) / 2) := by
  rw [gA, Complex.norm_exp]
  apply Real.exp_le_exp.2
  have h1 : (-((μs w0 : ℂ) + v) / 4).re = -(μs w0 + v) / 4 := by simp
  have h2 : (Complex.log (1 - x0c w0 * cexp (-(v : ℂ))) / 2).re =
      Real.log ‖1 - x0c w0 * cexp (-(v : ℂ))‖ / 2 := by simp [Complex.log_re]
  rw [Complex.sub_re, h1, h2]
  have h3 : Real.log (1 - ρq w0) ≤ Real.log ‖1 - x0c w0 * cexp (-(v : ℂ))‖ :=
    Real.log_le_log (by linarith [ρq_lt hw hw1]) (one_sub_x_ge hw1 hv)
  have h4 : 0 ≤ μs w0 + v := by
    have := μs_pos hw hw1; rw [δ0_eq hw hw1] at hv; linarith [neg_abs_le v]
  linarith

/-- `|1/(Q̃; Q̃)_∞ − 1| ≤ 4e²·K!·h^K`. -/
lemma norm_inv_Qt_sub_one_le {h : ℝ} (hh : 0 < h) (hh1 : h ≤ 1) (K : ℕ) :
    ‖(Qt h)⁻¹ - 1‖ ≤ 4 * Real.exp 2 * K.factorial * h ^ K := by
  set H : ℝ := 4 * π ^ 2 / h
  have hH : 1 ≤ H := by
    rw [le_div_iff₀ hh]; nlinarith [Real.pi_gt_three]
  have hH0 : 0 < H := by linarith
  have hq : ‖cexp (-(H : ℂ))‖ = Real.exp (-H) := by rw [Complex.norm_exp]; simp
  have hq2 : ‖cexp (-2 * ((H : ℂ) / 2))‖ = Real.exp (-H) := by
    rw [show -2 * ((H : ℂ) / 2) = -(H : ℂ) by ring, hq]
  have he : Real.exp (-H) ≤ 1 / 2 := by
    have := Real.exp_le_exp.2 (show -H ≤ -1 by linarith)
    have h2 := Real.exp_one_gt_d9
    have : Real.exp (-1) = (Real.exp 1)⁻¹ := Real.exp_neg 1
    have : (Real.exp 1)⁻¹ ≤ 1 / 2 := by rw [inv_le_comm₀ (Real.exp_pos 1) (by norm_num)]; linarith
    linarith
  have hlt : ‖cexp (-(H : ℂ))‖ < 1 := by rw [hq]; linarith
  set L := V210.logPoch (cexp (-(H : ℂ))) ((H : ℂ) / 2)
  have hL : ‖L‖ ≤ 4 * Real.exp (-H) := by
    refine (V210.norm_logPoch_le hlt (by
      rw [Complex.div_ofNat_re, ofReal_re]; positivity)).trans ?_
    rw [hq, hq2]
    have hq0 : 0 < Real.exp (-H) := Real.exp_pos _
    have h4 : 1 / 4 ≤ (1 - Real.exp (-H)) * (1 - Real.exp (-H)) := by nlinarith
    rw [div_le_iff₀ (by nlinarith)]
    nlinarith
  have hQt : (Qt h)⁻¹ = cexp L := by
    rw [Qt, Pq_eq hH0 hlt, ← Complex.exp_neg, neg_neg]
  have hK : Real.exp (-H) ≤ K.factorial * h ^ K := by
    have h1 := Real.pow_div_factorial_le_exp H hH0.le K
    have hf : (0 : ℝ) < K.factorial := by exact_mod_cast Nat.factorial_pos K
    have h2 : H ^ K ≤ K.factorial * Real.exp H := by
      rw [div_le_iff₀ hf] at h1; linarith
    have h3 : 1 ≤ H * h := by
      simp only [H]; rw [div_mul_cancel₀ _ hh.ne']; nlinarith [Real.pi_gt_three]
    rw [Real.exp_neg, inv_le_iff_one_le_mul₀ (Real.exp_pos _)]
    calc (1 : ℝ) ≤ (H * h) ^ K := one_le_pow₀ h3
      _ = H ^ K * h ^ K := mul_pow _ _ _
      _ ≤ K.factorial * Real.exp H * h ^ K := by gcongr
      _ = _ := by ring
  rw [hQt]
  refine (V189.norm_exp_sub_one_le' L).trans ?_
  have hL2 : ‖L‖ ≤ 2 := by linarith
  calc ‖L‖ * Real.exp ‖L‖ ≤ (4 * Real.exp (-H)) * Real.exp 2 := by
        gcongr
    _ ≤ (4 * (K.factorial * h ^ K)) * Real.exp 2 := by gcongr
    _ = _ := by ring

/-- **The amplitude expansion**: `𝒢(μ* + v, h) = Σ_{k<K} 𝔞_k(v)h^k + O(h^K)` for `|v| ≤ μ*/4`. -/
lemma amp_bound_q (hw : 0 < w0) (hw1 : w0 < 1) (K : ℕ) : ∃ CK, ∀ h : ℝ, 0 < h → h ≤ 1 →
    ∀ v : ℝ, |v| ≤ δ0 w0 →
      ‖Gq h (μs w0 + v) - ∑ k ∈ Finset.range K, aq w0 k v * (h : ℂ) ^ k‖ ≤ CK * h ^ K := by
  set N := K + 1
  set B := Real.exp (SQq w0 N)
  set Ba := Real.exp (-Real.log (1 - ρq w0) / 2)
  have hρ := ρq_lt hw hw1
  set CR := CP191 (K + 2) / (1 - ρq w0) ^ (2 * (K + 2) - 1)
  have hCR : 0 ≤ CR := by
    unfold CR CP191 EN
    have : 0 < 1 - ρq w0 := by linarith
    positivity
  set CQ := 4 * Real.exp 2 * K.factorial
  refine ⟨Ba * (B * (CR * Real.exp CR * Real.exp 2 + CQ) + 2 * B), fun h hh hh1 v hv ↦ ?_⟩
  set x := x0c w0 * cexp (-(v : ℂ))
  have hx1 : ‖x‖ < 1 := (norm_x_le hw1 hv).trans_lt hρ
  set f : ℂ → ℂ := fun z ↦ cexp (QG N x z)
  have hf : Differentiable ℂ f := by unfold f QG; fun_prop
  have hfB : ∀ z, ‖z‖ ≤ 2 → ‖f z‖ ≤ B := fun z hz ↦ by
    simp only [f, Complex.norm_exp, B]
    exact Real.exp_le_exp.2 ((Complex.re_le_norm _).trans (norm_QG_le hw hw1 N hv hz))
  set R := RK (K + 2) x ((h : ℂ) / 2)
  have hτ : ((h : ℂ) / 2) ∈ V189.Sec := by
    have e1 : ((h : ℂ) / 2).re = h / 2 := by rw [Complex.div_ofNat_re, ofReal_re]
    have e2 : ((h : ℂ) / 2).im = 0 := by rw [Complex.div_ofNat_im, ofReal_im, zero_div]
    refine ⟨?_, ?_⟩
    · rw [e1]; positivity
    · rw [e1, e2, abs_zero]; positivity
  have hτn : ‖(h : ℂ) / 2‖ ≤ h := by
    rw [norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hh, Complex.norm_ofNat]
    linarith
  have hR : ‖R‖ ≤ CR * h ^ K := by
    have h1 := (lemmaP191 (K := K + 2) (by omega) hτ).2.2.2 (1 - ρq w0) (by linarith) x
      hx1.le (one_sub_x_ge hw1 hv)
    refine h1.trans ?_
    rw [mul_div_right_comm]
    refine mul_le_mul_of_nonneg_left ?_ hCR
    calc ‖(h : ℂ) / 2‖ ^ (2 * (K + 2) - 1) ≤ h ^ (2 * (K + 2) - 1) := by gcongr
      _ ≤ h ^ K := pow_le_pow_of_le_one hh.le hh1 (by omega)
  have hR1 : ‖R‖ ≤ CR := hR.trans (mul_le_of_le_one_right hCR (pow_le_one₀ hh.le hh1))
  have hsum : ∑ k ∈ Finset.range K, aq w0 k v * (h : ℂ) ^ k =
      cexp (gA w0 v) * ∑ n ∈ Finset.range K, iteratedDeriv n f 0 / n.factorial * (h : ℂ) ^ n := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun n hn ↦ ?_
    have hn' := Finset.mem_range.1 hn
    rw [iteratedDeriv_expQG N _ (by omega), aq]
    have : (n.factorial : ℂ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero n
    field_simp
    ring
  set Qi := (Qt h)⁻¹
  have e : Gq h (μs w0 + v) - ∑ k ∈ Finset.range K, aq w0 k v * (h : ℂ) ^ k =
      cexp (gA w0 v) * (f h * (cexp (-R) * Qi - 1) +
        (f h - ∑ n ∈ Finset.range K, iteratedDeriv n f 0 / n.factorial * (h : ℂ) ^ n)) := by
    rw [Gq_eq hw1 hh K hx1, hsum]; ring
  rw [e, norm_mul]
  have hhn : ‖(h : ℂ)‖ = h := by rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos hh]
  have hT := taylor_unif hf (fun z hz ↦ hfB z hz.le) K (τ := (h : ℂ)) (by rw [hhn]; exact hh1)
  rw [hhn] at hT
  have hE : ‖cexp (-R) - 1‖ ≤ CR * Real.exp CR * h ^ K := by
    refine (V189.norm_exp_sub_one_le' (-R)).trans ?_
    rw [norm_neg]
    calc ‖R‖ * Real.exp ‖R‖ ≤ CR * h ^ K * Real.exp CR := by gcongr
      _ = _ := by ring
  have hQi : ‖Qi‖ ≤ Real.exp 2 := norm_inv_Qt_le hh hh1
  have hQ1 : ‖Qi - 1‖ ≤ CQ * h ^ K := norm_inv_Qt_sub_one_le hh hh1 K
  have hEQ : ‖cexp (-R) * Qi - 1‖ ≤ (CR * Real.exp CR * Real.exp 2 + CQ) * h ^ K := by
    have e2 : cexp (-R) * Qi - 1 = (cexp (-R) - 1) * Qi + (Qi - 1) := by ring
    rw [e2]
    refine (norm_add_le _ _).trans ?_
    rw [norm_mul]
    calc ‖cexp (-R) - 1‖ * ‖Qi‖ + ‖Qi - 1‖ ≤ CR * Real.exp CR * h ^ K * Real.exp 2 +
        CQ * h ^ K := by gcongr
      _ = _ := by ring
  have hfτ := hfB h (by rw [hhn]; linarith)
  have hB0 : 0 ≤ B := (Real.exp_pos _).le
  calc ‖cexp (gA w0 v)‖ * ‖f h * (cexp (-R) * Qi - 1) + (f h - ∑ n ∈ Finset.range K,
        iteratedDeriv n f 0 / n.factorial * (h : ℂ) ^ n)‖
      ≤ Ba * (B * ((CR * Real.exp CR * Real.exp 2 + CQ) * h ^ K) + 2 * B * h ^ K) := by
        gcongr
        · exact norm_gA_le hw hw1 hv
        · refine (norm_add_le _ _).trans (add_le_add ?_ hT)
          rw [norm_mul]; gcongr
    _ = _ := by ring

/-! ### The phase `Ψ(μ* + v) − Ψ*` -/

/-- `Ψ_v(v) = Ψ(μ* + v) − Ψ*`. -/
def Psv (w0 : ℝ) (v : ℂ) : ℂ := PsiQ w0 (μs w0 + v) - Pst w0

/-- `y = x₀/(1 − x₀) = (1 − w₀)/w₀`. -/
def yS (w0 : ℝ) : ℂ := x0c w0 / (1 - x0c w0)

/-- `D = ½ + y = −Ψ″(μ*)`. -/
def Dq (w0 : ℝ) : ℂ := 1 / 2 + yS w0

lemma hasDerivAt_PsiQ {μ : ℂ} (hμ : 0 < μ.re) :
    HasDerivAt (PsiQ w0) (ls w0 - μ / 2 - Complex.log (1 - cexp (-μ))) μ := by
  have hx := norm_cexp_neg_lt hμ
  have hx0 : cexp (-μ) ≠ 0 := Complex.exp_ne_zero _
  have h1 := (V189.hasDerivAt_Li2_series hx).comp μ ((hasDerivAt_neg μ).cexp)
  have h2 : HasDerivAt (fun μ : ℂ ↦ μ * ls w0 - μ ^ 2 / 4 + π ^ 2 / 6) (ls w0 - μ / 2) μ := by
    have := (((hasDerivAt_id μ).mul_const (ls w0 : ℂ)).sub
      ((hasDerivAt_pow 2 μ).div_const 4)).add_const ((π : ℂ) ^ 2 / 6)
    convert this using 1
    · rfl
    · simp; ring
  have h3 := h2.sub h1
  convert h3 using 1
  · rfl
  rw [V189.fL_eq hx0]
  field_simp

/-- The region `Re(μ* + v) > 0`. -/
def U1 (w0 : ℝ) : Set ℂ := {v | 0 < ((μs w0 : ℂ) + v).re}

lemma isOpen_U1 : IsOpen (U1 w0) := isOpen_lt continuous_const (by fun_prop)

lemma real_mem_U1 (hw : 0 < w0) (hw1 : w0 < 1) {v : ℝ} (hv : |v| ≤ δ0 w0) : (v : ℂ) ∈ U1 w0 := by
  simp only [U1, Set.mem_ofPred_eq, add_re, ofReal_re]
  have := μs_pos hw hw1; rw [δ0_eq hw hw1] at hv; linarith [neg_abs_le v]

lemma zero_mem_U1 (hw : 0 < w0) (hw1 : w0 < 1) : (0 : ℂ) ∈ U1 w0 := by
  simpa using real_mem_U1 hw hw1 (v := 0) (by simp [(δ0_pos w0).le])

lemma hasDerivAt_Psv (hw1 : w0 < 1) {v : ℂ} (hv : v ∈ U1 w0) :
    HasDerivAt (Psv w0) ((ls w0 - μs w0 / 2) - v / 2 - Complex.log (1 - x0c w0 * cexp (-v))) v := by
  have h := ((hasDerivAt_PsiQ (w0 := w0) hv).comp_const_add (μs w0 : ℂ) v).sub_const
    (Pst w0 : ℂ)
  rw [cexp_μs_add hw1] at h
  convert h using 1
  · rfl
  ring

lemma differentiableOn_Psv (hw1 : w0 < 1) : DifferentiableOn ℂ (Psv w0) (U1 w0) :=
  fun _ hv ↦ (hasDerivAt_Psv hw1 hv).differentiableAt.differentiableWithinAt

lemma analyticAt_Psv (hw : 0 < w0) (hw1 : w0 < 1) : AnalyticAt ℂ (Psv w0) 0 :=
  (differentiableOn_Psv hw1).analyticAt (isOpen_U1.mem_nhds (zero_mem_U1 hw hw1))

lemma Psv_ofReal (v : ℝ) : Psv w0 v = ((PsiR w0 (μs w0 + v) - Pst w0 : ℝ) : ℂ) := by
  rw [Psv, show ((μs w0 : ℂ) + v) = ((μs w0 + v : ℝ) : ℂ) by push_cast; ring, PsiQ_ofReal]
  push_cast; ring

lemma Psv_zero : Psv w0 0 = 0 := by
  simpa [Pst] using Psv_ofReal (w0 := w0) 0

lemma one_sub_x0c : 1 - x0c w0 = (w0 : ℂ) := by rw [x0c]; push_cast; ring

lemma deriv_Psv_zero (hw : 0 < w0) (hw1 : w0 < 1) : deriv (Psv w0) 0 = 0 := by
  rw [(hasDerivAt_Psv hw1 (zero_mem_U1 hw hw1)).deriv, neg_zero, Complex.exp_zero, mul_one,
    one_sub_x0c, ← ofReal_log hw.le, ls_eq hw, μs]
  push_cast; ring

lemma slit_x0c (hw : 0 < w0) : 1 - x0c w0 ∈ slitPlane := by
  rw [one_sub_x0c]; exact ofReal_mem_slitPlane.2 hw

lemma deriv2_Psv_zero (hw : 0 < w0) (hw1 : w0 < 1) : deriv (deriv (Psv w0)) 0 = -Dq w0 := by
  have hev : deriv (Psv w0) =ᶠ[𝓝 0]
      fun v ↦ (ls w0 - μs w0 / 2) - v / 2 - Complex.log (1 - x0c w0 * cexp (-v)) :=
    Filter.eventually_of_mem (isOpen_U1.mem_nhds (zero_mem_U1 hw hw1))
      fun v hv ↦ (hasDerivAt_Psv hw1 hv).deriv
  have hs : 1 - x0c w0 * cexp (-0) ∈ slitPlane := by simpa using slit_x0c hw
  have hd := ((hasDerivAt_const (0 : ℂ) ((ls w0 : ℂ) - μs w0 / 2)).sub
    ((hasDerivAt_id (0 : ℂ)).div_const 2)).sub (hasDerivAt_logE hs)
  rw [hev.deriv_eq]
  refine hd.deriv.trans ?_
  rw [Dq, yS, LE, Lneg_zero]
  simp
  ring

/-! ### The amplitude coefficients -/

/-- The region `|x₀e^{−v}| < 1`. -/
def Vq (w0 : ℝ) : Set ℂ := {v | ‖x0c w0 * cexp (-v)‖ < 1}

lemma isOpen_Vq : IsOpen (Vq w0) := isOpen_lt (by fun_prop) continuous_const

lemma real_mem_Vq (hw : 0 < w0) (hw1 : w0 < 1) {v : ℝ} (hv : |v| ≤ δ0 w0) : (v : ℂ) ∈ Vq w0 :=
  (norm_x_le hw1 hv).trans_lt (ρq_lt hw hw1)

lemma zero_mem_Vq (hw : 0 < w0) (hw1 : w0 < 1) : (0 : ℂ) ∈ Vq w0 := by
  simpa using real_mem_Vq hw hw1 (v := 0) (by simp [(δ0_pos w0).le])

lemma differentiableAt_aq (k : ℕ) {v : ℂ} (hv : v ∈ Vq w0) : DifferentiableAt ℂ (aq w0 k) v := by
  have hx : ‖x0c w0 * cexp (-v)‖ < 1 := hv
  have hne : x0c w0 * cexp (-v) ≠ 1 := fun h ↦ by rw [h, norm_one] at hx; exact lt_irrefl _ hx
  have h1 : DifferentiableAt ℂ (fun v ↦ Complex.log (1 - x0c w0 * cexp (-v))) v :=
    (by fun_prop : DifferentiableAt ℂ (fun v : ℂ ↦ 1 - x0c w0 * cexp (-v)) v).clog
      (slit_one_sub hx)
  have hg : DifferentiableAt ℂ (gA w0) v := by unfold gA; fun_prop
  refine hg.cexp.mul (differentiableAt_eRec (q := fun y m ↦ qg (x0c w0 * cexp (-y)) m)
    (fun m ↦ ?_) k)
  have := (hasDerivAt_LE (x0c w0) (m - 1) hne).differentiableAt
  rw [qg_eq]
  fun_prop

lemma analyticAt_aq (hw : 0 < w0) (hw1 : w0 < 1) (k : ℕ) : AnalyticAt ℂ (aq w0 k) 0 :=
  DifferentiableOn.analyticAt (fun _ hv ↦ (differentiableAt_aq k hv).differentiableWithinAt)
    (isOpen_Vq.mem_nhds (zero_mem_Vq hw hw1))

lemma lapCoef_q (hw : 0 < w0) (hw1 : w0 < 1) (j : ℕ) :
    lapCoef (Psv w0) (Dq w0) (aq w0) j = cexp (gA w0 0) * aS (1 / 2) (1 / 4) (yS w0) j := by
  have hχ := tay_chiS_eq (x0 := x0c w0) (c := ls w0 - μs w0 / 2) (slit_x0c hw)
    (analyticAt_Psv hw hw1) Psv_zero (deriv_Psv_zero hw hw1)
    (Filter.eventually_of_mem (isOpen_U1.mem_nhds (zero_mem_U1 hw hw1))
      fun v hv ↦ hasDerivAt_Psv hw1 hv)
  have hX1 : x0c w0 ≠ 1 := fun h ↦ by
    have := slit_x0c (w0 := w0) hw; rw [h, sub_self] at this; exact slitPlane_ne_zero this rfl
  have hg : AnalyticAt ℂ (gA w0) 0 := by
    have : AnalyticAt ℂ (fun v ↦ Complex.log (1 - x0c w0 * cexp (-v))) 0 :=
      (by fun_prop : AnalyticAt ℂ (fun v : ℂ ↦ 1 - x0c w0 * cexp (-v)) 0).clog
        (by simpa using slit_x0c hw)
    unfold gA; fun_prop
  have hdg : ∀ᶠ v in 𝓝 0, HasDerivAt (gA w0) (-1 / 4 - LE (x0c w0) 0 v / 2) v := by
    filter_upwards [eventually_slitE (slit_x0c hw)] with v hv
    have h1 : HasDerivAt (fun v : ℂ ↦ -((μs w0 : ℂ) + v) / 4) (-1 / 4) v := by
      have := (((hasDerivAt_id v).const_add (μs w0 : ℂ)).neg).div_const 4
      convert this using 1
      · rfl
    convert h1.sub ((hasDerivAt_logE hv).div_const 2) using 1
    · rfl
  have ha : ∀ k, tay (aq w0 k) = PowerSeries.C (cexp (gA w0 0)) *
      PowerSeries.rescale (-1 : ℂ) (ampS (1 / 4) (yS w0) k) := fun k ↦
    tay_ampS_eq hX1 hg hdg k
  exact lapCoef_eq_fgauss (analyticAt_chi (analyticAt_Psv hw hw1)) (analyticAt_aq hw hw1) hχ ha j

/-! ### The Laplace method on `[μ* − δ₀, μ* + δ₀]` -/

/-- **Lemma P190 for the central part**: `∫_{−δ₀}^{δ₀} 𝒢(μ* + v, h)e^{Ψ_v(v)/h}dv =
(2πh/D)^{1/2}·e^{g(0)}·(Σ_{j<J} a_j(½, ¼; y)h^j) + O(h^{J + 1/2})`. -/
theorem laplace_q (hw : 0 < w0) (hw1 : w0 < 1) (J : ℕ) : ∃ C, ∀ h : ℝ, 0 < h → h ≤ 1 →
    ‖(∫ v in (-δ0 w0)..(δ0 w0), Gq h (μs w0 + v) * cexp (Psv w0 v / h)) -
      (2 * π * (h : ℂ) / Dq w0) ^ (1 / 2 : ℂ) *
        (cexp (gA w0 0) * ∑ j ∈ Finset.range J, aS (1 / 2) (1 / 4) (yS w0) j * (h : ℂ) ^ j)‖ ≤
      C * (h ^ J * √h) := by
  set T1 : Set ℂ := {τ | τ.im = 0 ∧ 0 < τ.re ∧ τ.re ≤ 1}
  have hreal : ∀ τ ∈ T1, τ = ((τ.re : ℝ) : ℂ) := fun τ h ↦ Complex.ext (by simp) (by simp [h.1])
  have hnorm : ∀ τ ∈ T1, ‖τ‖ = τ.re := fun τ h ↦ by
    conv_lhs => rw [hreal τ h]
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos h.2.1]
  have hne : ∀ τ ∈ T1, τ ≠ 0 := fun τ h h0 ↦ by
    have := h.2.1; rw [h0, Complex.zero_re] at this; exact lt_irrefl _ this
  have hTall : ∀ τ ∈ T1, ∀ v : ℝ, |v| ≤ δ0 w0 →
      (Psv w0 v / τ).re ≤ -(1 / 4) * v ^ 2 / ‖τ‖ := by
    intro τ h v hv
    rw [hnorm τ h]
    conv_lhs => rw [hreal τ h]
    rw [Psv_ofReal, ← ofReal_div, ofReal_re]
    have hv' : -μs w0 < v := by
      have := μs_pos hw hw1; rw [δ0_eq hw hw1] at hv; linarith [neg_abs_le v]
    have := PsiR_le hw hw1 hv'
    exact div_le_div_of_nonneg_right (by unfold Pst; linarith) h.2.1.le
  have hΨc : ContinuousOn (fun v : ℝ ↦ Psv w0 v) (Icc (-δ0 w0) (δ0 w0)) := fun v hv ↦
    ((differentiableOn_Psv hw1).differentiableAt (isOpen_U1.mem_nhds
      (real_mem_U1 hw hw1 (abs_le.2 hv)))).continuousAt.comp continuous_ofReal.continuousAt
      |>.continuousWithinAt
  have h𝔞c : ∀ k, ContinuousOn (fun v : ℝ ↦ aq w0 k v) (Icc (-δ0 w0) (δ0 w0)) := fun k v hv ↦
    ((differentiableAt_aq k (real_mem_Vq hw hw1 (abs_le.2 hv))).continuousAt.comp
      continuous_ofReal.continuousAt).continuousWithinAt
  have hAc : ∀ τ ∈ T1, ContinuousOn (fun v : ℝ ↦ Gq τ.re (μs w0 + v))
      (Icc (-δ0 w0) (δ0 w0)) := fun τ hτ v hv ↦ by
    have hU := real_mem_U1 hw hw1 (abs_le.2 hv)
    have h1 : DifferentiableAt ℂ (Gq τ.re) ((μs w0 : ℂ) + v) := differentiableAt_Gq hτ.2.1 hU
    have h2 : ContinuousAt (fun v : ℝ ↦ (μs w0 : ℂ) + v) v := by fun_prop
    exact (h1.continuousAt.comp (f := fun v : ℝ ↦ (μs w0 : ℂ) + v) h2).continuousWithinAt
  obtain ⟨C1, hC1⟩ := laplace_bound_J (Ψ := Psv w0) (𝔞 := aq w0)
    (A := fun v τ ↦ Gq τ.re (μs w0 + v)) (β := Dq w0) (δ := δ0 w0) (κ := 1 / 4) (T := T1)
    (δ0_pos w0) (by norm_num) hΨc h𝔞c (analyticAt_Psv hw hw1) (analyticAt_aq hw hw1) Psv_zero
    (deriv_Psv_zero hw hw1) (deriv2_Psv_zero hw hw1) hne hTall hAc (fun K ↦ by
      obtain ⟨CK, hCK⟩ := amp_bound_q hw hw1 K
      refine ⟨CK, fun τ hτ v hv ↦ ?_⟩
      have := hCK τ.re hτ.2.1 hτ.2.2 v hv
      rw [hnorm τ hτ]
      conv_lhs => rw [hreal τ hτ]
      simpa using this) J
  refine ⟨C1, fun h hh hh1 ↦ ?_⟩
  have hT : (h : ℂ) ∈ T1 := ⟨by simp, by simp [hh], by simp [hh1]⟩
  have hn : ‖(h : ℂ)‖ = h := by rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos hh]
  obtain ⟨-, hL⟩ := hC1 h hT (by rw [hn]; exact hh1)
  rw [hn] at hL
  simp only [ofReal_re] at hL
  have hS : ∑ j ∈ Finset.range J, lapCoef (Psv w0) (Dq w0) (aq w0) j * (h : ℂ) ^ j =
      cexp (gA w0 0) * ∑ j ∈ Finset.range J, aS (1 / 2) (1 / 4) (yS w0) j * (h : ℂ) ^ j := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [lapCoef_q hw hw1 j]; ring
  rw [hS] at hL
  exact hL

end MockTheta.V213.P252
