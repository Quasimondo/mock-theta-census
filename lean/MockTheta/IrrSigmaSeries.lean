module

public import MockTheta.IrrReal
import Mathlib.Tactic

/-!
# Cohen's `σ*` as a value of `G_0`: `σ*(q) = −2q G_0(q; q²)` (v239, proof of Theorem 252)

For `|q| ≤ 1/2` and `|w| ≤ 1/2` put `F(w) = Σ_{n ≥ 1} (−1)ⁿ wⁿ q^{n(n−1)}/(w; q²)_n` and
`H(w) = −w G_0(w; q²)`. Both satisfy `(1 − w) Y(w) = −w − w Y(w q²)`, so `D = F − H` satisfies
`(1 − w) D(w) = −w D(w q²)`, hence `|D(w)| ≤ |D(w q²)|`. Since `|F(w)| ≤ 4|w|` and
`|H(w)| ≤ 8|w|`, `|D(z)| ≤ |D(z q^{2n})| ≤ 12 |z| |q|^{2n} → 0`, so `F = H`; at `w = q`,
`2F(q) = σ*(q)`.
-/

@[expose] public section

open Finset Filter Topology

namespace MockTheta.V239

/-- `(q; q²)_n = ∏_{i<n} (1 − q^{2i+1})`. -/
def oddP (q : ℝ) (n : ℕ) : ℝ := ∏ i ∈ Finset.range n, (1 - q ^ (2 * i + 1))

/-- Cohen's `σ*(q) = 2 Σ_{n ≥ 1} (−1)ⁿ q^{n²} / (q; q²)_n`. -/
noncomputable def sigmaStar (q : ℝ) : ℝ :=
  2 * ∑' n : ℕ, (-1) ^ (n + 1) * q ^ ((n + 1) ^ 2) / oddP q (n + 1)

/-- `(w; q²)_m`. -/
def zpS (q w : ℝ) (m : ℕ) : ℝ := ∏ i ∈ range m, (1 - w * q ^ (2 * i))

/-- The terms `(−1)^{n+1} w^{n+1} q^{(n+1)n}/(w; q²)_{n+1}` of `F(w)`. -/
noncomputable def fS (q w : ℝ) (n : ℕ) : ℝ :=
  (-1) ^ (n + 1) * w ^ (n + 1) * q ^ ((n + 1) * n) / zpS q w (n + 1)

/-- `F(w) = Σ_{n ≥ 1} (−1)ⁿ wⁿ q^{n(n−1)}/(w; q²)_n`. -/
noncomputable def FS (q w : ℝ) : ℝ := ∑' n, fS q w n

/-- `H(w) = −w G_0(w; q²)`. -/
noncomputable def HS (q w : ℝ) : ℝ := -w * Gs (q ^ 2) w

lemma zpS_succ (q w : ℝ) (m : ℕ) : zpS q w (m + 1) = zpS q (w * q ^ 2) m * (1 - w) := by
  rw [zpS, prod_range_succ', zpS]
  congr 1
  · exact prod_congr rfl fun i _ ↦ by ring
  · ring

section

variable {q : ℝ} (hq : |q| ≤ 1 / 2)
include hq

lemma abs_mul_sq_le {w : ℝ} (hw : |w| ≤ 1 / 2) : |w * q ^ 2| ≤ 1 / 2 := by
  rw [abs_mul, abs_pow]
  have : |q| ^ 2 ≤ 1 := by nlinarith [abs_nonneg q]
  nlinarith [abs_nonneg w]

lemma zpS_abs_ge {w : ℝ} (hw : |w| ≤ 1 / 2) (m : ℕ) : (1 / 2) ^ m ≤ |zpS q w m| := by
  rw [zpS, abs_prod]
  have h : ∀ i ∈ range m, (1 / 2 : ℝ) ≤ |1 - w * q ^ (2 * i)| := by
    intro i _
    have h1 : |w * q ^ (2 * i)| ≤ 1 / 2 := by
      rw [abs_mul, abs_pow]
      have : |q| ^ (2 * i) ≤ 1 := pow_le_one₀ (abs_nonneg q) (by linarith)
      nlinarith [abs_nonneg w]
    have := abs_sub_abs_le_abs_sub 1 (w * q ^ (2 * i))
    rw [abs_one] at this; linarith
  calc (1 / 2 : ℝ) ^ m = ∏ i ∈ range m, (1 / 2 : ℝ) := by rw [prod_const, card_range]
    _ ≤ ∏ i ∈ range m, |1 - w * q ^ (2 * i)| :=
        prod_le_prod₀ (fun _ _ ↦ by norm_num) h

lemma abs_fS_le {w : ℝ} (hw : |w| ≤ 1 / 2) (n : ℕ) : |fS q w n| ≤ 2 * |w| * (1 / 2) ^ n := by
  have hz := zpS_abs_ge hq hw (n + 1)
  have hz0 : 0 < |zpS q w (n + 1)| := lt_of_lt_of_le (by positivity) hz
  rw [fS, abs_div, abs_mul, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul, abs_pow,
    abs_pow, div_le_iff₀ hz0]
  have h1 : |w| ^ n ≤ (1 / 2) ^ n := pow_le_pow_left₀ (abs_nonneg w) hw n
  have h2 : |q| ^ ((n + 1) * n) ≤ (1 / 2) ^ n :=
    (pow_le_pow_of_le_one (abs_nonneg q) (by linarith) (by nlinarith)).trans
      (pow_le_pow_left₀ (abs_nonneg q) hq n)
  have hw0 := abs_nonneg w
  calc |w| ^ (n + 1) * |q| ^ ((n + 1) * n) = |w| * (|w| ^ n * |q| ^ ((n + 1) * n)) := by ring
    _ ≤ |w| * ((1 / 2) ^ n * (1 / 2) ^ n) := by gcongr
    _ = 2 * |w| * (1 / 2) ^ n * (1 / 2) ^ (n + 1) := by ring
    _ ≤ 2 * |w| * (1 / 2) ^ n * |zpS q w (n + 1)| := by gcongr

lemma summable_fS {w : ℝ} (hw : |w| ≤ 1 / 2) : Summable (fS q w) :=
  Summable.of_norm_bounded
    (summable_geometric_two.mul_left (2 * |w|))
    fun n ↦ by rw [Real.norm_eq_abs]; exact abs_fS_le hq hw n

lemma abs_FS_le {w : ℝ} (hw : |w| ≤ 1 / 2) : |FS q w| ≤ 4 * |w| := by
  have hg : HasSum (fun n : ℕ ↦ 2 * |w| * (1 / 2 : ℝ) ^ n) (2 * |w| * 2) :=
    hasSum_geometric_two.mul_left (2 * |w|)
  have := (summable_fS hq hw).hasSum.norm_le_of_bounded hg fun n ↦ by
    rw [Real.norm_eq_abs]; exact abs_fS_le hq hw n
  rw [Real.norm_eq_abs] at this
  unfold FS; linarith

lemma FS_func {w : ℝ} (hw : |w| ≤ 1 / 2) : (1 - w) * FS q w = -w - w * FS q (w * q ^ 2) := by
  have hw' := abs_mul_sq_le hq hw
  have h1w : 1 - w ≠ 0 := by
    intro h
    have : w = 1 := by linarith
    rw [this, abs_one] at hw; norm_num at hw
  have hA := (summable_fS hq hw).hasSum.mul_left (1 - w)
  have hA1 := (hasSum_nat_add_iff' 1).2 hA
  have hB := (summable_fS hq hw').hasSum.mul_left (-w)
  have hterm : ∀ n, (1 - w) * fS q w (n + 1) = -w * fS q (w * q ^ 2) n := by
    intro n
    have hz := zpS_abs_ge hq hw' (n + 1)
    have hz0 : zpS q (w * q ^ 2) (n + 1) ≠ 0 := abs_pos.1 (lt_of_lt_of_le (by positivity) hz)
    rw [fS, fS, zpS_succ]
    field_simp
    ring
  have h0 : (1 - w) * fS q w 0 = -w := by
    simp only [fS, zpS, prod_range_one, mul_zero, pow_zero, mul_one, zero_add, pow_one]
    field_simp
  simp only [range_one, sum_singleton, h0, hterm] at hA1
  have := hA1.unique hB
  unfold FS; linarith

lemma abs_Gs_le {w : ℝ} (hw : |w| ≤ 1 / 2) : |Gs (q ^ 2) w| ≤ 8 := by
  have hx : |q ^ 2| ≤ 1 / 2 := by
    rw [abs_pow]; nlinarith [abs_nonneg q]
  have hw1 : |w| < 1 := by linarith
  have hg := (hasSum_geometric_of_lt_one (abs_nonneg w) hw1).mul_left 4
  have h := (hasSum_Gs hx hw1).norm_le_of_bounded hg (norm_qc_mul_le hx w)
  rw [Real.norm_eq_abs] at h
  have : (1 - |w|)⁻¹ ≤ 2 :=
    (inv_le_comm₀ (by linarith) (by norm_num)).2
      (by linarith [show (2 : ℝ)⁻¹ = 1 / 2 by norm_num])
  linarith

lemma abs_HS_le {w : ℝ} (hw : |w| ≤ 1 / 2) : |HS q w| ≤ 8 * |w| := by
  rw [HS, abs_mul, abs_neg]
  nlinarith [abs_nonneg w, abs_Gs_le hq hw]

lemma HS_func {w : ℝ} (hw : |w| ≤ 1 / 2) : (1 - w) * HS q w = -w - w * HS q (w * q ^ 2) := by
  have hx : |q ^ 2| ≤ 1 / 2 := by
    rw [abs_pow]; nlinarith [abs_nonneg q]
  have h := Gs_func hx (z := w) (by linarith)
  rw [HS, HS, mul_comm w (q ^ 2)]
  linear_combination (-w) * h

lemma D_le {w : ℝ} (hw : |w| ≤ 1 / 2) :
    |FS q w - HS q w| ≤ |FS q (w * q ^ 2) - HS q (w * q ^ 2)| := by
  have e : (1 - w) * (FS q w - HS q w) = -w * (FS q (w * q ^ 2) - HS q (w * q ^ 2)) := by
    rw [mul_sub, FS_func hq hw, HS_func hq hw]; ring
  have he := congrArg abs e
  rw [abs_mul, abs_mul, abs_neg] at he
  have h1 : 1 / 2 ≤ |1 - w| := by
    have := abs_sub_abs_le_abs_sub 1 w
    rw [abs_one] at this; linarith
  have a1 := mul_le_mul_of_nonneg_right h1 (abs_nonneg (FS q w - HS q w))
  have a2 := mul_le_mul_of_nonneg_right hw (abs_nonneg (FS q (w * q ^ 2) - HS q (w * q ^ 2)))
  linarith

lemma FS_eq_HS {z : ℝ} (hz : |z| ≤ 1 / 2) : FS q z = HS q z := by
  have hpow : ∀ n : ℕ, |z * q ^ (2 * n)| ≤ |z| * (|q| ^ 2) ^ n ∧ |z * q ^ (2 * n)| ≤ 1 / 2 := by
    intro n
    have e : |z * q ^ (2 * n)| = |z| * (|q| ^ 2) ^ n := by rw [abs_mul, abs_pow, pow_mul]
    refine ⟨e.le, ?_⟩
    rw [e]
    have : (|q| ^ 2) ^ n ≤ 1 := pow_le_one₀ (by positivity) (by nlinarith [abs_nonneg q])
    nlinarith [abs_nonneg z]
  have step : ∀ n : ℕ,
      |FS q z - HS q z| ≤ |FS q (z * q ^ (2 * n)) - HS q (z * q ^ (2 * n))| := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      refine ih.trans ?_
      have := D_le hq (w := z * q ^ (2 * n)) (hpow n).2
      rwa [show z * q ^ (2 * n) * q ^ 2 = z * q ^ (2 * (n + 1)) by ring] at this
  have bound : ∀ n : ℕ, |FS q z - HS q z| ≤ 12 * |z| * (|q| ^ 2) ^ n := by
    intro n
    refine (step n).trans ((abs_sub _ _).trans ?_)
    have h1 := abs_FS_le hq (hpow n).2
    have h2 := abs_HS_le hq (hpow n).2
    have h3 := (hpow n).1
    linarith
  have ht : Tendsto (fun n : ℕ ↦ 12 * |z| * (|q| ^ 2) ^ n) atTop (𝓝 0) := by
    have := (tendsto_pow_atTop_nhds_zero_of_lt_one (by positivity)
      (show |q| ^ 2 < 1 by nlinarith [abs_nonneg q])).const_mul (12 * |z|)
    rwa [mul_zero] at this
  have h0 : |FS q z - HS q z| ≤ 0 := ge_of_tendsto' ht bound
  have := abs_nonpos_iff.1 h0
  linarith

end

/-- `σ*(q) = −2q G_0(q; q²)` for `|q| ≤ 1/2` (v239, proof of Theorem 252). -/
theorem sigmaStar_eq {q : ℝ} (hq : |q| ≤ 1 / 2) : sigmaStar q = -2 * q * Gs (q ^ 2) q := by
  have h := FS_eq_HS hq hq
  have e : sigmaStar q = 2 * FS q q := by
    rw [sigmaStar, FS]
    congr 1
    refine tsum_congr fun n ↦ ?_
    rw [fS, show zpS q q (n + 1) = oddP q (n + 1) from prod_congr rfl fun i _ ↦ by ring]
    ring
  rw [e, h, HS]; ring

end MockTheta.V239
