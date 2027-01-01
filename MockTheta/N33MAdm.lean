module

public import MockTheta.N33MInv
public import MockTheta.N28P58
public import MockTheta.N29Bound
import Mathlib.Tactic

/-!
# The admissible lines of v35 near the positive real axis

For `Re x > 0`, `n27_b x = √x = z9_b x`. On a line `L = e^{−iδ}(ih₀ + ℝ)` of height `h₀`:

* `n33_m_good_of_ht`: if `h(−c_b) < h₀`, no point of `L` is a pole of `Ψ` (a zero of `Φ_b`);
* `n33_m_ker_ne_zero`: if `h(s₋₁) < h₀ < h(s₀)`, no point of `L` is a pole of the kernel
  `1/(1 + e^{2πy/b}/w̃)`, `w̃ = e^{2πic₀/x}`;
* `n33_m_adm_eventually`: admissibility (`n28_adm`) at `(a, c₀)`, `a > 0`, holds near `(a, c₀)`.
-/

@[expose] public section

open Complex Set Filter Topology MeasureTheory Metric
open scoped Real

noncomputable section

namespace MockTheta.N33

open MockTheta.Z9 MockTheta.N29 MockTheta.N27 MockTheta.N28

lemma n33_m_n27_b {x : ℂ} (hx : 0 < x.re) : n27_b x = z9_b x := by
  rw [n27_b, n29_b_inv hx, inv_inv]

lemma n33_m_ht_add (δ : ℝ) (y z : ℂ) : n28_ht δ (y + z) = n28_ht δ y + n28_ht δ z := by
  simp [n28_ht, add_mul]

lemma n33_m_ht_smul (δ r : ℝ) (z : ℂ) : n28_ht δ ((r : ℂ) * z) = r * n28_ht δ z := by
  rw [n28_ht, mul_assoc, im_ofReal_mul, n28_ht]

/-- The heights of `ib` and `i/b` are positive for `0 < δ < π/2 − |arg b|`. -/
lemma n33_m_ht_pos {b : ℂ} (hb : b ≠ 0) {δ : ℝ} (hδ : 0 < δ) (hδ' : δ < π / 2 - |arg b|) :
    0 < n28_ht δ (I * b) ∧ 0 < n28_ht δ (I / b) := by
  have hb0 : 0 < ‖b‖ := norm_pos_iff.2 hb
  have hcos : Real.cos (arg b) = b.re / ‖b‖ := cos_arg hb
  have hsin : Real.sin (arg b) = b.im / ‖b‖ := sin_arg b
  obtain ⟨ha1, ha2⟩ := abs_lt.1 (show |arg b| < π / 2 - δ by linarith)
  have h1 : 0 < Real.cos (δ + arg b) := Real.cos_pos_of_mem_Ioo ⟨by linarith, by linarith⟩
  have h2 : 0 < Real.cos (δ - arg b) := Real.cos_pos_of_mem_Ioo ⟨by linarith, by linarith⟩
  rw [Real.cos_add, hcos, hsin] at h1
  rw [Real.cos_sub, hcos, hsin] at h2
  have k1 : 0 < Real.cos δ * b.re - Real.sin δ * b.im := by
    have : Real.cos δ * (b.re / ‖b‖) - Real.sin δ * (b.im / ‖b‖) =
      (Real.cos δ * b.re - Real.sin δ * b.im) / ‖b‖ := by ring
    rw [this] at h1; exact (div_pos_iff_of_pos_right hb0).1 h1
  have k2 : 0 < Real.cos δ * b.re + Real.sin δ * b.im := by
    have : Real.cos δ * (b.re / ‖b‖) + Real.sin δ * (b.im / ‖b‖) =
      (Real.cos δ * b.re + Real.sin δ * b.im) / ‖b‖ := by ring
    rw [this] at h2; exact (div_pos_iff_of_pos_right hb0).1 h2
  have hns : 0 < normSq b := normSq_pos.2 hb
  have hE : cexp (δ * I) = Real.cos δ + Real.sin δ * I := by
    rw [Complex.exp_mul_I, ← ofReal_cos, ← ofReal_sin]
  constructor
  · rw [n28_ht, hE]
    simp only [mul_im, mul_re, I_re, I_im, ofReal_re, ofReal_im, add_re, add_im]
    nlinarith
  · rw [n28_ht, hE, div_eq_mul_inv]
    simp only [mul_im, mul_re, I_re, I_im, ofReal_re, ofReal_im, add_re, add_im, inv_re, inv_im]
    have : (Real.cos δ * b.re + Real.sin δ * b.im) / normSq b > 0 := div_pos k2 hns
    field_simp at this ⊢
    nlinarith

/-- A point of height `> h(−c_b)` is not a pole of `Ψ`. -/
theorem n33_m_good_of_ht {x y : ℂ} {δ : ℝ} (hx : 0 < x.re) (hδ : 0 < δ)
    (hδ' : δ < π / 2 - |arg (z9_b x)|) (h : n28_ht δ (-n28_cb x) < n28_ht δ y) :
    n29_good x y := by
  intro m n hy
  set b := z9_b x
  have hb := n29_b_ne hx
  obtain ⟨hA, hB⟩ := n33_m_ht_pos hb hδ hδ'
  have e1 : -n28_cb x = ((-(1 / 2) : ℝ) : ℂ) * (I * b) + ((-(1 / 2) : ℝ) : ℂ) * (I / b) := by
    rw [n28_cb, n33_m_n27_b hx]; push_cast; ring
  have e2 : y = ((-(m + 1 / 2) : ℝ) : ℂ) * (I / b) + ((-(n + 1 / 2) : ℝ) : ℂ) * (I * b) := by
    rw [hy]; push_cast; ring
  rw [e1, e2, n33_m_ht_add, n33_m_ht_add, n33_m_ht_smul, n33_m_ht_smul, n33_m_ht_smul,
    n33_m_ht_smul] at h
  have hm : (0 : ℝ) ≤ m := m.cast_nonneg
  have hn : (0 : ℝ) ≤ n := n.cast_nonneg
  nlinarith [mul_nonneg hm hB.le, mul_nonneg hn hA.le]

/-- A point strictly between the heights of `s₋₁` and `s₀` is not a pole of the kernel
`1/(1 + e^{2πy/b}/w̃)`, `w̃ = e^{2πic₀/x}`. -/
theorem n33_m_ker_ne_zero {x y c₀ : ℂ} {δ : ℝ} (hx : 0 < x.re) (hδ : 0 < δ)
    (hδ' : δ < π / 2 - |arg (z9_b x)|) (h1 : n28_ht δ (n28_s x c₀ (-1)) < n28_ht δ y)
    (h2 : n28_ht δ y < n28_ht δ (n28_s x c₀ 0)) :
    1 + cexp (2 * π * y / z9_b x) / cexp (2 * π * I * c₀ / x) ≠ 0 := by
  intro h0
  set b := z9_b x
  have hb := n29_b_ne hx
  have hx0 := n29_ne_zero_of_re hx
  have hpi : (π : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
  obtain ⟨hA, -⟩ := n33_m_ht_pos hb hδ hδ'
  have h3 : cexp (2 * π * y / b - 2 * π * I * c₀ / x - π * I) = 1 := by
    rw [Complex.exp_sub, Complex.exp_sub, Complex.exp_pi_mul_I]
    have : cexp (2 * π * y / b) / cexp (2 * π * I * c₀ / x) = -1 := by linear_combination h0
    rw [this]; norm_num
  obtain ⟨k, hk⟩ := Complex.exp_eq_one_iff.1 h3
  have hsk : ∀ j : ℤ, n28_s x c₀ j = n28_s x c₀ 0 + ((j : ℝ) : ℂ) * (I * b) := by
    intro j; rw [n28_s, n28_s, n33_m_n27_b hx]; push_cast; ring
  have hy : y = n28_s x c₀ k := by
    have e3 : 2 * π * y / b = k * (2 * π * I) + 2 * π * I * c₀ / x + π * I := by
      linear_combination hk
    have e4 : y = b / (2 * π) * (2 * π * y / b) := by
      field_simp; try exact (mul_div_cancel_right₀ y hb).symm
    rw [e4, e3, n28_s, n33_m_n27_b hx]; field_simp; ring
  have hy' : n28_ht δ y = n28_ht δ (n28_s x c₀ 0) + k * n28_ht δ (I * b) := by
    rw [hy, hsk, n33_m_ht_add, n33_m_ht_smul]
  have hm1 : n28_ht δ (n28_s x c₀ (-1)) = n28_ht δ (n28_s x c₀ 0) - n28_ht δ (I * b) := by
    rw [hsk (-1), n33_m_ht_add, n33_m_ht_smul]; push_cast; ring
  rw [hy'] at h1 h2
  rw [hm1] at h1
  rcases le_or_gt 0 k with hk0 | hk0
  · have : (0 : ℝ) ≤ k := by exact_mod_cast hk0
    nlinarith
  · have : (k : ℝ) ≤ -1 := by exact_mod_cast (show k ≤ -1 by omega)
    nlinarith

/-- The point `e^{−iδ}(ih₀ + s)` of the line has height `h₀`. -/
lemma n33_m_ht_line (δ h₀ s : ℝ) :
    n28_ht δ (cexp (-(δ * I)) * (h₀ * I) + s * cexp (-(δ * I))) = h₀ := by
  rw [n33_m_ht_add, n33_m_ht_smul, n28_ht_line, n28_ht_dir, mul_zero, add_zero]

lemma n33_m_n27_b_continuousAt {a : ℝ} (ha : 0 < a) : ContinuousAt n27_b (a : ℂ) := by
  have ha' : 0 < (a : ℂ).re := by simpa using ha
  refine (n29_differentiableAt_b ha').continuousAt.congr ?_
  filter_upwards [continuousAt_const.eventually_lt continuous_re.continuousAt ha'] with x hx
  exact (n33_m_n27_b hx).symm

/-- **Admissibility is open**: if the line `e^{−iδ}(ih₀ + ℝ)` is admissible for the strip `0` at
`(a, c₀)`, `a > 0`, it is admissible at every `(x, c₀′)` near `(a, c₀)`. -/
theorem n33_m_adm_eventually {a : ℝ} (ha : 0 < a) {c₀ : ℂ} {δ h₀ : ℝ}
    (hadm : n28_adm (a : ℂ) c₀ δ h₀) :
    ∀ᶠ p in 𝓝 ((a : ℂ), c₀), 0 < p.1.re ∧ n28_adm p.1 p.2 δ h₀ := by
  obtain ⟨hδ, hδ', h1, h2, h3⟩ := hadm
  have ha' : 0 < (a : ℂ).re := by simpa using ha
  have hane : (a : ℂ) ≠ 0 := by exact_mod_cast ha.ne'
  have hb : ContinuousAt (fun p : ℂ × ℂ ↦ n27_b p.1) ((a : ℂ), c₀) :=
    (n33_m_n27_b_continuousAt ha).comp_of_eq (f := fun p : ℂ × ℂ ↦ p.1)
      continuous_fst.continuousAt rfl
  have hba : n27_b (a : ℂ) = (Real.sqrt a : ℂ) := by rw [n33_m_n27_b ha', n29_b_real ha]
  have hslit : n27_b (a : ℂ) ∈ slitPlane := by
    rw [hba]; exact Or.inl (by simpa using Real.sqrt_pos.2 ha)
  have harg : ContinuousAt (fun p : ℂ × ℂ ↦ π / 2 - |arg (n27_b p.1)|) ((a : ℂ), c₀) :=
    continuousAt_const.sub ((continuousAt_arg hslit).comp_of_eq hb rfl).abs
  have hs : ∀ k : ℤ, ContinuousAt (fun p : ℂ × ℂ ↦ n28_ht δ (n28_s p.1 p.2 k)) ((a : ℂ), c₀) := by
    intro k
    simp only [n28_ht, n28_s]
    refine continuous_im.continuousAt.comp ((hb.mul ?_).mul continuousAt_const)
    exact continuousAt_const.add ((continuousAt_const.mul continuous_snd.continuousAt).div
      continuous_fst.continuousAt hane)
  have hcb : ContinuousAt (fun p : ℂ × ℂ ↦ n28_ht δ (-n28_cb p.1)) ((a : ℂ), c₀) := by
    have hb0 : n27_b (a : ℂ) ≠ 0 := by
      rw [hba]; exact_mod_cast (Real.sqrt_pos.2 ha).ne'
    simp only [n28_ht, n28_cb]
    refine continuous_im.continuousAt.comp (ContinuousAt.mul ?_ continuousAt_const)
    exact ((continuousAt_const.mul (hb.add (continuousAt_const.div hb hb0))).div
      continuousAt_const two_ne_zero).neg
  filter_upwards [continuousAt_const.eventually_lt (continuous_re.comp continuous_fst).continuousAt
      ha', continuousAt_const.eventually_lt harg hδ', (hs (-1)).eventually_lt continuousAt_const h1,
    hcb.eventually_lt continuousAt_const h2, continuousAt_const.eventually_lt (hs 0) h3]
    with p k1 k2 k3 k4 k5
  exact ⟨k1, hδ, k2, k3, k4, k5⟩

end MockTheta.N33
