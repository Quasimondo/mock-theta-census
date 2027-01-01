module

public import MockTheta.N34LDefs
import MockTheta.N33EBase
import Mathlib.Tactic

/-!
# v35 Lemma L (i), (ii): the elementary geometry of the admissible lines

For `Im x > 0`, `b = z9_b x`, `κ = c₀ + x/2`:

* `n34_l_s x c₀ k = i(κ + kx)/b` and `s_{k+1} = s_k + ib`;
* `h_δ(s_k) − h_δ(−c_b) = Im(z·e^{iδ})` with `z = iu/b`, `u = κ + kx + (x+1)/2`;
* `w ∈ Σ(x)` iff `Im z ≤ 0` and `Re(z·b̄) ≤ 0` (`z = i(w + (x+1)/2)/b`); `Σ(x)` is closed and
  convex;
* Lemma L (i): an admissible line for the strip `k` exists iff `κ + kx ∉ Σ(x)`;
* Lemma L (ii): admissible directions persist from `k` to `k + 1`, the sets `𝒜_k` increase and
  exhaust `ℂ`;
* the admissibility condition is open in `c₀`, and the heights of all `s_n` lie on the correct
  side of an admissible line.
-/

@[expose] public section

open Complex Set Filter Topology MeasureTheory Metric
open scoped Real

noncomputable section

namespace MockTheta.N34

open MockTheta.Z9 MockTheta.N27 MockTheta.N28 MockTheta.N33

/-! ### Basic facts on `b = √x` -/

/-- `Re b > 0`. -/
lemma n34_l_g_b_re_pos {x : ℂ} (hx : 0 < x.im) : 0 < (z9_b x).re := (z9_b_re_im_pos hx).1

/-- `Im b > 0`. -/
lemma n34_l_g_b_im_pos {x : ℂ} (hx : 0 < x.im) : 0 < (z9_b x).im := (z9_b_re_im_pos hx).2

/-- `|arg b| = arg b`. -/
lemma n34_l_g_abs_arg {x : ℂ} (hx : 0 < x.im) : |arg (z9_b x)| = arg (z9_b x) :=
  (n33_arg_b_upper hx).symm

/-- `arg b > 0`. -/
lemma n34_l_g_arg_pos {x : ℂ} (hx : 0 < x.im) : 0 < arg (z9_b x) := (z9_arg_b hx).1

/-- `arg b < π/2`. -/
lemma n34_l_g_arg_lt {x : ℂ} (hx : 0 < x.im) : arg (z9_b x) < π / 2 := (z9_arg_b hx).2

/-- For `Im x > 0` the two square roots `n27_b x = 1/√(1/x)` and `z9_b x = √x` agree. -/
lemma n34_l_g_n27_b {x : ℂ} (hx : 0 < x.im) : n27_b x = z9_b x := by
  rw [n27_b, n33_b_inv (mem_slitPlane_iff.2 (Or.inr hx.ne')), inv_inv]

/-! ### The poles `s_k` -/

/-- `s_n = s_k + (n − k)·ib`. -/
lemma n34_l_g_s_sub (x c₀ : ℂ) (n k : ℤ) :
    n34_l_s x c₀ n = n34_l_s x c₀ k + (((n : ℝ) - k : ℝ) : ℂ) * (I * z9_b x) := by
  unfold n34_l_s; push_cast; ring

/-- `s_{k+1} = s_k + ib`. -/
lemma n34_l_g_s_succ (x c₀ : ℂ) (k : ℤ) :
    n34_l_s x c₀ (k + 1) = n34_l_s x c₀ k + I * z9_b x := by
  unfold n34_l_s; push_cast; ring

/-- `s_k = i(c₀ + x/2 + kx)/b`. -/
lemma n34_l_g_s_eq {x : ℂ} (hx : 0 < x.im) (c₀ : ℂ) (k : ℤ) :
    n34_l_s x c₀ k = I * (c₀ + x / 2 + k * x) / z9_b x := by
  have hb := z9_b_ne_zero hx
  have h2 := z9_b_sq hx
  unfold n34_l_s
  generalize z9_b x = b at hb h2
  subst h2
  field_simp
  ring

/-- `s_k = −c_b + i(c₀ + x/2 + kx + (x+1)/2)/b`. -/
lemma n34_l_g_s_cb {x : ℂ} (hx : 0 < x.im) (c₀ : ℂ) (k : ℤ) :
    n34_l_s x c₀ k = -n34_l_cb x + I * (c₀ + x / 2 + k * x + (x + 1) / 2) / z9_b x := by
  have hb := z9_b_ne_zero hx
  have h2 := z9_b_sq hx
  unfold n34_l_s n34_l_cb
  generalize z9_b x = b at hb h2
  subst h2
  field_simp
  ring

/-! ### Heights -/

/-- `h_δ(z) = Im z·cos δ + Re z·sin δ`. -/
lemma n34_l_g_ht_eq (δ : ℝ) (z : ℂ) :
    n28_ht δ z = z.im * Real.cos δ + z.re * Real.sin δ := by
  rw [n28_ht, exp_mul_I]
  simp [mul_im, cos_ofReal_re, sin_ofReal_re]
  ring

/-- The height `h_δ(z)` is continuous in `δ`. -/
lemma n34_l_g_ht_continuous (z : ℂ) : Continuous fun δ : ℝ ↦ n28_ht δ z := by
  unfold n28_ht; fun_prop

/-- `h_δ(s_n) = h_δ(s_k) + (n − k)·h_δ(ib)`. -/
lemma n34_l_g_ht_s_sub (δ : ℝ) (x c₀ : ℂ) (n k : ℤ) :
    n28_ht δ (n34_l_s x c₀ n) =
      n28_ht δ (n34_l_s x c₀ k) + ((n : ℝ) - k) * n28_ht δ (I * z9_b x) := by
  rw [n34_l_g_s_sub x c₀ n k, n33_m_ht_add, n33_m_ht_smul]

/-- Item 3: `h_δ(s_k) − h_δ(−c_b) = Re((c₀ + x/2 + kx + (x+1)/2)·e^{iδ}/b)`. -/
lemma n34_l_g_ht_diff {x : ℂ} (hx : 0 < x.im) (c₀ : ℂ) (k : ℤ) (δ : ℝ) :
    n28_ht δ (n34_l_s x c₀ k) - n28_ht δ (-n34_l_cb x) =
      ((c₀ + x / 2 + k * x + (x + 1) / 2) * cexp (δ * I) / z9_b x).re := by
  rw [n34_l_g_s_cb hx, n33_m_ht_add, add_sub_cancel_left, n28_ht]
  rw [show I * (c₀ + x / 2 + k * x + (x + 1) / 2) / z9_b x * cexp (δ * I) =
    I * ((c₀ + x / 2 + k * x + (x + 1) / 2) * cexp (δ * I) / z9_b x) by ring, I_mul_im]

/-- The same difference as the height of `z = i(c₀ + x/2 + kx + (x+1)/2)/b`. -/
lemma n34_l_g_ht_diff_z {x : ℂ} (hx : 0 < x.im) (c₀ : ℂ) (k : ℤ) (δ : ℝ) :
    n28_ht δ (n34_l_s x c₀ k) - n28_ht δ (-n34_l_cb x) =
      n28_ht δ (I * (c₀ + x / 2 + k * x + (x + 1) / 2) / z9_b x) := by
  rw [n34_l_g_s_cb hx, n33_m_ht_add, add_sub_cancel_left]

/-! ### The sector `Σ(x)` -/

/-- A point of `Σ(x)` in the coordinate `z = i(w + (x+1)/2)/b`: `z = −α − β·i/b − γ·ib` with
`α, β, γ ≥ 0` (images of the generators `ib`, `−1`, `−x`). -/
lemma n34_l_g_z_of_mem {x : ℂ} (hx : 0 < x.im) {w : ℂ} (hw : w ∈ n34_l_Sigma x) :
    ∃ α β γ : ℝ, 0 ≤ α ∧ 0 ≤ β ∧ 0 ≤ γ ∧
      I * (w + (x + 1) / 2) / z9_b x =
        -(α : ℂ) - (β : ℂ) * (I / z9_b x) - (γ : ℂ) * (I * z9_b x) := by
  obtain ⟨α, β, γ, hα, hβ, hγ, rfl⟩ := hw
  refine ⟨α, β, γ, hα, hβ, hγ, ?_⟩
  have hb := z9_b_ne_zero hx
  have h2 := z9_b_sq hx
  generalize z9_b x = b at hb h2
  subst h2
  field_simp
  ring_nf
  rw [I_sq]
  ring

/-- Item 4: `w ∈ Σ(x)` iff `Im z ≤ 0` and `Re(z·b̄) ≤ 0`, `z = i(w + (x+1)/2)/b`. -/
lemma n34_l_g_mem_Sigma_iff {x : ℂ} (hx : 0 < x.im) (w : ℂ) :
    w ∈ n34_l_Sigma x ↔ (I * (w + (x + 1) / 2) / z9_b x).im ≤ 0 ∧
      (I * (w + (x + 1) / 2) / z9_b x * (starRingEnd ℂ) (z9_b x)).re ≤ 0 := by
  have hp := n34_l_g_b_re_pos hx
  have hq := n34_l_g_b_im_pos hx
  have hb := z9_b_ne_zero hx
  have h2 := z9_b_sq hx
  constructor
  · intro hw
    obtain ⟨α, β, γ, hα, hβ, hγ, hz⟩ := n34_l_g_z_of_mem hx hw
    rw [hz]
    generalize z9_b x = b at hp hq hb h2
    have hN : 0 < normSq b := normSq_pos.2 hb
    have him : (-(α : ℂ) - β * (I / b) - γ * (I * b)).im = -(β * (b.re / normSq b)) - γ * b.re :=
      by simp [div_im]
    have hre : (-(α : ℂ) - β * (I / b) - γ * (I * b)).re = -α - β * (b.im / normSq b) + γ * b.im :=
      by simp [div_re]
    have h3 : 0 ≤ β * (b.re / normSq b) := by positivity
    have h4 : 0 ≤ β * (b.re * b.im / normSq b) := by positivity
    refine ⟨by rw [him]; nlinarith [mul_nonneg hγ hp.le], ?_⟩
    rw [mul_re, him, hre, conj_re, conj_im]
    have e : (-α - β * (b.im / normSq b) + γ * b.im) * b.re -
        (-(β * (b.re / normSq b)) - γ * b.re) * -b.im =
        -(α * b.re) - 2 * (β * (b.re * b.im / normSq b)) := by ring
    rw [e]
    nlinarith [mul_nonneg hα hp.le]
  · rintro ⟨h1, h2'⟩
    set z := I * (w + (x + 1) / 2) / z9_b x with hz
    have hre : (z * (starRingEnd ℂ) (z9_b x)).re = z.re * (z9_b x).re + z.im * (z9_b x).im := by
      simp [mul_re]
    rw [hre] at h2'
    have hp0 : (z9_b x).re ≠ 0 := hp.ne'
    refine ⟨-(z.re * (z9_b x).re + z.im * (z9_b x).im) / (z9_b x).re, 0, -z.im / (z9_b x).re,
      div_nonneg (by linarith) hp.le, le_rfl, div_nonneg (by linarith) hp.le, ?_⟩
    have hzb : z * z9_b x = I * (w + (x + 1) / 2) := by
      rw [hz]; field_simp
    have hz' : z = -(((-(z.re * (z9_b x).re + z.im * (z9_b x).im) / (z9_b x).re : ℝ)) : ℂ) -
        ((-z.im / (z9_b x).re : ℝ) : ℂ) * (I * z9_b x) := by
      apply Complex.ext
      · simp
        field_simp
        ring
      · simp
        field_simp
    clear_value z
    rw [hz'] at hzb
    generalize (-(z.re * (z9_b x).re + z.im * (z9_b x).im) / (z9_b x).re : ℝ) = α at hzb ⊢
    generalize (-z.im / (z9_b x).re : ℝ) = γ at hzb ⊢
    generalize z9_b x = b at hzb h2 ⊢
    subst h2
    push_cast
    linear_combination I * hzb + (w + 1 / 2 + b ^ 2 / 2 + b ^ 2 * γ) * I_sq
/-- `Σ(x)` is closed. -/
lemma n34_l_g_Sigma_closed {x : ℂ} (hx : 0 < x.im) : IsClosed (n34_l_Sigma x) := by
  have e : n34_l_Sigma x = {w | (I * (w + (x + 1) / 2) / z9_b x).im ≤ 0} ∩
      {w | (I * (w + (x + 1) / 2) / z9_b x * (starRingEnd ℂ) (z9_b x)).re ≤ 0} := by
    ext w; exact n34_l_g_mem_Sigma_iff hx w
  rw [e]
  exact (isClosed_le (by fun_prop) continuous_const).inter
    (isClosed_le (by fun_prop) continuous_const)

/-- `Σ(x)` is convex. -/
lemma n34_l_g_Sigma_convex (x : ℂ) : Convex ℝ (n34_l_Sigma x) := by
  intro w₁ h₁ w₂ h₂ a c ha hc hac
  obtain ⟨α₁, β₁, γ₁, hα₁, hβ₁, hγ₁, rfl⟩ := h₁
  obtain ⟨α₂, β₂, γ₂, hα₂, hβ₂, hγ₂, rfl⟩ := h₂
  refine ⟨a * α₁ + c * α₂, a * β₁ + c * β₂, a * γ₁ + c * γ₂, by positivity, by positivity,
    by positivity, ?_⟩
  have hac' : (a : ℂ) + (c : ℂ) = 1 := by exact_mod_cast hac
  simp only [Complex.real_smul]
  push_cast
  linear_combination (-(x + 1) / 2) * hac'

/-! ### Directions with positive height -/

/-- If `Im z > 0` or `Re(z·b̄) > 0`, some admissible direction `δ` gives `z` positive height. -/
lemma n34_l_g_exists_dir {x : ℂ} (hx : 0 < x.im) {z : ℂ}
    (hz : ¬(z.im ≤ 0 ∧ (z * (starRingEnd ℂ) (z9_b x)).re ≤ 0)) :
    ∃ δ : ℝ, 0 < δ ∧ δ < π / 2 - |arg (z9_b x)| ∧ 0 < n28_ht δ z := by
  have hp := n34_l_g_b_re_pos hx
  have hq := n34_l_g_b_im_pos hx
  have hb := z9_b_ne_zero hx
  rw [n34_l_g_abs_arg hx]
  set δm := π / 2 - arg (z9_b x) with hδm
  have hm : 0 < δm := by have := n34_l_g_arg_lt hx; linarith
  have hc := n34_l_g_ht_continuous z
  rw [not_and_or, not_le, not_le] at hz
  rcases hz with hz | hz
  · have h0 : 0 < n28_ht 0 z := by simpa [n28_ht] using hz
    have hev : ∀ᶠ δ in 𝓝[>] (0 : ℝ), 0 < n28_ht δ z ∧ δ ∈ Ioo 0 δm :=
      (((hc.tendsto 0).eventually (lt_mem_nhds h0)).filter_mono nhdsWithin_le_nhds).and
        (Ioo_mem_nhdsGT hm)
    obtain ⟨δ, h1, h2⟩ := hev.exists
    exact ⟨δ, h2.1, h2.2, h1⟩
  · have hB : 0 < ‖z9_b x‖ := norm_pos_iff.2 hb
    have h0 : 0 < n28_ht δm z := by
      rw [n34_l_g_ht_eq, hδm, Real.cos_pi_div_two_sub, Real.sin_pi_div_two_sub, sin_arg,
        cos_arg hb]
      have e : (z * (starRingEnd ℂ) (z9_b x)).re = z.re * (z9_b x).re + z.im * (z9_b x).im := by
        simp [mul_re]
      rw [e] at hz
      have e2 : z.im * ((z9_b x).im / ‖z9_b x‖) + z.re * ((z9_b x).re / ‖z9_b x‖) =
          (z.re * (z9_b x).re + z.im * (z9_b x).im) / ‖z9_b x‖ := by ring
      rw [e2]
      positivity
    have hev : ∀ᶠ δ in 𝓝[<] δm, 0 < n28_ht δ z ∧ δ ∈ Ioo 0 δm :=
      (((hc.tendsto δm).eventually (lt_mem_nhds h0)).filter_mono nhdsWithin_le_nhds).and
        (Ioo_mem_nhdsLT hm)
    obtain ⟨δ, h1, h2⟩ := hev.exists
    exact ⟨δ, h2.1, h2.2, h1⟩

/-- For an admissible direction and `w ∈ Σ(x)`, the height of `z = i(w + (x+1)/2)/b` is `≤ 0`. -/
lemma n34_l_g_ht_nonpos {x : ℂ} (hx : 0 < x.im) {w : ℂ} (hw : w ∈ n34_l_Sigma x) {δ : ℝ}
    (hδ : 0 < δ) (hδ' : δ < π / 2 - |arg (z9_b x)|) :
    n28_ht δ (I * (w + (x + 1) / 2) / z9_b x) ≤ 0 := by
  obtain ⟨α, β, γ, hα, hβ, hγ, hz⟩ := n34_l_g_z_of_mem hx hw
  obtain ⟨h1, h2⟩ := n33_m_ht_pos (z9_b_ne_zero hx) hδ hδ'
  have h3 : 0 ≤ n28_ht δ 1 := by
    rw [n34_l_g_ht_eq]
    simp only [one_im, zero_mul, one_re, one_mul, zero_add]
    exact Real.sin_nonneg_of_nonneg_of_le_pi hδ.le (by linarith [abs_nonneg (arg (z9_b x))])
  have e : n28_ht δ (-(α : ℂ) - (β : ℂ) * (I / z9_b x) - (γ : ℂ) * (I * z9_b x)) =
      -α * n28_ht δ 1 - β * n28_ht δ (I / z9_b x) - γ * n28_ht δ (I * z9_b x) := by
    simp only [n28_ht, sub_mul, neg_mul, mul_assoc, sub_im, neg_im, im_ofReal_mul, one_mul]
  rw [hz, e]
  nlinarith [mul_nonneg hα h3, mul_nonneg hβ h2.le, mul_nonneg hγ h1.le]

/-! ### Lemma L (i) -/

/-- **Lemma L (i) of v35.** Let `Im x > 0`, `κ = c₀ + x/2` and `k ∈ ℤ`. A line
`e^{−iδ}(ih₀ + ℝ)` admissible for the strip `k` (`0 < δ < π/2 − |arg b|` and
`max(h_δ(s_{k−1}), h_δ(−c_b)) < h₀ < h_δ(s_k)`) exists if and only if `κ + kx ∉ Σ(x)`, where
`Σ(x) = −(x + 1)/2 + cone(ib, −1, −x)`, that is iff `κ ∈ 𝒜_k`.

Scope: only `Im x > 0` (`b = √x` with `0 < arg b < π/2`), with `κ` written as `c₀ + x/2` and
the line written `e^{−iδ}(ih₀ + ℝ)` with height `h_δ(y) = Im(y·e^{iδ})` as in `n28_adm`;
`Σ(x)` is the closed convex cone `n34_l_Sigma x` (closed and convex: `n34_l_g_Sigma_closed`,
`n34_l_g_Sigma_convex`). Only the geometry of the poles is formalised, not the integrals `J_k`.
[formalises: v35 Lemma L (i)] -/
theorem n34_l_lemmaL_i {x : ℂ} (hx : 0 < x.im) (c₀ : ℂ) (k : ℤ) :
    (∃ δ h₀ : ℝ, n34_l_adm x c₀ k δ h₀) ↔ c₀ + x / 2 ∈ n34_l_cA x k := by
  constructor
  · rintro ⟨δ, h₀, hδ, hδ', -, h2, h3⟩ hmem
    have := n34_l_g_ht_nonpos hx hmem hδ hδ'
    have hd := n34_l_g_ht_diff_z hx c₀ k δ
    linarith
  · intro hmem
    have hz := mt (n34_l_g_mem_Sigma_iff hx _).2 hmem
    obtain ⟨δ, hδ, hδ', hpos⟩ := n34_l_g_exists_dir hx hz
    have hd := n34_l_g_ht_diff_z hx c₀ k δ
    have hs := n34_l_g_ht_s_sub δ x c₀ k (k - 1)
    have hI := (n33_m_ht_pos (z9_b_ne_zero hx) hδ hδ').1
    push_cast at hs
    have hM : max (n28_ht δ (n34_l_s x c₀ (k - 1))) (n28_ht δ (-n34_l_cb x)) <
        n28_ht δ (n34_l_s x c₀ k) := max_lt (by nlinarith) (by linarith)
    have h1 := le_max_left (n28_ht δ (n34_l_s x c₀ (k - 1))) (n28_ht δ (-n34_l_cb x))
    have h2 := le_max_right (n28_ht δ (n34_l_s x c₀ (k - 1))) (n28_ht δ (-n34_l_cb x))
    exact ⟨δ, (max (n28_ht δ (n34_l_s x c₀ (k - 1))) (n28_ht δ (-n34_l_cb x)) +
      n28_ht δ (n34_l_s x c₀ k)) / 2, hδ, hδ', by linarith, by linarith, by linarith⟩

/-! ### Lemma L (ii) -/

/-- An admissible direction for `k` is admissible for `k + 1`. -/
lemma n34_l_g_adm_succ {x : ℂ} (hx : 0 < x.im) {c₀ : ℂ} {k : ℤ} {δ h₀ : ℝ}
    (h : n34_l_adm x c₀ k δ h₀) : ∃ h₁, n34_l_adm x c₀ (k + 1) δ h₁ := by
  obtain ⟨hδ, hδ', -, h2, h3⟩ := h
  have hI := (n33_m_ht_pos (z9_b_ne_zero hx) hδ hδ').1
  have hs : n28_ht δ (n34_l_s x c₀ (k + 1)) = n28_ht δ (n34_l_s x c₀ k) + n28_ht δ (I * z9_b x) :=
    by rw [n34_l_g_s_succ, n33_m_ht_add]
  refine ⟨(n28_ht δ (n34_l_s x c₀ k) + n28_ht δ (n34_l_s x c₀ (k + 1))) / 2, hδ, hδ', ?_,
    by linarith, by linarith⟩
  rw [add_sub_cancel_right]
  linarith

/-- An admissible direction for `k` is admissible for every `k' ≥ k`. -/
lemma n34_l_g_adm_mono {x : ℂ} (hx : 0 < x.im) {c₀ : ℂ} {k : ℤ} {δ h₀ : ℝ}
    (h : n34_l_adm x c₀ k δ h₀) : ∀ k₁ : ℤ, k ≤ k₁ → ∃ h₁, n34_l_adm x c₀ k₁ δ h₁ := by
  intro k₁ hk
  obtain ⟨m, rfl⟩ : ∃ m : ℕ, k₁ = k + m := ⟨(k₁ - k).toNat, by omega⟩
  induction m with
  | zero => exact ⟨h₀, by simpa using h⟩
  | succ m ih =>
    obtain ⟨h₁, h₁'⟩ := ih (by omega)
    rw [Nat.cast_succ, ← add_assoc]
    exact n34_l_g_adm_succ hx h₁'

/-- `𝒜_k ⊆ 𝒜_{k+1}`. -/
lemma n34_l_g_cA_succ {x : ℂ} (hx : 0 < x.im) (k : ℤ) : n34_l_cA x k ⊆ n34_l_cA x (k + 1) := by
  intro κ hκ
  have e : κ = κ - x / 2 + x / 2 := by ring
  rw [e] at hκ ⊢
  obtain ⟨δ, h₀, h⟩ := (n34_l_lemmaL_i hx _ k).2 hκ
  obtain ⟨h₁, h₁'⟩ := n34_l_g_adm_succ hx h
  exact (n34_l_lemmaL_i hx _ (k + 1)).1 ⟨δ, h₁, h₁'⟩

/-- `𝒜_k ⊆ 𝒜_{k'}` for `k ≤ k'`. -/
lemma n34_l_g_cA_mono {x : ℂ} (hx : 0 < x.im) {k k₁ : ℤ} (hk : k ≤ k₁) :
    n34_l_cA x k ⊆ n34_l_cA x k₁ := by
  obtain ⟨m, rfl⟩ : ∃ m : ℕ, k₁ = k + m := ⟨(k₁ - k).toNat, by omega⟩
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Nat.cast_succ, ← add_assoc]
    exact (ih (by omega)).trans (n34_l_g_cA_succ hx _)

/-- `z_k = z_0 + k·ib` for `z_k = i(κ + kx + (x+1)/2)/b`. -/
lemma n34_l_g_z_shift {x : ℂ} (hx : 0 < x.im) (κ : ℂ) (k : ℤ) :
    I * (κ + k * x + (x + 1) / 2) / z9_b x =
      I * (κ + (x + 1) / 2) / z9_b x + (k : ℂ) * (I * z9_b x) := by
  have hb := z9_b_ne_zero hx
  have h2 := z9_b_sq hx
  generalize z9_b x = b at hb h2
  subst h2
  field_simp
  ring

/-- Every `κ` lies in `𝒜_k` for all large `k`. -/
lemma n34_l_g_cA_eventually {x : ℂ} (hx : 0 < x.im) (κ : ℂ) :
    ∃ K : ℤ, ∀ k ≥ K, κ ∈ n34_l_cA x k := by
  have hp := n34_l_g_b_re_pos hx
  set z₀ := I * (κ + (x + 1) / 2) / z9_b x
  refine ⟨⌈-z₀.im / (z9_b x).re⌉ + 1, fun k hk hmem ↦ ?_⟩
  have h1 := ((n34_l_g_mem_Sigma_iff hx _).1 hmem).1
  rw [n34_l_g_z_shift hx κ k] at h1
  have e : (z₀ + (k : ℂ) * (I * z9_b x)).im = z₀.im + k * (z9_b x).re := by
    rw [add_im, show (k : ℂ) = ((k : ℝ) : ℂ) by push_cast; rfl, im_ofReal_mul, I_mul_im]
  rw [e] at h1
  have hk' : (⌈-z₀.im / (z9_b x).re⌉ : ℝ) + 1 ≤ k := by exact_mod_cast hk
  have hc := Int.le_ceil (-z₀.im / (z9_b x).re)
  have h3 : -z₀.im / (z9_b x).re < k := by linarith
  rw [div_lt_iff₀ hp] at h3
  linarith

/-- **Lemma L (ii) of v35.** Let `Im x > 0`. (a) A direction `δ` admissible for the strip `k`
(with some height `h₀`) is admissible for the strip `k + 1` (with some height `h₁`);
(b) hence the sets `𝒜_k = {κ : κ + kx ∉ Σ(x)}` increase with `k`; (c) every `κ` lies in `𝒜_k`
for all large `k`.

Scope: only `Im x > 0`, with `κ = c₀ + x/2` and the line `e^{−iδ}(ih₀ + ℝ)` as in `n28_adm`;
(b) is derived from (a) through Lemma L (i) (`n34_l_lemmaL_i`), and (c) directly from the
characterisation of `Σ(x)` (the poles move by `ib`, whose imaginary part is positive). The
iterated forms are `n34_l_g_adm_mono` and `n34_l_g_cA_mono`.
[formalises: v35 Lemma L (ii)] -/
theorem n34_l_lemmaL_ii {x : ℂ} (hx : 0 < x.im) (c₀ : ℂ) :
    (∀ (k : ℤ) (δ h₀ : ℝ), n34_l_adm x c₀ k δ h₀ → ∃ h₁, n34_l_adm x c₀ (k + 1) δ h₁) ∧
      (∀ k : ℤ, n34_l_cA x k ⊆ n34_l_cA x (k + 1)) ∧
      (∀ κ : ℂ, ∃ K : ℤ, ∀ k ≥ K, κ ∈ n34_l_cA x k) :=
  ⟨fun _ _ _ h ↦ n34_l_g_adm_succ hx h, n34_l_g_cA_succ hx, n34_l_g_cA_eventually hx⟩

/-! ### Further properties of admissible lines -/

/-- For `Im x > 0` admissibility for the strip `0` is `n28_adm`. -/
lemma n34_l_g_adm_zero_iff {x : ℂ} (hx : 0 < x.im) {c₀ : ℂ} {δ h₀ : ℝ} :
    n34_l_adm x c₀ 0 δ h₀ ↔ n28_adm x c₀ δ h₀ := by
  unfold n34_l_adm n28_adm n28_s n28_cb n34_l_s n34_l_cb
  rw [n34_l_g_n27_b hx]
  norm_num

/-- The set of `c₀` for which a fixed line is admissible for the strip `k` is open. -/
lemma n34_l_g_adm_isOpen (x : ℂ) (k : ℤ) (δ h₀ : ℝ) :
    IsOpen {c₀ : ℂ | n34_l_adm x c₀ k δ h₀} := by
  have hc : ∀ n : ℤ, Continuous fun c₀ : ℂ ↦ n28_ht δ (n34_l_s x c₀ n) := by
    intro n; unfold n28_ht n34_l_s; fun_prop
  simp only [n34_l_adm, Set.ofPred_and]
  exact isOpen_const.inter (isOpen_const.inter ((isOpen_lt (hc _) continuous_const).inter
    (isOpen_const.inter (isOpen_lt continuous_const (hc _)))))

/-- On an admissible line for the strip `k`, `h_δ(s_n) < h₀` for `n ≤ k − 1` and `h₀ < h_δ(s_n)`
for `n ≥ k`. -/
lemma n34_l_g_ht_s_side {x : ℂ} (hx : 0 < x.im) {c₀ : ℂ} {k : ℤ} {δ h₀ : ℝ}
    (h : n34_l_adm x c₀ k δ h₀) (n : ℤ) :
    (n ≤ k - 1 → n28_ht δ (n34_l_s x c₀ n) < h₀) ∧ (k ≤ n → h₀ < n28_ht δ (n34_l_s x c₀ n)) := by
  obtain ⟨hδ, hδ', h1, -, h3⟩ := h
  have hI := (n33_m_ht_pos (z9_b_ne_zero hx) hδ hδ').1
  constructor
  · intro hn
    have hs := n34_l_g_ht_s_sub δ x c₀ n (k - 1)
    have hn' : ((n : ℝ) - ((k - 1 : ℤ) : ℝ)) ≤ 0 := by
      have : ((n : ℤ) : ℝ) ≤ ((k - 1 : ℤ) : ℝ) := by exact_mod_cast hn
      linarith
    nlinarith
  · intro hn
    have hs := n34_l_g_ht_s_sub δ x c₀ n k
    have hn' : 0 ≤ ((n : ℝ) - k) := by
      have : (k : ℝ) ≤ n := by exact_mod_cast hn
      linarith
    nlinarith

/-- On an admissible line no kernel pole `s_n` has height `h₀`. -/
lemma n34_l_g_ht_s_ne {x : ℂ} (hx : 0 < x.im) {c₀ : ℂ} {k : ℤ} {δ h₀ : ℝ}
    (h : n34_l_adm x c₀ k δ h₀) (n : ℤ) : n28_ht δ (n34_l_s x c₀ n) ≠ h₀ := by
  obtain ⟨h1, h2⟩ := n34_l_g_ht_s_side hx h n
  rcases le_or_gt k n with hn | hn
  · exact (h2 hn).ne'
  · exact (h1 (by omega)).ne

end MockTheta.N34
