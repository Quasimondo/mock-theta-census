module

public import MockTheta.N44P302
public import MockTheta.N74FV
import Mathlib.Tactic

/-!
# v284 Lemma P400 (b): global concavity of `Re V_α` on `ℝ × [−2π/3, 2π/3]`

* `n77_aa1_re_U2_eq`: `∂²_s Re V_α(s + iy) = Re U″(s + iy) = −(2 + 3e^s cos y + e^{2s})/
  (1 + 2e^s cos y + e^{2s})`;
* `n77_aa1_re_U2_le`: for `cos y ≥ −½` this is `≤ −(3/2 − √3/3)`, attained at `cos y = −½`,
  `e^s = 2 + √3` (`n77_aa1_re_U2_attain`);
* `n77_aa1_Xs`: the saddle `X*(α)` for `|α| ≤ ½` (`−log w` for `|α| < ½`, `±2πi/3` at `±½`);
* `n77_aa1_P400b`: the statement of the text.
-/

@[expose] public section

open Complex Set Filter Topology
open scoped Real

noncomputable section

namespace MockTheta.N77

open MockTheta.V189 MockTheta.Z8 MockTheta.Z2 MockTheta.Z10 MockTheta.N44 MockTheta.N74

/-- `Re U″(s + iy) = −(2 + 3e^s cos y + e^{2s})/(1 + 2e^s cos y + e^{2s})` for `|y| < π`. -/
theorem n77_aa1_re_U2_eq {s y : ℝ} (hy : |y| < π) :
    (z8_U2 ((s : ℂ) + y * I)).re = -(2 + 3 * Real.exp s * Real.cos y + Real.exp s ^ 2) /
      (1 + 2 * Real.exp s * Real.cos y + Real.exp s ^ 2) := by
  have hX : ((s : ℂ) + y * I) ∈ z10_St := z10_mem_St hy
  have hne : 1 + cexp (-((s : ℂ) + y * I)) ≠ 0 := z10_one_add_ne hX
  set v := cexp ((s : ℂ) + y * I) with hv
  have hv0 : v ≠ 0 := Complex.exp_ne_zero _
  have hinv : cexp (-((s : ℂ) + y * I)) = v⁻¹ := by rw [hv, Complex.exp_neg]
  have h1v : 1 + v ≠ 0 := by
    intro h; apply hne; rw [hinv]
    have : v = -1 := by linear_combination h
    rw [this]; norm_num
  have e : z8_U2 ((s : ℂ) + y * I) = -1 - 1 / (1 + v) := by
    have : v⁻¹ / (1 + v⁻¹) = 1 / (1 + v) := by
      field_simp; rw [add_comm v 1, div_self h1v]
    rw [z8_U2, hinv, this]
  have hre : v.re = Real.exp s * Real.cos y := by rw [hv, Complex.exp_re]; simp
  have him : v.im = Real.exp s * Real.sin y := by rw [hv, Complex.exp_im]; simp
  have hD : Complex.normSq (1 + v) = 1 + 2 * Real.exp s * Real.cos y + Real.exp s ^ 2 := by
    rw [Complex.normSq_apply]
    simp only [add_re, one_re, add_im, one_im, zero_add, hre, him]
    have := Real.sin_sq_add_cos_sq y
    linear_combination (Real.exp s) ^ 2 * this
  have hD0 : Complex.normSq (1 + v) ≠ 0 := by
    rw [Ne, Complex.normSq_eq_zero]; exact h1v
  have k : (z8_U2 ((s : ℂ) + y * I)).re = -1 - (1 + Real.exp s * Real.cos y) /
      (1 + 2 * Real.exp s * Real.cos y + Real.exp s ^ 2) := by
    rw [e, ← hD, ← hre]
    simp [Complex.inv_re]
  rw [hD] at hD0
  rw [k, eq_div_iff hD0, sub_mul, div_mul_cancel₀ _ hD0]
  ring

/-- The constant `κ₀ = 3/2 − √3/3` satisfies `κ₀ > 3/4`. -/
lemma n77_aa1_const_gt : 3 / 4 < 3 / 2 - √3 / 3 := by
  have h : √3 < 9 / 4 := by
    rw [Real.sqrt_lt' (by norm_num)]; norm_num
  linarith

/-- For `cos y ≥ −½` and `r > 0`: `(2 + 3rc + r²)/(1 + 2rc + r²) ≥ 3/2 − √3/3`. -/
lemma n77_aa1_ratio_ge {r c : ℝ} (hr : 0 < r) (hc : -(1 / 2) ≤ c) (hc1 : c ≤ 1) :
    3 / 2 - √3 / 3 ≤ (2 + 3 * r * c + r ^ 2) / (1 + 2 * r * c + r ^ 2) := by
  have h3 : √3 * √3 = 3 := Real.mul_self_sqrt (by norm_num)
  have h30 : 0 < √3 := by positivity
  have hD : 0 < 1 + 2 * r * c + r ^ 2 := by nlinarith [sq_nonneg (r - 1 / 2)]
  rw [le_div_iff₀ hD]
  -- the excess is `(√3/3 − ½)(r − 2 − √3)² + (2√3/3) r (c + ½)`
  have hk : 0 ≤ √3 / 3 - 1 / 2 := by
    have : 3 / 2 ≤ √3 := by rw [Real.le_sqrt (by norm_num) (by norm_num)]; norm_num
    linarith
  have key : (2 + 3 * r * c + r ^ 2) - (3 / 2 - √3 / 3) * (1 + 2 * r * c + r ^ 2) =
      (√3 / 3 - 1 / 2) * (r - 2 - √3) ^ 2 + 2 * √3 / 3 * r * (c + 1 / 2) := by
    linear_combination ((4 * r - 2 * √3 - 5) / 6) * h3
  have h1 : 0 ≤ (√3 / 3 - 1 / 2) * (r - 2 - √3) ^ 2 := mul_nonneg hk (sq_nonneg _)
  have h2 : 0 ≤ 2 * √3 / 3 * r * (c + 1 / 2) := by
    have : 0 ≤ c + 1 / 2 := by linarith
    positivity
  linarith

lemma n77_aa1_cos_ge {y : ℝ} (hy : |y| ≤ 2 * π / 3) : -(1 / 2) ≤ Real.cos y := by
  have hπ := Real.pi_pos
  rw [← Real.cos_abs]
  have := Real.cos_le_cos_of_nonneg_of_le_pi (abs_nonneg y) (by linarith) hy
  rw [show 2 * π / 3 = π - π / 3 by ring, Real.cos_pi_sub, Real.cos_pi_div_three] at this
  linarith

/-- `Re U″(s + iy) ≤ −(3/2 − √3/3)` for `|y| ≤ 2π/3`, every real `s`. -/
theorem n77_aa1_re_U2_le {s y : ℝ} (hy : |y| ≤ 2 * π / 3) :
    (z8_U2 ((s : ℂ) + y * I)).re ≤ -(3 / 2 - √3 / 3) := by
  have hπ := Real.pi_pos
  rw [n77_aa1_re_U2_eq (by linarith), neg_div, neg_le_neg_iff]
  exact n77_aa1_ratio_ge (Real.exp_pos s) (n77_aa1_cos_ge hy) (Real.cos_le_one y)

/-- The bound is attained: at `y = 2π/3`, `e^s = 2 + √3`, `Re U″ = −(3/2 − √3/3)`. -/
theorem n77_aa1_re_U2_attain :
    (z8_U2 (((Real.log (2 + √3) : ℝ) : ℂ) + ((2 * π / 3 : ℝ) : ℂ) * I)).re =
      -(3 / 2 - √3 / 3) := by
  have hπ := Real.pi_pos
  have h30 : 0 < √3 := by positivity
  have h3 : √3 * √3 = 3 := Real.mul_self_sqrt (by norm_num)
  rw [n77_aa1_re_U2_eq (by rw [abs_of_pos (by positivity)]; linarith),
    Real.exp_log (by positivity),
    show 2 * π / 3 = π - π / 3 by ring, Real.cos_pi_sub, Real.cos_pi_div_three]
  have hD : (1 + 2 * (2 + √3) * -(1 / 2) + (2 + √3) ^ 2 : ℝ) ≠ 0 := by nlinarith
  rw [div_eq_iff hD]
  linear_combination (-(√3 / 3) - 1 / 2) * h3

/-- Concavity on all of `ℝ` from a second-derivative bound. -/
lemma n77_aa1_concave_aux {h h1 h2 : ℝ → ℝ} {s₀ κ : ℝ}
    (hd : ∀ s, HasDerivAt h (h1 s) s) (hd1 : ∀ s, HasDerivAt h1 (h2 s) s)
    (hb : ∀ s, h2 s ≤ -(2 * κ)) (hc : h1 s₀ = 0) (s : ℝ) :
    h s ≤ h s₀ - κ * (s - s₀) ^ 2 := by
  set k : ℝ → ℝ := fun s ↦ h s + κ * (s - s₀) ^ 2
  set k1 : ℝ → ℝ := fun s ↦ h1 s + 2 * κ * (s - s₀)
  have hkd : ∀ s, HasDerivAt k (k1 s) s := fun s ↦ by
    have := (hd s).add (((hasDerivAt_id s).sub_const s₀).pow 2 |>.const_mul κ)
    refine this.congr_deriv ?_
    simp [k1]; ring
  have hk1d : ∀ s, HasDerivAt k1 (h2 s + 2 * κ) s := fun s ↦ by
    refine ((hd1 s).fun_add (((hasDerivAt_id s).sub_const s₀).const_mul (2 * κ))).congr_deriv ?_
    simp
  have hanti : ∀ a b, a ≤ b → k1 b ≤ k1 a := by
    intro a b hab
    rcases hab.lt_or_eq with hlt | heq
    · obtain ⟨c, hc, hc'⟩ := exists_hasDerivAt_eq_slope k1 (fun s ↦ h2 s + 2 * κ) hlt
        (fun x _ ↦ (hk1d x).continuousAt.continuousWithinAt) (fun x _ ↦ hk1d x)
      have := hb c
      rw [eq_div_iff (by linarith)] at hc'
      nlinarith
    · rw [heq]
  have hk1s : k1 s₀ = 0 := by simp [k1, hc]
  have key : k s ≤ k s₀ := by
    rcases lt_trichotomy s s₀ with hlt | heq | hgt
    · obtain ⟨c, hc, hc'⟩ := exists_hasDerivAt_eq_slope k k1 hlt
        (fun x _ ↦ (hkd x).continuousAt.continuousWithinAt) (fun x _ ↦ hkd x)
      have := hanti c s₀ hc.2.le
      rw [hk1s, eq_div_iff (by linarith)] at *
      nlinarith
    · rw [heq]
    · obtain ⟨c, hc, hc'⟩ := exists_hasDerivAt_eq_slope k k1 hgt
        (fun x _ ↦ (hkd x).continuousAt.continuousWithinAt) (fun x _ ↦ hkd x)
      have := hanti s₀ c hc.1.le
      rw [hk1s, eq_div_iff (by linarith)] at *
      nlinarith
  simp only [k, sub_self] at key
  linarith

/-- The saddle `X*(α)` for `|α| ≤ ½`: `−log w` (root `|w| < 1` of `w² + w = e^{−2πiα}`) for
`|α| < ½`, `2πi/3` at `α = ½` and `−2πi/3` at `α = −½`. -/
def n77_aa1_Xs (α : ℝ) : ℂ :=
  if |α| < 1 / 2 then z10_Xs (z10_wα α) else if 0 < α then n44_Xh else -n44_Xh

lemma n77_aa1_neg_exp_Xh : -cexp (-n44_Xh) = cexp ((π / 3 : ℝ) * I) := by
  rw [n44_Xh, show -(((2 * π / 3 : ℝ) : ℂ) * I) = ((π / 3 : ℝ) * I) - π * I by push_cast; ring,
    Complex.exp_sub, Complex.exp_pi_mul_I]
  field_simp

lemma n77_aa1_neg_exp_negXh : -cexp (-(-n44_Xh)) = cexp ((-(π / 3) : ℝ) * I) := by
  rw [neg_neg, n44_Xh, show ((2 * π / 3 : ℝ) : ℂ) * I = ((-(π / 3) : ℝ) * I) + π * I by
    push_cast; ring, Complex.exp_add, Complex.exp_pi_mul_I]
  ring

/-- `V_{1/2}(2πi/3) = −π²/3 + i·Cl₂(π/3)`. -/
theorem n77_aa1_V_half : z10_V (1 / 2) n44_Xh = -((π : ℂ) ^ 2 / 3) + Cl2 (π / 3) * I := by
  rw [z10_V, z8_U, n77_aa1_neg_exp_Xh, n74_f_Li2c_exp_third', n44_Xh]
  push_cast
  ring_nf
  rw [I_sq]
  ring

/-- `V_{−1/2}(−2πi/3) = −π²/3 − i·Cl₂(π/3)`. -/
theorem n77_aa1_V_neg_half :
    z10_V (-(1 / 2)) (-n44_Xh) = -((π : ℂ) ^ 2 / 3) - Cl2 (π / 3) * I := by
  rw [z10_V, z8_U, n77_aa1_neg_exp_negXh, n74_f_Li2c_exp_third, n44_Xh]
  push_cast
  ring_nf
  rw [I_sq]
  ring

/-- `U′(−2πi/3) = πi`, so `−2πi/3` is a critical point of `V_{−1/2}`. -/
theorem n77_aa1_U1_neg_half : z8_U1 (-n44_Xh) = -(2 * π * I * ((-(1 / 2) : ℝ) : ℂ)) := by
  have hpi := Real.pi_pos
  have h1 : 1 + cexp (-(-n44_Xh)) = cexp (((π / 3) : ℝ) * I) := by
    have h := n77_aa1_neg_exp_negXh
    have e : cexp (-(-n44_Xh)) = -cexp ((-(π / 3) : ℝ) * I) := by rw [← h]; ring
    rw [e, Complex.exp_mul_I, Complex.exp_mul_I]
    rw [← Complex.ofReal_cos, ← Complex.ofReal_sin, ← Complex.ofReal_cos, ← Complex.ofReal_sin]
    rw [Real.cos_neg, Real.sin_neg, Real.cos_pi_div_three, Real.sin_pi_div_three]
    push_cast; ring
  rw [z8_U1, h1, Complex.log_exp (by push_cast; simp; linarith)
    (by push_cast; simp; linarith), n44_Xh]
  push_cast; ring

/-- Facts on `X*(α)` for `|α| ≤ ½`: critical point of `V_α`, `|y*| ≤ 2π/3`, `X*` in the strip,
`Re V_α(X*) = Φ*(|α|)`. -/
theorem n77_aa1_Xs_facts {α : ℝ} (hα : |α| ≤ 1 / 2) :
    z8_U1 (n77_aa1_Xs α) = -(2 * π * I * α) ∧ |(n77_aa1_Xs α).im| ≤ 2 * π / 3 ∧
      n77_aa1_Xs α ∈ z10_St ∧ (z10_V α (n77_aa1_Xs α)).re = n44_Phi |α| := by
  have hπ := Real.pi_pos
  rcases hα.lt_or_eq with hlt | heq
  · obtain ⟨hw, hw1⟩ := z10_wα_spec hlt
    have hX : n77_aa1_Xs α = z10_Xs (z10_wα α) := by simp only [n77_aa1_Xs, ite_eq_left hlt]
    rw [hX]
    obtain ⟨-, -, hy, -, -, -⟩ := z10_Xs_facts hlt hw hw1
    refine ⟨z10_U1_Xs hlt hw hw1, hy.le, n44_Xs_mem hlt hw hw1, ?_⟩
    rw [z10_Phi_eq hlt hw hw1, n44_Phi_of_lt hlt, z10_Phi_abs hlt]
  · have hXh := n44_Xh_mem
    rcases abs_eq (by norm_num : (0 : ℝ) ≤ 1 / 2) |>.1 heq with h | h
    · subst h
      have hX : n77_aa1_Xs (1 / 2) = n44_Xh := by norm_num [n77_aa1_Xs]
      rw [hX, n44_Xh_im, abs_of_pos (by positivity), abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
      refine ⟨?_, le_rfl, hXh, ?_⟩
      · rw [n44_Xh]; exact z10_U1_half
      · rw [n44_Phi_half, n77_aa1_V_half]; simp; norm_cast
    · subst h
      have hX : n77_aa1_Xs (-(1 / 2)) = -n44_Xh := by norm_num [n77_aa1_Xs]
      rw [hX, neg_im, n44_Xh_im, abs_neg, abs_of_pos (by positivity),
        abs_neg, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
      refine ⟨n77_aa1_U1_neg_half, le_rfl, ?_, ?_⟩
      · simp only [z10_St, mem_ofPred_eq, neg_im, abs_neg]; exact hXh
      · rw [n44_Phi_half, n77_aa1_V_neg_half]; simp; norm_cast

/-- The Taylor step: `Re V_α(s + iy*) ≤ Φ*(|α|) − (3/8)(s − s*)²` for every real `s`. -/
theorem n77_aa1_line_le {α : ℝ} (hα : |α| ≤ 1 / 2) (s : ℝ) :
    (z10_V α ((s : ℂ) + (n77_aa1_Xs α).im * I)).re ≤
      n44_Phi |α| - 3 / 8 * (s - (n77_aa1_Xs α).re) ^ 2 := by
  obtain ⟨hU1, hy, -, hΦ⟩ := n77_aa1_Xs_facts hα
  have hπ := Real.pi_pos
  set y := (n77_aa1_Xs α).im
  have hy' : |y| < π := by linarith
  have h := n77_aa1_concave_aux (κ := 3 / 8) (s₀ := (n77_aa1_Xs α).re)
    (h := fun u : ℝ ↦ (z10_V α ((u : ℂ) + y * I)).re)
    (h1 := fun u : ℝ ↦ (2 * π * I * α + z8_U1 ((u : ℂ) + y * I)).re)
    (h2 := fun u : ℝ ↦ (z8_U2 ((u : ℂ) + y * I)).re)
    (fun u ↦ n44_line hy' (fun X hX ↦ n44_hasDerivAt_V α hX) u)
    (fun u ↦ n44_line (F := fun X ↦ 2 * π * I * α + z8_U1 X) hy'
      (fun X hX ↦ n44_hasDerivAt_V1 α hX) u)
    (fun u ↦ by have := n77_aa1_re_U2_le (s := u) hy; linarith [n77_aa1_const_gt])
    (by show (2 * π * I * α + z8_U1 (((n77_aa1_Xs α).re : ℂ) + y * I)).re = 0
        rw [Complex.re_add_im, hU1]; simp) s
  beta_reduce at h
  rwa [Complex.re_add_im, hΦ] at h

/-- **Lemma P400 (b)** of v284. For every `α ∈ [−½, ½]` and `(s, y) ∈ ℝ × [−2π/3, 2π/3]`:
`∂²_s Re V_α(s + iy) = −(2 + 3e^s cos y + e^{2s})/(1 + 2e^s cos y + e^{2s}) ≤ −(3/2 − √3/3)
< −3/4`; the saddle `X*(α)` satisfies `|y*(α)| ≤ 2π/3`, `X*(±½) = ±2πi/3`,
`V_{±1/2}(X*(±½)) = −π²/3 ± i·Cl₂(π/3)`, and `Re V_α(s + iy*) ≤ Φ*(|α|) − (3/8)(s − s*)²`.

Scope: the `s`-derivatives are `HasDerivAt` statements (`V_α′ = 2πiα + U′`, `U′ = z8_U1`,
`U″ = z8_U2`); `X*(α)` is `n77_aa1_Xs` (the root `|w| < 1` of `w² + w = e^{−2πiα}`, `X* = −log w`,
of v231 for `|α| < ½`; `±2πi/3` at `±½`), a critical point of `V_α` in the strip; its uniqueness
in the strip (notation of v231) is not restated; `Φ*` is `n44_Phi` of v231 Lemma P302 (b); the
infimum `3/2 − √3/3` is attained (`n77_aa1_re_U2_attain`).
[formalises: v284 Lemma P400 (b)] -/
theorem n77_aa1_P400b :
    (∀ α s y : ℝ, |y| ≤ 2 * π / 3 →
      HasDerivAt (fun u : ℝ ↦ (z10_V α ((u : ℂ) + y * I)).re)
        ((2 * π * I * α + z8_U1 ((s : ℂ) + y * I)).re) s ∧
      HasDerivAt (fun u : ℝ ↦ (2 * π * I * α + z8_U1 ((u : ℂ) + y * I)).re)
        (-(2 + 3 * Real.exp s * Real.cos y + Real.exp s ^ 2) /
          (1 + 2 * Real.exp s * Real.cos y + Real.exp s ^ 2)) s ∧
      -(2 + 3 * Real.exp s * Real.cos y + Real.exp s ^ 2) /
          (1 + 2 * Real.exp s * Real.cos y + Real.exp s ^ 2) ≤ -(3 / 2 - √3 / 3)) ∧
    -(3 / 2 - √3 / 3) < -(3 / 4) ∧
    (∀ α : ℝ, |α| ≤ 1 / 2 →
      HasDerivAt (z10_V α) 0 (n77_aa1_Xs α) ∧ |(n77_aa1_Xs α).im| ≤ 2 * π / 3 ∧
      (z10_V α (n77_aa1_Xs α)).re = n44_Phi |α| ∧
      ∀ s : ℝ, (z10_V α ((s : ℂ) + (n77_aa1_Xs α).im * I)).re ≤
        n44_Phi |α| - 3 / 8 * (s - (n77_aa1_Xs α).re) ^ 2) ∧
    n77_aa1_Xs (1 / 2) = 2 * π * I / 3 ∧ n77_aa1_Xs (-(1 / 2)) = -(2 * π * I / 3) ∧
    z10_V (1 / 2) (n77_aa1_Xs (1 / 2)) = -((π : ℂ) ^ 2 / 3) + Cl2 (π / 3) * I ∧
    z10_V (-(1 / 2)) (n77_aa1_Xs (-(1 / 2))) = -((π : ℂ) ^ 2 / 3) - Cl2 (π / 3) * I := by
  have hπ := Real.pi_pos
  have hX1 : n77_aa1_Xs (1 / 2) = n44_Xh := by norm_num [n77_aa1_Xs]
  have hX2 : n77_aa1_Xs (-(1 / 2)) = -n44_Xh := by norm_num [n77_aa1_Xs]
  refine ⟨fun α s y hy ↦ ?_, by linarith [n77_aa1_const_gt], fun α hα ↦ ?_, ?_, ?_, ?_, ?_⟩
  · have hy' : |y| < π := by linarith
    refine ⟨n44_line hy' (fun X hX ↦ n44_hasDerivAt_V α hX) s, ?_, ?_⟩
    · rw [← n77_aa1_re_U2_eq hy']
      exact n44_line (F := fun X ↦ 2 * π * I * α + z8_U1 X) hy'
        (fun X hX ↦ n44_hasDerivAt_V1 α hX) s
    · rw [← n77_aa1_re_U2_eq hy']; exact n77_aa1_re_U2_le hy
  · obtain ⟨hU1, hy, hS, hΦ⟩ := n77_aa1_Xs_facts hα
    refine ⟨?_, hy, hΦ, n77_aa1_line_le hα⟩
    have := n44_hasDerivAt_V α hS
    rwa [hU1, add_neg_cancel] at this
  · rw [hX1, n44_Xh]; push_cast; ring
  · rw [hX2, n44_Xh]; push_cast; ring
  · rw [hX1]; exact n77_aa1_V_half
  · rw [hX2]; exact n77_aa1_V_neg_half

end MockTheta.N77
