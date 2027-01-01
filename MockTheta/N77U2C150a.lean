module

public import Mathlib
import Mathlib.Tactic

/-!
# v282 Corollary 150, analytic core: expansions at the cusp `0` have a constant slope

`n77_u2_SExp g`: on the upper half-plane
`g(τ) = e^{2πiατ}·τ^{−k}·Σ_j A_j e^{2πiμ_j(−1/τ)}` with `A₀ ≠ 0`, `μ_j ≥ μ₀ + δ` (`j ≥ 1`,
`δ > 0`) and `Σ_j |A_j|e^{−2πμ_j y} < ∞` for every `y > 0`. This is the shape of
`τ^{−k}Σ A_λ e^{2πiλ/τ}` in the proof of the corollary (the `S`-transform of a weakly
holomorphic modular form, or of a weak Jacobi form specialised at a real `ζ`, after grouping
equal exponents), times a fractional shift `q^α`.

`n77_u2_SExp_lim`: for such `g` there is `L` with
`(2πr/sin ε)·log|g(re^{iε})| → L` as `r → 0⁺` along **every** ray `0 < ε < π` (`L = −4π²μ₀`).
-/

@[expose] public section

open Complex Filter Topology Set
open scoped Real

noncomputable section

namespace MockTheta.N77

/-- Expansions `e^{2πiατ}τ^{−k}Σ_j A_j e^{2πiμ_j(−1/τ)}` with a leading exponent `μ₀`. -/
def n77_u2_SExp (g : ℂ → ℂ) : Prop :=
  ∃ (α k : ℂ) (A : ℕ → ℂ) (μ : ℕ → ℝ) (δ : ℝ), 0 < δ ∧ A 0 ≠ 0 ∧
    (∀ j, j ≠ 0 → μ 0 + δ ≤ μ j) ∧
    (∀ y : ℝ, 0 < y → Summable fun j ↦ ‖A j‖ * Real.exp (-(2 * π * μ j * y))) ∧
    ∀ τ : ℂ, 0 < τ.im → g τ = cexp (2 * π * I * α * τ) * τ ^ (-k) *
      ∑' j, A j * cexp (2 * π * I * μ j * (-1 / τ))

lemma n77_u2_norm_cexp_mu (μ : ℝ) (w : ℂ) :
    ‖cexp (2 * π * I * μ * w)‖ = Real.exp (-(2 * π * μ * w.im)) := by
  rw [Complex.norm_exp]; congr 1; simp [Complex.mul_re, Complex.mul_im]

/-- The tail estimate: for `Im w = Y ≥ 1`,
`|Σ_j A_j e^{2πiμ_j w} − A₀e^{2πiμ₀w}| ≤ M e^{−2πμ₀Y}e^{−2πδ(Y−1)}`. -/
lemma n77_u2_tail {A : ℕ → ℂ} {μ : ℕ → ℝ} {δ : ℝ} (_hδ : 0 < δ)
    (hμ : ∀ j, j ≠ 0 → μ 0 + δ ≤ μ j)
    (hsum : ∀ y : ℝ, 0 < y → Summable fun j ↦ ‖A j‖ * Real.exp (-(2 * π * μ j * y)))
    {w : ℂ} (hw : 1 ≤ w.im) :
    ‖∑' j, A j * cexp (2 * π * I * μ j * w) - A 0 * cexp (2 * π * I * μ 0 * w)‖ ≤
      (Real.exp (2 * π * μ 0) * ∑' j, ‖A j‖ * Real.exp (-(2 * π * μ j * 1))) *
        Real.exp (-(2 * π * μ 0 * w.im)) * Real.exp (-(2 * π * δ * (w.im - 1))) := by
  have hpi := Real.pi_pos
  set Y := w.im
  set f : ℕ → ℂ := fun j ↦ A j * cexp (2 * π * I * μ j * w)
  set b : ℕ → ℝ := fun j ↦ ‖A j‖ * Real.exp (-(2 * π * μ j * 1)) *
    (Real.exp (2 * π * μ 0) * Real.exp (-(2 * π * μ 0 * Y)) * Real.exp (-(2 * π * δ * (Y - 1))))
  have hfn : ∀ j, ‖f j‖ = ‖A j‖ * Real.exp (-(2 * π * μ j * Y)) := fun j ↦ by
    simp only [f, norm_mul, n77_u2_norm_cexp_mu]; rfl
  have hfs : Summable fun j ↦ ‖f j‖ := by
    simp_rw [hfn]; exact hsum Y (by linarith)
  have hbs : Summable b := (hsum 1 one_pos).mul_right _
  have hle : ∀ j, ‖f (j + 1)‖ ≤ b (j + 1) := by
    intro j
    rw [hfn]
    simp only [b]
    rw [mul_assoc (‖A (j + 1)‖)]
    apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
    rw [← Real.exp_add, ← Real.exp_add, ← Real.exp_add, Real.exp_le_exp]
    have h := hμ (j + 1) (Nat.succ_ne_zero j)
    nlinarith [mul_le_mul_of_nonneg_right (show δ ≤ μ (j + 1) - μ 0 by linarith)
      (show 0 ≤ Y - 1 by linarith)]
  rw [(hfs.of_norm).tsum_eq_zero_add, add_sub_cancel_left]
  have hfs1 : Summable fun j ↦ ‖f (j + 1)‖ := (summable_nat_add_iff 1).2 hfs
  calc ‖∑' j, f (j + 1)‖ ≤ ∑' j, ‖f (j + 1)‖ := norm_tsum_le_tsum_norm hfs1
    _ ≤ ∑' j, b (j + 1) := hfs1.tsum_le_tsum hle ((summable_nat_add_iff 1).2 hbs)
    _ ≤ ∑' j, b j := by
        rw [hbs.tsum_eq_zero_add]
        have : 0 ≤ b 0 := by simp only [b]; positivity
        linarith
    _ = _ := by
        simp only [b]; rw [tsum_mul_right]; ring

/-- `(2πr/sin ε)·log|g(re^{iε})| → −4π²μ₀` along every ray `0 < ε < π`. -/
theorem n77_u2_SExp_lim {g : ℂ → ℂ} (hg : n77_u2_SExp g) :
    ∃ L : ℝ, ∀ ε : ℝ, 0 < ε → ε < π →
      Tendsto (fun r : ℝ ↦ 2 * π * r / Real.sin ε *
        Real.log ‖g ((r : ℂ) * cexp (ε * I))‖) (𝓝[>] 0) (𝓝 L) := by
  obtain ⟨α, k, A, μ, δ, hδ, hA0, hμ, hsum, hgeq⟩ := hg
  refine ⟨-(4 * π ^ 2 * μ 0), fun ε hε0 hε1 ↦ ?_⟩
  have hpi := Real.pi_pos
  have hs : 0 < Real.sin ε := Real.sin_pos_of_pos_of_lt_pi hε0 hε1
  set M := Real.exp (2 * π * μ 0) * ∑' j, ‖A j‖ * Real.exp (-(2 * π * μ j * 1))
  -- geometry of the ray
  have hτ : ∀ r : ℝ, 0 < r → ((r : ℂ) * cexp (ε * I)) ≠ 0 ∧
      ‖(r : ℂ) * cexp (ε * I)‖ = r ∧ arg ((r : ℂ) * cexp (ε * I)) = ε ∧
      ((r : ℂ) * cexp (ε * I)).im = r * Real.sin ε ∧
      (-1 / ((r : ℂ) * cexp (ε * I))).im = Real.sin ε / r := by
    intro r hr
    have hn : ‖(r : ℂ) * cexp (ε * I)‖ = r := by
      rw [norm_mul, Complex.norm_exp_ofReal_mul_I, Complex.norm_real,
        Real.norm_of_nonneg hr.le, mul_one]
    have hne : ((r : ℂ) * cexp (ε * I)) ≠ 0 := mul_ne_zero (by exact_mod_cast hr.ne')
      (Complex.exp_ne_zero _)
    have he : cexp (ε * I) = Real.cos ε + Real.sin ε * I := by
      rw [Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin]
    refine ⟨hne, hn, ?_, ?_, ?_⟩
    · rw [Complex.arg_real_mul _ hr, Complex.exp_mul_I,
        Complex.arg_cos_add_sin_mul_I ⟨by linarith, hε1.le⟩]
    · rw [he]; simp [Complex.sin_ofReal_re]
    · have : -1 / ((r : ℂ) * cexp (ε * I)) = -(1 / r) * cexp (-(ε * I)) := by
        rw [Complex.exp_neg]; field_simp
      rw [this, show -((ε : ℂ) * I) = ((-ε : ℝ) : ℂ) * I by push_cast; ring, Complex.exp_mul_I,
        ← Complex.ofReal_cos, ← Complex.ofReal_sin]
      simp [Real.sin_neg, Complex.sin_ofReal_re]; ring
  -- the three factors
  set E : ℝ → ℂ := fun r ↦ cexp (2 * π * I * α * ((r : ℂ) * cexp (ε * I)))
  set P : ℝ → ℂ := fun r ↦ ((r : ℂ) * cexp (ε * I)) ^ (-k)
  set w : ℝ → ℂ := fun r ↦ -1 / ((r : ℂ) * cexp (ε * I))
  set S : ℝ → ℂ := fun r ↦ ∑' j, A j * cexp (2 * π * I * μ j * w r)
  set lead : ℝ → ℂ := fun r ↦ A 0 * cexp (2 * π * I * μ 0 * w r)
  set ρ : ℝ → ℂ := fun r ↦ (S r - lead r) / lead r
  have hlead0 : ∀ r, lead r ≠ 0 := fun r ↦ mul_ne_zero hA0 (Complex.exp_ne_zero _)
  have hleadn : ∀ r, 0 < r → ‖lead r‖ = ‖A 0‖ * Real.exp (-(2 * π * μ 0 * (Real.sin ε / r))) :=
    fun r hr ↦ by simp only [lead, norm_mul, n77_u2_norm_cexp_mu, w, (hτ r hr).2.2.2.2]
  have hSeq : ∀ r, S r = lead r * (1 + ρ r) := fun r ↦ by
    simp only [ρ]; field_simp [hlead0 r]; ring
  -- `ρ → 0`
  have hρ : Tendsto ρ (𝓝[>] 0) (𝓝 0) := by
    have hbound : ∀ r, 0 < r → r ≤ Real.sin ε → ‖ρ r‖ ≤
        M / ‖A 0‖ * Real.exp (-(2 * π * δ * (Real.sin ε / r - 1))) := by
      intro r hr hrs
      have hY : 1 ≤ (w r).im := by
        simp only [w]; rw [(hτ r hr).2.2.2.2, le_div_iff₀ hr]; linarith
      have ht := n77_u2_tail hδ hμ hsum hY
      simp only [w] at ht
      rw [(hτ r hr).2.2.2.2] at ht
      simp only [ρ, norm_div, hleadn r hr]
      rw [div_le_iff₀ (by positivity)]
      calc ‖S r - lead r‖ ≤ M * Real.exp (-(2 * π * μ 0 * (Real.sin ε / r))) *
            Real.exp (-(2 * π * δ * (Real.sin ε / r - 1))) := ht
        _ = _ := by field_simp
    have hinv : Tendsto (fun r : ℝ ↦ Real.sin ε / r) (𝓝[>] 0) atTop :=
      (tendsto_inv_nhdsGT_zero).const_mul_atTop hs |>.congr fun r ↦ by ring
    have hexp : Tendsto (fun r : ℝ ↦ M / ‖A 0‖ *
        Real.exp (-(2 * π * δ * (Real.sin ε / r - 1)))) (𝓝[>] 0) (𝓝 0) := by
      have h1 : Tendsto (fun r : ℝ ↦ -(2 * π * δ * (Real.sin ε / r - 1))) (𝓝[>] 0) atBot := by
        have := (hinv.atTop_add (tendsto_const_nhds (x := (-1 : ℝ)))).const_mul_atTop
          (show 0 < 2 * π * δ by positivity)
        exact (tendsto_neg_atTop_atBot.comp this).congr fun r ↦ by
          simp only [Function.comp_apply, sub_eq_add_neg]
      simpa using (Real.tendsto_exp_atBot.comp h1).const_mul (M / ‖A 0‖)
    refine squeeze_zero_norm' ?_ hexp
    filter_upwards [Ioo_mem_nhdsGT hs] with r hr using hbound r hr.1 hr.2.le
  -- the slope
  have hgeq' : ∀ r : ℝ, 0 < r → g ((r : ℂ) * cexp (ε * I)) = E r * P r * (lead r * (1 + ρ r)) :=
    fun r hr ↦ by rw [hgeq _ (by rw [(hτ r hr).2.2.2.1]; positivity), ← hSeq]
  have h1ρ : ∀ᶠ r in 𝓝[>] (0 : ℝ), ‖ρ r‖ < 1 / 2 :=
    (tendsto_norm_zero.comp hρ).eventually (gt_mem_nhds (by norm_num))
  have hlog1 : Tendsto (fun r ↦ Real.log ‖1 + ρ r‖) (𝓝[>] 0) (𝓝 0) := by
    have h := ((continuous_norm.tendsto _).comp ((tendsto_const_nhds (x := (1 : ℂ))).add hρ))
    simp only [add_zero, norm_one] at h
    have := (Real.continuousAt_log one_ne_zero).tendsto.comp h
    rwa [Real.log_one] at this
  have hr0 : Tendsto (fun r : ℝ ↦ r) (𝓝[>] 0) (𝓝 0) :=
    tendsto_nhdsWithin_of_tendsto_nhds tendsto_id
  -- `r log|E| → 0`, `r log|P| → 0`
  have hEre : ∀ r : ℝ, Real.log ‖E r‖ = (2 * π * I * α * ((r : ℂ) * cexp (ε * I))).re := by
    intro r; simp only [E, Complex.norm_exp, Real.log_exp]
  have hEt : Tendsto (fun r ↦ r * Real.log ‖E r‖) (𝓝[>] 0) (𝓝 0) := by
    simp_rw [hEre]
    have hc : Continuous fun r : ℝ ↦ (2 * π * I * α * ((r : ℂ) * cexp (ε * I))).re := by
      fun_prop
    have := hr0.mul ((hc.tendsto 0).mono_left nhdsWithin_le_nhds)
    simpa using this
  have hPe : ∀ r : ℝ, 0 < r → Real.log ‖P r‖ = (-k).re * Real.log r - ε * (-k).im := by
    intro r hr
    obtain ⟨hne, hn, harg, -, -⟩ := hτ r hr
    simp only [P]
    rw [Complex.norm_cpow_of_ne_zero hne, hn, harg, Real.log_div (by positivity)
      (Real.exp_pos _).ne', Real.log_rpow hr, Real.log_exp]
  have hPt : Tendsto (fun r ↦ r * Real.log ‖P r‖) (𝓝[>] 0) (𝓝 0) := by
    have hml : Tendsto (fun r : ℝ ↦ r * Real.log r) (𝓝[>] 0) (𝓝 0) := by
      have := (Real.continuous_mul_log.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Ioi 0))
      simpa using this
    have := (hml.const_mul (-k).re).sub (hr0.const_mul (ε * (-k).im))
    simp only [mul_zero, sub_zero] at this
    refine this.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with r hr
    rw [hPe r hr]; ring
  -- assemble
  have hmain := (((hEt.add hPt).add ((hr0.mul_const (Real.log ‖A 0‖)).add
    (hr0.mul hlog1))).const_mul (2 * π / Real.sin ε))
  simp only [zero_mul, add_zero, mul_zero] at hmain
  have hmain' := hmain.add_const (-(4 * π ^ 2 * μ 0))
  rw [zero_add] at hmain'
  refine hmain'.congr' ?_
  filter_upwards [self_mem_nhdsWithin, h1ρ] with r hr hρr
  have hr : 0 < r := hr
  have h1 : ‖1 + ρ r‖ ≠ 0 := by
    have := norm_sub_norm_le (1 : ℂ) (-ρ r)
    rw [norm_one, norm_neg, sub_neg_eq_add] at this
    intro h; linarith
  rw [hgeq' r hr, norm_mul, norm_mul, norm_mul, hleadn r hr]
  have hE0 : ‖E r‖ ≠ 0 := by simp [E]
  have hP0 : ‖P r‖ ≠ 0 := by
    simp only [P]; rw [Complex.norm_cpow_of_ne_zero (hτ r hr).1]
    exact div_ne_zero (Real.rpow_pos_of_pos (norm_pos_iff.2 (hτ r hr).1) _).ne'
      (Real.exp_pos _).ne'
  have hA : ‖A 0‖ ≠ 0 := norm_ne_zero_iff.2 hA0
  have hX : ‖A 0‖ * Real.exp (-(2 * π * μ 0 * (Real.sin ε / r))) ≠ 0 :=
    mul_ne_zero hA (Real.exp_pos _).ne'
  rw [Real.log_mul (mul_ne_zero hE0 hP0) (mul_ne_zero hX h1), Real.log_mul hE0 hP0,
    Real.log_mul hX h1, Real.log_mul hA (Real.exp_pos _).ne', Real.log_exp]
  field_simp
  ring

end MockTheta.N77
