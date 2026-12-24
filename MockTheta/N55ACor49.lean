module

public import MockTheta.Theorem195
public import MockTheta.LemmaP189c
import Mathlib.Tactic

/-!
# v189 Corollary 49: the alternating sum of `OE(n)`

As `t → 0+`: `Σ_n (−1)ⁿOE(n)e^{−nt} = 2·3^{−1/4}·cos(V/(2t) + π/4) + O(t)` and
`Σ_n OE(n)e^{−nt} = (2/√5)^{1/2}·e^{π²/(20t)}·(1 + O(t))`, `V = Cl₂(π/3)`.

The first sum is `𝒪(−e^{−t}) = g₁(t − πi) = ½(1 + i)g_i(t) + ½(1 − i)g_{−i}(t)`
(`V189.gc_sub_pi_I`), and `g_{−i}(t) = conj g_i(t)` for real `t` (`V189.gc_conj`), so it is
`Re[(1 + i)g_i(t)]`; Lemma P189 (a) at `σ = 0` gives `g_i(t) = e^{iV/(2t)}((2/√3)^{1/2} + ε)`.
The second sum is `g₁(t)`, and Lemma P189 (c) at `σ = 0` gives the statement.
-/

@[expose] public section

open Complex
open scoped Real

noncomputable section

namespace MockTheta.N55

open MockTheta.V189 MockTheta.V210

/-- `(2/√3)^{1/2}·√2 = 2·3^{−1/4}`. -/
lemma n55_const_cor49 : √(2 / √3) * √2 = 2 * (3 : ℝ) ^ (-(1 / 4 : ℝ)) := by
  have h3 : (0 : ℝ) < √3 := by positivity
  have hq : (3 : ℝ) ^ (1 / 4 : ℝ) = √(√3) := by
    rw [Real.sqrt_eq_rpow, Real.sqrt_eq_rpow, ← Real.rpow_mul (by norm_num)]; norm_num
  rw [Real.rpow_neg (by norm_num), hq, ← Real.sqrt_mul (by positivity)]
  have hs : 0 < √(√3) := by positivity
  rw [show 2 / √3 * 2 = 4 / √3 by ring, Real.sqrt_div (by norm_num),
    show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  field_simp

/-- `Re[(1 + i)e^{iθ}] = √2·cos(θ + π/4)`. -/
lemma n55_re_one_add_I_exp (θ : ℝ) :
    ((1 + I) * cexp (θ * I)).re = √2 * Real.cos (θ + π / 4) := by
  rw [Real.cos_add, Real.cos_pi_div_four, Real.sin_pi_div_four, Complex.exp_mul_I]
  have h2 : √2 * (√2 / 2) = 1 := by
    rw [← mul_div_assoc, Real.mul_self_sqrt (by norm_num)]; norm_num
  simp only [Complex.mul_re, Complex.add_re, Complex.add_im, Complex.one_re, Complex.one_im,
    Complex.I_re, Complex.I_im, Complex.mul_im, ← Complex.ofReal_cos, ← Complex.ofReal_sin,
    Complex.ofReal_re, Complex.ofReal_im]
  linear_combination (Real.sin θ - Real.cos θ) * h2

/-- The first sum is `Re[(1 + i)g_i(t)]`. -/
lemma n55_hasSum_alt_OE {t : ℝ} (ht : 0 < t) :
    HasSum (fun n : ℕ ↦ (-1) ^ n * (OE n : ℝ) * Real.exp (-(n * t))) ((1 + I) * gc I t).re := by
  have hre : 0 < ((t : ℂ) - π * I).re := by simpa using ht
  have h := hasSum_OE_gc hre
  have ht' : 0 < (t : ℂ).re := by simpa using ht
  rw [gc_sub_pi_I ht'] at h
  have hc : gc (-I) t = starRingEnd ℂ (gc I t) := by
    rw [← gc_conj]; simp [Complex.conj_ofReal]
  rw [hc] at h
  have hv : (1 + I) / 2 * gc I t + (1 - I) / 2 * starRingEnd ℂ (gc I t) =
      (((1 + I) * gc I t).re : ℂ) := by
    apply Complex.ext <;> simp <;> ring
  rw [hv] at h
  refine Complex.hasSum_ofReal.mp (h.congr_fun fun n ↦ ?_)
  have e : cexp (-(n : ℂ) * ((t : ℂ) - π * I)) = (-1) ^ n * cexp (-(n : ℂ) * t) := by
    have h1 : cexp (n * (π * I)) = (-1) ^ n := by
      rw [Complex.exp_nat_mul, Complex.exp_pi_mul_I]
    rw [show -(n : ℂ) * ((t : ℂ) - π * I) = -(n : ℂ) * t + n * (π * I) by ring,
      Complex.exp_add, h1]
    ring
  rw [e]
  push_cast
  ring_nf

/-- The second sum is `g₁(t)`. -/
lemma n55_hasSum_OE {t : ℝ} (ht : 0 < t) :
    HasSum (fun n : ℕ ↦ (OE n : ℝ) * Real.exp (-(n * t))) (gc 1 t).re := by
  have h := hasSum_OE_gc (τ := (t : ℂ)) (by simpa using ht)
  have h2 := h.mapL Complex.reCLM
  refine h2.congr_fun fun n ↦ ?_
  simp only [Complex.reCLM_apply]
  rw [show -(n : ℂ) * t = ((-(n * t) : ℝ) : ℂ) by push_cast; ring, ← Complex.ofReal_exp]
  rw [show ((OE n : ℕ) : ℂ) = ((OE n : ℝ) : ℂ) by push_cast; rfl, ← Complex.ofReal_mul,
    Complex.ofReal_re]

/-- **Corollary 49** of v189.

[formalises: v189 Corollary 49]

Scope: `OE(n)` is `V189.OE` (with `Σ OE(n)qⁿ = 𝒪(q)`, `V189.hasSum_OE_gc`), `V = Cl₂(π/3)`
(`V210.Vcl`). The `O(t)` are explicit forms `∃ C` valid for `0 < t ≤ 1/20` (first statement) and
`0 < t ≤ 1/2` (second statement); the second is written
`|Σ OE(n)e^{−nt} − (2/√5)^{1/2}e^{π²/(20t)}| ≤ C·t·e^{π²/(20t)}`, i.e. `(1 + O(t))`. -/
theorem n55_corollary49 :
    (∃ C : ℝ, ∀ t : ℝ, 0 < t → t ≤ 1 / 20 → ∃ S : ℝ,
      HasSum (fun n : ℕ ↦ (-1) ^ n * (OE n : ℝ) * Real.exp (-(n * t))) S ∧
      |S - 2 * (3 : ℝ) ^ (-(1 / 4 : ℝ)) * Real.cos (Vcl / (2 * t) + π / 4)| ≤ C * t) ∧
    (∃ C : ℝ, ∀ t : ℝ, 0 < t → t ≤ 1 / 2 → ∃ S : ℝ,
      HasSum (fun n : ℕ ↦ (OE n : ℝ) * Real.exp (-(n * t))) S ∧
      |S - √(2 / √5) * Real.exp (π ^ 2 / (20 * t))| ≤
        C * t * Real.exp (π ^ 2 / (20 * t))) := by
  constructor
  · obtain ⟨C, hC⟩ := lemmaP189_a
    refine ⟨√2 * C, fun t ht ht20 ↦ ⟨_, n55_hasSum_alt_OE ht, ?_⟩⟩
    obtain ⟨ε, hε, hg⟩ := hC t 0 ht ht20 le_rfl (by positivity)
    simp only [Complex.ofReal_zero, zero_mul, add_zero, mul_one] at hg
    set θ : ℝ := Vcl / (2 * t)
    have hθ : I * Vcl / (2 * (t : ℂ)) = (θ : ℂ) * I := by
      simp only [θ]; push_cast; ring
    rw [hg, hθ]
    have e : ((1 + I) * (cexp (θ * I) * ((√(2 / √3) : ℝ) + ε))).re =
        √(2 / √3) * ((1 + I) * cexp (θ * I)).re + ((1 + I) * cexp (θ * I) * ε).re := by
      rw [show (1 + I) * (cexp (θ * I) * ((√(2 / √3) : ℝ) + ε)) =
        ((√(2 / √3) : ℝ) : ℂ) * ((1 + I) * cexp (θ * I)) + (1 + I) * cexp (θ * I) * ε by ring]
      rw [Complex.add_re, Complex.re_ofReal_mul]
    rw [e, n55_re_one_add_I_exp, ← n55_const_cor49]
    have hn : ‖(1 + I) * cexp (θ * I)‖ = √2 := by
      rw [norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one]
      rw [show (1 + I : ℂ) = ⟨1, 1⟩ from Complex.ext (by simp) (by simp), Complex.norm_def,
        Complex.normSq_mk]
      norm_num
    calc |√(2 / √3) * (√2 * Real.cos (θ + π / 4)) + ((1 + I) * cexp (θ * I) * ε).re -
          √(2 / √3) * √2 * Real.cos (θ + π / 4)|
        = |((1 + I) * cexp (θ * I) * ε).re| := by ring_nf
      _ ≤ ‖(1 + I) * cexp (θ * I) * ε‖ := Complex.abs_re_le_norm _
      _ = √2 * ‖ε‖ := by rw [norm_mul, hn]
      _ ≤ √2 * (C * t) := by gcongr
      _ = √2 * C * t := by ring
  · obtain ⟨C, hC⟩ := lemmaP189_c
    refine ⟨C, fun t ht ht2 ↦ ⟨_, n55_hasSum_OE ht, ?_⟩⟩
    obtain ⟨ε, hε, hg⟩ := hC t 0 ht ht2 (by simp)
    simp only [Complex.ofReal_zero, zero_mul, add_zero, mul_one] at hg
    rw [hg]
    have hx : cexp (π ^ 2 / (20 * (t : ℂ))) = ((Real.exp (π ^ 2 / (20 * t)) : ℝ) : ℂ) := by
      rw [Complex.ofReal_exp]; push_cast; rfl
    rw [hx, mul_add, Complex.add_re, ← Complex.ofReal_mul, Complex.ofReal_re,
      Complex.re_ofReal_mul]
    have hE : 0 < Real.exp (π ^ 2 / (20 * t)) := Real.exp_pos _
    calc |Real.exp (π ^ 2 / (20 * t)) * √(2 / √5) + Real.exp (π ^ 2 / (20 * t)) * ε.re -
          √(2 / √5) * Real.exp (π ^ 2 / (20 * t))|
        = Real.exp (π ^ 2 / (20 * t)) * |ε.re| := by
          rw [show Real.exp (π ^ 2 / (20 * t)) * √(2 / √5) + Real.exp (π ^ 2 / (20 * t)) * ε.re -
            √(2 / √5) * Real.exp (π ^ 2 / (20 * t)) = Real.exp (π ^ 2 / (20 * t)) * ε.re by ring,
            abs_mul, abs_of_pos hE]
      _ ≤ Real.exp (π ^ 2 / (20 * t)) * (C * t) := by
          gcongr; exact (Complex.abs_re_le_norm ε).trans hε
      _ = C * t * Real.exp (π ^ 2 / (20 * t)) := by ring

end MockTheta.N55
