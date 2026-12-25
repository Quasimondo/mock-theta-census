module

public import MockTheta.N75DC41
public import MockTheta.N75DT176
public import MockTheta.N75DT179
public import MockTheta.N75DT180
import Mathlib.Tactic

/-!
# v176 Corollary 41 and v177 Corollary 42: Theorems 176, 177, 179, 180 for the 19 census forms

With the hypotheses checked in `n75_d_cor41_hyp`, Theorems 176 and 177 (at `q = 1`) and
Theorems 179 and 180 (at the roots of unity of odd order) apply to every census function of the
two families of v176, whatever its linear terms `d`, `e`: `n75_d_cor41_lim`, `n75_d_cor42`.
The point `v_c` of Theorem 176 exists for every `c > 0` (`n75_d_vc_exists`).
-/

@[expose] public section

open Complex Set Filter Topology
open scoped Real

noncomputable section

namespace MockTheta.N75

/-- For `c > 0` there is `v_c > 0` with `c·v_c = log(1 + e^{−v_c})`. -/
lemma n75_d_vc_exists {c : ℝ} (hc : 0 < c) :
    ∃ vc : ℝ, 0 < vc ∧ c * vc = Real.log (1 + Real.exp (-vc)) := by
  set g : ℝ → ℝ := fun v ↦ c * v - Real.log (1 + Real.exp (-v)) with hg
  have hgc : Continuous g := by
    refine continuous_const.mul continuous_id |>.sub ?_
    exact (by fun_prop : Continuous fun v : ℝ ↦ 1 + Real.exp (-v)).log fun v ↦ by positivity
  have hl2 : Real.log 2 < 1 := by
    have := Real.log_two_lt_d9; linarith
  have h0 : g 0 < 0 := by
    simp only [hg, mul_zero, neg_zero, Real.exp_zero, zero_sub]
    norm_num
    exact Real.log_pos one_lt_two
  have h1 : 0 < g (1 / c) := by
    simp only [hg]
    rw [mul_one_div_cancel hc.ne']
    have : Real.log (1 + Real.exp (-(1 / c))) ≤ Real.log 2 := by
      refine Real.log_le_log (by positivity) ?_
      have : Real.exp (-(1 / c)) ≤ 1 := Real.exp_le_one_iff.2 (by
        have : 0 < 1 / c := by positivity
        linarith)
      linarith
    linarith
  obtain ⟨vc, hvc, hg0⟩ := intermediate_value_Icc (show (0 : ℝ) ≤ 1 / c by positivity)
    hgc.continuousOn ⟨h0.le, h1.le⟩
  have hvc0 : vc ≠ 0 := by
    rintro rfl
    exact h0.ne hg0
  refine ⟨vc, lt_of_le_of_ne hvc.1 (Ne.symm hvc0), ?_⟩
  have : c * vc - Real.log (1 + Real.exp (-vc)) = 0 := hg0
  linarith

/-- **Corollary 41** of v176, the limits: for each of the 19 forms and all `d`, `e`, the functions
`(−, +; (−q)_m, 1/(−q)_n)` tend to `2/3` at `q = 1`, and the functions `(−, +; (−q)_m, (−q)_n)`
satisfy `f/ψ → 1/(1 + 2e^{−b v_c})` and `t·log|f| → k_c(v_c)`.

Scope: `q = e^{−t}`; the forms `(a, b, c)` of `n75_d_forms`; real `d`, `e`; the functions are
`n75_d_f177` with `s₂ = 1` and `n75_d_f176` (double sums summed over `m` first); `v_c` is the
point given by `n75_d_vc_exists`. Not formalised: the census counts `300 + 228 + 194 + 194 = 916`
(data of the census) and the identification of `k_c(v_c)/(4π²)` with the measured exponents.
[formalises: v176 Corollary 41 (the limits at q = 1 for the 19 forms)] -/
theorem n75_d_cor41_lim : ∀ a b c : ℤ, (a, b, c) ∈ n75_d_forms → ∀ d e : ℝ,
    Tendsto (fun t ↦ n75_d_f177 a b c d e 1 t) (𝓝[>] 0) (𝓝 (2 / 3)) ∧
    ∃ vc : ℝ, 0 < vc ∧ c * vc = Real.log (1 + Real.exp (-vc)) ∧
      Tendsto (fun t ↦ n75_d_f176 a b c d e t / (n75_d_psi c e t : ℂ)) (𝓝[>] 0)
        (𝓝 (1 / (1 + 2 * (Real.exp (-(b * vc)) : ℂ)))) ∧
      Tendsto (fun t ↦ t * Real.log ‖n75_d_f176 a b c d e t‖) (𝓝[>] 0) (𝓝 (n75_d_k c vc)) := by
  intro a b c h d e
  obtain ⟨ha, hD, hyp176, hyp177⟩ := n75_d_cor41_hyp.2 a b c h
  have ha' : (1 : ℝ) ≤ a := by exact_mod_cast ha
  have hD' : (0 : ℝ) < a * c - b ^ 2 := by exact_mod_cast hD
  have hc : (0 : ℝ) < c := by nlinarith [sq_nonneg (b : ℝ)]
  have h1 := (n75_d_thm177 a b c d e 1 ha' hD' (by norm_num) hyp177).2
  refine ⟨by convert h1 using 2; norm_num, ?_⟩
  obtain ⟨vc, hvc0, hvc⟩ := n75_d_vc_exists hc
  obtain ⟨-, h2, h3⟩ := n75_d_thm176 a b c d e vc ha' hD' hvc0 hvc hyp176
  exact ⟨vc, hvc0, hvc, h2, h3⟩

/-- Corollary 42 (i) of v177, the radial limits: for each of the 19 forms, all `d`, `e` with
`a + d`, `c + e` even and `s₂ = ±1`, at every root of unity `ζ` of odd order `N`,
`f(ζe^{−t}) → f°(ζ)`; so these functions are bounded on every radius of odd order. -/
theorem n75_d_cor42_lim : ∀ a b c : ℤ, (a, b, c) ∈ n75_d_forms → ∀ d e : ℤ,
    Even (a + d) → Even (c + e) → ∀ s : ℂ, (s = 1 ∨ s = -1) →
    ∀ (N : ℕ) [NeZero N], Odd N → ∀ ζ : ℂ, IsPrimitiveRoot ζ N →
      Tendsto (fun t ↦ n75_d_f179 ζ a b c d e s t) (𝓝[>] 0)
        (𝓝 (n75_d_fcirc179 N ζ a b c d e s)) := by
  intro a b c h d e had hce s hs N _ hN ζ hζ
  obtain ⟨ha, hD, -, hyp177⟩ := n75_d_cor41_hyp.2 a b c h
  exact (n75_d_thm179 hN hζ ha had hce hD hs hyp177).2

/-- Corollary 42 (iii) of v177: for each of the 19 forms and all `d`, `e` with `a + d`, `c + e`
even, at every root of unity `ζ` of odd order `N`, `f/E_β → Ω⁻(ζ)`, and where `Ω⁻(ζ) ≠ 0`,
`t·log|f| → k_c(v_c)/N²`. -/
theorem n75_d_cor42_grow : ∀ a b c : ℤ, (a, b, c) ∈ n75_d_forms → ∀ d e : ℤ,
    Even (a + d) → Even (c + e) → ∃ vc : ℝ, 0 < vc ∧ c * vc = Real.log (1 + Real.exp (-vc)) ∧
    ∀ (N : ℕ) [NeZero N], Odd N → ∀ ζ : ℂ, IsPrimitiveRoot ζ N →
      Tendsto (fun t ↦ n75_d_f180 ζ a b c d e t / n75_d_Eb N ζ c e t) (𝓝[>] 0)
        (𝓝 (n75_d_Omega N ζ a b c d e vc)) ∧
      (n75_d_Omega N ζ a b c d e vc ≠ 0 →
        Tendsto (fun t ↦ t * Real.log ‖n75_d_f180 ζ a b c d e t‖) (𝓝[>] 0)
          (𝓝 (n75_d_k c vc / N ^ 2))) := by
  intro a b c h d e had hce
  obtain ⟨ha, hD, hyp176, -⟩ := n75_d_cor41_hyp.2 a b c h
  have hD' : (0 : ℝ) < a * c - b ^ 2 := by exact_mod_cast hD
  have ha' : (1 : ℝ) ≤ a := by exact_mod_cast ha
  have hc : (0 : ℝ) < c := by nlinarith [sq_nonneg (b : ℝ)]
  obtain ⟨vc, hvc0, hvc⟩ := n75_d_vc_exists hc
  refine ⟨vc, hvc0, hvc, fun N _ hN ζ hζ ↦ ?_⟩
  obtain ⟨-, -, h1, h2⟩ := n75_d_thm180 hN hζ ha had hce hD hvc0 hvc hyp176
  exact ⟨h1, h2⟩

/-- **Corollary 42** of v177, the analytic parts of (i) and (iii): for each of the 19 census forms
`(a, b, c)` and all `d`, `e` with `a + d`, `c + e` even, at every root of unity `ζ` of odd order
`N`: (i) the functions `(−, +; (−q)_m, 1/(−q)_n)` (`s₂ = ±1`) have the radial limit
`f(ζe^{−t}) → f°(ζ)`, so they are bounded on the radius; (iii) the functions
`(−, +; (−q)_m, (−q)_n)` satisfy `f/E_β → Ω⁻(ζ)`, and `t·log|f| → k_c(v_c)/N²` where
`Ω⁻(ζ) ≠ 0`.

Scope: `q = ζe^{−t}`; the forms of `n75_d_forms`; the functions `n75_d_f179`, `n75_d_f180` (double
sums summed over `m` first); `v_c` from `n75_d_vc_exists`. Not formalised: the census counts (the
194 + 194 functions, the 1,115 cells at orders 1 to 13), part (ii) (a statement about the census
list with Theorem 156 of v165), and the identification of `k_c(v_c)/(4π²)` with the census
exponent.
[formalises: v177 Corollary 42 (the analytic parts of i and iii)] -/
theorem n75_d_cor42 :
    (∀ a b c : ℤ, (a, b, c) ∈ n75_d_forms → ∀ d e : ℤ,
      Even (a + d) → Even (c + e) → ∀ s : ℂ, (s = 1 ∨ s = -1) →
      ∀ (N : ℕ) [NeZero N], Odd N → ∀ ζ : ℂ, IsPrimitiveRoot ζ N →
        Tendsto (fun t ↦ n75_d_f179 ζ a b c d e s t) (𝓝[>] 0)
          (𝓝 (n75_d_fcirc179 N ζ a b c d e s))) ∧
    (∀ a b c : ℤ, (a, b, c) ∈ n75_d_forms → ∀ d e : ℤ,
      Even (a + d) → Even (c + e) → ∃ vc : ℝ, 0 < vc ∧ c * vc = Real.log (1 + Real.exp (-vc)) ∧
      ∀ (N : ℕ) [NeZero N], Odd N → ∀ ζ : ℂ, IsPrimitiveRoot ζ N →
        Tendsto (fun t ↦ n75_d_f180 ζ a b c d e t / n75_d_Eb N ζ c e t) (𝓝[>] 0)
          (𝓝 (n75_d_Omega N ζ a b c d e vc)) ∧
        (n75_d_Omega N ζ a b c d e vc ≠ 0 →
          Tendsto (fun t ↦ t * Real.log ‖n75_d_f180 ζ a b c d e t‖) (𝓝[>] 0)
            (𝓝 (n75_d_k c vc / N ^ 2)))) :=
  ⟨n75_d_cor42_lim, n75_d_cor42_grow⟩

end MockTheta.N75
