module

public import MockTheta.N71DT230a
public import MockTheta.N71DT230cd
public import MockTheta.N71DT230b
public import MockTheta.N60DArcs
import Mathlib.Tactic

/-!
# v217 Corollary 81: `θ₄·𝒪` on the circle outside the sectors at `−1` and `±i`

Outside the sector of the width `Λ = √224` at `q = 1`: Theorem 230 (a) (`n71_d_T230a`) and
`|θ₄(q)| ≤ 8t^{−1/2}` (`N60.n60d_theta4_le`). Inside it, `q = e^{−τ}`, `τ = t(1 + iσ)`,
`|σ| ≤ Λ`: `|θ₄(e^{−τ})| ≤ 3|π/τ|^{1/2}e^{−π²/(4t(1+σ²))}` (Lemma P198, `N26.n26_lemmaP198`)
and `|g₁(τ)| ≤ A·t^{−p}·e^{(π²/12 + (π/6)|σ|)/(t(1+σ²))}`: for `|σ| ≤ λ` from the bound (★) of
Lemma P189 (`N60.n60d_g1_bound`, with `V/2 ≤ π/6`), for `λ ≤ |σ| ≤ Λ` from Lemma P267 (c)
(the hypothesis `n71_d_HypP267c2`, with `e^{−π/(2|σ|)} ≤ 1`). The exponent of the product is
at most `((π/6)|σ| − π²/6)/(1 + σ²) ≤ π²/180` (`n71_d_expo`; the text: `≤ 0.041`).
-/

@[expose] public section

open Complex Set Filter Topology
open scoped Real

noncomputable section

namespace MockTheta.N71

open MockTheta.V189

/-- `(π/6)x − π²/6 ≤ (π²/180)(1 + x²)` for all real `x` (the maximum of the quotient is `0.041`
at `x = 6.44`, below `π²/180 = 0.0548`). -/
lemma n71_d_expo (x : ℝ) : π / 6 * x - π ^ 2 / 6 ≤ π ^ 2 / 180 * (1 + x ^ 2) := by
  have hp := Real.pi_gt_d2
  nlinarith [sq_nonneg (π * x - 15)]

/-- The product in the sector at `q = 1`. -/
lemma n71_d_C81_fin {t σ A p : ℝ} (ht : 0 < t) (ht4 : t ≤ 1 / 4) (hA : 0 < A) (hp : 0 ≤ p)
    {x y : ℂ}
    (hx : ‖x‖ ≤ 3 * √(π / t) * Real.exp (-(π ^ 2 * (1 / (t * (1 + σ ^ 2))) / 4)))
    (hy : ‖y‖ ≤ A * t ^ (-p) * Real.exp ((π ^ 2 / 12 + π / 6 * |σ|) / (t * (1 + σ ^ 2)))) :
    ‖x * y‖ ≤ Real.exp (π ^ 2 / (180 * t) +
      (|Real.log (3 * √π * A)| + (p + 1 / 2)) * (√t)⁻¹ * Real.log (1 / t)) := by
  have hD : 0 < 1 + σ ^ 2 := by positivity
  have hE : (π ^ 2 / 12 + π / 6 * |σ|) / (t * (1 + σ ^ 2)) - π ^ 2 * (1 / (t * (1 + σ ^ 2))) / 4
      ≤ π ^ 2 / (180 * t) := by
    have h := n71_d_expo |σ|
    rw [sq_abs] at h
    rw [show (π ^ 2 / 12 + π / 6 * |σ|) / (t * (1 + σ ^ 2)) - π ^ 2 * (1 / (t * (1 + σ ^ 2))) / 4
      = (π / 6 * |σ| - π ^ 2 / 6) / (1 + σ ^ 2) / t by field_simp; ring,
      show π ^ 2 / (180 * t) = π ^ 2 / 180 / t by field_simp]
    exact div_le_div_of_nonneg_right ((div_le_iff₀ hD).2 h) ht.le
  have hsq : √(π / t) = √π * t ^ (-(1 / 2 : ℝ)) := by
    rw [Real.sqrt_div' _ ht.le, Real.rpow_neg ht.le, ← Real.sqrt_eq_rpow, div_eq_mul_inv]
  have hpow : t ^ (-(1 / 2 : ℝ)) * t ^ (-p) = t ^ (-(p + 1 / 2)) := by
    rw [← Real.rpow_add ht]; ring_nf
  have hpoly := n71_d_poly_le ht ht4 (A := 3 * √π * A) (by positivity) (k := p + 1 / 2)
    (by linarith)
  rw [norm_mul]
  calc ‖x‖ * ‖y‖ ≤ (3 * √(π / t) * Real.exp (-(π ^ 2 * (1 / (t * (1 + σ ^ 2))) / 4))) *
        (A * t ^ (-p) * Real.exp ((π ^ 2 / 12 + π / 6 * |σ|) / (t * (1 + σ ^ 2)))) :=
        mul_le_mul hx hy (norm_nonneg _) (by positivity)
    _ = 3 * √π * A * (t ^ (-(1 / 2 : ℝ)) * t ^ (-p)) *
        Real.exp ((π ^ 2 / 12 + π / 6 * |σ|) / (t * (1 + σ ^ 2)) -
          π ^ 2 * (1 / (t * (1 + σ ^ 2))) / 4) := by
        rw [hsq, sub_eq_add_neg, Real.exp_add]; ring
    _ ≤ 3 * √π * A * t ^ (-(p + 1 / 2)) * Real.exp (π ^ 2 / (180 * t)) := by
        rw [hpow]; gcongr
    _ ≤ Real.exp ((|Real.log (3 * √π * A)| + (p + 1 / 2)) * (√t)⁻¹ * Real.log (1 / t)) *
        Real.exp (π ^ 2 / (180 * t)) := by gcongr
    _ = _ := by rw [← Real.exp_add, add_comm]

/-- **Corollary 81** of v217 (`θ₄·𝒪` on the circle), given Lemma P267 (c): there are `t₀`, `C`
such that for `0 < t ≤ t₀` and `q = e^{−t+iθ}` with `θ` at the distance at least `Λt` from `π`
and at least `λt` from `±π/2` (modulo `2π`):
`|θ₄(q)·𝒪(q)| ≤ exp(π²/(180t) + C·t^{−1/2}·log(1/t))`.

Scope: `Λ = √224`, `λ = √15`; `θ₄(q) = N14.n14_phi (−q)` and `𝒪(q) = g₁(t − iθ)` (`V189.gc 1`)
as in the integrand `N60.n60d_F` of Cauchy's formula for `c(n)`; the distances are the hypotheses
`Λt ≤ |θ − π − 2πk|`, `λt ≤ |θ − π/2 − πk|` for all integers `k`; `t^{−1/2}` is `(√t)⁻¹`.
Lemma P267 (c) of v217 is the hypothesis `n71_d_HypP267c2`, used only for `λ ≤ |σ| ≤ Λ` (for
`|σ| ≤ λ` the bound (★) of Lemma P189 of v189 suffices, so Theorem 230 (d) is not needed).
[formalises: v217 Corollary 81 (given Lemma P267)] -/
theorem n71_d_C81 (H : n71_d_HypP267c2) :
    ∃ t₀ > 0, ∃ C : ℝ, ∀ t θ : ℝ, 0 < t → t ≤ t₀ →
      (∀ k : ℤ, √224 * t ≤ |θ - π - 2 * π * k|) → (∀ k : ℤ, √15 * t ≤ |θ - π / 2 - π * k|) →
      ‖N14.n14_phi (-cexp (-((t : ℂ) - θ * I))) * gc 1 ((t : ℂ) - θ * I)‖ ≤
        Real.exp (π ^ 2 / (180 * t) + C * (√t)⁻¹ * Real.log (1 / t)) := by
  obtain ⟨ta, hta, Ca, hCa⟩ := n71_d_T230a
  obtain ⟨tc, htc, Cc, kc, hc⟩ := H
  obtain ⟨Cg, hCg⟩ := N60.n60d_g1_bound
  set A₁ := |Cg| + 1
  set A₂ := |Cc| + 1
  set K₁ := |Real.log (3 * √π * A₁)| + ((2 : ℝ) + 1 / 2)
  set K₂ := |Real.log (3 * √π * A₂)| + (|kc| + 1 / 2)
  set K₀ := |Ca| + (|Real.log 8| + 1 / 2)
  refine ⟨min (min ta tc) (1 / 225), lt_min (lt_min hta htc) (by norm_num), K₀ + K₁ + K₂,
    fun t θ ht htt hπ hi ↦ ?_⟩
  have hta' : t ≤ ta := htt.trans ((min_le_left _ _).trans (min_le_left _ _))
  have htc' : t ≤ tc := htt.trans ((min_le_left _ _).trans (min_le_right _ _))
  have ht225 : t ≤ 1 / 225 := htt.trans (min_le_right _ _)
  have ht4 : t ≤ 1 / 4 := by linarith
  have ht1 : t ≤ 1 := by linarith
  have hs := two_le_s ht ht4
  have hL := log_inv_t_ge ht ht4
  have hsL : 0 ≤ (√t)⁻¹ * Real.log (1 / t) := by positivity
  have hK₁ : 0 ≤ K₁ := by positivity
  have hK₂ : 0 ≤ K₂ := by positivity
  have hK₀ : 0 ≤ K₀ := by positivity
  have eK₀ : K₀ = |Ca| + (|Real.log 8| + 1 / 2) := rfl
  have eK₁ : K₁ = |Real.log (3 * √π * A₁)| + ((2 : ℝ) + 1 / 2) := rfl
  have eK₂ : K₂ = |Real.log (3 * √π * A₂)| + (|kc| + 1 / 2) := rfl
  -- the final comparison of exponents
  have hfin : ∀ K : ℝ, K ≤ K₀ + K₁ + K₂ →
      Real.exp (π ^ 2 / (180 * t) + K * (√t)⁻¹ * Real.log (1 / t)) ≤
        Real.exp (π ^ 2 / (180 * t) + (K₀ + K₁ + K₂) * (√t)⁻¹ * Real.log (1 / t)) :=
    fun K hK ↦ Real.exp_le_exp.2 (by nlinarith [mul_le_mul_of_nonneg_right hK hsL])
  by_cases hfar : ∀ k : ℤ, √224 * t ≤ |θ - 2 * π * k|
  · -- outside the sector at `q = 1`
    have hb := hCa t θ ht hta' hfar hπ hi
    have h4 := N60.n60d_theta4_le ht ht1 θ
    have hpoly := n71_d_poly_le ht ht4 (A := 8) (by norm_num) (k := 1 / 2) (by norm_num)
    rw [Real.rpow_neg ht.le, ← Real.sqrt_eq_rpow, ← div_eq_mul_inv] at hpoly
    rw [norm_mul]
    calc _ ≤ 8 / √t * Real.exp (π ^ 2 / (180 * t) + Ca * (√t)⁻¹ * Real.log (1 / t)) :=
          mul_le_mul h4 hb (norm_nonneg _) (by positivity)
      _ ≤ Real.exp ((|Real.log 8| + 1 / 2) * (√t)⁻¹ * Real.log (1 / t)) *
          Real.exp (π ^ 2 / (180 * t) + Ca * (√t)⁻¹ * Real.log (1 / t)) := by gcongr
      _ = Real.exp (π ^ 2 / (180 * t) + (Ca + (|Real.log 8| + 1 / 2)) * (√t)⁻¹ *
          Real.log (1 / t)) := by rw [← Real.exp_add]; ring_nf
      _ ≤ _ := hfin _ (by linarith [le_abs_self Ca, eK₀])
  · -- inside the sector at `q = 1`
    push Not at hfar
    obtain ⟨k, hk⟩ := hfar
    set σ : ℝ := -(θ - 2 * π * k) / t
    have hσ : |σ| ≤ √224 := by
      simp only [σ]; rw [abs_div, abs_neg, abs_of_pos ht, div_le_iff₀ ht]; exact hk.le
    have hτ : (t : ℂ) - θ * I = n71_tau t σ + 2 * π * I * ((-k : ℤ) : ℂ) := by
      simp only [n71_tau, σ]
      have : (t : ℂ) ≠ 0 := by exact_mod_cast ht.ne'
      push_cast; field_simp; ring
    rw [hτ, n71_d_gc_add, n71_d_cexp_shift]
    have hσ2 : σ ^ 2 ≤ 224 := by
      have := n71_d_sq_ge (abs_nonneg σ) le_rfl
      nlinarith [abs_nonneg σ, Real.sq_sqrt (show (0 : ℝ) ≤ 224 by norm_num),
        Real.sqrt_nonneg 224, sq_abs σ, mul_le_mul hσ hσ (abs_nonneg σ) (Real.sqrt_nonneg 224)]
    have hD : 0 < 1 + σ ^ 2 := by positivity
    -- `θ₄`
    have hre : 0 < (n71_tau t σ).re := by simp [n71_tau, ht]
    obtain ⟨-, -, hP, hy⟩ := N26.n26_lemmaP198 hre
    have hy' := hy t σ ht (by simp only [n71_tau]; ring)
    have hy1 : 1 ≤ (1 / n71_tau t σ).re := by
      rw [hy', le_div_iff₀ (by positivity)]; nlinarith
    obtain ⟨-, h4⟩ := hP hy1
    have hnorm : t ≤ ‖n71_tau t σ‖ := by
      have := Complex.re_le_norm (n71_tau t σ); simpa [n71_tau] using this
    have hx : ‖N14.n14_phi (-cexp (-n71_tau t σ))‖ ≤
        3 * √(π / t) * Real.exp (-(π ^ 2 * (1 / (t * (1 + σ ^ 2))) / 4)) := by
      rw [hy'] at h4
      exact h4.trans (by gcongr; exact N60.n60d_norm_sqrt_pi_div ht hnorm)
    by_cases hsm : |σ| ≤ √15
    · -- the bound (★) of Lemma P189
      have hg := hCg t σ ht (by linarith) hsm
      have hV : V210.Vcl * |σ| / 2 ≤ π / 6 * |σ| := by
        have := V210.Vcl_le
        have := Real.pi_gt_d2
        nlinarith [abs_nonneg σ]
      have hyb : ‖gc 1 (n71_tau t σ)‖ ≤ A₁ * t ^ (-(2 : ℝ)) *
          Real.exp ((π ^ 2 / 12 + π / 6 * |σ|) / (t * (1 + σ ^ 2))) := by
        have hc : Cg / t ^ 2 ≤ A₁ * t ^ (-(2 : ℝ)) := by
          rw [Real.rpow_neg ht.le, show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast,
            div_eq_mul_inv]
          exact mul_le_mul_of_nonneg_right (by simp only [A₁]; linarith [le_abs_self Cg])
            (by positivity)
        have he : (π ^ 2 / 12 + V210.Vcl * |σ| / 2) / (t * (1 + σ ^ 2)) ≤
            (π ^ 2 / 12 + π / 6 * |σ|) / (t * (1 + σ ^ 2)) :=
          div_le_div_of_nonneg_right (by linarith) (by positivity)
        exact hg.trans (mul_le_mul hc (Real.exp_le_exp.2 he) (Real.exp_pos _).le (by positivity))
      have := n71_d_C81_fin ht ht4 (by positivity) (by norm_num) hx hyb
      exact this.trans (hfin _ (by linarith [eK₁, eK₂]))
    · -- Lemma P267 (c)
      push Not at hsm
      have hg := hc t σ ht htc' hσ
      have hyb : ‖gc 1 (n71_tau t σ)‖ ≤ A₂ * t ^ (-|kc|) *
          Real.exp ((π ^ 2 / 12 + π / 6 * |σ|) / (t * (1 + σ ^ 2))) := by
        refine hg.trans ?_
        have hc' : Cc / t ^ kc ≤ A₂ * t ^ (-|kc|) := by
          rw [div_eq_mul_inv, ← Real.rpow_neg ht.le]
          have h1 : t ^ (-kc) ≤ t ^ (-|kc|) :=
            Real.rpow_le_rpow_of_exponent_ge ht ht1 (by linarith [le_abs_self kc])
          have h0 : 0 < t ^ (-kc) := Real.rpow_pos_of_pos ht _
          calc Cc * t ^ (-kc) ≤ |Cc| * t ^ (-kc) :=
                mul_le_mul_of_nonneg_right (le_abs_self Cc) h0.le
            _ ≤ A₂ * t ^ (-|kc|) := mul_le_mul (by simp [A₂]) h1 h0.le (by positivity)
        have he : (π ^ 2 / 12 + π / 6 * |σ| * Real.exp (-(π / (2 * |σ|)))) / (1 + σ ^ 2) / t ≤
            (π ^ 2 / 12 + π / 6 * |σ|) / (t * (1 + σ ^ 2)) := by
          rw [div_div, mul_comm (1 + σ ^ 2) t]
          refine div_le_div_of_nonneg_right ?_ (by positivity)
          have h1 : Real.exp (-(π / (2 * |σ|))) ≤ 1 := by
            rw [Real.exp_le_one_iff, neg_nonpos]; positivity
          have : 0 ≤ π / 6 * |σ| := by positivity
          nlinarith
        exact mul_le_mul hc' (Real.exp_le_exp.2 he) (Real.exp_pos _).le (by positivity)
      have := n71_d_C81_fin ht ht4 (by positivity) (abs_nonneg kc) hx hyb
      exact this.trans (hfin _ (by linarith [eK₁, eK₂]))

/-- **Theorem 230** of v217, all four parts, given Lemma P267: (a) `n71_d_T230a`, (b)
`n71_d_T230b`, (c) `n71_d_T230c`, (d) `n71_d_T230d`.

Scope: the conjunction of the four parts with their scopes; (a) and (b) need no hypothesis, (c)
uses Lemma P267 (b) of v217 (`n71_d_HypP267b1`, `n71_d_HypP267b2`) and (d) uses Lemma P267 (c)
(`n71_d_HypP267c2`).
[formalises: v217 Theorem 230 (given Lemma P267)] -/
theorem n71_d_T230 (H1 : n71_d_HypP267b1) (H2 : n71_d_HypP267b2) (H3 : n71_d_HypP267c2) :
    type_of% n71_d_T230a ∧ type_of% n71_d_T230b ∧ type_of% (n71_d_T230c H1 H2) ∧
      type_of% (n71_d_T230d H3) :=
  ⟨n71_d_T230a, n71_d_T230b, n71_d_T230c H1 H2, n71_d_T230d H3⟩

end MockTheta.N71
