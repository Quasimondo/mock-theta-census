module

public import Mathlib.NumberTheory.ZetaValues
public import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.Tactic

/-!
# Elementary bounds for `q`-products on the radius (for v121 Lemma P102 (iii))

`Q = e^{−ρ}`, `p₀ = e^{−ρ/2}`, `ρ > 0` (on the radius `x = iy` of v121, `ρ = |t| = 2πy`).

* `n74_d_qq_ge`: `(Q; Q)_s ≥ exp(−π²/(6ρ))` for every `s` (the series of `−log(1 − y)`, then
  `Q^k/(1 − Q^k) ≤ 1/(kρ)` and `Σ 1/k² = π²/6`);
* `n74_d_gauss_qq`: `e^{−ρs²/4} ≤ e^{1/ρ}·e^{ρs/4}·(Q; Q)_s`, i.e.
  `p₀^{s²/2}/(Q; Q)_s ≤ e^{1/ρ}·p₀^{−s/2}` (from `1 − e^{−u} ≥ u·e^{−u/2}` and
  `ρ^s·s!·e^{1/ρ} ≥ 1`);
* `n74_d_negq_le`: `(−p₀; Q)_n ≤ e^{1/ρ}` (from `p₀/(1 − p₀²) = 1/(2 sinh(ρ/2)) ≤ 1/ρ`).
-/

@[expose] public section

open Finset
open scoped Real

noncomputable section

namespace MockTheta.N74

/-- `1 − e^{−u} ≥ u·e^{−u/2}` for `u ≥ 0` (`2 sinh(u/2) ≥ u`). -/
lemma n74_d_one_sub_exp_ge {u : ℝ} (hu : 0 ≤ u) :
    u * Real.exp (-(u / 2)) ≤ 1 - Real.exp (-u) := by
  have h := (Real.self_le_sinh_iff).2 (by linarith : 0 ≤ u / 2)
  rw [Real.sinh_eq] at h
  have h2 : Real.exp (u / 2) * Real.exp (-(u / 2)) = 1 := by rw [← Real.exp_add]; simp
  have h3 : Real.exp (-(u / 2)) * Real.exp (-(u / 2)) = Real.exp (-u) := by
    rw [← Real.exp_add]; ring_nf
  have hp := Real.exp_pos (-(u / 2))
  nlinarith

/-- `a/(1 − a) ≤ 1/u` for `a = e^{−u}`, `u > 0`. -/
lemma n74_d_geom_le {u : ℝ} (hu : 0 < u) :
    Real.exp (-u) / (1 - Real.exp (-u)) ≤ 1 / u := by
  have h1 : Real.exp (-u) < 1 := Real.exp_lt_one_iff.2 (by linarith)
  have h2 := Real.add_one_le_exp u
  have h3 : Real.exp u * Real.exp (-u) = 1 := by rw [← Real.exp_add]; simp
  rw [div_le_div_iff₀ (by linarith) hu]
  have hp := Real.exp_pos (-u)
  nlinarith

/-- **`(Q; Q)_s ≥ exp(−π²/(6ρ))`** for `Q = e^{−ρ}`, `ρ > 0`, every `s`. -/
lemma n74_d_qq_ge {ρ : ℝ} (hρ : 0 < ρ) (s : ℕ) :
    Real.exp (-(π ^ 2 / (6 * ρ))) ≤ ∏ i ∈ range s, (1 - Real.exp (-ρ) ^ (i + 1)) := by
  set y : ℕ → ℝ := fun i ↦ Real.exp (-ρ) ^ (i + 1)
  have hy0 : ∀ i, 0 < y i := fun i ↦ by positivity
  have hy1 : ∀ i, y i < 1 := fun i ↦
    pow_lt_one₀ (Real.exp_pos _).le (Real.exp_lt_one_iff.2 (by linarith)) (by omega)
  -- the series of `−log(1 − yᵢ)`
  have hs : ∀ i ∈ range s, HasSum (fun k : ℕ ↦ y i ^ (k + 1) / (k + 1))
      (-Real.log (1 - y i)) := fun i _ ↦ by
    apply Real.hasSum_pow_div_log_of_abs_lt_one
    rw [abs_of_pos (hy0 i)]; exact hy1 i
  have hsum := hasSum_sum hs
  -- the comparison series `Σ 1/((k+1)²ρ) = π²/(6ρ)`
  have hz : HasSum (fun k : ℕ ↦ 1 / ((k + 1 : ℝ) ^ 2 * ρ)) (π ^ 2 / (6 * ρ)) := by
    have h0 := (hasSum_nat_add_iff' 1).2 hasSum_zeta_two
    simp only [Finset.range_one, Finset.sum_singleton, Nat.cast_zero, ne_eq,
      OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, div_zero, sub_zero,
      Nat.cast_add, Nat.cast_one] at h0
    convert h0.div_const ρ using 1
    · ext k; field_simp
    · field_simp
  have hle : ∀ k : ℕ, ∑ i ∈ range s, y i ^ (k + 1) / (k + 1) ≤ 1 / ((k + 1 : ℝ) ^ 2 * ρ) := by
    intro k
    set a := Real.exp (-(ρ * (k + 1)))
    have ha0 : 0 ≤ a := (Real.exp_pos _).le
    have ha1 : a < 1 := Real.exp_lt_one_iff.2 (by nlinarith)
    have hyk : ∀ i, y i ^ (k + 1) = a * a ^ i := fun i ↦ by
      simp only [y, a]
      rw [← pow_mul, ← pow_succ', ← Real.exp_nat_mul, ← Real.exp_nat_mul]
      congr 1; push_cast; ring
    have hgeo : ∑ i ∈ range s, a ^ i ≤ 1 / (1 - a) := by
      rw [one_div, ← tsum_geometric_of_lt_one ha0 ha1]
      exact Summable.sum_le_tsum _ (fun i _ ↦ pow_nonneg ha0 i)
        (summable_geometric_of_lt_one ha0 ha1)
    have hk : (0 : ℝ) < k + 1 := by positivity
    calc ∑ i ∈ range s, y i ^ (k + 1) / (k + 1)
        = a * (∑ i ∈ range s, a ^ i) / (k + 1) := by
          rw [Finset.mul_sum, Finset.sum_div]; exact Finset.sum_congr rfl fun i _ ↦ by rw [hyk]
      _ ≤ a * (1 / (1 - a)) / (k + 1) := by gcongr
      _ ≤ (1 / (ρ * (k + 1))) / (k + 1) := by
          gcongr
          rw [mul_one_div]
          exact n74_d_geom_le (by positivity)
      _ = 1 / ((k + 1 : ℝ) ^ 2 * ρ) := by field_simp
  have hcmp : ∑ i ∈ range s, -Real.log (1 - y i) ≤ π ^ 2 / (6 * ρ) := hasSum_le hle hsum hz
  have hpos : ∀ i ∈ range s, 0 < 1 - y i := fun i _ ↦ by linarith [hy1 i]
  have hprod : ∏ i ∈ range s, (1 - y i) = Real.exp (∑ i ∈ range s, Real.log (1 - y i)) := by
    rw [Real.exp_sum]
    exact (Finset.prod_congr rfl fun i hi ↦ Real.exp_log (hpos i hi)).symm
  rw [show (∏ i ∈ range s, (1 - Real.exp (-ρ) ^ (i + 1))) = ∏ i ∈ range s, (1 - y i) from rfl,
    hprod]
  apply Real.exp_le_exp.2
  rw [Finset.sum_neg_distrib] at hcmp
  linarith

lemma n74_d_sum_range_succ (s : ℕ) : ∑ i ∈ range s, ((i : ℝ) + 1) = s * (s + 1) / 2 := by
  induction s with
  | zero => simp
  | succ n ih => rw [Finset.sum_range_succ, ih]; push_cast; ring

/-- **`e^{−ρs²/4} ≤ e^{1/ρ}·e^{ρs/4}·(Q; Q)_s`**, `Q = e^{−ρ}`: in terms of `p₀ = e^{−ρ/2}`,
`p₀^{s²/2}/(Q; Q)_s ≤ e^{1/ρ}·p₀^{−s/2}`. -/
lemma n74_d_gauss_qq {ρ : ℝ} (hρ : 0 < ρ) (s : ℕ) :
    Real.exp (-(ρ * s ^ 2 / 4)) ≤ Real.exp (1 / ρ) * Real.exp (ρ * s / 4) *
      ∏ i ∈ range s, (1 - Real.exp (-ρ) ^ (i + 1)) := by
  have hfac : (1 / ρ) ^ s / (s.factorial : ℝ) ≤ Real.exp (1 / ρ) :=
    Real.pow_div_factorial_le_exp (1 / ρ) (by positivity) s
  have hlow : ρ ^ s * (s.factorial : ℝ) * Real.exp (-(ρ * (s * (s + 1) / 2) / 2)) ≤
      ∏ i ∈ range s, (1 - Real.exp (-ρ) ^ (i + 1)) := by
    have h1 : ∀ i ∈ range s, (ρ * (i + 1)) * Real.exp (-(ρ * (i + 1) / 2)) ≤
        1 - Real.exp (-ρ) ^ (i + 1) := fun i _ ↦ by
      rw [← Real.exp_nat_mul]
      have := n74_d_one_sub_exp_ge (u := ρ * (i + 1)) (by positivity)
      convert this using 3; push_cast; ring
    refine le_trans (le_of_eq ?_) (Finset.prod_le_prod₀ (fun i _ ↦ by positivity) h1)
    rw [Finset.prod_mul_distrib, Finset.prod_mul_distrib, ← Real.exp_sum,
      Finset.prod_const, Finset.card_range]
    congr 1
    · congr 1
      rw [← Finset.prod_range_add_one_eq_factorial]; push_cast; rfl
    · congr 1
      rw [← n74_d_sum_range_succ, Finset.mul_sum, Finset.sum_div, ← Finset.sum_neg_distrib]
  have hk : 1 ≤ Real.exp (1 / ρ) * (ρ ^ s * (s.factorial : ℝ)) := by
    have hf : (0 : ℝ) < s.factorial := by exact_mod_cast Nat.factorial_pos s
    rw [div_le_iff₀ hf, one_div, inv_pow] at hfac
    have h2 := mul_le_mul_of_nonneg_right hfac (pow_pos hρ s).le
    rw [inv_mul_cancel₀ (pow_pos hρ s).ne'] at h2
    rw [one_div]; linarith [h2]
  calc Real.exp (-(ρ * s ^ 2 / 4)) ≤ (Real.exp (1 / ρ) * (ρ ^ s * (s.factorial : ℝ))) *
        Real.exp (-(ρ * s ^ 2 / 4)) := le_mul_of_one_le_left (by positivity) hk
    _ = Real.exp (1 / ρ) * Real.exp (ρ * s / 4) *
        (ρ ^ s * (s.factorial : ℝ) * Real.exp (-(ρ * (s * (s + 1) / 2) / 2))) := by
        rw [show -(ρ * s ^ 2 / 4) = ρ * s / 4 + -(ρ * (s * (s + 1) / 2) / 2) by ring,
          Real.exp_add]
        ring
    _ ≤ _ := by gcongr

/-- **`(−p₀; Q)_n ≤ e^{1/ρ}`**: `Π_{i<n}(1 + p₀^{2i+1}) ≤ e^{1/ρ}` for `p₀ = e^{−ρ/2}`. -/
lemma n74_d_negq_le {ρ : ℝ} (hρ : 0 < ρ) (n : ℕ) :
    ∏ i ∈ range n, (1 + Real.exp (-(ρ / 2)) ^ (2 * i + 1)) ≤ Real.exp (1 / ρ) := by
  set p₀ := Real.exp (-(ρ / 2))
  have hp0 : 0 < p₀ := Real.exp_pos _
  have hq1 : p₀ ^ 2 < 1 := pow_lt_one₀ hp0.le (Real.exp_lt_one_iff.2 (by linarith)) (by norm_num)
  have h1 : ∏ i ∈ range n, (1 + p₀ ^ (2 * i + 1)) ≤
      ∏ i ∈ range n, Real.exp (p₀ ^ (2 * i + 1)) :=
    Finset.prod_le_prod₀ (fun i _ ↦ by positivity) fun i _ ↦ by
      have := Real.add_one_le_exp (p₀ ^ (2 * i + 1)); linarith
  refine h1.trans ?_
  rw [← Real.exp_sum]
  apply Real.exp_le_exp.2
  have hgeo : ∑ i ∈ range n, (p₀ ^ 2) ^ i ≤ 1 / (1 - p₀ ^ 2) := by
    rw [one_div, ← tsum_geometric_of_lt_one (by positivity) hq1]
    exact Summable.sum_le_tsum _ (fun i _ ↦ by positivity)
      (summable_geometric_of_lt_one (by positivity) hq1)
  have hs : ∑ i ∈ range n, p₀ ^ (2 * i + 1) = p₀ * ∑ i ∈ range n, (p₀ ^ 2) ^ i := by
    rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun i _ ↦ by ring
  rw [hs]
  calc p₀ * ∑ i ∈ range n, (p₀ ^ 2) ^ i ≤ p₀ * (1 / (1 - p₀ ^ 2)) := by gcongr
    _ ≤ 1 / ρ := by
      -- `ρ ≤ 1/p₀ − p₀ = 2 sinh(ρ/2)`
      have hsh := (Real.self_le_sinh_iff).2 (by linarith : 0 ≤ ρ / 2)
      rw [Real.sinh_eq] at hsh
      have he : Real.exp (ρ / 2) * p₀ = 1 := by
        simp only [p₀]; rw [← Real.exp_add]; simp
      rw [mul_one_div, div_le_div_iff₀ (by linarith) hρ]
      nlinarith

end MockTheta.N74
