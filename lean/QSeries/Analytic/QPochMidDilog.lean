module

public import QSeries.Analytic.RootOfUnityDilog
import Mathlib.Tactic
import Mathlib.Analysis.PSeries
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Series
import Mathlib.Topology.Algebra.InfiniteSum.Field

/-!
# `log ‖(z·e^{−t/2}; e^{−t})_∞‖` to the dilogarithm, uniformly on the closed unit disc

For `t > 0` and `‖z‖ ≤ 1`:

  `|log ‖(z·e^{−t/2}; e^{−t})_∞‖ + Re Li₂(z)/t| ≤ 5/4`

(`abs_log_norm_qPochhammerInf_mid_add_li2_le`). Unlike `abs_log_norm_qPochhammerInf_add_li2_le`
(`RootOfUnityDilog.lean`), the error is bounded uniformly up to the unit circle: with the
half-step `e^{−t/2}` the expansion `log ‖(a; Q)_∞‖ = −Re Σ_{d≥1} a^d/(d(1 − Q^d))` becomes
`−Re Σ zᵈ/(d·2 sinh(dt/2))`, and `1/y − 1/(2 sinh(y/2))` lies in `[0, min(y/8, 1/y)]`
(`mid_err_nonneg`, `mid_err_le_lin`, `mid_err_le_inv`), so the error terms sum to at most
`Σ_{dt ≤ 2} t/8 + Σ_{dt > 2} 1/(d²t) ≤ 5/4`.
-/

@[expose] public section

namespace QSeries.Analytic

open Filter Topology Finset

/-- `sinh u ≤ u·cosh u` for `u ≥ 0`. -/
lemma sinh_le_mul_cosh {u : ℝ} (hu : 0 ≤ u) : Real.sinh u ≤ u * Real.cosh u := by
  have hmono : MonotoneOn (fun v ↦ v * Real.cosh v - Real.sinh v) (Set.Ici 0) := by
    refine monotoneOn_of_deriv_nonneg (convex_Ici 0) (by fun_prop) (by fun_prop) ?_
    intro v hv
    rw [interior_Ici] at hv
    have hd : HasDerivAt (fun v ↦ v * Real.cosh v - Real.sinh v) (v * Real.sinh v) v := by
      exact (((hasDerivAt_id' v).mul (Real.hasDerivAt_cosh v)).sub
        (Real.hasDerivAt_sinh v)).congr_deriv (by ring)
    rw [hd.deriv]
    exact mul_nonneg (le_of_lt hv) (Real.sinh_nonneg_iff.2 (le_of_lt hv))
  have := hmono (Set.mem_Ici.2 le_rfl) (Set.mem_Ici.2 hu) hu
  simp only [zero_mul, Real.sinh_zero, sub_zero] at this
  linarith

/-- `e^{−y/2}/(1 − e^{−y}) = 1/(2 sinh(y/2))`. -/
lemma exp_half_div_one_sub_exp {y : ℝ} (hy : 0 < y) :
    Real.exp (-(y / 2)) / (1 - Real.exp (-y)) = 1 / (2 * Real.sinh (y / 2)) := by
  have h1 : Real.exp (-y) = Real.exp (-(y / 2)) * Real.exp (-(y / 2)) := by
    rw [← Real.exp_add]; ring_nf
  have h2 : Real.exp (y / 2) * Real.exp (-(y / 2)) = 1 := by rw [← Real.exp_add]; simp
  have hs : 0 < Real.sinh (y / 2) := Real.sinh_pos_iff.2 (by linarith)
  have hd : 0 < 1 - Real.exp (-y) := by
    have := Real.exp_lt_one_iff.2 (show -y < 0 by linarith); linarith
  have h2s : 2 * Real.sinh (y / 2) = Real.exp (y / 2) - Real.exp (-(y / 2)) := by
    rw [Real.sinh_eq]; ring
  rw [div_eq_div_iff hd.ne' (by positivity), h2s, h1]
  linear_combination h2

/-- `0 ≤ 1/y − 1/(2 sinh(y/2))`. -/
lemma mid_err_nonneg {y : ℝ} (hy : 0 < y) : 0 ≤ 1 / y - 1 / (2 * Real.sinh (y / 2)) := by
  have h := Real.self_le_sinh_iff.2 (show 0 ≤ y / 2 by linarith)
  have : 1 / (2 * Real.sinh (y / 2)) ≤ 1 / y :=
    one_div_le_one_div_of_le hy (by linarith)
  linarith

/-- `1/y − 1/(2 sinh(y/2)) ≤ 1/y`. -/
lemma mid_err_le_inv {y : ℝ} (hy : 0 < y) : 1 / y - 1 / (2 * Real.sinh (y / 2)) ≤ 1 / y := by
  have hs : 0 < Real.sinh (y / 2) := Real.sinh_pos_iff.2 (by linarith)
  have : 0 ≤ 1 / (2 * Real.sinh (y / 2)) := by positivity
  linarith

/-- `1/y − 1/(2 sinh(y/2)) ≤ y/8` for `0 < y ≤ 2`. -/
lemma mid_err_le_lin {y : ℝ} (hy : 0 < y) (hy2 : y ≤ 2) :
    1 / y - 1 / (2 * Real.sinh (y / 2)) ≤ y / 8 := by
  set u := y / 2 with hu
  have hu0 : 0 < u := by linarith
  have hs : 0 < Real.sinh u := Real.sinh_pos_iff.2 hu0
  have h1 := sinh_le_mul_cosh hu0.le
  have h2 := Real.cosh_le_exp_half_sq u
  have h3 : (1 - u ^ 2 / 2) * Real.exp (u ^ 2 / 2) ≤ 1 := by
    have := Real.add_one_le_exp (-(u ^ 2 / 2))
    have e : Real.exp (-(u ^ 2 / 2)) * Real.exp (u ^ 2 / 2) = 1 := by
      rw [← Real.exp_add]; simp
    nlinarith [Real.exp_pos (u ^ 2 / 2)]
  have hc : 0 < Real.cosh u := Real.cosh_pos u
  have hu1 : u ^ 2 / 2 ≤ 1 / 2 := by nlinarith
  -- `2 sinh u (1 − u²/2) ≤ 2u = y`
  have key : 2 * Real.sinh u * (1 - u ^ 2 / 2) ≤ y := by
    have h4 : Real.sinh u ≤ u * Real.exp (u ^ 2 / 2) :=
      h1.trans (mul_le_mul_of_nonneg_left h2 hu0.le)
    have h5 : 0 ≤ 1 - u ^ 2 / 2 := by linarith
    calc 2 * Real.sinh u * (1 - u ^ 2 / 2) ≤ 2 * (u * Real.exp (u ^ 2 / 2)) * (1 - u ^ 2 / 2) := by
          gcongr
      _ = 2 * u * ((1 - u ^ 2 / 2) * Real.exp (u ^ 2 / 2)) := by ring
      _ ≤ 2 * u * 1 := by gcongr
      _ = y := by rw [hu]; ring
  have : 1 / y - y / 8 ≤ 1 / (2 * Real.sinh u) := by
    rw [div_sub_div _ _ hy.ne' (by norm_num : (8 : ℝ) ≠ 0), div_le_div_iff₀ (by positivity)
      (by positivity)]
    have e : (1 * 8 - y * y) = 8 * (1 - u ^ 2 / 2) := by rw [hu]; ring
    rw [e]
    nlinarith
  linarith

/-- **`log ‖(z·e^{−t/2}; e^{−t})_∞‖` to the dilogarithm on the closed unit disc.** For
`t > 0` and `‖z‖ ≤ 1`: `|log ‖(z·e^{−t/2}; e^{−t})_∞‖ + Re Li₂(z)/t| ≤ 5/4`. -/
theorem abs_log_norm_qPochhammerInf_mid_add_li2_le {t : ℝ} (ht : 0 < t) {z : ℂ}
    (hz : ‖z‖ ≤ 1) :
    |Real.log ‖qPochhammerInf (z * (Real.exp (-(t / 2)) : ℂ)) (Real.exp (-t) : ℂ)‖ +
      (li2 z).re / t| ≤ 5 / 4 := by
  set r := Real.exp (-t) with hr
  set Q : ℂ := (r : ℂ) with hQdef
  set a : ℂ := z * (Real.exp (-(t / 2)) : ℂ) with ha_def
  have hr0 : 0 < r := Real.exp_pos _
  have hr1 : r < 1 := Real.exp_lt_one_iff.mpr (by linarith)
  have hQn : ‖Q‖ = r := by rw [hQdef, Complex.norm_real, Real.norm_of_nonneg hr0.le]
  have hQ : ‖Q‖ < 1 := hQn ▸ hr1
  set s := ‖a‖ with hs
  have he0 : 0 < Real.exp (-(t / 2)) := Real.exp_pos _
  have he1 : Real.exp (-(t / 2)) < 1 := Real.exp_lt_one_iff.mpr (by linarith)
  have hsz : s = ‖z‖ * Real.exp (-(t / 2)) := by
    rw [hs, ha_def, norm_mul, Complex.norm_real, Real.norm_of_nonneg he0.le]
  have hs0 : 0 ≤ s := norm_nonneg _
  have ha : s < 1 := by
    rw [hsz]
    calc ‖z‖ * Real.exp (-(t / 2)) ≤ 1 * Real.exp (-(t / 2)) := by gcongr
      _ < 1 := by linarith
  have haQ : ∀ k : ℕ, ‖a * Q ^ k‖ < 1 := fun k ↦ by
    rw [norm_mul, norm_pow]
    calc s * ‖Q‖ ^ k ≤ s * 1 := by gcongr; exact pow_le_one₀ (norm_nonneg _) hQ.le
      _ < 1 := by linarith
  -- the norm as the exponential of a sum of logarithms
  have hpos : ∀ k : ℕ, 0 < ‖1 - a * Q ^ k‖ := fun k ↦ by
    refine norm_pos_iff.mpr (sub_ne_zero.mpr fun h ↦ ?_)
    have := haQ k
    rw [← h, norm_one] at this; exact lt_irrefl _ this
  have hsl : Summable fun k : ℕ ↦ Real.log ‖1 - a * Q ^ k‖ := by
    have := Summable.summable_log_norm_one_add (f := fun k : ℕ ↦ -(a * Q ^ k))
      (by simpa using summable_norm_mul_pow a hQ)
    simpa [← sub_eq_add_neg] using this
  have hnorm : ‖qPochhammerInf a Q‖ = Real.exp (∑' k : ℕ, Real.log ‖1 - a * Q ^ k‖) := by
    rw [qPochhammerInf_eq_tprod a hQ, Multipliable.norm_tprod (multipliable_qPochhammerInf a hQ),
      Real.rexp_tsum_eq_tprod hpos hsl]
  have hlog0 : Real.log ‖qPochhammerInf a Q‖ = ∑' k : ℕ, Real.log ‖1 - a * Q ^ k‖ := by
    rw [hnorm, Real.log_exp]
  -- the double series
  set F : ℕ → ℕ → ℂ := fun k d ↦ (a * Q ^ k) ^ (d + 1) / (d + 1) with hF
  have hd1 : ∀ d : ℕ, ‖((d : ℂ) + 1)‖ = d + 1 := fun d ↦ by
    rw [show ((d : ℂ) + 1) = ((d + 1 : ℕ) : ℂ) by push_cast; ring, Complex.norm_natCast]
    push_cast; ring
  have hFle : ∀ k d, ‖F k d‖ ≤ r ^ k * s ^ d := fun k d ↦ by
    simp only [hF, norm_div, norm_pow, norm_mul, hQn, hd1]
    have h1 : (1 : ℝ) ≤ (d : ℝ) + 1 := by have := d.cast_nonneg (α := ℝ); linarith
    calc (s * r ^ k) ^ (d + 1) / ((d : ℝ) + 1) ≤ (s * r ^ k) ^ (d + 1) :=
          div_le_self (by positivity) h1
      _ = s ^ (d + 1) * (r ^ k) ^ (d + 1) := mul_pow _ _ _
      _ ≤ s ^ d * r ^ k := by
          have e1 : s ^ (d + 1) ≤ s ^ d := pow_le_pow_of_le_one hs0 ha.le (by omega)
          have e2 : (r ^ k) ^ (d + 1) ≤ (r ^ k) ^ 1 :=
            pow_le_pow_of_le_one (by positivity) (pow_le_one₀ hr0.le hr1.le) (by omega)
          rw [pow_one] at e2
          exact mul_le_mul e1 e2 (by positivity) (by positivity)
      _ = _ := by ring
  have hgr := summable_geometric_of_lt_one hr0.le hr1
  have hgs := summable_geometric_of_lt_one hs0 ha
  have hFs : Summable (Function.uncurry F) :=
    Summable.of_norm_bounded (hgr.mul_of_nonneg hgs (fun _ ↦ by positivity) fun _ ↦ by positivity)
      fun p ↦ hFle p.1 p.2
  have hlog : ∀ k, Real.log ‖1 - a * Q ^ k‖ = -(∑' d, F k d).re := fun k ↦ by
    have := (Complex.hasSum_taylorSeries_neg_log' (haQ k)).tsum_eq
    simp only [hF]
    rw [this, Complex.neg_re, neg_neg, Complex.log_re]
  set A : ℕ → ℂ := fun d ↦ a ^ (d + 1) / (d + 1) * (1 - Q ^ (d + 1))⁻¹ with hA
  have hQd : ∀ d : ℕ, ‖Q ^ (d + 1)‖ < 1 := fun d ↦ by
    rw [norm_pow]; exact pow_lt_one₀ (norm_nonneg _) hQ (by omega)
  have hinner : ∀ d, ∑' k, F k d = A d := fun d ↦ by
    simp only [hA]
    rw [← tsum_geometric_of_norm_lt_one (hQd d), ← tsum_mul_left]
    congr 1; ext k
    simp only [hF]
    rw [mul_pow, ← pow_mul, ← pow_mul, mul_comm k (d + 1)]; ring
  have hsA : Summable A := by
    have := hFs.prod_symm.prod
    simpa [Function.uncurry, hinner] using this
  have hS : ∑' k : ℕ, Real.log ‖1 - a * Q ^ k‖ = -(∑' d, A d).re := by
    simp_rw [hlog]
    have hsk : Summable fun k ↦ ∑' d, F k d := hFs.prod
    rw [tsum_neg, ← Complex.re_tsum hsk, ← hFs.tsum_comm]
    simp_rw [hinner]
  -- the main part `B`
  set B : ℕ → ℂ := fun d ↦ z ^ (d + 1) / ((d : ℂ) + 1) ^ 2 / (t : ℂ) with hB
  have ht0 : (t : ℂ) ≠ 0 := by exact_mod_cast ht.ne'
  have hBle : ∀ d, ‖B d‖ ≤ 1 / t * (1 / ((d : ℝ) + 1) ^ 2) := fun d ↦ by
    simp only [hB, norm_div, norm_pow, hd1, Complex.norm_real, Real.norm_of_nonneg ht.le]
    have : ‖z‖ ^ (d + 1) ≤ 1 := pow_le_one₀ (norm_nonneg _) hz
    have hp : 0 < ((d : ℝ) + 1) ^ 2 := by positivity
    rw [div_div, one_div_mul_one_div, mul_comm t]
    exact div_le_div_of_nonneg_right this (by positivity)
  have hsq : Summable fun d : ℕ ↦ 1 / ((d : ℝ) + 1) ^ 2 := by
    have := (Real.summable_one_div_nat_pow (p := 2)).2 (by norm_num)
    exact (summable_nat_add_iff 1).2 this |>.congr fun d ↦ by push_cast; ring
  have hsB : Summable B :=
    Summable.of_norm_bounded (hsq.mul_left (1 / t)) hBle
  have hsumB : ∑' d, B d = li2 z / t := by
    simp only [hB]
    rw [tsum_div_const, li2]
  -- the error `A − B`
  set E : ℕ → ℝ := fun d ↦ 1 / ((d : ℝ) + 1) *
    (1 / (((d : ℝ) + 1) * t) - 1 / (2 * Real.sinh (((d : ℝ) + 1) * t / 2))) with hE
  have hEle : ∀ d, ‖A d - B d‖ ≤ E d := by
    intro d
    have hy : 0 < ((d : ℝ) + 1) * t := by positivity
    have hQr : Q ^ (d + 1) = ((Real.exp (-(((d : ℝ) + 1) * t)) : ℝ) : ℂ) := by
      rw [hQdef, ← Complex.ofReal_pow, hr, ← Real.exp_nat_mul]; congr 2; push_cast; ring
    have har : a ^ (d + 1) = z ^ (d + 1) * ((Real.exp (-(((d : ℝ) + 1) * t / 2)) : ℝ) : ℂ) := by
      rw [ha_def, mul_pow, ← Complex.ofReal_pow, ← Real.exp_nat_mul]; congr 3; push_cast; ring
    have hden : 0 < 1 - Real.exp (-(((d : ℝ) + 1) * t)) := by
      have := Real.exp_lt_one_iff.2 (show -(((d : ℝ) + 1) * t) < 0 by linarith); linarith
    have hid := exp_half_div_one_sub_exp hy
    set ρ : ℝ := 1 / (2 * Real.sinh (((d : ℝ) + 1) * t / 2)) - 1 / (((d : ℝ) + 1) * t) with hρ
    have hd0 : (d : ℂ) + 1 ≠ 0 := by exact_mod_cast (Nat.succ_ne_zero d)
    set y : ℝ := ((d : ℝ) + 1) * t with hy_def
    have hA' : A d = z ^ (d + 1) / ((d : ℂ) + 1) *
        (((Real.exp (-(y / 2)) / (1 - Real.exp (-y))) : ℝ) : ℂ) := by
      simp only [hA, hQr, har]; push_cast; ring
    rw [hid] at hA'
    have hB' : B d = z ^ (d + 1) / ((d : ℂ) + 1) * ((1 / (((d : ℝ) + 1) * t) : ℝ) : ℂ) := by
      simp only [hB]; push_cast; field_simp
    have hAB : A d - B d = z ^ (d + 1) / ((d : ℂ) + 1) * (ρ : ℂ) := by
      rw [hA', hB', hρ, hy_def]; push_cast; ring
    rw [hAB, norm_mul, norm_div, norm_pow, hd1, Complex.norm_real, Real.norm_eq_abs]
    have hρ' : |ρ| = 1 / (((d : ℝ) + 1) * t) - 1 / (2 * Real.sinh (((d : ℝ) + 1) * t / 2)) := by
      rw [hρ, abs_sub_comm, abs_of_nonneg (mid_err_nonneg hy)]
    rw [hρ', hE]
    have hz1 : ‖z‖ ^ (d + 1) ≤ 1 := pow_le_one₀ (norm_nonneg _) hz
    have hnn := mid_err_nonneg hy
    have : ‖z‖ ^ (d + 1) / ((d : ℝ) + 1) ≤ 1 / ((d : ℝ) + 1) :=
      div_le_div_of_nonneg_right hz1 (by positivity)
    exact mul_le_mul_of_nonneg_right this hnn
  have hE0 : ∀ d, 0 ≤ E d := fun d ↦ by
    have hy : 0 < ((d : ℝ) + 1) * t := by positivity
    exact mul_nonneg (by positivity) (mid_err_nonneg hy)
  -- the partial sums of `E`
  set N : ℕ := ⌊2 / t⌋₊ with hN
  have hN1 : 2 / t < N + 1 := Nat.lt_floor_add_one _
  have hN2 : (N : ℝ) ≤ 2 / t := Nat.floor_le (by positivity)
  have hEb : ∀ d, E d ≤ (if d + 1 ≤ N then t / 8 else 0) +
      (if N < d + 1 then 1 / t * (((d + 1 : ℕ) : ℝ) ^ 2)⁻¹ else 0) := by
    intro d
    have hy : 0 < ((d : ℝ) + 1) * t := by positivity
    have hd0 : (0 : ℝ) < (d : ℝ) + 1 := by positivity
    by_cases h : d + 1 ≤ N
    · have h' : ¬ N < d + 1 := by omega
      simp only [h, h', ↓reduceIte, add_zero]
      have hle : ((d : ℝ) + 1) * t ≤ 2 := by
        have : ((d + 1 : ℕ) : ℝ) ≤ N := by exact_mod_cast h
        push_cast at this
        calc ((d : ℝ) + 1) * t ≤ (2 / t) * t := by gcongr; linarith
          _ = 2 := by field_simp
      have := mid_err_le_lin hy hle
      simp only [hE]
      calc 1 / ((d : ℝ) + 1) * (1 / (((d : ℝ) + 1) * t) -
            1 / (2 * Real.sinh (((d : ℝ) + 1) * t / 2))) ≤
            1 / ((d : ℝ) + 1) * (((d : ℝ) + 1) * t / 8) := by gcongr
        _ = t / 8 := by field_simp
    · have h' : N < d + 1 := by omega
      simp only [h, h', ↓reduceIte, zero_add]
      have := mid_err_le_inv hy
      simp only [hE]
      calc 1 / ((d : ℝ) + 1) * (1 / (((d : ℝ) + 1) * t) -
            1 / (2 * Real.sinh (((d : ℝ) + 1) * t / 2))) ≤
            1 / ((d : ℝ) + 1) * (1 / (((d : ℝ) + 1) * t)) := by gcongr
        _ = 1 / t * (((d + 1 : ℕ) : ℝ) ^ 2)⁻¹ := by push_cast; field_simp
  have hpart : ∀ n, ∑ d ∈ range n, E d ≤ 5 / 4 := by
    intro n
    refine (sum_le_sum fun d _ ↦ hEb d).trans ?_
    rw [sum_add_distrib]
    have h1 : ∑ d ∈ range n, (if d + 1 ≤ N then t / 8 else 0) ≤ 1 / 4 := by
      rw [← sum_filter]
      have hc : ((range n).filter fun d ↦ d + 1 ≤ N).card ≤ N := by
        calc ((range n).filter fun d ↦ d + 1 ≤ N).card ≤ (range N).card := by
              refine card_le_card fun d hd ↦ ?_
              simp only [mem_filter, mem_range] at hd ⊢; omega
          _ = N := card_range N
      rw [sum_const, nsmul_eq_mul]
      have : (((range n).filter fun d ↦ d + 1 ≤ N).card : ℝ) ≤ N := by exact_mod_cast hc
      calc (((range n).filter fun d ↦ d + 1 ≤ N).card : ℝ) * (t / 8) ≤ N * (t / 8) := by
            gcongr
        _ ≤ (2 / t) * (t / 8) := by gcongr
        _ = 1 / 4 := by field_simp; ring
    have h2 : ∑ d ∈ range n, (if N < d + 1 then 1 / t * (((d + 1 : ℕ) : ℝ) ^ 2)⁻¹ else 0) ≤
        1 := by
      have e : ∑ d ∈ range n, (if N < d + 1 then 1 / t * (((d + 1 : ℕ) : ℝ) ^ 2)⁻¹ else 0) =
          1 / t * ∑ i ∈ (range n).image (· + 1), (if N < i then ((i : ℝ) ^ 2)⁻¹ else 0) := by
        rw [sum_image (fun _ _ _ _ h ↦ by simpa using h), mul_sum]
        refine sum_congr rfl fun d _ ↦ ?_
        split_ifs <;> simp
      rw [e]
      have hsub : ∑ i ∈ (range n).image (· + 1), (if N < i then ((i : ℝ) ^ 2)⁻¹ else 0) ≤
          ∑ i ∈ Ioo N (n + 1), ((i : ℝ) ^ 2)⁻¹ := by
        rw [← sum_filter]
        refine sum_le_sum_of_subset_of_nonneg (fun i hi ↦ ?_) (fun _ _ _ ↦ by positivity)
        simp only [mem_filter, mem_image, mem_range] at hi
        obtain ⟨⟨d, hd, rfl⟩, h⟩ := hi
        simp only [mem_Ioo]; omega
      have hIoo := sum_Ioo_inv_sq_le (α := ℝ) N (n + 1)
      have hNt : 2 / ((N : ℝ) + 1) ≤ t := by
        rw [div_le_iff₀ (by positivity)]
        rw [div_lt_iff₀ ht] at hN1
        linarith
      calc 1 / t * ∑ i ∈ (range n).image (· + 1), (if N < i then ((i : ℝ) ^ 2)⁻¹ else 0) ≤
          1 / t * (2 / ((N : ℝ) + 1)) := by gcongr; exact hsub.trans hIoo
        _ ≤ 1 / t * t := by gcongr
        _ = 1 := by field_simp
    linarith
  have hsE : Summable E := summable_of_sum_range_le hE0 hpart
  have hEsum : ∑' d, E d ≤ 5 / 4 := Real.tsum_le_of_sum_range_le hE0 hpart
  have hsAB : Summable fun d ↦ ‖A d - B d‖ :=
    Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) hEle hsE
  -- assemble
  rw [hlog0, hS]
  have hre : (li2 z).re / t = (∑' d, B d).re := by
    rw [hsumB, Complex.div_ofReal_re]
  rw [hre]
  have hdiff : -(∑' d, A d).re + (∑' d, B d).re = -(∑' d, (A d - B d)).re := by
    rw [hsA.tsum_sub hsB, Complex.sub_re]; ring
  rw [hdiff, abs_neg]
  refine (Complex.abs_re_le_norm _).trans ((norm_tsum_le_tsum_norm hsAB).trans ?_)
  exact (hsAB.tsum_le_tsum hEle hsE).trans hEsum

end QSeries.Analytic
