module

public import MockTheta.N77R12Dec
public import QSeries.Analytic.QPochRatioNear
import Mathlib.Tactic

/-!
# v281 Lemma P391: `F_r(z)` near `z = 0`

For `Re(tz) ≥ 0` and `|2ktz| + 2k|t| ≤ c/2` (`c` the gap of `n77_r11_gap`):

  `|F_r(z)| ≤ (2/c)^k·|(q; q)_∞|·exp(3|2ktz|^{1/2}/Re t + |t|k²|z|²/2)`   (`n77_r12_near`),

from `(xq^{r+1}; q)_∞ = (xq; q)_∞/(xq; q)_r`, `x = e^{−2ktz}`, the ratio bound
`QSeries.Analytic.qPochhammerInf_ratio_near` and `|1 − xq^i| ≥ c/2` for `1 ≤ i ≤ r < k`.
-/

open Complex Finset Filter Topology QSeries.Modular QSeries.Analytic MockTheta.N74
open scoped QTheory Real

@[expose] public section

noncomputable section

namespace MockTheta.N77

/-- `|F_r(z)|` near `0`, relative to `|(q; q)_∞|`. -/
theorem n77_r12_near {h : ℤ} {k : ℕ} (hk : Odd k) (hc : Int.gcd h k = 1) :
    ∃ c > 0, c ≤ 1 ∧ ∀ t : ℂ, 0 < t.re → ∀ n r : ℕ, r < k → ∀ z : ℂ, 0 ≤ (t * z).re →
      ‖2 * k * t * z‖ + 2 * k * ‖t‖ ≤ c / 2 →
      ‖n77_r12_F h k n r t z‖ ≤ (2 / c) ^ k *
        ‖qPochhammerInf (n77_r12_q h k t) (n77_r12_q h k t)‖ *
        Real.exp (3 * Real.sqrt ‖2 * k * t * z‖ / t.re + ‖t‖ * k ^ 2 * ‖z‖ ^ 2 / 2) := by
  obtain ⟨c₀, hc₀, hgap⟩ := n77_r11_gap hk hc
  refine ⟨min c₀ 1, lt_min hc₀ one_pos, min_le_right _ _, fun t ht n r hr z hz hsmall ↦ ?_⟩
  set c := min c₀ 1
  have hc0 : 0 < c := lt_min hc₀ one_pos
  have hc1 : c ≤ 1 := min_le_right _ _
  have hk0 : k ≠ 0 := by obtain ⟨m, rfl⟩ := hk; omega
  set q := n77_r12_q h k t with hqdef
  set v : ℂ := 2 * k * t * z
  have hv : 0 ≤ v.re := by
    have : v = ((2 * k : ℝ) : ℂ) * (t * z) := by simp [v]; ring
    rw [this, Complex.re_ofReal_mul]; positivity
  have hq := n77_r12_norm_q_lt h k ht
  rw [← hqdef] at hq
  have hqn : ‖q‖ ≤ Real.exp (-(2 * t.re)) := (n77_r12_norm_q h k t).le
  -- the ratio
  obtain ⟨E, hE, hrat⟩ := qPochhammerInf_ratio_near (q := q) (v := v) (σ := 2 * t.re)
    (by linarith) hqn hv
  have hsplit := qPochhammerInf_eq_qPochhammer_mul (cexp (-v) * q) hq r
  have hx : cexp (-v) * q * q ^ r = cexp (-(2 * k * t * z)) * q ^ (r + 1) := by
    simp only [v]; ring
  rw [hx] at hsplit
  -- lower bound for `(xq; q)_r`
  have hfac : ∀ i ∈ range r, c / 2 ≤ ‖1 - cexp (-v) * q * q ^ i‖ := by
    intro i hi
    have hi' : i + 1 < k := by have := mem_range.1 hi; omega
    have hnd : ¬ k ∣ i + 1 := fun hd ↦ by
      have := Nat.le_of_dvd (by omega) hd; omega
    have hg := hgap (i + 1) hnd 0 (by simp)
    rw [neg_zero, Complex.exp_zero, mul_one] at hg
    have hqi : cexp (-v) * q * q ^ i = qOf ((h : ℂ) / k) ^ (2 * (i + 1)) *
        cexp (-(v + 2 * (i + 1 : ℕ) * t)) := by
      rw [mul_assoc, ← pow_succ', hqdef, n77_r12_q, ← pow_mul, cuspQ_pow,
        show -(v + 2 * ((i + 1 : ℕ) : ℂ) * t) = -v + -(((2 * (i + 1) : ℕ) : ℂ) * t) by
          push_cast; ring, Complex.exp_add]
      ring
    rw [hqi]
    have hζ : ‖qOf ((h : ℂ) / k) ^ (2 * (i + 1))‖ = 1 := by
      rw [norm_pow, show ((h : ℂ) / k) = ((h / k : ℝ) : ℂ) by push_cast; ring,
        norm_qOf_ofReal, one_pow]
    have hre : 0 ≤ (v + 2 * (i + 1 : ℕ) * t).re := by
      rw [add_re, show (2 * (i + 1 : ℕ) * t : ℂ) = (((2 * (i + 1) : ℕ) : ℝ) : ℂ) * t by
        push_cast; ring, Complex.re_ofReal_mul]
      have := ht.le; positivity
    have h1 := n77_r11_norm_one_sub_exp_le hre
    have h2 : ‖v + 2 * (i + 1 : ℕ) * t‖ ≤ ‖v‖ + 2 * k * ‖t‖ := by
      refine (norm_add_le _ _).trans ?_
      have : ((i + 1 : ℕ) : ℝ) ≤ k := by exact_mod_cast hi'.le
      have e : ‖2 * ((i + 1 : ℕ) : ℂ) * t‖ = 2 * ((i + 1 : ℕ) : ℝ) * ‖t‖ := by
        rw [norm_mul, norm_mul, Complex.norm_natCast, Complex.norm_two]
      rw [e]
      nlinarith [norm_nonneg t]
    have e : 1 - qOf ((h : ℂ) / k) ^ (2 * (i + 1)) * cexp (-(v + 2 * (i + 1 : ℕ) * t)) =
        (1 - qOf ((h : ℂ) / k) ^ (2 * (i + 1))) +
          qOf ((h : ℂ) / k) ^ (2 * (i + 1)) * (1 - cexp (-(v + 2 * (i + 1 : ℕ) * t))) := by ring
    rw [e]
    have h3 := norm_sub_norm_le (1 - qOf ((h : ℂ) / k) ^ (2 * (i + 1)))
      (-(qOf ((h : ℂ) / k) ^ (2 * (i + 1)) * (1 - cexp (-(v + 2 * (i + 1 : ℕ) * t)))))
    rw [sub_neg_eq_add, norm_neg, norm_mul, hζ, one_mul] at h3
    have hcc : c ≤ c₀ := min_le_left _ _
    linarith
  have hlow : (c / 2) ^ r ≤ ‖qPochhammer (cexp (-v) * q) q r‖ := by
    rw [qPochhammer, norm_prod]
    calc (c / 2) ^ r = ∏ _i ∈ range r, c / 2 := by rw [prod_const, card_range]
      _ ≤ _ := Finset.prod_le_prod₀ (fun _ _ ↦ by positivity) hfac
  have hlow0 : 0 < ‖qPochhammer (cexp (-v) * q) q r‖ := lt_of_lt_of_le (by positivity) hlow
  -- assemble
  have hP : ‖qPochhammerInf (cexp (-(2 * k * t * z)) * q ^ (r + 1)) q‖ ≤
      (2 / c) ^ k * ‖qPochhammerInf q q‖ * Real.exp (3 * Real.sqrt ‖v‖ / t.re) := by
    have e1 : ‖qPochhammerInf (cexp (-(2 * k * t * z)) * q ^ (r + 1)) q‖ =
        ‖qPochhammerInf q q‖ * ‖cexp E‖ / ‖qPochhammer (cexp (-v) * q) q r‖ := by
      rw [← norm_mul, ← hrat, hsplit, norm_mul]; field_simp
    rw [e1, div_le_iff₀ hlow0]
    have hE' : ‖cexp E‖ ≤ Real.exp (3 * Real.sqrt ‖v‖ / t.re) := by
      rw [Complex.norm_exp]; refine Real.exp_le_exp.2 ((re_le_norm E).trans (hE.trans ?_))
      rw [show 6 * Real.sqrt ‖v‖ / (2 * t.re) = 3 * Real.sqrt ‖v‖ / t.re by field_simp; ring]
    have hck : 1 ≤ (2 / c) ^ k * (c / 2) ^ r := by
      have h2c : 1 ≤ 2 / c := by rw [le_div_iff₀ hc0]; linarith
      calc (1 : ℝ) = (2 / c) ^ r * (c / 2) ^ r := by
            rw [← mul_pow, div_mul_div_comm, mul_comm 2 c, div_self (by positivity), one_pow]
        _ ≤ (2 / c) ^ k * (c / 2) ^ r := by
            gcongr
    calc ‖qPochhammerInf q q‖ * ‖cexp E‖ ≤
        ‖qPochhammerInf q q‖ * Real.exp (3 * Real.sqrt ‖v‖ / t.re) * 1 := by
          rw [mul_one]; gcongr
      _ ≤ ‖qPochhammerInf q q‖ * Real.exp (3 * Real.sqrt ‖v‖ / t.re) *
            ((2 / c) ^ k * (c / 2) ^ r) := by gcongr
      _ ≤ _ := by
          rw [show ‖qPochhammerInf q q‖ * Real.exp (3 * Real.sqrt ‖v‖ / t.re) *
            ((2 / c) ^ k * (c / 2) ^ r) = (2 / c) ^ k * ‖qPochhammerInf q q‖ *
              Real.exp (3 * Real.sqrt ‖v‖ / t.re) * (c / 2) ^ r by ring]
          gcongr
  have hX : ‖cexp (-(t * ((k : ℂ) ^ 2 * z ^ 2 / 2 + k * ((r : ℂ) + n + 3 / 2) * z +
      (n77_r12_c n r : ℂ))))‖ ≤ Real.exp (‖t‖ * k ^ 2 * ‖z‖ ^ 2 / 2) := by
    rw [Complex.norm_exp]
    refine Real.exp_le_exp.2 ?_
    have e : -(t * ((k : ℂ) ^ 2 * z ^ 2 / 2 + k * ((r : ℂ) + n + 3 / 2) * z +
        (n77_r12_c n r : ℂ))) = -(t * z ^ 2 * ((k : ℂ) ^ 2 / 2)) -
          (((k * ((r : ℝ) + n + 3 / 2) : ℝ) : ℂ) * (t * z)) -
          (((n77_r12_c n r : ℝ) : ℂ) * t) := by push_cast; ring
    rw [e, sub_re, sub_re, Complex.re_ofReal_mul, Complex.re_ofReal_mul, neg_re]
    have h1 : -(t * z ^ 2 * ((k : ℂ) ^ 2 / 2)).re ≤ ‖t‖ * k ^ 2 * ‖z‖ ^ 2 / 2 := by
      refine (neg_le_abs _).trans ((abs_re_le_norm _).trans (le_of_eq ?_))
      rw [norm_mul, norm_mul, norm_pow, norm_div, norm_pow, Complex.norm_natCast,
        Complex.norm_two]; ring
    have h2 : 0 ≤ (k * ((r : ℝ) + n + 3 / 2)) * (t * z).re := by positivity
    have h3 : 0 ≤ (n77_r12_c n r : ℝ) * t.re := by have := ht.le; positivity
    linarith
  rw [n77_r12_F, norm_mul, Real.exp_add]
  calc _ ≤ Real.exp (‖t‖ * k ^ 2 * ‖z‖ ^ 2 / 2) * ((2 / c) ^ k * ‖qPochhammerInf q q‖ *
        Real.exp (3 * Real.sqrt ‖v‖ / t.re)) := by gcongr
    _ = _ := by ring

end MockTheta.N77
