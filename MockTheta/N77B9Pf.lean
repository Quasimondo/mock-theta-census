module

public import MockTheta.Z10Thm241a
import Mathlib.Tactic

/-!
# v231 Observation M96 (b): the block function `f₀` at `m = 1` to second order

At `m = 1`, `ζ = 1`, `r = 0`, with `q = e^{−t}`, `X = tx` and `y = −e^{−X}` (`Re X > 0`):

`f₀(x) = P(t)·e^{U(X)/t}·𝔞(X)·e^{E(t, y)}`,  `E(t, y) = Σ_{n≥1} yⁿ r(nt)/n`

(`n77_b9_f_eq`), with `r(u) = 1/(1 − e^{−u}) − 1/u − ½` (`V189.rr`), `𝔞 = z8_a 1 1 0` and a factor
`P(t)` that does not depend on `x` (`n77_b9_P`: `(−q; q)_∞·e^{log 2/2 − π²/(12t)}`). The proof
writes `1/(−q^{x+1}; q)_∞` as `exp Σ_m lqT` (Lemma P185 (a) of v189) and splits
`1/(e^u − 1) = r(u) + 1/u − ½`. Since `|r(u) − u/12| ≤ u³/100` for `u > 0` (`n77_b9_rr_sub`, from
the partial fractions of `r`), `|E(t, y) − (t/12)·y/(1 − y)| ≤ C_c t³` for `|y| ≤ c < 1`
(`n77_b9_E_bound`).
-/

@[expose] public section

open Complex Finset Filter Topology
open scoped Real

noncomputable section

namespace MockTheta.N77

open MockTheta.V189 MockTheta.Z8 QSeries.Analytic

/-! ### `r(u) = u/12 + O(u³)` -/

/-- `|r(u) − u/12| ≤ u³/100` for real `u > 0`. -/
lemma n77_b9_rr_sub {u : ℝ} (hu : 0 < u) : ‖rr (u : ℂ) - u / 12‖ ≤ u ^ 3 / 100 := by
  have h1 := hasSum_rr (y := (u : ℂ)) (by simpa using hu)
  have h2 : HasSum (fun n : ℕ ↦ (((2 * u * (1 / cn n) : ℝ)) : ℂ)) ((u / 12 : ℝ) : ℂ) := by
    have := (hasSum_inv_cn.mul_left (2 * u))
    have e : 2 * u * (1 / 24) = u / 12 := by ring
    rw [e] at this
    exact Complex.hasSum_ofReal.2 this
  have h3 := h1.sub h2
  have hb : ∀ n : ℕ, ‖2 * (u : ℂ) / ((u : ℂ) ^ 2 + (cn n : ℂ)) - ((2 * u * (1 / cn n) : ℝ) : ℂ)‖ ≤
      u ^ 3 / (2 * π ^ 2) * (1 / cn n) := fun n ↦ by
    have hc := cn_pos n
    have hc0 : 4 * π ^ 2 ≤ cn n := by
      unfold cn; have : (1 : ℝ) ≤ ((n : ℝ) + 1) ^ 2 := by
        have : (0 : ℝ) ≤ n := Nat.cast_nonneg n
        nlinarith
      nlinarith [Real.pi_pos]
    have e : 2 * (u : ℂ) / ((u : ℂ) ^ 2 + (cn n : ℂ)) - ((2 * u * (1 / cn n) : ℝ) : ℂ) =
        ((-(2 * u ^ 3 / ((u ^ 2 + cn n) * cn n)) : ℝ) : ℂ) := by
      have h0 : (u : ℂ) ^ 2 + (cn n : ℂ) ≠ 0 := by exact_mod_cast (by positivity : u ^ 2 + cn n ≠ 0)
      have h0' : (cn n : ℂ) ≠ 0 := by exact_mod_cast hc.ne'
      push_cast
      field_simp
      ring
    rw [e, Complex.norm_real, Real.norm_eq_abs, abs_neg, abs_of_nonneg (by positivity)]
    rw [div_le_iff₀ (by positivity)]
    have hpi : 0 < π ^ 2 := by positivity
    have : u ^ 3 / (2 * π ^ 2) * (1 / cn n) * ((u ^ 2 + cn n) * cn n) =
        u ^ 3 * (u ^ 2 + cn n) / (2 * π ^ 2) := by field_simp
    rw [this, le_div_iff₀ (by positivity)]
    have : 0 ≤ u ^ 3 := by positivity
    nlinarith
  have h4 := h3.norm_le_of_bounded (hasSum_inv_cn.mul_left (u ^ 3 / (2 * π ^ 2))) hb
  have e12 : ((u / 12 : ℝ) : ℂ) = (u : ℂ) / 12 := by push_cast; ring
  rw [e12] at h4
  refine h4.trans ?_
  have hpi : 9 < π ^ 2 := by nlinarith [Real.pi_gt_three]
  rw [show u ^ 3 / (2 * π ^ 2) * (1 / 24) = u ^ 3 / (48 * π ^ 2) by field_simp; ring]
  rw [div_le_div_iff₀ (by positivity) (by norm_num)]
  have : 0 ≤ u ^ 3 := by positivity
  nlinarith

/-! ### The series `E(t, y)` -/

/-- `E(t, y) = Σ_{n≥1} yⁿ r(nt)/n`. -/
def n77_b9_E (t : ℝ) (y : ℂ) : ℂ :=
  ∑' n : ℕ, y ^ (n + 1) * rr ((((n : ℝ) + 1) * t : ℝ) : ℂ) / ((n : ℂ) + 1)

/-- The constant `Σ_{n≥0} (n + 1)²c^{n+1}`. -/
def n77_b9_Kc (c : ℝ) : ℝ := ∑' n : ℕ, ((n : ℝ) + 1) ^ 2 * c ^ (n + 1)

lemma n77_b9_summable_Kc {c : ℝ} (hc0 : 0 ≤ c) (hc : c < 1) :
    Summable fun n : ℕ ↦ ((n : ℝ) + 1) ^ 2 * c ^ (n + 1) := by
  have h := summable_pow_mul_geometric_of_norm_lt_one 2
    (r := c) (by rw [Real.norm_of_nonneg hc0]; exact hc)
  have h' := (summable_nat_add_iff 1).2 h
  simpa using h'

/-- The terms of `E` minus those of `(t/12)·y/(1 − y)`. -/
lemma n77_b9_E_term {t : ℝ} (ht : 0 < t) {y : ℂ} {c : ℝ} (hy : ‖y‖ ≤ c) (n : ℕ) :
    ‖y ^ (n + 1) * rr ((((n : ℝ) + 1) * t : ℝ) : ℂ) / ((n : ℂ) + 1) - t / 12 * y ^ (n + 1)‖ ≤
      ((n : ℝ) + 1) ^ 2 * c ^ (n + 1) * (t ^ 3 / 100) := by
  have hn : (0 : ℝ) < (n : ℝ) + 1 := by positivity
  have hn0 : ((n : ℂ) + 1) ≠ 0 := by exact_mod_cast hn.ne'
  have e : y ^ (n + 1) * rr ((((n : ℝ) + 1) * t : ℝ) : ℂ) / ((n : ℂ) + 1) - t / 12 * y ^ (n + 1) =
      y ^ (n + 1) / ((n : ℂ) + 1) * (rr ((((n : ℝ) + 1) * t : ℝ) : ℂ) -
        ((((n : ℝ) + 1) * t : ℝ) : ℂ) / 12) := by
    push_cast; field_simp
  rw [e, norm_mul, norm_div, norm_pow]
  have h1 := n77_b9_rr_sub (u := ((n : ℝ) + 1) * t) (by positivity)
  have h2 : ‖((n : ℂ) + 1)‖ = (n : ℝ) + 1 := by
    rw [show ((n : ℂ) + 1) = (((n : ℝ) + 1 : ℝ) : ℂ) by push_cast; rfl, Complex.norm_real,
      Real.norm_of_nonneg hn.le]
  rw [h2]
  have hyc : ‖y‖ ^ (n + 1) ≤ c ^ (n + 1) := pow_le_pow_left₀ (norm_nonneg _) hy _
  have hc0 : 0 ≤ c := (norm_nonneg y).trans hy
  calc ‖y‖ ^ (n + 1) / ((n : ℝ) + 1) * ‖rr ((((n : ℝ) + 1) * t : ℝ) : ℂ) -
        ((((n : ℝ) + 1) * t : ℝ) : ℂ) / 12‖ ≤
        c ^ (n + 1) / ((n : ℝ) + 1) * ((((n : ℝ) + 1) * t) ^ 3 / 100) := by
        gcongr
    _ = _ := by field_simp

/-- **`E(t, y) = (t/12)·y/(1 − y) + O(t³)`** for `|y| ≤ c < 1`. -/
theorem n77_b9_E_bound {t : ℝ} (ht : 0 < t) {y : ℂ} {c : ℝ} (hc : c < 1) (hy : ‖y‖ ≤ c) :
    HasSum (fun n : ℕ ↦ y ^ (n + 1) * rr ((((n : ℝ) + 1) * t : ℝ) : ℂ) / ((n : ℂ) + 1))
      (n77_b9_E t y) ∧
    ‖n77_b9_E t y - t / 12 * (y / (1 - y))‖ ≤ n77_b9_Kc c * (t ^ 3 / 100) := by
  have hc0 : 0 ≤ c := (norm_nonneg y).trans hy
  have hy1 : ‖y‖ < 1 := hy.trans_lt hc
  have hK := n77_b9_summable_Kc hc0 hc
  have hd : Summable fun n : ℕ ↦ y ^ (n + 1) * rr ((((n : ℝ) + 1) * t : ℝ) : ℂ) / ((n : ℂ) + 1) -
      t / 12 * y ^ (n + 1) :=
    Summable.of_norm_bounded (hK.mul_right (t ^ 3 / 100)) (n77_b9_E_term ht hy)
  have hg : HasSum (fun n : ℕ ↦ t / 12 * y ^ (n + 1)) (t / 12 * (y / (1 - y))) := by
    have h := (hasSum_geometric_of_norm_lt_one hy1).mul_left y
    have e : y * (1 - y)⁻¹ = y / (1 - y) := by rw [div_eq_mul_inv]
    rw [e] at h
    refine (h.mul_left (t / 12 : ℂ)).congr_fun fun n ↦ ?_
    ring
  have hs := hd.hasSum.add hg
  simp only [sub_add_cancel] at hs
  have hE : n77_b9_E t y = _ := hs.tsum_eq
  refine ⟨hs.summable.hasSum, ?_⟩
  rw [hE, add_sub_cancel_right]
  refine (norm_tsum_le_tsum_norm (hd.norm)).trans ?_
  rw [n77_b9_Kc, ← tsum_mul_right]
  exact hd.norm.tsum_le_tsum (n77_b9_E_term ht hy) (hK.mul_right _)

/-! ### `log 1/(y e^{−t}; e^{−t})_∞ = Li₂(y)/t + ½log(1 − y) + E(t, y)` -/

lemma n77_b9_lqT_eq {t : ℝ} (ht : 0 < t) (y : ℂ) (m : ℕ) :
    lqT (y * cexp (-(t : ℂ))) (cexp (-(t : ℂ))) m =
      y ^ (m + 1) * rr ((((m : ℝ) + 1) * t : ℝ) : ℂ) / ((m : ℂ) + 1) +
        y ^ (m + 1) / ((m : ℂ) + 1) ^ 2 / t - (y ^ (m + 1) / ((m : ℂ) + 1)) / 2 := by
  have hn : (0 : ℝ) < (m : ℝ) + 1 := by positivity
  have hn0 : ((m : ℂ) + 1) ≠ 0 := by exact_mod_cast hn.ne'
  have ht0 : (t : ℂ) ≠ 0 := by exact_mod_cast ht.ne'
  set u : ℂ := ((((m : ℝ) + 1) * t : ℝ) : ℂ) with hu
  have hu0 : u ≠ 0 := by rw [hu]; exact_mod_cast (by positivity : ((m : ℝ) + 1) * t ≠ 0)
  have hpow : cexp (-(t : ℂ)) ^ (m + 1) = cexp (-u) := by
    rw [← Complex.exp_nat_mul, hu]; congr 1; push_cast; ring
  have hE1 : 1 - cexp (-u) ≠ 0 := by
    have := one_sub_exp_ne (y := u) (by rw [hu]; simp; positivity)
    exact this
  have hexp : cexp u * cexp (-u) = 1 := by rw [← Complex.exp_add, add_neg_cancel, Complex.exp_zero]
  have hEu : cexp u - 1 ≠ 0 := by
    intro h
    apply hE1
    have : cexp u = 1 := by linear_combination h
    rw [this, one_mul] at hexp
    rw [hexp]; ring
  rw [lqT, mul_pow, hpow, rr]
  have hmu : ((m : ℂ) + 1) * t = u := by rw [hu]; push_cast; ring
  rw [← hmu] at hE1 hexp ⊢
  field_simp
  ring

/-- `Σ_m lqT(ye^{−t}, e^{−t}) = Li₂(y)/t + ½log(1 − y) + E(t, y)` for `|y| < 1`. -/
theorem n77_b9_tsum_lqT {t : ℝ} (ht : 0 < t) {y : ℂ} {c : ℝ} (hc : c < 1) (hy : ‖y‖ ≤ c) :
    ∑' m, lqT (y * cexp (-(t : ℂ))) (cexp (-(t : ℂ))) m =
      n77_b9_E t y + V210.Li2 y / t + Complex.log (1 - y) / 2 := by
  have hy1 : ‖y‖ < 1 := hy.trans_lt hc
  have h1 := (n77_b9_E_bound ht hc hy).1
  have h2 : HasSum (fun m : ℕ ↦ y ^ (m + 1) / ((m : ℂ) + 1) ^ 2 / t) (V210.Li2 y / t) := by
    have hs : Summable fun m : ℕ ↦ y ^ (m + 1) / ((m : ℂ) + 1) ^ 2 := by
      refine Summable.of_norm_bounded
        ((summable_geometric_of_lt_one (norm_nonneg y) hy1).mul_left ‖y‖) fun m ↦ ?_
      rw [norm_div, norm_pow, norm_pow, pow_succ']
      have : (1 : ℝ) ≤ ‖((m : ℂ) + 1)‖ ^ 2 := by
        have e : ‖((m : ℂ) + 1)‖ = (m : ℝ) + 1 := by
          rw [show ((m : ℂ) + 1) = (((m : ℝ) + 1 : ℝ) : ℂ) by push_cast; rfl, Complex.norm_real,
            Real.norm_of_nonneg (by positivity)]
        rw [e]; have : (0 : ℝ) ≤ m := Nat.cast_nonneg m; nlinarith
      rw [div_le_iff₀ (by linarith)]
      have : 0 ≤ ‖y‖ * ‖y‖ ^ m := by positivity
      nlinarith
    have := hs.hasSum.div_const (t : ℂ)
    rwa [← V210.Li2] at this
  have h3 : HasSum (fun m : ℕ ↦ (y ^ (m + 1) / ((m : ℂ) + 1)) / 2)
      (-Complex.log (1 - y) / 2) := by
    have := (Complex.hasSum_taylorSeries_neg_log' hy1).div_const 2
    exact this
  have h := (h1.add h2).sub h3
  have hl : HasSum (fun m ↦ lqT (y * cexp (-(t : ℂ))) (cexp (-(t : ℂ))) m)
      (n77_b9_E t y + V210.Li2 y / t - -Complex.log (1 - y) / 2) := by
    convert h using 1; funext m; exact n77_b9_lqT_eq ht y m
  rw [hl.tsum_eq]
  ring

/-! ### The formula for `f₀` -/

/-- `P(t) = (−q; q)_∞·e^{log 2/2 − π²/(12t)}`, `q = e^{−t}`. -/
def n77_b9_P (t : ℝ) : ℂ :=
  qPochhammerInf (z8_u0 1 t 1) (z8_Q 1 t) * cexp (Real.log 2 / 2 - (π : ℂ) ^ 2 / (12 * t))

lemma n77_b9_B_eq (X : ℂ) :
    z8_B 1 1 0 X = -X / 2 + Complex.log (1 + cexp (-X)) / 2 - Real.log 2 / 2 := by
  have hth : z8_th 1 0 (0 + 1) = 1 := by simp [z8_th, z8_eps]
  simp only [z8_B, z8_l, Finset.sum_range_one, hth]
  have e2 : (1 : ℂ) + 1 ^ (0 + 1) * cexp (-0 / ((1 : ℕ) : ℂ)) = ((2 : ℝ) : ℂ) := by
    push_cast; simp; norm_num
  rw [e2, ← Complex.ofReal_log (by norm_num)]
  push_cast
  simp
  ring

/-- **`f₀(x) = P(t)·e^{U(X)/t}·𝔞(X)·e^{E(t, −e^{−X})}`** at `m = 1`, `X = tx`, `Re X > 0`. -/
theorem n77_b9_f_eq {t : ℝ} (ht : 0 < t) {x : ℂ} (hX : 0 < ((t : ℂ) * x).re) :
    z8_f 1 1 t 0 x = n77_b9_P t * (cexp (z8_U ((t : ℂ) * x) / t) * z8_a 1 1 0 ((t : ℂ) * x) *
      cexp (n77_b9_E t (-cexp (-((t : ℂ) * x))))) := by
  set X := (t : ℂ) * x with hXd
  set y := -cexp (-X) with hyd
  have hyn : ‖y‖ = Real.exp (-X.re) := by rw [hyd, norm_neg, Complex.norm_exp, neg_re]
  have hyc : ‖y‖ ≤ Real.exp (-X.re) := hyn.le
  have hc : Real.exp (-X.re) < 1 := by rw [Real.exp_lt_one_iff]; linarith
  have hy1 : ‖y‖ < 1 := hyc.trans_lt hc
  have hQ : ‖z8_Q 1 t‖ < 1 := z8_norm_Q one_pos ht
  have hu : z8_u 1 1 t 0 (0 + 1) x = y * cexp (-(t : ℂ)) := by
    have hth : z8_th 1 0 (0 + 1) = 1 := by simp [z8_th, z8_eps]
    rw [z8_u, hth, hyd, hXd]
    push_cast
    rw [show -(1 : ℂ) ^ (0 + 1) * cexp (-(1 * (t : ℂ))) * cexp (-(1 * t * x)) =
      -(cexp (-(t * x)) * cexp (-t)) by simp; ring]
    ring
  have hQe : z8_Q 1 t = cexp (-(t : ℂ)) := by simp [z8_Q]
  have hyq : ‖y * cexp (-(t : ℂ))‖ < 1 := by
    rw [norm_mul, Complex.norm_exp]
    have : Real.exp (-(t : ℂ)).re ≤ 1 := by simp; linarith
    calc ‖y‖ * Real.exp (-(t : ℂ)).re ≤ ‖y‖ * 1 := by gcongr
      _ < 1 := by linarith
  have hqx : qPochhammerInf (z8_u 1 1 t 0 (0 + 1) x) (z8_Q 1 t) =
      cexp (-∑' m, lqT (y * cexp (-(t : ℂ))) (cexp (-(t : ℂ))) m) := by
    rw [hu]
    refine (hasProd_qPochhammerInf _ hQ).unique ?_
    rw [hQe]
    exact (lemmaP185_a hyq (by rw [← hQe]; exact hQ)).1
  rw [n77_b9_tsum_lqT ht hc hyc] at hqx
  have hLi : Li2c y = V210.Li2 y := by
    refine Li2c_eq_Li2 hy1.le ?_
    intro h; rw [h, norm_one] at hy1; exact lt_irrefl _ hy1
  have hlog : Complex.log (1 - y) = Complex.log (1 + cexp (-X)) := by rw [hyd]; ring_nf
  have ht0 : (t : ℂ) ≠ 0 := by exact_mod_cast ht.ne'
  simp only [z8_f, Finset.prod_range_one, z8_a, n77_b9_B_eq, n77_b9_P, z8_U]
  rw [hqx, ← hyd, hLi, ← hlog]
  have hx : x = X / t := by rw [hXd]; field_simp
  simp only [Nat.cast_one, one_mul, add_zero, one_pow, mul_one, Nat.cast_zero]
  have hq1 : z8_u0 1 t (0 + 1) = z8_u0 1 t 1 := rfl
  rw [hq1]
  rw [div_eq_mul_inv (qPochhammerInf _ _), ← Complex.exp_neg, neg_neg, ← Complex.exp_add,
    ← Complex.exp_add,
    mul_assoc (qPochhammerInf _ _), ← Complex.exp_add, mul_left_comm, ← Complex.exp_add]
  congr 2
  rw [hx]; field_simp; ring

end MockTheta.N77
