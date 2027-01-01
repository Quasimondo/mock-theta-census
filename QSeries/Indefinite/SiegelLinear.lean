module

public import QSeries.Indefinite.GaussPoisson
public import Mathlib.Analysis.Calculus.SmoothSeries
import Mathlib.Tactic

/-!
# The Siegel theta function with a linear factor: weight-`(3/2, 1/2)` law under `τ ↦ −1/τ`

For `Q(r) = (P r₁² − P′ r₂²)/2`, `c` with `Q(c) = −1` and `w` with `B(w, c) = 0`, the theta
function `Σ_{r∈a+ℤ²} B(r, w)·q^{Q(r)} e^{−πvB(r,c)²} e(B(r,b))` satisfies (`siegel_S_lin`)

  `Σ_{r∈a+ℤ²} B(r,w)·θ_{−1/τ}(r) = −τ·|τ|/√(PP′)·e(B(a,b))·Σ_{r∈A⁻¹ℤ²−b} B(r,w)·θ_τ(r)`.

It is obtained by differentiating `siegel_S` with respect to the characteristic `b` in the
direction `w` (`hasDerivAt_tsum_of_isPreconnected` on both sides): on the left the derivative
brings down `2πi·B(r, w)`, on the right `−2πi(τB(r, w) + B(w, a))`, because `B(w, c) = 0` makes the
majorant `e^{−πvB(r,c)²}` invariant under the shift `r ↦ r − sw`.

The bounds use `summable_explin_gauss`: `Σ_{m∈ℤ²} e^{γ(|x₁|+|x₂|) − πδ(x₁²+x₂²)} < ∞` for
`x = (s₁m₁ + o₁, s₂m₂ + o₂)`, `s₁, s₂ ≠ 0`, `δ > 0`.
-/

@[expose] public section

noncomputable section

open Complex Real

namespace QSeries.Indefinite

lemma mul_abs_le_sq (γ x : ℝ) {k : ℝ} (hk : 0 < k) : γ * |x| ≤ k / 2 * x ^ 2 + γ ^ 2 / (2 * k) := by
  have h := sq_nonneg (k * |x| - γ)
  have hx : |x| ^ 2 = x ^ 2 := sq_abs x
  rw [sub_sq, mul_pow, hx] at h
  rw [div_mul_eq_mul_div, div_add_div _ _ two_ne_zero (by positivity), le_div_iff₀ (by positivity)]
  nlinarith

lemma summable_explin_gauss {δ : ℝ} (hδ : 0 < δ) (γ : ℝ) {s₁ s₂ : ℝ} (h₁ : s₁ ≠ 0)
    (h₂ : s₂ ≠ 0) (o₁ o₂ : ℝ) :
    Summable fun m : ℤ × ℤ ↦ rexp (γ * (|s₁ * m.1 + o₁| + |s₂ * m.2 + o₂|) -
      π * δ * ((s₁ * m.1 + o₁) ^ 2 + (s₂ * m.2 + o₂) ^ 2)) := by
  have hk : 0 < π * δ := mul_pos pi_pos hδ
  refine Summable.of_nonneg_of_le (fun _ ↦ (exp_pos _).le) (fun m ↦ ?_)
    ((summable_gauss2 (half_pos hδ) h₁ h₂ o₁ o₂).mul_left (rexp (γ ^ 2 / (π * δ))))
  rw [← Real.exp_add]
  apply Real.exp_le_exp.2
  have e1 := mul_abs_le_sq γ (s₁ * m.1 + o₁) hk
  have e2 := mul_abs_le_sq γ (s₂ * m.2 + o₂) hk
  have : γ ^ 2 / (2 * (π * δ)) + γ ^ 2 / (2 * (π * δ)) = γ ^ 2 / (π * δ) := by
    field_simp; ring
  nlinarith

lemma abs_Bf_le (P P' : ℝ) (r w : ℝ × ℝ) :
    |Bf P P' r w| ≤ (|P| * |w.1| + |P'| * |w.2|) * (|r.1| + |r.2|) := by
  simp only [Bf]
  refine (abs_sub _ _).trans ?_
  simp only [abs_mul]
  nlinarith [abs_nonneg P, abs_nonneg P', abs_nonneg r.1, abs_nonneg r.2, abs_nonneg w.1,
    abs_nonneg w.2, mul_nonneg (abs_nonneg P) (abs_nonneg w.1),
    mul_nonneg (abs_nonneg P') (abs_nonneg w.2)]

lemma Bf_comm (P P' : ℝ) (r s : ℝ × ℝ) : Bf P P' r s = Bf P P' s r := by
  simp only [Bf]; ring

lemma le_exp_self (x : ℝ) : x ≤ rexp x := by linarith [Real.add_one_le_exp x]

lemma hasDerivAt_cexp_quad (A0 A1 A2 : ℂ) (s : ℝ) :
    HasDerivAt (fun s : ℝ ↦ cexp (A0 + A1 * s + A2 * s ^ 2))
      (cexp (A0 + A1 * s + A2 * s ^ 2) * (A1 + 2 * A2 * s)) s := by
  have h : HasDerivAt (fun z : ℂ ↦ A0 + A1 * z + A2 * z ^ 2) (A1 + 2 * A2 * s) (s : ℂ) := by
    have := (((hasDerivAt_id (s : ℂ)).const_mul A1).const_add A0).add
      ((hasDerivAt_pow 2 (s : ℂ)).const_mul A2)
    convert this using 1
    · funext z; simp
    · simp; ring
  exact (h.cexp).comp_ofReal

section Lin

variable (P P' : ℝ)

/-- The derivative of the Siegel term in its characteristic `b`, in the direction `w`. -/
lemma hasDerivAt_thT_char (τ : ℂ) (c b w r : ℝ × ℝ) (s : ℝ) :
    HasDerivAt (fun s : ℝ ↦ thT P P' τ c (b.1 + s * w.1, b.2 + s * w.2) r)
      (2 * π * I * Bf P P' r w * thT P P' τ c (b.1 + s * w.1, b.2 + s * w.2) r) s := by
  have e : ∀ s : ℝ, thT P P' τ c (b.1 + s * w.1, b.2 + s * w.2) r =
      cexp ((2 * π * I * τ * Qf P P' r - π * τ.im * (Bf P P' r c) ^ 2 + 2 * π * I * Bf P P' r b)
        + (2 * π * I * Bf P P' r w) * s + 0 * s ^ 2) := fun s ↦ by
    simp only [thT, Bf]; congr 1; push_cast; ring
  simp_rw [e]
  convert hasDerivAt_cexp_quad _ _ _ s using 1
  ring

/-- The derivative of the Siegel term along the shift `r ↦ r − sw` of its argument, for
`B(w, c) = 0`. -/
lemma hasDerivAt_thT_shift (τ : ℂ) (c a r w : ℝ × ℝ) (hw : Bf P P' w c = 0) (s : ℝ) :
    HasDerivAt (fun s : ℝ ↦ thT P P' τ c a (r.1 - s * w.1, r.2 - s * w.2))
      (-(2 * π * I) * (τ * Bf P P' (r.1 - s * w.1, r.2 - s * w.2) w + Bf P P' w a) *
        thT P P' τ c a (r.1 - s * w.1, r.2 - s * w.2)) s := by
  have hw' : P * w.1 * c.1 - P' * w.2 * c.2 = 0 := hw
  have e : ∀ s : ℝ, thT P P' τ c a (r.1 - s * w.1, r.2 - s * w.2) =
      cexp ((2 * π * I * τ * Qf P P' r - π * τ.im * (Bf P P' r c) ^ 2 + 2 * π * I * Bf P P' r a)
        + (-(2 * π * I) * (τ * Bf P P' r w + Bf P P' w a)) * s
        + (2 * π * I * τ * Qf P P' w) * s ^ 2) := fun s ↦ by
    simp only [thT, Bf, Qf]
    congr 1
    have hw'' : (P : ℂ) * w.1 * c.1 - P' * w.2 * c.2 = 0 := by exact_mod_cast hw'
    push_cast
    linear_combination (π * τ.im * s * (2 * (P * r.1 * c.1 - P' * r.2 * c.2) -
      s * (P * w.1 * c.1 - P' * w.2 * c.2)) : ℂ) * hw''
  simp_rw [e]
  convert hasDerivAt_cexp_quad _ _ _ s using 1
  simp only [Bf, Qf]
  push_cast
  ring

variable {P P'}

/-- The `δ` of `thT_bound` for `K = c₁² + c₂²`. -/
def dlt (P P' : ℝ) (τ : ℂ) (c : ℝ × ℝ) : ℝ :=
  τ.im * (P * P') / (P + (P ^ 2 + P' ^ 2) * (c.1 ^ 2 + c.2 ^ 2))

lemma dlt_pos (hP : 0 < P) (hP' : 0 < P') (τ : ℂ) (hτ : 0 < τ.im) (c : ℝ × ℝ) :
    0 < dlt P P' τ c := by
  unfold dlt; positivity

/-- The bound for `B(r, w)·θ(r)`, for `c₁² + c₂² ≤ K` and `|P||w₁| + |P′||w₂| ≤ W`. -/
lemma norm_Bf_thT_le_of (hP : 0 < P) (hP' : 0 < P') (τ : ℂ) (hτ : 0 < τ.im) (c : ℝ × ℝ)
    (hc : P * c.1 ^ 2 - P' * c.2 ^ 2 = -2) {K W : ℝ} (hK : c.1 ^ 2 + c.2 ^ 2 ≤ K) (b w r : ℝ × ℝ)
    (hW : |P| * |w.1| + |P'| * |w.2| ≤ W) :
    ‖(Bf P P' r w : ℂ) * thT P P' τ c b r‖ ≤ W * rexp (1 * (|r.1| + |r.2|) -
      π * (τ.im * (P * P') / (P + (P ^ 2 + P' ^ 2) * K)) * (r.1 ^ 2 + r.2 ^ 2)) := by
  rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
  have h1 := thT_bound τ hτ hP hP' c b r hc hK
  have h2 := abs_Bf_le P P' r w
  have h3 : |r.1| + |r.2| ≤ rexp (|r.1| + |r.2|) := le_exp_self _
  have e : rexp (1 * (|r.1| + |r.2|) - π * (τ.im * (P * P') / (P + (P ^ 2 + P' ^ 2) * K)) *
      (r.1 ^ 2 + r.2 ^ 2)) = rexp (|r.1| + |r.2|) *
        rexp (-π * (τ.im * (P * P') / (P + (P ^ 2 + P' ^ 2) * K)) * (r.1 ^ 2 + r.2 ^ 2)) := by
    rw [← Real.exp_add]; congr 1; ring
  rw [e]
  have hC : 0 ≤ |P| * |w.1| + |P'| * |w.2| := by positivity
  calc |Bf P P' r w| * ‖thT P P' τ c b r‖
      ≤ ((|P| * |w.1| + |P'| * |w.2|) * (|r.1| + |r.2|)) *
        rexp (-π * (τ.im * (P * P') / (P + (P ^ 2 + P' ^ 2) * K)) * (r.1 ^ 2 + r.2 ^ 2)) :=
          mul_le_mul h2 h1 (norm_nonneg _) (by positivity)
    _ ≤ (W * rexp (|r.1| + |r.2|)) *
        rexp (-π * (τ.im * (P * P') / (P + (P ^ 2 + P' ^ 2) * K)) * (r.1 ^ 2 + r.2 ^ 2)) := by
      refine mul_le_mul_of_nonneg_right ?_ (exp_pos _).le
      exact mul_le_mul hW h3 (by positivity) (hC.trans hW)
    _ = _ := by ring

/-- The bound for `B(r, w)·θ(r)`. -/
lemma norm_Bf_thT_le (hP : 0 < P) (hP' : 0 < P') (τ : ℂ) (hτ : 0 < τ.im) (c : ℝ × ℝ)
    (hc : P * c.1 ^ 2 - P' * c.2 ^ 2 = -2) (b w r : ℝ × ℝ) :
    ‖(Bf P P' r w : ℂ) * thT P P' τ c b r‖ ≤ (|P| * |w.1| + |P'| * |w.2|) *
      rexp (1 * (|r.1| + |r.2|) - π * dlt P P' τ c * (r.1 ^ 2 + r.2 ^ 2)) := by
  rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
  have h1 := thT_bound τ hτ hP hP' c b r hc le_rfl
  have h2 := abs_Bf_le P P' r w
  have h3 : |r.1| + |r.2| ≤ rexp (|r.1| + |r.2|) := le_exp_self _
  have e : rexp (1 * (|r.1| + |r.2|) - π * dlt P P' τ c * (r.1 ^ 2 + r.2 ^ 2)) =
      rexp (|r.1| + |r.2|) * rexp (-π * dlt P P' τ c * (r.1 ^ 2 + r.2 ^ 2)) := by
    rw [← Real.exp_add]; congr 1; ring
  rw [e]
  unfold dlt
  have hC : 0 ≤ |P| * |w.1| + |P'| * |w.2| := by positivity
  calc |Bf P P' r w| * ‖thT P P' τ c b r‖
      ≤ ((|P| * |w.1| + |P'| * |w.2|) * (|r.1| + |r.2|)) *
        rexp (-π * (τ.im * (P * P') / (P + (P ^ 2 + P' ^ 2) * (c.1 ^ 2 + c.2 ^ 2))) *
          (r.1 ^ 2 + r.2 ^ 2)) := mul_le_mul h2 h1 (norm_nonneg _) (by positivity)
    _ ≤ _ := by
      rw [mul_assoc, mul_assoc]
      refine mul_le_mul_of_nonneg_left ?_ hC
      exact mul_le_mul_of_nonneg_right h3 (exp_pos _).le

lemma norm_coef_le (τ : ℂ) (a w r x : ℝ × ℝ) (hx1 : |x.1| ≤ |r.1| + |w.1|)
    (hx2 : |x.2| ≤ |r.2| + |w.2|) :
    ‖-(2 * π * I) * (τ * Bf P P' x w + Bf P P' w a)‖ ≤
      2 * π * (‖τ‖ * (|P| * |w.1| + |P'| * |w.2|) * (1 + |w.1| + |w.2|) + |Bf P P' w a|) *
        (1 + (|r.1| + |r.2|)) := by
  have hn : ‖-(2 * π * I) * (τ * Bf P P' x w + Bf P P' w a)‖ ≤
      2 * π * (‖τ‖ * |Bf P P' x w| + |Bf P P' w a|) := by
    rw [norm_mul, norm_neg, norm_mul, norm_mul, Complex.norm_ofNat, Complex.norm_real,
      Complex.norm_I, Real.norm_eq_abs, abs_of_pos pi_pos, mul_one]
    refine mul_le_mul_of_nonneg_left ((norm_add_le _ _).trans ?_) (by positivity)
    rw [norm_mul, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs]
  suffices hin : ‖τ‖ * |Bf P P' x w| + |Bf P P' w a| ≤
      (‖τ‖ * (|P| * |w.1| + |P'| * |w.2|) * (1 + |w.1| + |w.2|) + |Bf P P' w a|) *
        (1 + (|r.1| + |r.2|)) by
    refine hn.trans ?_
    rw [mul_assoc (2 * π)]
    exact mul_le_mul_of_nonneg_left hin (by positivity)
  set C := |P| * |w.1| + |P'| * |w.2|
  set W := 1 + |w.1| + |w.2|
  set R := |r.1| + |r.2|
  have hC : 0 ≤ C := by positivity
  have hR : 0 ≤ R := by positivity
  have hW : 0 ≤ W := by positivity
  have hxW : |x.1| + |x.2| ≤ W * (1 + R) := by
    simp only [W, R]; nlinarith [abs_nonneg w.1, abs_nonneg w.2, abs_nonneg r.1, abs_nonneg r.2]
  have h4 : |Bf P P' x w| ≤ C * W * (1 + R) := by
    refine (abs_Bf_le P P' x w).trans ?_
    rw [mul_assoc]; exact mul_le_mul_of_nonneg_left hxW hC
  have h5 := mul_le_mul_of_nonneg_left h4 (norm_nonneg τ)
  have h6 : |Bf P P' w a| ≤ |Bf P P' w a| * (1 + R) := by
    nlinarith [abs_nonneg (Bf P P' w a)]
  calc ‖τ‖ * |Bf P P' x w| + |Bf P P' w a| ≤ ‖τ‖ * (C * W * (1 + R)) + |Bf P P' w a| * (1 + R) :=
        add_le_add h5 h6
    _ = (‖τ‖ * C * W + |Bf P P' w a|) * (1 + R) := by ring

/-- The bound for the derivative on the shifted side, for `|s| ≤ 1`. -/
lemma norm_shift_le (hP : 0 < P) (hP' : 0 < P') (τ : ℂ) (hτ : 0 < τ.im) (c : ℝ × ℝ)
    (hc : P * c.1 ^ 2 - P' * c.2 ^ 2 = -2) (a w r : ℝ × ℝ) {s : ℝ} (hs : |s| ≤ 1) :
    ‖-(2 * π * I) * (τ * Bf P P' (r.1 - s * w.1, r.2 - s * w.2) w + Bf P P' w a) *
        thT P P' τ c a (r.1 - s * w.1, r.2 - s * w.2)‖ ≤
      2 * π * (‖τ‖ * (|P| * |w.1| + |P'| * |w.2|) * (1 + |w.1| + |w.2|) + |Bf P P' w a|) *
        rexp (π * dlt P P' τ c * (w.1 ^ 2 + w.2 ^ 2)) *
        rexp (1 * (|r.1| + |r.2|) - π * (dlt P P' τ c / 2) * (r.1 ^ 2 + r.2 ^ 2)) := by
  have hδ : 0 < dlt P P' τ c := dlt_pos hP hP' τ hτ c
  have h1 := thT_bound τ hτ hP hP' c a (r.1 - s * w.1, r.2 - s * w.2) hc le_rfl
  have hs2 : s ^ 2 ≤ 1 := by nlinarith [sq_abs s, abs_nonneg s]
  have hq1 : r.1 ^ 2 / 2 - w.1 ^ 2 ≤ (r.1 - s * w.1) ^ 2 := by
    nlinarith [sq_nonneg (r.1 - 2 * s * w.1), sq_nonneg w.1]
  have hq2 : r.2 ^ 2 / 2 - w.2 ^ 2 ≤ (r.2 - s * w.2) ^ 2 := by
    nlinarith [sq_nonneg (r.2 - 2 * s * w.2), sq_nonneg w.2]
  have hg : rexp (-π * (τ.im * (P * P') / (P + (P ^ 2 + P' ^ 2) * (c.1 ^ 2 + c.2 ^ 2))) *
      ((r.1 - s * w.1, r.2 - s * w.2).1 ^ 2 + (r.1 - s * w.1, r.2 - s * w.2).2 ^ 2)) ≤
      rexp (π * dlt P P' τ c * (w.1 ^ 2 + w.2 ^ 2)) *
        rexp (-π * (dlt P P' τ c / 2) * (r.1 ^ 2 + r.2 ^ 2)) := by
    rw [← Real.exp_add]; apply Real.exp_le_exp.2
    have := mul_pos pi_pos hδ
    simp only [dlt] at this ⊢
    nlinarith
  have hsw : ∀ y : ℝ, |s * y| ≤ |y| := fun y ↦ by
    rw [abs_mul]; nlinarith [abs_nonneg y, abs_nonneg s]
  have hx1 : |r.1 - s * w.1| ≤ |r.1| + |w.1| := (abs_sub _ _).trans (add_le_add le_rfl (hsw _))
  have hx2 : |r.2 - s * w.2| ≤ |r.2| + |w.2| := (abs_sub _ _).trans (add_le_add le_rfl (hsw _))
  have hL := norm_coef_le (P := P) (P' := P') τ a w r (r.1 - s * w.1, r.2 - s * w.2) hx1 hx2
  have hE : 1 + (|r.1| + |r.2|) ≤ rexp (|r.1| + |r.2|) := by
    linarith [Real.add_one_le_exp (|r.1| + |r.2|)]
  rw [norm_mul]
  have e : rexp (1 * (|r.1| + |r.2|) - π * (dlt P P' τ c / 2) * (r.1 ^ 2 + r.2 ^ 2)) =
      rexp (|r.1| + |r.2|) * rexp (-π * (dlt P P' τ c / 2) * (r.1 ^ 2 + r.2 ^ 2)) := by
    rw [← Real.exp_add]; congr 1; ring
  rw [e]
  set K0 := 2 * π * (‖τ‖ * (|P| * |w.1| + |P'| * |w.2|) * (1 + |w.1| + |w.2|) + |Bf P P' w a|)
  have hK : 0 ≤ K0 := by positivity
  set G1 := rexp (π * dlt P P' τ c * (w.1 ^ 2 + w.2 ^ 2))
  set G2 := rexp (-π * (dlt P P' τ c / 2) * (r.1 ^ 2 + r.2 ^ 2))
  have hG : 0 ≤ G1 * G2 := by positivity
  calc _ ≤ (K0 * (1 + (|r.1| + |r.2|))) * (G1 * G2) :=
          mul_le_mul hL (h1.trans hg) (norm_nonneg _) (by positivity)
    _ ≤ (K0 * rexp (|r.1| + |r.2|)) * (G1 * G2) :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hE hK) hG
    _ = _ := by ring

/-- **The S-law of the Siegel theta function with the linear factor `B(r, w)`**, `B(w, c) = 0`. -/
theorem siegel_S_lin (hP : 0 < P) (hP' : 0 < P') (c : ℝ × ℝ)
    (hc : P * c.1 ^ 2 - P' * c.2 ^ 2 = -2) (w : ℝ × ℝ) (hw : Bf P P' w c = 0) (a b : ℝ × ℝ)
    (τ : ℂ) (hτ : 0 < τ.im) :
    ∑' n : ℤ × ℤ, (Bf P P' (a + ((n.1 : ℝ), (n.2 : ℝ))) w : ℂ) *
        thT P P' (-1 / τ) c b (a + ((n.1 : ℝ), (n.2 : ℝ))) =
      -τ * ((‖τ‖ / √(P * P') : ℝ) : ℂ) * cexp (2 * π * I * Bf P P' a b) *
        ∑' m : ℤ × ℤ, (Bf P P' (((m.1 : ℝ) / P, -(m.2 : ℝ) / P') - b) w : ℂ) *
          thT P P' τ c a (((m.1 : ℝ) / P, -(m.2 : ℝ) / P') - b) := by
  have hτ' : 0 < (-1 / τ).im := by rw [im_neg_inv]; have := hτ; positivity
  set K : ℂ := ((‖τ‖ / √(P * P') : ℝ) : ℂ)
  set rm : ℤ × ℤ → ℝ × ℝ := fun m ↦ ((m.1 : ℝ) / P, -(m.2 : ℝ) / P') - b with hrm
  set ra : ℤ × ℤ → ℝ × ℝ := fun n ↦ a + ((n.1 : ℝ), (n.2 : ℝ)) with hra
  -- the two sides as functions of the shift `s`
  set gL : ℤ × ℤ → ℝ → ℂ := fun n s ↦ thT P P' (-1 / τ) c (b.1 + s * w.1, b.2 + s * w.2) (ra n)
  set gR : ℤ × ℤ → ℝ → ℂ := fun m s ↦
    thT P P' τ c a ((rm m).1 - s * w.1, (rm m).2 - s * w.2)
  set eA : ℝ → ℂ := fun s ↦ cexp (2 * π * I * Bf P P' a (b.1 + s * w.1, b.2 + s * w.2))
  have key : (fun s ↦ ∑' n, gL n s) = fun s ↦ K * eA s * ∑' m, gR m s := by
    funext s
    have := siegel_S P P' hP hP' c hc a (b.1 + s * w.1, b.2 + s * w.2) τ hτ
    refine this.trans ?_
    congr 1
    refine tsum_congr fun m ↦ ?_
    simp only [gR, hrm]
    congr 1
    ext <;> simp <;> ring
  -- left derivative
  set δL := dlt P P' (-1 / τ) c
  have hδL : 0 < δL := dlt_pos hP hP' _ hτ' c
  set uL : ℤ × ℤ → ℝ := fun n ↦ 2 * π * ((|P| * |w.1| + |P'| * |w.2|) *
    rexp (1 * (|1 * (n.1 : ℝ) + a.1| + |1 * (n.2 : ℝ) + a.2|) -
      π * δL * ((1 * (n.1 : ℝ) + a.1) ^ 2 + (1 * (n.2 : ℝ) + a.2) ^ 2)))
  have huL : Summable uL :=
    ((summable_explin_gauss hδL 1 one_ne_zero one_ne_zero a.1 a.2).mul_left _).mul_left _
  have hbL : ∀ n (s : ℝ), ‖2 * π * I * Bf P P' (ra n) w * gL n s‖ ≤ uL n := by
    intro n s
    have := norm_Bf_thT_le hP hP' (-1 / τ) hτ' c hc (b.1 + s * w.1, b.2 + s * w.2) w (ra n)
    rw [show 2 * π * I * Bf P P' (ra n) w * gL n s =
      (2 * π * I) * ((Bf P P' (ra n) w : ℂ) * gL n s) by ring, norm_mul]
    simp only [uL, norm_mul, Complex.norm_ofNat, Complex.norm_real, Complex.norm_I,
      Real.norm_eq_abs, abs_of_pos pi_pos, mul_one]
    have h0 : (ra n).1 = 1 * (n.1 : ℝ) + a.1 := by simp [hra]; ring
    have h0' : (ra n).2 = 1 * (n.2 : ℝ) + a.2 := by simp [hra]; ring
    rw [h0, h0'] at this
    simp only [gL]
    rw [h0, h0'] at *
    have := mul_le_mul_of_nonneg_left this (by positivity : (0 : ℝ) ≤ 2 * π)
    simpa [Complex.norm_real] using this
  have hsL : Summable fun n ↦ gL n 0 := by
    refine Summable.of_norm_bounded ((summable_gauss2 hδL one_ne_zero one_ne_zero a.1 a.2))
      fun n ↦ ?_
    refine (thT_bound _ hτ' hP hP' c _ _ hc le_rfl).trans_eq ?_
    simp only [hra, δL, dlt, Prod.fst_add, Prod.snd_add]; ring_nf
  have hdL := hasDerivAt_tsum_of_isPreconnected (g := gL)
    (g' := fun n s ↦ 2 * π * I * Bf P P' (ra n) w * gL n s) huL isOpen_univ
    isPreconnected_univ (fun n s _ ↦ hasDerivAt_thT_char P P' _ c b w (ra n) s)
    (fun n s _ ↦ hbL n s) (Set.mem_univ 0) hsL (Set.mem_univ (0 : ℝ))
  -- right derivative
  set δR := dlt P P' τ c
  have hδR : 0 < δR := dlt_pos hP hP' _ hτ c
  set CR := 2 * π * (‖τ‖ * (|P| * |w.1| + |P'| * |w.2|) * (1 + |w.1| + |w.2|) +
    |Bf P P' w a|) * rexp (π * δR * (w.1 ^ 2 + w.2 ^ 2))
  have hPi : (1 / P) ≠ 0 := one_div_ne_zero hP.ne'
  have hPi' : (-1 / P') ≠ 0 := div_ne_zero (by norm_num) hP'.ne'
  set uR : ℤ × ℤ → ℝ := fun m ↦ CR * rexp (1 * (|1 / P * (m.1 : ℝ) + -b.1| +
    |-1 / P' * (m.2 : ℝ) + -b.2|) - π * (δR / 2) * ((1 / P * (m.1 : ℝ) + -b.1) ^ 2 +
      (-1 / P' * (m.2 : ℝ) + -b.2) ^ 2))
  have huR : Summable uR :=
    (summable_explin_gauss (half_pos hδR) 1 hPi hPi' (-b.1) (-b.2)).mul_left _
  have hrm1 : ∀ m : ℤ × ℤ, (rm m).1 = 1 / P * (m.1 : ℝ) + -b.1 := fun m ↦ by
    simp [hrm]; ring
  have hrm2 : ∀ m : ℤ × ℤ, (rm m).2 = -1 / P' * (m.2 : ℝ) + -b.2 := fun m ↦ by
    simp [hrm]; ring
  set gR' : ℤ × ℤ → ℝ → ℂ := fun m s ↦ -(2 * π * I) *
    (τ * Bf P P' ((rm m).1 - s * w.1, (rm m).2 - s * w.2) w + Bf P P' w a) * gR m s
  have hbR : ∀ m, ∀ s ∈ Metric.ball (0 : ℝ) 1, ‖gR' m s‖ ≤ uR m := by
    intro m s hs
    have hs' : |s| ≤ 1 := by
      rw [Metric.mem_ball, Real.dist_eq, sub_zero] at hs; exact hs.le
    have := norm_shift_le hP hP' τ hτ c hc a w (rm m) hs'
    rw [hrm1, hrm2] at this
    simp only [gR', gR, uR, CR]
    rw [hrm1, hrm2]
    exact this
  have hsR : Summable fun m ↦ gR m 0 := by
    refine Summable.of_norm_bounded ((summable_gauss2 hδR hPi hPi' (-b.1) (-b.2)))
      fun m ↦ ?_
    refine (thT_bound _ hτ hP hP' c _ _ hc le_rfl).trans_eq ?_
    simp only [δR, dlt, zero_mul, sub_zero]
    rw [hrm1, hrm2]
  have hmem : (0 : ℝ) ∈ Metric.ball (0 : ℝ) 1 := Metric.mem_ball_self one_pos
  have hdR := hasDerivAt_tsum_of_isPreconnected (g := gR) (g' := gR') huR Metric.isOpen_ball
    (convex_ball (0 : ℝ) 1).isPreconnected
    (fun m s _ ↦ hasDerivAt_thT_shift P P' τ c a (rm m) w hw s) hbR hmem hsR hmem
  have hdE : HasDerivAt eA (eA 0 * (2 * π * I * Bf P P' a w)) 0 := by
    have e : eA = fun s : ℝ ↦ cexp (2 * π * I * Bf P P' a b + (2 * π * I * Bf P P' a w) * s +
        0 * s ^ 2) := by
      funext s; simp only [eA, Bf]; congr 1; push_cast; ring
    have h := hasDerivAt_cexp_quad (2 * π * I * Bf P P' a b) (2 * π * I * Bf P P' a w) 0 0
    rw [e]
    convert h using 1
    simp
  have hdRR : HasDerivAt (fun s ↦ K * eA s * ∑' m, gR m s)
      (K * (eA 0 * (2 * π * I * Bf P P' a w)) * ∑' m, gR m 0 + K * eA 0 * ∑' m, gR' m 0) 0 :=
    (hdE.const_mul K).mul hdR
  rw [← key] at hdRR
  have huniq := hdL.unique hdRR
  -- evaluate at `s = 0`
  have hg0 : ∀ n, gL n 0 = thT P P' (-1 / τ) c b (ra n) := fun n ↦ by simp [gL]
  have hgR0 : ∀ m, gR m 0 = thT P P' τ c a (rm m) := fun m ↦ by simp [gR]
  have hgR'0 : ∀ m, gR' m 0 = -(2 * π * I) * τ * ((Bf P P' (rm m) w : ℂ) * gR m 0) +
      -(2 * π * I) * Bf P P' w a * gR m 0 := fun m ↦ by simp [gR']; ring
  have hsB : Summable fun m ↦ (Bf P P' (rm m) w : ℂ) * gR m 0 := by
    refine Summable.of_norm_bounded ((summable_explin_gauss hδR 1 hPi hPi' (-b.1)
      (-b.2)).mul_left (|P| * |w.1| + |P'| * |w.2|)) fun m ↦ ?_
    rw [hgR0]
    refine (norm_Bf_thT_le hP hP' τ hτ c hc a w (rm m)).trans_eq ?_
    rw [hrm1, hrm2]
  simp_rw [hgR'0] at huniq
  rw [Summable.tsum_add (hsB.mul_left _) (hsR.mul_left _), tsum_mul_left, tsum_mul_left] at huniq
  simp only [hg0, hgR0] at huniq
  have hL : ∑' n, 2 * π * I * (Bf P P' (ra n) w : ℂ) * thT P P' (-1 / τ) c b (ra n) =
      2 * π * I * ∑' n, (Bf P P' (ra n) w : ℂ) * thT P P' (-1 / τ) c b (ra n) := by
    rw [← tsum_mul_left]; congr 1; funext n; ring
  have he : eA 0 = cexp (2 * π * I * Bf P P' a b) := by simp [eA]
  rw [hL, Bf_comm P P' a w, he] at huniq
  have hI : (2 * π * I : ℂ) ≠ 0 := by simp [pi_ne_zero, I_ne_zero]
  apply mul_left_cancel₀ hI
  linear_combination huniq

end Lin

end QSeries.Indefinite
