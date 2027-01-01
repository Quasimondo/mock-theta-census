module

public import MockTheta.Theorem219Analytic
public import Mathlib.Analysis.SpecialFunctions.Arsinh
public import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
public import Mathlib.MeasureTheory.Measure.Lebesgue.Integral
public import Mathlib.NumberTheory.Real.Irrational
import Mathlib.Tactic

/-!
# v209: Lemma P237 (e), `Φ̂ = Φ`, and Theorem 219 for `U`, `V`

Zwegers' function `Φ̂_{x,b}` of (2.7) for `A = diag(2p, −2p′)`, `p = 2k + 2`, `p′ = 2k + 1`, along
the hyperbola `c(x) = (sinh x/√p, −cosh x/√p′)` from `c₂ = c(−T)` to `c₁ = c(T)`,
`T = arsinh √p′`, is compared with Zwegers' `Φ_{x,b}`, the `K₀`-series with the weights
`ρ_A + ρ_A^⊥`. `K₀` is defined by its integral `K₀(t) = ∫₀^∞ e^{−t cosh y} dy`.

For each lattice point `∫_{−T}^T = w·∫_ℝ + ψ(−T) − ψ(T)`, where `ψ(t)` is the tail at `c(t)` away
from the maximum of the integrand, and `e^{−2πvQ}·∫_ℝ = K₀(2π|Q|v)`. The reflection
`σ = x* ∘ γ_M` fixes `c(T)` and reverses the path, so the series of the tails at `c(T)` is its own
negative; the tails at `c(−T)` are those at `c(T)` for `(x*, b*)`. This is the paper's criterion
(Theorem 1.2, second alternative), proved here for this path (`Phihat_eq_Phi`), with its hypotheses
checked for the classes: Lemma P237 (e). With Lemma P237 (a), (b), (d) of
`MockTheta.Theorem219Analytic` this gives Theorem 219 (a)–(e) for the blocks of `U`, `V`.
-/

@[expose] public section

open Complex MeasureTheory Set
open scoped Real

noncomputable section

namespace MockTheta.V209

open MockTheta.ZwegersS

/-- `K₀(t) = ∫₀^∞ e^{−t cosh y} dy`, the integral representation of the Bessel function. -/
def K0 (t : ℝ) : ℝ := ∫ y in Ioi (0 : ℝ), Real.exp (-t * Real.cosh y)

lemma integral_exp_cosh (t : ℝ) : ∫ y : ℝ, Real.exp (-t * Real.cosh y) = 2 * K0 t := by
  rw [K0, ← integral_comp_abs (f := fun y ↦ Real.exp (-t * Real.cosh y))]
  simp only [Real.cosh_abs]

/-- `∫_ℝ e^{−a(cosh² x)} = e^{−a/2}·K₀(a/2)`. -/
lemma integral_exp_cosh_sq (a : ℝ) :
    ∫ x : ℝ, Real.exp (-a * Real.cosh x ^ 2) = Real.exp (-(a / 2)) * K0 (a / 2) := by
  have h : ∀ x : ℝ, Real.exp (-a * Real.cosh x ^ 2) =
      Real.exp (-(a / 2)) * Real.exp (-(a / 2) * Real.cosh (2 * x)) := fun x ↦ by
    rw [← Real.exp_add, Real.cosh_two_mul, Real.sinh_sq]; ring_nf
  simp_rw [h]
  rw [integral_const_mul, Measure.integral_comp_mul_left
    (fun y ↦ Real.exp (-(a / 2) * Real.cosh y)) 2, integral_exp_cosh]
  norm_num; ring

/-- `∫_ℝ e^{−a(sinh² x)} = e^{a/2}·K₀(a/2)`. -/
lemma integral_exp_sinh_sq (a : ℝ) :
    ∫ x : ℝ, Real.exp (-a * Real.sinh x ^ 2) = Real.exp (a / 2) * K0 (a / 2) := by
  have h : ∀ x : ℝ, Real.exp (-a * Real.sinh x ^ 2) =
      Real.exp (a / 2) * Real.exp (-(a / 2) * Real.cosh (2 * x)) := fun x ↦ by
    rw [← Real.exp_add, Real.cosh_two_mul, Real.cosh_sq]; ring_nf
  simp_rw [h]
  rw [integral_const_mul, Measure.integral_comp_mul_left
    (fun y ↦ Real.exp (-(a / 2) * Real.cosh y)) 2, integral_exp_cosh]
  norm_num; ring

/-- `A sinh x + C cosh x = R cosh(x + x₀)` for `C > |A|`. -/
lemma lin_cosh {A C : ℝ} (h : A ^ 2 < C ^ 2) (hC : 0 < C) :
    ∃ x₀, ∀ x, A * Real.sinh x + C * Real.cosh x = √(C ^ 2 - A ^ 2) * Real.cosh (x + x₀) := by
  have hR : 0 < √(C ^ 2 - A ^ 2) := Real.sqrt_pos.2 (by linarith)
  refine ⟨Real.arsinh (A / √(C ^ 2 - A ^ 2)), fun x ↦ ?_⟩
  rw [Real.cosh_add, Real.sinh_arsinh, Real.cosh_arsinh]
  have hR2 : √(C ^ 2 - A ^ 2) ^ 2 = C ^ 2 - A ^ 2 := Real.sq_sqrt (by linarith)
  have e : √(1 + (A / √(C ^ 2 - A ^ 2)) ^ 2) = C / √(C ^ 2 - A ^ 2) := by
    rw [show 1 + (A / √(C ^ 2 - A ^ 2)) ^ 2 = (C / √(C ^ 2 - A ^ 2)) ^ 2 by
      rw [div_pow, div_pow, hR2]; field_simp; ring]
    exact Real.sqrt_sq (by positivity)
  rw [e]; field_simp; ring

/-- `A sinh x + C cosh x = R sinh(x + x₀)` for `A > |C|`. -/
lemma lin_sinh {A C : ℝ} (h : C ^ 2 < A ^ 2) (hA : 0 < A) :
    ∃ x₀, ∀ x, A * Real.sinh x + C * Real.cosh x = √(A ^ 2 - C ^ 2) * Real.sinh (x + x₀) := by
  have hR : 0 < √(A ^ 2 - C ^ 2) := Real.sqrt_pos.2 (by linarith)
  refine ⟨Real.arsinh (C / √(A ^ 2 - C ^ 2)), fun x ↦ ?_⟩
  rw [Real.sinh_add, Real.sinh_arsinh, Real.cosh_arsinh]
  have hR2 : √(A ^ 2 - C ^ 2) ^ 2 = A ^ 2 - C ^ 2 := Real.sq_sqrt (by linarith)
  have e : √(1 + (C / √(A ^ 2 - C ^ 2)) ^ 2) = A / √(A ^ 2 - C ^ 2) := by
    rw [show 1 + (C / √(A ^ 2 - C ^ 2)) ^ 2 = (A / √(A ^ 2 - C ^ 2)) ^ 2 by
      rw [div_pow, div_pow, hR2]; field_simp; ring]
    exact Real.sqrt_sq (by positivity)
  rw [e]; field_simp

/-- The square of `A sinh x + C cosh x` as a shifted `cosh²` or `sinh²`. -/
lemma lin_sq (A C : ℝ) (h : A ^ 2 ≠ C ^ 2) : ∃ x₀, ∀ x,
    (A * Real.sinh x + C * Real.cosh x) ^ 2 =
      if A ^ 2 < C ^ 2 then (C ^ 2 - A ^ 2) * Real.cosh (x + x₀) ^ 2
      else (A ^ 2 - C ^ 2) * Real.sinh (x + x₀) ^ 2 := by
  have flip : ∀ x, (A * Real.sinh x + C * Real.cosh x) ^ 2 =
      ((-A) * Real.sinh x + (-C) * Real.cosh x) ^ 2 := fun x ↦ by ring
  rcases lt_or_gt_of_ne h with h | h
  · simp only [h, ↓reduceIte]
    rcases lt_or_gt_of_ne (show C ≠ 0 by rintro rfl; nlinarith) with hC | hC
    · obtain ⟨x₀, hx⟩ := lin_cosh (A := -A) (C := -C) (by nlinarith) (by linarith)
      refine ⟨x₀, fun x ↦ ?_⟩
      rw [flip, hx, mul_pow, Real.sq_sqrt (by nlinarith)]; ring
    · obtain ⟨x₀, hx⟩ := lin_cosh h hC
      exact ⟨x₀, fun x ↦ by rw [hx, mul_pow, Real.sq_sqrt (by nlinarith)]⟩
  · simp only [show ¬ A ^ 2 < C ^ 2 by linarith, ↓reduceIte]
    rcases lt_or_gt_of_ne (show A ≠ 0 by rintro rfl; nlinarith) with hA | hA
    · obtain ⟨x₀, hx⟩ := lin_sinh (A := -A) (C := -C) (by nlinarith) (by linarith)
      refine ⟨x₀, fun x ↦ ?_⟩
      rw [flip, hx, mul_pow, Real.sq_sqrt (by nlinarith)]; ring
    · obtain ⟨x₀, hx⟩ := lin_sinh h hA
      exact ⟨x₀, fun x ↦ by rw [hx, mul_pow, Real.sq_sqrt (by nlinarith)]⟩

/-- The full-line integral: `e^{−2πvQ}·∫_ℝ e^{−πv(A sinh x + C cosh x)²} dx = K₀(2π|Q|v)` with
`Q = (A² − C²)/4 ≠ 0`. -/
lemma integral_lin (A C v : ℝ) (h : A ^ 2 ≠ C ^ 2) :
    Real.exp (-(2 * π * v * ((A ^ 2 - C ^ 2) / 4))) *
      ∫ x : ℝ, Real.exp (-(π * v * (A * Real.sinh x + C * Real.cosh x) ^ 2)) =
      K0 (2 * π * |(A ^ 2 - C ^ 2) / 4| * v) := by
  obtain ⟨x₀, hx⟩ := lin_sq A C h
  simp_rw [hx]
  split_ifs with hlt
  · have e := integral_add_right_eq_self (μ := (volume : Measure ℝ))
      (fun x ↦ Real.exp (-(π * v * (C ^ 2 - A ^ 2)) * Real.cosh x ^ 2)) x₀
    simp_rw [show ∀ x, -(π * v * ((C ^ 2 - A ^ 2) * Real.cosh (x + x₀) ^ 2)) =
      -(π * v * (C ^ 2 - A ^ 2)) * Real.cosh (x + x₀) ^ 2 from fun x ↦ by ring]
    rw [e, integral_exp_cosh_sq, ← mul_assoc, ← Real.exp_add,
      abs_of_neg (by linarith : (A ^ 2 - C ^ 2) / 4 < 0)]
    calc _ = Real.exp 0 * K0 (2 * π * (-((A ^ 2 - C ^ 2) / 4)) * v) := by congr 2 <;> ring
      _ = _ := by simp
  · have e := integral_add_right_eq_self (μ := (volume : Measure ℝ))
      (fun x ↦ Real.exp (-(π * v * (A ^ 2 - C ^ 2)) * Real.sinh x ^ 2)) x₀
    simp_rw [show ∀ x, -(π * v * ((A ^ 2 - C ^ 2) * Real.sinh (x + x₀) ^ 2)) =
      -(π * v * (A ^ 2 - C ^ 2)) * Real.sinh (x + x₀) ^ 2 from fun x ↦ by ring]
    have hgt : 0 < A ^ 2 - C ^ 2 := by
      rcases lt_or_gt_of_ne h with h' | h'
      · exact absurd h' hlt
      · linarith
    rw [e, integral_exp_sinh_sq, ← mul_assoc, ← Real.exp_add,
      abs_of_pos (by linarith : 0 < (A ^ 2 - C ^ 2) / 4)]
    calc _ = Real.exp 0 * K0 (2 * π * ((A ^ 2 - C ^ 2) / 4) * v) := by congr 2 <;> ring
      _ = _ := by simp

/-! ### Reflections of half-line integrals -/

lemma shift_Ioi (f : ℝ → ℝ) (a c : ℝ) :
    ∫ y in Ioi a, f (c + y) = ∫ y in Ioi (c + a), f y := by
  rw [← integral_indicator measurableSet_Ioi, ← integral_indicator measurableSet_Ioi]
  have : (fun y ↦ (Ioi a).indicator (fun y ↦ f (c + y)) y) =
      fun y ↦ (Ioi (c + a)).indicator f (c + y) := by
    ext y; simp only [indicator, mem_Ioi]
    split_ifs with h1 h2 h2 <;> first | rfl | (exfalso; linarith)
  rw [this, integral_add_left_eq_self (μ := (volume : Measure ℝ))
    (fun y ↦ (Ioi (c + a)).indicator f y)]

lemma refl_Iic (f : ℝ → ℝ) (T : ℝ) : ∫ x in Iic T, f (2 * T - x) = ∫ x in Ioi T, f x := by
  have := integral_comp_neg_Iic T (fun y ↦ f (2 * T + y))
  simp_rw [show ∀ x, 2 * T - x = 2 * T + -x from fun x ↦ by ring]
  rw [this, shift_Ioi]; congr 2; ring

lemma refl_Ioi (f : ℝ → ℝ) (T : ℝ) : ∫ x in Ioi T, f (2 * T - x) = ∫ x in Iic T, f x := by
  have := refl_Iic (fun x ↦ f (2 * T - x)) T
  simp only [sub_sub_cancel] at this
  exact this.symm

lemma refl_full (f : ℝ → ℝ) (T : ℝ) : ∫ x, f (2 * T - x) = ∫ x, f x :=
  integral_sub_left_eq_self (μ := (volume : Measure ℝ)) f (2 * T)

/-! ### The hyperbola path -/

/-- The path `c(x) = (sinh x/√p, −cosh x/√p′)` on `Q(c) = −1`, `p = 2k + 2`, `p′ = 2k + 1`. -/
def hypc (k : ℕ) (x : ℝ) : ℝ × ℝ :=
  (Real.sinh x / √(2 * k + 2 : ℝ), -Real.cosh x / √(2 * k + 1 : ℝ))

/-- `T = arsinh √p′`: `c(T) = (p′, −p)/√(pp′)` and `c(−T) = c(T)*`. -/
def Th (k : ℕ) : ℝ := Real.arsinh √(2 * k + 1 : ℝ)

lemma sqp (k : ℕ) : √(2 * k + 2 : ℝ) ^ 2 = 2 * k + 2 := Real.sq_sqrt (by positivity)
lemma sqp' (k : ℕ) : √(2 * k + 1 : ℝ) ^ 2 = 2 * k + 1 := Real.sq_sqrt (by positivity)
lemma sqp_pos (k : ℕ) : 0 < √(2 * k + 2 : ℝ) := Real.sqrt_pos.2 (by positivity)
lemma sqp'_pos (k : ℕ) : 0 < √(2 * k + 1 : ℝ) := Real.sqrt_pos.2 (by positivity)

lemma sinh_Th (k : ℕ) : Real.sinh (Th k) = √(2 * k + 1 : ℝ) := Real.sinh_arsinh _
lemma cosh_Th (k : ℕ) : Real.cosh (Th k) = √(2 * k + 2 : ℝ) := by
  rw [Th, Real.cosh_arsinh, sqp']; congr 1; ring

lemma Th_pos (k : ℕ) : 0 < Th k := by
  rw [Th, Real.arsinh_pos_iff]; exact sqp'_pos k

/-- The path as a `ZPath`. -/
def hypPath (k : ℕ) : ZPath k where
  c := hypc k
  T := Th k
  cont := by
    unfold hypc
    fun_prop
  onQ := fun x _ ↦ by
    simp only [hypc, N1_eq, N2_eq, div_pow, neg_sq, sqp, sqp']
    rw [show (4 * (k : ℝ) + 4) = 2 * (2 * k + 2) by ring,
      show (4 * (k : ℝ) + 2) = 2 * (2 * k + 1) by ring]
    field_simp
    nlinarith [Real.cosh_sq x]
  symm := fun x ↦ by simp [hypc, star', Real.sinh_neg, Real.cosh_neg, neg_div]

/-- `B(r, c(x)) = A sinh x + C cosh x` with `A = 2√p r₁`, `C = 2√p′ r₂`. -/
def gA (k : ℕ) (r : ℝ × ℝ) : ℝ := 2 * √(2 * k + 2 : ℝ) * r.1
def gC (k : ℕ) (r : ℝ × ℝ) : ℝ := 2 * √(2 * k + 1 : ℝ) * r.2

/-- `g_r(x) = B(r, c(x))` and `h_r(x) = B(r, c′(x))`. -/
def gg (k : ℕ) (r : ℝ × ℝ) (x : ℝ) : ℝ := gA k r * Real.sinh x + gC k r * Real.cosh x
def hh (k : ℕ) (r : ℝ × ℝ) (x : ℝ) : ℝ := gA k r * Real.cosh x + gC k r * Real.sinh x

lemma BB_hypc (r : ℝ × ℝ) (x : ℝ) : BB k r (hypc k x) = gg k r x := by
  simp only [Bf, hypc, gg, gA, gC, N1_eq, N2_eq]
  have h1 := sqp k; have h2 := sqp' k; have h3 := sqp_pos k; have h4 := sqp'_pos k
  generalize √(2 * k + 2 : ℝ) = a at *
  generalize √(2 * k + 1 : ℝ) = b at *
  field_simp
  linear_combination (-(2 * r.1 * Real.sinh x * b)) * h1 +
    (-(2 * r.2 * Real.cosh x * a)) * h2

lemma QQ_g (r : ℝ × ℝ) : QQ k r = (gA k r ^ 2 - gC k r ^ 2) / 4 := by
  simp only [Qf, gA, gC, N1_eq, N2_eq, mul_pow, sqp, sqp']; ring

/-- The integrand `e^{−πv·B(r, c(x))²}`. -/
def fr (k : ℕ) (v : ℝ) (r : ℝ × ℝ) (x : ℝ) : ℝ := Real.exp (-(π * v * gg k r x ^ 2))

lemma sq_le_sinh_sq (y : ℝ) : y ^ 2 ≤ Real.sinh y ^ 2 := by
  rw [← sq_abs, ← sq_abs (Real.sinh y), Real.abs_sinh]
  exact pow_le_pow_left₀ (abs_nonneg y) (Real.self_le_sinh_iff.2 (abs_nonneg y)) 2

lemma continuous_fr (v : ℝ) (r : ℝ × ℝ) : Continuous (fr k v r) := by
  unfold fr gg; fun_prop

/-- `e^{−πv·B(r, c(x))²}` is integrable on `ℝ` when `Q(r) ≠ 0`. -/
lemma integrable_fr {v : ℝ} (hv : 0 < v) (r : ℝ × ℝ) (hQ : gA k r ^ 2 ≠ gC k r ^ 2) :
    Integrable (fr k v r) := by
  obtain ⟨x₀, hx⟩ := lin_sq (gA k r) (gC k r) hQ
  set K := if gA k r ^ 2 < gC k r ^ 2 then gC k r ^ 2 - gA k r ^ 2 else gA k r ^ 2 - gC k r ^ 2
  have hK : 0 < K := by
    simp only [K]; split_ifs with h
    · linarith
    · rcases lt_or_gt_of_ne hQ with h' | h'
      · exact absurd h' h
      · linarith
  have hb : ∀ x, fr k v r x ≤ Real.exp (-(π * v * K) * (x + x₀) ^ 2) := fun x ↦ by
    rw [fr, gg, hx]
    apply Real.exp_le_exp.2
    have hs := sq_le_sinh_sq (x + x₀)
    have hc : Real.sinh (x + x₀) ^ 2 ≤ Real.cosh (x + x₀) ^ 2 := by
      rw [Real.cosh_sq]; linarith
    have hpv : 0 < π * v := by positivity
    simp only [K]
    split_ifs with h
    · nlinarith [mul_le_mul_of_nonneg_left (hs.trans hc) (le_of_lt (mul_pos hpv
        (show 0 < gC k r ^ 2 - gA k r ^ 2 by linarith)))]
    · have : 0 < gA k r ^ 2 - gC k r ^ 2 := by
        rcases lt_or_gt_of_ne hQ with h' | h'
        · exact absurd h' h
        · linarith
      nlinarith [mul_le_mul_of_nonneg_left hs (le_of_lt (mul_pos hpv this))]
  refine ((integrable_exp_neg_mul_sq (by positivity : 0 < π * v * K)).comp_add_right x₀).mono'
    (continuous_fr v r).aestronglyMeasurable (Filter.Eventually.of_forall fun x ↦ ?_)
  rw [Real.norm_eq_abs, fr, abs_of_pos (Real.exp_pos _)]
  simpa [fr, neg_mul] using hb x

/-! ### The tails at the end points -/

/-- The sign `1, 0, −1` as a real number. -/
def sgn (x : ℝ) : ℝ := if 0 < x then 1 else if x < 0 then -1 else 0

lemma sgn_neg (x : ℝ) : sgn (-x) = -sgn x := by
  unfold sgn
  split_ifs <;> first | (exfalso; linarith) | norm_num

/-- `∫_{−∞}^t`, `∫_t^∞` and `∫_ℝ` of `e^{−πv·B(r, c(x))²}`. -/
def Lt (k : ℕ) (v : ℝ) (r : ℝ × ℝ) (t : ℝ) : ℝ := ∫ x in Iic t, fr k v r x
def Rt (k : ℕ) (v : ℝ) (r : ℝ × ℝ) (t : ℝ) : ℝ := ∫ x in Ioi t, fr k v r x
def It (k : ℕ) (v : ℝ) (r : ℝ × ℝ) : ℝ := ∫ x, fr k v r x

/-- `D_r(t) = B(r, c(t))·B(r, c′(t))`: positive iff `e^{−πvB(r,c(x))²}` decreases at `t`. -/
def Dt (k : ℕ) (r : ℝ × ℝ) (t : ℝ) : ℝ := gg k r t * hh k r t

/-- The tail at the end point `c(t)`, away from the maximum:
`ψ = ½(∫_t^∞ − ∫_{−∞}^t) + ½·sgn(D_r(t))·∫_ℝ`. -/
def psi (k : ℕ) (v : ℝ) (r : ℝ × ℝ) (t : ℝ) : ℝ :=
  (Rt k v r t - Lt k v r t) / 2 + sgn (Dt k r t) * It k v r / 2

/-- The weight `w = ½(sgn D_r(T) − sgn D_r(−T))`. -/
def wt (k : ℕ) (r : ℝ × ℝ) : ℝ := (sgn (Dt k r (Th k)) - sgn (Dt k r (-Th k))) / 2

/-- `∫_{−T}^T = w·∫_ℝ + ψ(−T) − ψ(T)`. -/
lemma split_tails {v : ℝ} (r : ℝ × ℝ) (hi : Integrable (fr k v r)) :
    ∫ x in -Th k..Th k, fr k v r x = wt k r * It k v r + psi k v r (-Th k) - psi k v r (Th k) := by
  rw [← intervalIntegral.integral_Iic_sub_Iic hi.integrableOn hi.integrableOn]
  have e1 := intervalIntegral.integral_Iic_add_Ioi (b := Th k) hi.integrableOn hi.integrableOn
  have e2 := intervalIntegral.integral_Iic_add_Ioi (b := -Th k) hi.integrableOn hi.integrableOn
  simp only [psi, wt, Lt, Rt, It] at *
  linear_combination (1 / 2 : ℝ) * e1 - (1 / 2 : ℝ) * e2

/-- The reflection `σ = x* ∘ γ_M`, `σ = [−(2p − 1), −2p′; 2p, 2p′ + 1]`: it fixes `c(T)` and
`σ·c(x) = c(2T − x)`. -/
def sig (k : ℕ) (r : ℝ × ℝ) : ℝ × ℝ :=
  (-(4 * k + 3) * r.1 - (4 * k + 2) * r.2, (4 * k + 4) * r.1 + (4 * k + 3) * r.2)

lemma sinh_two_Th : Real.sinh (2 * Th k) = 2 * √(2 * k + 1 : ℝ) * √(2 * k + 2 : ℝ) := by
  rw [Real.sinh_two_mul, sinh_Th, cosh_Th]
lemma cosh_two_Th : Real.cosh (2 * Th k) = √(2 * k + 2 : ℝ) ^ 2 + √(2 * k + 1 : ℝ) ^ 2 := by
  rw [Real.cosh_two_mul, sinh_Th, cosh_Th]

lemma gg_sig (r : ℝ × ℝ) (x : ℝ) : gg k (sig k r) x = gg k r (2 * Th k - x) := by
  simp only [gg, gA, gC, sig, Real.sinh_sub, Real.cosh_sub, sinh_two_Th, cosh_two_Th]
  have h1 := sqp k; have h2 := sqp' k
  generalize √(2 * k + 2 : ℝ) = a at *
  generalize √(2 * k + 1 : ℝ) = b at *
  set S := Real.sinh x; set C := Real.cosh x
  linear_combination (2 * a * S * r.1 - 4 * b * C * r.1 - 2 * b * C * r.2) * h1 +
    (2 * a * S * r.1 + 4 * a * S * r.2 - 2 * b * C * r.2) * h2

lemma hh_sig (r : ℝ × ℝ) (x : ℝ) : hh k (sig k r) x = -hh k r (2 * Th k - x) := by
  simp only [hh, gA, gC, sig, Real.sinh_sub, Real.cosh_sub, sinh_two_Th, cosh_two_Th]
  have h1 := sqp k; have h2 := sqp' k
  generalize √(2 * k + 2 : ℝ) = a at *
  generalize √(2 * k + 1 : ℝ) = b at *
  set S := Real.sinh x; set C := Real.cosh x
  linear_combination (2 * a * C * r.1 - 4 * b * S * r.1 - 2 * b * S * r.2) * h1 +
    (2 * a * C * r.1 + 4 * a * C * r.2 - 2 * b * S * r.2) * h2

lemma gg_star (r : ℝ × ℝ) (x : ℝ) : gg k (star' r) x = gg k r (-x) := by
  simp only [gg, gA, gC, star', Real.sinh_neg, Real.cosh_neg]; ring

lemma hh_star (r : ℝ × ℝ) (x : ℝ) : hh k (star' r) x = -hh k r (-x) := by
  simp only [hh, gA, gC, star', Real.sinh_neg, Real.cosh_neg]; ring

/-- `ψ_{σr}(T) = −ψ_r(T)`: `σ` reflects the path in `c(T)`. -/
lemma psi_sig (v : ℝ) (r : ℝ × ℝ) : psi k v (sig k r) (Th k) = -psi k v r (Th k) := by
  have hf : fr k v (sig k r) = fun x ↦ fr k v r (2 * Th k - x) := by
    ext x; simp only [fr, gg_sig]
  have hL : Lt k v (sig k r) (Th k) = Rt k v r (Th k) := by
    rw [Lt, hf]; exact refl_Iic (fr k v r) (Th k)
  have hR : Rt k v (sig k r) (Th k) = Lt k v r (Th k) := by
    rw [Rt, hf]; exact refl_Ioi (fr k v r) (Th k)
  have hI : It k v (sig k r) = It k v r := by
    rw [It, hf]; exact refl_full (fr k v r) (Th k)
  have hD : Dt k (sig k r) (Th k) = -Dt k r (Th k) := by
    simp only [Dt, gg_sig, hh_sig, show 2 * Th k - Th k = Th k by ring]; ring
  simp only [psi, hL, hR, hI, hD, sgn_neg]; ring

/-- `ψ_r(−T) = −ψ_{r*}(T)`. -/
lemma psi_neg_Th (v : ℝ) (r : ℝ × ℝ) : psi k v r (-Th k) = -psi k v (star' r) (Th k) := by
  have hf : fr k v r = fun x ↦ fr k v (star' r) (-x) := by
    ext x; simp only [fr, gg_star, neg_neg]
  have hL : Lt k v r (-Th k) = Rt k v (star' r) (Th k) := by
    rw [Lt, hf, integral_comp_neg_Iic, neg_neg]; rfl
  have hR : Rt k v r (-Th k) = Lt k v (star' r) (Th k) := by
    rw [Rt, hf, integral_comp_neg_Ioi, neg_neg]; rfl
  have hI : It k v r = It k v (star' r) := by
    rw [It, hf, integral_neg_eq_self (fun x ↦ fr k v (star' r) x)]; rfl
  have hD : Dt k r (-Th k) = -Dt k (star' r) (Th k) := by
    simp only [Dt, gg_star, hh_star]; ring
  simp only [psi, hL, hR, hI, hD, sgn_neg]; ring

/-! ### The bound on the tails -/

lemma gg_shift (r : ℝ × ℝ) (y : ℝ) :
    gg k r (Th k + y) = gg k r (Th k) * Real.cosh y + hh k r (Th k) * Real.sinh y := by
  simp only [gg, hh, Real.sinh_add, Real.cosh_add]; ring

lemma hh_sq_sub (r : ℝ × ℝ) (t : ℝ) :
    hh k r t ^ 2 - gg k r t ^ 2 = 4 * QQ k r := by
  rw [QQ_g]; simp only [hh, gg]; nlinarith [Real.cosh_sq t]

lemma gg_sq_ge (r : ℝ × ℝ) (y : ℝ) (hD : 0 ≤ Dt k r (Th k) * y) :
    gg k r (Th k) ^ 2 + (gg k r (Th k) ^ 2 + hh k r (Th k) ^ 2) * y ^ 2 ≤
      gg k r (Th k + y) ^ 2 := by
  rw [gg_shift]
  set u := gg k r (Th k); set h := hh k r (Th k)
  have hc := Real.cosh_sq y
  have hs := sq_le_sinh_sq y
  have hcp := Real.cosh_pos y
  have hsy : 0 ≤ Real.sinh y * y := by
    rcases le_total 0 y with hy | hy
    · exact mul_nonneg (Real.sinh_nonneg_iff.2 hy) hy
    · exact mul_nonneg_of_nonpos_of_nonpos (Real.sinh_nonpos_iff.2 hy) hy
  have hcross : 0 ≤ u * h * Real.cosh y * Real.sinh y := by
    rcases lt_trichotomy y 0 with hy | hy | hy
    · have : u * h ≤ 0 := by
        by_contra hc'; push Not at hc'
        have := mul_neg_of_pos_of_neg hc' hy; simp only [Dt] at hD; linarith
      have := Real.sinh_neg_iff.2 hy
      have : 0 ≤ (u * h) * Real.sinh y := mul_nonneg_of_nonpos_of_nonpos ‹_› this.le
      nlinarith
    · simp [hy]
    · have : 0 ≤ u * h := by
        by_contra hc'; push Not at hc'
        have := mul_neg_of_neg_of_pos hc' hy; simp only [Dt] at hD; linarith
      have := Real.sinh_pos_iff.2 hy
      have : 0 ≤ (u * h) * Real.sinh y := mul_nonneg ‹_› this.le
      nlinarith
  nlinarith [mul_le_mul_of_nonneg_left hs (add_nonneg (sq_nonneg u) (sq_nonneg h))]

/-- The Gaussian majorant of the tails. -/
def Gb (k : ℕ) (v : ℝ) (r : ℝ × ℝ) (x : ℝ) : ℝ :=
  Real.exp (-(π * v * gg k r (Th k) ^ 2)) *
    Real.exp (-(π * v * (gg k r (Th k) ^ 2 + hh k r (Th k) ^ 2)) * (x - Th k) ^ 2)

lemma fr_le_Gb {v : ℝ} (hv : 0 < v) (r : ℝ × ℝ) (x : ℝ) (hD : 0 ≤ Dt k r (Th k) * (x - Th k)) :
    fr k v r x ≤ Gb k v r x := by
  have := gg_sq_ge r (x - Th k) hD
  rw [show Th k + (x - Th k) = x by ring] at this
  rw [fr, Gb, ← Real.exp_add]
  apply Real.exp_le_exp.2
  have hpv : 0 < π * v := by positivity
  nlinarith [mul_le_mul_of_nonneg_left this hpv.le]

lemma integrable_Gb {v : ℝ} (r : ℝ × ℝ) (hs : 0 < π * v * (gg k r (Th k) ^ 2 + hh k r (Th k) ^ 2)) :
    Integrable (Gb k v r) :=
  ((integrable_exp_neg_mul_sq hs).comp_sub_right (Th k)).const_mul _

lemma integral_Gb {v : ℝ} (r : ℝ × ℝ) :
    ∫ x, Gb k v r x = Real.exp (-(π * v * gg k r (Th k) ^ 2)) *
      √(π / (π * v * (gg k r (Th k) ^ 2 + hh k r (Th k) ^ 2))) := by
  simp only [Gb]
  rw [integral_const_mul, integral_sub_right_eq_self (μ := (volume : Measure ℝ))
    (fun x ↦ Real.exp (-(π * v * (gg k r (Th k) ^ 2 + hh k r (Th k) ^ 2)) * x ^ 2)),
    integral_gaussian]

lemma Gb_nonneg (v : ℝ) (r : ℝ × ℝ) (x : ℝ) : 0 ≤ Gb k v r x := by
  unfold Gb; positivity

/-- `|ψ_r(T)| ≤ e^{−πv·B(r,c(T))²}·(v·s)^{−1/2}`, `s = B(r, c(T))² + B(r, c′(T))²`. -/
lemma psi_bound {v : ℝ} (hv : 0 < v) (r : ℝ × ℝ) (hQ : gA k r ^ 2 ≠ gC k r ^ 2)
    (hs : 0 < gg k r (Th k) ^ 2 + hh k r (Th k) ^ 2) :
    |psi k v r (Th k)| ≤ Real.exp (-(π * v * gg k r (Th k) ^ 2)) *
      √(π / (π * v * (gg k r (Th k) ^ 2 + hh k r (Th k) ^ 2))) := by
  have hi := integrable_fr hv r hQ
  have hG := integrable_Gb (k := k) (v := v) r (by positivity)
  have hI : It k v r = Lt k v r (Th k) + Rt k v r (Th k) :=
    (intervalIntegral.integral_Iic_add_Ioi hi.integrableOn hi.integrableOn).symm
  have hL0 : 0 ≤ Lt k v r (Th k) :=
    setIntegral_nonneg measurableSet_Iic fun x _ ↦ (Real.exp_pos _).le
  have hR0 : 0 ≤ Rt k v r (Th k) :=
    setIntegral_nonneg measurableSet_Ioi fun x _ ↦ (Real.exp_pos _).le
  have hRb : 0 ≤ Dt k r (Th k) → Rt k v r (Th k) ≤ ∫ x, Gb k v r x := fun hD ↦ by
    refine (setIntegral_mono_on hi.integrableOn hG.integrableOn measurableSet_Ioi
      fun x hx ↦ fr_le_Gb hv r x (mul_nonneg hD (by simp only [mem_Ioi] at hx; linarith))).trans
      (setIntegral_le_integral hG (Filter.Eventually.of_forall (Gb_nonneg v r)))
  have hLb : Dt k r (Th k) ≤ 0 → Lt k v r (Th k) ≤ ∫ x, Gb k v r x := fun hD ↦ by
    refine (setIntegral_mono_on hi.integrableOn hG.integrableOn measurableSet_Iic
      fun x hx ↦ fr_le_Gb hv r x
        (mul_nonneg_of_nonpos_of_nonpos hD (by simp only [mem_Iic] at hx; linarith))).trans
      (setIntegral_le_integral hG (Filter.Eventually.of_forall (Gb_nonneg v r)))
  rw [← integral_Gb]
  unfold psi sgn
  split_ifs with h1 h2
  · rw [hI, show (Rt k v r (Th k) - Lt k v r (Th k)) / 2 + 1 * (Lt k v r (Th k) +
      Rt k v r (Th k)) / 2 = Rt k v r (Th k) by ring, abs_of_nonneg hR0]
    exact hRb h1.le
  · rw [hI, show (Rt k v r (Th k) - Lt k v r (Th k)) / 2 + -1 * (Lt k v r (Th k) +
      Rt k v r (Th k)) / 2 = -Lt k v r (Th k) by ring, abs_neg, abs_of_nonneg hL0]
    exact hLb h2.le
  · have h0 : Dt k r (Th k) = 0 := by push Not at h1 h2; linarith
    have := hRb h0.ge; have := hLb h0.le
    rw [abs_le]; constructor <;> nlinarith

lemma gg_Th (r : ℝ × ℝ) :
    gg k r (Th k) = 2 * √(2 * k + 2 : ℝ) * √(2 * k + 1 : ℝ) * (r.1 + r.2) := by
  simp only [gg, gA, gC, sinh_Th, cosh_Th]; ring

lemma hh_Th (r : ℝ × ℝ) : hh k r (Th k) = 2 * (2 * k + 2) * r.1 + 2 * (2 * k + 1) * r.2 := by
  simp only [hh, gA, gC, sinh_Th, cosh_Th]
  have h1 := sqp k; have h2 := sqp' k
  linear_combination (2 * r.1) * h1 + (2 * r.2) * h2

/-- `s ≥ κ·|r|²` with `κ = 2/(p² + p′² + 2)`. -/
lemma s_lower (r : ℝ × ℝ) :
    2 / ((2 * k + 2) ^ 2 + (2 * k + 1) ^ 2 + 2) * (r.1 ^ 2 + r.2 ^ 2) ≤
      gg k r (Th k) ^ 2 + hh k r (Th k) ^ 2 := by
  rw [gg_Th, hh_Th]
  have h1 := sqp k; have h2 := sqp' k
  have hM : 0 < ((2 * k + 2) ^ 2 + (2 * k + 1) ^ 2 + 2 : ℝ) := by positivity
  rw [div_mul_eq_mul_div, div_le_iff₀ hM]
  set e1 := r.1 + r.2; set e2 := (2 * k + 2) * r.1 + (2 * k + 1) * r.2
  have hr1 : r.1 = e2 - (2 * k + 1) * e1 := by simp only [e1, e2]; ring
  have hr2 : r.2 = (2 * k + 2) * e1 - e2 := by simp only [e1, e2]; ring
  have hg : (2 * √(2 * k + 2 : ℝ) * √(2 * k + 1 : ℝ) * e1) ^ 2 =
      4 * ((2 * k + 2) * (2 * k + 1)) * e1 ^ 2 := by
    rw [mul_pow, mul_pow, mul_pow, h1, h2]; ring
  have hh' : (2 * (2 * k + 2) * r.1 + 2 * (2 * k + 1) * r.2) ^ 2 = 4 * e2 ^ 2 := by
    simp only [e2]; ring
  rw [hg, hh', hr1, hr2]
  have hk : (0 : ℝ) ≤ k := Nat.cast_nonneg k
  nlinarith [sq_nonneg e1, sq_nonneg e2, sq_nonneg (e2 + (2 * k + 1) * e1),
    sq_nonneg ((2 * k + 2) * e1 + e2), mul_nonneg hk (sq_nonneg e1), mul_nonneg hk (sq_nonneg e2),
    mul_nonneg (mul_nonneg hk hk) (sq_nonneg e1), mul_nonneg (mul_nonneg hk hk) (sq_nonneg e2)]

/-! ### The series of the tails -/

/-- The phase `q^{Q(r)}·e(B(r, b))`. -/
def ph (k : ℕ) (b : ℝ × ℝ) (τ : ℂ) (r : ℝ × ℝ) : ℂ :=
  cexp (2 * π * I * τ * QQ k r) * cexp (2 * π * I * BB k r b)

lemma norm_ph (b : ℝ × ℝ) (τ : ℂ) (r : ℝ × ℝ) :
    ‖ph k b τ r‖ = Real.exp (-(2 * π * τ.im * QQ k r)) := by
  rw [ph, norm_mul, Complex.norm_exp, Complex.norm_exp]
  simp only [mul_re, mul_im, ofReal_re, ofReal_im, I_re, I_im, re_ofNat, im_ofNat]
  rw [← Real.exp_add]; congr 1; ring

/-- The lattice point `x + n`. -/
abbrev pt (x : ℝ × ℝ) (n : ℤ × ℤ) : ℝ × ℝ := x + ((n.1 : ℝ), (n.2 : ℝ))

/-- The series of the tails at `c(T)` converges absolutely on a coset without zeros of `Q` that
stays away from `0`. -/
lemma summable_tail {τ : ℂ} (hτ : 0 < τ.im) (x b : ℝ × ℝ)
    (hQ : ∀ n : ℤ × ℤ, gA k (pt x n) ^ 2 ≠ gC k (pt x n) ^ 2) {ε : ℝ} (hε : 0 < ε)
    (hεn : ∀ n : ℤ × ℤ, ε ≤ (pt x n).1 ^ 2 + (pt x n).2 ^ 2) :
    Summable fun n : ℤ × ℤ ↦ ph k b τ (pt x n) * (psi k τ.im (pt x n) (Th k) : ℂ) := by
  set v := τ.im
  set κ : ℝ := 2 / ((2 * k + 2) ^ 2 + (2 * k + 1) ^ 2 + 2)
  have hκ : 0 < κ := by positivity
  set C := √(π / (π * v * (κ * ε)))
  refine Summable.of_norm_bounded ((summable_gauss2 (δ := v * κ / 2) (by positivity)
    one_ne_zero one_ne_zero x.1 x.2).mul_right C) fun n ↦ ?_
  set r := pt x n
  have hs := s_lower (k := k) r
  have hs' : κ * ε ≤ gg k r (Th k) ^ 2 + hh k r (Th k) ^ 2 :=
    (mul_le_mul_of_nonneg_left (hεn n) hκ.le).trans hs
  have hs0 : 0 < gg k r (Th k) ^ 2 + hh k r (Th k) ^ 2 := lt_of_lt_of_le (by positivity) hs'
  rw [norm_mul, norm_ph, norm_real, Real.norm_eq_abs]
  refine (mul_le_mul_of_nonneg_left (psi_bound hτ r (hQ n) hs0) (Real.exp_pos _).le).trans ?_
  rw [← mul_assoc, ← Real.exp_add]
  have h4 := hh_sq_sub (k := k) r (Th k)
  refine mul_le_mul (Real.exp_le_exp.2 ?_) (Real.sqrt_le_sqrt ?_) (Real.sqrt_nonneg _)
    (Real.exp_pos _).le
  · have : (1 * (n.1 : ℝ) + x.1) ^ 2 + (1 * (n.2 : ℝ) + x.2) ^ 2 = r.1 ^ 2 + r.2 ^ 2 := by
      simp only [r, pt, Prod.fst_add, Prod.snd_add]; ring
    rw [this]
    have hpv : 0 < π * v := by positivity
    nlinarith [mul_le_mul_of_nonneg_left hs hpv.le]
  · exact div_le_div_of_nonneg_left (by positivity) (by positivity)
      (mul_le_mul_of_nonneg_left hs' (by positivity))

/-! ### The reflection on a coset -/

lemma QQ_sig (r : ℝ × ℝ) : QQ k (sig k r) = QQ k r := by
  simp only [Qf, sig, N1_eq, N2_eq]; ring

lemma BB_sig (r s : ℝ × ℝ) : BB k (sig k r) s = BB k r (sig k s) := by
  simp only [Bf, sig, N1_eq, N2_eq]; ring

lemma sig_add (r s : ℝ × ℝ) : sig k (r + s) = sig k r + sig k s := by
  simp only [sig, Prod.fst_add, Prod.snd_add, Prod.mk_add_mk]; ext <;> simp <;> ring

lemma sig_sig (r : ℝ × ℝ) : sig k (sig k r) = r := by
  simp only [sig]; ext <;> simp <;> ring

/-- `σ` on `ℤ²`. -/
def sigZ (k : ℕ) (n : ℤ × ℤ) : ℤ × ℤ :=
  (-(4 * k + 3) * n.1 - (4 * k + 2) * n.2, (4 * k + 4) * n.1 + (4 * k + 3) * n.2)

lemma sig_cast (n : ℤ × ℤ) :
    sig k ((n.1 : ℝ), (n.2 : ℝ)) = (((sigZ k n).1 : ℝ), ((sigZ k n).2 : ℝ)) := by
  simp only [sig, sigZ]; push_cast; rfl

lemma BB_int (n m : ℤ × ℤ) :
    ∃ z : ℤ, BB k ((n.1 : ℝ), (n.2 : ℝ)) ((m.1 : ℝ), (m.2 : ℝ)) = z :=
  ⟨(4 * k + 4) * n.1 * m.1 - (4 * k + 2) * n.2 * m.2, by
    simp only [Bf, N1_eq, N2_eq]; push_cast; ring⟩

lemma Bf_add_left' (r s t : ℝ × ℝ) : BB k (r + s) t = BB k r t + BB k s t := by
  simp only [Bf, Prod.fst_add, Prod.snd_add]; ring

/-- The criterion at `c(T)`: if `σx ≡ x`, `σb = b + λ` with `λ ∈ ℤ²` and `B(x, λ) ∈ ℤ`, the series
of the tails at `c(T)` vanishes (it equals its own negative). -/
lemma tsum_tail_eq_zero (v : ℝ) (τ : ℂ) (x b : ℝ × ℝ) (m : ℤ × ℤ)
    (hx : sig k x = x + ((m.1 : ℝ), (m.2 : ℝ))) (l : ℤ × ℤ)
    (hb : sig k b = b + ((l.1 : ℝ), (l.2 : ℝ))) (hxl : ∃ z : ℤ, BB k x ((l.1 : ℝ), (l.2 : ℝ)) = z) :
    ∑' n : ℤ × ℤ, ph k b τ (pt x n) * (psi k v (pt x n) (Th k) : ℂ) = 0 := by
  set F := fun n : ℤ × ℤ ↦ ph k b τ (pt x n) * (psi k v (pt x n) (Th k) : ℂ)
  have hσ : ∀ n : ℤ × ℤ, sig k (pt x n) = pt x (sigZ k n + m) := fun n ↦ by
    rw [pt, sig_add, hx, sig_cast]; ext <;> simp <;> ring
  have hmm : sigZ k m + m = 0 := by
    have h := sig_sig (k := k) x
    rw [hx, sig_add, hx, sig_cast] at h
    have h1 := congrArg Prod.fst h; have h2 := congrArg Prod.snd h
    simp only [Prod.fst_add, Prod.snd_add] at h1 h2
    ext
    · have : (((sigZ k m).1 + m.1 : ℤ) : ℝ) = 0 := by push_cast; linarith
      exact_mod_cast this
    · have : (((sigZ k m).2 + m.2 : ℤ) : ℝ) = 0 := by push_cast; linarith
      exact_mod_cast this
  have hZZ : ∀ n, sigZ k (sigZ k n) = n := fun n ↦ by
    simp only [sigZ]; ext <;> ring
  have hZadd : ∀ n n', sigZ k (n + n') = sigZ k n + sigZ k n' := fun n n' ↦ by
    simp only [sigZ, Prod.fst_add, Prod.snd_add, Prod.mk_add_mk]; ext <;> ring
  have hinv : Function.Involutive fun n ↦ sigZ k n + m := fun n ↦ by
    simp only [hZadd, hZZ]
    rw [add_assoc, hmm, add_zero]
  have hF : ∀ n, F (sigZ k n + m) = -F n := fun n ↦ by
    simp only [F, ← hσ, psi_sig]
    have hph : ph k b τ (sig k (pt x n)) = ph k b τ (pt x n) := by
      simp only [ph, QQ_sig, BB_sig, hb]
      rw [show BB k (pt x n) (b + ((l.1 : ℝ), (l.2 : ℝ))) =
          BB k (pt x n) b + BB k (pt x n) ((l.1 : ℝ), (l.2 : ℝ)) by
        simp only [Bf, Prod.fst_add, Prod.snd_add]; ring]
      obtain ⟨z₁, hz₁⟩ := hxl
      obtain ⟨z₂, hz₂⟩ := BB_int (k := k) n l
      have hz : BB k (x + ((n.1 : ℝ), (n.2 : ℝ))) ((l.1 : ℝ), (l.2 : ℝ)) = ((z₁ + z₂ : ℤ) : ℝ) := by
        rw [Bf_add_left', hz₁, hz₂]; push_cast; ring
      rw [hz, ofReal_add, mul_add, Complex.exp_add]
      rw [show (2 * π * I * (((z₁ + z₂ : ℤ) : ℝ) : ℂ)) = ((z₁ + z₂ : ℤ) : ℂ) * (2 * π * I) by
        push_cast; ring, Complex.exp_int_mul_two_pi_mul_I, mul_one]
    rw [hph]; push_cast; ring
  have h := (hinv.toPerm _).tsum_eq F
  simp only [Function.Involutive.coe_toPerm, hF, tsum_neg] at h
  linear_combination -h / 2

/-! ### Assembly: `Φ̂ = Φ` -/

/-- Zwegers' `Φ_{x,b}` for `A = diag(2p, −2p′)` and the end points `c(±T)`:
`√v·Σ_r w(r)·e(Q(r)u + B(r, b))·K₀(2π|Q(r)|v)`. -/
def Phi (k : ℕ) (x b : ℝ × ℝ) (τ : ℂ) : ℂ :=
  (√τ.im : ℂ) * ∑' n : ℤ × ℤ, (wt k (pt x n) : ℂ) * cexp (2 * π * I * τ.re * QQ k (pt x n)) *
    cexp (2 * π * I * BB k (pt x n) b) * (K0 (2 * π * |QQ k (pt x n)| * τ.im) : ℂ)

lemma tsum_eq_of_add_null {f g h : ℤ × ℤ → ℂ} (hfg : ∀ n, f n = g n + h n) (hh : Summable h)
    (h0 : ∑' n, h n = 0) : ∑' n, f n = ∑' n, g n := by
  by_cases hg : Summable g
  · rw [tsum_congr hfg, hg.tsum_add hh, h0, add_zero]
  · have hf : ¬ Summable f := fun hf ↦ hg ((hf.sub hh).congr fun n ↦ by rw [hfg]; ring)
    rw [tsum_eq_zero_of_not_summable hf, tsum_eq_zero_of_not_summable hg]

lemma phT_hyp (b r : ℝ × ℝ) (τ : ℂ) :
    phT (N1 k) (N2 k) (hypc k) (-Th k) (Th k) b r τ =
      ph k b τ r * ((∫ x in -Th k..Th k, fr k τ.im r x : ℝ) : ℂ) := by
  simp only [phT, ph]
  congr 1
  rw [← intervalIntegral.integral_ofReal]
  refine intervalIntegral.integral_congr fun x _ ↦ ?_
  simp only [fr, ← BB_hypc]
  push_cast; rfl

lemma ph_wI (b r : ℝ × ℝ) (τ : ℂ) (hQ : gA k r ^ 2 ≠ gC k r ^ 2) :
    ph k b τ r * ((It k τ.im r : ℝ) : ℂ) =
      cexp (2 * π * I * τ.re * QQ k r) * cexp (2 * π * I * BB k r b) *
        (K0 (2 * π * |QQ k r| * τ.im) : ℂ) := by
  have hK := integral_lin (gA k r) (gC k r) τ.im hQ
  rw [← QQ_g] at hK
  have hτ : cexp (2 * π * I * τ * QQ k r) =
      cexp (2 * π * I * τ.re * QQ k r) * (Real.exp (-(2 * π * τ.im * QQ k r)) : ℂ) := by
    rw [ofReal_exp, ← Complex.exp_add]; congr 1
    conv_lhs => rw [← Complex.re_add_im τ]
    push_cast; ring_nf; rw [I_sq]; ring
  rw [ph, hτ, ← hK, It]
  simp only [fr, gg]
  push_cast; ring

lemma ph_star (b r : ℝ × ℝ) (τ : ℂ) : ph k (star' b) τ (star' r) = ph k b τ r := by
  simp only [ph, Qf, Bf, star']; ring_nf

lemma star_pt (x : ℝ × ℝ) (n : ℤ × ℤ) :
    star' (pt x n) = pt (star' x) (Equiv.prodCongr (Equiv.neg ℤ) (Equiv.refl ℤ) n) := by
  simp only [star', pt, Equiv.prodCongr_apply, Equiv.neg_apply, Equiv.refl_apply, Prod.map]
  ext <;> simp [add_comm]

/-- The hypotheses of the criterion for `(x, b)`: no zero of `Q` on `x + ℤ²`, the coset away from
`0`, `σx ≡ x`, `σb = b + λ` with `λ ∈ ℤ²` and `B(x, λ) ∈ ℤ`. -/
structure Crit (k : ℕ) (x b : ℝ × ℝ) : Prop where
  hQ : ∀ n : ℤ × ℤ, gA k (pt x n) ^ 2 ≠ gC k (pt x n) ^ 2
  hε : ∃ ε : ℝ, 0 < ε ∧ ∀ n : ℤ × ℤ, ε ≤ (pt x n).1 ^ 2 + (pt x n).2 ^ 2
  hx : ∃ m : ℤ × ℤ, sig k x = x + ((m.1 : ℝ), (m.2 : ℝ))
  hb : ∃ l : ℤ × ℤ, sig k b = b + ((l.1 : ℝ), (l.2 : ℝ)) ∧
    ∃ z : ℤ, BB k x ((l.1 : ℝ), (l.2 : ℝ)) = z

/-- **Zwegers' criterion for `Φ̂ = Φ`** (second alternative), for the hyperbola path: if `(x, b)`
and `(x*, b*)` satisfy `Crit`, then `Φ̂_{x,b} = Φ_{x,b}`. The tails of `∫_{−T}^T` at `c(T)` cancel
under the reflection `σ` that fixes `c(T)`, those at `c(−T)` under `x ↦ x*` and `σ`. -/
theorem Phihat_eq_Phi {τ : ℂ} (hτ : 0 < τ.im) (x b : ℝ × ℝ) (h1 : Crit k x b)
    (h2 : Crit k (star' x) (star' b)) :
    Ph (hypPath k) x b τ = Phi k x b τ := by
  rw [Ph, Phihat_def, Phi]
  congr 1
  set e := Equiv.prodCongr (Equiv.neg ℤ) (Equiv.refl ℤ)
  set H1 := fun n : ℤ × ℤ ↦ ph k b τ (pt x n) * (psi k τ.im (pt x n) (Th k) : ℂ)
  set H2 := fun n : ℤ × ℤ ↦
    ph k (star' b) τ (pt (star' x) n) * (psi k τ.im (pt (star' x) n) (Th k) : ℂ)
  have hH2 : ∀ n, ph k b τ (pt x n) * (psi k τ.im (pt x n) (-Th k) : ℂ) = -H2 (e n) := fun n ↦ by
    rw [psi_neg_Th, ← ph_star b, star_pt]
    simp only [H2]; push_cast; ring
  obtain ⟨ε₁, hε₁, hεn₁⟩ := h1.hε
  obtain ⟨ε₂, hε₂, hεn₂⟩ := h2.hε
  obtain ⟨m₁, hx₁⟩ := h1.hx
  obtain ⟨m₂, hx₂⟩ := h2.hx
  obtain ⟨l₁, hb₁, hxl₁⟩ := h1.hb
  obtain ⟨l₂, hb₂, hxl₂⟩ := h2.hb
  have s1 : Summable H1 := summable_tail hτ x b h1.hQ hε₁ hεn₁
  have s2 : Summable H2 := summable_tail hτ (star' x) (star' b) h2.hQ hε₂ hεn₂
  have t1 : ∑' n, H1 n = 0 := tsum_tail_eq_zero τ.im τ x b m₁ hx₁ l₁ hb₁ hxl₁
  have t2 : ∑' n, H2 n = 0 := tsum_tail_eq_zero τ.im τ (star' x) (star' b) m₂ hx₂ l₂ hb₂ hxl₂
  refine tsum_eq_of_add_null (h := fun n ↦ -H2 (e n) - H1 n) (fun n ↦ ?_)
    (((s2.comp_injective e.injective).neg).sub s1) ?_
  · change phT (N1 k) (N2 k) (hypc k) (-Th k) (Th k) b (pt x n) τ = _
    rw [phT_hyp, split_tails _ (integrable_fr hτ _ (h1.hQ n))]
    have := ph_wI b (pt x n) τ (h1.hQ n)
    rw [← hH2]
    simp only [H1]
    push_cast
    linear_combination (wt k (pt x n) : ℂ) * this
  · have hs := ((s2.comp_injective e.injective).neg).tsum_sub s1
    simp only [Function.comp_apply] at hs
    rw [hs, tsum_neg, show ∑' n, H2 (e n) = ∑' n, H2 n from e.tsum_eq H2, t1, t2]
    simp

/-! ### The weights `ρ_A + ρ_A^⊥` -/

lemma sgn_pos {x : ℝ} (h : 0 < x) : sgn x = 1 := by simp [sgn, h]
lemma sgn_negv {x : ℝ} (h : x < 0) : sgn x = -1 := by
  simp [sgn, h, not_lt.2 h.le]
lemma sgn_zero : sgn 0 = 0 := by simp [sgn]

lemma sgn_mul (x y : ℝ) : sgn (x * y) = sgn x * sgn y := by
  rcases lt_trichotomy x 0 with hx | rfl | hx
  · rcases lt_trichotomy y 0 with hy | rfl | hy
    · rw [sgn_pos (mul_pos_of_neg_of_neg hx hy), sgn_negv hx, sgn_negv hy]; norm_num
    · simp [sgn_zero]
    · rw [sgn_negv (mul_neg_of_neg_of_pos hx hy), sgn_negv hx, sgn_pos hy]; norm_num
  · simp [sgn_zero]
  · rcases lt_trichotomy y 0 with hy | rfl | hy
    · rw [sgn_negv (mul_neg_of_pos_of_neg hx hy), sgn_pos hx, sgn_negv hy]; norm_num
    · simp [sgn_zero]
    · rw [sgn_pos (mul_pos hx hy), sgn_pos hx, sgn_pos hy]; norm_num

lemma sgn_cmul {c : ℝ} (hc : 0 < c) (x : ℝ) : sgn (c * x) = sgn x := by
  rw [sgn_mul, sgn_pos hc, one_mul]

/-- For `x > y`: `sgn x − sgn y = 1 − sgn x·sgn y`. -/
lemma sgn_sub_of_lt {x y : ℝ} (h : y < x) : sgn x - sgn y = 1 - sgn x * sgn y := by
  rcases lt_trichotomy x 0 with hx | hx | hx
  · rw [sgn_negv hx, sgn_negv (h.trans hx)]; norm_num
  · rw [hx, sgn_zero, sgn_negv (hx ▸ h)]; norm_num
  · rcases lt_trichotomy y 0 with hy | hy | hy
    · rw [sgn_pos hx, sgn_negv hy]; norm_num
    · rw [sgn_pos hx, hy, sgn_zero]; norm_num
    · rw [sgn_pos hx, sgn_pos hy]; norm_num

/-- `ρ_A(r) = ½(1 − sgn(B(r, c₁)·B(r, c₂)))` with `c₁ = c(T)`, `c₂ = c(−T)`. -/
def rhoA (k : ℕ) (r : ℝ × ℝ) : ℝ :=
  (1 - sgn (BB k r (hypc k (Th k)) * BB k r (hypc k (-Th k)))) / 2

/-- `ρ_A^⊥(r) = ½(1 − sgn(B(r, c₁^⊥)·B(r, c₂^⊥)))` with `c₁^⊥ = (1, −1)`, `c₂^⊥ = (1, 1)`. -/
def rhoP (k : ℕ) (r : ℝ × ℝ) : ℝ := (1 - sgn (BB k r (1, -1) * BB k r (1, 1))) / 2

lemma gg_mTh (r : ℝ × ℝ) :
    gg k r (-Th k) = 2 * √(2 * k + 2 : ℝ) * √(2 * k + 1 : ℝ) * (r.2 - r.1) := by
  simp only [gg, gA, gC, Real.sinh_neg, Real.cosh_neg, sinh_Th, cosh_Th]; ring

/-- `w = ρ_A + ρ_A^⊥` for `r ≠ 0`. -/
lemma wt_eq (r : ℝ × ℝ) (hr : r ≠ 0) : wt k r = rhoA k r + rhoP k r := by
  have hab : 0 < 2 * √(2 * k + 2 : ℝ) * √(2 * k + 1 : ℝ) := by
    have := sqp_pos k; have := sqp'_pos k; positivity
  have hk : (0 : ℝ) ≤ k := Nat.cast_nonneg k
  set α := r.1 + r.2; set β := r.2 - r.1
  set γ := (2 * k + 2) * r.1 + (2 * k + 1) * r.2
  set δ := (2 * k + 2) * r.1 - (2 * k + 1) * r.2
  have hγ : γ = ((4 * k + 3) * α - β) / 2 := by simp only [α, β, γ]; ring
  have hδ : δ = (α - (4 * k + 3) * β) / 2 := by simp only [α, β, δ]; ring
  have e1 : Dt k r (Th k) = (2 * (2 * √(2 * k + 2 : ℝ) * √(2 * k + 1 : ℝ))) * (α * γ) := by
    rw [Dt, gg_Th, hh_Th]; ring
  have e2 : Dt k r (-Th k) = (2 * (2 * √(2 * k + 2 : ℝ) * √(2 * k + 1 : ℝ))) * (β * δ) := by
    rw [Dt, gg_mTh]; simp only [hh, gA, gC, Real.sinh_neg, Real.cosh_neg, sinh_Th, cosh_Th]
    have h1 := sqp k; have h2 := sqp' k
    simp only [δ, β]
    linear_combination (2 * √(2 * k + 2 : ℝ) * √(2 * k + 1 : ℝ) * (r.2 - r.1)) *
      ((2 * r.1) * h1 - (2 * r.2) * h2)
  have e3 : BB k r (hypc k (Th k)) * BB k r (hypc k (-Th k)) =
      (2 * √(2 * k + 2 : ℝ) * √(2 * k + 1 : ℝ)) * (2 * √(2 * k + 2 : ℝ) * √(2 * k + 1 : ℝ)) *
        (α * β) := by
    rw [BB_hypc, BB_hypc, gg_Th, gg_mTh]; ring
  have e4 : BB k r (1, -1) * BB k r (1, 1) = 4 * (γ * δ) := by
    simp only [Bf, N1_eq, N2_eq, γ, δ]; ring
  have s2 : sgn (2 : ℝ) = 1 := sgn_pos (by norm_num)
  have s4 : sgn (4 : ℝ) = 1 := sgn_pos (by norm_num)
  have sa : sgn √(2 * k + 2 : ℝ) = 1 := sgn_pos (sqp_pos k)
  have sb : sgn √(2 * k + 1 : ℝ) = 1 := sgn_pos (sqp'_pos k)
  rw [wt, rhoA, rhoP, e1, e2, e3, e4]
  simp only [sgn_mul, s2, s4, sa, sb, one_mul]
  have hne : ¬ (α = 0 ∧ β = 0) := fun ⟨h1, h2⟩ ↦ hr (by
    ext
    · simp only [α, β] at h1 h2; simp; linarith
    · simp only [α, β] at h1 h2; simp; linarith)
  rcases lt_trichotomy α 0 with ha | ha | ha <;> rcases lt_trichotomy β 0 with hb | hb | hb
  · -- α < 0, β < 0: δ > γ
    have := sgn_sub_of_lt (show γ < δ by rw [hγ, hδ]; nlinarith)
    rw [sgn_negv ha, sgn_negv hb]; linarith
  · rw [hb] at hγ hδ
    rw [sgn_negv ha, hb, sgn_zero, sgn_negv (show γ < 0 by rw [hγ]; nlinarith),
      sgn_negv (show δ < 0 by rw [hδ]; linarith)]; norm_num
  · rw [sgn_negv ha, sgn_pos hb, sgn_negv (show γ < 0 by rw [hγ]; nlinarith),
      sgn_negv (show δ < 0 by rw [hδ]; nlinarith)]; norm_num
  · rw [ha] at hγ hδ
    rw [ha, sgn_zero, sgn_negv hb, sgn_pos (show 0 < γ by rw [hγ]; linarith),
      sgn_pos (show 0 < δ by rw [hδ]; nlinarith)]; norm_num
  · exact absurd ⟨ha, hb⟩ hne
  · rw [ha] at hγ hδ
    rw [ha, sgn_zero, sgn_pos hb, sgn_negv (show γ < 0 by rw [hγ]; linarith),
      sgn_negv (show δ < 0 by rw [hδ]; nlinarith)]; norm_num
  · rw [sgn_pos ha, sgn_negv hb, sgn_pos (show 0 < γ by rw [hγ]; nlinarith),
      sgn_pos (show 0 < δ by rw [hδ]; nlinarith)]; norm_num
  · rw [hb] at hγ hδ
    rw [sgn_pos ha, hb, sgn_zero, sgn_pos (show 0 < γ by rw [hγ]; nlinarith),
      sgn_pos (show 0 < δ by rw [hδ]; linarith)]; norm_num
  · have := sgn_sub_of_lt (show δ < γ by rw [hγ, hδ]; nlinarith)
    rw [sgn_pos ha, sgn_pos hb]; linarith

/-! ### `U`, `V` as `K₀`-series, and the classes -/

/-- `U_x(τ) = √v·Σ_r w(r)·(−1)^{n+ν}·K₀(2π|Q(r)|v)·e(Q(r)u)`, `r = x + (n, ν)`, `w = ρ_A + ρ_A^⊥`
(Lemma P237 (c)). -/
def Uk (k : ℕ) (x : ℝ × ℝ) (τ : ℂ) : ℂ :=
  (√τ.im : ℂ) * ∑' n : ℤ × ℤ, ((rhoA k (pt x n) + rhoP k (pt x n) : ℝ) : ℂ) *
    (-1 : ℂ) ^ (n.1 + n.2) * (K0 (2 * π * |QQ k (pt x n)| * τ.im) : ℂ) *
      cexp (2 * π * I * QQ k (pt x n) * τ.re)

/-- `V_x(τ) = √v·Σ_r w(r)·K₀(2π|Q(r)|v)·e(Q(r)u)`. -/
def Vk (k : ℕ) (x : ℝ × ℝ) (τ : ℂ) : ℂ :=
  (√τ.im : ℂ) * ∑' n : ℤ × ℤ, ((rhoA k (pt x n) + rhoP k (pt x n) : ℝ) : ℂ) *
    (K0 (2 * π * |QQ k (pt x n)| * τ.im) : ℂ) * cexp (2 * π * I * QQ k (pt x n) * τ.re)

lemma pt_ne_zero {x : ℝ × ℝ} (h : Crit k x b) (n : ℤ × ℤ) : pt x n ≠ 0 := by
  obtain ⟨ε, hε, hn⟩ := h.hε
  intro h0
  have := hn n
  rw [h0] at this
  simp at this; linarith

lemma Vh_eq_Vk {τ : ℂ} (hτ : 0 < τ.im) (x : ℝ × ℝ) (h1 : Crit k x 0)
    (h2 : Crit k (star' x) 0) : Vh (hypPath k) x τ = Vk k x τ := by
  rw [Vh, Phihat_eq_Phi hτ x 0 h1 (by rwa [star'_zero]), Phi, Vk]
  congr 1
  refine tsum_congr fun n ↦ ?_
  rw [wt_eq _ (pt_ne_zero h1 n)]
  simp only [Bf, Prod.fst_zero, Prod.snd_zero, mul_zero, sub_zero, ofReal_zero, Complex.exp_zero,
    mul_one]
  ring_nf

lemma BB_b0_int (n : ℤ × ℤ) : BB k ((n.1 : ℝ), (n.2 : ℝ)) (b0 k) = ((n.1 - n.2 : ℤ) : ℝ) / 2 := by
  simp only [Bf, b0]; push_cast
  field_simp [(N1_pos k).ne', (N2_pos k).ne']

lemma Uh_eq_Uk {τ : ℂ} (hτ : 0 < τ.im) (x : ℝ × ℝ) (h1 : Crit k x (b0 k))
    (h2 : Crit k (star' x) (star' (b0 k))) : Uh (hypPath k) x τ = Uk k x τ := by
  rw [Uh, Phihat_eq_Phi hτ x (b0 k) h1 h2, Phi, Uk, ← mul_assoc, mul_comm (cexp _), mul_assoc,
    ← tsum_mul_left]
  congr 1
  refine tsum_congr fun n ↦ ?_
  rw [wt_eq _ (pt_ne_zero h1 n)]
  have hB : BB k (pt x n) (b0 k) = BB k x (b0 k) + ((n.1 - n.2 : ℤ) : ℝ) / 2 := by
    rw [pt, Bf_add_left', BB_b0_int]
  have hm : ((-1 : ℂ) ^ (n.1 + n.2) = (-1) ^ (n.1 - n.2)) := by
    rw [show n.1 + n.2 = (n.1 - n.2) + 2 * n.2 by ring, zpow_add₀ (by norm_num), zpow_mul]
    simp
  have hE : cexp (-(2 * π * I * BB k x (b0 k))) * cexp (2 * π * I * BB k (pt x n) (b0 k)) =
      (-1) ^ (n.1 + n.2) := by
    rw [hB, hm, ← cexp_pi_int, ← Complex.exp_add]
    congr 1; push_cast; ring
  rw [← hE]; ring

/-- `(2k + 1)X² ≠ (2k + 2)Y²` for `Y` odd: `(2k + 1)(2k + 2)` is not a square. -/
lemma no_zero_Q {k : ℕ} (X Y : ℤ) (hY : Odd Y) :
    (2 * k + 1 : ℝ) * (X : ℝ) ^ 2 ≠ (2 * k + 2) * (Y : ℝ) ^ 2 := by
  intro h
  have hns : ¬ IsSquare ((2 * k + 1) * (2 * k + 2) : ℕ) := by
    rintro ⟨r, hr⟩
    rcases le_or_gt r (2 * k + 1) with h1 | h1
    · have := Nat.mul_self_le_mul_self h1; nlinarith
    · have h1 : 2 * k + 2 ≤ r := h1
      have := Nat.mul_self_le_mul_self h1; nlinarith
  have hirr := irrational_sqrt_natCast_iff (n := (2 * k + 1) * (2 * k + 2)) |>.2 hns
  have hY0 : (Y : ℝ) ≠ 0 := by
    have : Y ≠ 0 := fun h ↦ by subst h; norm_num at hY
    exact_mod_cast this
  have hsq : √(((2 * k + 1) * (2 * k + 2) : ℕ) : ℝ) * |(Y : ℝ)| = |(2 * k + 1) * (X : ℝ)| := by
    rw [← Real.sqrt_sq_eq_abs, ← Real.sqrt_sq_eq_abs, ← Real.sqrt_mul (by positivity)]
    congr 1; push_cast; linear_combination (2 * (k : ℝ) + 1) * h.symm
  apply hirr.ne_rat (|(2 * k + 1) * (X : ℚ)| / |(Y : ℚ)|)
  push_cast at hsq ⊢
  rw [eq_div_iff (abs_pos.2 hY0).ne', hsq]

lemma odd_sq_ge {Y : ℤ} (hY : Odd Y) : (1 : ℝ) ≤ (Y : ℝ) ^ 2 := by
  have : Y ≠ 0 := fun h ↦ by subst h; norm_num at hY
  have : 1 ≤ Y ^ 2 := by nlinarith [Int.one_le_abs this, sq_abs Y]
  exact_mod_cast this

lemma QQ_ne_of (r : ℝ × ℝ) (X Y : ℤ) (c₁ c₂ : ℝ) (hc₁ : 0 < c₁) (hc₂ : 0 < c₂)
    (h1 : r.1 = X / (c₁ * N1 k)) (h2 : r.2 = Y / (c₂ * N2 k)) (hc : c₁ = c₂) (hY : Odd Y) :
    gA k r ^ 2 ≠ gC k r ^ 2 := by
  intro h
  have hQ : QQ k r = 0 := by rw [QQ_g, h]; ring
  apply no_zero_Q (k := k) X Y hY
  subst hc
  simp only [Qf, h1, h2, N1_eq, N2_eq] at hQ
  field_simp at hQ
  nlinarith [hQ, hc₁]

/-- The hypotheses of the criterion for an odd class `y = (j/(4p), l/(4p′))`. -/
lemma crit_od (j l : ℤ) (hj : Odd j) (hl : Odd l) (b : ℝ × ℝ)
    (hb : ∃ l' : ℤ × ℤ, sig k b = b + ((l'.1 : ℝ), (l'.2 : ℝ)) ∧
      ∃ z : ℤ, BB k (od k j l) ((l'.1 : ℝ), (l'.2 : ℝ)) = z) :
    Crit k (od k j l) b where
  hQ n := QQ_ne_of (pt (od k j l) n) (j + 2 * (4 * k + 4) * n.1) (l + 2 * (4 * k + 2) * n.2) 2 2
    (by norm_num) (by norm_num)
    (by simp only [pt, od, Prod.fst_add, N1_eq]; push_cast; field_simp)
    (by simp only [pt, od, Prod.snd_add, N2_eq]; push_cast; field_simp) rfl
    (by have := hl.add_even (even_two_mul ((4 * k + 2) * n.2)); rwa [← mul_assoc] at this)
  hε := ⟨1 / (2 * N2 k) ^ 2, by have := N2_pos k; positivity, fun n ↦ by
    have hY : Odd (l + 2 * (4 * k + 2) * n.2) := by
      have := hl.add_even (even_two_mul ((4 * k + 2) * n.2)); rwa [← mul_assoc] at this
    have h2 : (pt (od k j l) n).2 = ((l + 2 * (4 * k + 2) * n.2 : ℤ) : ℝ) / (2 * N2 k) := by
      simp only [pt, od, Prod.snd_add, N2_eq]; push_cast; field_simp
    have := odd_sq_ge hY
    have hN := N2_pos k
    rw [h2, div_pow]
    have : 1 / (2 * (N2 k : ℝ)) ^ 2 ≤ ((l + 2 * (4 * k + 2) * n.2 : ℤ) : ℝ) ^ 2 / (2 * N2 k) ^ 2 :=
      div_le_div_of_nonneg_right this (by positivity)
    nlinarith [sq_nonneg (pt (od k j l) n).1]⟩
  hx := by
    obtain ⟨j₀, rfl⟩ := hj; obtain ⟨l₀, rfl⟩ := hl
    refine ⟨(-(j₀ + l₀ + 1), j₀ + l₀ + 1), ?_⟩
    simp only [sig, od, N1_eq, N2_eq]; push_cast
    ext <;> simp <;> field_simp <;> ring
  hb := hb

lemma sig_b0 : sig k (b0 k) = b0 k + ((((-1 : ℤ) : ℝ)), (((1 : ℤ) : ℝ))) := by
  simp only [sig, b0, N1_eq, N2_eq]; push_cast
  ext <;> simp <;> field_simp <;> ring

lemma sig_star_b0 : sig k (star' (b0 k)) = star' (b0 k) + (((0 : ℤ) : ℝ), ((0 : ℤ) : ℝ)) := by
  simp only [sig, b0, star', N1_eq, N2_eq]; push_cast
  ext <;> simp <;> field_simp <;> ring

lemma sig_zero : sig k 0 = 0 + (((0 : ℤ) : ℝ), ((0 : ℤ) : ℝ)) := by
  simp [sig]

lemma BB_zero' (x : ℝ × ℝ) : ∃ z : ℤ, BB k x (((0 : ℤ) : ℝ), ((0 : ℤ) : ℝ)) = z :=
  ⟨0, by simp [Bf]⟩

/-- The hypotheses of the criterion for an even class `a = (α/(2p), β/(2p′))` with `β` odd. -/
lemma crit_ev (α β : ℤ) (hβ : Odd β) (b : ℝ × ℝ)
    (hb : ∃ l' : ℤ × ℤ, sig k b = b + ((l'.1 : ℝ), (l'.2 : ℝ)) ∧
      ∃ z : ℤ, BB k (ev k α β) ((l'.1 : ℝ), (l'.2 : ℝ)) = z) :
    Crit k (ev k α β) b where
  hQ n := QQ_ne_of (pt (ev k α β) n) (α + (4 * k + 4) * n.1) (β + (4 * k + 2) * n.2) 1 1
    (by norm_num) (by norm_num)
    (by simp only [pt, ev, Prod.fst_add, N1_eq]; push_cast; field_simp)
    (by simp only [pt, ev, Prod.snd_add, N2_eq]; push_cast; field_simp) rfl
    (by have := hβ.add_even (even_two_mul ((2 * k + 1) * n.2))
        rwa [← mul_assoc, show (2 : ℤ) * (2 * k + 1) = 4 * k + 2 by ring] at this)
  hε := ⟨1 / (N2 k : ℝ) ^ 2, by have := N2_pos k; positivity, fun n ↦ by
    have hY : Odd (β + (4 * k + 2) * n.2) := by
      have := hβ.add_even (even_two_mul ((2 * k + 1) * n.2))
      rwa [← mul_assoc, show (2 : ℤ) * (2 * k + 1) = 4 * k + 2 by ring] at this
    have h2 : (pt (ev k α β) n).2 = ((β + (4 * k + 2) * n.2 : ℤ) : ℝ) / N2 k := by
      simp only [pt, ev, Prod.snd_add, N2_eq]; push_cast; field_simp
    have := odd_sq_ge hY
    have hN := N2_pos k
    rw [h2, div_pow]
    have : 1 / (N2 k : ℝ) ^ 2 ≤ ((β + (4 * k + 2) * n.2 : ℤ) : ℝ) ^ 2 / (N2 k) ^ 2 :=
      div_le_div_of_nonneg_right this (by positivity)
    nlinarith [sq_nonneg (pt (ev k α β) n).1]⟩
  hx := ⟨(-(α + β), α + β), by
    simp only [sig, ev, N1_eq, N2_eq]; push_cast
    ext <;> simp <;> field_simp <;> ring⟩
  hb := hb

lemma star_ev (α β : ℤ) : star' (ev k α β) = ev k (-α) β := by
  simp only [star', ev]; push_cast; ext <;> simp [neg_div]

/-- **Lemma P237 (e)**: `Û_a = U_a` for the even classes with `β` odd, and `Û_y = U_y`,
`V̂_y = V_y` for every odd class, with `Φ̂` by (2.7) along the hyperbola from `c₁ = c(T)` to
`c₂ = c(−T)`, and `U`, `V` the `K₀`-series with the weights `ρ_A + ρ_A^⊥`. -/
theorem lemmaP237_e_UV :
    (∀ α β : ℤ, Odd β → ∀ τ : ℂ, 0 < τ.im →
      Uh (hypPath k) (ev k α β) τ = Uk k (ev k α β) τ) ∧
    (∀ j l : ℤ, Odd j → Odd l → ∀ τ : ℂ, 0 < τ.im →
      Uh (hypPath k) (od k j l) τ = Uk k (od k j l) τ ∧
        Vh (hypPath k) (od k j l) τ = Vk k (od k j l) τ) := by
  refine ⟨fun α β hβ τ hτ ↦ ?_, fun j l hj hl τ hτ ↦ ?_⟩
  · refine Uh_eq_Uk hτ _ (crit_ev α β hβ _ ⟨(-1, 1), sig_b0, -(α + β), ?_⟩) ?_
    · simp only [Bf, ev, N1_eq, N2_eq]; push_cast
      field_simp [(N1_pos k).ne', (N2_pos k).ne']; ring
    · rw [star_ev]
      exact crit_ev (-α) β hβ _ ⟨(0, 0), sig_star_b0, BB_zero' _⟩
  · have hj' := hj
    obtain ⟨j₀, rfl⟩ := hj'
    obtain ⟨l₀, hl₀⟩ := id hl
    have hs : star' (od k (2 * j₀ + 1) l) = od k (-(2 * j₀ + 1)) l := (od_neg_fst _ _).symm
    refine ⟨Uh_eq_Uk hτ _ (crit_od _ l hj hl _ ⟨(-1, 1), sig_b0, -(j₀ + l₀ + 1), ?_⟩) ?_,
      Vh_eq_Vk hτ _ (crit_od _ l hj hl _ ⟨(0, 0), sig_zero, BB_zero' _⟩) ?_⟩
    · subst hl₀
      simp only [Bf, od, N1_eq, N2_eq]; push_cast
      field_simp [(N1_pos k).ne', (N2_pos k).ne']; ring
    · rw [hs]; exact crit_od _ l hj.neg hl _ ⟨(0, 0), sig_star_b0, BB_zero' _⟩
    · rw [hs]; exact crit_od _ l hj.neg hl _ ⟨(0, 0), sig_zero, BB_zero' _⟩

/-! ### Theorem 219 for the blocks of `U`, `V` -/

/-- Block I: `u_{α,β} = U_a`, `a = (α/(2p), β/(2p′))`, `β = 2b + 1`. -/
def uK (k : ℕ) (α : Fin (2 * k + 2)) (b : Fin k) (τ : ℂ) : ℂ :=
  Uk k (ev k (α : ℕ) (2 * (b : ℕ) + 1)) τ

/-- Block II: `𝔳_{j,l} = V_{j,l} − V_{j,2p′−l}`. -/
def vK (k : ℕ) (i : Fin (2 * k + 2)) (t : Fin k) (τ : ℂ) : ℂ :=
  Vk k (od k (2 * (i : ℕ) + 1) (2 * (t : ℕ) + 1)) τ -
    Vk k (od k (2 * (i : ℕ) + 1) (2 * ((2 * k - (t : ℕ) : ℕ) : ℤ) + 1)) τ

/-- Block III: `𝔴_{j,l} = U_{j,l} − (−1)^{(p′−l)/2}·U_{j,2p′−l}`. -/
def wK (k : ℕ) (i : Fin (2 * k + 2)) (t : Fin k) (τ : ℂ) : ℂ :=
  Uk k (od k (2 * (i : ℕ) + 1) (2 * (t : ℕ) + 1)) τ -
    (-1) ^ (k - (t : ℕ)) * Uk k (od k (2 * (i : ℕ) + 1) (2 * ((2 * k - (t : ℕ) : ℕ) : ℤ) + 1)) τ

lemma odd_2n1 (n : ℕ) : Odd (2 * (n : ℤ) + 1) := ⟨n, rfl⟩

lemma uh_eq_uK {τ : ℂ} (hτ : 0 < τ.im) (α : Fin (2 * k + 2)) (b : Fin k) :
    uh (hypPath k) α b τ = uK k α b τ :=
  lemmaP237_e_UV.1 _ _ (odd_2n1 _) τ hτ

lemma vv_eq_vK {τ : ℂ} (hτ : 0 < τ.im) (i : Fin (2 * k + 2)) (t : Fin k) :
    vv (hypPath k) i t τ = vK k i t τ := by
  rw [vv, vK, (lemmaP237_e_UV.2 _ _ (odd_2n1 _) (odd_2n1 _) τ hτ).2,
    (lemmaP237_e_UV.2 _ _ (odd_2n1 _) (odd_2n1 _) τ hτ).2]

lemma ww_eq_wK {τ : ℂ} (hτ : 0 < τ.im) (i : Fin (2 * k + 2)) (t : Fin k) :
    ww (hypPath k) i t τ = wK k i t τ := by
  rw [ww, wK, (lemmaP237_e_UV.2 _ _ (odd_2n1 _) (odd_2n1 _) τ hτ).1,
    (lemmaP237_e_UV.2 _ _ (odd_2n1 _) (odd_2n1 _) τ hτ).1]

theorem theorem219_a_UV (τ : ℂ) (hτ : 0 < τ.im) (α : Fin (2 * k + 2)) (b : Fin k) :
    uK k α b (-1 / τ) = ∑ i : Fin (2 * k + 2), ∑ t : Fin k,
      (Cmat k (α, b) (i, t) : ℂ) * vK k i t τ := by
  rw [← uh_eq_uK (im_neg_inv_pos τ hτ), theorem219_a_hat _ τ hτ]
  simp only [vv_eq_vK hτ]

theorem theorem219_b_UV (τ : ℂ) (hτ : 0 < τ.im) (i : Fin (2 * k + 2)) (t : Fin k) :
    vK k i t (-1 / τ) = ∑ α : Fin (2 * k + 2), ∑ b : Fin k,
      (Cinv k (i, t) (α, b) : ℂ) * uK k α b τ := by
  rw [← vv_eq_vK (im_neg_inv_pos τ hτ), theorem219_b_hat _ τ hτ]
  simp only [uh_eq_uK hτ]

theorem theorem219_c_UV (τ : ℂ) (hτ : 0 < τ.im) (i : Fin (2 * k + 2)) (t : Fin k) :
    wK k i t (-1 / τ) = ∑ i' : Fin (2 * k + 2), ∑ t' : Fin k,
      (Kmat k (i, t) (i', t') : ℂ) * wK k i' t' τ := by
  rw [← ww_eq_wK (im_neg_inv_pos τ hτ), theorem219_c_hat _ τ hτ]
  simp only [ww_eq_wK hτ]

lemma im_add_one (τ : ℂ) : (τ + 1).im = τ.im := by simp

theorem theorem219_d_UV (τ : ℂ) (hτ : 0 < τ.im) :
    (∀ (α : Fin (2 * k + 2)) (b : Fin k), uK k α b (τ + 1) =
      cexp (2 * π * I * (((α : ℕ) : ℝ) ^ 2 / (4 * (2 * k + 2)) -
        (2 * ((b : ℕ) : ℝ) + 1) ^ 2 / (4 * (2 * k + 1)) : ℝ)) * uK k α b τ) ∧
    (∀ (i : Fin (2 * k + 2)) (t : Fin k),
      let e := cexp (2 * π * I * (((2 * ((i : ℕ) : ℝ) + 1) ^ 2 / (16 * (2 * k + 2)) -
        (2 * ((t : ℕ) : ℝ) + 1) ^ 2 / (16 * (2 * k + 1)) : ℝ)))
      vK k i t (τ + 1) = e * wK k i t τ ∧ wK k i t (τ + 1) = e * vK k i t τ ∧
      vK k i t (τ + 1) + wK k i t (τ + 1) = e * (vK k i t τ + wK k i t τ) ∧
      vK k i t (τ + 1) - wK k i t (τ + 1) = -e * (vK k i t τ - wK k i t τ)) := by
  have h1 : 0 < (τ + 1).im := by rw [im_add_one]; exact hτ
  obtain ⟨d1, d2⟩ := theorem219_d_hat (hypPath k) τ
  refine ⟨fun α b ↦ ?_, fun i t ↦ ?_⟩
  · rw [← uh_eq_uK h1, ← uh_eq_uK hτ]; exact d1 α b
  · simp only [← vv_eq_vK h1, ← vv_eq_vK hτ, ← ww_eq_wK h1, ← ww_eq_wK hτ]; exact d2 i t

/-- `S = [0, C, 0; C⁻¹, 0, 0; 0, 0, K]` on `(u, 𝔳, 𝔴)`. -/
def Smat (k : ℕ) :
    Matrix (((Fin (2 * k + 2) × Fin k) ⊕ (Fin (2 * k + 2) × Fin k)) ⊕ (Fin (2 * k + 2) × Fin k))
      (((Fin (2 * k + 2) × Fin k) ⊕ (Fin (2 * k + 2) × Fin k)) ⊕ (Fin (2 * k + 2) × Fin k)) ℝ :=
  Matrix.fromBlocks (Matrix.fromBlocks 0 (Cmat k) (Cinv k) 0) 0 0 (Kmat k)

lemma Smat_sq : Smat k * Smat k = 1 := by
  simp only [Smat, Matrix.fromBlocks_multiply, Matrix.mul_zero, Matrix.zero_mul, add_zero,
    zero_add, Cmat_mul_Cinv, Cinv_mul_Cmat, Kmat_sq, Matrix.fromBlocks_one]

/-- Block I: `16pp′·Q(r) ≡ 0 (mod 4)` on `a + ℤ²`. -/
lemma freq_even (α β : ℤ) (n : ℤ × ℤ) :
    ∃ z : ℤ, 16 * (2 * k + 2) * (2 * k + 1) * QQ k (pt (ev k α β) n) = 4 * z :=
  ⟨(2 * k + 1) * (α + (4 * k + 4) * n.1) ^ 2 - (2 * k + 2) * (β + (4 * k + 2) * n.2) ^ 2, by
    simp only [Qf, pt, ev, Prod.fst_add, Prod.snd_add, N1_eq, N2_eq]; push_cast
    field_simp; ring⟩

/-- Blocks II, III: `16pp′·Q(r)` is odd on `y + ℤ²`. -/
lemma freq_odd (j l : ℤ) (hj : Odd j) (n : ℤ × ℤ) :
    ∃ z : ℤ, Odd z ∧ 16 * (2 * k + 2) * (2 * k + 1) * QQ k (pt (od k j l) n) = z := by
  refine ⟨(2 * k + 1) * (j + 2 * (4 * k + 4) * n.1) ^ 2 -
    (2 * k + 2) * (l + 2 * (4 * k + 2) * n.2) ^ 2, ?_, ?_⟩
  · have hX : Odd (j + 2 * (4 * k + 4) * n.1) := by
      have := hj.add_even (even_two_mul ((4 * k + 4) * n.1)); rwa [← mul_assoc] at this
    have h1 : Odd ((2 * (k : ℤ) + 1) * (j + 2 * (4 * k + 4) * n.1) ^ 2) :=
      (odd_2n1 k).mul (hX.pow)
    have h2 : Even ((2 * (k : ℤ) + 2) * (l + 2 * (4 * k + 2) * n.2) ^ 2) :=
      ⟨(k + 1) * (l + 2 * (4 * k + 2) * n.2) ^ 2, by ring⟩
    exact h1.sub_even h2
  · simp only [Qf, pt, od, Prod.fst_add, Prod.snd_add, N1_eq, N2_eq]; push_cast
    field_simp; ring

/-- **Lemma P237 (e)**: `Û_a = U_a` for the even classes `a = (α/(2p), β/(2p′))` with `β` odd, and
`Û_y = U_y`, `V̂_y = V_y` for every odd class `y = (j/(4p), l/(4p′))`.

Scope: for every `k`, all integers `α` (the addendum needs `0 ≤ α ≤ p − 1`) and odd `β`, all odd
`j, l`, `τ` in the upper half-plane. `Φ̂` is (2.7) along the hyperbola from `c(−T)` to `c(T)`
(`hypPath`); `U`, `V` are the `K₀`-series of Zwegers' `Φ` (`Uk`, `Vk`) with
`ρ_A(r) = ½(1 − sgn(B(r, c₁)B(r, c₂)))`, `ρ_A^⊥(r) = ½(1 − sgn(B(r, (1, −1))B(r, (1, 1))))` and
`K₀(t) = ∫₀^∞ e^{−t cosh y} dy`. The paper's criterion is not quoted but proved for this path
(`Phihat_eq_Phi`); its hypotheses for the classes include `Q ≠ 0` on the coset, for the even classes
from the irrationality of `√(pp′)`.

[formalises: v209 Lemma P237 (e)] -/
theorem lemmaP237_e_full :
    (∀ α β : ℤ, Odd β → ∀ τ : ℂ, 0 < τ.im →
      Uh (hypPath k) (ev k α β) τ = Uk k (ev k α β) τ) ∧
    (∀ j l : ℤ, Odd j → Odd l → ∀ τ : ℂ, 0 < τ.im →
      Uh (hypPath k) (od k j l) τ = Uk k (od k j l) τ ∧
        Vh (hypPath k) (od k j l) τ = Vk k (od k j l) τ) :=
  lemmaP237_e_UV

/-- **Theorem 219 (a)**: `u(−1/τ) = C·𝔳(τ)`, `C = (2/√(pp′))·C₁ ⊗ C₂`.

Scope: for every `k` and `τ` in the upper half-plane, with `u_{α,β} = U_a`,
`𝔳_{j,l} = V_{j,l} − V_{j,2p′−l}` the `K₀`-series of Zwegers' `Φ` (`uK`, `vK`), through
`Û = U`, `V̂ = V` (Lemma P237 (e)) and Theorem 219 (a) for `Û`, `V̂`.

[formalises: v209 Theorem 219 (a)] -/
theorem theorem219_a (τ : ℂ) (hτ : 0 < τ.im) (α : Fin (2 * k + 2)) (b : Fin k) :
    uK k α b (-1 / τ) = ∑ i : Fin (2 * k + 2), ∑ t : Fin k,
      (Cmat k (α, b) (i, t) : ℂ) * vK k i t τ := theorem219_a_UV τ hτ α b

/-- **Theorem 219 (b)**: the matrix identities and `𝔳(−1/τ) = C⁻¹·u(τ)`.

Scope: for every `k`; the matrices as in `theorem219_b`, the law for `τ` in the upper half-plane
with the blocks of `U`, `V` as in `theorem219_a`.

[formalises: v209 Theorem 219 (b)] -/
theorem theorem219_b_full :
    (C1 k * (C1 k).transpose =
      ((2 * k + 2 : ℝ) / 2) • Matrix.diagonal (fun α ↦ if α = 0 then (2 : ℝ) else 1) ∧
    C2 k * C2 k = ((2 * k + 1 : ℝ) / 4) • (1 : Matrix (Fin k) (Fin k) ℝ) ∧
    Cmat k * Cinv k = 1 ∧ Cinv k * Cmat k = 1) ∧
    ∀ τ : ℂ, 0 < τ.im → ∀ (i : Fin (2 * k + 2)) (t : Fin k),
      vK k i t (-1 / τ) = ∑ α : Fin (2 * k + 2), ∑ b : Fin k,
        (Cinv k (i, t) (α, b) : ℂ) * uK k α b τ :=
  ⟨theorem219_b k, fun τ hτ i t ↦ theorem219_b_UV τ hτ i t⟩

/-- **Theorem 219 (c)**: the matrix identities and `𝔴(−1/τ) = K·𝔴(τ)`.

Scope: for every `k`; the matrices as in `theorem219_c`, the law for `τ` in the upper half-plane
with `𝔴_{j,l} = U_{j,l} − (−1)^{(p′−l)/2}·U_{j,2p′−l}` (`wK`) as in `theorem219_a`.

[formalises: v209 Theorem 219 (c)] -/
theorem theorem219_c_full :
    (K1 k * K1 k = ((2 * k + 2 : ℝ) / 2) • (1 : Matrix _ _ ℝ) ∧ (K2 k).transpose = K2 k ∧
    K2 k * K2 k = ((2 * k + 1 : ℝ) / 2) • (1 : Matrix (Fin k) (Fin k) ℝ) ∧ Kmat k * Kmat k = 1) ∧
    ∀ τ : ℂ, 0 < τ.im → ∀ (i : Fin (2 * k + 2)) (t : Fin k),
      wK k i t (-1 / τ) = ∑ i' : Fin (2 * k + 2), ∑ t' : Fin k,
        (Kmat k (i, t) (i', t') : ℂ) * wK k i' t' τ :=
  ⟨theorem219_c k, fun τ hτ i t ↦ theorem219_c_UV τ hτ i t⟩

/-- **Theorem 219 (d)**: `u_{α,β}(τ + 1) = e(α²/(4p) − β²/(4p′))·u_{α,β}(τ)`,
`𝔳_{j,l}(τ + 1) = e(j²/(16p) − l²/(16p′))·𝔴_{j,l}(τ)`,
`𝔴_{j,l}(τ + 1) = e(j²/(16p) − l²/(16p′))·𝔳_{j,l}(τ)`, and `𝔳 ± 𝔴` are multiplied by `±e(…)`.

Scope: for every `k` and `τ` in the upper half-plane, the blocks as in `theorem219_a`.

[formalises: v209 Theorem 219 (d)] -/
theorem theorem219_d (τ : ℂ) (hτ : 0 < τ.im) :
    (∀ (α : Fin (2 * k + 2)) (b : Fin k), uK k α b (τ + 1) =
      cexp (2 * π * I * (((α : ℕ) : ℝ) ^ 2 / (4 * (2 * k + 2)) -
        (2 * ((b : ℕ) : ℝ) + 1) ^ 2 / (4 * (2 * k + 1)) : ℝ)) * uK k α b τ) ∧
    (∀ (i : Fin (2 * k + 2)) (t : Fin k),
      let e := cexp (2 * π * I * (((2 * ((i : ℕ) : ℝ) + 1) ^ 2 / (16 * (2 * k + 2)) -
        (2 * ((t : ℕ) : ℝ) + 1) ^ 2 / (16 * (2 * k + 1)) : ℝ)))
      vK k i t (τ + 1) = e * wK k i t τ ∧ wK k i t (τ + 1) = e * vK k i t τ ∧
      vK k i t (τ + 1) + wK k i t (τ + 1) = e * (vK k i t τ + wK k i t τ) ∧
      vK k i t (τ + 1) - wK k i t (τ + 1) = -e * (vK k i t τ - wK k i t τ)) :=
  theorem219_d_UV τ hτ

/-- **Theorem 219 (e)**: `S² = 1` for `S = [0, C, 0; C⁻¹, 0, 0; 0, 0, K]`, and the frequencies `m`
of the components satisfy `16pp′·m ≡ 0 (mod 4)` in block I and `16pp′·m` odd in blocks II, III.

Scope: for every `k`; the components are the `K₀`-series `Uk`, `Vk` by definition, and their
frequencies are the `Q(r)`, `r` in the coset; block I for all integers `α`, `β`, blocks II, III for
`j` odd and every `l`.

[formalises: v209 Theorem 219 (e)] -/
theorem theorem219_e :
    Smat k * Smat k = 1 ∧
    (∀ (α β : ℤ) (n : ℤ × ℤ),
      ∃ z : ℤ, 16 * (2 * k + 2) * (2 * k + 1) * QQ k (pt (ev k α β) n) = 4 * z) ∧
    (∀ (j l : ℤ), Odd j → ∀ n : ℤ × ℤ,
      ∃ z : ℤ, Odd z ∧ 16 * (2 * k + 2) * (2 * k + 1) * QQ k (pt (od k j l) n) = z) :=
  ⟨Smat_sq, freq_even, freq_odd⟩

/-- **Theorem 219**, (a)–(e).

Scope: as in its parts: for every `k`, the blocks of the `K₀`-series `U`, `V` of Zwegers' `Φ`,
`τ` in the upper half-plane.

[formalises: v209 Theorem 219] -/
theorem theorem219 :
    (∀ τ : ℂ, 0 < τ.im → ∀ (α : Fin (2 * k + 2)) (b : Fin k),
      uK k α b (-1 / τ) = ∑ i : Fin (2 * k + 2), ∑ t : Fin k,
        (Cmat k (α, b) (i, t) : ℂ) * vK k i t τ) ∧
    ((C1 k * (C1 k).transpose =
      ((2 * k + 2 : ℝ) / 2) • Matrix.diagonal (fun α ↦ if α = 0 then (2 : ℝ) else 1) ∧
    C2 k * C2 k = ((2 * k + 1 : ℝ) / 4) • (1 : Matrix (Fin k) (Fin k) ℝ) ∧
    Cmat k * Cinv k = 1 ∧ Cinv k * Cmat k = 1) ∧
    ∀ τ : ℂ, 0 < τ.im → ∀ (i : Fin (2 * k + 2)) (t : Fin k),
      vK k i t (-1 / τ) = ∑ α : Fin (2 * k + 2), ∑ b : Fin k,
        (Cinv k (i, t) (α, b) : ℂ) * uK k α b τ) ∧
    ((K1 k * K1 k = ((2 * k + 2 : ℝ) / 2) • (1 : Matrix _ _ ℝ) ∧ (K2 k).transpose = K2 k ∧
    K2 k * K2 k = ((2 * k + 1 : ℝ) / 2) • (1 : Matrix (Fin k) (Fin k) ℝ) ∧ Kmat k * Kmat k = 1) ∧
    ∀ τ : ℂ, 0 < τ.im → ∀ (i : Fin (2 * k + 2)) (t : Fin k),
      wK k i t (-1 / τ) = ∑ i' : Fin (2 * k + 2), ∑ t' : Fin k,
        (Kmat k (i, t) (i', t') : ℂ) * wK k i' t' τ) ∧
    (∀ τ : ℂ, 0 < τ.im →
    (∀ (α : Fin (2 * k + 2)) (b : Fin k), uK k α b (τ + 1) =
      cexp (2 * π * I * (((α : ℕ) : ℝ) ^ 2 / (4 * (2 * k + 2)) -
        (2 * ((b : ℕ) : ℝ) + 1) ^ 2 / (4 * (2 * k + 1)) : ℝ)) * uK k α b τ) ∧
    (∀ (i : Fin (2 * k + 2)) (t : Fin k),
      let e := cexp (2 * π * I * (((2 * ((i : ℕ) : ℝ) + 1) ^ 2 / (16 * (2 * k + 2)) -
        (2 * ((t : ℕ) : ℝ) + 1) ^ 2 / (16 * (2 * k + 1)) : ℝ)))
      vK k i t (τ + 1) = e * wK k i t τ ∧ wK k i t (τ + 1) = e * vK k i t τ ∧
      vK k i t (τ + 1) + wK k i t (τ + 1) = e * (vK k i t τ + wK k i t τ) ∧
      vK k i t (τ + 1) - wK k i t (τ + 1) = -e * (vK k i t τ - wK k i t τ))) ∧
    (Smat k * Smat k = 1 ∧
    (∀ (α β : ℤ) (n : ℤ × ℤ),
      ∃ z : ℤ, 16 * (2 * k + 2) * (2 * k + 1) * QQ k (pt (ev k α β) n) = 4 * z) ∧
    (∀ (j l : ℤ), Odd j → ∀ n : ℤ × ℤ,
      ∃ z : ℤ, Odd z ∧ 16 * (2 * k + 2) * (2 * k + 1) * QQ k (pt (od k j l) n) = z)) :=
  ⟨theorem219_a, theorem219_b_full, theorem219_c_full, theorem219_d, theorem219_e⟩

end MockTheta.V209

end

end
