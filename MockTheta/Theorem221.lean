module

public import MockTheta.LemmaP243
public import Mathlib.Analysis.SpecialFunctions.Stirling
public import Mathlib.Analysis.Complex.CauchyIntegral
public import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Tactic

/-!
# v210: Theorem 221, the arc integral at `q = 1` and the cut series

With `t_n = (V/(4n))^{1/2}` and `J(n) = ⌊ρ/t_n⌋`:
`M*(n) = M_{J(n)}(n) + O(n^{3/2}e^{c₁√n})`, `c₁ = √V/2 + A₀/√V`, where `M*(n)` is the integral of
`g₁(τ)e^{nτ}/(2πi)` along the segment `𝔖` from `t_n(1 − iλ)` to `t_n(1 + iλ)` and
`M_J(n) = (2/√5)^{1/2}Σ_{j<J} a_jB_j(A₀, n)`, `B_j(A, n) = (1/2πi)∮ e^{A/τ+nτ}τ^j dτ`.

`M_J(n)` is the integral of `S_J(τ)e^{nτ}/(2πi)` over the circle `|τ| = 4t_n` (the radius of `B_j`
is moved by Cauchy's theorem on an annulus); the circle splits into `𝔖` and the arc `𝔄`, through a
primitive on a disc in `Re τ > 0` for the part to the right of `𝔖`. On `𝔖`, `|σ| ≤ 1`, Lemma
P243 (b) with `𝔐_J` bounded at its end points (log-convexity of `Γ`, Stirling); on `𝔖`,
`|σ| ≥ 1`, Lemma P242 (b) for `g₁` and Lemma P243 (a) for `S_J`; on `𝔄`, Lemma P243 (a). Every
bound is `Ct^{−3}e^{A₀/(2t)}e^{nt}`, and `A₀/(2t_n) + nt_n = c₁√n`.
-/

@[expose] public section

open Complex Real Set Filter Topology MeasureTheory Metric
open scoped Interval

noncomputable section

namespace MockTheta.V210

/-! ### Continuity of `g₁` -/

lemma continuousOn_gc {t0 : ℝ} (ht0 : 0 < t0) :
    ContinuousOn (V189.gc 1) {τ : ℂ | t0 < τ.re} := by
  set r0 := Real.exp (-2 * t0)
  have hr0 : r0 < 1 := by
    simp only [r0]; rw [← Real.exp_zero]; exact Real.exp_lt_exp.2 (by linarith)
  have hr00 : 0 ≤ r0 := (Real.exp_pos _).le
  set K := Real.exp (r0 / (1 - r0) ^ 2)
  have hterm : ∀ (n : ℕ) (τ : ℂ), τ ∈ {τ : ℂ | t0 < τ.re} →
      ‖(1 : ℂ) ^ n * cexp (-τ * ((n : ℂ) * (n + 1) / 2)) / V189.pochQ (cexp (-2 * τ)) n‖ ≤
        K * Real.exp (-t0 / 2) ^ n := by
    intro n τ hτ
    have hτ' : t0 < τ.re := hτ
    have hQ : ‖cexp (-2 * τ)‖ < 1 := V189.norm_Q_lt (by linarith)
    have hQr : ‖cexp (-2 * τ)‖ ≤ r0 := by
      rw [Complex.norm_exp]; simp only [r0]
      exact Real.exp_le_exp.2 (by simp; linarith)
    rw [one_pow, one_mul, div_eq_mul_inv, norm_mul]
    have h1 : ‖cexp (-τ * ((n : ℂ) * (n + 1) / 2))‖ ≤ Real.exp (-t0 / 2) ^ n := by
      rw [Complex.norm_exp, ← Real.exp_nat_mul]
      refine Real.exp_le_exp.2 ?_
      have : (-τ * ((n : ℂ) * (n + 1) / 2)).re = -τ.re * ((n : ℝ) * (n + 1) / 2) := by
        simp [mul_re]
      rw [this]
      have hn : (n : ℝ) / 2 ≤ (n : ℝ) * (n + 1) / 2 := by
        have : (0 : ℝ) ≤ n := Nat.cast_nonneg n
        nlinarith
      nlinarith
    have h2 : ‖(V189.pochQ (cexp (-2 * τ)) n)⁻¹‖ ≤ K := by
      refine (V189.norm_inv_pochQ_le hQ n).trans (Real.exp_le_exp.2 ?_)
      have hn0 := norm_nonneg (cexp (-2 * τ))
      have hd : (1 - r0) ^ 2 ≤ (1 - ‖cexp (-2 * τ)‖) ^ 2 := by
        apply pow_le_pow_left₀ (by linarith); linarith
      exact div_le_div₀ hr00 hQr (by nlinarith) hd
    calc _ ≤ Real.exp (-t0 / 2) ^ n * K := mul_le_mul h1 h2 (norm_nonneg _) (by positivity)
      _ = _ := by ring
  have hs : Summable fun n : ℕ ↦ K * Real.exp (-t0 / 2) ^ n :=
    (summable_geometric_of_lt_one (Real.exp_pos _).le (by
      rw [← Real.exp_zero]; exact Real.exp_lt_exp.2 (by linarith))).mul_left _
  have hc : ∀ n : ℕ, ContinuousOn (fun τ : ℂ ↦ (1 : ℂ) ^ n * cexp (-τ * ((n : ℂ) * (n + 1) / 2)) /
      V189.pochQ (cexp (-2 * τ)) n) {τ : ℂ | t0 < τ.re} := by
    intro n
    refine ContinuousOn.div (by fun_prop) ?_ fun τ hτ ↦ V189.pochQ_ne
      (V189.norm_Q_lt (by have : t0 < τ.re := hτ; linarith)) n
    unfold V189.pochQ
    exact (continuous_finsetProd _ fun k _ ↦ by fun_prop).continuousOn
  have := continuousOn_tsum hc hs hterm
  exact this.congr fun τ _ ↦ rfl

/-! ### A Stirling bound for `Γ` on the reals -/

lemma gamma_le_fact {y : ℝ} {m : ℕ} (hm1 : 1 ≤ m) (hmy : (m : ℝ) ≤ y) (hym : y < m + 1) :
    Real.Gamma y ≤ m.factorial := by
  have hGm : Real.Gamma m ≤ m.factorial := by
    obtain ⟨k, rfl⟩ : ∃ k, m = k + 1 := ⟨m - 1, by omega⟩
    rw [Nat.cast_succ, Real.Gamma_nat_eq_factorial]
    exact_mod_cast Nat.factorial_le (Nat.le_succ k)
  have hm0 : (0 : ℝ) < m := by exact_mod_cast hm1
  rcases eq_or_lt_of_le hmy with h | h
  · rw [← h]; exact hGm
  · have hG1 : Real.Gamma ((m : ℝ) + 1) = m.factorial := Real.Gamma_nat_eq_factorial m
    have hconv := Real.Gamma_mul_add_mul_le_rpow_Gamma_mul_rpow_Gamma (s := (m : ℝ))
      (t := (m : ℝ) + 1) hm0 (by linarith) (a := m + 1 - y) (b := y - m) (by linarith)
      (by linarith) (by ring)
    rw [show ((m : ℝ) + 1 - y) * m + (y - m) * (m + 1) = y by ring, hG1] at hconv
    refine hconv.trans ?_
    have hGp : 0 < Real.Gamma m := Real.Gamma_pos_of_pos hm0
    calc Real.Gamma m ^ ((m : ℝ) + 1 - y) * (m.factorial : ℝ) ^ (y - m)
        ≤ (m.factorial : ℝ) ^ ((m : ℝ) + 1 - y) * (m.factorial : ℝ) ^ (y - m) := by
          gcongr
      _ = m.factorial := by
          rw [← Real.rpow_add (by positivity), show (m : ℝ) + 1 - y + (y - m) = 1 by ring,
            Real.rpow_one]

lemma fact_stirling {m : ℕ} (hm : 1 ≤ m) :
    (m.factorial : ℝ) ≤ Real.exp 1 * √m * Real.exp (m * Real.log m - m) := by
  have h := Stirling.stirlingSeq'_antitone (Nat.zero_le (m - 1))
  simp only [Function.comp_apply, Nat.succ_eq_add_one, zero_add,
    Nat.sub_add_cancel hm, Stirling.stirlingSeq_one] at h
  have hm0 : (0 : ℝ) < m := by exact_mod_cast hm
  unfold Stirling.stirlingSeq at h
  have hp : 0 < √(2 * (m : ℝ)) * ((m : ℝ) / Real.exp 1) ^ m := by positivity
  rw [div_le_iff₀ hp] at h
  have he : ((m : ℝ) / Real.exp 1) ^ m = Real.exp (m * Real.log m - m) := by
    rw [div_pow, ← Real.exp_nat_mul, mul_one, Real.exp_sub, Real.exp_nat_mul, Real.exp_log hm0]
  rw [he] at h
  refine h.trans (le_of_eq ?_)
  rw [Real.sqrt_mul (by norm_num)]
  have : √(2 : ℝ) ≠ 0 := by positivity
  field_simp

/-- `Γ(x + ½) ≤ e³(x + ½)²e^{x ln x − x}` for `x ≥ ½`. -/
lemma gamma_stirling {x : ℝ} (hx : 1 / 2 ≤ x) :
    Real.Gamma (x + 1 / 2) ≤ Real.exp 3 * (x + 1 / 2) ^ 2 * Real.exp (x * Real.log x - x) := by
  set y := x + 1 / 2 with hyx
  have hy1 : 1 ≤ y := by simp only [y]; linarith
  have hx0 : 0 < x := by linarith
  set m := ⌊y⌋₊
  have hm1 : 1 ≤ m := Nat.le_floor (by exact_mod_cast hy1)
  have hmy : (m : ℝ) ≤ y := Nat.floor_le (by linarith)
  have hym : y < m + 1 := Nat.lt_floor_add_one y
  have hm0 : (0 : ℝ) < m := by exact_mod_cast hm1
  have hm1' : (1 : ℝ) ≤ m := by exact_mod_cast hm1
  have hG := (gamma_le_fact hm1 hmy hym).trans (fact_stirling hm1)
  -- the exponent
  have hlogm : Real.log m ≤ Real.log y := Real.log_le_log hm0 hmy
  have hlogy0 : 0 ≤ Real.log y := Real.log_nonneg hy1
  have hlogm0 : 0 ≤ Real.log m := Real.log_nonneg hm1'
  have hly : Real.log y ≤ Real.log x + 1 / (2 * x) := by
    have : y = x * (1 + 1 / (2 * x)) := by simp only [y]; field_simp
    rw [this, Real.log_mul hx0.ne' (by positivity)]
    have := Real.log_le_sub_one_of_pos (show 0 < 1 + 1 / (2 * x) by positivity)
    linarith
  have hx4 : 1 / (4 * x) ≤ 1 / 2 := by rw [div_le_div_iff₀ (by positivity) (by norm_num)]; linarith
  have hlx : Real.log x / 2 ≤ Real.log y := by
    rcases le_or_gt 0 (Real.log x) with h | h
    · have : Real.log x ≤ Real.log y := Real.log_le_log hx0 (by simp only [y]; linarith)
      linarith
    · linarith
  have hexp : (m : ℝ) * Real.log m - m ≤ (x * Real.log x - x) + Real.log y + 3 / 2 := by
    have h1 : (m : ℝ) * Real.log m ≤ y * Real.log y :=
      (mul_le_mul_of_nonneg_left hlogm hm0.le).trans (mul_le_mul_of_nonneg_right hmy hlogy0)
    have h2 : y * Real.log y ≤ y * (Real.log x + 1 / (2 * x)) :=
      mul_le_mul_of_nonneg_left hly (by linarith)
    have h3 : y * (Real.log x + 1 / (2 * x)) = x * Real.log x + Real.log x / 2 + 1 / 2 +
        1 / (4 * x) := by simp only [y]; field_simp; ring
    linarith
  have hsq : √(m : ℝ) ≤ y := (Real.sqrt_le_sqrt hmy).trans (by
    rw [Real.sqrt_le_left (by linarith)]; nlinarith)
  calc Real.Gamma y ≤ Real.exp 1 * √m * Real.exp (m * Real.log m - m) := hG
    _ ≤ Real.exp 1 * y * Real.exp ((x * Real.log x - x) + Real.log y + 3 / 2) := by
        gcongr
    _ = Real.exp 1 * y * (Real.exp (x * Real.log x - x) * y * Real.exp (3 / 2)) := by
        rw [Real.exp_add, Real.exp_add, Real.exp_log (by linarith)]
    _ = Real.exp 1 * Real.exp (3 / 2) * y ^ 2 * Real.exp (x * Real.log x - x) := by ring
    _ ≤ Real.exp 3 * y ^ 2 * Real.exp (x * Real.log x - x) := by
        gcongr
        rw [← Real.exp_add]; exact Real.exp_le_exp.2 (by norm_num)


/-! ### The closed path: the segment `𝔖` and the arc `𝔄` of `|τ| = 4t` -/

/-- `θ₀ = arccos(1/4)`: `4t·e^{±iθ₀} = t(1 ± iλ)`. -/
def th0 : ℝ := Real.arccos (1 / 4)

lemma cos_th0 : Real.cos th0 = 1 / 4 := Real.cos_arccos (by norm_num) (by norm_num)

lemma sin_th0 : Real.sin th0 = lamB / 4 := by
  rw [th0, Real.sin_arccos, lamB]
  rw [show (1 : ℝ) - (1 / 4) ^ 2 = 15 / 16 by norm_num, Real.sqrt_div' _ (by norm_num : (0:ℝ) ≤ 16),
    show (16 : ℝ) = 4 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]

lemma th0_nonneg : 0 ≤ th0 := Real.arccos_nonneg _

lemma th0_le_pi : th0 ≤ π := Real.arccos_le_pi _

lemma circleMap_th0_pos (t : ℝ) : circleMap 0 (4 * t) th0 = (t : ℂ) * (1 + lamB * I) := by
  rw [circleMap, zero_add, Complex.exp_mul_I, ← ofReal_cos, ← ofReal_sin, cos_th0, sin_th0]
  push_cast; ring

lemma circleMap_th0_neg (t : ℝ) :
    circleMap 0 (4 * t) (-th0) = (t : ℂ) * (1 + (-lamB : ℝ) * I) := by
  rw [circleMap, zero_add, ofReal_neg, Complex.exp_mul_I, ← ofReal_neg, ← ofReal_cos, ← ofReal_sin,
    Real.cos_neg, Real.sin_neg, cos_th0, sin_th0]
  push_cast; ring

/-- The disc `|z − 100t| < 99.5t` in `Re z > 0`. -/
def Dt (t : ℝ) : Set ℂ := ball ((100 * t : ℝ) : ℂ) (99.5 * t)

lemma Dt_re {t : ℝ} {z : ℂ} (hz : z ∈ Dt t) : 0 < z.re := by
  rw [Dt, mem_ball, dist_eq_norm] at hz
  have h := Complex.abs_re_le_norm (z - ((100 * t : ℝ) : ℂ))
  rw [sub_re, ofReal_re] at h
  have : 0 < t := by
    by_contra h'; push Not at h'
    have : 99.5 * t ≤ 0 := by linarith
    linarith [norm_nonneg (z - ((100 * t : ℝ) : ℂ))]
  have := abs_lt.1 (h.trans_lt hz)
  linarith

lemma mem_Dt {t : ℝ} (ht : 0 < t) {z : ℂ} (h1 : ‖z‖ ≤ 4 * t) (h2 : t ≤ z.re) : z ∈ Dt t := by
  rw [Dt, mem_ball, dist_eq_norm]
  have hsq : ‖z - ((100 * t : ℝ) : ℂ)‖ ^ 2 = ‖z‖ ^ 2 - 200 * t * z.re + 10000 * t ^ 2 := by
    rw [Complex.sq_norm, Complex.sq_norm, normSq_apply, normSq_apply]
    simp only [sub_re, sub_im, ofReal_re, ofReal_im, sub_zero]; ring
  have h3 : ‖z - ((100 * t : ℝ) : ℂ)‖ ^ 2 < (99.5 * t) ^ 2 := by
    rw [hsq]; nlinarith [norm_nonneg z]
  exact lt_of_pow_lt_pow_left₀ 2 (by positivity) h3

lemma seg_mem_Dt {t σ : ℝ} (ht : 0 < t) (hσ : |σ| ≤ lamB) :
    (t : ℂ) * (1 + σ * I) ∈ Dt t := by
  refine mem_Dt ht ?_ (by simp)
  rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg ht.le]
  have h15 := sq_le_15 hσ
  have hn : ‖(1 : ℂ) + σ * I‖ ^ 2 = 1 + σ ^ 2 := by
    rw [Complex.sq_norm, normSq_apply]; simp; ring
  have : ‖(1 : ℂ) + σ * I‖ ≤ 4 := by nlinarith [norm_nonneg ((1 : ℂ) + σ * I)]
  nlinarith

lemma arc_mem_Dt {t θ : ℝ} (ht : 0 < t) (hθ : |θ| ≤ th0) : circleMap 0 (4 * t) θ ∈ Dt t := by
  refine mem_Dt ht ?_ ?_
  · rw [norm_circleMap_zero, abs_of_pos (by linarith)]
  · rw [circleMap, zero_add, Complex.exp_mul_I, ← ofReal_cos, ← ofReal_sin]
    simp only [mul_re, ofReal_re, ofReal_im, add_re, add_im, mul_im, I_re, I_im]
    have hc : 1 / 4 ≤ Real.cos θ := by
      rw [← Real.cos_abs, ← cos_th0]
      exact Real.cos_le_cos_of_nonneg_of_le_pi (abs_nonneg θ) th0_le_pi hθ
    nlinarith

/-- `∮_{|τ|=4t} f = ∫_𝔖 f + ∫_𝔄 f` for `f` holomorphic on `Re τ > 0` and continuous on the
circle. -/
lemma circle_split {f : ℂ → ℂ} {t : ℝ} (ht : 0 < t) (hd : DifferentiableOn ℂ f {z | 0 < z.re})
    (hc : ContinuousOn f (sphere 0 (4 * t))) :
    (∮ z in C(0, 4 * t), f z) =
      (∫ σ in (-lamB)..lamB, f ((t : ℂ) * (1 + σ * I)) * ((t : ℂ) * I)) +
        ∫ θ in th0..(2 * π - th0), (circleMap 0 (4 * t) θ * I) * f (circleMap 0 (4 * t) θ) := by
  set g : ℝ → ℂ := fun θ ↦ deriv (circleMap 0 (4 * t)) θ • f (circleMap 0 (4 * t) θ)
  have hR : 0 ≤ 4 * t := by linarith
  have hgc : Continuous g := by
    simp only [g, deriv_circleMap, smul_eq_mul]
    exact (continuous_circleMap 0 (4 * t)).mul continuous_const |>.mul
      (hc.comp_continuous (continuous_circleMap 0 (4 * t)) fun θ ↦ circleMap_mem_sphere 0 hR θ)
  have hper : Function.Periodic g (2 * π) := fun θ ↦ by
    simp only [g, deriv_circleMap, periodic_circleMap 0 (4 * t) θ]
  have h1 : (∮ z in C(0, 4 * t), f z) = ∫ θ in (-th0)..(-th0 + 2 * π), g θ := by
    rw [circleIntegral]
    have := hper.intervalIntegral_add_eq 0 (-th0)
    rw [zero_add] at this
    exact this
  have hgi : ∀ a b : ℝ, IntervalIntegrable g volume a b := fun a b ↦ hgc.intervalIntegrable a b
  rw [h1, ← intervalIntegral.integral_add_adjacent_intervals (hgi _ th0) (hgi _ _),
    show -th0 + 2 * π = 2 * π - th0 by ring]
  congr 1
  · -- the right arc equals the segment, through a primitive on `Dt t`
    obtain ⟨P, hP⟩ := (hd.mono fun z hz ↦ Dt_re hz : DifferentiableOn ℂ f (Dt t)).isExactOn_ball
    have harc : ∫ θ in (-th0)..th0, g θ = P (circleMap 0 (4 * t) th0) -
        P (circleMap 0 (4 * t) (-th0)) := by
      refine intervalIntegral.integral_eq_sub_of_hasDerivAt
        (f := fun θ ↦ P (circleMap 0 (4 * t) θ)) (fun θ hθ ↦ ?_) (hgi _ _)
      have hθ' : |θ| ≤ th0 := by
        rw [uIcc_of_le (by linarith [th0_nonneg])] at hθ; exact abs_le.2 hθ
      have h := (hP _ (arc_mem_Dt ht hθ')).comp θ (hasDerivAt_circleMap 0 (4 * t) θ)
      simp only [g, deriv_circleMap, smul_eq_mul]
      exact h.congr_deriv (by ring)
    have hseg : ∫ σ in (-lamB)..lamB, f ((t : ℂ) * (1 + σ * I)) * ((t : ℂ) * I) =
        P ((t : ℂ) * (1 + lamB * I)) - P ((t : ℂ) * (1 + (-lamB : ℝ) * I)) := by
      have hl : 0 ≤ lamB := Real.sqrt_nonneg _
      have hmem : ∀ σ ∈ [[-lamB, lamB]], (t : ℂ) * (1 + σ * I) ∈ Dt t := fun σ hσ ↦ by
        rw [uIcc_of_le (by linarith)] at hσ; exact seg_mem_Dt ht (abs_le.2 hσ)
      refine intervalIntegral.integral_eq_sub_of_hasDerivAt
        (f := fun σ : ℝ ↦ P ((t : ℂ) * (1 + (σ : ℂ) * I))) (fun σ hσ ↦ ?_) ?_
      · have hl : HasDerivAt (fun σ : ℝ ↦ (t : ℂ) * (1 + (σ : ℂ) * I)) ((t : ℂ) * I) σ := by
          have := ((hasDerivAt_id (σ : ℂ)).mul_const I).const_add 1 |>.const_mul (t : ℂ)
          simpa using this.comp_ofReal
        exact (hP _ (hmem σ hσ)).comp σ hl
      · refine ContinuousOn.intervalIntegrable fun σ hσ ↦ ?_
        have hfz : ContinuousAt f ((t : ℂ) * (1 + σ * I)) :=
          (hd.differentiableAt ((isOpen_lt continuous_const continuous_re).mem_nhds
            (Dt_re (hmem σ hσ)))).continuousAt
        exact ((hfz.comp (f := fun σ : ℝ ↦ (t : ℂ) * (1 + (σ : ℂ) * I))
          (by fun_prop)).mul continuousAt_const).continuousWithinAt
    rw [harc, hseg, circleMap_th0_pos, circleMap_th0_neg]
  · simp only [g, deriv_circleMap, smul_eq_mul]


/-! ### The definitions of Theorem 221 -/

/-- `t_n = (V/(4n))^{1/2}`. -/
def tn (V n : ℝ) : ℝ := √(V / (4 * n))

/-- `J(n) = ⌊ρ/t_n⌋`. -/
def Jn (V n : ℝ) : ℕ := ⌊rhoB / tn V n⌋₊

/-- `B_j(A, n) = (1/2πi)∮ e^{A/τ+nτ}τ^j dτ`, on the circle `|τ| = 1`. -/
def Bj (A : ℂ) (n : ℝ) (j : ℕ) : ℂ :=
  (2 * π * I)⁻¹ * ∮ z in C(0, 1), cexp (A / z + n * z) * z ^ j

/-- `M_J(n) = (2/√5)^{1/2}Σ_{j<J} a_jB_j(A₀, n)`. -/
def MJn (J : ℕ) (n : ℝ) : ℂ :=
  ((√(2 / √5) : ℝ) : ℂ) * ∑ j ∈ Finset.range J, V190.aP j * Bj A0 n j

/-- `S_J(τ)e^{nτ}`, `S_J(τ) = (2/√5)^{1/2}e^{A₀/τ}Σ_{j<J} a_jτ^j`. -/
def SJe (J : ℕ) (n : ℝ) (z : ℂ) : ℂ :=
  ((√(2 / √5) : ℝ) : ℂ) * cexp (A0 / z) * (∑ j ∈ Finset.range J, V190.aP j * z ^ j) *
    cexp (n * z)

/-- `M*(n) = (1/2πi)∫ g₁(τ)e^{nτ}dτ` on the segment from `t_n(1 − iλ)` to `t_n(1 + iλ)`. -/
def Mstar (V n : ℝ) : ℂ :=
  (2 * π * I)⁻¹ * ∫ σ in (-lamB)..lamB, V189.gc 1 ((tn V n : ℂ) * (1 + σ * I)) *
    cexp (n * ((tn V n : ℂ) * (1 + σ * I))) * ((tn V n : ℂ) * I)

lemma differentiableOn_Bj_integrand (A : ℂ) (n : ℝ) (j : ℕ) :
    DifferentiableOn ℂ (fun z : ℂ ↦ cexp (A / z + n * z) * z ^ j) {0}ᶜ := by
  intro z hz
  have hz0 : z ≠ 0 := hz
  exact (((differentiableAt_const _).div differentiableAt_id hz0).add
    ((differentiableAt_const _).mul differentiableAt_id)).cexp.mul
    (differentiableAt_id.pow j) |>.differentiableWithinAt

/-- The radius in `B_j` is arbitrary. -/
lemma Bj_radius (A : ℂ) (n : ℝ) (j : ℕ) {R : ℝ} (hR : 0 < R) :
    (∮ z in C(0, R), cexp (A / z + n * z) * z ^ j) = 2 * π * I * Bj A n j := by
  have h2 : (2 * π * I : ℂ) ≠ 0 := by
    simp [Real.pi_ne_zero, I_ne_zero]
  rw [Bj, mul_inv_cancel_left₀ h2]
  have hd := differentiableOn_Bj_integrand A n j
  have hcont : ∀ r : ℝ, 0 < r → ContinuousOn (fun z : ℂ ↦ cexp (A / z + n * z) * z ^ j)
      (closedBall 0 (max R 1) \ ball 0 r) := fun r hr ↦ hd.continuousOn.mono fun z hz ↦ by
    have : r ≤ ‖z‖ := by simpa using hz.2
    intro h; rw [Set.mem_singleton_iff] at h; rw [h, norm_zero] at this; linarith
  have hdiff : ∀ r : ℝ, 0 < r → ∀ z ∈ (ball (0 : ℂ) (max R 1) \ closedBall 0 r) \ ∅,
      DifferentiableAt ℂ (fun z : ℂ ↦ cexp (A / z + n * z) * z ^ j) z := fun r hr z hz ↦ by
    have : r < ‖z‖ := by simpa using hz.1.2
    exact hd.differentiableAt (isOpen_compl_singleton.mem_nhds (by
      intro h; rw [Set.mem_singleton_iff] at h; rw [h, norm_zero] at this; linarith))
  have eR := circleIntegral_eq_of_differentiable_on_annulus_off_countable hR (le_max_left R 1)
    Set.countable_empty (hcont R hR) (hdiff R hR)
  have e1 := circleIntegral_eq_of_differentiable_on_annulus_off_countable one_pos
    (le_max_right R 1) Set.countable_empty (hcont 1 one_pos) (hdiff 1 one_pos)
  rw [← eR, e1]

lemma differentiableOn_SJe (J : ℕ) (n : ℝ) : DifferentiableOn ℂ (SJe J n) {0}ᶜ := by
  intro z hz
  have hz0 : z ≠ 0 := hz
  unfold SJe
  refine DifferentiableAt.differentiableWithinAt ?_
  refine ((((differentiableAt_const _).mul ((differentiableAt_const _).div differentiableAt_id
    hz0).cexp).mul ?_).mul ((differentiableAt_const _).mul differentiableAt_id).cexp)
  exact DifferentiableAt.fun_sum fun j _ ↦
    (differentiableAt_const _).mul (differentiableAt_id.pow j)

/-- `M_J(n) = (1/2πi)∮_{|τ|=R} S_J(τ)e^{nτ}dτ`. -/
lemma MJn_circle (J : ℕ) (n : ℝ) {R : ℝ} (hR : 0 < R) :
    MJn J n = (2 * π * I)⁻¹ * ∮ z in C(0, R), SJe J n z := by
  have h2 : (2 * π * I : ℂ) ≠ 0 := by simp [Real.pi_ne_zero, I_ne_zero]
  have hS : ∀ z : ℂ, SJe J n z = ∑ j ∈ Finset.range J, ((√(2 / √5) : ℝ) : ℂ) * V190.aP j *
      (cexp (A0 / z + n * z) * z ^ j) := fun z ↦ by
    rw [SJe, Finset.mul_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [Complex.exp_add]; ring
  have hcj : ∀ j : ℕ, ContinuousOn (fun z : ℂ ↦ cexp (A0 / z + n * z) * z ^ j)
      (sphere (0 : ℂ) R) := fun j ↦
    (differentiableOn_Bj_integrand A0 n j).continuousOn.mono fun z hz ↦ by
      intro h; rw [Set.mem_singleton_iff] at h; rw [h, mem_sphere_zero_iff_norm, norm_zero] at hz
      linarith
  have hint : ∀ j : ℕ, CircleIntegrable (fun z : ℂ ↦ ((√(2 / √5) : ℝ) : ℂ) * V190.aP j *
      (cexp (A0 / z + n * z) * z ^ j)) 0 R := fun j ↦
    ((continuousOn_const.mul (hcj j))).circleIntegrable hR.le
  simp_rw [hS]
  have hsum : (∮ z in C(0, R), ∑ j ∈ Finset.range J, ((√(2 / √5) : ℝ) : ℂ) * V190.aP j *
      (cexp (A0 / z + n * z) * z ^ j)) = ∑ j ∈ Finset.range J, ∮ z in C(0, R),
        ((√(2 / √5) : ℝ) : ℂ) * V190.aP j * (cexp (A0 / z + n * z) * z ^ j) := by
    unfold circleIntegral
    simp_rw [Finset.smul_sum]
    exact intervalIntegral.integral_finsetSum fun j _ ↦ (hint j).out
  rw [hsum, MJn, Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [circleIntegral.integral_const_mul, Bj_radius _ _ _ hR]
  field_simp


lemma tn_pos {V n : ℝ} (hV : 0 < V) (hn : 0 < n) : 0 < tn V n :=
  Real.sqrt_pos.2 (by positivity)

/-- `M*(n) − M_J(n) = (1/2πi)[∫_𝔖 (g₁ − S_J)e^{nτ}dτ − ∫_𝔄 S_Je^{nτ}dτ]`. -/
lemma Mstar_sub {V n : ℝ} (hV : 0 < V) (hn : 0 < n) (J : ℕ) :
    Mstar V n - MJn J n = (2 * π * I)⁻¹ *
      ((∫ σ in (-lamB)..lamB, (V189.gc 1 ((tn V n : ℂ) * (1 + σ * I)) *
          cexp (n * ((tn V n : ℂ) * (1 + σ * I))) - SJe J n ((tn V n : ℂ) * (1 + σ * I))) *
          ((tn V n : ℂ) * I)) -
        ∫ θ in th0..(2 * π - th0), (circleMap 0 (4 * tn V n) θ * I) *
          SJe J n (circleMap 0 (4 * tn V n) θ)) := by
  set t := tn V n
  have ht : 0 < t := tn_pos hV hn
  have hd : DifferentiableOn ℂ (SJe J n) {z | 0 < z.re} :=
    (differentiableOn_SJe J n).mono fun z hz h ↦ by
      rw [Set.mem_singleton_iff] at h; rw [h] at hz; simp at hz
  have hc : ContinuousOn (SJe J n) (sphere 0 (4 * t)) :=
    (differentiableOn_SJe J n).continuousOn.mono fun z hz h ↦ by
      rw [Set.mem_singleton_iff] at h; rw [h, mem_sphere_zero_iff_norm, norm_zero] at hz; linarith
  have hsplit := circle_split ht hd hc
  rw [MJn_circle J n (by linarith : 0 < 4 * t), hsplit, Mstar]
  have hseg_cont : ContinuousOn (fun σ : ℝ ↦ (t : ℂ) * (1 + σ * I)) [[-lamB, lamB]] := by
    fun_prop
  have hmem : ∀ σ : ℝ, (t : ℂ) * (1 + σ * I) ∈ {τ : ℂ | t / 2 < τ.re} := fun σ ↦ by
    change t / 2 < ((t : ℂ) * (1 + σ * I)).re; simp; linarith
  have hg : IntervalIntegrable (fun σ : ℝ ↦ V189.gc 1 ((t : ℂ) * (1 + σ * I)) *
      cexp (n * ((t : ℂ) * (1 + σ * I))) * ((t : ℂ) * I)) volume (-lamB) lamB := by
    refine ContinuousOn.intervalIntegrable ?_
    refine ContinuousOn.mul (ContinuousOn.mul ?_ (by fun_prop)) continuousOn_const
    exact (continuousOn_gc (by linarith : 0 < t / 2)).comp (by fun_prop) fun σ _ ↦ hmem σ
  have hS : IntervalIntegrable (fun σ : ℝ ↦ SJe J n ((t : ℂ) * (1 + σ * I)) * ((t : ℂ) * I))
      volume (-lamB) lamB := by
    refine ContinuousOn.intervalIntegrable (ContinuousOn.mul ?_ continuousOn_const)
    exact hd.continuousOn.comp (by fun_prop) fun σ _ ↦ (show 0 < ((t : ℂ) * (1 + σ * I)).re by
      simp; linarith)
  have e1 : (∫ σ in (-lamB)..lamB, (V189.gc 1 ((t : ℂ) * (1 + σ * I)) *
      cexp (n * ((t : ℂ) * (1 + σ * I))) - SJe J n ((t : ℂ) * (1 + σ * I))) * ((t : ℂ) * I)) =
      (∫ σ in (-lamB)..lamB, V189.gc 1 ((t : ℂ) * (1 + σ * I)) *
        cexp (n * ((t : ℂ) * (1 + σ * I))) * ((t : ℂ) * I)) -
      ∫ σ in (-lamB)..lamB, SJe J n ((t : ℂ) * (1 + σ * I)) * ((t : ℂ) * I) := by
    rw [← intervalIntegral.integral_sub hg hS]
    congr 1; funext σ; ring
  rw [e1]
  ring


/-! ### The bound for `S_J` off the inner part of the segment -/

/-- `S_J(τ) = (2/√5)^{1/2}e^{A₀/τ}Σ_{j<J} a_jτ^j`. -/
def SJ (J : ℕ) (z : ℂ) : ℂ :=
  ((√(2 / √5) : ℝ) : ℂ) * cexp (A0 / z) * ∑ j ∈ Finset.range J, V190.aP j * z ^ j

lemma SJe_eq (J : ℕ) (n : ℝ) (z : ℂ) : SJe J n z = SJ J z * cexp (n * z) := rfl

lemma div_e_pow {m : ℕ} (hm : 1 ≤ m) :
    ((m : ℝ) / Real.exp 1) ^ m = Real.exp (m * Real.log m - m) := by
  have hm0 : (0 : ℝ) < m := by exact_mod_cast hm
  rw [div_pow, ← Real.exp_nat_mul, mul_one, Real.exp_sub, Real.exp_nat_mul, Real.exp_log hm0]

lemma fact_stirling' {m : ℕ} (hm : 1 ≤ m) :
    (m.factorial : ℝ) ≤ Real.exp 1 * √m * ((m : ℝ) / Real.exp 1) ^ m := by
  rw [div_e_pow hm]; exact fact_stirling hm

/-- `Σ_{j<J} j!x^j ≤ eJ²·max(1, Jx/e)^J`. -/
lemma sum_fact_le {x : ℝ} (hx : 0 ≤ x) {J : ℕ} (hJ : 1 ≤ J) :
    ∑ j ∈ Finset.range J, (j.factorial : ℝ) * x ^ j ≤
      Real.exp 1 * J ^ 2 * max 1 (J * x / Real.exp 1) ^ J := by
  set M := max 1 (J * x / Real.exp 1)
  have hM : 1 ≤ M := le_max_left _ _
  have hJ1 : (1 : ℝ) ≤ J := by exact_mod_cast hJ
  have he1 : 1 ≤ Real.exp 1 := Real.one_le_exp (by norm_num)
  have hterm : ∀ j ∈ Finset.range J, (j.factorial : ℝ) * x ^ j ≤ Real.exp 1 * J * M ^ J := by
    intro j hj
    have hjJ : j < J := Finset.mem_range.1 hj
    have hMJ : 1 ≤ M ^ J := one_le_pow₀ hM
    rcases Nat.eq_zero_or_pos j with h0 | hpos
    · subst h0; simp only [Nat.factorial_zero, Nat.cast_one, pow_zero, mul_one]
      calc (1 : ℝ) ≤ Real.exp 1 * J := one_le_mul_of_one_le_of_one_le he1 hJ1
        _ ≤ Real.exp 1 * J * M ^ J := le_mul_of_one_le_right (by positivity) hMJ
    · have hj1 : 1 ≤ j := hpos
      have hs := fact_stirling' hj1
      have hjr : (j : ℝ) ≤ J := by exact_mod_cast hjJ.le
      have hsq : √(j : ℝ) ≤ J := (Real.sqrt_le_sqrt hjr).trans (by
        rw [Real.sqrt_le_left (by linarith)]; nlinarith)
      have hq : (j : ℝ) * x / Real.exp 1 ≤ M :=
        (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hjr hx) (by positivity)).trans
          (le_max_right _ _)
      have hq0 : 0 ≤ (j : ℝ) * x / Real.exp 1 := by positivity
      calc (j.factorial : ℝ) * x ^ j
          ≤ Real.exp 1 * √j * ((j : ℝ) / Real.exp 1) ^ j * x ^ j := by gcongr
        _ = Real.exp 1 * √j * ((j : ℝ) * x / Real.exp 1) ^ j := by
            rw [mul_assoc, ← mul_pow, div_mul_eq_mul_div]
        _ ≤ Real.exp 1 * J * M ^ j := by gcongr
        _ ≤ Real.exp 1 * J * M ^ J := by gcongr
  refine (Finset.sum_le_sum hterm).trans (le_of_eq ?_)
  rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]; ring

lemma A0_le_half : A0 ≤ 1 / 2 := by
  unfold A0; nlinarith [Real.pi_lt_d2, Real.pi_pos]

lemma A0_ge : 0.489 ≤ A0 := by
  unfold A0; nlinarith [Real.pi_gt_d2]

lemma log4_le : Real.log 4 ≤ 1.39 := by
  rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]; push_cast
  linarith [Real.log_two_lt_d9]

lemma e_sq_ge : 7 ≤ Real.exp 1 ^ 2 := by nlinarith [Real.exp_one_gt_d9]

/-- `‖S_J(τ)‖ ≤ C·t^{−2}e^{A₀/(2t)}` for `‖τ‖ = st`, `s ≤ 4`, `Re(1/τ) ≤ 1/(2t)`,
`Re(1/τ)·s²t ≤ 1`, `1 ≤ J ≤ ρ/t`. -/
lemma SJ_bound {K : ℝ} (hK : ∀ j : ℕ, ‖V190.aP j‖ ≤ K * j.factorial * rhoB⁻¹ ^ j)
    {t : ℝ} (ht : 0 < t) {J : ℕ} (hJ1 : 1 ≤ J) (hJ : (J : ℝ) ≤ rhoB / t)
    {τ : ℂ} (hs : ‖τ‖ ≤ 4 * t) (hκ : (1 / τ).re ≤ 1 / (2 * t))
    (hκ2 : (1 / τ).re * (‖τ‖ / t) ^ 2 * t ≤ 1) :
    ‖SJ J τ‖ ≤ √(2 / √5) * K * Real.exp 1 * (1 / t) ^ 2 * Real.exp (A0 / 2 / t) := by
  have hK0 : 0 ≤ K := by
    have := (norm_nonneg _).trans (hK 0); simpa using this
  have hρ := rhoB_pos
  set s := ‖τ‖ / t
  have hs0 : 0 ≤ s := by positivity
  have hs4 : s ≤ 4 := by rw [div_le_iff₀ ht]; linarith
  set κ := (1 / τ).re
  have hE : ‖cexp (A0 / τ)‖ = Real.exp (A0 * κ) := by
    rw [Complex.norm_exp, show (A0 : ℂ) / τ = (A0 : ℂ) * (1 / τ) by ring, re_ofReal_mul]
  have hsum : ‖∑ j ∈ Finset.range J, V190.aP j * τ ^ j‖ ≤
      K * (Real.exp 1 * J ^ 2 * max 1 (J * (‖τ‖ / rhoB) / Real.exp 1) ^ J) := by
    refine (norm_sum_le _ _).trans ?_
    have h1 : ∀ j ∈ Finset.range J, ‖V190.aP j * τ ^ j‖ ≤
        K * ((j.factorial : ℝ) * (‖τ‖ / rhoB) ^ j) := fun j _ ↦ by
      rw [norm_mul, norm_pow, div_pow, div_eq_mul_inv (‖τ‖ ^ j), ← inv_pow]
      calc ‖V190.aP j‖ * ‖τ‖ ^ j ≤ K * j.factorial * rhoB⁻¹ ^ j * ‖τ‖ ^ j := by gcongr; exact hK j
        _ = _ := by ring
    refine (Finset.sum_le_sum h1).trans ?_
    rw [← Finset.mul_sum]
    exact mul_le_mul_of_nonneg_left (sum_fact_le (by positivity) hJ1) hK0
  set M := max 1 (J * (‖τ‖ / rhoB) / Real.exp 1)
  have hM1 : 1 ≤ M := le_max_left _ _
  have hMs : M ≤ max 1 (s / Real.exp 1) := by
    refine max_le_max le_rfl (div_le_div_of_nonneg_right ?_ (by positivity))
    calc (J : ℝ) * (‖τ‖ / rhoB) ≤ rhoB / t * (‖τ‖ / rhoB) := by gcongr
      _ = s := by simp only [s]; field_simp
  -- the key: `e^{A₀κ}·M^J ≤ e^{A₀/(2t)}`
  have hkey : Real.exp (A0 * κ) * M ^ J ≤ Real.exp (A0 / 2 / t) := by
    rcases le_or_gt s (Real.exp 1) with hse | hse
    · have : M = 1 := by
        refine le_antisymm (hMs.trans (max_le le_rfl ?_)) hM1
        rw [div_le_one (by positivity)]; exact hse
      rw [this, one_pow, mul_one]
      refine Real.exp_le_exp.2 ?_
      have : A0 * κ ≤ A0 * (1 / (2 * t)) :=
        mul_le_mul_of_nonneg_left hκ (by unfold A0; positivity)
      calc A0 * κ ≤ A0 * (1 / (2 * t)) := this
        _ = A0 / 2 / t := by field_simp
    · have hse' : 1 ≤ s / Real.exp 1 := by
        rw [le_div_iff₀ (by positivity)]; linarith
      have hM' : M ≤ s / Real.exp 1 := hMs.trans (max_le hse' le_rfl)
      have hs0' : 0 < s := lt_trans (Real.exp_pos 1) hse
      have hpow : M ^ J ≤ (s / Real.exp 1) ^ (rhoB / t) := by
        calc M ^ J ≤ (s / Real.exp 1) ^ J := pow_le_pow_left₀ (by linarith) hM' J
          _ = (s / Real.exp 1) ^ (J : ℝ) := (Real.rpow_natCast _ _).symm
          _ ≤ (s / Real.exp 1) ^ (rhoB / t) := Real.rpow_le_rpow_of_exponent_le hse' hJ
      have hrp : (s / Real.exp 1) ^ (rhoB / t) = Real.exp (rhoB / t * (Real.log s - 1)) := by
        rw [Real.rpow_def_of_pos (by positivity), Real.log_div hs0'.ne' (Real.exp_pos 1).ne',
          Real.log_exp, mul_comm]
      have hls : Real.log s ≤ 1.39 := (Real.log_le_log hs0' hs4).trans log4_le
      have hes : 7 ≤ s ^ 2 := e_sq_ge.trans (pow_le_pow_left₀ (Real.exp_pos 1).le hse.le 2)
      have hAk : A0 * κ ≤ A0 / 7 / t := by
        have hA : 0 ≤ A0 := by unfold A0; positivity
        have h1 : κ * s ^ 2 ≤ 1 / t := by rw [le_div_iff₀ ht]; linarith
        have h2 : κ ≤ 1 / (7 * t) := by
          rcases le_or_gt κ 0 with hk | hk
          · exact hk.trans (by positivity)
          · rw [le_div_iff₀ (by positivity)]
            have : κ * 7 ≤ κ * s ^ 2 := mul_le_mul_of_nonneg_left hes hk.le
            calc κ * (7 * t) = κ * 7 * t := by ring
              _ ≤ κ * s ^ 2 * t := by gcongr
              _ ≤ 1 / t * t := by gcongr
              _ = 1 := by field_simp
        calc A0 * κ ≤ A0 * (1 / (7 * t)) := mul_le_mul_of_nonneg_left h2 hA
          _ = A0 / 7 / t := by field_simp
      have hA := A0_ge
      calc Real.exp (A0 * κ) * M ^ J ≤ Real.exp (A0 / 7 / t) *
            Real.exp (rhoB / t * (Real.log s - 1)) := by
            rw [← hrp]; gcongr
        _ = Real.exp ((A0 / 7 + rhoB * (Real.log s - 1)) / t) := by
            rw [← Real.exp_add]; congr 1; field_simp
        _ ≤ Real.exp (A0 / 2 / t) := by
            refine Real.exp_le_exp.2 (div_le_div_of_nonneg_right ?_ ht.le)
            unfold rhoB; nlinarith
  have hJt : (J : ℝ) ^ 2 ≤ (1 / t) ^ 2 := by
    have : (J : ℝ) ≤ 1 / t := hJ.trans (div_le_div_of_nonneg_right (by unfold rhoB; norm_num)
      ht.le)
    exact pow_le_pow_left₀ (Nat.cast_nonneg _) this 2
  rw [SJ, norm_mul, norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _), hE]
  calc √(2 / √5) * Real.exp (A0 * κ) * ‖∑ j ∈ Finset.range J, V190.aP j * τ ^ j‖
      ≤ √(2 / √5) * Real.exp (A0 * κ) * (K * (Real.exp 1 * J ^ 2 * M ^ J)) := by gcongr
    _ = √(2 / √5) * K * Real.exp 1 * J ^ 2 * (Real.exp (A0 * κ) * M ^ J) := by ring
    _ ≤ √(2 / √5) * K * Real.exp 1 * (1 / t) ^ 2 * Real.exp (A0 / 2 / t) := by
        gcongr


/-! ### The bound for `𝔐_J` on the inner part of the segment -/

/-- `Γ(x + ½)(ρϰ)^{−x}`. -/
def fG (κ x : ℝ) : ℝ := Real.Gamma (x + 1 / 2) * (rhoB * κ) ^ (-x)

lemma fG_pos {κ : ℝ} (hκ : 0 < κ) {x : ℝ} (hx : 0 ≤ x) : 0 < fG κ x :=
  mul_pos (Real.Gamma_pos_of_pos (by linarith)) (Real.rpow_pos_of_pos (mul_pos rhoB_pos hκ) _)

/-- Log-convexity: `fG` on `[a, b]` is at most its larger end value. -/
lemma fG_le_max {κ : ℝ} (hκ : 0 < κ) {a b x : ℝ} (ha : 0 ≤ a) (hx : x ∈ Icc a b) :
    fG κ x ≤ max (fG κ a) (fG κ b) := by
  rcases eq_or_lt_of_le hx.1 with h | h
  · rw [← h]; exact le_max_left _ _
  rcases eq_or_lt_of_le hx.2 with h' | h'
  · rw [h']; exact le_max_right _ _
  set l := (b - x) / (b - a)
  have hba : 0 < b - a := by linarith
  have hl0 : 0 < l := div_pos (by linarith) hba
  have hl1 : 0 < 1 - l := by
    simp only [l]; rw [sub_pos, div_lt_one hba]; linarith
  have hxl : x = l * a + (1 - l) * b := by simp only [l]; field_simp; ring
  have hp := mul_pos rhoB_pos hκ
  have hG := Real.Gamma_mul_add_mul_le_rpow_Gamma_mul_rpow_Gamma (s := a + 1 / 2)
    (t := b + 1 / 2) (by linarith) (by linarith) hl0 hl1 (by ring)
  rw [show l * (a + 1 / 2) + (1 - l) * (b + 1 / 2) = x + 1 / 2 by rw [hxl]; ring] at hG
  have hr : (rhoB * κ) ^ (-x) = ((rhoB * κ) ^ (-a)) ^ l * ((rhoB * κ) ^ (-b)) ^ (1 - l) := by
    rw [← Real.rpow_mul hp.le, ← Real.rpow_mul hp.le, ← Real.rpow_add hp, hxl]; ring_nf
  have hGa := Real.Gamma_pos_of_pos (show 0 < a + 1 / 2 by linarith)
  have hGb := Real.Gamma_pos_of_pos (show 0 < b + 1 / 2 by linarith)
  have hfx : fG κ x ≤ (fG κ a) ^ l * (fG κ b) ^ (1 - l) := by
    rw [fG, fG, fG, hr, Real.mul_rpow hGa.le (Real.rpow_nonneg hp.le _),
      Real.mul_rpow hGb.le (Real.rpow_nonneg hp.le _)]
    calc Real.Gamma (x + 1 / 2) * (((rhoB * κ) ^ (-a)) ^ l * ((rhoB * κ) ^ (-b)) ^ (1 - l))
        ≤ Real.Gamma (a + 1 / 2) ^ l * Real.Gamma (b + 1 / 2) ^ (1 - l) *
          (((rhoB * κ) ^ (-a)) ^ l * ((rhoB * κ) ^ (-b)) ^ (1 - l)) := by
          gcongr
      _ = _ := by ring
  refine hfx.trans ((Real.geom_mean_le_arith_mean2_weighted hl0.le hl1.le
    (fG_pos hκ ha).le (fG_pos hκ (by linarith)).le (by ring)).trans ?_)
  have h1 := mul_le_mul_of_nonneg_left (le_max_left (fG κ a) (fG κ b)) hl0.le
  have h2 := mul_le_mul_of_nonneg_left (le_max_right (fG κ a) (fG κ b)) hl1.le
  linarith

lemma MJ_le_max {κ : ℝ} (hκ : 0 < κ) (J : ℕ) :
    MJ J κ ≤ max (fG κ (min (J : ℝ) (0.9 * sig1 * κ))) (fG κ J) := by
  have hm : 0 ≤ min (J : ℝ) (0.9 * sig1 * κ) :=
    le_min (Nat.cast_nonneg J) (by unfold sig1; positivity)
  refine csSup_le ⟨_, mem_image_of_mem _ ⟨min_le_left _ _, le_rfl⟩⟩ ?_
  rintro y ⟨x, hx, rfl⟩
  exact fG_le_max hκ hm hx

/-- The exponent of `fG` by Stirling: `fG κ x ≤ e³(x + ½)²e^{x(ln(x/(ρκ)) − 1)}`. -/
lemma fG_stirling {κ : ℝ} (hκ : 0 < κ) {x : ℝ} (hx : 1 / 2 ≤ x) :
    fG κ x ≤ Real.exp 3 * (x + 1 / 2) ^ 2 * Real.exp (x * (Real.log (x / (rhoB * κ)) - 1)) := by
  have hp := mul_pos rhoB_pos hκ
  have hx0 : 0 < x := by linarith
  rw [fG, Real.rpow_def_of_pos hp]
  calc Real.Gamma (x + 1 / 2) * Real.exp (Real.log (rhoB * κ) * -x)
      ≤ Real.exp 3 * (x + 1 / 2) ^ 2 * Real.exp (x * Real.log x - x) *
          Real.exp (Real.log (rhoB * κ) * -x) := by gcongr; exact gamma_stirling hx
    _ = _ := by
        rw [mul_assoc, ← Real.exp_add, Real.log_div hx0.ne' hp.ne']; congr 2; ring

/-- `e^{A₀ϰ}𝔐_J(ϰ) ≤ 4e⁴t^{−2}e^{A₀/(2t)}` for `|σ| ≤ 1`, `t ≤ 1/8`, `ρ/t − 1 ≤ J ≤ ρ/t`. -/
lemma MJ_bound {t σ : ℝ} (ht : 0 < t) (ht8 : t ≤ 1 / 8) (hσ : |σ| ≤ 1) {J : ℕ} (hJ1 : 1 ≤ J)
    (hJ : (J : ℝ) ≤ rhoB / t) (hJ' : rhoB / t - 1 ≤ J) :
    Real.exp (A0 * (1 / ((t : ℂ) * (1 + σ * I))).re) * MJ J (1 / ((t : ℂ) * (1 + σ * I))).re ≤
      4 * Real.exp 4 * (1 / t) ^ 2 * Real.exp (A0 / 2 / t) := by
  set w := 1 + σ ^ 2
  have hσ2 : σ ^ 2 ≤ 1 := by rw [← sq_abs]; exact pow_le_one₀ (abs_nonneg _) hσ
  have hw1 : 1 ≤ w := by simp only [w]; linarith [sq_nonneg σ]
  have hw2 : w ≤ 2 := by simp only [w]; linarith
  set κ := (1 / ((t : ℂ) * (1 + σ * I))).re
  have hκw : κ = 1 / (t * w) := re_inv_tau ht
  have hκ : 0 < κ := by rw [hκw]; positivity
  have hκt : κ ≤ 1 / t := by
    rw [hκw]; exact one_div_le_one_div_of_le ht (le_mul_of_one_le_right ht.le hw1)
  have hκ2 : 1 / (2 * t) ≤ κ := by
    rw [hκw]; refine one_div_le_one_div_of_le (by positivity) ?_
    have := mul_le_mul_of_nonneg_left hw2 ht.le; linarith
  have hA := A0_ge
  have hA2 := A0_le_half
  have hρ := rhoB_pos
  have hJ1' : (1 : ℝ) ≤ J := by exact_mod_cast hJ1
  have ht1 : 1 ≤ 1 / t := by rw [le_div_iff₀ ht]; linarith
  have hE : Real.exp 3 * 4 * Real.exp 1 ≤ 4 * Real.exp 4 := by
    rw [mul_comm (Real.exp 3) 4, mul_assoc, ← Real.exp_add]; norm_num
  -- the end point `J`
  have hfJ : Real.exp (A0 * κ) * fG κ J ≤ 4 * Real.exp 4 * (1 / t) ^ 2 * Real.exp (A0 / 2 / t) := by
    have hs := fG_stirling hκ (x := J) (by linarith)
    have hq : (J : ℝ) / (rhoB * κ) ≤ w := by
      have : (J : ℝ) * t ≤ rhoB := by rw [le_div_iff₀ ht] at hJ; linarith
      rw [hκw, show (J : ℝ) / (rhoB * (1 / (t * w))) = J * t * w / rhoB by field_simp,
        div_le_iff₀ hρ]
      have := mul_le_mul_of_nonneg_right this (by linarith : (0 : ℝ) ≤ w)
      linarith
    have hlw : Real.log ((J : ℝ) / (rhoB * κ)) ≤ Real.log w :=
      Real.log_le_log (by positivity) hq
    have hlw1 : Real.log w ≤ w - 1 := Real.log_le_sub_one_of_pos (by linarith)
    have hlw0 : 0 ≤ Real.log w := Real.log_nonneg hw1
    have hexp : A0 * κ + J * (Real.log ((J : ℝ) / (rhoB * κ)) - 1) ≤ A0 / 2 / t + 1 := by
      have h1 : (J : ℝ) * (Real.log ((J : ℝ) / (rhoB * κ)) - 1) ≤ J * (Real.log w - 1) :=
        mul_le_mul_of_nonneg_left (by linarith) (by linarith)
      have h2 : (J : ℝ) * (Real.log w - 1) ≤ (rhoB / t - 1) * (Real.log w - 1) :=
        mul_le_mul_of_nonpos_right hJ' (by linarith)
      have h3 : A0 / w + rhoB * (w - 2) ≤ A0 / 2 := by
        rw [div_add' _ _ _ (by linarith), div_le_div_iff₀ (by linarith) (by norm_num)]
        unfold rhoB at *
        nlinarith [mul_nonneg (sub_nonneg.2 hw1) (sub_nonneg.2 hw2)]
      have h4 : A0 * κ = A0 / w / t := by rw [hκw]; field_simp
      have h5 : (rhoB / t - 1) * (Real.log w - 1) ≤ rhoB / t * (w - 2) + 1 := by
        have : rhoB / t * (Real.log w - 1) ≤ rhoB / t * (w - 2) :=
          mul_le_mul_of_nonneg_left (by linarith) (by positivity)
        have e : (rhoB / t - 1) * (Real.log w - 1) = rhoB / t * (Real.log w - 1) -
          (Real.log w - 1) := by ring
        rw [e]; linarith
      have h6 : A0 / w / t + rhoB / t * (w - 2) = (A0 / w + rhoB * (w - 2)) / t := by
        field_simp
      have h7 : (A0 / w + rhoB * (w - 2)) / t ≤ A0 / 2 / t :=
        div_le_div_of_nonneg_right h3 ht.le
      linarith
    have hJh : ((J : ℝ) + 1 / 2) ^ 2 ≤ 4 * (1 / t) ^ 2 := by
      have : (J : ℝ) + 1 / 2 ≤ 2 * (1 / t) := by
        have : rhoB / t ≤ 1 / t := div_le_div_of_nonneg_right (by unfold rhoB; norm_num) ht.le
        linarith
      calc ((J : ℝ) + 1 / 2) ^ 2 ≤ (2 * (1 / t)) ^ 2 := pow_le_pow_left₀ (by positivity) this 2
        _ = 4 * (1 / t) ^ 2 := by ring
    calc Real.exp (A0 * κ) * fG κ J
        ≤ Real.exp (A0 * κ) * (Real.exp 3 * ((J : ℝ) + 1 / 2) ^ 2 *
            Real.exp (J * (Real.log ((J : ℝ) / (rhoB * κ)) - 1))) := by gcongr
      _ = Real.exp 3 * ((J : ℝ) + 1 / 2) ^ 2 *
            Real.exp (A0 * κ + J * (Real.log ((J : ℝ) / (rhoB * κ)) - 1)) := by
          rw [Real.exp_add]; ring
      _ ≤ Real.exp 3 * (4 * (1 / t) ^ 2) * Real.exp (A0 / 2 / t + 1) := by gcongr
      _ = Real.exp 3 * 4 * Real.exp 1 * (1 / t) ^ 2 * Real.exp (A0 / 2 / t) := by
          rw [Real.exp_add]; ring
      _ ≤ 4 * Real.exp 4 * (1 / t) ^ 2 * Real.exp (A0 / 2 / t) := by gcongr
  -- the end point `0.9σ₁ϰ`
  have hfa : Real.exp (A0 * κ) * fG κ (0.9 * sig1 * κ) ≤
      4 * Real.exp 4 * (1 / t) ^ 2 * Real.exp (A0 / 2 / t) := by
    set a := 0.9 * sig1 * κ
    have ha : a = 0.225 * κ := by simp only [a, sig1]; ring
    have hκ4 : 4 ≤ κ := by
      have : 4 ≤ 1 / (2 * t) := by rw [le_div_iff₀ (by positivity)]; linarith
      linarith
    have ha2 : 1 / 2 ≤ a := by rw [ha]; linarith
    have hs := fG_stirling hκ ha2
    have hq : a / (rhoB * κ) = 45 / 52 := by rw [ha]; unfold rhoB; field_simp; norm_num
    have hl : Real.log (a / (rhoB * κ)) ≤ -7 / 52 := by
      rw [hq]; have := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 45 / 52 by norm_num)
      linarith
    have hexp : A0 * κ + a * (Real.log (a / (rhoB * κ)) - 1) ≤ A0 / 2 / t := by
      have h1 : a * (Real.log (a / (rhoB * κ)) - 1) ≤ a * (-7 / 52 - 1) :=
        mul_le_mul_of_nonneg_left (by linarith) (by linarith)
      have h2 : (A0 - 1 / 4) * κ ≤ (A0 - 1 / 4) * (1 / t) :=
        mul_le_mul_of_nonneg_left hκt (by linarith)
      have h3 : (A0 - 1 / 4) * (1 / t) ≤ A0 / 2 / t := by
        rw [mul_one_div]; exact div_le_div_of_nonneg_right (by linarith) ht.le
      linarith
    have hah : (a + 1 / 2) ^ 2 ≤ 4 * (1 / t) ^ 2 := by
      have : a + 1 / 2 ≤ 2 * (1 / t) := by linarith
      calc (a + 1 / 2) ^ 2 ≤ (2 * (1 / t)) ^ 2 := pow_le_pow_left₀ (by linarith) this 2
        _ = 4 * (1 / t) ^ 2 := by ring
    calc Real.exp (A0 * κ) * fG κ a
        ≤ Real.exp (A0 * κ) * (Real.exp 3 * (a + 1 / 2) ^ 2 *
            Real.exp (a * (Real.log (a / (rhoB * κ)) - 1))) := by gcongr
      _ = Real.exp 3 * (a + 1 / 2) ^ 2 *
            Real.exp (A0 * κ + a * (Real.log (a / (rhoB * κ)) - 1)) := by
          rw [Real.exp_add]; ring
      _ ≤ Real.exp 3 * (4 * (1 / t) ^ 2) * Real.exp (A0 / 2 / t) := by gcongr
      _ = 4 * Real.exp 3 * (1 / t) ^ 2 * Real.exp (A0 / 2 / t) := by ring
      _ ≤ 4 * Real.exp 4 * (1 / t) ^ 2 * Real.exp (A0 / 2 / t) := by gcongr; norm_num
  have hM := MJ_le_max hκ J
  have hmin : fG κ (min (J : ℝ) (0.9 * sig1 * κ)) = fG κ J ∨
      fG κ (min (J : ℝ) (0.9 * sig1 * κ)) = fG κ (0.9 * sig1 * κ) := by
    rcases min_choice (J : ℝ) (0.9 * sig1 * κ) with h | h <;> rw [h] <;> simp
  calc Real.exp (A0 * κ) * MJ J κ
      ≤ Real.exp (A0 * κ) * max (fG κ (min (J : ℝ) (0.9 * sig1 * κ))) (fG κ J) := by gcongr
    _ ≤ _ := by
        rw [mul_max_of_nonneg _ _ (Real.exp_pos _).le]
        refine max_le ?_ hfJ
        rcases hmin with h | h <;> rw [h]
        · exact hfJ
        · exact hfa


/-! ### `g₁` on the outer parts of the segment -/

lemma inv_sqrt_le {t : ℝ} (ht : 0 < t) (ht1 : t ≤ 1) : (√t)⁻¹ ≤ 1 / t := by
  rw [one_div]
  refine inv_anti₀ ht ?_
  calc t = √t * √t := (Real.mul_self_sqrt ht.le).symm
    _ ≤ √t * 1 := mul_le_mul_of_nonneg_left (Real.sqrt_le_one.2 ht1 |>.trans le_rfl)
        (Real.sqrt_nonneg _)
    _ = √t := mul_one _

lemma g_outer {u : ℂ → ℂ} (hu : Hyp240 u) (hb : Hyp241b u) :
    ∃ C : ℝ, ∀ t σ : ℝ, 0 < t → t ≤ 1 / 2 → |σ| ≤ lamB → 1 ≤ |σ| →
      ‖V189.gc 1 ((t : ℂ) * (1 + σ * I))‖ ≤ C * (1 / t) * Real.exp (A0 / 2 / t) := by
  obtain ⟨C1, hC1⟩ := lemmaP242_b hu hb
  obtain ⟨Kb, hK0, hKb, -⟩ := bj_bound hu
  set I0 := ∫ x in (0 : ℝ)..sig1, Kb * x ^ (-(1 / 2 : ℝ))
  have hI0 : 0 ≤ I0 := intervalIntegral.integral_nonneg sig1_pos.le fun x hx ↦
    mul_nonneg hK0 (Real.rpow_nonneg hx.1 _)
  refine ⟨Real.exp 1 * (I0 + |C1|) + |C1|, fun t σ ht ht1 hσ hσ1 ↦ ?_⟩
  obtain ⟨ε₁, ε₂, h1, h2, h3⟩ := hC1 t σ ht ht1 hσ
  set τ : ℂ := (t : ℂ) * (1 + σ * I)
  set κ := (1 / τ).re
  have hκw : κ = 1 / (t * (1 + σ ^ 2)) := re_inv_tau ht
  have hσ2 : 1 ≤ σ ^ 2 := by rw [← sq_abs]; exact one_le_pow₀ hσ1
  have hκ0 : 0 < κ := by rw [hκw]; positivity
  have hκt : κ ≤ 1 / (2 * t) := by
    rw [hκw]; refine one_div_le_one_div_of_le (by positivity) ?_; nlinarith
  have hA : 0 ≤ A0 := by unfold A0; positivity
  have hE : ‖cexp (A0 / τ)‖ ≤ Real.exp (A0 / 2 / t) := by
    rw [Complex.norm_exp, show (A0 : ℂ) / τ = (A0 : ℂ) * (1 / τ) by ring, re_ofReal_mul]
    refine Real.exp_le_exp.2 ?_
    calc A0 * κ ≤ A0 * (1 / (2 * t)) := mul_le_mul_of_nonneg_left hκt hA
      _ = A0 / 2 / t := by field_simp
  have hP := norm_pref_le (σ := σ) ht ht1
  have hmain : ‖∫ x in (0 : ℝ)..sig1, cexp (-(x : ℂ) / τ) * (((√x)⁻¹ : ℝ) : ℂ) * bB u x‖ ≤ I0 := by
    refine intervalIntegral.norm_integral_le_of_norm_le sig1_pos.le
      (ae_of_all _ fun x hx ↦ ?_)
      ((intervalIntegral.intervalIntegrable_rpow' (by norm_num : (-1 : ℝ) < -(1 / 2))).const_mul Kb)
    have hx0 : 0 < x := hx.1
    have hxB : (x : ℂ) ∈ closedBall (0 : ℂ) rhoB := by
      rw [mem_closedBall, dist_zero_right, Complex.norm_real, Real.norm_of_nonneg hx0.le]
      exact hx.2.trans sig1_le_rho
    rw [norm_mul, norm_mul, norm_cexp_neg_div, Complex.norm_real,
      Real.norm_of_nonneg (inv_nonneg.2 (Real.sqrt_nonneg _)), Real.sqrt_eq_rpow,
      ← Real.rpow_neg hx0.le]
    have he : Real.exp (-κ * x) ≤ 1 := Real.exp_le_one_iff.2 (by nlinarith)
    calc Real.exp (-κ * x) * x ^ (-(1 / 2 : ℝ)) * ‖bB u x‖ ≤ 1 * x ^ (-(1 / 2 : ℝ)) * Kb := by
          gcongr; exact hKb _ hxB
      _ = Kb * x ^ (-(1 / 2 : ℝ)) := by ring
  have he1 : ‖ε₁‖ ≤ |C1| := by
    refine h1.trans ?_
    have : Real.exp (-(sig1 * κ)) ≤ 1 := Real.exp_le_one_iff.2 (by
      have := sig1_pos; nlinarith)
    calc C1 * t * Real.exp (-(sig1 * κ)) ≤ |C1| * t * Real.exp (-(sig1 * κ)) := by
          gcongr; exact le_abs_self _
      _ ≤ |C1| * 1 * 1 := by gcongr; linarith
      _ = |C1| := by ring
  have hti := inv_sqrt_le ht (by linarith)
  have he2 : ‖ε₂‖ ≤ |C1| * (1 / t) * Real.exp (A0 / 2 / t) := by
    refine h2.trans ?_
    have : 0.2445 / t ≤ A0 / 2 / t := div_le_div_of_nonneg_right (by linarith [A0_ge]) ht.le
    calc C1 * (√t)⁻¹ * Real.exp (0.2445 / t) ≤ |C1| * (√t)⁻¹ * Real.exp (0.2445 / t) := by
          gcongr; exact le_abs_self _
      _ ≤ |C1| * (1 / t) * Real.exp (A0 / 2 / t) := by gcongr
  rw [h3]
  have hP' : ‖(2 * π * τ) ^ (-(1 / 2 : ℂ)) * cexp (τ / 8)‖ ≤ Real.exp 1 * (1 / t) :=
    hP.trans (by gcongr)
  calc ‖(2 * π * τ) ^ (-(1 / 2 : ℂ)) * cexp (τ / 8) * cexp (A0 / τ) *
        ((∫ x in (0 : ℝ)..sig1, cexp (-(x : ℂ) / τ) * (((√x)⁻¹ : ℝ) : ℂ) * bB u x) + ε₁) + ε₂‖
      ≤ ‖(2 * π * τ) ^ (-(1 / 2 : ℂ)) * cexp (τ / 8)‖ * ‖cexp (A0 / τ)‖ *
          (‖∫ x in (0 : ℝ)..sig1, cexp (-(x : ℂ) / τ) * (((√x)⁻¹ : ℝ) : ℂ) * bB u x‖ + ‖ε₁‖) +
          ‖ε₂‖ := by
        refine (norm_add_le _ _).trans (add_le_add ?_ le_rfl)
        rw [norm_mul, norm_mul]
        exact mul_le_mul_of_nonneg_left (norm_add_le _ _) (by positivity)
    _ ≤ Real.exp 1 * (1 / t) * Real.exp (A0 / 2 / t) * (I0 + |C1|) +
          |C1| * (1 / t) * Real.exp (A0 / 2 / t) := by gcongr
    _ = (Real.exp 1 * (I0 + |C1|) + |C1|) * (1 / t) * Real.exp (A0 / 2 / t) := by ring


/-! ### Pointwise bounds on `𝔖` and `𝔄` -/

lemma norm_tau_seg {t σ : ℝ} (ht : 0 < t) :
    ‖(t : ℂ) * (1 + σ * I)‖ = t * √(1 + σ ^ 2) := by
  rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg ht.le, Complex.norm_def, normSq_apply]
  congr 2; simp; ring

lemma seg_point {u : ℂ → ℂ} (hu : Hyp240 u) (hb : Hyp241b u) :
    ∃ C : ℝ, ∀ (t σ : ℝ) (J : ℕ), 0 < t → t ≤ 1 / 8 → |σ| ≤ lamB → 1 ≤ J →
      (J : ℝ) ≤ rhoB / t → rhoB / t - 1 ≤ J →
      ‖V189.gc 1 ((t : ℂ) * (1 + σ * I)) - SJ J ((t : ℂ) * (1 + σ * I))‖ ≤
        C * (1 / t) ^ 3 * Real.exp (A0 / 2 / t) := by
  obtain ⟨C3, hC3⟩ := lemmaP243_b hu hb
  obtain ⟨-, K, hK⟩ := lemmaP243_a hu hb
  obtain ⟨C4, hC4⟩ := g_outer hu hb
  set C5 := √(2 / √5) * K * Real.exp 1
  refine ⟨|C3| * (2 + 4 * Real.exp 4) + |C4| + |C5|, fun t σ J ht ht8 hσ hJ1 hJ hJ' ↦ ?_⟩
  set τ : ℂ := (t : ℂ) * (1 + σ * I)
  set E := Real.exp (A0 / 2 / t)
  have hE0 : 0 < E := Real.exp_pos _
  have ht1 : 1 ≤ 1 / t := by rw [le_div_iff₀ ht]; linarith
  have ht2 : 1 / t ≤ (1 / t) ^ 3 := by
    calc 1 / t = (1 / t) ^ 1 := (pow_one _).symm
      _ ≤ (1 / t) ^ 3 := pow_le_pow_right₀ ht1 (by norm_num)
  have ht22 : (1 / t) ^ 2 ≤ (1 / t) ^ 3 := pow_le_pow_right₀ ht1 (by norm_num)
  have ht3 : 1 ≤ (1 / t) ^ 3 := one_le_pow₀ ht1
  have hJr : (J : ℝ) ≤ 1 / t := hJ.trans (div_le_div_of_nonneg_right (by unfold rhoB; norm_num)
    ht.le)
  rcases le_or_gt |σ| 1 with hσ1 | hσ1
  · -- the inner part: Lemma P243 (b)
    have h := hC3 t σ J ht (by linarith) hσ hJ1
    set κ := (1 / τ).re
    have hκw : κ = 1 / (t * (1 + σ ^ 2)) := re_inv_tau ht
    have hκ0 : 0 < κ := by rw [hκw]; positivity
    have hκt : κ ≤ 1 / t := by
      rw [hκw]; exact one_div_le_one_div_of_le ht (le_mul_of_one_le_right ht.le (by nlinarith))
    have hM := MJ_bound ht ht8 hσ1 hJ1 hJ hJ'
    have hM0 := MJ_nonneg (J := J) hκ0
    have hA := A0_ge
    have hA2 := A0_le_half
    have h1 : Real.exp (A0 * κ) * Real.exp (-(sig1 * κ)) ≤ E := by
      rw [← Real.exp_add]; refine Real.exp_le_exp.2 ?_
      have : (A0 - 1 / 4) * κ ≤ (A0 - 1 / 4) * (1 / t) :=
        mul_le_mul_of_nonneg_left hκt (by linarith)
      have h' : (A0 - 1 / 4) * (1 / t) ≤ A0 / 2 / t := by
        rw [mul_one_div]; exact div_le_div_of_nonneg_right (by linarith) ht.le
      simp only [sig1]; linarith
    have h2 : (√t)⁻¹ * Real.exp (0.2445 / t) ≤ (1 / t) * E := by
      gcongr
      · exact inv_sqrt_le ht (by linarith)
      · exact Real.exp_le_exp.2 (div_le_div_of_nonneg_right (by linarith) ht.le)
    have h3 : Real.exp (A0 * κ) * (J * MJ J κ) ≤ 4 * Real.exp 4 * (1 / t) ^ 3 * E := by
      calc Real.exp (A0 * κ) * (J * MJ J κ) = J * (Real.exp (A0 * κ) * MJ J κ) := by ring
        _ ≤ (1 / t) * (4 * Real.exp 4 * (1 / t) ^ 2 * E) := by gcongr
        _ = 4 * Real.exp 4 * (1 / t) ^ 3 * E := by ring
    have hb : (√t)⁻¹ * Real.exp (0.2445 / t) + Real.exp (A0 * κ) *
        (Real.exp (-(sig1 * κ)) + J * MJ J κ) ≤ (2 + 4 * Real.exp 4) * (1 / t) ^ 3 * E := by
      have e : Real.exp (A0 * κ) * (Real.exp (-(sig1 * κ)) + J * MJ J κ) =
          Real.exp (A0 * κ) * Real.exp (-(sig1 * κ)) + Real.exp (A0 * κ) * (J * MJ J κ) := by
        ring
      rw [e]
      have : E ≤ (1 / t) ^ 3 * E := le_mul_of_one_le_left hE0.le ht3
      have : 1 / t * E ≤ (1 / t) ^ 3 * E := mul_le_mul_of_nonneg_right ht2 hE0.le
      nlinarith
    have hpos : 0 ≤ (√t)⁻¹ * Real.exp (0.2445 / t) + Real.exp (A0 * κ) *
        (Real.exp (-(sig1 * κ)) + J * MJ J κ) := by positivity
    have hC : C3 * (√t)⁻¹ * Real.exp (0.2445 / t) + C3 * Real.exp (A0 * κ) *
        (Real.exp (-(sig1 * κ)) + J * MJ J κ) ≤
          |C3| * ((2 + 4 * Real.exp 4) * (1 / t) ^ 3 * E) := by
      calc C3 * (√t)⁻¹ * Real.exp (0.2445 / t) + C3 * Real.exp (A0 * κ) *
            (Real.exp (-(sig1 * κ)) + J * MJ J κ) = C3 * ((√t)⁻¹ * Real.exp (0.2445 / t) +
              Real.exp (A0 * κ) * (Real.exp (-(sig1 * κ)) + J * MJ J κ)) := by ring
        _ ≤ |C3| * ((√t)⁻¹ * Real.exp (0.2445 / t) +
              Real.exp (A0 * κ) * (Real.exp (-(sig1 * κ)) + J * MJ J κ)) :=
            mul_le_mul_of_nonneg_right (le_abs_self _) hpos
        _ ≤ _ := mul_le_mul_of_nonneg_left hb (abs_nonneg _)
    have hfin : ‖V189.gc 1 τ - SJ J τ‖ ≤ |C3| * ((2 + 4 * Real.exp 4) * (1 / t) ^ 3 * E) :=
      (le_of_eq_of_le (by rw [SJ]) h).trans hC
    refine hfin.trans ?_
    have : 0 ≤ (|C4| + |C5|) * (1 / t) ^ 3 * E := by positivity
    nlinarith
  · -- the outer parts: `g₁` and `S_J` separately
    have hg := hC4 t σ ht (by linarith) hσ hσ1.le
    have hn := norm_tau_seg (σ := σ) ht
    have hsq : √(1 + σ ^ 2) ≤ 4 := by
      rw [Real.sqrt_le_left (by norm_num)]; linarith [sq_le_15 hσ]
    have hs : ‖τ‖ ≤ 4 * t := by rw [hn]; nlinarith [Real.sqrt_nonneg (1 + σ ^ 2)]
    have hκw : (1 / τ).re = 1 / (t * (1 + σ ^ 2)) := re_inv_tau ht
    have hσ2 : 1 ≤ σ ^ 2 := by rw [← sq_abs]; exact one_le_pow₀ hσ1.le
    have hκ : (1 / τ).re ≤ 1 / (2 * t) := by
      rw [hκw]; refine one_div_le_one_div_of_le (by positivity) ?_; nlinarith
    have hκ2 : (1 / τ).re * (‖τ‖ / t) ^ 2 * t ≤ 1 := by
      rw [hκw, hn, mul_div_cancel_left₀ _ ht.ne', Real.sq_sqrt (by positivity)]
      field_simp; exact le_rfl
    have hS := SJ_bound hK ht hJ1 hJ hs hκ hκ2
    calc ‖V189.gc 1 τ - SJ J τ‖ ≤ ‖V189.gc 1 τ‖ + ‖SJ J τ‖ := norm_sub_le _ _
      _ ≤ C4 * (1 / t) * E + C5 * (1 / t) ^ 2 * E := add_le_add hg hS
      _ ≤ |C4| * (1 / t) ^ 3 * E + |C5| * (1 / t) ^ 3 * E := by
          have h4 : C4 * (1 / t) ≤ |C4| * (1 / t) ^ 3 :=
            calc C4 * (1 / t) ≤ |C4| * (1 / t) :=
                  mul_le_mul_of_nonneg_right (le_abs_self _) (by positivity)
              _ ≤ |C4| * (1 / t) ^ 3 := mul_le_mul_of_nonneg_left ht2 (abs_nonneg _)
          have h5 : C5 * (1 / t) ^ 2 ≤ |C5| * (1 / t) ^ 3 :=
            calc C5 * (1 / t) ^ 2 ≤ |C5| * (1 / t) ^ 2 :=
                  mul_le_mul_of_nonneg_right (le_abs_self _) (by positivity)
              _ ≤ |C5| * (1 / t) ^ 3 := mul_le_mul_of_nonneg_left ht22 (abs_nonneg _)
          exact add_le_add (mul_le_mul_of_nonneg_right h4 hE0.le)
            (mul_le_mul_of_nonneg_right h5 hE0.le)
      _ ≤ (|C3| * (2 + 4 * Real.exp 4) + |C4| + |C5|) * (1 / t) ^ 3 * E := by
          have : 0 ≤ |C3| * (2 + 4 * Real.exp 4) * (1 / t) ^ 3 * E := by positivity
          nlinarith

lemma cos_arc {θ : ℝ} (hθ : θ ∈ Icc th0 (2 * π - th0)) : Real.cos θ ≤ 1 / 4 := by
  rw [← cos_th0]
  rcases le_or_gt θ π with h | h
  · exact Real.cos_le_cos_of_nonneg_of_le_pi th0_nonneg h hθ.1
  · rw [← Real.cos_two_pi_sub]
    exact Real.cos_le_cos_of_nonneg_of_le_pi th0_nonneg (by linarith) (by linarith [hθ.2])

lemma arc_point {u : ℂ → ℂ} (hu : Hyp240 u) (hb : Hyp241b u) :
    ∃ C : ℝ, ∀ (t θ n : ℝ) (J : ℕ), 0 < t → 0 ≤ n → θ ∈ Icc th0 (2 * π - th0) → 1 ≤ J →
      (J : ℝ) ≤ rhoB / t →
      ‖circleMap 0 (4 * t) θ * I * SJe J n (circleMap 0 (4 * t) θ)‖ ≤
        C * (1 / t) * Real.exp (A0 / 2 / t) * Real.exp (n * t) := by
  obtain ⟨-, K, hK⟩ := lemmaP243_a hu hb
  set C5 := √(2 / √5) * K * Real.exp 1
  refine ⟨4 * C5, fun t θ n J ht hn hθ hJ1 hJ ↦ ?_⟩
  set τ := circleMap 0 (4 * t) θ
  have hτn : ‖τ‖ = 4 * t := by rw [norm_circleMap_zero, abs_of_pos (by linarith)]
  have hre : τ.re = 4 * t * Real.cos θ := by
    simp only [τ, circleMap, zero_add]
    rw [Complex.exp_mul_I, ← ofReal_cos, ← ofReal_sin]
    simp only [mul_re, ofReal_re, ofReal_im, add_re, add_im, mul_im, I_re, I_im]
    ring
  have hc := cos_arc hθ
  have hret : τ.re ≤ t := by rw [hre]; nlinarith
  have hτ0 : τ ≠ 0 := by intro h; rw [h, norm_zero] at hτn; linarith
  have hκ' : (1 / τ).re = τ.re / (16 * t ^ 2) := by
    rw [one_div, inv_re, Complex.normSq_eq_norm_sq, hτn]; ring
  have hκ16 : (1 / τ).re ≤ 1 / (16 * t) := by
    rw [hκ', div_le_div_iff₀ (by positivity) (by positivity)]; nlinarith
  have hκ : (1 / τ).re ≤ 1 / (2 * t) :=
    hκ16.trans (one_div_le_one_div_of_le (by positivity) (by linarith))
  have hκ2 : (1 / τ).re * (‖τ‖ / t) ^ 2 * t ≤ 1 := by
    rw [hτn, mul_div_cancel_right₀ _ ht.ne']
    calc (1 / τ).re * 4 ^ 2 * t ≤ 1 / (16 * t) * 4 ^ 2 * t := by gcongr
      _ = 1 := by field_simp; norm_num
  have hS := SJ_bound hK ht hJ1 hJ hτn.le hκ hκ2
  have hen : ‖cexp (n * τ)‖ ≤ Real.exp (n * t) := by
    rw [Complex.norm_exp, re_ofReal_mul]
    exact Real.exp_le_exp.2 (mul_le_mul_of_nonneg_left hret hn)
  rw [SJe_eq, norm_mul, norm_mul, norm_mul, hτn, Complex.norm_I, mul_one]
  have ht1 : 0 ≤ C5 * (1 / t) ^ 2 * Real.exp (A0 / 2 / t) := (norm_nonneg _).trans hS
  calc 4 * t * (‖SJ J τ‖ * ‖cexp (n * τ)‖)
      ≤ 4 * t * ((C5 * (1 / t) ^ 2 * Real.exp (A0 / 2 / t)) * Real.exp (n * t)) := by gcongr
    _ = 4 * C5 * (1 / t) * Real.exp (A0 / 2 / t) * Real.exp (n * t) := by
        field_simp


/-! ### Theorem 221 -/

lemma tn_le {V : ℝ} (hV : 0 < V) {n : ℝ} (hn : 16 * V ≤ n) : tn V n ≤ 1 / 8 := by
  have hn0 : 0 < n := by linarith
  rw [tn, Real.sqrt_le_left (by norm_num), div_le_iff₀ (by positivity)]
  linarith

lemma inv_tn_pow {V n : ℝ} (hV : 0 < V) (hn : 0 < n) :
    (1 / tn V n) ^ 3 = (4 / V) ^ (3 / 2 : ℝ) * n ^ (3 / 2 : ℝ) := by
  rw [tn, one_div, ← Real.sqrt_inv, inv_div, Real.sqrt_eq_rpow, ← Real.rpow_natCast,
    ← Real.rpow_mul (by positivity), show (4 * n / V) = (4 / V) * n by ring,
    Real.mul_rpow (by positivity) hn.le]
  norm_num

lemma exponent_tn {V n : ℝ} (hV : 0 < V) (hn : 0 < n) :
    A0 / 2 / tn V n + n * tn V n = (√V / 2 + A0 / √V) * √n := by
  have hsV := Real.sqrt_pos.2 hV
  have hsn := Real.sqrt_pos.2 hn
  have ht : tn V n = √V / (2 * √n) := by
    rw [tn, Real.sqrt_div' _ (by positivity), Real.sqrt_mul (by norm_num),
      show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  have hnn : √n * √n = n := Real.mul_self_sqrt hn.le
  have h1 : A0 / 2 / (√V / (2 * √n)) = A0 * √n / √V := by field_simp
  have h2 : n * (√V / (2 * √n)) = √V * √n / 2 := by
    calc n * (√V / (2 * √n)) = (√n * √n) * (√V / (2 * √n)) := by rw [hnn]
      _ = √V * √n / 2 := by field_simp
  rw [ht, h1, h2]; ring

/-- **Theorem 221** of v210, from the hypotheses `Hyp240`, `Hyp241b`.

[formalises: v210 Theorem 221]

Scope: `M*(n) = M_{J(n)}(n) + O(n^{3/2}e^{c₁√n})`, `c₁ = √V/2 + A₀/√V`, as `n → ∞` (an explicit
`C` for `n ≥ N`). `t_n = (V/(4n))^{1/2}` (`tn`), `J(n) = ⌊ρ/t_n⌋` (`Jn`), `ρ = 0.26`;
`M*(n) = (1/2πi)∫ g₁(τ)e^{nτ}dτ` along the segment from `t_n(1 − iλ)` to `t_n(1 + iλ)` (`Mstar`),
`M_J(n) = (2/√5)^{1/2}Σ_{j<J} a_jB_j(A₀, n)` (`MJn`) with `a_j = aP j` of Lemma P192 (b) of v190 and
`B_j(A, n) = (1/2πi)∮ e^{A/τ+nτ}τ^j dτ` (`Bj`, the second form of the addendum's notation; the
Bessel form `(A/n)^{(j+1)/2}I_{j+1}(2√(An))` is not formalised). The statement is proved for
every `V > 0`; the addendum's `V = Cl₂(π/3)` and the decimal values `c₁ = 0.99355 < √V` are not
formalised. The power `n^C` is `n^{3/2}`. Lemmas P240 and P241 (b) enter through the hypotheses
`Hyp240`, `Hyp241b` of Lemma P242. -/
theorem theorem221 {u : ℂ → ℂ} (hu : Hyp240 u) (hb : Hyp241b u) {V : ℝ} (hV : 0 < V) :
    ∃ C N : ℝ, ∀ n : ℕ, N ≤ n →
      ‖Mstar V n - MJn (Jn V n) n‖ ≤
        C * (n : ℝ) ^ (3 / 2 : ℝ) * Real.exp ((√V / 2 + A0 / √V) * √(n : ℝ)) := by
  obtain ⟨Cs, hCs⟩ := seg_point hu hb
  obtain ⟨Ca, hCa⟩ := arc_point hu hb
  set C0 := (2 * π)⁻¹ * (2 * lamB * |Cs| + 2 * π * |Ca|)
  refine ⟨C0 * (4 / V) ^ (3 / 2 : ℝ), 16 * V + 1, fun n' hn ↦ ?_⟩
  set n : ℝ := (n' : ℝ) with hndef
  have hn0 : (0 : ℝ) < n := by linarith
  have hn16 : 16 * V ≤ n := by linarith
  set t := tn V n
  have ht : 0 < t := tn_pos hV hn0
  have ht8 : t ≤ 1 / 8 := tn_le hV hn16
  set J := Jn V n
  have hρt : 0 ≤ rhoB / t := div_nonneg (by unfold rhoB; norm_num) ht.le
  have hJ : (J : ℝ) ≤ rhoB / t := Nat.floor_le hρt
  have hJ' : rhoB / t - 1 ≤ J := by
    have := Nat.lt_floor_add_one (rhoB / t); simp only [J, Jn]; linarith
  have hJ1 : 1 ≤ J := by
    refine Nat.le_floor ?_
    rw [Nat.cast_one, le_div_iff₀ ht]; unfold rhoB; linarith
  set E := Real.exp (A0 / 2 / t)
  have ht1 : 1 ≤ 1 / t := by rw [le_div_iff₀ ht]; linarith
  have ht3 : 1 / t ≤ (1 / t) ^ 3 := by
    calc 1 / t = (1 / t) ^ 1 := (pow_one _).symm
      _ ≤ (1 / t) ^ 3 := pow_le_pow_right₀ ht1 (by norm_num)
  set B := (1 / t) ^ 3 * E * Real.exp (n * t)
  have hB0 : 0 ≤ B := by positivity
  have hl : 0 ≤ lamB := Real.sqrt_nonneg _
  -- the segment
  have hseg : ‖∫ σ in (-lamB)..lamB, (V189.gc 1 ((t : ℂ) * (1 + σ * I)) *
      cexp (n * ((t : ℂ) * (1 + σ * I))) - SJe J n ((t : ℂ) * (1 + σ * I))) * ((t : ℂ) * I)‖ ≤
      |Cs| * B * (2 * lamB) := by
    have h := intervalIntegral.norm_integral_le_of_norm_le_const (a := -lamB) (b := lamB)
      (C := |Cs| * B) (f := fun σ : ℝ ↦ (V189.gc 1 ((t : ℂ) * (1 + σ * I)) *
      cexp (n * ((t : ℂ) * (1 + σ * I))) - SJe J n ((t : ℂ) * (1 + σ * I))) * ((t : ℂ) * I))
      (fun σ hσ ↦ ?_)
    · rwa [show |lamB - -lamB| = 2 * lamB by rw [abs_of_nonneg (by linarith)]; ring] at h
    · rw [uIoc_of_le (by linarith)] at hσ
      have hσ' : |σ| ≤ lamB := abs_le.2 ⟨hσ.1.le, hσ.2⟩
      have hp := hCs t σ J ht ht8 hσ' hJ1 hJ hJ'
      have hen : ‖cexp (n * ((t : ℂ) * (1 + σ * I)))‖ = Real.exp (n * t) := by
        rw [Complex.norm_exp]; congr 1; simp
      rw [SJe_eq, ← sub_mul, norm_mul, norm_mul, hen, norm_mul, Complex.norm_I, mul_one,
        Complex.norm_real, Real.norm_of_nonneg ht.le]
      calc ‖V189.gc 1 ((t : ℂ) * (1 + σ * I)) - SJ J ((t : ℂ) * (1 + σ * I))‖ *
            Real.exp (n * t) * t
          ≤ (|Cs| * (1 / t) ^ 3 * E) * Real.exp (n * t) * 1 := by
            gcongr
            · exact hp.trans (by gcongr; exact le_abs_self _)
            · linarith
        _ = |Cs| * B := by simp only [B]; ring
  -- the arc
  have harc : ‖∫ θ in th0..(2 * π - th0), (circleMap 0 (4 * t) θ * I) *
      SJe J n (circleMap 0 (4 * t) θ)‖ ≤ |Ca| * B * (2 * π) := by
    have hth : th0 ≤ 2 * π - th0 := by linarith [th0_le_pi]
    have h := intervalIntegral.norm_integral_le_of_norm_le_const (a := th0) (b := 2 * π - th0)
      (C := |Ca| * B) (f := fun θ : ℝ ↦ (circleMap 0 (4 * t) θ * I) *
        SJe J n (circleMap 0 (4 * t) θ)) (fun θ hθ ↦ ?_)
    · refine h.trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
      rw [abs_of_nonneg (by linarith)]; linarith [th0_nonneg]
    · rw [uIoc_of_le hth] at hθ
      have hp := hCa t θ n J ht hn0.le ⟨hθ.1.le, hθ.2⟩ hJ1 hJ
      refine hp.trans ?_
      have hc : Ca * (1 / t) ≤ |Ca| * (1 / t) ^ 3 :=
        calc Ca * (1 / t) ≤ |Ca| * (1 / t) :=
              mul_le_mul_of_nonneg_right (le_abs_self _) (by positivity)
          _ ≤ |Ca| * (1 / t) ^ 3 := mul_le_mul_of_nonneg_left ht3 (abs_nonneg _)
      calc Ca * (1 / t) * E * Real.exp (n * t) ≤ |Ca| * (1 / t) ^ 3 * E * Real.exp (n * t) :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hc (Real.exp_pos _).le)
              (Real.exp_pos _).le
        _ = |Ca| * B := by simp only [B]; ring
  -- assembly
  rw [Mstar_sub hV hn0 J, norm_mul]
  have h2 : ‖(2 * π * I : ℂ)⁻¹‖ = (2 * π)⁻¹ := by
    rw [norm_inv, norm_mul, Complex.norm_I, mul_one, norm_mul, Complex.norm_real,
      Real.norm_of_nonneg Real.pi_pos.le, Complex.norm_ofNat]
  rw [h2]
  have hB : B = (4 / V) ^ (3 / 2 : ℝ) * (n : ℝ) ^ (3 / 2 : ℝ) *
      Real.exp ((√V / 2 + A0 / √V) * √(n : ℝ)) := by
    simp only [B, E, t]
    rw [inv_tn_pow hV hn0, mul_assoc, ← Real.exp_add, exponent_tn hV hn0]
  calc (2 * π)⁻¹ * ‖(∫ σ in (-lamB)..lamB, (V189.gc 1 ((t : ℂ) * (1 + σ * I)) *
          cexp (n * ((t : ℂ) * (1 + σ * I))) - SJe J n ((t : ℂ) * (1 + σ * I))) *
          ((t : ℂ) * I)) - ∫ θ in th0..(2 * π - th0), (circleMap 0 (4 * t) θ * I) *
          SJe J n (circleMap 0 (4 * t) θ)‖
      ≤ (2 * π)⁻¹ * (|Cs| * B * (2 * lamB) + |Ca| * B * (2 * π)) := by
        gcongr
        exact (norm_sub_le _ _).trans (add_le_add hseg harc)
    _ = C0 * B := by simp only [C0]; ring
    _ = _ := by rw [hB]; ring

end MockTheta.V210
