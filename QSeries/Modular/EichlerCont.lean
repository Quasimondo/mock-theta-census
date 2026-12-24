module

public import QSeries.Modular.EichlerPeriod
public import QSeries.Modular.OddCharCusp
public import QSeries.Modular.MordellPeriod
public import Mathlib.Analysis.Convex.PathConnected
public import Mathlib.Analysis.Complex.Convex
import Mathlib.Tactic

/-!
# The period integral of a weight-3/2 theta vector on the cut plane

Let `h` satisfy `EichlerHyp h ρ` (holomorphic on `ℍ`, `h(−1/w) = −(−iw)^{3/2}ρh(w)`, decay at
`i∞`) and `eichlerN h k u ω = k·∫₀^{ω∞} h(w)(w + u)^{−1/2} dw` along the ray `ω·[0, ∞)`.

* `eichlerN_smul_real`: the ray integral depends only on the direction of `ω`;
* `differentiableOn_eichlerN_ray`: for fixed `u`, `ω ↦ eichlerN h k u ω` is holomorphic on the
  convex cone `Ω(u) = {Im ω > 0, Im(ω·ū) > 0}` of directions that pass to the right of `−u`;
  `eichlerN_ray_eq`: hence it is constant there (the ray may be turned);
* `differentiableOn_eichlerN_I`: `u ↦ eichlerN h k u i` is holomorphic on
  `{Re u > 0} ∪ {Im u > 0}`;
* `eichlerN_I_eq_ray`: for `Re u > 0 > Im u`, the integral along the imaginary axis equals the
  one along the ray through `−u` (a limit of turned rays, by dominated convergence);
* `eichlerP h k u`: the ray through `−u` below the axis and the imaginary axis otherwise;
  `differentiableOn_eichlerP`: it is holomorphic on the cut plane `ℂ ∖ (−∞, 0]`;
  `eqOn_eichlerP`: every holomorphic function on the cut plane that agrees with the period
  integral on the upper half-plane is `eichlerP`;
* at a real point `x₀` where `h` is bounded in the sector `|Re w − x₀| ≤ Im w ≤ 1`:
  `integrableOn_vert_cusp` (the vertical integrand from `x₀` is integrable),
  `tendsto_eichlerQ_vert` (`eichlerQ h k (x₀ + iη) u → eichlerQ h k x₀ u` as `η → 0⁺`) and
  `norm_eichlerQ_sub_le` (`eichlerQ` moves by at most `|Re a − x₀|·|k|·(Im u)^{−1/2}·B` on the
  horizontal segment from `x₀ + i·Im a` to `a`);
* `oddCharTheta_bdd_sector`: `F_c(v) = Σ n·c(n)e^{πin²v/M}` (odd, `M`-periodic `c`) is bounded
  on the sector `|Re v| ≤ Im v ≤ 1` at the cusp `0`.
-/

@[expose] public section

open Complex Set MeasureTheory Filter Topology Metric ComplexConjugate
open scoped Real

noncomputable section

namespace QSeries.Modular

variable {d : ℕ} {h : ℂ → Fin d → ℂ} {ρ : Matrix (Fin d) (Fin d) ℂ}

/-! ## Scaling the ray -/

/-- `eichlerN h k u (r·ω) = eichlerN h k u ω` for `r > 0`. -/
theorem eichlerN_smul_real (k u ω : ℂ) {r : ℝ} (hr : 0 < r) :
    eichlerN h k u (r * ω) = eichlerN h k u ω := by
  unfold eichlerN
  congr 1
  set G : ℝ → Fin d → ℂ := fun s ↦ (ω * (ω * s + u) ^ (-(1 / 2 : ℂ))) • h (ω * s) with hG
  have e : ∀ t : ℝ, ((r : ℂ) * ω * ((r * ω) * t + u) ^ (-(1 / 2 : ℂ))) • h ((r * ω) * t) =
      (r : ℝ) • G (r * t) := fun t ↦ by
    simp only [hG]
    rw [show (r * ω) * (t : ℂ) = ω * ((r * t : ℝ) : ℂ) by push_cast; ring, ← smul_assoc]
    congr 1
    rw [Complex.real_smul]; push_cast; ring
  simp_rw [e]
  rw [integral_smul, integral_comp_mul_left_Ioi G 0 hr, mul_zero, smul_smul,
    mul_inv_cancel₀ hr.ne', one_smul]

/-! ## Turning the ray -/

/-- The directions passing to the right of `−u`: `Im ω > 0` and `Im(ω·ū) > 0`. -/
def rayCone (u : ℂ) : Set ℂ := {ω | 0 < ω.im ∧ 0 < (ω * conj u).im}

theorem rayCone_im (u ω : ℂ) : (ω * conj u).im = ω.im * u.re - ω.re * u.im := by
  simp [mul_im]; ring

theorem isOpen_rayCone (u : ℂ) : IsOpen (rayCone u) :=
  (isOpen_lt continuous_const continuous_im).inter
    (isOpen_lt continuous_const (continuous_im.comp (continuous_id.mul continuous_const)))

theorem convex_rayCone (u : ℂ) : Convex ℝ (rayCone u) := by
  intro x hx y hy a b ha hb hab
  simp only [rayCone, mem_ofPred_eq, rayCone_im] at hx hy ⊢
  simp only [add_im, add_re, smul_im, smul_re, smul_eq_mul]
  rcases eq_or_lt_of_le ha with ha0 | ha0
  · subst ha0; simp only [zero_add] at hab; subst hab; constructor <;> nlinarith
  · constructor <;> nlinarith

theorem rayCone_slit {u ω : ℂ} (hω : ω ∈ rayCone u) {t : ℝ} (_ht : 0 < t) :
    ω * t + u ∈ slitPlane := by
  obtain ⟨h1, h2⟩ := hω
  rw [rayCone_im] at h2
  by_cases him : (ω * t + u).im = 0
  · left
    have e1 : ω.im * t + u.im = 0 := by simpa using him
    have : ω.im * (ω * t + u).re = ω.im * u.re - ω.re * u.im := by
      simp only [add_re, mul_re, ofReal_re, ofReal_im, mul_zero, sub_zero]
      linear_combination ω.re * e1
    have : 0 < ω.im * (ω * t + u).re := by linarith
    exact pos_of_mul_pos_right this h1.le
  · exact Or.inr him

theorem norm_ge_im_conj (ω z : ℂ) (hω : ω ≠ 0) : |(conj ω * z).im| / ‖ω‖ ≤ ‖z‖ := by
  rw [div_le_iff₀ (norm_pos_iff.2 hω)]
  calc |(conj ω * z).im| ≤ ‖conj ω * z‖ := abs_im_le_norm _
    _ = ‖z‖ * ‖ω‖ := by rw [norm_mul, Complex.norm_conj, mul_comm]

/-- The locally uniform bound for `ω ↦ eichlerN h k u ω` on `Ω(u)`. -/
theorem bound_ray (hyp : EichlerHyp h ρ) {u ω₀ : ℂ} (hω₀ : ω₀ ∈ rayCone u) :
    ∃ r > 0, ∃ g : ℝ → ℝ, IntegrableOn g (Ioi 0) ∧ ∀ ω ∈ ball ω₀ r, ∀ t ∈ Ioi (0 : ℝ),
      ‖(ω * (ω * (t : ℂ) + u) ^ (-(1 / 2 : ℂ))) • h (ω * t)‖ ≤ g t := by
  obtain ⟨h1, h2⟩ := hω₀
  set a := ω₀.im / 2 with ha
  set b := (ω₀ * conj u).im / 2 with hb
  have ha0 : 0 < a := by rw [ha]; linarith
  have hb0 : 0 < b := by rw [hb]; linarith
  set R := ‖ω₀‖ + 1 with hR
  have hR0 : 0 < R := by positivity
  set r := min a (min (b / (‖u‖ + 1)) 1) with hr
  have hr0 : 0 < r := by positivity
  have haR : a ≤ R := by
    rw [ha, hR]; have := abs_im_le_norm ω₀; have := le_abs_self ω₀.im; linarith
  obtain ⟨M, ε, hM, hε, hMb⟩ := cone_bound hyp.holo.continuousOn hyp.law hyp.decay
    (div_pos ha0 hR0) ((div_le_one hR0).2 haR)
  set c0 := b / R with hc0
  have hc00 : 0 < c0 := by positivity
  refine ⟨r, hr0, fun t ↦ R * c0 ^ (-(1 / 2 : ℝ)) * (M * Real.exp (-(ε * a) * t)),
    ((exp_neg_integrableOn_Ioi 0 (mul_pos hε ha0)).const_mul M).const_mul _,
    fun ω hω t ht ↦ ?_⟩
  have ht' : (0 : ℝ) < t := ht
  rw [mem_ball, dist_eq] at hω
  have hra : r ≤ a := min_le_left _ _
  have hrb : r ≤ b / (‖u‖ + 1) := (min_le_right _ _).trans (min_le_left _ _)
  have hr1 : r ≤ 1 := (min_le_right _ _).trans (min_le_right _ _)
  have hωim : a ≤ ω.im := by
    have := abs_im_le_norm (ω - ω₀); rw [sub_im] at this
    have := neg_abs_le (ω.im - ω₀.im); rw [ha] at hra ⊢; linarith
  have hωn : ‖ω‖ ≤ R := by
    have := norm_sub_norm_le ω ω₀; rw [hR]; linarith
  have hω0 : ω ≠ 0 := fun h0 ↦ by rw [h0, zero_im] at hωim; linarith
  have hωb : b ≤ (ω * conj u).im := by
    have e : (ω * conj u).im - (ω₀ * conj u).im = ((ω - ω₀) * conj u).im := by
      simp [mul_im, sub_re, sub_im]; ring
    have h3 : |((ω - ω₀) * conj u).im| ≤ ‖ω - ω₀‖ * ‖u‖ := by
      refine (abs_im_le_norm _).trans ?_; rw [norm_mul, Complex.norm_conj]
    have h4 : ‖ω - ω₀‖ * ‖u‖ ≤ b := by
      have : ‖ω - ω₀‖ * (‖u‖ + 1) ≤ b := by
        have := (le_div_iff₀ (by positivity : (0 : ℝ) < ‖u‖ + 1)).1 hrb
        nlinarith [norm_nonneg u]
      nlinarith [norm_nonneg u, norm_nonneg (ω - ω₀)]
    have := neg_abs_le (((ω - ω₀) * conj u).im)
    rw [hb] at h4 ⊢; linarith
  -- the root
  have hlow : c0 ≤ ‖ω * t + u‖ := by
    have h5 := norm_ge_im_conj ω (ω * t + u) hω0
    have e : (conj ω * (ω * t + u)).im = -(ω * conj u).im := by
      simp [mul_im, mul_re]; ring
    rw [e, abs_neg, abs_of_pos (by linarith)] at h5
    refine le_trans ?_ h5
    rw [hc0]
    exact div_le_div₀ (by linarith) hωb (norm_pos_iff.2 hω0) hωn
  have hroot : ‖(ω * t + u) ^ (-(1 / 2 : ℂ))‖ ≤ c0 ^ (-(1 / 2 : ℝ)) := by
    rw [norm_cpow_neg_half]
    exact Real.rpow_le_rpow_of_nonpos hc00 hlow (by norm_num)
  -- the theta vector
  have hwim : (ω * t).im = ω.im * t := by simp
  have hwn : ‖ω * t‖ = ‖ω‖ * t := by
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos ht']
  have hpos : 0 < (ω * t).im := by rw [hwim]; nlinarith
  have hcone : a / R * ‖ω * t‖ ≤ (ω * t).im := by
    rw [hwn, hwim, div_mul_eq_mul_div, div_le_iff₀ hR0]
    have e1 := mul_le_mul_of_nonneg_left hωn (mul_pos ha0 ht').le
    have e2 := mul_le_mul_of_nonneg_right hωim (mul_pos hR0 ht').le
    nlinarith
  have hhb := hMb _ hpos hcone
  have hexp : Real.exp (-ε * ‖ω * t‖) ≤ Real.exp (-(ε * a) * t) := by
    refine Real.exp_le_exp.2 ?_
    rw [hwn]
    have : a ≤ ‖ω‖ := hωim.trans ((le_abs_self _).trans (abs_im_le_norm ω))
    have := mul_le_mul_of_nonneg_left this (mul_pos hε ht').le
    nlinarith
  rw [norm_smul, norm_mul]
  exact mul_le_mul (mul_le_mul hωn hroot (norm_nonneg _) hR0.le)
    (hhb.trans (mul_le_mul_of_nonneg_left hexp hM)) (norm_nonneg _) (by positivity)

/-- For fixed `u`, the ray integral is holomorphic in the direction `ω ∈ Ω(u)`. -/
theorem differentiableOn_eichlerN_ray (hyp : EichlerHyp h ρ) (k u : ℂ) :
    DifferentiableOn ℂ (fun ω ↦ eichlerN h k u ω) (rayCone u) := by
  refine DifferentiableOn.const_smul ?_ k
  refine differentiableOn_setIntegral_pi (isOpen_rayCone u) measurableSet_Ioi
    (fun ω hω ↦ ?_) (fun t ht ↦ ?_) (fun ω hω ↦ bound_ray hyp hω)
  · have h1 : Measurable (fun t : ℝ ↦ ω * (ω * (t : ℂ) + u) ^ (-(1 / 2 : ℂ))) :=
      measurable_const.mul ((by fun_prop : Measurable fun t : ℝ ↦ ω * (t : ℂ) + u).pow_const _)
    have h2 : ContinuousOn (fun t : ℝ ↦ h (ω * t)) (Ioi 0) :=
      hyp.holo.continuousOn.comp (by fun_prop) fun t ht ↦ by
        have : (0 : ℝ) < t := ht
        change 0 < (ω * t).im
        simp only [mul_im, ofReal_re, ofReal_im, mul_zero, zero_add]
        exact mul_pos hω.1 this
    exact h1.aestronglyMeasurable.smul (h2.aestronglyMeasurable measurableSet_Ioi)
  · intro ω hω
    have ht' : (0 : ℝ) < t := ht
    refine DifferentiableAt.differentiableWithinAt ?_
    have hw : 0 < (ω * t).im := by
      simp only [mul_im, ofReal_re, ofReal_im, mul_zero, zero_add]; exact mul_pos hω.1 ht'
    have hh' : DifferentiableAt ℂ (fun ω : ℂ ↦ h (ω * t)) ω :=
      (hyp.holo.differentiableAt (isOpen_upper.mem_nhds hw)).comp ω (by fun_prop)
    have hc : DifferentiableAt ℂ (fun z : ℂ ↦ (z * t + u) ^ (-(1 / 2 : ℂ))) ω :=
      DifferentiableAt.cpow_const (by fun_prop) (rayCone_slit hω ht')
    exact (differentiableAt_id.mul hc).smul hh'

/-- **The ray may be turned** inside `Ω(u)`. -/
theorem eichlerN_ray_eq (hyp : EichlerHyp h ρ) (k u : ℂ) {ω₁ ω₂ : ℂ} (h₁ : ω₁ ∈ rayCone u)
    (h₂ : ω₂ ∈ rayCone u) : eichlerN h k u ω₁ = eichlerN h k u ω₂ := by
  have hz : EqOn (fun ω ↦ eichlerN h k u ω - eichlerN h k u ω₂) 0 (rayCone u) := by
    refine eqOn_zero_of_seq (isOpen_rayCone u) (convex_rayCone u).isPreconnected
      ((differentiableOn_eichlerN_ray hyp k u).sub (differentiableOn_const _)) h₂
      (tendsto_axis ω₂) (axis_ne (fun h0 ↦ by rw [h0] at h₂; simp [rayCone] at h₂)) fun n ↦ ?_
    rw [mul_comm, eichlerN_smul_real k u ω₂ (axis_pos n), sub_self]
  have := hz h₁
  simpa [sub_eq_zero] using this

/-! ## The imaginary axis -/

theorem bound_rayI (hyp : EichlerHyp h ρ) {u : ℂ} (hu : 0 < u.re ∨ 0 < u.im) :
    ∃ r > 0, ∃ g : ℝ → ℝ, IntegrableOn g (Ioi 0) ∧ ∀ y ∈ ball u r, ∀ t ∈ Ioi (0 : ℝ),
      ‖(I * (I * (t : ℂ) + y) ^ (-(1 / 2 : ℂ))) • h (I * t)‖ ≤ g t := by
  obtain ⟨M, ε, hM, hε, hMb⟩ := cone_bound hyp.holo.continuousOn hyp.law hyp.decay
    one_pos le_rfl
  set m := max u.re u.im / 2 with hm
  have hm0 : 0 < m := by
    rw [hm]; rcases hu with h | h
    · have := le_max_left u.re u.im; linarith
    · have := le_max_right u.re u.im; linarith
  refine ⟨m, hm0, fun t ↦ m ^ (-(1 / 2 : ℝ)) * (M * Real.exp (-ε * t)),
    ((exp_neg_integrableOn_Ioi 0 hε).const_mul _).const_mul _, fun y hy t ht ↦ ?_⟩
  have ht' : (0 : ℝ) < t := ht
  have h1 := abs_im_sub_le hy
  have h2 := abs_re_sub_le hy
  rw [abs_lt] at h1 h2
  have hlow : m ≤ ‖I * t + y‖ := by
    rcases le_total u.im u.re with hc | hc
    · have hmu : m = u.re / 2 := by rw [hm, max_eq_left hc]
      have : m ≤ (I * t + y).re := by simp; linarith
      exact this.trans ((le_abs_self _).trans (abs_re_le_norm _))
    · have hmu : m = u.im / 2 := by rw [hm, max_eq_right hc]
      have : m ≤ (I * t + y).im := by simp; linarith
      exact this.trans ((le_abs_self _).trans (abs_im_le_norm _))
  have hroot : ‖(I * t + y) ^ (-(1 / 2 : ℂ))‖ ≤ m ^ (-(1 / 2 : ℝ)) := by
    rw [norm_cpow_neg_half]
    exact Real.rpow_le_rpow_of_nonpos hm0 hlow (by norm_num)
  have hwim : (I * t).im = t := by simp
  have hwn : ‖I * t‖ = t := by
    rw [norm_mul, norm_I, one_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos ht']
  have hhb := hMb (I * t) (by rw [hwim]; exact ht') (by rw [hwim, hwn, one_mul])
  rw [hwn] at hhb
  rw [norm_smul, norm_mul, norm_I, one_mul]
  exact mul_le_mul hroot hhb (norm_nonneg _) (by positivity)

/-- `u ↦ eichlerN h k u i` is holomorphic on `{Re u > 0} ∪ {Im u > 0}`. -/
theorem differentiableOn_eichlerN_I (hyp : EichlerHyp h ρ) (k : ℂ) :
    DifferentiableOn ℂ (fun u ↦ eichlerN h k u I) {u | 0 < u.re ∨ 0 < u.im} := by
  refine DifferentiableOn.const_smul ?_ k
  have hU : IsOpen {u : ℂ | 0 < u.re ∨ 0 < u.im} :=
    (isOpen_lt continuous_const continuous_re).union (isOpen_lt continuous_const continuous_im)
  refine differentiableOn_setIntegral_pi hU measurableSet_Ioi
    (fun u hu ↦ ?_) (fun t ht ↦ ?_) (fun u hu ↦ bound_rayI hyp hu)
  · have h1 : Measurable (fun t : ℝ ↦ I * (I * (t : ℂ) + u) ^ (-(1 / 2 : ℂ))) :=
      measurable_const.mul ((by fun_prop : Measurable fun t : ℝ ↦ I * (t : ℂ) + u).pow_const _)
    have h2 : ContinuousOn (fun t : ℝ ↦ h (I * t)) (Ioi 0) :=
      hyp.holo.continuousOn.comp (by fun_prop) fun t ht ↦ by
        have : (0 : ℝ) < t := ht
        change 0 < (I * t).im
        simpa using this
    exact h1.aestronglyMeasurable.smul (h2.aestronglyMeasurable measurableSet_Ioi)
  · intro u hu
    have ht' : (0 : ℝ) < t := ht
    refine DifferentiableAt.differentiableWithinAt ?_
    have hs : I * t + u ∈ slitPlane := by
      rcases hu with h | h
      · left; simpa using h
      · right; have : 0 < (I * t + u).im := by simp; linarith
        exact this.ne'
    have hc : DifferentiableAt ℂ (fun z : ℂ ↦ (I * t + z) ^ (-(1 / 2 : ℂ))) u :=
      DifferentiableAt.cpow_const (by fun_prop) hs
    exact (differentiableAt_const _ |>.mul hc).smul (differentiableAt_const _)

/-! ## The limit of the turned rays -/

/-- For `Re u > 0 > Im u`: the integral along the imaginary axis equals the one along the ray
through `−u` (which passes through the branch point `−u`). -/
theorem eichlerN_I_eq_ray (hyp : EichlerHyp h ρ) (k : ℂ) {u : ℂ} (hre : 0 < u.re)
    (him : u.im < 0) : eichlerN h k u I = eichlerN h k u (-u) := by
  set c : ℕ → ℝ := fun n ↦ 1 / ((n : ℝ) + 1) with hc
  have hc0 : ∀ n, 0 < c n := fun n ↦ by positivity
  have hc1 : ∀ n, c n ≤ 1 := fun n ↦ by
    rw [hc]; simp only; rw [div_le_one (by positivity)]; linarith [n.cast_nonneg (α := ℝ)]
  have hcl : Tendsto c atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  set ω : ℕ → ℂ := fun n ↦ -u + I * c n with hω
  have hIc : I ∈ rayCone u := ⟨by simp, by rw [rayCone_im]; simpa using hre⟩
  have hωc : ∀ n, ω n ∈ rayCone u := fun n ↦ ⟨by simp [hω]; linarith [hc0 n], by
    rw [rayCone_im]; simp [hω]; nlinarith [hc0 n]⟩
  have heq : ∀ n, eichlerN h k u (ω n) = eichlerN h k u I := fun n ↦
    eichlerN_ray_eq hyp k u (hωc n) hIc
  -- dominated convergence
  obtain ⟨M, ε, hM, hε, hMb⟩ := cone_bound hyp.holo.continuousOn hyp.law hyp.decay
    (σ := -u.im / (‖u‖ + 1)) (by apply div_pos <;> [linarith; positivity])
    ((div_le_one (by positivity)).2 (by
      have := neg_le_abs u.im; have := abs_im_le_norm u; linarith))
  set F : ℕ → ℝ → Fin d → ℂ := fun n t ↦
    (ω n * (ω n * (t : ℂ) + u) ^ (-(1 / 2 : ℂ))) • h (ω n * t) with hF
  set F0 : ℝ → Fin d → ℂ := fun t ↦
    (-u * (-u * (t : ℂ) + u) ^ (-(1 / 2 : ℂ))) • h (-u * t) with hF0
  set bnd : ℝ → ℝ := fun t ↦ (‖u‖ + 1) * u.re ^ (-(1 / 2 : ℝ)) * M *
    (|1 - t| ^ (-(1 / 2 : ℝ)) * Real.exp (-(ε * -u.im) * t)) with hbnd
  have hlim : Tendsto (fun n ↦ ∫ t in Ioi (0 : ℝ), F n t) atTop
      (𝓝 (∫ t in Ioi (0 : ℝ), F0 t)) := by
    refine tendsto_integral_of_dominated_convergence bnd (fun n ↦ ?_) ?_ (fun n ↦ ?_) ?_
    · have h1 : Measurable (fun t : ℝ ↦ ω n * (ω n * (t : ℂ) + u) ^ (-(1 / 2 : ℂ))) :=
        measurable_const.mul
          ((by fun_prop : Measurable fun t : ℝ ↦ ω n * (t : ℂ) + u).pow_const _)
      have h2 : ContinuousOn (fun t : ℝ ↦ h (ω n * t)) (Ioi 0) :=
        hyp.holo.continuousOn.comp (by fun_prop) fun t ht ↦ by
          have : (0 : ℝ) < t := ht
          change 0 < (ω n * t).im
          simp only [mul_im, ofReal_re, ofReal_im, mul_zero, zero_add]
          exact mul_pos (hωc n).1 this
      exact h1.aestronglyMeasurable.smul (h2.aestronglyMeasurable measurableSet_Ioi)
    · exact (integrableOn_abs_sub_rpow_exp (mul_pos hε (by linarith))).const_mul _
    · filter_upwards [ae_restrict_mem measurableSet_Ioi,
        ae_restrict_of_ae (Measure.ae_ne volume (1 : ℝ))] with t ht ht1
      have ht' : (0 : ℝ) < t := ht
      have hωn : ‖ω n‖ ≤ ‖u‖ + 1 := by
        calc ‖ω n‖ ≤ ‖-u‖ + ‖I * (c n : ℂ)‖ := norm_add_le _ _
          _ ≤ ‖u‖ + 1 := by
            rw [norm_neg, norm_mul, norm_I, one_mul, Complex.norm_real, Real.norm_eq_abs,
              abs_of_pos (hc0 n)]
            linarith [hc1 n]
      have hlow : u.re * |1 - t| ≤ ‖ω n * t + u‖ := by
        have e : (ω n * t + u).re = u.re * (1 - t) := by simp [hω]; ring
        calc u.re * |1 - t| = |(ω n * t + u).re| := by rw [e, abs_mul, abs_of_pos hre]
          _ ≤ _ := abs_re_le_norm _
      have hroot : ‖(ω n * t + u) ^ (-(1 / 2 : ℂ))‖ ≤
          u.re ^ (-(1 / 2 : ℝ)) * |1 - t| ^ (-(1 / 2 : ℝ)) := by
        rw [norm_cpow_neg_half]
        have h1 := ht1
        have hpos : 0 < u.re * |1 - t| := mul_pos hre (abs_pos.2 (sub_ne_zero.2 (Ne.symm h1)))
        rw [← Real.mul_rpow hre.le (abs_nonneg _)]
        exact Real.rpow_le_rpow_of_nonpos hpos hlow (by norm_num)
      have hwim : (ω n * t).im = (-u.im + c n) * t := by simp [hω]
      have hwn : ‖ω n * t‖ = ‖ω n‖ * t := by
        rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos ht']
      have hpos : 0 < (ω n * t).im := by rw [hwim]; nlinarith [hc0 n]
      have hcone : -u.im / (‖u‖ + 1) * ‖ω n * t‖ ≤ (ω n * t).im := by
        rw [hwn, hwim, div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
        have e1 := mul_le_mul_of_nonneg_left hωn (mul_pos (by linarith : 0 < -u.im) ht').le
        have e2 := mul_nonneg (hc0 n).le (mul_nonneg ht'.le (by positivity : (0 : ℝ) ≤ ‖u‖ + 1))
        nlinarith [e1, e2]
      have hhb := hMb _ hpos hcone
      have hexp : Real.exp (-ε * ‖ω n * t‖) ≤ Real.exp (-(ε * -u.im) * t) := by
        refine Real.exp_le_exp.2 ?_
        rw [hwn]
        have : -u.im ≤ ‖ω n‖ := by
          have := abs_im_le_norm (ω n)
          have e : (ω n).im = -u.im + c n := by simp [hω]
          rw [e] at this
          have := le_abs_self (-u.im + c n); linarith [hc0 n]
        have := mul_le_mul_of_nonneg_left this (mul_pos hε ht').le
        nlinarith
      simp only [hF, hbnd]
      rw [norm_smul, norm_mul]
      calc ‖ω n‖ * ‖(ω n * t + u) ^ (-(1 / 2 : ℂ))‖ * ‖h (ω n * t)‖
          ≤ (‖u‖ + 1) * (u.re ^ (-(1 / 2 : ℝ)) * |1 - t| ^ (-(1 / 2 : ℝ))) *
              (M * Real.exp (-(ε * -u.im) * t)) :=
            mul_le_mul (mul_le_mul hωn hroot (norm_nonneg _) (by positivity))
              (hhb.trans (mul_le_mul_of_nonneg_left hexp hM)) (norm_nonneg _) (by positivity)
        _ = _ := by ring
    · filter_upwards [ae_restrict_mem measurableSet_Ioi,
        ae_restrict_of_ae (Measure.ae_ne volume (1 : ℝ))] with t ht ht1
      have ht' : (0 : ℝ) < t := ht
      have hωl : Tendsto ω atTop (𝓝 (-u)) := by
        have := ((continuous_ofReal.tendsto _).comp hcl).const_mul I
        simpa [hω] using tendsto_const_nhds.add this
      have hs : -u * t + u ∈ slitPlane := by
        right
        have : (-u * t + u).im = u.im * (1 - t) := by simp; ring
        rw [this]
        exact mul_ne_zero him.ne (sub_ne_zero.2 (Ne.symm ht1))
      have hw : 0 < (-u * t).im := by simp; nlinarith
      have hcont : ContinuousAt (fun w : ℂ ↦ (w * (w * (t : ℂ) + u) ^ (-(1 / 2 : ℂ))) •
          h (w * t)) (-u) := by
        refine ContinuousAt.smul (continuousAt_id.mul ?_) ?_
        · exact (by fun_prop : ContinuousAt (fun w : ℂ ↦ w * (t : ℂ) + u) (-u)).cpow
            continuousAt_const hs
        · exact ContinuousAt.comp (g := h)
            (hyp.holo.continuousOn.continuousAt (isOpen_upper.mem_nhds hw))
            (by fun_prop : ContinuousAt (fun w : ℂ ↦ w * (t : ℂ)) (-u))
      exact hcont.tendsto.comp hωl
  have h1 : Tendsto (fun n ↦ eichlerN h k u (ω n)) atTop (𝓝 (eichlerN h k u (-u))) :=
    hlim.const_smul k
  simp_rw [heq] at h1
  exact tendsto_nhds_unique tendsto_const_nhds h1

/-! ## The period integral on the cut plane -/

/-- The period integral `k·∫₀^{i∞} h(w)(w + u)^{−1/2} dw` on the cut plane: along the ray
through `−u` for `Im u < 0` (the limit of the rays passing to the right of `−u`), along the
imaginary axis otherwise. -/
def eichlerP (h : ℂ → Fin d → ℂ) (k u : ℂ) : Fin d → ℂ :=
  if u.im < 0 then eichlerN h k u (-u) else eichlerN h k u I

theorem eichlerP_of_im_neg (k : ℂ) {u : ℂ} (hu : u.im < 0) :
    eichlerP h k u = eichlerN h k u (-u) := by
  simp [eichlerP, hu]

theorem eichlerP_of_im_nonneg (k : ℂ) {u : ℂ} (hu : 0 ≤ u.im) :
    eichlerP h k u = eichlerN h k u I := by
  simp [eichlerP, not_lt.2 hu]

theorem eichlerP_of_re_pos (hyp : EichlerHyp h ρ) (k : ℂ) {u : ℂ} (hu : 0 < u.re) :
    eichlerP h k u = eichlerN h k u I := by
  rcases lt_or_ge u.im 0 with h1 | h1
  · rw [eichlerP_of_im_neg k h1, eichlerN_I_eq_ray hyp k hu h1]
  · exact eichlerP_of_im_nonneg k h1

/-- **The period integral is holomorphic on the cut plane.** -/
theorem differentiableOn_eichlerP (hyp : EichlerHyp h ρ) (k : ℂ) :
    DifferentiableOn ℂ (eichlerP h k) slitPlane := by
  intro u hu
  refine DifferentiableAt.differentiableWithinAt ?_
  rcases lt_trichotomy u.im 0 with h1 | h1 | h1
  · have hd := (differentiableOn_eichlerN hyp k).differentiableAt (isOpen_lower.mem_nhds h1)
    refine hd.congr_of_eventuallyEq ?_
    filter_upwards [isOpen_lower.mem_nhds h1] with v hv
    exact eichlerP_of_im_neg k hv
  · have hre : 0 < u.re := by
      rcases hu with h | h
      · exact h
      · exact absurd h1 h
    have hU : IsOpen {u : ℂ | 0 < u.re} := isOpen_lt continuous_const continuous_re
    have hd := ((differentiableOn_eichlerN_I hyp k).mono
      (show {v : ℂ | 0 < v.re} ⊆ {u | 0 < u.re ∨ 0 < u.im} from fun v hv ↦ Or.inl hv)
      ).differentiableAt (hU.mem_nhds hre)
    refine hd.congr_of_eventuallyEq ?_
    filter_upwards [hU.mem_nhds hre] with v hv
    exact eichlerP_of_re_pos hyp k hv
  · have hd := ((differentiableOn_eichlerN_I hyp k).mono
      (show {v : ℂ | 0 < v.im} ⊆ {u | 0 < u.re ∨ 0 < u.im} from fun v hv ↦ Or.inr hv)
      ).differentiableAt (isOpen_upper.mem_nhds h1)
    refine hd.congr_of_eventuallyEq ?_
    filter_upwards [isOpen_upper.mem_nhds h1] with v hv
    exact eichlerP_of_im_nonneg k (le_of_lt hv)

theorem isPreconnected_slitPlane : IsPreconnected slitPlane :=
  (starConvex_one_slitPlane.isPathConnected one_mem_slitPlane).isConnected.isPreconnected

/-- **Uniqueness of the continuation**: a holomorphic function on the cut plane that equals
the period integral on the upper half-plane is `eichlerP`. -/
theorem eqOn_eichlerP (hyp : EichlerHyp h ρ) (k : ℂ) {N : ℂ → Fin d → ℂ}
    (hN : DifferentiableOn ℂ N slitPlane) (hNu : ∀ u : ℂ, 0 < u.im → N u = eichlerN h k u I) :
    EqOn N (eichlerP h k) slitPlane := by
  have hd := (hN.sub (differentiableOn_eichlerP hyp k)).analyticOnNhd isOpen_slitPlane
  have hI : I ∈ slitPlane := Or.inr (by simp)
  have h0 := hd.eqOn_zero_of_preconnected_of_eventuallyEq_zero isPreconnected_slitPlane hI
    (by
      filter_upwards [isOpen_upper.mem_nhds (show (0 : ℝ) < I.im by simp)] with v hv
      simp only [Pi.sub_apply, Pi.zero_apply]
      rw [hNu v hv, eichlerP_of_im_nonneg k (le_of_lt hv), sub_self])
  intro v hv
  have := h0 hv
  simpa [sub_eq_zero] using this

/-! ## At a cusp on the real axis -/

theorem norm_vert_integrand_le (hyp : EichlerHyp h ρ) {x₀ : ℝ} {u : ℂ} (hu : 0 < u.im) {B : ℝ}
    (hB : ∀ s : ℝ, 0 < s → s ≤ 1 → ‖h (x₀ + I * s)‖ ≤ B) :
    ∃ C δ : ℝ, 0 < δ ∧ ∀ s : ℝ, 0 < s →
      ‖(I * ((x₀ : ℂ) + I * s + u) ^ (-(1 / 2 : ℂ))) • h (x₀ + I * s)‖ ≤
        u.im ^ (-(1 / 2 : ℝ)) * (C * Real.exp (-δ * s)) := by
  obtain ⟨C, δ, hδ, hC⟩ := hyp.decay
  have hB0 : 0 ≤ B := (norm_nonneg _).trans (hB 1 one_pos le_rfl)
  have hC0 : 0 ≤ C := by
    have := (norm_nonneg _).trans (hC I (by simp))
    exact nonneg_of_mul_nonneg_left this (Real.exp_pos _)
  refine ⟨(B + C) * Real.exp δ, δ, hδ, fun s hs ↦ ?_⟩
  have hroot : ‖((x₀ : ℂ) + I * s + u) ^ (-(1 / 2 : ℂ))‖ ≤ u.im ^ (-(1 / 2 : ℝ)) := by
    rw [norm_cpow_neg_half]
    refine Real.rpow_le_rpow_of_nonpos hu ?_ (by norm_num)
    have : u.im ≤ ((x₀ : ℂ) + I * s + u).im := by simp; linarith
    exact this.trans ((le_abs_self _).trans (abs_im_le_norm _))
  have hh : ‖h (x₀ + I * s)‖ ≤ (B + C) * Real.exp δ * Real.exp (-δ * s) := by
    rcases le_or_gt s 1 with h1 | h1
    · have e : 1 ≤ Real.exp δ * Real.exp (-δ * s) := by
        rw [← Real.exp_add]; exact Real.one_le_exp (by nlinarith)
      calc ‖h (x₀ + I * s)‖ ≤ B := hB s hs h1
        _ ≤ (B + C) * 1 := by linarith
        _ ≤ (B + C) * (Real.exp δ * Real.exp (-δ * s)) :=
            mul_le_mul_of_nonneg_left e (by positivity)
        _ = _ := by ring
    · have him : ((x₀ : ℂ) + I * s).im = s := by simp
      have := hC (x₀ + I * s) (by rw [him]; exact h1.le)
      rw [him] at this
      calc ‖h (x₀ + I * s)‖ ≤ C * Real.exp (-δ * s) := this
        _ ≤ (B + C) * Real.exp δ * Real.exp (-δ * s) := by
            refine mul_le_mul_of_nonneg_right ?_ (Real.exp_pos _).le
            have := Real.one_le_exp hδ.le
            nlinarith
  rw [norm_smul, norm_mul, norm_I, one_mul]
  exact mul_le_mul hroot hh (norm_nonneg _) (by positivity)

/-- The vertical integrand from a real point `x₀` at which `h` is bounded is integrable. -/
theorem integrableOn_vert_cusp (hyp : EichlerHyp h ρ) {x₀ : ℝ} {u : ℂ} (hu : 0 < u.im)
    {B : ℝ} (hB : ∀ s : ℝ, 0 < s → s ≤ 1 → ‖h (x₀ + I * s)‖ ≤ B) :
    IntegrableOn (fun s : ℝ ↦ (I * ((x₀ : ℂ) + I * s + u) ^ (-(1 / 2 : ℂ))) • h (x₀ + I * s))
      (Ioi 0) := by
  obtain ⟨C, δ, hδ, hb⟩ := norm_vert_integrand_le hyp hu hB
  refine Integrable.mono' (((exp_neg_integrableOn_Ioi 0 hδ).const_mul C).const_mul
    (u.im ^ (-(1 / 2 : ℝ)))) ?_ ?_
  · have h1 : Measurable (fun s : ℝ ↦ I * ((x₀ : ℂ) + I * s + u) ^ (-(1 / 2 : ℂ))) :=
      measurable_const.mul
        ((by fun_prop : Measurable fun s : ℝ ↦ (x₀ : ℂ) + I * s + u).pow_const _)
    have h2 : ContinuousOn (fun s : ℝ ↦ h (x₀ + I * s)) (Ioi 0) :=
      hyp.holo.continuousOn.comp (by fun_prop) fun s hs ↦ by
        have : (0 : ℝ) < s := hs
        change 0 < ((x₀ : ℂ) + I * s).im
        simpa using this
    exact h1.aestronglyMeasurable.smul (h2.aestronglyMeasurable measurableSet_Ioi)
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with s hs
    exact hb s hs

/-- `eichlerQ h k (x₀ + iη) u → eichlerQ h k x₀ u` as `η → 0⁺`. -/
theorem tendsto_eichlerQ_vert (hyp : EichlerHyp h ρ) (k : ℂ) {x₀ : ℝ} {u : ℂ}
    (hu : 0 < u.im) {B : ℝ} (hB : ∀ s : ℝ, 0 < s → s ≤ 1 → ‖h (x₀ + I * s)‖ ≤ B) :
    Tendsto (fun η : ℝ ↦ eichlerQ h k (x₀ + I * η) u) (𝓝[>] 0)
      (𝓝 (eichlerQ h k x₀ u)) := by
  set G : ℝ → Fin d → ℂ := fun s ↦ (I * ((x₀ : ℂ) + I * s + u) ^ (-(1 / 2 : ℂ))) •
    h (x₀ + I * s) with hG
  have hGi : IntegrableOn G (Ioi 0) := integrableOn_vert_cusp hyp hu hB
  have e : ∀ η : ℝ, 0 ≤ η → eichlerQ h k (x₀ + I * η) u =
      k • ∫ s in Ioi (0 : ℝ), (Ioi η).indicator G s := fun η hη ↦ by
    rw [setIntegral_indicator measurableSet_Ioi, Ioi_inter_Ioi, max_eq_right hη,
      integral_Ioi_shift G η]
    unfold eichlerQ
    congr 1
    refine integral_congr_ae (Eventually.of_forall fun s ↦ ?_)
    simp only [hG]
    rw [show (x₀ : ℂ) + I * η + I * s = x₀ + I * ((s + η : ℝ) : ℂ) by push_cast; ring]
  have e0 : eichlerQ h k x₀ u = k • ∫ s in Ioi (0 : ℝ), G s := rfl
  rw [e0]
  refine Tendsto.congr' (eventually_nhdsWithin_of_forall fun η (hη : 0 < η) ↦
    (e η hη.le).symm) ?_
  refine Tendsto.const_smul ?_ k
  refine tendsto_integral_filter_of_dominated_convergence (fun s ↦ ‖G s‖) ?_ ?_ hGi.norm ?_
  · exact Eventually.of_forall fun η ↦
      (hGi.aestronglyMeasurable.indicator measurableSet_Ioi)
  · exact Eventually.of_forall fun η ↦ Eventually.of_forall fun s ↦ by
      rw [Set.indicator]; split_ifs <;> simp
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with s hs
    have hs' : (0 : ℝ) < s := hs
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [Ioo_mem_nhdsGT hs'] with η hη
    rw [Set.indicator_of_mem (show s ∈ Ioi η from hη.2)]

/-- On the horizontal segment from `x₀ + i·Im a` to `a` (inside the sector
`|Re w − x₀| ≤ Im w ≤ 1`, where `|h| ≤ B`), `eichlerQ h k · u` moves by at most
`|Re a − x₀|·|k|·(Im u)^{−1/2}·B`. -/
theorem norm_eichlerQ_sub_le (hyp : EichlerHyp h ρ) (k : ℂ) {x₀ : ℝ} {u : ℂ} (hu : 0 < u.im)
    {B : ℝ} (hB : ∀ w : ℂ, 0 < w.im → w.im ≤ 1 → |w.re - x₀| ≤ w.im → ‖h w‖ ≤ B) {a : ℂ}
    (ha : 0 < a.im) (ha1 : a.im ≤ 1) (hsec : |a.re - x₀| ≤ a.im) :
    ‖eichlerQ h k a u - eichlerQ h k (x₀ + I * a.im) u‖ ≤
      |a.re - x₀| * (‖k‖ * (u.im ^ (-(1 / 2 : ℝ)) * B)) := by
  set r : ℝ := a.re - x₀ with hr
  set p : ℝ → ℂ := fun s ↦ (x₀ + I * a.im) + (s * r : ℝ) with hp
  have hp0 : p 0 = x₀ + I * a.im := by simp [hp]
  have hp1 : p 1 = a := by
    apply Complex.ext <;> simp [hp, hr]
  have hpim : ∀ s, (p s).im = a.im := fun s ↦ by simp [hp]
  have hpre : ∀ s, (p s).re - x₀ = s * r := fun s ↦ by simp [hp]
  set f : ℝ → Fin d → ℂ := fun s ↦ eichlerQ h k (p s) u with hf
  set f' : ℝ → Fin d → ℂ := fun s ↦ (r : ℂ) • -(k • ((p s + u) ^ (-(1 / 2 : ℂ)) • h (p s)))
    with hf'
  have hd : ∀ s, HasDerivAt f (f' s) s := fun s ↦ by
    have h1 := hasDerivAt_eichlerQ hyp k (a := p s) (by rw [hpim]; exact ha) hu
    have h2 : HasDerivAt p (r : ℂ) s := by
      have : HasDerivAt (fun s : ℝ ↦ ((s * r : ℝ) : ℂ)) (r : ℂ) s := by
        have := ((hasDerivAt_id s).mul_const r).ofReal_comp
        simpa using this
      simpa [hp] using this.const_add ((x₀ : ℂ) + I * a.im)
    have := h1.scomp s h2
    simpa [hf, hf', Function.comp_def] using this
  have hbound : ∀ s ∈ Ico (0 : ℝ) 1, ‖f' s‖ ≤ |r| * (‖k‖ * (u.im ^ (-(1 / 2 : ℝ)) * B)) := by
    intro s hs
    have hroot : ‖(p s + u) ^ (-(1 / 2 : ℂ))‖ ≤ u.im ^ (-(1 / 2 : ℝ)) := by
      rw [norm_cpow_neg_half]
      refine Real.rpow_le_rpow_of_nonpos hu ?_ (by norm_num)
      have : u.im ≤ (p s + u).im := by rw [add_im, hpim]; linarith
      exact this.trans ((le_abs_self _).trans (abs_im_le_norm _))
    have hhb : ‖h (p s)‖ ≤ B := by
      refine hB _ (by rw [hpim]; exact ha) (by rw [hpim]; exact ha1) ?_
      rw [hpre, hpim, abs_mul, abs_of_nonneg hs.1]
      calc s * |r| ≤ 1 * |r| := mul_le_mul_of_nonneg_right hs.2.le (abs_nonneg _)
        _ = |r| := one_mul _
        _ ≤ a.im := hsec
    simp only [hf']
    rw [norm_smul, norm_neg, norm_smul, norm_smul, Complex.norm_real, Real.norm_eq_abs]
    gcongr
  have := norm_image_sub_le_of_norm_deriv_le_segment_01'
    (fun s _ ↦ (hd s).hasDerivWithinAt) hbound
  simpa [hf, hp0, hp1] using this

/-- An odd periodic theta series of weight 3/2 is bounded in the sector `|Re v| ≤ Im v ≤ 1`. -/
theorem oddCharTheta_bdd_sector {M : ℕ} (hM : 0 < M) {c : ℤ → ℂ}
    (hper : Function.Periodic c (M : ℤ)) (hodd : ∀ n, c (-n) = -c n) :
    ∃ B : ℝ, ∀ v : ℂ, 0 < v.im → |v.re| ≤ v.im → v.im ≤ 1 → ‖oddCharTheta M c v‖ ≤ B := by
  have hMr : (0 : ℝ) < M := by exact_mod_cast hM
  obtain ⟨C1, hC1, h1⟩ := oddCharTheta_cusp_le hM hper hodd (Y := 1 / 2) (by norm_num)
  obtain ⟨C2, hC2, h2⟩ := oddCharTheta_norm_le hM (fun n ↦ periodic_norm_le hM hper n)
    (Y := 1 / 2) (by norm_num)
  set a : ℝ := π / (2 * M) with ha
  have ha0 : 0 < a := by positivity
  refine ⟨C1 * (2 / a ^ 2) + C2, fun v hv hre hv1 ↦ ?_⟩
  have hv0 : v ≠ 0 := fun h0 ↦ by rw [h0, zero_im] at hv; exact lt_irrefl _ hv
  have hn : 0 < ‖v‖ := norm_pos_iff.2 hv0
  have hsq : ‖v‖ ^ 2 ≤ 2 * v.im ^ 2 := by
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
    have := abs_le.1 hre
    nlinarith
  have hvim : v.im ≤ ‖v‖ := (le_abs_self _).trans (abs_im_le_norm v)
  have hinv : (-1 / v).im = v.im / ‖v‖ ^ 2 := by
    rw [neg_div, neg_im, one_div, inv_im, neg_div, neg_neg, Complex.normSq_eq_norm_sq]
  rcases le_or_gt ‖v‖ 1 with hl | hl
  · have hY : 1 / (2 * ‖v‖) ≤ (-1 / v).im := by
      rw [hinv, div_le_div_iff₀ (by positivity) (by positivity)]
      nlinarith
    have hY' : (1 : ℝ) / 2 ≤ (-1 / v).im := by
      refine le_trans ?_ hY
      rw [div_le_div_iff₀ (by norm_num) (by positivity)]; linarith
    have hb := h1 v hv hY'
    have hexp : Real.exp (-π * (-1 / v).im / M) ≤ Real.exp (-(a / ‖v‖)) := by
      refine Real.exp_le_exp.2 ?_
      have : a / ‖v‖ = π / M * (1 / (2 * ‖v‖)) := by rw [ha]; field_simp
      rw [this, neg_mul, neg_div, neg_le_neg_iff, mul_div_right_comm]
      exact mul_le_mul_of_nonneg_left hY (by positivity)
    have hr := rpow_mul_exp_inv_le ha0 hn hl
    calc ‖oddCharTheta M c v‖ ≤ C1 * ‖v‖ ^ (-(3 / 2 : ℝ)) * Real.exp (-π * (-1 / v).im / M) := hb
      _ ≤ C1 * (‖v‖ ^ (-(3 / 2 : ℝ)) * Real.exp (-(a / ‖v‖))) := by
          rw [mul_assoc]; gcongr
      _ ≤ C1 * (2 / a ^ 2) := by gcongr
      _ ≤ _ := by linarith
  · have hY : (1 : ℝ) / 2 ≤ v.im := by nlinarith
    have hb := h2 v hY
    have : Real.exp (-π * v.im / M) ≤ 1 := Real.exp_le_one_iff.2 (by
      have : 0 ≤ π * v.im / M := by positivity
      rw [neg_mul, neg_div]; linarith)
    have : 0 ≤ C1 * (2 / a ^ 2) := by positivity
    nlinarith

end QSeries.Modular

end
