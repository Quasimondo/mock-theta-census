module

public import MockTheta.N77PV274F
import Mathlib.Tactic

/-!
# Kernels as functions of `(τ, t)`: the integral operator `2i ∫_t^∞ φ(τ; u) du`

`D = {(τ, t) : 0 < Im τ < 2t}`, `U_t = {τ : 0 < Im τ < 2t}`. A kernel `K` is *good with rate
`c ≥ 0`* (`n77_pp_Good c K`) if it is continuous on `D`, holomorphic in `τ ∈ U_t` for every `t`,
and `|K(τ; u)| ≤ C_δ (u^A + u^{−A}) e^{−c(2u − Im τ)}` whenever `Im τ + δ ≤ 2u`.

* `n77_pp_core`: for `φ` good with rate `c > 0`, `Φ(τ; t) = 2i ∫_t^∞ φ(τ; u) du` is good with
  rate `c`, `τ ↦ Φ(τ; Im τ)` is real differentiable on `ℍ` and `∂/∂τ̄ Φ(τ; Im τ) = φ(τ; Im τ)`.
-/

@[expose] public section

open Complex Filter Topology Set MeasureTheory Metric
open scoped Real ComplexConjugate Interval

noncomputable section

namespace MockTheta.N77

/-- `D = {(τ, t) : 0 < Im τ < 2t}`. -/
def n77_pp_D : Set (ℂ × ℝ) := {p | 0 < p.1.im ∧ p.1.im < 2 * p.2}

/-- `U_t = {τ : 0 < Im τ < 2t}`. -/
def n77_pp_U (t : ℝ) : Set ℂ := {τ | 0 < τ.im ∧ τ.im < 2 * t}

lemma n77_pp_D_open : IsOpen n77_pp_D :=
  (isOpen_lt continuous_const (continuous_im.comp continuous_fst)).inter
    (isOpen_lt (continuous_im.comp continuous_fst) (continuous_const.mul continuous_snd))

lemma n77_pp_U_open (t : ℝ) : IsOpen (n77_pp_U t) :=
  (isOpen_lt continuous_const continuous_im).inter (isOpen_lt continuous_im continuous_const)

/-- Good kernels with rate `c`. -/
def n77_pp_Good (c : ℝ) (K : ℂ → ℝ → ℂ) : Prop :=
  ContinuousOn (fun p : ℂ × ℝ ↦ K p.1 p.2) n77_pp_D ∧
  (∀ t, DifferentiableOn ℂ (fun τ ↦ K τ t) (n77_pp_U t)) ∧
  ∃ A : ℝ, 0 ≤ A ∧ ∀ δ : ℝ, 0 < δ → ∃ C : ℝ, 0 ≤ C ∧ ∀ τ : ℂ, ∀ u : ℝ, 0 < τ.im → τ.im + δ ≤ 2 * u →
    ‖K τ u‖ ≤ C * (u ^ A + u ^ (-A)) * Real.exp (-(c * (2 * u - τ.im)))

/-! ### Elementary bounds -/

lemma n77_pp_rpow_le_sum {u x A : ℝ} (hu : 0 < u) (hx : |x| ≤ A) : u ^ x ≤ u ^ A + u ^ (-A) := by
  have h1 := abs_le.1 hx
  rcases le_total 1 u with h | h
  · have := Real.rpow_le_rpow_of_exponent_le h h1.2
    linarith [Real.rpow_pos_of_pos hu (-A)]
  · have := Real.rpow_le_rpow_of_exponent_ge hu h (by linarith : -A ≤ x)
    linarith [Real.rpow_pos_of_pos hu A]

lemma n77_pp_one_le_sum {t A : ℝ} (ht : 0 < t) (hA : 0 ≤ A) : 1 ≤ t ^ A + t ^ (-A) := by
  have := n77_pp_rpow_le_sum ht (x := 0) (by simpa using hA)
  simpa using this

lemma n77_pp_exp_split (c u t y : ℝ) :
    Real.exp (-(c * (2 * u - y))) =
      Real.exp (-(c * (2 * t - y))) * Real.exp (-((2 * c) * (u - t))) := by
  rw [← Real.exp_add]; ring_nf

/-- `∫_t^∞ (u^A + u^{−A}) e^{−b(u−t)} du ≤ K (t^A + t^{−A})`, uniformly in `t > 0`. -/
lemma n77_pp_int_poly {b A : ℝ} (hb : 0 < b) (hA : 0 ≤ A) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ t : ℝ, 0 < t →
      IntegrableOn (fun u ↦ (u ^ A + u ^ (-A)) * Real.exp (-(b * (u - t)))) (Ioi t) ∧
      ∫ u in Ioi t, (u ^ A + u ^ (-A)) * Real.exp (-(b * (u - t))) ≤ K * (t ^ A + t ^ (-A)) := by
  obtain ⟨K₁, hK₁, hk₁⟩ := n77_pp_rpow_exp_le hA (half_pos hb)
  refine ⟨(2 ^ A + 1) / b + 2 ^ A * K₁ * (2 / b), by positivity, fun t ht ↦ ?_⟩
  have he : ∀ a : ℝ, 0 < a → IntegrableOn (fun u ↦ Real.exp (-(a * (u - t)))) (Ioi t) ∧
      ∫ u in Ioi t, Real.exp (-(a * (u - t))) = 1 / a := fun a ha ↦ by
    have e : (fun u ↦ Real.exp (-(a * (u - t)))) =
        fun u ↦ Real.exp (a * t) * Real.exp (-a * u) := by
      funext u; rw [← Real.exp_add]; ring_nf
    rw [e]
    refine ⟨(exp_neg_integrableOn_Ioi t ha).const_mul _, ?_⟩
    rw [integral_const_mul, integral_exp_mul_Ioi (by linarith : -a < 0), neg_div_neg_eq,
      ← mul_div_assoc, ← Real.exp_add, show a * t + -a * t = 0 by ring, Real.exp_zero]
  obtain ⟨hi1, hv1⟩ := he b hb
  obtain ⟨hi2, hv2⟩ := he (b / 2) (half_pos hb)
  set M : ℝ → ℝ := fun u ↦ (2 ^ A * t ^ A + t ^ (-A)) * Real.exp (-(b * (u - t))) +
    2 ^ A * K₁ * Real.exp (-(b / 2 * (u - t)))
  have hMi : IntegrableOn M (Ioi t) := (hi1.const_mul _).add (hi2.const_mul _)
  have hle : ∀ u ∈ Ioi t, (u ^ A + u ^ (-A)) * Real.exp (-(b * (u - t))) ≤ M u := by
    intro u hu
    have hu : t < u := hu
    have hu0 : 0 < u := ht.trans hu
    have h1 : u ^ (-A) ≤ t ^ (-A) := Real.rpow_le_rpow_of_nonpos ht hu.le (by linarith)
    have h2 : u ^ A ≤ 2 ^ A * (t ^ A + (u - t) ^ A) := by
      have hm : u ≤ 2 * max t (u - t) := by
        rcases le_total t (u - t) with h | h
        · rw [max_eq_right h]; linarith
        · rw [max_eq_left h]; linarith
      calc u ^ A ≤ (2 * max t (u - t)) ^ A := Real.rpow_le_rpow hu0.le hm hA
        _ = 2 ^ A * (max t (u - t)) ^ A := Real.mul_rpow (by norm_num) (le_max_of_le_left ht.le)
        _ ≤ 2 ^ A * (t ^ A + (u - t) ^ A) := by
            gcongr
            rcases le_total t (u - t) with h | h
            · rw [max_eq_right h]
              linarith [Real.rpow_nonneg ht.le A]
            · rw [max_eq_left h]
              linarith [Real.rpow_nonneg (by linarith : (0 : ℝ) ≤ u - t) A]
    have h3 : (u - t) ^ A * Real.exp (-(b * (u - t))) ≤ K₁ * Real.exp (-(b / 2 * (u - t))) := by
      have := hk₁ (u - t) (by linarith)
      have e : Real.exp (-(b * (u - t))) =
          Real.exp (-(b / 2 * (u - t))) * Real.exp (-(b / 2 * (u - t))) := by
        rw [← Real.exp_add]; ring_nf
      rw [e, ← mul_assoc]
      exact mul_le_mul_of_nonneg_right this (Real.exp_pos _).le
    have hE := Real.exp_pos (-(b * (u - t)))
    calc (u ^ A + u ^ (-A)) * Real.exp (-(b * (u - t)))
        ≤ (2 ^ A * (t ^ A + (u - t) ^ A) + t ^ (-A)) * Real.exp (-(b * (u - t))) := by
          gcongr
      _ = (2 ^ A * t ^ A + t ^ (-A)) * Real.exp (-(b * (u - t))) +
          2 ^ A * ((u - t) ^ A * Real.exp (-(b * (u - t)))) := by ring
      _ ≤ M u := by
          simp only [M]
          have : (0 : ℝ) ≤ 2 ^ A := by positivity
          nlinarith
  have hmeas : AEStronglyMeasurable (fun u ↦ (u ^ A + u ^ (-A)) * Real.exp (-(b * (u - t))))
      (volume.restrict (Ioi t)) := by
    refine ContinuousOn.aestronglyMeasurable ?_ measurableSet_Ioi
    intro u hu
    have hu0 : u ≠ 0 := (ht.trans hu).ne'
    exact ((((Real.continuousAt_rpow_const _ _ (Or.inl hu0)).add
      (Real.continuousAt_rpow_const _ _ (Or.inl hu0))).mul
      (by fun_prop : Continuous fun u : ℝ ↦ Real.exp (-(b * (u - t)))).continuousAt)
      ).continuousWithinAt
  have hint : IntegrableOn (fun u ↦ (u ^ A + u ^ (-A)) * Real.exp (-(b * (u - t)))) (Ioi t) := by
    refine Integrable.mono' hMi hmeas ?_
    refine (ae_restrict_iff' measurableSet_Ioi).2 (Eventually.of_forall fun u hu ↦ ?_)
    have hu0 : 0 < u := ht.trans hu
    rw [Real.norm_of_nonneg (by positivity)]
    exact hle u hu
  refine ⟨hint, ?_⟩
  calc ∫ u in Ioi t, (u ^ A + u ^ (-A)) * Real.exp (-(b * (u - t))) ≤ ∫ u in Ioi t, M u :=
        setIntegral_mono_on hint hMi measurableSet_Ioi hle
    _ = (2 ^ A * t ^ A + t ^ (-A)) / b + 2 ^ A * K₁ * (2 / b) := by
        simp only [M]
        rw [integral_add (hi1.const_mul _) (hi2.const_mul _), integral_const_mul,
          integral_const_mul, hv1, hv2]
        field_simp
    _ ≤ ((2 ^ A + 1) / b + 2 ^ A * K₁ * (2 / b)) * (t ^ A + t ^ (-A)) := by
        have h1 := n77_pp_one_le_sum ht hA
        have h2 : 0 ≤ t ^ A := Real.rpow_nonneg ht.le A
        have h3 : 0 ≤ t ^ (-A) := Real.rpow_nonneg ht.le _
        have h4 : (1 : ℝ) ≤ 2 ^ A := Real.one_le_rpow (by norm_num) hA
        have h5 : 0 ≤ 2 ^ A * K₁ * (2 / b) := by positivity
        rw [add_mul]
        gcongr ?_ + ?_
        · rw [div_mul_eq_mul_div]
          gcongr
          nlinarith
        · nlinarith

/-! ### The core lemma -/

section core

variable {φ : ℂ → ℝ → ℂ} {c : ℝ}

lemma n77_pp_good_cont_Ioi (hφ : n77_pp_Good c φ) {τ : ℂ} {s : ℝ} (hτ : 0 < τ.im)
    (hs : τ.im ≤ 2 * s) : ContinuousOn (φ τ) (Ioi s) := by
  refine hφ.1.comp (continuous_const.prodMk continuous_id).continuousOn fun u hu ↦ ?_
  exact ⟨hτ, by have : s < u := hu; change τ.im < 2 * u; linarith⟩

lemma n77_pp_good_meas (hφ : n77_pp_Good c φ) {τ : ℂ} {s : ℝ} (hτ : 0 < τ.im)
    (hs : τ.im ≤ 2 * s) : AEStronglyMeasurable (φ τ) (volume.restrict (Ioi s)) :=
  (n77_pp_good_cont_Ioi hφ hτ hs).aestronglyMeasurable measurableSet_Ioi

/-- The majorant `C (u^A + u^{−A}) e^{−c(2u − y)}` is integrable on `(t, ∞)` (`t > 0`). -/
lemma n77_pp_majorant_int {A C y t : ℝ} (hc : 0 < c) (hA : 0 ≤ A) (ht : 0 < t) :
    IntegrableOn (fun u ↦ C * (u ^ A + u ^ (-A)) * Real.exp (-(c * (2 * u - y)))) (Ioi t) := by
  obtain ⟨K, -, hK⟩ := n77_pp_int_poly (by linarith : 0 < 2 * c) hA
  have e : (fun u ↦ C * (u ^ A + u ^ (-A)) * Real.exp (-(c * (2 * u - y)))) =
      fun u ↦ (C * Real.exp (-(c * (2 * t - y)))) *
        ((u ^ A + u ^ (-A)) * Real.exp (-((2 * c) * (u - t)))) := by
    funext u; rw [n77_pp_exp_split c u t y]; ring
  rw [e]
  exact (hK t ht).1.const_mul _

lemma n77_pp_good_int (hc : 0 < c) (hφ : n77_pp_Good c φ) {τ : ℂ} {t : ℝ} (hτ : 0 < τ.im)
    (ht : τ.im < 2 * t) : IntegrableOn (φ τ) (Ioi t) := by
  obtain ⟨-, -, A, hA, hb⟩ := id hφ
  obtain ⟨C, hC, hCb⟩ := hb (2 * t - τ.im) (by linarith)
  have ht0 : 0 < t := by linarith
  refine Integrable.mono' (n77_pp_majorant_int (y := τ.im) (C := C) hc hA ht0)
    (n77_pp_good_meas hφ hτ ht.le) ?_
  refine (ae_restrict_iff' measurableSet_Ioi).2 (Eventually.of_forall fun u hu ↦ ?_)
  have hu : t < u := hu
  exact hCb τ u hτ (by linarith)

/-- The bound on `2i ∫_t^∞ φ`. -/
lemma n77_pp_core_bound (hc : 0 < c) (hφ : n77_pp_Good c φ) :
    ∃ A : ℝ, 0 ≤ A ∧ ∀ δ : ℝ, 0 < δ → ∃ C : ℝ, 0 ≤ C ∧ ∀ τ : ℂ, ∀ t : ℝ, 0 < τ.im →
      τ.im + δ ≤ 2 * t →
      ‖2 * I * ∫ u in Ioi t, φ τ u‖ ≤
        C * (t ^ A + t ^ (-A)) * Real.exp (-(c * (2 * t - τ.im))) := by
  obtain ⟨-, -, A, hA, hb⟩ := hφ
  obtain ⟨K, hK0, hK⟩ := n77_pp_int_poly (by linarith : 0 < 2 * c) hA
  refine ⟨A, hA, fun δ hδ ↦ ?_⟩
  obtain ⟨C, hC, hCb⟩ := hb δ hδ
  refine ⟨2 * C * K, by positivity, fun τ t hτ ht ↦ ?_⟩
  have ht0 : 0 < t := by linarith
  obtain ⟨hi, hv⟩ := hK t ht0
  have hle : ∀ u ∈ Ioi t, ‖φ τ u‖ ≤ (C * Real.exp (-(c * (2 * t - τ.im)))) *
      ((u ^ A + u ^ (-A)) * Real.exp (-((2 * c) * (u - t)))) := by
    intro u hu
    have hu : t < u := hu
    calc ‖φ τ u‖ ≤ C * (u ^ A + u ^ (-A)) * Real.exp (-(c * (2 * u - τ.im))) :=
          hCb τ u hτ (by linarith)
      _ = _ := by rw [n77_pp_exp_split c u t τ.im]; ring
  have h2 : ‖∫ u in Ioi t, φ τ u‖ ≤ ∫ u in Ioi t, (C * Real.exp (-(c * (2 * t - τ.im)))) *
      ((u ^ A + u ^ (-A)) * Real.exp (-((2 * c) * (u - t)))) :=
    norm_integral_le_of_norm_le (hi.const_mul _)
      ((ae_restrict_iff' measurableSet_Ioi).2 (Eventually.of_forall hle))
  rw [integral_const_mul] at h2
  have h3 : ‖(2 : ℂ) * I‖ = 2 := by simp
  rw [norm_mul, h3]
  have hE := Real.exp_pos (-(c * (2 * t - τ.im)))
  calc 2 * ‖∫ u in Ioi t, φ τ u‖
      ≤ 2 * (C * Real.exp (-(c * (2 * t - τ.im))) * (K * (t ^ A + t ^ (-A)))) := by
        gcongr
        exact h2.trans (mul_le_mul_of_nonneg_left hv (by positivity))
    _ = _ := by ring

/-- Holomorphy of `∫_t^∞ φ(τ; u) du` on `U_t`. -/
lemma n77_pp_core_hol (hc : 0 < c) (hφ : n77_pp_Good c φ) (t : ℝ) :
    DifferentiableOn ℂ (fun τ ↦ ∫ u in Ioi t, φ τ u) (n77_pp_U t) := by
  obtain ⟨-, hd, A, hA, hb⟩ := id hφ
  refine n77_pp_hol_param (n77_pp_U_open t) ?_ (fun τ hτ ↦ n77_pp_good_meas hφ hτ.1 hτ.2.le) ?_
  · refine (ae_restrict_iff' measurableSet_Ioi).2 (Eventually.of_forall fun u hu ↦ ?_)
    have hu : t < u := hu
    exact (hd u).mono fun τ hτ ↦ ⟨hτ.1, by linarith [hτ.2]⟩
  · intro τ₀ hτ₀
    obtain ⟨h1, h2⟩ := hτ₀
    set r := min τ₀.im (2 * t - τ₀.im) / 2
    have hr : 0 < r := by
      simp only [r]; have := lt_min h1 (by linarith : 0 < 2 * t - τ₀.im); linarith
    have hr1 : r ≤ τ₀.im / 2 := by simp only [r]; linarith [min_le_left τ₀.im (2 * t - τ₀.im)]
    have hr2 : r ≤ (2 * t - τ₀.im) / 2 := by
      simp only [r]; linarith [min_le_right τ₀.im (2 * t - τ₀.im)]
    have him : ∀ τ ∈ closedBall τ₀ r, |τ.im - τ₀.im| ≤ r := fun τ hτ ↦ by
      rw [mem_closedBall, dist_eq_norm] at hτ
      exact (abs_im_le_norm (τ - τ₀)).trans (by simpa using hτ)
    refine ⟨r, hr, fun τ hτ ↦ ?_, ?_⟩
    · have := abs_le.1 (him τ hτ)
      exact ⟨by linarith, by linarith⟩
    · obtain ⟨C, hC, hCb⟩ := hb (2 * t - τ₀.im - r) (by linarith)
      refine ⟨fun u ↦ C * (u ^ A + u ^ (-A)) * Real.exp (-(c * (2 * u - (τ₀.im + r)))),
        n77_pp_majorant_int hc hA (by linarith), ?_⟩
      refine (ae_restrict_iff' measurableSet_Ioi).2 (Eventually.of_forall fun u hu τ hτ ↦ ?_)
      have hu : t < u := hu
      have := abs_le.1 (him τ hτ)
      refine (hCb τ u (by linarith) (by linarith)).trans ?_
      have hu0 : 0 < u := by linarith
      exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 (by nlinarith))
        (mul_nonneg hC (add_nonneg (Real.rpow_nonneg hu0.le _) (Real.rpow_nonneg hu0.le _)))

/-- Joint continuity of `∫_t^∞ φ(τ; u) du` on `D`. -/
lemma n77_pp_core_cont (hc : 0 < c) (hφ : n77_pp_Good c φ) :
    ContinuousOn (fun p : ℂ × ℝ ↦ ∫ u in Ioi p.2, φ p.1 u) n77_pp_D := by
  intro p₁ hp₁
  obtain ⟨τ₁, t₁⟩ := p₁
  obtain ⟨h1, h2⟩ := hp₁
  simp only at h1 h2
  obtain ⟨-, hd, A, hA, hb⟩ := id hφ
  set η := min τ₁.im (2 * t₁ - τ₁.im) / 4
  have hη : 0 < η := by
    simp only [η]; have := lt_min h1 (by linarith : 0 < 2 * t₁ - τ₁.im); linarith
  have hη1 : 4 * η ≤ τ₁.im := by simp only [η]; linarith [min_le_left τ₁.im (2 * t₁ - τ₁.im)]
  have hη2 : 4 * η ≤ 2 * t₁ - τ₁.im := by
    simp only [η]; linarith [min_le_right τ₁.im (2 * t₁ - τ₁.im)]
  set s := t₁ - η
  have hs : 0 < s := by simp only [s]; linarith
  obtain ⟨C, hC, hCb⟩ := hb η hη
  have hnear : ∀ p : ℂ × ℝ, p ∈ ball ((τ₁, t₁) : ℂ × ℝ) η →
      |p.1.im - τ₁.im| < η ∧ |p.2 - t₁| < η := fun p hp ↦ by
    rw [mem_ball, Prod.dist_eq, max_lt_iff, dist_eq_norm, Real.dist_eq] at hp
    exact ⟨lt_of_le_of_lt (by simpa using abs_im_le_norm (p.1 - τ₁)) hp.1, hp.2⟩
  have hball : ball ((τ₁, t₁) : ℂ × ℝ) η ∈ 𝓝 ((τ₁, t₁) : ℂ × ℝ) := ball_mem_nhds _ hη
  -- rewrite with an indicator on the fixed set `(s, ∞)`
  have heq : ∀ᶠ p in 𝓝 ((τ₁, t₁) : ℂ × ℝ), ∫ u in Ioi p.2, φ p.1 u =
      ∫ u in Ioi s, (Ioi p.2).indicator (φ p.1) u := by
    filter_upwards [hball] with p hp
    obtain ⟨-, hp2⟩ := hnear p hp
    rw [setIntegral_indicator measurableSet_Ioi, Ioi_inter_Ioi,
      max_eq_right (by have := abs_lt.1 hp2; simp only [s]; linarith)]
  refine (ContinuousAt.congr ?_ (heq.mono fun p hp ↦ hp.symm)).continuousWithinAt
  refine continuousAt_of_dominated
    (bound := fun u ↦ C * (u ^ A + u ^ (-A)) * Real.exp (-(c * (2 * u - (τ₁.im + η))))) ?_ ?_
    (n77_pp_majorant_int hc hA hs) ?_
  · filter_upwards [hball] with p hp
    obtain ⟨hp1, -⟩ := hnear p hp
    have := abs_lt.1 hp1
    exact (n77_pp_good_meas hφ (by linarith) (by simp only [s]; linarith)).indicator
      measurableSet_Ioi
  · filter_upwards [hball] with p hp
    obtain ⟨hp1, hp2⟩ := hnear p hp
    have := abs_lt.1 hp1
    have := abs_lt.1 hp2
    refine (ae_restrict_iff' measurableSet_Ioi).2 (Eventually.of_forall fun u hu ↦ ?_)
    have hu : s < u := hu
    by_cases hup : u ∈ Ioi p.2
    · rw [indicator_of_mem hup]
      have hup : p.2 < u := hup
      refine (hCb p.1 u (by linarith) (by linarith)).trans ?_
      have hu0 : 0 < u := by linarith
      exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 (by nlinarith))
        (mul_nonneg hC (add_nonneg (Real.rpow_nonneg hu0.le _) (Real.rpow_nonneg hu0.le _)))
    · rw [indicator_of_notMem hup, norm_zero]
      have hu0 : 0 < u := by linarith
      exact mul_nonneg (mul_nonneg hC (add_nonneg (Real.rpow_nonneg hu0.le _)
        (Real.rpow_nonneg hu0.le _))) (Real.exp_pos _).le
  · have hne := ae_restrict_of_ae (s := Ioi s) (Measure.ae_ne volume t₁)
    filter_upwards [hne, ae_restrict_mem measurableSet_Ioi] with u hu hus
    rcases lt_or_gt_of_ne hu with hlt | hgt
    · -- `u < t₁`: eventually `0`
      have hev : ∀ᶠ p in 𝓝 ((τ₁, t₁) : ℂ × ℝ), (Ioi p.2).indicator (φ p.1) u = 0 := by
        have : ∀ᶠ p in 𝓝 ((τ₁, t₁) : ℂ × ℝ), u < p.2 :=
          (continuous_snd.tendsto _).eventually (lt_mem_nhds hlt)
        filter_upwards [this] with p hp
        exact indicator_of_notMem (by simp only [mem_Ioi, not_lt]; exact hp.le) _
      exact continuousAt_const.congr (hev.mono fun p hp ↦ hp.symm)
    · -- `u > t₁`: eventually `φ(τ; u)`
      have hev : ∀ᶠ p in 𝓝 ((τ₁, t₁) : ℂ × ℝ), (Ioi p.2).indicator (φ p.1) u = φ p.1 u := by
        have : ∀ᶠ p in 𝓝 ((τ₁, t₁) : ℂ × ℝ), p.2 < u :=
          (continuous_snd.tendsto _).eventually (gt_mem_nhds hgt)
        filter_upwards [this] with p hp
        exact indicator_of_mem hp _
      have hτU : τ₁ ∈ n77_pp_U u := ⟨h1, by linarith⟩
      have hca : ContinuousAt (fun τ ↦ φ τ u) τ₁ :=
        ((hd u τ₁ hτU).differentiableAt ((n77_pp_U_open u).mem_nhds hτU)).continuousAt
      have := hca.comp (continuous_fst.continuousAt (x := ((τ₁, t₁) : ℂ × ℝ)))
      exact this.congr (hev.mono fun p hp ↦ hp.symm)


/-- **The core lemma.** For `φ` good with rate `c > 0`, `Φ(τ; t) = 2i ∫_t^∞ φ(τ; u) du` is good
with rate `c`, and `τ ↦ Φ(τ; Im τ)` is real differentiable on `ℍ` with
`∂/∂τ̄ Φ(τ; Im τ) = φ(τ; Im τ)`. -/
theorem n77_pp_core (hc : 0 < c) (hφ : n77_pp_Good c φ) :
    n77_pp_Good c (fun τ t ↦ 2 * I * ∫ u in Ioi t, φ τ u) ∧
    ∀ τ₀ : ℂ, 0 < τ₀.im →
      DifferentiableAt ℝ (fun τ ↦ 2 * I * ∫ u in Ioi τ.im, φ τ u) τ₀ ∧
      n77_pp_dbar (fun τ ↦ 2 * I * ∫ u in Ioi τ.im, φ τ u) τ₀ = φ τ₀ τ₀.im := by
  refine ⟨⟨continuousOn_const.mul (n77_pp_core_cont hc hφ),
    fun t ↦ (n77_pp_core_hol hc hφ t).const_mul _, n77_pp_core_bound hc hφ⟩, fun τ₀ h0 ↦ ?_⟩
  set y₀ := τ₀.im
  have hU : τ₀ ∈ n77_pp_U y₀ := ⟨h0, by simp only [y₀]; linarith⟩
  have hΦ : HasDerivAt (fun τ ↦ ∫ u in Ioi y₀, φ τ u)
      (deriv (fun τ ↦ ∫ u in Ioi y₀, φ τ u) τ₀) τ₀ :=
    ((n77_pp_core_hol hc hφ y₀ τ₀ hU).differentiableAt
      ((n77_pp_U_open y₀).mem_nhds hU)).hasDerivAt
  have hS : n77_pp_D ∈ 𝓝 ((τ₀, y₀) : ℂ × ℝ) :=
    n77_pp_D_open.mem_nhds ⟨h0, by simp only [y₀]; linarith⟩
  have hdiff : ∀ᶠ h in 𝓝 (0 : ℂ),
      (∫ u in Ioi (y₀ + h.im), φ (τ₀ + h) u) =
        (∫ u in Ioi y₀, φ (τ₀ + h) u) - ∫ u in y₀..(y₀ + h.im), φ (τ₀ + h) u := by
    filter_upwards [ball_mem_nhds (0 : ℂ) (half_pos h0)] with h hh
    rw [mem_ball_zero_iff] at hh
    have hi := abs_le.1 ((abs_im_le_norm h).trans hh.le)
    have him : (τ₀ + h).im = y₀ + h.im := by simp [y₀]
    have i1 := n77_pp_good_int hc hφ (τ := τ₀ + h) (t := y₀) (by rw [him]; linarith)
      (by rw [him]; linarith)
    have i2 := n77_pp_good_int hc hφ (τ := τ₀ + h) (t := y₀ + h.im) (by rw [him]; linarith)
      (by rw [him]; linarith)
    have key := intervalIntegral.integral_Ioi_sub_Ioi' i1 i2
    linear_combination (-1 : ℂ) * key
  have hF := n77_pp_hasFDeriv_param (Φ := fun τ t ↦ ∫ u in Ioi t, φ τ u) hΦ hS hφ.1 hdiff
  have hF2 := hF.const_mul (2 * I)
  refine ⟨hF2.differentiableAt, ?_⟩
  rw [n77_pp_dbar_of_hasFDerivAt hF2]
  simp
  linear_combination (I * deriv (fun τ ↦ ∫ u in Ioi y₀, φ τ u) τ₀ - φ τ₀ y₀) * I_mul_I

end core

end MockTheta.N77

end
