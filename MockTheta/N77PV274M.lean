module

public import MockTheta.N77PV274L
import Mathlib.Tactic

/-!
# v274 Theorem 305 (b): holomorphy and bounds of the kernels in the complex variable `u`

`n77_pp_UG c Φ`: for every `τ ∈ ℍ`, `u ↦ Φ(τ; u)` is holomorphic on
`Ω_τ = {2 Re u > Im τ}` and `|Φ(τ; u)| ≤ C (1 + |u|)^A e^{−c(2 Re u − Im τ)}` for
`2 Re u ≥ Im τ + δ`. `n77_pp_KEW_UG`: every `n77_pp_KEW` kernel satisfies this with some `c > 0`
(`n77_pp_cmono_UG`: monomials with `c = 0`). The integrals are differentiated under the integral
sign (`n77_pp_hol_param`).
-/

@[expose] public section

open Complex Filter Topology Set MeasureTheory Metric
open scoped Real ComplexConjugate Interval

noncomputable section

namespace MockTheta.N77

/-- `Ω_τ = {u : 2 Re u > Im τ}`. -/
def n77_pp_Om (τ : ℂ) : Set ℂ := {u | τ.im < 2 * u.re}

lemma n77_pp_Om_open (τ : ℂ) : IsOpen (n77_pp_Om τ) :=
  isOpen_lt continuous_const (continuous_const.mul continuous_re)

/-- Holomorphy on `Ω_τ` and the bound with rate `c`. -/
def n77_pp_UG (c : ℝ) (Φ : ℂ → ℂ → ℂ) : Prop :=
  (∀ τ : ℂ, 0 < τ.im → DifferentiableOn ℂ (Φ τ) (n77_pp_Om τ)) ∧
  ∀ τ : ℂ, 0 < τ.im → ∀ δ : ℝ, 0 < δ → ∃ C A : ℝ, 0 ≤ C ∧ 0 ≤ A ∧ ∀ u : ℂ,
    τ.im + δ ≤ 2 * u.re → ‖Φ τ u‖ ≤ C * (1 + ‖u‖) ^ A * Real.exp (-(c * (2 * u.re - τ.im)))

/-! ### Elementary bounds -/

lemma n77_pp_rpow_le_one_add {x m a : ℝ} (hm : 0 < m) (hx : m ≤ x) :
    x ^ a ≤ (1 + m ^ a) * (1 + x) ^ |a| := by
  have hx0 : 0 < x := lt_of_lt_of_le hm hx
  have h1 : 1 ≤ (1 + x) ^ |a| := Real.one_le_rpow (by linarith) (abs_nonneg a)
  have hma : 0 ≤ m ^ a := (Real.rpow_pos_of_pos hm a).le
  rcases le_total 0 a with ha | ha
  · rw [abs_of_nonneg ha]
    have : x ^ a ≤ (1 + x) ^ a := Real.rpow_le_rpow hx0.le (by linarith) ha
    nlinarith [Real.rpow_nonneg (by linarith : (0 : ℝ) ≤ 1 + x) a]
  · have : x ^ a ≤ m ^ a := Real.rpow_le_rpow_of_nonpos hm hx ha
    nlinarith

lemma n77_pp_one_add_norm_add {u : ℂ} {s : ℝ} (hs : 0 ≤ s) :
    1 + ‖u + s‖ ≤ (1 + ‖u‖) * (1 + s) := by
  have : ‖u + s‖ ≤ ‖u‖ + s := by
    refine (norm_add_le _ _).trans ?_
    rw [Complex.norm_real, Real.norm_of_nonneg hs]
  nlinarith [norm_nonneg u]

/-- `(1+s)^A e^{−2cs} ≤ K e^{−cs}`. -/
lemma n77_pp_absorb1 {A c : ℝ} (hA : 0 ≤ A) (hc : 0 < c) :
    ∃ K : ℝ, 0 < K ∧ ∀ s : ℝ, 0 ≤ s →
      (1 + s) ^ A * Real.exp (-(2 * c * s)) ≤ K * Real.exp (-(c * s)) := by
  obtain ⟨K, hK, hKb⟩ := n77_pp_rpow_exp_le hA hc
  refine ⟨K * Real.exp c, by positivity, fun s hs ↦ ?_⟩
  have := hKb (1 + s) (by linarith)
  have e : Real.exp (-(2 * c * s)) = Real.exp (-(c * (1 + s))) * Real.exp c * Real.exp (-(c * s)) :=
    by rw [← Real.exp_add, ← Real.exp_add]; ring_nf
  rw [e]
  calc (1 + s) ^ A * (Real.exp (-(c * (1 + s))) * Real.exp c * Real.exp (-(c * s)))
      = ((1 + s) ^ A * Real.exp (-(c * (1 + s)))) * (Real.exp c * Real.exp (-(c * s))) := by ring
    _ ≤ K * (Real.exp c * Real.exp (-(c * s))) := by gcongr
    _ = _ := by ring

/-! ### Ray integrals -/

/-- `u ↦ ∫_0^∞ F(u + s) ds` keeps holomorphy on `Ω_τ` and the bound (for a rate `c > 0`). -/
lemma n77_pp_uint {τ : ℂ} {F : ℂ → ℂ} {c : ℝ} (hc : 0 < c)
    (hF : DifferentiableOn ℂ F (n77_pp_Om τ))
    (hb : ∀ δ : ℝ, 0 < δ → ∃ C A : ℝ, 0 ≤ C ∧ 0 ≤ A ∧ ∀ u : ℂ, τ.im + δ ≤ 2 * u.re →
      ‖F u‖ ≤ C * (1 + ‖u‖) ^ A * Real.exp (-(c * (2 * u.re - τ.im)))) :
    DifferentiableOn ℂ (fun u ↦ ∫ s in Ioi (0 : ℝ), F (u + s)) (n77_pp_Om τ) ∧
    ∀ δ : ℝ, 0 < δ → ∃ C A : ℝ, 0 ≤ C ∧ 0 ≤ A ∧ ∀ u : ℂ, τ.im + δ ≤ 2 * u.re →
      ‖∫ s in Ioi (0 : ℝ), F (u + s)‖ ≤
        C * (1 + ‖u‖) ^ A * Real.exp (-(c * (2 * u.re - τ.im))) := by
  have hmem : ∀ u ∈ n77_pp_Om τ, ∀ s : ℝ, 0 ≤ s → u + s ∈ n77_pp_Om τ := by
    intro u hu s hs
    simp only [n77_pp_Om, mem_ofPred_eq, add_re, ofReal_re] at hu ⊢
    linarith
  -- the pointwise bound along the ray
  have hray : ∀ δ : ℝ, 0 < δ → ∃ C A K : ℝ, 0 ≤ C ∧ 0 ≤ A ∧ 0 < K ∧ ∀ u : ℂ,
      τ.im + δ ≤ 2 * u.re → ∀ s : ℝ, 0 ≤ s → ‖F (u + s)‖ ≤
        C * (1 + ‖u‖) ^ A * Real.exp (-(c * (2 * u.re - τ.im))) * (K * Real.exp (-(c * s))) := by
    intro δ hδ
    obtain ⟨C, A, hC, hA, hCb⟩ := hb δ hδ
    obtain ⟨K, hK, hKb⟩ := n77_pp_absorb1 hA hc
    refine ⟨C, A, K, hC, hA, hK, fun u hu s hs ↦ ?_⟩
    have hre : (u + s).re = u.re + s := by simp
    have h1 := hCb (u + s) (by rw [hre]; linarith)
    rw [hre] at h1
    have hp : (1 + ‖u + s‖) ^ A ≤ (1 + ‖u‖) ^ A * (1 + s) ^ A := by
      rw [← Real.mul_rpow (by positivity) (by linarith)]
      exact Real.rpow_le_rpow (by positivity) (n77_pp_one_add_norm_add hs) hA
    have he : Real.exp (-(c * (2 * (u.re + s) - τ.im))) =
        Real.exp (-(c * (2 * u.re - τ.im))) * Real.exp (-(2 * c * s)) := by
      rw [← Real.exp_add]; ring_nf
    calc ‖F (u + s)‖ ≤ C * (1 + ‖u + s‖) ^ A * Real.exp (-(c * (2 * (u.re + s) - τ.im))) := h1
      _ ≤ C * ((1 + ‖u‖) ^ A * (1 + s) ^ A) * (Real.exp (-(c * (2 * u.re - τ.im))) *
          Real.exp (-(2 * c * s))) := by rw [he]; gcongr
      _ = C * (1 + ‖u‖) ^ A * Real.exp (-(c * (2 * u.re - τ.im))) *
          ((1 + s) ^ A * Real.exp (-(2 * c * s))) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (hKb s hs) (by positivity)
  have hint : IntegrableOn (fun s : ℝ ↦ Real.exp (-(c * s))) (Ioi 0) := by
    simpa using exp_neg_integrableOn_Ioi 0 hc
  have hcont : ∀ u ∈ n77_pp_Om τ, ContinuousOn (fun s : ℝ ↦ F (u + s)) (Ici 0) := by
    intro u hu
    exact hF.continuousOn.comp (by fun_prop) fun s hs ↦ hmem u hu s hs
  refine ⟨?_, fun δ hδ ↦ ?_⟩
  · refine n77_pp_hol_param (n77_pp_Om_open τ) ?_ ?_ ?_
    · refine (ae_restrict_iff' measurableSet_Ioi).2 (Eventually.of_forall fun s hs ↦ ?_)
      exact hF.comp (by fun_prop) fun u hu ↦ hmem u hu s (le_of_lt hs)
    · intro u hu
      exact (hcont u hu).aestronglyMeasurable measurableSet_Ici |>.mono_set Ioi_subset_Ici_self
    · intro u₀ hu₀
      set r := (2 * u₀.re - τ.im) / 4
      have hr : 0 < r := by
        simp only [n77_pp_Om, mem_ofPred_eq] at hu₀; simp only [r]; linarith
      have hball : ∀ u ∈ closedBall u₀ r, τ.im + 2 * r ≤ 2 * u.re := by
        intro u hu
        rw [mem_closedBall, dist_eq_norm] at hu
        have : |(u - u₀).re| ≤ r := (abs_re_le_norm _).trans hu
        have h2 := (abs_le.1 this).1
        simp only [sub_re] at h2
        simp only [r] at h2 ⊢
        linarith
      refine ⟨r, hr, fun u hu ↦ ?_, ?_⟩
      · have := hball u hu
        simp only [n77_pp_Om, mem_ofPred_eq]; linarith
      obtain ⟨C, A, K, hC, hA, hK, hCb⟩ := hray (2 * r) (by linarith)
      refine ⟨fun s ↦ C * (1 + (‖u₀‖ + r)) ^ A * 1 * (K * Real.exp (-(c * s))),
        (hint.const_mul K).const_mul _, ?_⟩
      refine (ae_restrict_iff' measurableSet_Ioi).2 (Eventually.of_forall fun s hs ↦ ?_)
      intro u hu
      refine (hCb u (hball u hu) s (le_of_lt hs)).trans ?_
      have hun : ‖u‖ ≤ ‖u₀‖ + r := by
        rw [mem_closedBall, dist_eq_norm] at hu
        have := norm_sub_norm_le u u₀
        linarith
      have he : Real.exp (-(c * (2 * u.re - τ.im))) ≤ 1 := by
        rw [Real.exp_le_one_iff]
        have := hball u hu
        have : 0 ≤ 2 * u.re - τ.im := by linarith
        nlinarith
      have hpow : (1 + ‖u‖) ^ A ≤ (1 + (‖u₀‖ + r)) ^ A :=
        Real.rpow_le_rpow (by positivity) (by linarith) hA
      refine mul_le_mul_of_nonneg_right ?_ (by positivity)
      exact mul_le_mul (mul_le_mul_of_nonneg_left hpow hC) he (by positivity) (by positivity)
  · obtain ⟨C, A, K, hC, hA, hK, hCb⟩ := hray δ hδ
    refine ⟨C * (K / c), A, by positivity, hA, fun u hu ↦ ?_⟩
    have hI : ∫ s in Ioi (0 : ℝ), K * Real.exp (-(c * s)) = K / c := by
      rw [integral_const_mul]
      have := integral_exp_mul_Ioi (a := -c) (by linarith) 0
      simp only [mul_zero, Real.exp_zero] at this
      rw [show (fun s : ℝ ↦ Real.exp (-(c * s))) = fun s ↦ Real.exp (-c * s) by
        funext s; ring_nf]
      rw [this]; field_simp
    have hbound := norm_integral_le_of_norm_le ((hint.const_mul K).const_mul
      (C * (1 + ‖u‖) ^ A * Real.exp (-(c * (2 * u.re - τ.im)))))
      ((ae_restrict_iff' measurableSet_Ioi).2 (Eventually.of_forall fun s hs ↦
        hCb u hu s (le_of_lt hs)))
    rw [integral_const_mul, hI] at hbound
    refine hbound.trans (le_of_eq ?_)
    ring

/-! ### The factors -/

lemma n77_pp_Om_re {τ u : ℂ} (hτ : 0 < τ.im) (hu : u ∈ n77_pp_Om τ) : 0 < u.re := by
  simp only [n77_pp_Om, mem_ofPred_eq] at hu; linarith

lemma n77_pp_Om_slit {τ u : ℂ} (hτ : 0 < τ.im) (hu : u ∈ n77_pp_Om τ) : u ∈ slitPlane :=
  Or.inl (n77_pp_Om_re hτ hu)

lemma n77_pp_cpow_diff {τ : ℂ} (hτ : 0 < τ.im) (x : ℂ) :
    DifferentiableOn ℂ (fun u : ℂ ↦ u ^ x) (n77_pp_Om τ) := fun _ hu ↦
  ((differentiableAt_id.cpow_const (n77_pp_Om_slit hτ hu))).differentiableWithinAt

lemma n77_pp_cpow_bound {τ : ℂ} (hτ : 0 < τ.im) {δ : ℝ} (hδ : 0 < δ) (x : ℝ) :
    ∀ u : ℂ, τ.im + δ ≤ 2 * u.re → ‖u ^ (x : ℂ)‖ ≤ (1 + (δ / 2) ^ x) * (1 + ‖u‖) ^ |x| := by
  intro u hu
  rw [Complex.norm_cpow_real]
  exact n77_pp_rpow_le_one_add (by linarith) (by linarith [Complex.re_le_norm u])

lemma n77_pp_gs_diff {g₀ : ℂ → ℂ} (hg : n77_pp_Cusp0W g₀) {τ : ℂ} :
    DifferentiableOn ℂ (n77_pp_gs g₀ τ) (n77_pp_Om τ) := by
  intro u hu
  have hw : 0 < (conj (τ - 2 * I * u)).im := by
    simp only [n77_pp_Om, mem_ofPred_eq] at hu
    simp; linarith
  have h1 : DifferentiableAt ℂ g₀ (conj (τ - 2 * I * u)) :=
    (n77_pp_cusp0W_diff hg).differentiableAt
      ((isOpen_lt continuous_const continuous_im).mem_nhds hw)
  have h2 := h1.conj_conj
  rw [conj_conj] at h2
  have h3 : DifferentiableAt ℂ (fun u : ℂ ↦ τ - 2 * I * u) u := by fun_prop
  exact (h2.comp u h3).differentiableWithinAt

lemma n77_pp_gs_bound {g₀ : ℂ → ℂ} (hg : n77_pp_Cusp0W g₀) :
    ∃ c : ℝ, 0 < c ∧ ∀ (τ : ℂ) (δ : ℝ), 0 < δ → ∃ C : ℝ, 0 ≤ C ∧ ∀ u : ℂ,
      τ.im + δ ≤ 2 * u.re → ‖n77_pp_gs g₀ τ u‖ ≤ C * Real.exp (-(c * (2 * u.re - τ.im))) := by
  obtain ⟨c, hc, hb⟩ := n77_pp_wstrip hg
  refine ⟨c, hc, fun τ δ hδ ↦ ?_⟩
  obtain ⟨C, hC, hCb⟩ := hb δ hδ
  refine ⟨C, hC, fun u hu ↦ ?_⟩
  have him : (conj (τ - 2 * I * u)).im = 2 * u.re - τ.im := by simp; ring
  rw [n77_pp_gs, Complex.norm_conj, ← him]
  exact hCb _ (by rw [him]; linarith)

lemma n77_pp_log_bound {τ : ℂ} (hτ : 0 < τ.im) {δ : ℝ} (hδ : 0 < δ) (m : ℕ) :
    ∀ u : ℂ, τ.im + δ ≤ 2 * u.re →
      ‖Complex.log u ^ m‖ ≤ ((1 + (δ / 2)⁻¹) + π) ^ m * (1 + ‖u‖) ^ (m : ℝ) := by
  intro u hu
  have hm : 0 < δ / 2 := by linarith
  have hu0 : δ / 2 ≤ ‖u‖ := by linarith [Complex.re_le_norm u]
  have hun : 0 < ‖u‖ := by linarith
  have hlog : ‖Complex.log u‖ ≤ (1 + (δ / 2)⁻¹ + π) * (1 + ‖u‖) := by
    have h1 : ‖Complex.log u‖ ≤ |Real.log ‖u‖| + π := by
      refine (Complex.norm_le_abs_re_add_abs_im _).trans ?_
      rw [Complex.log_re, Complex.log_im]
      gcongr
      exact abs_le.2 ⟨by linarith [Complex.neg_pi_lt_arg u], Complex.arg_le_pi u⟩
    have h2 := n77_pp_abs_log_le hun
    have h3 : ‖u‖⁻¹ ≤ (δ / 2)⁻¹ := inv_anti₀ hm hu0
    have h4 : 0 ≤ (δ / 2)⁻¹ := by positivity
    nlinarith [norm_nonneg u, Real.pi_pos]
  rw [norm_pow, Real.rpow_natCast, ← mul_pow]
  exact pow_le_pow_left₀ (norm_nonneg _) hlog m

/-! ### The kernels -/

lemma n77_pp_cmono_UG (a : ℝ) (m : ℕ) : n77_pp_UG 0 (n77_pp_cmono a m) := by
  refine ⟨fun τ hτ ↦ ?_, fun τ hτ δ hδ ↦ ?_⟩
  · refine (n77_pp_cpow_diff hτ _).mul ?_
    intro u hu
    exact ((differentiableAt_log (n77_pp_Om_slit hτ hu)).pow m).differentiableWithinAt
  · refine ⟨(1 + (δ / 2) ^ a) * ((1 + (δ / 2)⁻¹) + π) ^ m, |a| + m, by positivity,
      by positivity, fun u hu ↦ ?_⟩
    simp only [n77_pp_cmono, zero_mul, neg_zero, Real.exp_zero, mul_one, norm_mul]
    have h1 := n77_pp_cpow_bound hτ hδ a u hu
    have h2 := n77_pp_log_bound hτ hδ m u hu
    rw [Real.rpow_add (by positivity)]
    calc ‖u ^ (a : ℂ)‖ * ‖Complex.log u ^ m‖
        ≤ ((1 + (δ / 2) ^ a) * (1 + ‖u‖) ^ |a|) *
          (((1 + (δ / 2)⁻¹) + π) ^ m * (1 + ‖u‖) ^ (m : ℝ)) := by gcongr
      _ = _ := by ring

/-- The integrand of `I_{g⁰,ℓ}`. -/
lemma n77_pp_cI_UG {g₀ : ℂ → ℂ} (hg : n77_pp_Cusp0W g₀) (ℓ : ℝ) {Φ : ℂ → ℂ → ℂ} {c : ℝ}
    (hc : 0 ≤ c) (hΦ : n77_pp_UG c Φ) : ∃ c' : ℝ, 0 < c' ∧ n77_pp_UG c' (n77_pp_cI g₀ ℓ Φ) := by
  obtain ⟨cg, hcg, hgb⟩ := n77_pp_gs_bound hg
  refine ⟨cg + c, by linarith, ?_⟩
  have key : ∀ τ : ℂ, 0 < τ.im →
      DifferentiableOn ℂ (fun u ↦ ∫ s in Ioi (0 : ℝ), (u + s) ^ (-(ℓ : ℂ)) *
        n77_pp_gs g₀ τ (u + s) * Φ τ (u + s)) (n77_pp_Om τ) ∧
      ∀ δ : ℝ, 0 < δ → ∃ C A : ℝ, 0 ≤ C ∧ 0 ≤ A ∧ ∀ u : ℂ, τ.im + δ ≤ 2 * u.re →
        ‖∫ s in Ioi (0 : ℝ), (u + s) ^ (-(ℓ : ℂ)) * n77_pp_gs g₀ τ (u + s) * Φ τ (u + s)‖ ≤
          C * (1 + ‖u‖) ^ A * Real.exp (-((cg + c) * (2 * u.re - τ.im))) := by
    intro τ hτ
    refine n77_pp_uint (F := fun u ↦ u ^ (-(ℓ : ℂ)) * n77_pp_gs g₀ τ u * Φ τ u)
      (by linarith) (((n77_pp_cpow_diff hτ _).mul (n77_pp_gs_diff hg)).mul (hΦ.1 τ hτ))
      fun δ hδ ↦ ?_
    obtain ⟨Cg, hCg, hCgb⟩ := hgb τ δ hδ
    obtain ⟨C, A, hC, hA, hCb⟩ := hΦ.2 τ hτ δ hδ
    refine ⟨(1 + (δ / 2) ^ (-ℓ)) * Cg * C, |(-ℓ)| + A, by positivity, by positivity,
      fun u hu ↦ ?_⟩
    have h1 := n77_pp_cpow_bound hτ hδ (-ℓ) u hu
    push_cast at h1
    rw [norm_mul, norm_mul, Real.rpow_add (by positivity)]
    have he : Real.exp (-((cg + c) * (2 * u.re - τ.im))) =
        Real.exp (-(cg * (2 * u.re - τ.im))) * Real.exp (-(c * (2 * u.re - τ.im))) := by
      rw [← Real.exp_add]; ring_nf
    rw [he]
    calc ‖u ^ (-(ℓ : ℂ))‖ * ‖n77_pp_gs g₀ τ u‖ * ‖Φ τ u‖
        ≤ ((1 + (δ / 2) ^ (-ℓ)) * (1 + ‖u‖) ^ |(-ℓ)|) *
          (Cg * Real.exp (-(cg * (2 * u.re - τ.im)))) *
          (C * (1 + ‖u‖) ^ A * Real.exp (-(c * (2 * u.re - τ.im)))) := by
          gcongr
          · exact hCgb u hu
          · exact hCb u hu
      _ = _ := by ring
  refine ⟨fun τ hτ ↦ ?_, fun τ hτ δ hδ ↦ ?_⟩
  · exact ((key τ hτ).1.const_mul (2 * I))
  · obtain ⟨C, A, hC, hA, hCb⟩ := (key τ hτ).2 δ hδ
    refine ⟨2 * C, A, by positivity, hA, fun u hu ↦ ?_⟩
    simp only [n77_pp_cI, norm_mul, Complex.norm_I, mul_one]
    have h2 : ‖(2 : ℂ)‖ = 2 := by simp
    rw [h2]
    have := hCb u hu
    nlinarith

lemma n77_pp_cP_UG (ℓ : ℝ) {Φ : ℂ → ℂ → ℂ} {c : ℝ} (hc : 0 < c) (hΦ : n77_pp_UG c Φ) :
    n77_pp_UG c (n77_pp_cP ℓ Φ) := by
  have key : ∀ τ : ℂ, 0 < τ.im →
      DifferentiableOn ℂ (fun u ↦ ∫ s in Ioi (0 : ℝ), (u + s) ^ (-(ℓ : ℂ)) * Φ τ (u + s))
        (n77_pp_Om τ) ∧
      ∀ δ : ℝ, 0 < δ → ∃ C A : ℝ, 0 ≤ C ∧ 0 ≤ A ∧ ∀ u : ℂ, τ.im + δ ≤ 2 * u.re →
        ‖∫ s in Ioi (0 : ℝ), (u + s) ^ (-(ℓ : ℂ)) * Φ τ (u + s)‖ ≤
          C * (1 + ‖u‖) ^ A * Real.exp (-(c * (2 * u.re - τ.im))) := by
    intro τ hτ
    refine n77_pp_uint (F := fun u ↦ u ^ (-(ℓ : ℂ)) * Φ τ u) hc
      ((n77_pp_cpow_diff hτ _).mul (hΦ.1 τ hτ)) fun δ hδ ↦ ?_
    obtain ⟨C, A, hC, hA, hCb⟩ := hΦ.2 τ hτ δ hδ
    refine ⟨(1 + (δ / 2) ^ (-ℓ)) * C, |(-ℓ)| + A, by positivity, by positivity,
      fun u hu ↦ ?_⟩
    have h1 := n77_pp_cpow_bound hτ hδ (-ℓ) u hu
    push_cast at h1
    rw [norm_mul, Real.rpow_add (by positivity)]
    calc ‖u ^ (-(ℓ : ℂ))‖ * ‖Φ τ u‖
        ≤ ((1 + (δ / 2) ^ (-ℓ)) * (1 + ‖u‖) ^ |(-ℓ)|) *
          (C * (1 + ‖u‖) ^ A * Real.exp (-(c * (2 * u.re - τ.im)))) := by
          gcongr
          exact hCb u hu
      _ = _ := by ring
  refine ⟨fun τ hτ ↦ ((key τ hτ).1.const_mul (2 * I)), fun τ hτ δ hδ ↦ ?_⟩
  obtain ⟨C, A, hC, hA, hCb⟩ := (key τ hτ).2 δ hδ
  refine ⟨2 * C, A, by positivity, hA, fun u hu ↦ ?_⟩
  simp only [n77_pp_cP, norm_mul, Complex.norm_I, mul_one]
  have h2 : ‖(2 : ℂ)‖ = 2 := by simp
  rw [h2]
  have := hCb u hu
  nlinarith

/-- Every `n77_pp_KEW` kernel is holomorphic in `u` with a bound of rate `c > 0`. -/
lemma n77_pp_KEW_UG {Φ : ℂ → ℂ → ℂ} (hΦ : n77_pp_KEW Φ) : ∃ c : ℝ, 0 < c ∧ n77_pp_UG c Φ := by
  induction hΦ with
  | Imono hg => exact n77_pp_cI_UG hg _ le_rfl (n77_pp_cmono_UG _ _)
  | IE hg _ ih =>
    obtain ⟨c, hc, h⟩ := ih
    exact n77_pp_cI_UG hg _ hc.le h
  | PE _ ih =>
    obtain ⟨c, hc, h⟩ := ih
    exact ⟨c, hc, n77_pp_cP_UG _ hc h⟩

end MockTheta.N77

end
