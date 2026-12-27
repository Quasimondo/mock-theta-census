module

public import QSeries.Analytic.GevreyRadialPrim
public import QSeries.Analytic.StarPrimitive
public import Mathlib.Analysis.Calculus.InverseFunctionTheorem.Analytic
public import Mathlib.Analysis.SpecialFunctions.Complex.Analytic
import Mathlib.Tactic

/-!
# Uniform Gevrey-1 Laplace expansion at a nondegenerate critical point (Morse coordinate)

Let `g(z) = z²G(z)` with `G` holomorphic on `|z| < R`, `G(0) ≠ 0`. There are `δ, r > 0` and `C`
such that for every amplitude `a` holomorphic on `|z| < r` with `|a| ≤ M_a` there are numbers
`d_n` with: for every direction `ω` (`|ω| = 1`), every `τ ≠ 0` and `κ > 0` with
`Re(g(λω)/τ) ≥ κλ²/|τ|` on `[−δ, δ]`, and every `N`,
`|∫_{−δ}^{δ} a(λω)e^{−g(λω)/τ}ω dλ − ω(πτ/(G(0)ω²))^{1/2}Σ_{n<N} d_nτ^n| ≤ C·M_a·N!/(X^N√X)`,
`X = κδ²/|τ|` (`gm_main`).

Proof: the Morse coordinate `m(z) = z(G(z)/G(0))^{1/2}` (`g = G(0)m²`) has an analytic local
inverse `Z` (`AnalyticAt.analyticAt_localInverse`); with `b(s) = a(Z(s))Z′(s)` and
`c = G(0)/τ`, `a(z)e^{−g/τ} = b(m)e^{−cm²}m′`, so the integral is `Φ(s₊) − Φ(s₋)`,
`s± = m(±δω)`, for the radial primitive `Φ` of `b(s)e^{−cs²}` (`grpPrim`), and
`QSeries.Analytic.grp_main` applies. The two endpoints lie in opposite decay sectors:
`q(v) = v(π/(cv²))^{1/2}` satisfies `q(m(λω)) = sign(λ)·Q(λ)` with `Q(λ) = q(ωk(λω))`
continuous on `[−δ, δ]` with `Q² = π/c` (`gm_const_of_sq`).
-/

@[expose] public section

open Complex MeasureTheory Set Filter Topology Metric
open scoped Real NNReal Nat Interval

noncomputable section

namespace QSeries.Analytic

/-- A continuous function on `[a, b]` with constant nonzero square is constant. -/
lemma gm_const_of_sq {f : ℝ → ℂ} {a b : ℝ} (hab : a ≤ b) (hf : ContinuousOn f (Icc a b))
    {A : ℂ} (hA : A ≠ 0) (hsq : ∀ l ∈ Icc a b, f l ^ 2 = A) {l : ℝ} (hl : l ∈ Icc a b) :
    f l = f a := by
  have ha : a ∈ Icc a b := left_mem_Icc.2 hab
  have hfa : f a ≠ 0 := by
    intro h; have := hsq a ha; rw [h] at this; simp at this; exact hA this.symm
  set u : ℝ → ℂ := fun x ↦ f x / f a
  have hu : ∀ x ∈ Icc a b, u x = 1 ∨ u x = -1 := by
    intro x hx
    have : u x ^ 2 = 1 := by simp only [u]; rw [div_pow, hsq x hx, hsq a ha, div_self hA]
    exact mul_self_eq_one_iff.1 (by rw [← sq]; exact this)
  by_contra hne
  have hul : u l = -1 := by
    rcases hu l hl with h | h
    · exact absurd (by simp only [u] at h; exact (div_eq_one_iff_eq hfa).1 h) hne
    · exact h
  have hua : u a = 1 := div_self hfa
  have hcu : ContinuousOn (fun x ↦ (u x).re) (Icc a l) :=
    (Complex.continuous_re.comp_continuousOn ((hf.div continuousOn_const fun _ _ ↦ hfa))).mono
      (Icc_subset_Icc_right hl.2)
  have hsub := intermediate_value_Icc' hl.1 hcu
  have h0 : (0 : ℝ) ∈ Icc (u l).re (u a).re := by rw [hul, hua]; simp
  obtain ⟨x, hx, hx0⟩ := hsub h0
  rcases hu x ⟨hx.1, hx.2.trans hl.2⟩ with h | h <;> simp only at hx0 <;> rw [h] at hx0 <;>
    simp at hx0

/-- `((t⁻¹)²w)^{1/2} = t⁻¹w^{1/2}` for real `t > 0`. -/
lemma gm_sqrt_scale {t : ℝ} (ht : 0 < t) {w : ℂ} (hw : w ≠ 0) :
    (((t⁻¹ ^ 2 : ℝ) : ℂ) * w) ^ (1 / 2 : ℂ) = (t⁻¹ : ℂ) * w ^ (1 / 2 : ℂ) := by
  have hx : (0 : ℝ) < t⁻¹ ^ 2 := by positivity
  rw [cpow_def_of_ne_zero (mul_ne_zero (ofReal_ne_zero.2 hx.ne') hw), log_ofReal_mul hx hw,
    cpow_def_of_ne_zero hw, add_mul, Complex.exp_add]
  congr 1
  rw [Real.log_pow, show (((2 : ℕ) * Real.log t⁻¹ : ℝ) : ℂ) * (1 / 2) = (Real.log t⁻¹ : ℂ) by
    push_cast; ring, ← ofReal_exp, Real.exp_log (by positivity)]
  push_cast; ring

/-- `q(v) = v(π/(cv²))^{1/2}`. -/
def gmQ (c v : ℂ) : ℂ := v * (π / (c * v ^ 2)) ^ (1 / 2 : ℂ)

lemma gm_Q_smul {c u : ℂ} (hc : c ≠ 0) (hu : u ≠ 0) {l : ℝ} (hl : l ≠ 0) :
    gmQ c (l * u) = (l / |l| : ℝ) * gmQ c u := by
  have hl' : 0 < |l| := abs_pos.2 hl
  have hw : (π : ℂ) / (c * u ^ 2) ≠ 0 :=
    div_ne_zero (ofReal_ne_zero.2 Real.pi_ne_zero) (mul_ne_zero hc (pow_ne_zero _ hu))
  have e : (π : ℂ) / (c * ((l : ℂ) * u) ^ 2) = ((|l|⁻¹ ^ 2 : ℝ) : ℂ) * (π / (c * u ^ 2)) := by
    have : ((|l| ^ 2 : ℝ) : ℂ) = (l : ℂ) ^ 2 := by rw [sq_abs]; push_cast; ring
    rw [inv_pow, ofReal_inv, this]
    field_simp
  rw [gmQ, gmQ, e, gm_sqrt_scale hl' hw]
  push_cast
  ring

lemma gm_Q_sq {c v : ℂ} (hc : c ≠ 0) (hv : v ≠ 0) : gmQ c v ^ 2 = π / c := by
  rw [gmQ, mul_pow, show (1 / 2 : ℂ) = ((2 : ℕ) : ℂ)⁻¹ by norm_num, cpow_nat_inv_pow _ two_ne_zero]
  field_simp

lemma gm_half_sq (x : ℂ) : (x ^ (1 / 2 : ℂ)) ^ 2 = x := by
  rw [show (1 / 2 : ℂ) = ((2 : ℕ) : ℂ)⁻¹ by norm_num, cpow_nat_inv_pow _ two_ne_zero]

lemma gm_slit_of_re {w : ℂ} (hw : 0 < w.re) : (π : ℂ) / w ∈ slitPlane := by
  refine Or.inl ?_
  rw [div_re]
  simp only [ofReal_re, ofReal_im, zero_mul, zero_div, add_zero]
  have : 0 < normSq w := normSq_pos.2 fun h ↦ by simp [h] at hw
  positivity

/-- **Uniform Gevrey-1 Laplace expansion in the Morse coordinate.** -/
theorem gm_main {g G : ℂ → ℂ} {R : ℝ} (hR : 0 < R) (hG : DifferentiableOn ℂ G (ball 0 R))
    (hG0 : G 0 ≠ 0) (hg : ∀ z ∈ ball (0 : ℂ) R, g z = z ^ 2 * G z) :
    ∃ δ r C : ℝ, 0 < δ ∧ 0 < r ∧ r ≤ R ∧ 0 ≤ C ∧ ∀ (a : ℂ → ℂ) (Ma : ℝ),
      DifferentiableOn ℂ a (ball 0 r) → (∀ z ∈ ball (0 : ℂ) r, ‖a z‖ ≤ Ma) →
      ∃ d : ℕ → ℂ, ∀ (ω τ : ℂ) (κ : ℝ), ‖ω‖ = 1 → τ ≠ 0 → 0 < κ →
        (∀ l ∈ Icc (-δ) δ, κ * l ^ 2 / ‖τ‖ ≤ (g (l * ω) / τ).re) → ∀ N : ℕ,
        ‖(∫ l in (-δ)..δ, a (l * ω) * cexp (-(g (l * ω) / τ)) * ω) -
            ω * (π * τ / (G 0 * ω ^ 2)) ^ (1 / 2 : ℂ) * ∑ n ∈ Finset.range N, d n * τ ^ n‖ ≤
          C * Ma * (N ! / ((κ * δ ^ 2 / ‖τ‖) ^ N * √(κ * δ ^ 2 / ‖τ‖))) := by
  -- the Morse coordinate
  set hf : ℂ → ℂ := fun z ↦ G z / G 0 with hf_def
  set k : ℂ → ℂ := fun z ↦ hf z ^ (1 / 2 : ℂ) with hk_def
  set m : ℂ → ℂ := fun z ↦ z * k z with hm_def
  have hGa : ∀ z ∈ ball (0 : ℂ) R, AnalyticAt ℂ G z :=
    fun z hz ↦ hG.analyticAt (isOpen_ball.mem_nhds hz)
  have hf0 : hf 0 = 1 := div_self hG0
  have hka : ∀ z ∈ ball (0 : ℂ) R, hf z ∈ slitPlane → AnalyticAt ℂ k z :=
    fun z hz hs ↦ ((hGa z hz).div_const).cpow analyticAt_const hs
  have hk0 : k 0 = 1 := by simp only [hk_def, hf0, one_cpow]
  have hslit0 : hf 0 ∈ slitPlane := by rw [hf0]; exact one_mem_slitPlane
  have hmA : AnalyticAt ℂ m 0 := analyticAt_id.mul (hka 0 (mem_ball_self hR) hslit0)
  have hdm : deriv m 0 = 1 := by
    have h1 : HasDerivAt m (1 * k 0 + (0 : ℂ) * deriv k 0) 0 := (hasDerivAt_id' (0 : ℂ)).mul
      ((hka 0 (mem_ball_self hR) hslit0).differentiableAt.hasDerivAt)
    rw [h1.deriv, hk0]; ring
  have hdm0 : deriv m 0 ≠ 0 := by rw [hdm]; exact one_ne_zero
  have hm0 : m 0 = 0 := by simp [hm_def]
  set Z := hmA.hasStrictDerivAt.localInverse m (deriv m 0) 0 hdm0 with hZ_def
  have hZa : AnalyticAt ℂ Z 0 := by
    have := hmA.analyticAt_localInverse hdm0
    rwa [hm0] at this
  have hleft : ∀ᶠ x in 𝓝 (0 : ℂ), Z (m x) = x :=
    HasStrictDerivAt.eventually_left_inverse hmA.hasStrictDerivAt hdm0
  have hZ0 : Z 0 = 0 := by
    have := hleft.self_of_nhds; rwa [hm0] at this
  -- radii in the `s`-plane
  obtain ⟨ρ₁, hρ₁, hZan⟩ := hZa.exists_ball_analyticOnNhd
  set r := R / 2 with hr_def
  have hr : 0 < r := by positivity
  obtain ⟨ε, hε, hZε⟩ := Metric.continuousAt_iff.1 hZa.continuousAt r hr
  set Rs := min ρ₁ ε / 2 with hRs_def
  have hRs : 0 < Rs := by positivity
  have hRsρ : closedBall (0 : ℂ) Rs ⊆ ball 0 ρ₁ := closedBall_subset_ball (by
    simp only [hRs_def]; linarith [min_le_left ρ₁ ε, lt_min hρ₁ hε])
  have hZr : ∀ s ∈ closedBall (0 : ℂ) Rs, Z s ∈ ball (0 : ℂ) r := by
    intro s hs
    have h1 : dist s 0 < ε := by
      rw [mem_closedBall] at hs; simp only [hRs_def] at hs
      linarith [min_le_right ρ₁ ε, lt_min hρ₁ hε]
    have := hZε h1
    rwa [hZ0] at this
  have hdZ : ContinuousOn (deriv Z) (closedBall 0 Rs) :=
    (hZan.deriv.continuousOn).mono hRsρ
  obtain ⟨D, hD⟩ := (isCompact_closedBall (0 : ℂ) Rs).exists_bound_of_continuousOn hdZ
  set D' := max D 0
  -- radius in the `z`-plane
  have hev : ∀ᶠ z in 𝓝 (0 : ℂ), (∀ᶠ x in 𝓝 z, Z (m x) = x) ∧ ‖m z‖ < Rs / 2 ∧
      AnalyticAt ℂ m z ∧ hf z ∈ slitPlane ∧ z ∈ ball (0 : ℂ) r := by
    refine (eventually_eventually_nhds.2 hleft).and ?_
    refine Eventually.and ?_ (hmA.eventually_analyticAt.and ?_)
    · exact hmA.continuousAt.norm.eventually_lt continuousAt_const (by
        rw [hm0, norm_zero]; positivity)
    · refine Eventually.and ?_ (isOpen_ball.mem_nhds (mem_ball_self hr))
      have hcf : ContinuousAt hf 0 :=
        ((hGa 0 (mem_ball_self hR)).continuousAt.div_const _)
      exact hcf.eventually (isOpen_slitPlane.mem_nhds hslit0)
  obtain ⟨δ', hδ', hball⟩ := Metric.eventually_nhds_iff_ball.1 hev
  set δ := δ' / 2 with hδ_def
  have hδ : 0 < δ := by positivity
  refine ⟨δ, r, 4 * D' * Rs, hδ, hr, by simp only [hr_def]; linarith, by positivity,
    fun a Ma ha hMa ↦ ?_⟩
  have hMa0 : 0 ≤ Ma := (norm_nonneg _).trans (hMa 0 (mem_ball_self hr))
  set Rn : ℝ≥0 := ⟨Rs, hRs.le⟩ with hRn
  have hRn0 : 0 < Rn := hRs
  have hRnc : (Rn : ℝ) = Rs := rfl
  set b : ℂ → ℂ := fun s ↦ a (Z s) * deriv Z s with hb_def
  have hZd : ∀ s ∈ closedBall (0 : ℂ) Rs, DifferentiableAt ℂ Z s :=
    fun s hs ↦ (hZan s (hRsρ hs)).differentiableAt
  have hbd : DifferentiableOn ℂ b (closedBall 0 Rn) := by
    intro s hs
    have hs' : s ∈ closedBall (0 : ℂ) Rs := hs
    exact (((ha.differentiableAt (isOpen_ball.mem_nhds (hZr s hs'))).comp s (hZd s hs')).mul
      (hZan s (hRsρ hs')).deriv.differentiableAt).differentiableWithinAt
  have hbM : ∀ s ∈ closedBall (0 : ℂ) Rn, ‖b s‖ ≤ Ma * D' := by
    intro s hs
    rw [norm_mul]
    exact mul_le_mul (hMa _ (hZr s hs)) ((hD s hs).trans (le_max_left _ _)) (norm_nonneg _) hMa0
  refine ⟨fun n ↦ grpCoeff b Rs (2 * n) * ((2 * n - 1).doubleFactorial / (2 * G 0) ^ n), ?_⟩
  intro ω τ κ hω hτ hκ hK N
  set c := G 0 / τ with hc_def
  have hc : c ≠ 0 := div_ne_zero hG0 hτ
  have hω0 : ω ≠ 0 := fun h ↦ by rw [h, norm_zero] at hω; exact zero_ne_one hω
  have hτn : 0 < ‖τ‖ := norm_pos_iff.2 hτ
  have hseg : ∀ l ∈ Icc (-δ) δ, ((l : ℂ) * ω) ∈ ball (0 : ℂ) δ' := by
    intro l hl
    rw [mem_ball, dist_zero_right, norm_mul, hω, mul_one, Complex.norm_real, Real.norm_eq_abs]
    have := abs_le.2 ⟨hl.1, hl.2⟩; simp only [hδ_def] at this; linarith
  have hzR : ∀ z ∈ ball (0 : ℂ) δ', z ∈ ball (0 : ℂ) R := fun z hz ↦
    ball_subset_ball (by simp only [hr_def]; linarith) (hball z hz).2.2.2.2
  have hgz : ∀ z ∈ ball (0 : ℂ) δ', c * m z ^ 2 = g z / τ := by
    intro z hz
    rw [hg z (hzR z hz)]
    simp only [hm_def, hk_def, mul_pow, gm_half_sq, hf_def, hc_def]
    field_simp
  have hmz : ∀ z ∈ ball (0 : ℂ) δ', m z ∈ closedBall (0 : ℂ) Rs := fun z hz ↦ by
    rw [mem_closedBall, dist_zero_right]; linarith [(hball z hz).2.1]
  have hmz' : ∀ z ∈ ball (0 : ℂ) δ', m z ∈ ball (0 : ℂ) Rs := fun z hz ↦ by
    rw [mem_ball, dist_zero_right]; linarith [(hball z hz).2.1]
  have hamp : ∀ z ∈ ball (0 : ℂ) δ', b (m z) * deriv m z = a z := by
    intro z hz
    obtain ⟨h1, -, h3, -, -⟩ := hball z hz
    have hc1 : HasDerivAt (Z ∘ m) (deriv Z (m z) * deriv m z) z :=
      (hZd _ (hmz z hz)).hasDerivAt.comp z h3.differentiableAt.hasDerivAt
    have hc2 : HasDerivAt (Z ∘ m) 1 z := (hasDerivAt_id' z).congr_of_eventuallyEq h1
    have hZm : Z (m z) = z := h1.self_of_nhds
    simp only [hb_def, hZm]
    rw [mul_assoc, hc1.unique hc2, mul_one]
  -- the primitive
  set f : ℂ → ℂ := fun s ↦ b s * cexp (-(c * s ^ 2)) with hf'_def
  have hfd : DifferentiableOn ℂ f (ball 0 Rs) :=
    (hbd.mono ball_subset_closedBall).mul (by fun_prop)
  obtain ⟨F, hF⟩ := exists_primitive_of_convex isOpen_ball (convex_ball 0 Rs) hfd
  have hprim : ∀ v ∈ ball (0 : ℂ) Rs, grpPrim b c v = F v - F 0 := by
    intro v hv
    have hvn : ‖v‖ < Rs := by simpa using hv
    have hin : ∀ t ∈ [[(0 : ℝ), 1]], (t : ℂ) * v ∈ ball (0 : ℂ) Rs := by
      intro t ht
      rw [uIcc_of_le zero_le_one] at ht
      rw [mem_ball, dist_zero_right, norm_mul, Complex.norm_real, Real.norm_of_nonneg ht.1]
      nlinarith [norm_nonneg v, ht.2]
    have h := integral_eq_prim_sub (f := f) (F := F) hF (z := fun t : ℝ ↦ (t : ℂ) * v)
      (z' := fun _ ↦ v) (a := 0) (b := 1)
      (fun t _ ↦ by simpa using (hasDerivAt_mul_const v).comp_ofReal (z := t)) hin
      (fun t ht ↦ (((hfd.continuousOn.continuousAt (isOpen_ball.mem_nhds (hin t ht))).comp
        (f := fun t : ℝ ↦ (t : ℂ) * v)
        (by fun_prop : Continuous fun t : ℝ ↦ (t : ℂ) * v).continuousAt).mul
          continuousAt_const).continuousWithinAt)
    simp only [ofReal_zero, zero_mul, ofReal_one, one_mul] at h
    rw [grpPrim, ← h]
  -- the segment integral
  have hlin : ∀ l : ℝ, HasDerivAt (fun y : ℝ ↦ (y : ℂ) * ω) ω l := fun l ↦ by
    simpa using (hasDerivAt_mul_const ω).comp_ofReal (z := l)
  have hpath : ∀ l ∈ [[-δ, δ]], HasDerivAt (fun y : ℝ ↦ m (y * ω)) (deriv m (l * ω) * ω) l := by
    intro l hl
    rw [uIcc_of_le (by linarith)] at hl
    exact ((hball _ (hseg l hl)).2.2.1.differentiableAt.hasDerivAt).comp l (hlin l)
  have hL : (∫ l in (-δ)..δ, a (l * ω) * cexp (-(g (l * ω) / τ)) * ω) =
      F (m (δ * ω)) - F (m ((-δ : ℝ) * ω)) := by
    have h := integral_eq_prim_sub (f := f) (F := F) hF (z := fun y : ℝ ↦ m (y * ω))
      (z' := fun l ↦ deriv m (l * ω) * ω) (a := -δ) (b := δ) hpath
      (fun l hl ↦ by
        rw [uIcc_of_le (by linarith)] at hl
        exact hmz' _ (hseg l hl))
      (fun l hl ↦ by
        rw [uIcc_of_le (by linarith)] at hl
        have hz := hseg l hl
        have hA := (hball _ hz).2.2.1
        refine ContinuousAt.continuousWithinAt ?_
        refine ((hfd.continuousOn.continuousAt (isOpen_ball.mem_nhds (hmz' _ hz))).comp
          (f := fun y : ℝ ↦ m (y * ω))
          (hA.continuousAt.comp (f := fun y : ℝ ↦ (y : ℂ) * ω) (hlin l).continuousAt)).mul
          ((hA.deriv.continuousAt.comp (f := fun y : ℝ ↦ (y : ℂ) * ω)
            (hlin l).continuousAt).mul continuousAt_const))
    rw [← h]
    refine intervalIntegral.integral_congr fun l hl ↦ ?_
    rw [uIcc_of_le (by linarith)] at hl
    have hz := hseg l hl
    simp only [hf'_def]
    rw [hgz _ hz, ← hamp _ hz]
    ring
  -- the decay sectors
  set X := κ * δ ^ 2 / ‖τ‖ with hX_def
  have hX : 0 < X := by positivity
  have hk1 : ∀ z ∈ ball (0 : ℂ) δ', k z ≠ 0 := by
    intro z hz
    have hs := (hball z hz).2.2.2.1
    have hne : hf z ≠ 0 := slitPlane_ne_zero hs
    simp only [hk_def]
    exact (cpow_ne_zero_iff_of_exponent_ne_zero (by norm_num)).2 hne
  set Q : ℝ → ℂ := fun l ↦ gmQ c (ω * k (l * ω)) with hQ_def
  have hmQ : ∀ l ∈ Icc (-δ) δ, l ≠ 0 → gmQ c (m (l * ω)) = (l / |l| : ℝ) * Q l := by
    intro l hl hl0
    have e : m (l * ω) = (l : ℂ) * (ω * k (l * ω)) := by simp only [hm_def]; ring
    rw [e, gm_Q_smul hc (mul_ne_zero hω0 (hk1 _ (hseg l hl))) hl0]
  have hre : ∀ l ∈ Icc (-δ) δ, l ≠ 0 → κ / ‖τ‖ ≤ (c * (ω * k (l * ω)) ^ 2).re := by
    intro l hl hl0
    have e : c * (ω * k (l * ω)) ^ 2 = ((l ^ 2)⁻¹ : ℝ) * (g (l * ω) / τ) := by
      have hl0' : (l : ℂ) ≠ 0 := ofReal_ne_zero.2 hl0
      rw [← hgz _ (hseg l hl)]
      simp only [hm_def]
      push_cast
      field_simp
    rw [e, re_ofReal_mul]
    have hl2 : 0 < l ^ 2 := by positivity
    have := hK l hl
    rw [le_inv_mul_iff₀ hl2]
    calc l ^ 2 * (κ / ‖τ‖) = κ * l ^ 2 / ‖τ‖ := by ring
      _ ≤ _ := this
  have hcont0 : ContinuousAt (fun l : ℝ ↦ ω * k (l * ω)) 0 := by
    have hA : ContinuousAt k (((0 : ℝ) : ℂ) * ω) := by
      rw [ofReal_zero, zero_mul]; exact (hka 0 (mem_ball_self hR) hslit0).continuousAt
    have := hA.comp (f := fun y : ℝ ↦ (y : ℂ) * ω) (hlin 0).continuousAt
    exact continuousAt_const.mul this
  have hre0 : κ / ‖τ‖ ≤ (c * (ω * k ((0 : ℝ) * ω)) ^ 2).re := by
    have ht : Tendsto (fun l : ℝ ↦ (c * (ω * k (l * ω)) ^ 2).re) (𝓝[>] 0)
        (𝓝 ((c * (ω * k ((0 : ℝ) * ω)) ^ 2).re)) :=
      ((Complex.continuous_re.continuousAt.comp
        (continuousAt_const.mul (hcont0.pow 2))).tendsto).mono_left nhdsWithin_le_nhds
    refine ge_of_tendsto ht ?_
    filter_upwards [Ioo_mem_nhdsGT hδ] with l hl
    exact hre l ⟨by linarith [hl.1], hl.2.le⟩ hl.1.ne'
  have hrepos : ∀ l ∈ Icc (-δ) δ, 0 < (c * (ω * k (l * ω)) ^ 2).re := by
    intro l hl
    have h0 : 0 < κ / ‖τ‖ := by positivity
    rcases eq_or_ne l 0 with rfl | hl0
    · exact lt_of_lt_of_le h0 hre0
    · exact lt_of_lt_of_le h0 (hre l hl hl0)
  have hQc : ContinuousOn Q (Icc (-δ) δ) := by
    intro l hl
    have hz := hseg l hl
    have hA := hka _ (hzR _ hz) (hball _ hz).2.2.2.1
    have hv : ContinuousAt (fun y : ℝ ↦ ω * k (y * ω)) l :=
      continuousAt_const.mul
        (hA.continuousAt.comp (f := fun y : ℝ ↦ (y : ℂ) * ω) (hlin l).continuousAt)
    have hw : ContinuousAt (fun y : ℝ ↦ (π : ℂ) / (c * (ω * k (y * ω)) ^ 2)) l :=
      continuousAt_const.div (continuousAt_const.mul (hv.pow 2))
        (fun h0 ↦ by have := hrepos l hl; rw [h0, zero_re] at this; exact lt_irrefl _ this)
    exact (hv.mul (hw.cpow continuousAt_const (gm_slit_of_re (hrepos l hl)))).continuousWithinAt
  have hQsq : ∀ l ∈ Icc (-δ) δ, Q l ^ 2 = π / c := fun l hl ↦
    gm_Q_sq hc (mul_ne_zero hω0 (hk1 _ (hseg l hl)))
  have hpiC : (π : ℂ) / c ≠ 0 := div_ne_zero (ofReal_ne_zero.2 Real.pi_ne_zero) hc
  have hmδ : (-δ : ℝ) ∈ Icc (-δ) δ := ⟨le_rfl, by linarith⟩
  have hpδ : δ ∈ Icc (-δ) δ := ⟨by linarith, le_rfl⟩
  have h0δ : (0 : ℝ) ∈ Icc (-δ) δ := ⟨by linarith, hδ.le⟩
  have hQp := gm_const_of_sq (by linarith) hQc hpiC hQsq hpδ
  have hQ0 := gm_const_of_sq (by linarith) hQc hpiC hQsq h0δ
  set sp := m (δ * ω)
  set sm := m ((-δ : ℝ) * ω)
  have hqp : gmQ c sp = Q 0 := by
    rw [hmQ δ hpδ hδ.ne', abs_of_pos hδ, div_self hδ.ne', ofReal_one, one_mul, hQp, hQ0]
  have hqm : gmQ c sm = -Q 0 := by
    rw [hmQ (-δ) hmδ (by linarith), abs_neg, abs_of_pos hδ, hQ0]
    rw [show -δ / δ = -1 by field_simp]
    push_cast; ring
  have hQω : Q 0 = ω * (π * τ / (G 0 * ω ^ 2)) ^ (1 / 2 : ℂ) := by
    simp only [hQ_def, gmQ, ofReal_zero, zero_mul, hk0, mul_one, hc_def]
    congr 2
    field_simp
  have hsp : ‖sp‖ ≤ (Rn : ℝ) / 2 := by rw [hRnc]; exact (hball _ (hseg δ hpδ)).2.1.le
  have hsm : ‖sm‖ ≤ (Rn : ℝ) / 2 := by rw [hRnc]; exact (hball _ (hseg (-δ) hmδ)).2.1.le
  have hXp : X ≤ (c * sp ^ 2).re := by
    rw [hgz _ (hseg δ hpδ)]; exact hK δ hpδ
  have hXm : X ≤ (c * sm ^ 2).re := by
    rw [hgz _ (hseg (-δ) hmδ)]
    have := hK (-δ) hmδ
    rwa [neg_sq] at this
  have hq : sm * (π / (c * sm ^ 2)) ^ (1 / 2 : ℂ) = -(sp * (π / (c * sp ^ 2)) ^ (1 / 2 : ℂ)) := by
    change gmQ c sm = -gmQ c sp
    rw [hqm, hqp]
  have hmain := grp_main hbd hRn0 hbM hX hsp hsm hXp hXm hq N
  rw [hL, show F sp - F sm = grpPrim b c sp - grpPrim b c sm by
    rw [hprim _ (hmz' _ (hseg δ hpδ)), hprim _ (hmz' _ (hseg (-δ) hmδ))]; ring]
  have hS : ω * (π * τ / (G 0 * ω ^ 2)) ^ (1 / 2 : ℂ) * ∑ n ∈ Finset.range N,
      grpCoeff b Rs (2 * n) * ((2 * n - 1).doubleFactorial / (2 * G 0) ^ n) * τ ^ n =
      sp * (π / (c * sp ^ 2)) ^ (1 / 2 : ℂ) * ∑ n ∈ Finset.range N,
        grpCoeff b Rn (2 * n) * ((2 * n - 1).doubleFactorial / (2 * c) ^ n) := by
    change _ = gmQ c sp * _
    rw [hqp, hQω, hRnc]
    congr 1
    refine Finset.sum_congr rfl fun n _ ↦ ?_
    simp only [hc_def]
    rw [show 2 * (G 0 / τ) = 2 * G 0 / τ by ring, div_pow]
    field_simp
  rw [hS]
  refine hmain.trans (le_of_eq ?_)
  rw [hRnc]
  ring

end QSeries.Analytic
