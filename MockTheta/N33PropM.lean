module

public import MockTheta.N33MLine
public import MockTheta.N33MAdm
public import MockTheta.N29PropE
import Mathlib.Tactic

/-!
# v35 Proposition M (iii) across the positive real axis: `J₀` on shifted lines

For a line `L = e^{−iδ}(ih₀ + ℝ)` admissible for the strip `0` (`n28_adm`) the kernel integral
`J₀(v) = ∫_L e^{−πiy²+2πvy}/(Φ_b(y)(1 + e^{2πy/b}/w̃)) dy`, `w̃ = e^{2πic₀/x}`, is

* `n33_m_Jup x c₀ δ h₀ v` for `Im x > 0` (`Φ_b` by its product at the modulus `x`),
* `n28_Jline x w̃ δ h₀ v` for `Im x < 0` (`Φ_b` by its product at the modulus `1/x`),

and on the axis the integral of `e^{−πiy²+2πvy}·Ψ(y)/(1 + e^{2πy/b}/w̃)`, `Ψ = n29_Psi` the
continuation of `1/Φ_b` (`n33_m_J`). `n33_m_propM`: the glued function is holomorphic in
`(x, c₀, v)` on `U × ℂ`, `U` an open neighbourhood of every `(a, c₀)`, `a > 0`, at which `L` is
admissible. The bounds are Lemma E′ (`n33_m_psi_bound`, `n33_m_kernel_bound`), the holomorphy is
`differentiableOn_integral_gaussLine`, and the gluing uses `n29_inv_Phi_upper/lower` off a null
set of the line (`n33_m_ae_N_ne_zero`).
-/

@[expose] public section

open Complex Set Filter Topology MeasureTheory Metric
open scoped Real

noncomputable section

namespace MockTheta.N33

open MockTheta.Z9 MockTheta.N21 MockTheta.N27 MockTheta.N28 MockTheta.N29 QSeries.Analytic

/-! ### Definitions -/

/-- The kernel `1/(1 + e^{2πy/b}/w̃)`, `w̃ = e^{2πic₀/x}`, `b = √x`. -/
def n33_m_ker (x c₀ y : ℂ) : ℂ := (1 + cexp (2 * π * y / z9_b x) / cexp (2 * π * I * c₀ / x))⁻¹

/-- The base point `y₀ = e^{−iδ}·ih₀` of the line `e^{−iδ}(ih₀ + ℝ)`. -/
def n33_m_y0 (δ h₀ : ℝ) : ℂ := cexp (-(δ * I)) * (h₀ * I)

/-- The non-Gaussian part `Ψ(y)/(1 + e^{2πy/b}/w̃)·e^{−iδ}` of the integrand at
`y = y₀ + r·e^{−iδ}`, `p = (x, c₀)`. -/
def n33_m_A (c δ h₀ : ℝ) (p : ℂ × ℂ) (r : ℝ) : ℂ :=
  n29_Psi p.1 c (n33_m_y0 δ h₀ + r * cexp (-(δ * I))) *
    n33_m_ker p.1 p.2 (n33_m_y0 δ h₀ + r * cexp (-(δ * I))) * cexp (-(δ * I))

/-- `∫ e^{−πiy²+2πvy}·Ψ(y)/(1 + e^{2πy/b}/w̃) dy` along `e^{−iδ}(ih₀ + ℝ)`, `p = (x, c₀)`. -/
def n33_m_int (c δ h₀ : ℝ) (p : ℂ × ℂ) (v : ℂ) : ℂ :=
  ∫ r : ℝ, cexp (-(π * I * (n33_m_y0 δ h₀ + r * cexp (-(δ * I))) ^ 2) +
    2 * π * v * (n33_m_y0 δ h₀ + r * cexp (-(δ * I)))) * n33_m_A c δ h₀ p r

/-- The kernel integral `J₀(v)` of v35 along `e^{−iδ}(ih₀ + ℝ)` for `Im x > 0`:
`∫ e^{−πiy²+2πvy}/(Φ_b(y)(1 + e^{2πy/b}/w̃)) dy`, `w̃ = e^{2πic₀/x}`, `Φ_b` by its product at
the modulus `x`. -/
def n33_m_Jup (x c₀ : ℂ) (δ h₀ : ℝ) (v : ℂ) : ℂ :=
  ∫ r : ℝ, n21_g x v (cexp (-(δ * I)) * (r + h₀ * I)) /
    (1 + cexp (2 * π * (cexp (-(δ * I)) * (r + h₀ * I)) / z9_b x) /
      cexp (2 * π * I * c₀ / x)) * cexp (-(δ * I))

/-- The continuation of `J₀`: `n33_m_Jup` above the axis, `n28_Jline x w̃ δ h₀ v` below it, and
the integral with `Ψ` (`n33_m_int`, contour height `n29_c x` of Faddeev's integral) on it. -/
def n33_m_J (δ h₀ : ℝ) (x c₀ v : ℂ) : ℂ :=
  if 0 < x.im then n33_m_Jup x c₀ δ h₀ v
  else if x.im < 0 then n28_Jline x (cexp (2 * π * I * c₀ / x)) δ h₀ v
  else n33_m_int (n29_c x) δ h₀ (x, c₀) v

lemma n33_m_pt (δ h₀ r : ℝ) :
    cexp (-(δ * I)) * (r + h₀ * I) = n33_m_y0 δ h₀ + r * cexp (-(δ * I)) := by
  rw [n33_m_y0]; ring

/-! ### Gluing -/

/-- For `Im X > 0` and `κ ≠ 0`, `N(y₀ + rκ) ≠ 0` for almost every real `r`. -/
theorem n33_m_ae_N_ne_zero {X : ℂ} (hX : 0 < X.im) (y₀ : ℂ) {κ : ℂ} (hκ : κ ≠ 0) :
    ∀ᵐ r : ℝ, z9_N X (y₀ + r * κ) ≠ 0 := by
  have hinj : Function.Injective fun r : ℝ ↦ y₀ + r * κ := by
    intro s t h
    have : (s : ℂ) * κ = t * κ := by simpa using h
    exact_mod_cast mul_right_cancel₀ hκ this
  have hS := (n33_m_N_zero_countable hX).preimage hinj
  have h0 := hS.measure_zero volume
  rw [measure_eq_zero_iff_ae_notMem] at h0
  filter_upwards [h0] with r hr
  exact hr

theorem n33_m_glue_upper {x c₀ : ℂ} {c δ h₀ : ℝ} (hxi : 0 < x.im) (hx : 0 < x.re) (hc : 0 < c)
    (hc1 : c < 1) (hcx : c < (x⁻¹).re) (v : ℂ) :
    n33_m_Jup x c₀ δ h₀ v = n33_m_int c δ h₀ (x, c₀) v := by
  unfold n33_m_Jup n33_m_int
  refine integral_congr_ae ?_
  filter_upwards [n33_m_ae_N_ne_zero hxi (n33_m_y0 δ h₀) (Complex.exp_ne_zero (-(δ * I)))]
    with r hr
  rw [n33_m_pt, n21_g, div_eq_mul_inv (cexp _) (z9_Phi _ _),
    n29_inv_Phi_upper hxi hx hc hc1 hcx hr, n33_m_A, n33_m_ker]
  simp only
  ring

theorem n33_m_glue_lower {x c₀ : ℂ} {c δ h₀ : ℝ} (hxi : x.im < 0) (hx : 0 < x.re) (hc : 0 < c)
    (hc1 : c < 1) (hcx : c < (x⁻¹).re) (v : ℂ) :
    n28_Jline x (cexp (2 * π * I * c₀ / x)) δ h₀ v = n33_m_int c δ h₀ (x, c₀) v := by
  unfold n28_Jline n33_m_int
  refine integral_congr_ae ?_
  filter_upwards [n33_m_ae_N_ne_zero (n29_im_inv_pos hxi) (n33_m_y0 δ h₀)
    (Complex.exp_ne_zero (-(δ * I)))] with r hr
  have e1 : 2 * π * (z9_b x)⁻¹ * (n33_m_y0 δ h₀ + r * cexp (-(δ * I))) =
      2 * π * (n33_m_y0 δ h₀ + r * cexp (-(δ * I))) / z9_b x := by ring
  rw [n33_m_pt, n21_g, div_eq_mul_inv (cexp _) (z9_Phi _ _),
    n29_inv_Phi_lower hxi hx hc hc1 hcx hr, n29_b_inv hx, e1, n33_m_A, n33_m_ker]
  simp only
  ring

/-! ### Local holomorphy -/

/-- Near an admissible `(a, c₀)`, `a > 0`: the line stays admissible, and the integral with `Ψ`
is holomorphic in `(x, c₀, v)`. -/
theorem n33_m_pre {a δ h₀ c : ℝ} {c₀ : ℂ} (ha : 0 < a) (hadm : n28_adm (a : ℂ) c₀ δ h₀)
    (hc : 0 < c) (hc1 : c < 1) (hca : c < ((a : ℂ)⁻¹).re) :
    ∃ ρ > 0, (∀ p ∈ ball ((a : ℂ), c₀) ρ, 0 < p.1.re ∧ c < (p.1⁻¹).re ∧ n28_adm p.1 p.2 δ h₀) ∧
      DifferentiableOn ℂ (fun q : (ℂ × ℂ) × ℂ ↦ n33_m_int c δ h₀ q.1 q.2)
        (ball ((a : ℂ), c₀) ρ ×ˢ univ) := by
  have hpi := Real.pi_pos
  have ha' : 0 < (a : ℂ).re := by simpa using ha
  have hane : (a : ℂ) ≠ 0 := by exact_mod_cast ha.ne'
  set e := cexp (-(δ * I))
  set y₀ := n33_m_y0 δ h₀
  have hδ : 0 < δ := hadm.1
  have hδ2 : δ < π / 2 := by
    have h := hadm.2.1
    rwa [n33_m_n27_b ha', n29_arg_b_real ha, abs_zero, sub_zero] at h
  have hev := n33_m_adm_eventually ha hadm
  -- goodness and kernel poles from the heights
  have hgp : ∀ p : ℂ × ℂ, 0 < p.1.re → n28_adm p.1 p.2 δ h₀ → ∀ s : ℝ,
      n29_good p.1 (y₀ + s * e) ∧ 1 + cexp (2 * π * (y₀ + s * e) / z9_b p.1) /
        cexp (2 * π * I * p.2 / p.1) ≠ 0 := by
    intro p hp hA s
    obtain ⟨-, h2, h3, h4, h5⟩ := hA
    rw [n33_m_n27_b hp] at h2
    have hh : n28_ht δ (y₀ + s * e) = h₀ := n33_m_ht_line δ h₀ s
    refine ⟨n33_m_good_of_ht hp hδ h2 (by rw [hh]; exact h4), n33_m_ker_ne_zero hp hδ h2
      (by rw [hh]; exact h3) (by rw [hh]; exact h5)⟩
  have hgood : ∀ᶠ x in 𝓝 (a : ℂ), ∀ s : ℝ, n29_good x (y₀ + s * e) := by
    have ht : Tendsto (fun x : ℂ ↦ (x, c₀)) (𝓝 (a : ℂ)) (𝓝 ((a : ℂ), c₀)) :=
      (continuous_id.prodMk continuous_const).tendsto _
    filter_upwards [ht.eventually hev] with x hx s
    exact (hgp (x, c₀) hx.1 hx.2 s).1
  have hker : ∀ᶠ p in 𝓝 ((a : ℂ), c₀), ∀ s : ℝ,
      1 + cexp (2 * π * (y₀ + s * e) / z9_b p.1) / cexp (2 * π * I * p.2 / p.1) ≠ 0 := by
    filter_upwards [hev] with p hp s
    exact (hgp p hp.1 hp.2 s).2
  obtain ⟨C, hC, hψ⟩ := n33_m_psi_bound ha hδ hδ2 hc hc1 hca hgood
  obtain ⟨K, hK, hk⟩ := n33_m_kernel_bound ha hδ hδ2 hker
  have hψ' := (continuous_fst.tendsto ((a : ℂ), c₀)).eventually hψ
  have hcinv : ContinuousAt (fun p : ℂ × ℂ ↦ (p.1⁻¹).re) ((a : ℂ), c₀) :=
    (continuous_re.continuousAt.comp (continuousAt_inv₀ hane)).comp_of_eq
      (f := fun p : ℂ × ℂ ↦ p.1) continuous_fst.continuousAt rfl
  have ev2 : ∀ᶠ p : ℂ × ℂ in 𝓝 ((a : ℂ), c₀), c < (p.1⁻¹).re :=
    continuousAt_const.eventually_lt hcinv hca
  obtain ⟨ρ, hρ, hball⟩ := Metric.eventually_nhds_iff.1 (hev.and (ev2.and (hψ'.and hk)))
  refine ⟨ρ, hρ, fun p hp ↦ ⟨(hball hp).1.1, (hball hp).2.1, (hball hp).1.2⟩, ?_⟩
  have hball' : ∀ p ∈ ball ((a : ℂ), c₀) ρ, _ := fun p hp ↦ hball (mem_ball.1 hp)
  refine differentiableOn_integral_gaussLine (E := ℂ × ℂ) (A := n33_m_A c δ h₀) isOpen_ball
    (C := C * Real.exp (π * ‖y₀‖ ^ 2) * K) (K := 2 * π * ‖y₀‖) hδ hδ2 ?_ ?_ ?_
  · intro p hp
    obtain ⟨⟨h1, h2⟩, h3, -, -⟩ := hball' p hp
    refine Continuous.aestronglyMeasurable ?_
    have hP : Continuous fun r : ℝ ↦ n29_Psi p.1 c (y₀ + r * e) := by
      refine continuous_iff_continuousAt.2 fun r ↦ ?_
      exact (n29_continuousAt_Psi h1 hc hc1 h3 (hgp p h1 h2 r).1).comp
        (f := fun r : ℝ ↦ (p.1, y₀ + r * e)) (x := r) (by fun_prop)
    have hb := n29_b_ne h1
    have hx0 := n29_ne_zero_of_re h1
    have hKc : Continuous fun r : ℝ ↦ n33_m_ker p.1 p.2 (y₀ + r * e) := by
      unfold n33_m_ker
      exact Continuous.inv₀ (by fun_prop) fun r ↦ (hgp p h1 h2 r).2
    unfold n33_m_A
    exact (hP.mul hKc).mul continuous_const
  · intro r p hp
    obtain ⟨⟨h1, h2⟩, h3, -, -⟩ := hball' p hp
    have hb := n29_b_ne h1
    have hx0 := n29_ne_zero_of_re h1
    have hP := (n29_differentiableAt_Psi h1 hc hc1 h3 (hgp p h1 h2 r).1).comp p
      (f := fun p' : ℂ × ℂ ↦ (p'.1, y₀ + r * e)) (by fun_prop)
    have hbd : DifferentiableAt ℂ (fun p' : ℂ × ℂ ↦ z9_b p'.1) p :=
      (n29_differentiableAt_b h1).comp p differentiableAt_fst
    have hKd : DifferentiableAt ℂ (fun p' : ℂ × ℂ ↦ n33_m_ker p'.1 p'.2 (y₀ + r * e)) p := by
      have hE1 : DifferentiableAt ℂ
          (fun p' : ℂ × ℂ ↦ cexp (2 * π * (y₀ + r * e) / z9_b p'.1)) p := by
        simp only [div_eq_mul_inv]
        exact ((differentiableAt_const _).mul (hbd.inv hb)).cexp
      have hE2 : DifferentiableAt ℂ (fun p' : ℂ × ℂ ↦ cexp (2 * π * I * p'.2 / p'.1)) p := by
        simp only [div_eq_mul_inv]
        exact (((differentiableAt_const _).mul differentiableAt_snd).mul
          ((differentiableAt_fst (p := p)).inv hx0)).cexp
      have hden : DifferentiableAt ℂ (fun p' : ℂ × ℂ ↦ 1 + cexp (2 * π * (y₀ + r * e) / z9_b p'.1) /
          cexp (2 * π * I * p'.2 / p'.1)) p :=
        ((differentiableAt_const (1 : ℂ)).add (hE1.mul (hE2.inv (Complex.exp_ne_zero _))))
          |>.congr_of_eventuallyEq (Eventually.of_forall fun q ↦ congrArg (1 + ·)
            (div_eq_mul_inv _ _))
      unfold n33_m_ker
      exact hden.inv (hgp p h1 h2 r).2
    unfold n33_m_A
    exact (hP.mul hKd).mul (differentiableAt_const _)
  · intro p hp r
    obtain ⟨-, -, h4, h5⟩ := hball' p hp
    have hPs := n33_m_psi_exp_le (y₀ := y₀) (x := p.1) (c := c) (s := r) hδ hδ2 (h4 r).1 (h4 r).2
    unfold n33_m_A
    rw [norm_mul, norm_mul, norm_cexp_neg_mul_I, mul_one]
    have hk0 : ‖n33_m_ker p.1 p.2 (y₀ + r * e)‖ ≤ K := h5 r
    calc _ ≤ (C * Real.exp (π * ‖y₀‖ ^ 2) * Real.exp (2 * π * ‖y₀‖ * |r|)) * K :=
          mul_le_mul hPs hk0 (norm_nonneg _) (by positivity)
      _ = _ := by ring

/-- Near an admissible `(a, c₀)`, `a > 0`, the glued function is the integral with `Ψ` at the
fixed height `n29_c a`, which is holomorphic there. -/
theorem n33_m_local {a δ h₀ : ℝ} {c₀ : ℂ} (ha : 0 < a) (hadm : n28_adm (a : ℂ) c₀ δ h₀) :
    ∃ ρ > 0, (∀ p ∈ ball ((a : ℂ), c₀) ρ, 0 < p.1.re ∧ n28_adm p.1 p.2 δ h₀) ∧
      DifferentiableOn ℂ (fun q : (ℂ × ℂ) × ℂ ↦ n33_m_int (n29_c a) δ h₀ q.1 q.2)
        (ball ((a : ℂ), c₀) ρ ×ˢ univ) ∧
      ∀ p ∈ ball ((a : ℂ), c₀) ρ, ∀ v,
        n33_m_J δ h₀ p.1 p.2 v = n33_m_int (n29_c a) δ h₀ p v := by
  obtain ⟨hc, hc1, hca⟩ := n29_c_valid (n29_inv_re_real ha)
  obtain ⟨ρ, hρ, hval, hd⟩ := n33_m_pre ha hadm hc hc1 hca
  refine ⟨ρ, hρ, fun p hp ↦ ⟨(hval p hp).1, (hval p hp).2.2⟩, hd, fun p hpB v ↦ ?_⟩
  obtain ⟨hx, hcx, hA⟩ := hval p hpB
  obtain ⟨x, c₁⟩ := p
  simp only at hx hcx hA ⊢
  rcases lt_trichotomy x.im 0 with hi | hi | hi
  · simp only [n33_m_J, if_neg (not_lt.2 hi.le), if_pos hi]
    exact n33_m_glue_lower hi hx hc hc1 hcx v
  · -- a real point: compare the heights `c(x)` and `c(a)` by continuity from above
    have hx' := n29_real_of_im hi
    set a' := x.re
    have ha' : 0 < a' := hx
    obtain ⟨hc', hc1', hca'⟩ := n29_c_valid (n29_inv_re_real ha')
    have hA' : n28_adm (a' : ℂ) c₁ δ h₀ := by rw [← hx']; exact hA
    obtain ⟨ρ', hρ', hval', hd'⟩ := n33_m_pre ha' hA' hc' hc1' hca'
    have hxb' : (x, c₁) ∈ ball ((a' : ℂ), c₁) ρ' := by rw [← hx']; exact mem_ball_self hρ'
    have hcxa : n29_c x = n29_c (a' : ℂ) := by rw [← hx']
    simp only [n33_m_J, if_neg (lt_irrefl _), hi, hcxa]
    have hn : ball ((a : ℂ), c₀) ρ ∩ ball ((a' : ℂ), c₁) ρ' ∈ 𝓝 (x, c₁) :=
      inter_mem (isOpen_ball.mem_nhds hpB) (isOpen_ball.mem_nhds hxb')
    have hpath : Tendsto (fun x' : ℂ ↦ (x', c₁)) (𝓝 x) (𝓝 (x, c₁)) :=
      (continuous_id.prodMk continuous_const).tendsto _
    have cont : ∀ {G : (ℂ × ℂ) × ℂ → ℂ} {V : Set (ℂ × ℂ)},
        DifferentiableOn ℂ G (V ×ˢ univ) → IsOpen V → (x, c₁) ∈ V →
        ContinuousAt (fun x' ↦ G ((x', c₁), v)) x := fun hG hV hxV ↦
      ((hG.differentiableAt ((hV.prod isOpen_univ).mem_nhds ⟨hxV, mem_univ v⟩)).continuousAt).comp
        (f := fun x' ↦ ((x', c₁), v)) (by fun_prop)
    refine n29_eq_of_upper (f := fun x' ↦ n33_m_int (n29_c (a' : ℂ)) δ h₀ (x', c₁) v)
      (g := fun x' ↦ n33_m_int (n29_c a) δ h₀ (x', c₁) v) hi
      (cont hd' isOpen_ball hxb') (cont hd isOpen_ball hpB) ?_
    filter_upwards [hpath.eventually hn] with x' hx'' hpos
    obtain ⟨h1, h2, -⟩ := hval (x', c₁) hx''.1
    obtain ⟨-, h2', -⟩ := hval' (x', c₁) hx''.2
    exact (n33_m_glue_upper hpos h1 hc' hc1' h2' v).symm.trans
      (n33_m_glue_upper hpos h1 hc hc1 h2 v)
  · simp only [n33_m_J, if_pos hi]
    exact n33_m_glue_upper hi hx hc hc1 hcx v

/-! ### Proposition M (iii) across the positive real axis -/

/-- **Proposition M (iii) of v35 across the positive real axis, for `J₀` on a shifted line.**
For fixed `δ` and `h₀` there is an open set `U ⊆ ℂ²` that contains every `(a, c₀)` with `a > 0`
at which the line `e^{−iδ}(ih₀ + ℝ)` is admissible for the strip `0` (`n28_adm`), on which the
line stays admissible, and such that the kernel integral `J₀(v)` along this line —
`n33_m_Jup x c₀ δ h₀ v` for `Im x > 0` and `n28_Jline x (e^{2πic₀/x}) δ h₀ v` for `Im x < 0`
— is the restriction of a function holomorphic in `(x, c₀, v)` on `U × ℂ`.

Scope: only the strip `k = 0` and only a neighbourhood of the positive real axis
(`x` near `(0, ∞)`, not the whole cut plane), for one fixed line `(δ, h₀)` (independence of the
admissible line, Lemma L, is not formalised), and only `J₀`, not `𝒥 = ν·J_k + Σ t_n` nor the
matrix `𝐒_y`, its meromorphy in `(a, κ, x)` or the S-law; `κ` enters as `c₀` through
`w̃ = e^{2πic₀/x}`. On the axis the function is the integral with `Ψ`, the continuation of
`1/Φ_b` by Faddeev's integral (`n29_Psi`). Below the axis `Φ_b` is the product at `1/x`.
[formalises: v35 Proposition M (iii, J₀ across the positive real axis)] -/
theorem n33_m_propM (δ h₀ : ℝ) :
    ∃ U : Set (ℂ × ℂ), IsOpen U ∧
      (∀ a : ℝ, 0 < a → ∀ c₀ : ℂ, n28_adm (a : ℂ) c₀ δ h₀ → ((a : ℂ), c₀) ∈ U) ∧
      (∀ p ∈ U, 0 < p.1.re ∧ n28_adm p.1 p.2 δ h₀) ∧
      DifferentiableOn ℂ (fun q : (ℂ × ℂ) × ℂ ↦ n33_m_J δ h₀ q.1.1 q.1.2 q.2) (U ×ˢ univ) ∧
      ∀ p ∈ U, ∀ v : ℂ,
        (0 < p.1.im → n33_m_J δ h₀ p.1 p.2 v = n33_m_Jup p.1 p.2 δ h₀ v) ∧
        (p.1.im < 0 →
          n33_m_J δ h₀ p.1 p.2 v = n28_Jline p.1 (cexp (2 * π * I * p.2 / p.1)) δ h₀ v) := by
  set T := {q : ℝ × ℂ // 0 < q.1 ∧ n28_adm (q.1 : ℂ) q.2 δ h₀}
  choose ρ hρ hval hd heq using fun q : T ↦ n33_m_local q.2.1 q.2.2
  refine ⟨⋃ q : T, ball ((q.1.1 : ℂ), q.1.2) (ρ q), isOpen_iUnion fun _ ↦ isOpen_ball,
    fun a ha c₀ hA ↦ mem_iUnion.2 ⟨⟨(a, c₀), ha, hA⟩, mem_ball_self (hρ _)⟩, ?_, ?_, ?_⟩
  · intro p hp
    obtain ⟨q, hq⟩ := mem_iUnion.1 hp
    exact hval q p hq
  · rintro ⟨p, v⟩ ⟨hp, -⟩
    obtain ⟨q, hq⟩ := mem_iUnion.1 hp
    have hn : ball ((q.1.1 : ℂ), q.1.2) (ρ q) ×ˢ univ ∈ 𝓝 (p, v) :=
      (isOpen_ball.prod isOpen_univ).mem_nhds ⟨hq, mem_univ v⟩
    refine (((hd q).differentiableAt hn).congr_of_eventuallyEq ?_).differentiableWithinAt
    filter_upwards [hn] with r hr
    exact heq q r.1 hr.1 r.2
  · intro p _ v
    refine ⟨fun hi ↦ ?_, fun hi ↦ ?_⟩
    · simp only [n33_m_J, if_pos hi]
    · simp only [n33_m_J, if_neg (not_lt.2 hi.le), if_pos hi]

end MockTheta.N33
