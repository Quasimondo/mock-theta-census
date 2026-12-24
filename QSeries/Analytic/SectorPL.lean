module

public import Mathlib.Analysis.Complex.AbsMax
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic

/-!
# A Phragmén–Lindelöf bound in a truncated sector of opening less than `π/2`

`truncSector R₀ a b = {ζ : R₀ ≤ |ζ|, Im ζ ≥ 0, a·Im ζ ≤ b·Re ζ}`; for `a = cos φ₀`, `b = sin φ₀`
(`0 < φ₀ < π/2`) this is `{|ζ| ≥ R₀, 0 ≤ arg ζ ≤ φ₀}`.

* `truncSector_bound`: a function holomorphic on the closed truncated sector (`a > 0`, `b ≥ 0`), of
  exponential growth `|g| ≤ A·e^{B|ζ|}` there and bounded by `M` on the arc `|ζ| = R₀` and on
  the two rays, is bounded by `M` in the whole sector. Proof: the maximum modulus principle on
  `{R₀ < |ζ| < R}` for `g·exp(−δζ²(a − bi))`, whose modulus is at most `e^{−δa|ζ|²}`, then
  `R → ∞` and `δ → 0`.
* `rpow_le_mul_exp_eta`: `y^B ≤ M·e^{ηy}` for `y ≥ 1`, for every `η > 0`.
-/

@[expose] public section

open Complex Set Filter Topology Metric

noncomputable section

namespace QSeries.Analytic

/-- The truncated closed sector `{R₀ ≤ |ζ|, Im ζ ≥ 0, a·Im ζ ≤ b·Re ζ}`; for `a = cos φ₀`,
`b = sin φ₀` this is `{R₀ ≤ |ζ|, 0 ≤ arg ζ ≤ φ₀}`. -/
def truncSector (R₀ a b : ℝ) : Set ℂ :=
  {ζ | R₀ ≤ ‖ζ‖ ∧ 0 ≤ ζ.im ∧ ζ.im * a ≤ ζ.re * b}

lemma norm_sq_eq_re_im (ζ : ℂ) : ‖ζ‖ ^ 2 = ζ.re ^ 2 + ζ.im ^ 2 := by
  rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]; ring

/-- `Re(ζ²(a − bi)) ≥ a·|ζ|²` in the sector. -/
lemma re_sq_mul_ge {a b : ℝ} {ζ : ℂ} (h1 : 0 ≤ ζ.im) (h2 : ζ.im * a ≤ ζ.re * b) :
    a * ‖ζ‖ ^ 2 ≤ (ζ ^ 2 * (a - b * I)).re := by
  rw [norm_sq_eq_re_im]
  simp only [pow_two, Complex.mul_re, Complex.mul_im, Complex.sub_re, Complex.sub_im,
    Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im]
  nlinarith [mul_nonneg h1 (sub_nonneg.2 h2)]

/-- **Phragmén–Lindelöf in a truncated sector of opening `< π/2`.** If `g` is holomorphic on
the closed truncated sector, `|g| ≤ A·e^{B|ζ|}` there, and `|g| ≤ M` on the arc `|ζ| = R₀` and on
the two rays, then `|g| ≤ M` on the whole sector. -/
theorem truncSector_bound {R₀ a b A B M : ℝ} (hR₀ : 0 < R₀) (ha : 0 < a) (hb0 : 0 ≤ b)
    {g : ℂ → ℂ}
    (hd : ∀ ζ ∈ truncSector R₀ a b, DifferentiableAt ℂ g ζ)
    (hgrow : ∀ ζ ∈ truncSector R₀ a b, ‖g ζ‖ ≤ A * Real.exp (B * ‖ζ‖))
    (hbd : ∀ ζ ∈ truncSector R₀ a b, (‖ζ‖ = R₀ ∨ ζ.im = 0 ∨ ζ.im * a = ζ.re * b) →
      ‖g ζ‖ ≤ M) :
    ∀ ζ ∈ truncSector R₀ a b, ‖g ζ‖ ≤ M := by
  intro ζ₀ hζ₀
  by_cases hb : ‖ζ₀‖ = R₀ ∨ ζ₀.im = 0 ∨ ζ₀.im * a = ζ₀.re * b
  · exact hbd ζ₀ hζ₀ hb
  push Not at hb
  obtain ⟨hb1, hb2, hb3⟩ := hb
  obtain ⟨h1, h2, h3⟩ := hζ₀
  have h1' : R₀ < ‖ζ₀‖ := lt_of_le_of_ne h1 (Ne.symm hb1)
  have h2' : 0 < ζ₀.im := lt_of_le_of_ne h2 (Ne.symm hb2)
  have h3' : ζ₀.im * a < ζ₀.re * b := lt_of_le_of_ne h3 hb3
  have hR0mem : (R₀ : ℂ) ∈ truncSector R₀ a b :=
    ⟨by rw [Complex.norm_real, Real.norm_of_nonneg hR₀.le], by simp,
      by simp; positivity⟩
  have hM : 0 ≤ M := (norm_nonneg _).trans (hbd _ hR0mem (Or.inr (Or.inl (by simp))))
  set S := truncSector R₀ a b
  have key : ∀ δ : ℝ, 0 < δ → ‖g ζ₀‖ ≤ (M + δ) * Real.exp (δ * ‖ζ₀ ^ 2 * (a - b * I)‖) := by
    intro δ hδ
    set e : ℂ → ℂ := fun ζ ↦ cexp (-(δ * (ζ ^ 2 * (a - b * I))))
    set h : ℂ → ℂ := fun ζ ↦ g ζ * e ζ
    have hdec : ∀ ζ ∈ S, ‖e ζ‖ ≤ Real.exp (-(δ * a * ‖ζ‖ ^ 2)) := by
      intro ζ hζ
      simp only [e, Complex.norm_exp]
      apply Real.exp_le_exp.2
      have := re_sq_mul_ge hζ.2.1 hζ.2.2
      have hre : (-((δ : ℂ) * (ζ ^ 2 * ((a : ℂ) - (b : ℂ) * I)))).re =
          -(δ * (ζ ^ 2 * (a - b * I)).re) := by
        simp only [Complex.neg_re, Complex.re_ofReal_mul]
      rw [hre]; nlinarith
    have hdh : ∀ ζ ∈ S, DifferentiableAt ℂ h ζ := fun ζ hζ ↦
      (hd ζ hζ).mul (by fun_prop)
    -- a radius `R`
    have hev1 : ∀ᶠ R in atTop, |A| * Real.exp (-R) < M + δ := by
      have : Tendsto (fun R : ℝ ↦ |A| * Real.exp (-R)) atTop (𝓝 0) := by
        simpa using Real.tendsto_exp_neg_atTop_nhds_zero.const_mul |A|
      exact this.eventually (gt_mem_nhds (by linarith))
    have hev2 : ∀ᶠ R in atTop, max ((B + 1) / (δ * a)) (‖ζ₀‖ + 1) ≤ R := eventually_ge_atTop _
    obtain ⟨R, hR1, hR2⟩ := (hev1.and hev2).exists
    have hRa : (B + 1) / (δ * a) ≤ R := (le_max_left _ _).trans hR2
    have hRz : ‖ζ₀‖ < R := by linarith [(le_max_right _ _).trans hR2]
    have hR0 : 0 ≤ R := by linarith [norm_nonneg ζ₀]
    have hRbig : ∀ ζ ∈ S, ‖ζ‖ = R → ‖h ζ‖ ≤ M + δ := by
      intro ζ hζ hn
      have hδa : 0 < δ * a := mul_pos hδ ha
      have hBR : B * R - δ * a * R ^ 2 ≤ -R := by
        rw [div_le_iff₀ hδa] at hRa; nlinarith
      calc ‖h ζ‖ = ‖g ζ‖ * ‖e ζ‖ := norm_mul _ _
        _ ≤ |A| * Real.exp (B * R) * Real.exp (-(δ * a * R ^ 2)) := by
          rw [← hn]
          exact mul_le_mul ((hgrow ζ hζ).trans (by gcongr; exact le_abs_self A))
            (hdec ζ hζ) (norm_nonneg _) (by positivity)
        _ = |A| * Real.exp (B * R - δ * a * R ^ 2) := by
          rw [mul_assoc, ← Real.exp_add]; ring_nf
        _ ≤ |A| * Real.exp (-R) := by gcongr
        _ ≤ M + δ := hR1.le
    set U : Set ℂ := {ζ | R₀ < ‖ζ‖ ∧ ‖ζ‖ < R ∧ 0 < ζ.im ∧ ζ.im * a < ζ.re * b}
    set K : Set ℂ := {ζ | R₀ ≤ ‖ζ‖ ∧ ‖ζ‖ ≤ R ∧ 0 ≤ ζ.im ∧ ζ.im * a ≤ ζ.re * b}
    have hUo : IsOpen U := by
      simp only [U, Set.ofPred_and]
      refine (isOpen_lt continuous_const continuous_norm).inter
        ((isOpen_lt continuous_norm continuous_const).inter
        ((isOpen_lt continuous_const Complex.continuous_im).inter ?_))
      exact isOpen_lt (Complex.continuous_im.mul continuous_const)
        (Complex.continuous_re.mul continuous_const)
    have hKc : IsClosed K := by
      simp only [K, Set.ofPred_and]
      refine (isClosed_le continuous_const continuous_norm).inter
        ((isClosed_le continuous_norm continuous_const).inter
        ((isClosed_le continuous_const Complex.continuous_im).inter ?_))
      exact isClosed_le (Complex.continuous_im.mul continuous_const)
        (Complex.continuous_re.mul continuous_const)
    have hUK : U ⊆ K := fun ζ hζ ↦ ⟨hζ.1.le, hζ.2.1.le, hζ.2.2.1.le, hζ.2.2.2.le⟩
    have hclK : closure U ⊆ K := closure_minimal hUK hKc
    have hKS : K ⊆ S := fun ζ hζ ↦ ⟨hζ.1, hζ.2.2.1, hζ.2.2.2⟩
    have hUb : Bornology.IsBounded U :=
      (Metric.isBounded_ball (x := (0 : ℂ)) (r := R)).subset fun ζ hζ ↦ by
        simpa [Metric.mem_ball, dist_zero_right] using hζ.2.1
    have hdc : DiffContOnCl ℂ h U :=
      ⟨fun ζ hζ ↦ (hdh ζ (hKS (hUK hζ))).differentiableWithinAt,
        fun ζ hζ ↦ (hdh ζ (hKS (hclK hζ))).continuousAt.continuousWithinAt⟩
    have hfr : ∀ ζ ∈ frontier U, ‖h ζ‖ ≤ M + δ := by
      intro ζ hζ
      rw [hUo.frontier_eq] at hζ
      obtain ⟨hc, hnU⟩ := hζ
      have hK := hclK hc
      have hS := hKS hK
      obtain ⟨k1, k2, k3, k4⟩ := hK
      by_cases hn : ‖ζ‖ = R
      · exact hRbig ζ hS hn
      have hbd' : ‖ζ‖ = R₀ ∨ ζ.im = 0 ∨ ζ.im * a = ζ.re * b := by
        by_contra hc'
        push Not at hc'
        exact hnU ⟨lt_of_le_of_ne k1 (Ne.symm hc'.1), lt_of_le_of_ne k2 hn,
          lt_of_le_of_ne k3 (Ne.symm hc'.2.1), lt_of_le_of_ne k4 hc'.2.2⟩
      calc ‖h ζ‖ = ‖g ζ‖ * ‖e ζ‖ := norm_mul _ _
        _ ≤ M * 1 := by
          refine mul_le_mul (hbd ζ hS hbd') ((hdec ζ hS).trans ?_) (norm_nonneg _) hM
          rw [Real.exp_le_one_iff]; have := mul_pos hδ ha; nlinarith [sq_nonneg ‖ζ‖]
        _ ≤ M + δ := by linarith
    have hζU : ζ₀ ∈ U := ⟨h1', hRz, h2', h3'⟩
    have hmain := Complex.norm_le_of_forall_mem_frontier_norm_le hUb hdc hfr (subset_closure hζU)
    have he0 : Real.exp (-(δ * ‖ζ₀ ^ 2 * (a - b * I)‖)) ≤ ‖e ζ₀‖ := by
      simp only [e, Complex.norm_exp]
      apply Real.exp_le_exp.2
      have := Complex.abs_re_le_norm (ζ₀ ^ 2 * (a - b * I))
      have hre : (-((δ : ℂ) * (ζ₀ ^ 2 * ((a : ℂ) - (b : ℂ) * I)))).re =
          -(δ * (ζ₀ ^ 2 * (a - b * I)).re) := by
        simp only [Complex.neg_re, Complex.re_ofReal_mul]
      rw [hre]
      have h' := mul_le_mul_of_nonneg_left ((le_abs_self _).trans this) hδ.le
      linarith
    have hpos := Real.exp_pos (-(δ * ‖ζ₀ ^ 2 * (a - b * I)‖))
    have h4 : ‖g ζ₀‖ * Real.exp (-(δ * ‖ζ₀ ^ 2 * (a - b * I)‖)) ≤ M + δ :=
      (mul_le_mul_of_nonneg_left he0 (norm_nonneg _)).trans (by simpa [h, norm_mul] using hmain)
    have h5 : Real.exp (-(δ * ‖ζ₀ ^ 2 * (a - b * I)‖)) * Real.exp (δ * ‖ζ₀ ^ 2 * (a - b * I)‖)
        = 1 := by rw [← Real.exp_add]; simp
    calc ‖g ζ₀‖ = ‖g ζ₀‖ * Real.exp (-(δ * ‖ζ₀ ^ 2 * (a - b * I)‖)) *
          Real.exp (δ * ‖ζ₀ ^ 2 * (a - b * I)‖) := by rw [mul_assoc, h5, mul_one]
      _ ≤ (M + δ) * Real.exp (δ * ‖ζ₀ ^ 2 * (a - b * I)‖) := by gcongr
  have ht : Tendsto (fun δ : ℝ ↦ (M + δ) * Real.exp (δ * ‖ζ₀ ^ 2 * (a - b * I)‖))
      (𝓝[>] 0) (𝓝 M) := by
    have hc : Continuous (fun δ : ℝ ↦ (M + δ) * Real.exp (δ * ‖ζ₀ ^ 2 * (a - b * I)‖)) := by
      fun_prop
    simpa using (hc.tendsto 0).mono_left nhdsWithin_le_nhds
  exact ge_of_tendsto ht (eventually_nhdsWithin_of_forall fun δ hδ ↦ key δ hδ)

/-- `y^B ≤ M·e^{ηy}` for `y ≥ 1`, for every real `B` and `η > 0`. -/
lemma rpow_le_mul_exp_eta (B : ℝ) {η : ℝ} (hη : 0 < η) :
    ∃ M : ℝ, 0 < M ∧ ∀ y : ℝ, 1 ≤ y → y ^ B ≤ M * Real.exp (η * y) := by
  set n := ⌈|B|⌉₊
  refine ⟨n.factorial / η ^ n, by positivity, fun y hy ↦ ?_⟩
  have h1 : y ^ B ≤ y ^ (n : ℝ) :=
    Real.rpow_le_rpow_of_exponent_le hy ((le_abs_self B).trans (Nat.le_ceil _))
  have h2 := Real.pow_div_factorial_le_exp (η * y) (by positivity) n
  rw [Real.rpow_natCast] at h1
  refine h1.trans ?_
  rw [mul_pow, div_le_iff₀ (by positivity)] at h2
  rw [div_mul_eq_mul_div, le_div_iff₀ (by positivity)]
  nlinarith [h2]

end QSeries.Analytic
