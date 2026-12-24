module

public import QSeries.Modular.RogersRamanujanVector
public import QSeries.Modular.ProjLevelOne
public import QSeries.Modular.Weber
public import QSeries.Analytic.QPochhammerLower
public import QSeries.Analytic.QPochhammerHolo
public import QSeries.Analytic.QPochhammerJointHolo
public import QSeries.Analytic.EulerExpansion
public import Mathlib.Analysis.Complex.RemovableSingularity
public import Mathlib.Analysis.Complex.LocallyUniformLimit
import Mathlib.Tactic

/-!
# The Wronskian of the Rogers–Ramanujan functions

For `g = rrG = q^{−1/60}G(q)`, `h = rrH = q^{11/60}H(q)` and `D = (2πi)⁻¹·d/dx`:
`g·Dh − h·Dg = η⁴/5` (`rr_wronskian`, in the form `g·h′ − h·g′ = (2πi/5)·η⁴`).

* `rrSer a q = Σ_j q^{j²+aj}/(q; q)_j` is holomorphic on the unit disc with value `1` at `0`
  (`differentiableOn_rrSer`, `rrSer_zero`); `G = rrSer 0`, `H = rrSer 1`.
* The difference `F = g·h′ − h·g′ − (2πi/5)η⁴` is `2πi·q^{1/6}·K(q)` with `K` holomorphic on the
  disc and `K(0) = 0`, so `F = O(e^{−2π(7/6)·Im x})`; by the laws of `g`, `h`, `η` under `S`
  and `T` it is projectively invariant of weight `2`; the valence bound of level one
  (`eq_zero_of_projInv_levelOne`, `2 < 12·7/6`) gives `F = 0`.
* `wronskian_neg_inv`: the Wronskian law `W(−1/x) = (ad − bc)·x²·W(x)` for a pair with
  `(f, g)(−1/x) = [a, b; c, d]·(f, g)(x)`.
-/

@[expose] public section

open Complex Finset Filter Metric Asymptotics
open scoped Real QTheory Topology MatrixGroups ModularForm Manifold

noncomputable section

namespace QSeries.Modular

/-! ### The Rogers–Ramanujan series as holomorphic functions of `q` -/

/-- `Σ_j q^{j²+aj}/(q; q)_j` (`a = 0`: `G(q)`, `a = 1`: `H(q)`). -/
def rrSer (a : ℕ) (q : ℂ) : ℂ := ∑' j : ℕ, q ^ (j ^ 2 + a * j) / (q; q)_j

lemma qPochhammerInf_real_pos {R : ℝ} (hR0 : 0 ≤ R) (hR : R < 1) : 0 < qPochhammerInf R R := by
  have hn : ‖R‖ < 1 := by rwa [Real.norm_of_nonneg hR0]
  refine lt_of_le_of_ne (QSeries.Analytic.qPochhammerInf_real_mem hR0 hR.le hR0 hR).1
    (Ne.symm ?_)
  refine QSeries.Analytic.qPochhammerInf_ne_zero (R : ℝ) hn fun i h ↦ ?_
  have : R * R ^ i ≤ R := mul_le_of_le_one_right hR0 (pow_le_one₀ hR0 hR.le)
  linarith

lemma qPochhammer_real_anti {ρ R : ℝ} (hρ : 0 ≤ ρ) (hρR : ρ ≤ R) (hR : R ≤ 1) (j : ℕ) :
    qPochhammer R R j ≤ qPochhammer ρ ρ j := by
  rw [qPochhammer, qPochhammer]
  refine prod_le_prod₀ (fun i _ ↦ ?_) fun i _ ↦ ?_
  · have : R * R ^ i ≤ 1 := mul_le_one₀ hR (pow_nonneg (hρ.trans hρR) _) (pow_le_one₀
      (hρ.trans hρR) hR)
    linarith
  · have : ρ * ρ ^ i ≤ R * R ^ i := mul_le_mul hρR (pow_le_pow_left₀ hρ hρR i)
      (pow_nonneg hρ _) (hρ.trans hρR)
    linarith

lemma norm_rrSer_term_le (a : ℕ) {R : ℝ} (hR0 : 0 ≤ R) (hR : R < 1) {q : ℂ} (hq : ‖q‖ ≤ R)
    (j : ℕ) : ‖q ^ (j ^ 2 + a * j) / (q; q)_j‖ ≤ R ^ j / qPochhammerInf R R := by
  have hq1 : ‖q‖ < 1 := hq.trans_lt hR
  have hP := qPochhammerInf_real_pos hR0 hR
  have h1 : qPochhammerInf R R ≤ ‖(q; q)_j‖ :=
    (QSeries.Analytic.qPochhammerInf_le_qPochhammer_real hR0 hR j).trans
      ((qPochhammer_real_anti (norm_nonneg q) hq hR.le j).trans
        (QSeries.Analytic.norm_qPochhammer_ge_of_norm_le hq1 le_rfl j))
  rw [norm_div, norm_pow]
  refine div_le_div₀ (by positivity) ?_ hP h1
  calc ‖q‖ ^ (j ^ 2 + a * j) ≤ R ^ (j ^ 2 + a * j) := pow_le_pow_left₀ (norm_nonneg q) hq _
    _ ≤ R ^ j := pow_le_pow_of_le_one hR0 hR.le (by nlinarith)

lemma rrSer_poch_ne_zero {q : ℂ} (hq : ‖q‖ < 1) (j : ℕ) : (q; q)_j ≠ 0 := by
  have h := QSeries.Analytic.norm_qPochhammer_ge_of_norm_le hq le_rfl j
  have h2 := (QSeries.Analytic.qPochhammerInf_le_qPochhammer_real (norm_nonneg q) hq j)
  have h3 := qPochhammerInf_real_pos (norm_nonneg q) hq
  intro h0; rw [h0, norm_zero] at h; linarith

theorem differentiableOn_rrSer (a : ℕ) : DifferentiableOn ℂ (rrSer a) (ball 0 1) := by
  intro z hz
  rw [mem_ball_zero_iff] at hz
  set R := (‖z‖ + 1) / 2
  have hR0 : 0 ≤ R := by positivity
  have hR : R < 1 := by simp only [R]; linarith
  have hzR : ‖z‖ < R := by simp only [R]; linarith
  have hd : DifferentiableOn ℂ (rrSer a) (ball 0 R) := by
    refine differentiableOn_tsum_of_summable_norm
      ((summable_geometric_of_lt_one hR0 hR).div_const (qPochhammerInf R R))
      (fun j ↦ ?_) isOpen_ball fun j w hw ↦ norm_rrSer_term_le a hR0 hR
        (mem_ball_zero_iff.1 hw).le j
    intro w hw
    have hw1 : ‖w‖ < 1 := (mem_ball_zero_iff.1 hw).trans hR
    refine DifferentiableAt.differentiableWithinAt ?_
    refine (differentiableAt_id.pow _).div ?_ (rrSer_poch_ne_zero hw1 j)
    unfold qPochhammer; fun_prop
  exact (hd z (mem_ball_zero_iff.2 hzR)).mono_of_mem_nhdsWithin
    (nhdsWithin_le_nhds (isOpen_ball.mem_nhds (mem_ball_zero_iff.2 hzR)))

lemma rrSer_zero (a : ℕ) : rrSer a 0 = 1 := by
  rw [rrSer, tsum_eq_single 0 fun j hj ↦ ?_]
  · simp [qPochhammer]
  · have : j ^ 2 + a * j ≠ 0 := by positivity
    simp [zero_pow this]

lemma rrG_eq_rrSer (x : ℂ) : rrG x = cexp (-(2 * π * I * x / 60)) * rrSer 0 (qOf x) := by
  simp [rrG, rrSer]

lemma rrH_eq_rrSer (x : ℂ) : rrH x = cexp (2 * π * I * (11 * x) / 60) * rrSer 1 (qOf x) := by
  simp [rrH, rrSer]

lemma hasDerivAt_qOf (x : ℂ) : HasDerivAt qOf (2 * π * I * qOf x) x := by
  have h := ((hasDerivAt_id x).const_mul (2 * π * I)).cexp
  have e : qOf = fun y ↦ cexp (2 * π * I * y) := funext fun y ↦ rfl
  simp only [id_eq, mul_one] at h
  rw [e]; convert h using 1; ring

lemma differentiableAt_rrSer_qOf (a : ℕ) {x : ℂ} (hx : 0 < x.im) :
    DifferentiableAt ℂ (rrSer a) (qOf x) :=
  (differentiableOn_rrSer a).differentiableAt
    (isOpen_ball.mem_nhds (mem_ball_zero_iff.2 (norm_qOf_lt_one hx)))

/-- `g′ = q^{−1/60}·2πi·(−G/60 + qG′(q))`. -/
lemma hasDerivAt_rrG {x : ℂ} (hx : 0 < x.im) :
    HasDerivAt rrG (cexp (-(2 * π * I * x / 60)) * (2 * π * I) *
      (-(1 / 60) * rrSer 0 (qOf x) + qOf x * deriv (rrSer 0) (qOf x))) x := by
  have h1 : HasDerivAt (fun x : ℂ ↦ cexp (-(2 * π * I * x / 60)))
      (cexp (-(2 * π * I * x / 60)) * (-(2 * π * I / 60))) x := by
    have := ((hasDerivAt_id x).const_mul (-(2 * π * I / 60))).cexp
    convert this using 1
    · funext y; simp only [id]; ring_nf
    · simp only [id, mul_one]; ring_nf
  have h2 : HasDerivAt (fun y ↦ rrSer 0 (qOf y))
      (deriv (rrSer 0) (qOf x) * (2 * π * I * qOf x)) x :=
    (differentiableAt_rrSer_qOf 0 hx).hasDerivAt.comp x (hasDerivAt_qOf x)
  have := h1.mul h2
  rw [show rrG = fun x ↦ cexp (-(2 * π * I * x / 60)) * rrSer 0 (qOf x) from
    funext rrG_eq_rrSer]
  convert this using 1; ring

/-- `h′ = q^{11/60}·2πi·(11H/60 + qH′(q))`. -/
lemma hasDerivAt_rrH {x : ℂ} (hx : 0 < x.im) :
    HasDerivAt rrH (cexp (2 * π * I * (11 * x) / 60) * (2 * π * I) *
      (11 / 60 * rrSer 1 (qOf x) + qOf x * deriv (rrSer 1) (qOf x))) x := by
  have h1 : HasDerivAt (fun x : ℂ ↦ cexp (2 * π * I * (11 * x) / 60))
      (cexp (2 * π * I * (11 * x) / 60) * (2 * π * I * 11 / 60)) x := by
    have := ((hasDerivAt_id x).const_mul (2 * π * I * 11 / 60)).cexp
    convert this using 1
    · funext y; simp only [id]; ring_nf
    · simp only [id, mul_one]; ring_nf
  have h2 : HasDerivAt (fun y ↦ rrSer 1 (qOf y))
      (deriv (rrSer 1) (qOf x) * (2 * π * I * qOf x)) x :=
    (differentiableAt_rrSer_qOf 1 hx).hasDerivAt.comp x (hasDerivAt_qOf x)
  have := h1.mul h2
  rw [show rrH = fun x ↦ cexp (2 * π * I * (11 * x) / 60) * rrSer 1 (qOf x) from
    funext rrH_eq_rrSer]
  convert this using 1; ring

lemma differentiableOn_rrG : DifferentiableOn ℂ rrG {x : ℂ | 0 < x.im} := fun _ hx ↦
  (hasDerivAt_rrG hx).differentiableAt.differentiableWithinAt

lemma differentiableOn_rrH : DifferentiableOn ℂ rrH {x : ℂ | 0 < x.im} := fun _ hx ↦
  (hasDerivAt_rrH hx).differentiableAt.differentiableWithinAt

/-! ### The Wronskian law under `x ↦ −1/x` -/

lemma upper_isOpen : IsOpen {z : ℂ | 0 < z.im} := isOpen_lt continuous_const Complex.continuous_im

lemma hasDerivAt_neg_one_div {z : ℂ} (hz : z ≠ 0) :
    HasDerivAt (fun w : ℂ ↦ -1 / w) ((z ^ 2)⁻¹) z := by
  have := (hasDerivAt_inv hz).neg
  convert this using 1
  · funext w; simp [neg_div]
  · ring

/-- Differentiating a law `F(−1/x) = α·f(x) + β·g(x)`: `F′(−1/x) = x²·(α·f′(x) + β·g′(x))`. -/
theorem deriv_neg_inv_of_law {f g F : ℂ → ℂ} (hf : DifferentiableOn ℂ f {z : ℂ | 0 < z.im})
    (hg : DifferentiableOn ℂ g {z : ℂ | 0 < z.im}) (hF : DifferentiableOn ℂ F {z : ℂ | 0 < z.im})
    {α β : ℂ} (hFS : ∀ x : ℂ, 0 < x.im → F (-1 / x) = α * f x + β * g x) {x : ℂ}
    (hx : 0 < x.im) : deriv F (-1 / x) = x ^ 2 * (α * deriv f x + β * deriv g x) := by
  have hx0 : x ≠ 0 := fun h ↦ by rw [h, zero_im] at hx; exact lt_irrefl _ hx
  have hw : 0 < (-1 / x).im := im_neg_one_div_pos hx
  have hφ := hasDerivAt_neg_one_div hx0
  have h1 : HasDerivAt (fun w ↦ F (-1 / w)) (deriv F (-1 / x) * (x ^ 2)⁻¹) x :=
    (hF.differentiableAt (upper_isOpen.mem_nhds hw)).hasDerivAt.comp x hφ
  have hfx := (hf.differentiableAt (upper_isOpen.mem_nhds hx)).hasDerivAt
  have hgx := (hg.differentiableAt (upper_isOpen.mem_nhds hx)).hasDerivAt
  have h2 : HasDerivAt (fun w ↦ α * f w + β * g w) (α * deriv f x + β * deriv g x) x :=
    (hfx.const_mul α).add (hgx.const_mul β)
  have hev : (fun w ↦ F (-1 / w)) =ᶠ[𝓝 x] fun w ↦ α * f w + β * g w := by
    filter_upwards [upper_isOpen.mem_nhds hx] with w hw' using hFS w hw'
  have := h1.unique (h2.congr_of_eventuallyEq hev)
  field_simp at this ⊢
  linear_combination this

/-- **The Wronskian law**: if `f(−1/x) = a·f(x) + b·g(x)` and `g(−1/x) = c·f(x) + d·g(x)` on the
upper half-plane, then `W(−1/x) = (ad − bc)·x²·W(x)` for `W = f·g′ − g·f′`. -/
theorem wronskian_neg_inv {f g : ℂ → ℂ} (hf : DifferentiableOn ℂ f {z : ℂ | 0 < z.im})
    (hg : DifferentiableOn ℂ g {z : ℂ | 0 < z.im}) {a b c d : ℂ}
    (hfS : ∀ x : ℂ, 0 < x.im → f (-1 / x) = a * f x + b * g x)
    (hgS : ∀ x : ℂ, 0 < x.im → g (-1 / x) = c * f x + d * g x) {x : ℂ} (hx : 0 < x.im) :
    f (-1 / x) * deriv g (-1 / x) - g (-1 / x) * deriv f (-1 / x) =
      (a * d - b * c) * x ^ 2 * (f x * deriv g x - g x * deriv f x) := by
  rw [deriv_neg_inv_of_law hf hg hf hfS hx, deriv_neg_inv_of_law hf hg hg hgS hx, hfS x hx,
    hgS x hx]
  ring

/-! ### The Wronskian of `g`, `h` -/

/-- `W = g·h′ − h·g′`. -/
def rrWr (x : ℂ) : ℂ := rrG x * deriv rrH x - rrH x * deriv rrG x

lemma rrWr_neg_inv {x : ℂ} (hx : 0 < x.im) : rrWr (-1 / x) = -(x ^ 2) * rrWr x := by
  have := wronskian_neg_inv differentiableOn_rrG differentiableOn_rrH (c := rrCosB)
    (d := -rrCosA) (fun x hx ↦ rrG_S_cos hx) (fun x hx ↦ (rrH_S_cos hx).trans (by ring)) hx
  rw [rrWr, rrWr, this]
  have h := rrCos_sq_complex
  linear_combination (-(x ^ 2) * (rrG x * deriv rrH x - rrH x * deriv rrG x)) * h

lemma rrWr_add_one {x : ℂ} (hx : 0 < x.im) : rrWr (x + 1) = cexp (π * I / 3) * rrWr x := by
  have hd : ∀ {F : ℂ → ℂ} {c : ℂ}, (∀ x, F (x + 1) = c * F x) →
      deriv F (x + 1) = c * deriv F x := by
    intro F c hF
    rw [← deriv_comp_add_const, show (fun y ↦ F (y + 1)) = fun y ↦ c * F y from funext hF,
      deriv_const_mul_field']
  rw [rrWr, rrWr, hd rrG_add_one, hd rrH_add_one, rrG_add_one, rrH_add_one]
  have e : cexp (-(2 * π * I / 60)) * cexp (2 * π * I * 11 / 60) = cexp (π * I / 3) := by
    rw [← Complex.exp_add]; congr 1; ring
  linear_combination (rrG x * deriv rrH x - rrH x * deriv rrG x) * e

/-- `W = 2πi·q^{1/6}·(GH/5 + q(GH′ − HG′))`. -/
lemma rrWr_eq {x : ℂ} (hx : 0 < x.im) : rrWr x = 2 * π * I * cexp (2 * π * I * x / 6) *
    (1 / 5 * (rrSer 0 (qOf x) * rrSer 1 (qOf x)) + qOf x * (rrSer 0 (qOf x) *
      deriv (rrSer 1) (qOf x) - rrSer 1 (qOf x) * deriv (rrSer 0) (qOf x))) := by
  rw [rrWr, (hasDerivAt_rrG hx).deriv, (hasDerivAt_rrH hx).deriv, rrG_eq_rrSer, rrH_eq_rrSer]
  have e : cexp (-(2 * π * I * x / 60)) * cexp (2 * π * I * (11 * x) / 60) =
      cexp (2 * π * I * x / 6) := by rw [← Complex.exp_add]; congr 1; ring
  linear_combination (2 * π * I * (1 / 5 * (rrSer 0 (qOf x) * rrSer 1 (qOf x)) + qOf x *
    (rrSer 0 (qOf x) * deriv (rrSer 1) (qOf x) - rrSer 1 (qOf x) * deriv (rrSer 0) (qOf x)))) * e

/-- `K(q) = (GH − P⁴)/5 + q(GH′ − HG′)` with `P = (q; q)_∞`. -/
def rrK (q : ℂ) : ℂ := 1 / 5 * (rrSer 0 q * rrSer 1 q - qPochhammerInf q q ^ 4) +
  q * (rrSer 0 q * deriv (rrSer 1) q - rrSer 1 q * deriv (rrSer 0) q)

lemma differentiableOn_qPochhammerInf_self :
    DifferentiableOn ℂ (fun q : ℂ ↦ qPochhammerInf q q) (ball 0 1) := fun q hq ↦
  ((QSeries.Analytic.differentiableAt_qPochhammerInf_prod (mem_ball_zero_iff.1 hq)).comp
    (f := fun q : ℂ ↦ (q, q)) q (differentiableAt_id.prodMk differentiableAt_id))
    |>.differentiableWithinAt

lemma differentiableOn_rrK : DifferentiableOn ℂ rrK (ball 0 1) := by
  have hG := differentiableOn_rrSer 0
  have hH := differentiableOn_rrSer 1
  have hG' := hG.deriv isOpen_ball
  have hH' := hH.deriv isOpen_ball
  have hP := differentiableOn_qPochhammerInf_self
  unfold rrK
  exact ((hG.mul hH).sub (hP.pow 4)).const_mul _ |>.add
    (differentiableOn_id.mul ((hG.mul hH').sub (hH.mul hG')))

lemma qPochhammerInf_zero_zero : qPochhammerInf (0 : ℂ) 0 = 1 := by
  have h := QSeries.Analytic.qPochhammerInf_eq_qPochhammer_mul (0 : ℂ) (q := (0 : ℂ))
    (by simp) 0
  simp [qPochhammerInf]

lemma rrK_zero : rrK 0 = 0 := by
  simp [rrK, rrSer_zero, qPochhammerInf_zero_zero]

/-- `|K(q)| ≤ C|q|` for `|q| ≤ 1/2`. -/
lemma rrK_bound : ∃ C : ℝ, 0 ≤ C ∧ ∀ q : ℂ, ‖q‖ ≤ 1 / 2 → ‖rrK q‖ ≤ C * ‖q‖ := by
  have hd : DifferentiableOn ℂ (dslope rrK 0) (ball 0 1) :=
    (differentiableOn_dslope (isOpen_ball.mem_nhds (mem_ball_self one_pos))).2 differentiableOn_rrK
  have hsub : closedBall (0 : ℂ) (1 / 2) ⊆ ball 0 1 := closedBall_subset_ball (by norm_num)
  obtain ⟨C, hC⟩ := (isCompact_closedBall (0 : ℂ) (1 / 2)).exists_bound_of_continuousOn
    (hd.continuousOn.mono hsub)
  refine ⟨max C 0, le_max_right _ _, fun q hq ↦ ?_⟩
  have e := sub_smul_dslope rrK 0 q
  rw [rrK_zero, sub_zero, sub_zero, smul_eq_mul] at e
  rw [← e, norm_mul, mul_comm]
  exact mul_le_mul_of_nonneg_right ((hC q (mem_closedBall_zero_iff.2 hq)).trans
    (le_max_left _ _)) (norm_nonneg _)

/-- `F = W − (2πi/5)η⁴ = 2πi·q^{1/6}·K(q)`. -/
lemma rrWr_sub_eta {x : ℂ} (hx : 0 < x.im) :
    rrWr x - 2 * π * I / 5 * ModularForm.eta x ^ 4 =
      2 * π * I * cexp (2 * π * I * x / 6) * rrK (qOf x) := by
  rw [rrWr_eq hx, eta_eq_qPochhammerInf hx, rrK, mul_pow]
  have e : cexp (2 * π * I * x / 24) ^ 4 = cexp (2 * π * I * x / 6) := by
    rw [← Complex.exp_nat_mul]; congr 1; push_cast; ring
  rw [e]; ring

/-- **The Wronskian of the Rogers–Ramanujan functions**: `g·Dh − h·Dg = η⁴/5`, i.e.
`g·h′ − h·g′ = (2πi/5)·η⁴` on the upper half-plane. -/
theorem rr_wronskian {x : ℂ} (hx : 0 < x.im) :
    rrG x * deriv rrH x - rrH x * deriv rrG x = 2 * π * I / 5 * ModularForm.eta x ^ 4 := by
  set F : ℂ → ℂ := fun x ↦ rrWr x - 2 * π * I / 5 * ModularForm.eta x ^ 4 with hFdef
  have hη : ∀ x : ℂ, 0 < x.im → DifferentiableAt ℂ ModularForm.eta x := fun x hx ↦
    ModularForm.differentiableAt_eta_of_mem_upperHalfPlaneSet hx
  have hFd : DifferentiableOn ℂ F {z : ℂ | 0 < z.im} := by
    intro z hz
    have hz' : 0 < z.im := hz
    have e : F =ᶠ[𝓝 z] fun x ↦ 2 * π * I * cexp (2 * π * I * x / 6) * rrK (qOf x) := by
      filter_upwards [upper_isOpen.mem_nhds hz'] with w hw using rrWr_sub_eta hw
    refine (DifferentiableAt.congr_of_eventuallyEq ?_ e).differentiableWithinAt
    refine (by fun_prop : DifferentiableAt ℂ (fun x : ℂ ↦ 2 * π * I *
      cexp (2 * π * I * x / 6)) z).mul ?_
    exact (differentiableOn_rrK.differentiableAt (isOpen_ball.mem_nhds
      (mem_ball_zero_iff.2 (norm_qOf_lt_one hz')))).comp z (hasDerivAt_qOf z).differentiableAt
  have hFS : ∀ x : ℂ, 0 < x.im → F (-1 / x) = -(x ^ 2) * F x := by
    intro x hx
    simp only [hFdef]
    rw [rrWr_neg_inv hx, eta_neg_inv hx, mul_pow]
    have : ((-I * x) ^ (1 / 2 : ℂ)) ^ 4 = -(x ^ 2) := by
      rw [show (4 : ℕ) = 2 * 2 by rfl, pow_mul, one_div, Complex.cpow_ofNat_inv_pow]
      ring_nf; rw [I_sq]; ring
    rw [this]; ring
  have hFT : ∀ x : ℂ, 0 < x.im → F (x + 1) = cexp (π * I / 3) * F x := by
    intro x hx
    simp only [hFdef]
    rw [rrWr_add_one hx, eta_add_one hx, mul_pow]
    have : cexp (π * I / 12) ^ 4 = cexp (π * I / 3) := by
      rw [← Complex.exp_nat_mul]; congr 1; push_cast; ring
    rw [this]; ring
  set Fh : UpperHalfPlane → ℂ := fun τ ↦ F τ with hFh
  have hT : ∃ e : ℂ, Fh ∣[((2 : ℕ) : ℤ)] ModularGroup.T = e • Fh := by
    refine ⟨cexp (π * I / 3), funext fun τ ↦ ?_⟩
    rw [ModularForm.SL_slash_apply]
    have hden : UpperHalfPlane.denom ModularGroup.T τ = 1 := by
      simp [UpperHalfPlane.denom, ModularGroup.T]
    rw [hden, one_zpow, mul_one]
    simp only [hFh, Pi.smul_apply, smul_eq_mul]
    rw [UpperHalfPlane.modular_T_smul, UpperHalfPlane.coe_vadd]
    push_cast
    rw [add_comm, hFT _ τ.im_pos]
  have hS : ∃ e : ℂ, Fh ∣[((2 : ℕ) : ℤ)] ModularGroup.S = e • Fh := by
    refine ⟨-1, funext fun τ ↦ ?_⟩
    rw [ModularForm.SL_slash_apply, ModularGroup.denom_S]
    simp only [hFh, Pi.smul_apply, smul_eq_mul]
    have hc : ((ModularGroup.S • τ : UpperHalfPlane) : ℂ) = -1 / (τ : ℂ) := by
      rw [UpperHalfPlane.modular_S_smul]; simp [neg_div, inv_neg]
    rw [hc, hFS _ τ.im_pos]
    have ht0 : (τ : ℂ) ≠ 0 := τ.ne_zero
    push_cast
    rw [zpow_neg, zpow_two]
    field_simp
  have hhol : MDiff Fh := by
    rw [UpperHalfPlane.mdifferentiable_iff]
    refine hFd.congr fun z hz ↦ ?_
    simp [hFh, Function.comp, UpperHalfPlane.ofComplex_apply_of_im_pos hz]
  obtain ⟨C, hC0, hC⟩ := rrK_bound
  have hdec : Fh =O[UpperHalfPlane.atImInfty] fun τ ↦ Real.exp (-(2 * π * τ.im * (7 / 6))) := by
    refine IsBigO.of_bound (2 * π * C) ?_
    filter_upwards [preimage_mem_comap (Ici_mem_atTop (1 : ℝ))] with τ hτ
    have hτ1 : 1 ≤ (τ : ℂ).im := hτ
    have hq : ‖qOf τ‖ ≤ 1 / 2 := by
      rw [norm_qOf]
      have : Real.exp (-2 * π * (τ : ℂ).im) ≤ Real.exp (-1) :=
        Real.exp_le_exp.2 (by nlinarith [Real.two_le_pi])
      have h2 : Real.exp (-1) ≤ 1 / 2 := by
        rw [Real.exp_neg, inv_le_comm₀ (Real.exp_pos 1) (by norm_num)]
        have := Real.add_one_le_exp (1 : ℝ); linarith
      linarith
    change ‖rrWr τ - 2 * π * I / 5 * ModularForm.eta τ ^ 4‖ ≤ _
    rw [rrWr_sub_eta τ.im_pos, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _), norm_mul,
      norm_mul]
    have h1 : ‖2 * π * I‖ = 2 * π := by
      rw [norm_mul, norm_mul, Complex.norm_I]; simp [abs_of_pos Real.pi_pos]
    have h2 : ‖cexp (2 * π * I * (τ : ℂ) / 6)‖ = Real.exp (-(2 * π * (τ : ℂ).im / 6)) := by
      rw [Complex.norm_exp]; congr 1; simp [mul_re, mul_im]; ring
    rw [h1, h2]
    calc 2 * π * Real.exp (-(2 * π * (τ : ℂ).im / 6)) * ‖rrK (qOf τ)‖ ≤
        2 * π * Real.exp (-(2 * π * (τ : ℂ).im / 6)) * (C * Real.exp (-2 * π * (τ : ℂ).im)) := by
          gcongr
          rw [← norm_qOf]; exact hC _ hq
      _ = 2 * π * C * Real.exp (-(2 * π * (τ : ℂ).im * (7 / 6))) := by
          rw [mul_comm C, ← mul_assoc, mul_assoc (2 * π) _ (Real.exp _), ← Real.exp_add]
          rw [show -(2 * π * (τ : ℂ).im * (7 / 6)) = -(2 * π * (τ : ℂ).im / 6) +
            -2 * π * (τ : ℂ).im by ring]
          rw [Real.exp_add]; ring
      _ = _ := by simp
  have hF0 := eq_zero_of_projInv_levelOne hhol hS hT hdec (by norm_num)
  have := congrFun hF0 (⟨x, hx⟩ : UpperHalfPlane)
  simp only [hFh, hFdef, Pi.zero_apply] at this
  rw [← rrWr]; exact sub_eq_zero.1 this

end QSeries.Modular
