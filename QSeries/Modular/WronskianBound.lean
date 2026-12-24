module

public import QSeries.Modular.NormValence
public import QSeries.Analytic.WronskianDet
import Mathlib.Tactic

/-!
# The Wronskian bound for vector-valued forms of real weight

`wronskian_bound`: let `v = (v₁, …, v_d)` be holomorphic on `Im τ > 0` with linearly independent
components, `v_j(τ) = e^{2πiλ_jτ}·h_j(e^{2πiτ})` (`h_j` holomorphic on the unit disc, `λ_j` real)
and `v(−1/τ) = (−iτ)^k·ρ·v(τ)` for a real `k` and a constant matrix `ρ`. Then
`λ₁ + … + λ_d ≤ d(k + d − 1)/12`.

Proof: the law applied twice gives `ρ² = 1` (independence), so `|det ρ| = 1`. The Wronskian
`W = det(v_i^{(m)})` is `≢ 0` (`exists_wronskian_ne_zero`), has the shape
`e^{2πi(Σλ_j)τ}·H(q)` (`exists_iteratedDeriv_qshape`) and satisfies
`(1/τ²)^{d(d−1)/2}·W(−1/τ) = (−iτ)^{dk}·det ρ·W(τ)` (`wronskian_mul_comp`, `wronskian_linear`),
so `|W(−1/τ)| = |τ|^K·|W(τ)|` with `K = d(k + d − 1)`; the valence bound in real weight
(`le_of_norm_neg_inv`) gives `Σλ_j ≤ K/12`.
-/

@[expose] public section

open Complex Set Metric Filter Topology Finset QSeries.Analytic
open scoped Real

noncomputable section

namespace QSeries.Modular

/-- The determinant of a matrix of holomorphic functions is holomorphic. -/
lemma differentiableOn_det {d : ℕ} {M : Fin d → Fin d → ℂ → ℂ} {s : Set ℂ}
    (h : ∀ i j, DifferentiableOn ℂ (M i j) s) :
    DifferentiableOn ℂ (fun q ↦ (Matrix.of fun i j ↦ M i j q).det) s := by
  simp only [Matrix.det_apply, Matrix.of_apply]
  refine DifferentiableOn.fun_sum fun σ _ ↦ ?_
  simp only [Units.smul_def, zsmul_eq_mul]
  exact (DifferentiableOn.fun_finsetProd fun i _ ↦ h _ _).const_mul _

/-- Derivatives of `e^{2πiλτ}·h(q)` have the same shape. -/
lemma exists_iteratedDeriv_qshape {v h : ℂ → ℂ} {l : ℝ} (hh : DifferentiableOn ℂ h (ball 0 1))
    (hv : ∀ τ : ℂ, 0 < τ.im → v τ = cexp (2 * π * I * l * τ) * h (qOf τ)) (m : ℕ) :
    ∃ g : ℂ → ℂ, DifferentiableOn ℂ g (ball 0 1) ∧
      ∀ τ : ℂ, 0 < τ.im → iteratedDeriv m v τ = cexp (2 * π * I * l * τ) * g (qOf τ) := by
  induction m with
  | zero => exact ⟨h, hh, fun τ hτ ↦ by simpa using hv τ hτ⟩
  | succ m ih =>
    obtain ⟨g, hg, hgv⟩ := ih
    refine ⟨fun q ↦ 2 * π * I * (l * g q + q * deriv g q),
      ((hg.const_mul _).add (differentiableOn_id.mul (hg.deriv isOpen_ball))).const_mul _,
      fun τ hτ ↦ ?_⟩
    rw [iteratedDeriv_succ]
    have hev : iteratedDeriv m v =ᶠ[𝓝 τ] fun x ↦ cexp (2 * π * I * l * x) * g (qOf x) :=
      Filter.eventually_of_mem ((isOpen_lt continuous_const Complex.continuous_im).mem_nhds hτ)
        fun x hx ↦ hgv x hx
    rw [hev.deriv_eq]
    have he : HasDerivAt (fun x : ℂ ↦ cexp (2 * π * I * l * x))
        (cexp (2 * π * I * l * τ) * (2 * π * I * l * 1)) τ :=
      ((hasDerivAt_id τ).const_mul (2 * π * I * l)).cexp
    have hq : HasDerivAt qOf (qOf τ * (2 * π * I * 1)) τ :=
      ((hasDerivAt_id τ).const_mul (2 * π * I)).cexp
    have hqb : qOf τ ∈ ball (0 : ℂ) 1 := mem_ball_zero_iff.2 (norm_qOf_lt_one hτ)
    have hgq : HasDerivAt (fun x ↦ g (qOf x)) (deriv g (qOf τ) * (qOf τ * (2 * π * I * 1))) τ :=
      (hg.differentiableAt (isOpen_ball.mem_nhds hqb)).hasDerivAt.comp τ hq
    refine (he.mul hgq).deriv.trans ?_
    ring

private lemma wb_neg_inv_im {τ : ℂ} (hτ : 0 < τ.im) : 0 < (-1 / τ).im := by
  have h0 : τ ≠ 0 := fun h ↦ by simp [h] at hτ
  rw [neg_div, neg_im, div_im]; simp only [one_re, one_im, zero_mul, zero_div, one_mul]
  linarith [div_pos hτ (normSq_pos.2 h0)]

private lemma wb_ne_zero {τ : ℂ} (hτ : 0 < τ.im) : τ ≠ 0 := fun h ↦ by simp [h] at hτ

private lemma wb_slit {τ : ℂ} (hτ : 0 < τ.im) : -I * τ ∈ slitPlane := by
  left; simpa using hτ

/-- `(−i(−1/τ))^k·(−iτ)^k = 1` on `Im τ > 0`. -/
private lemma wb_cpow_mul {τ : ℂ} (hτ : 0 < τ.im) (k : ℂ) :
    (-I * (-1 / τ)) ^ k * (-I * τ) ^ k = 1 := by
  have h0 := wb_ne_zero hτ
  have hw : -I * (-1 / τ) = (-I * τ)⁻¹ := by
    field_simp
    exact I_sq
  have harg : (-I * τ).arg ≠ π := by
    have hre : 0 < (-I * τ).re := by simpa using hτ
    intro h
    have := Complex.arg_eq_pi_iff.1 h
    linarith [this.1]
  have hne : (-I * τ) ^ k ≠ 0 := by
    rw [Ne, cpow_eq_zero_iff]; intro h; exact mul_ne_zero (neg_ne_zero.2 I_ne_zero) h0 h.1
  rw [hw, inv_cpow _ _ harg, inv_mul_cancel₀ hne]

/-- **The Wronskian bound.** -/
theorem wronskian_bound {d : ℕ} {v : Fin d → ℂ → ℂ} {l : Fin d → ℝ} {k : ℝ}
    {ρ : Matrix (Fin d) (Fin d) ℂ}
    (hshape : ∀ i, ∃ h : ℂ → ℂ, DifferentiableOn ℂ h (ball 0 1) ∧
      ∀ τ : ℂ, 0 < τ.im → v i τ = cexp (2 * π * I * l i * τ) * h (qOf τ))
    (hind : ∀ c : Fin d → ℂ, (∀ τ : ℂ, 0 < τ.im → ∑ i, c i * v i τ = 0) → c = 0)
    (hlaw : ∀ τ : ℂ, 0 < τ.im → ∀ i,
      v i (-1 / τ) = (-I * τ) ^ (k : ℂ) * ∑ j, ρ i j * v j τ) :
    ∑ i, l i ≤ d * (k + d - 1) / 12 := by
  set U : Set ℂ := {z | 0 < z.im} with hU
  have hUo : IsOpen U := isOpen_lt continuous_const Complex.continuous_im
  choose h hh hv using hshape
  have hqball : ∀ τ ∈ U, qOf τ ∈ ball (0 : ℂ) 1 := fun τ hτ ↦
    mem_ball_zero_iff.2 (norm_qOf_lt_one hτ)
  have hqd : ∀ τ : ℂ, DifferentiableAt ℂ qOf τ := fun τ ↦
    (differentiableAt_id.const_mul (2 * π * I)).cexp
  have hvd : ∀ i, DifferentiableOn ℂ (v i) U := by
    intro i τ hτ
    have : DifferentiableAt ℂ (fun x ↦ cexp (2 * π * I * l i * x) * h i (qOf x)) τ :=
      (differentiableAt_id.const_mul _).cexp.mul
        (((hh i).differentiableAt (isOpen_ball.mem_nhds (hqball τ hτ))).comp τ (hqd τ))
    exact (this.congr_of_eventuallyEq (Filter.eventually_of_mem (hUo.mem_nhds hτ)
      fun x hx ↦ hv i x hx)).differentiableWithinAt
  -- `ρ² = 1`, so `|det ρ| = 1`
  have hρρ : ρ * ρ = 1 := by
    ext i j
    have hc := hind (fun l ↦ (ρ * ρ) i l - (1 : Matrix (Fin d) (Fin d) ℂ) i l) fun τ hτ ↦ by
      have hσ : (0 : ℝ) < (-1 / τ).im := wb_neg_inv_im hτ
      have h1 := hlaw (-1 / τ) hσ i
      rw [show -1 / (-1 / τ) = τ by field_simp [wb_ne_zero hτ]] at h1
      simp_rw [hlaw τ hτ, Finset.mul_sum] at h1
      have h2 : ∑ l, (ρ * ρ) i l * v l τ = v i τ := by
        rw [h1]
        simp only [Matrix.mul_apply, Finset.sum_mul]
        conv_rhs => rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun b _ ↦ ?_
        have := wb_cpow_mul hτ (k : ℂ)
        linear_combination (-(ρ i b * (ρ b a * v a τ))) * this
      simp only [sub_mul, Finset.sum_sub_distrib, h2, Matrix.one_apply, ite_mul, one_mul,
        zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ite_true, sub_self]
    have := congrFun hc j
    simpa [sub_eq_zero] using this
  have hdet : ‖ρ.det‖ = 1 := by
    have h1 : ρ.det * ρ.det = 1 := by rw [← Matrix.det_mul, hρρ, Matrix.det_one]
    have h2 : ‖ρ.det‖ * ‖ρ.det‖ = 1 := by rw [← norm_mul, h1, norm_one]
    nlinarith [norm_nonneg ρ.det]
  -- the shape of the Wronskian
  choose g hg hgv using fun i m ↦ exists_iteratedDeriv_qshape (hh i) (hv i) m
  set H : ℂ → ℂ := fun q ↦ (Matrix.of fun i m : Fin d ↦ g i m q).det with hHdef
  have hHd : DifferentiableOn ℂ H (ball 0 1) := differentiableOn_det fun i m ↦ hg i m
  have hWshape : ∀ τ : ℂ, 0 < τ.im →
      wronskian v τ = cexp (2 * π * I * ((∑ i, l i : ℝ) : ℂ) * τ) * H (qOf τ) := by
    intro τ hτ
    rw [wronskian]
    simp_rw [hgv _ _ τ hτ]
    have := Matrix.det_mul_column (fun i ↦ cexp (2 * π * I * l i * τ))
      (Matrix.of fun i (m : Fin d) ↦ g i m (qOf τ))
    simp only [Matrix.of_apply] at this
    rw [this, ← Complex.exp_sum]
    congr 2
    push_cast
    rw [Finset.mul_sum, Finset.sum_mul]
  -- the transformation of the Wronskian
  have hS : ∀ τ : ℂ, 0 < τ.im →
      ‖wronskian v (-1 / τ)‖ = ‖τ‖ ^ (d * (k + d - 1)) * ‖wronskian v τ‖ := by
    intro τ hτ
    have h0 := wb_ne_zero hτ
    set s : ℂ → ℂ := fun x ↦ -1 / x with hsdef
    have hsd : DifferentiableOn ℂ s U := fun x hx ↦
      ((differentiableAt_const _).div differentiableAt_id (wb_ne_zero hx)).differentiableWithinAt
    have hsU : MapsTo s U U := fun x hx ↦ wb_neg_inv_im hx
    have hsder : deriv s τ = 1 / τ ^ 2 := by
      have := (hasDerivAt_inv h0).neg
      have h' : HasDerivAt s (1 / τ ^ 2) τ := by
        convert this using 1
        · funext x; simp only [hsdef, Pi.neg_apply]; ring
        · ring
      exact h'.deriv
    set f : ℂ → ℂ := fun x ↦ (-I * x) ^ (k : ℂ) with hfdef
    have hfd : DifferentiableOn ℂ f U := fun x hx ↦
      ((differentiableAt_id.const_mul (-I)).cpow_const (wb_slit hx)).differentiableWithinAt
    set V : Fin d → ℂ → ℂ := fun i x ↦ ∑ j, ρ i j * v j x with hVdef
    have hVd : ∀ i, DifferentiableOn ℂ (V i) U := fun i ↦
      DifferentiableOn.fun_sum fun j _ ↦ (hvd j).const_mul _
    have e1 := wronskian_mul_comp (f := fun _ ↦ 1) (s := s) hUo hUo (differentiableOn_const 1)
      hsd hsU hvd hτ
    have e2 : wronskian (fun i x ↦ (fun _ ↦ (1 : ℂ)) x * v i (s x)) τ =
        wronskian (fun i x ↦ f x * V i (id x)) τ :=
      wronskian_congr fun i ↦ Filter.eventually_of_mem (hUo.mem_nhds hτ) fun x hx ↦ by
        simp only [hsdef, hfdef, hVdef, id, one_mul]; exact hlaw x hx i
    have e3 := wronskian_mul_comp (s := id) hUo hUo hfd differentiableOn_id (mapsTo_id U) hVd hτ
    have e4 := wronskian_linear hUo hvd ρ hτ
    rw [e2, e3, deriv_id, one_pow, mul_one, id, e4, hsder, one_pow, one_mul] at e1
    have hn := congrArg norm e1
    simp only [norm_mul, norm_pow, hdet] at hn
    have hf : ‖f τ‖ = ‖τ‖ ^ k := by
      simp only [hfdef]; rw [norm_cpow_real, norm_mul, norm_neg, norm_I, one_mul]
    rw [hf, norm_div, norm_one, norm_pow] at hn
    have hτpos : 0 < ‖τ‖ := norm_pos_iff.2 h0
    have hpow : ‖τ‖ ^ ((d : ℝ) * (k + d - 1)) =
        (‖τ‖ ^ k) ^ d * (‖τ‖ ^ 2) ^ (d * (d - 1) / 2) := by
      rw [← pow_mul, ← Real.rpow_natCast, ← Real.rpow_natCast, ← Real.rpow_mul hτpos.le,
        ← Real.rpow_add hτpos]
      congr 1
      have hev : 2 * (d * (d - 1) / 2) = d * (d - 1) :=
        Nat.mul_div_cancel' (Nat.even_mul_pred_self d).two_dvd
      rw [hev]
      rcases Nat.eq_zero_or_pos d with hd | hd
      · subst hd; simp
      · rw [Nat.cast_mul, Nat.cast_sub hd]; push_cast; ring
    rw [hpow]
    have hq : 0 < (‖τ‖ ^ 2) ^ (d * (d - 1) / 2) := by positivity
    have hW' : ‖wronskian v (-1 / τ)‖ = (‖τ‖ ^ 2) ^ (d * (d - 1) / 2) *
        ((1 / ‖τ‖ ^ 2) ^ (d * (d - 1) / 2) * ‖wronskian v (s τ)‖) := by
      rw [← mul_assoc, ← mul_pow, mul_one_div_cancel (by positivity), one_pow, one_mul]
    rw [hW', ← hn]; ring
  -- conclusion
  obtain ⟨τ₀, hτ₀, hW0⟩ := exists_wronskian_ne_zero hUo (convex_halfSpace_im_gt 0).isPreconnected
    ⟨I, by simp [hU]⟩ hvd fun c hc ↦ hind c hc
  have := le_of_norm_neg_inv hHd hWshape hS ⟨τ₀, hτ₀, hW0⟩
  linarith

end QSeries.Modular
