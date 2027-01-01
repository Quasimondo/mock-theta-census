module

public import MockTheta.N34EDef
import Mathlib.Tactic
import Mathlib.Analysis.Real.Pi.Bounds

/-!
# v35 Lemma E′: the far parts of a shifted line, for families of lines

On `y = y₀ + s·e^{−iδ}`:

* `n34_e_far_upper`: for `Im X₀ > 0` and `0 < δ₀ < π/2 − |arg b₀|` there are `C`, `S` with
  `|1/Φ_b(y)| ≤ C` for `s ≤ −S` and `|e^{πiy²}/Φ_b(y)| ≤ C` for `s ≥ S`, for all `(X, δ)` near
  `(X₀, δ₀)` and all `‖y₀‖ ≤ R` (`1/Φ_b = n34_e_R X`). For `s ≤ −S` both `|e^{2πby}|` and
  `|e^{2πy/b}|` are `≤ ½`, so every factor of the products is `1 + u` with `|u| ≤ ½|q|ⁿ`
  (`n34_e_far_pt`); for `s ≥ S` the inversion relation reduces to the half `s ≤ −S` of `−L`.
* `n34_e_far_lower`: the same below the axis, `1/Φ_b = n34_e_R x⁻¹` (`Φ_b = Φ_{1/b}`).
* `n34_e_far_axis`: near `a > 0`, `C⁻¹ ≤ |Ψ(y)| ≤ C` for `s ≤ −s₁`, uniformly for `(x, δ)` near
  `(a, δ₀)` and `‖y₀‖ ≤ R` (the functional equation in the direction `i/b` and Faddeev's
  integral, `n33_m_core`).
-/

@[expose] public section

open Complex Set Filter Topology MeasureTheory Metric
open scoped Real

noncomputable section

namespace MockTheta.N34

open MockTheta.Z9 MockTheta.N29 MockTheta.N33 QSeries.Analytic

variable {X : ℂ}

/-! ### The product formula far out on a line -/

lemma n34_e_norm_aN_le (hX : 0 ≤ X.im) (y : ℂ) :
    ‖z9_aN X y‖ ≤ Real.exp (2 * π * (z9_b X * y).re) := by
  rw [z9_aN, norm_mul, norm_neg, Complex.norm_exp, Complex.norm_exp]
  have e1 : (π * I * X).re = -(π * X.im) := by simp [mul_re]
  have e2 : (2 * π * z9_b X * y).re = 2 * π * (z9_b X * y).re := by
    rw [show 2 * π * z9_b X * y = ((2 * π : ℝ) : ℂ) * (z9_b X * y) by push_cast; ring,
      re_ofReal_mul]
  rw [e1, e2]
  have : Real.exp (-(π * X.im)) ≤ 1 := Real.exp_le_one_iff.2 (by nlinarith [Real.pi_pos])
  calc _ ≤ 1 * Real.exp (2 * π * (z9_b X * y).re) := by gcongr
    _ = _ := one_mul _

lemma n34_e_norm_aD_le (hX : 0 ≤ X.im) (y : ℂ) :
    ‖z9_aD X y‖ ≤ Real.exp (2 * π * (y / z9_b X).re) := by
  rw [z9_aD, norm_mul, norm_neg, Complex.norm_exp, Complex.norm_exp]
  have e1 : (-(π * I / X)).re = -(z9_lam X / 2) := by
    rw [z9_lam, neg_re, div_re]; simp [mul_re, mul_im]; ring
  have e2 : (2 * π * y / z9_b X).re = 2 * π * (y / z9_b X).re := by
    rw [show 2 * π * y / z9_b X = ((2 * π : ℝ) : ℂ) * (y / z9_b X) by push_cast; ring,
      re_ofReal_mul]
  rw [e1, e2]
  have hl : 0 ≤ z9_lam X := by
    unfold z9_lam; exact div_nonneg (by nlinarith [Real.pi_pos]) (normSq_nonneg _)
  have : Real.exp (-(z9_lam X / 2)) ≤ 1 := Real.exp_le_one_iff.2 (by linarith)
  calc _ ≤ 1 * Real.exp (2 * π * (y / z9_b X).re) := by gcongr
    _ = _ := one_mul _

lemma n34_e_exp_le_half {r : ℝ} (hr : r ≤ -1) : Real.exp (2 * π * r) ≤ 1 / 2 := by
  have hpi := Real.pi_gt_three
  have h1 : Real.exp (2 * π * r) ≤ Real.exp (-1) := Real.exp_le_exp.2 (by nlinarith)
  have he1 : 2 ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
  have h2 : Real.exp (-1) ≤ 1 / 2 := by
    rw [Real.exp_neg, inv_le_comm₀ (Real.exp_pos _) (by norm_num)]; linarith
  linarith

lemma n34_e_qp_bounds {a q : ℂ} {ρ : ℝ} (ha : ‖a‖ ≤ 1 / 2) (hq : ‖q‖ ≤ ρ) (hρ : ρ < 1) :
    Real.exp (-(1 / (1 - ρ))) ≤ ‖qPochhammerInf a q‖ ∧
      ‖qPochhammerInf a q‖ ≤ Real.exp (1 / (1 - ρ)) := by
  have hρ' : 0 < 1 - ρ := by linarith
  have h1 := norm_qPochhammerInf_ge_exp_of_le ha (by norm_num) hq hρ
  have h2 := norm_qPochhammerInf_le_exp_of_le ha hq hρ
  constructor
  · refine le_trans (le_of_eq ?_) h1
    congr 1; field_simp; ring
  · refine h2.trans (Real.exp_le_exp.2 ?_)
    rw [div_le_div_iff_of_pos_right hρ']; norm_num

lemma n34_e_re_line (u y₀ e : ℂ) (s : ℝ) :
    (u * (y₀ + s * e)).re = (u * y₀).re + s * (u * e).re := by
  rw [show u * (y₀ + s * e) = u * y₀ + (s : ℂ) * (u * e) by ring, add_re, re_ofReal_mul]

/-- Far out on the half `s ≤ −S` of a line both products are bounded above and below. -/
lemma n34_e_far_pt {y₀ e : ℂ} {s γ B R ρ : ℝ} (hX : 0 < X.im) (hγ : 0 < γ)
    (h1 : γ ≤ (z9_b X * e).re) (h2 : γ ≤ (e / z9_b X).re) (hB : ‖z9_b X‖ ≤ B)
    (hB' : ‖(z9_b X)⁻¹‖ ≤ B) (hy : ‖y₀‖ ≤ R) (hρ : ‖z9_Q X‖ ≤ ρ) (hρ' : ‖z9_Qt X‖ ≤ ρ)
    (hρ1 : ρ < 1) (hs : s ≤ -((B * R + 1) / γ)) :
    (Real.exp (-(1 / (1 - ρ))) ≤ ‖z9_N X (y₀ + s * e)‖ ∧
      ‖z9_N X (y₀ + s * e)‖ ≤ Real.exp (1 / (1 - ρ))) ∧
    (Real.exp (-(1 / (1 - ρ))) ≤ ‖z9_D X (y₀ + s * e)‖ ∧
      ‖z9_D X (y₀ + s * e)‖ ≤ Real.exp (1 / (1 - ρ))) := by
  have hB0 : 0 ≤ B := (norm_nonneg _).trans hB
  have hR0 : 0 ≤ R := (norm_nonneg _).trans hy
  have hS : (B * R + 1) / γ * γ = B * R + 1 := div_mul_cancel₀ _ hγ.ne'
  have hs0 : s ≤ 0 := hs.trans (by rw [neg_nonpos]; positivity)
  have hsγ : s * γ ≤ -(B * R + 1) := by
    have := mul_le_mul_of_nonneg_right hs hγ.le
    rw [neg_mul, hS] at this; exact this
  have hBR : B * ‖y₀‖ ≤ B * R := mul_le_mul_of_nonneg_left hy hB0
  have k1 : (z9_b X * (y₀ + s * e)).re ≤ -1 := by
    rw [n34_e_re_line]
    have a1 : (z9_b X * y₀).re ≤ B * ‖y₀‖ :=
      (re_le_norm _).trans (by rw [norm_mul]; exact mul_le_mul_of_nonneg_right hB (norm_nonneg _))
    have a2 : s * (z9_b X * e).re ≤ s * γ := mul_le_mul_of_nonpos_left h1 hs0
    linarith
  have k2 : ((y₀ + s * e) / z9_b X).re ≤ -1 := by
    rw [div_eq_inv_mul, n34_e_re_line]
    have a1 : ((z9_b X)⁻¹ * y₀).re ≤ B * ‖y₀‖ :=
      (re_le_norm _).trans (by rw [norm_mul]; exact mul_le_mul_of_nonneg_right hB' (norm_nonneg _))
    have a2 : s * ((z9_b X)⁻¹ * e).re ≤ s * γ :=
      mul_le_mul_of_nonpos_left (by rw [← div_eq_inv_mul]; exact h2) hs0
    linarith
  have hN := (n34_e_norm_aN_le hX.le (y₀ + s * e)).trans (n34_e_exp_le_half k1)
  have hD := (n34_e_norm_aD_le hX.le (y₀ + s * e)).trans (n34_e_exp_le_half k2)
  exact ⟨n34_e_qp_bounds hN hρ hρ1, n34_e_qp_bounds hD hρ' hρ1⟩

lemma n34_e_continuousAt_lam (hX : X ≠ 0) : ContinuousAt z9_lam X := by
  unfold z9_lam
  exact (continuousAt_const.mul continuous_im.continuousAt).div
    Complex.continuous_normSq.continuousAt (normSq_pos.2 hX).ne'

/-- **The far parts above the axis**, uniformly for `(X, δ)` near `(X₀, δ₀)` and `‖y₀‖ ≤ R`. -/
theorem n34_e_far_upper {X₀ : ℂ} {δ₀ : ℝ} (R : ℝ) (hX₀ : 0 < X₀.im) (hδ₀ : 0 < δ₀)
    (hδ₀' : δ₀ < π / 2 - |arg (z9_b X₀)|) :
    ∃ C > 0, ∃ S : ℝ, ∀ᶠ q : ℂ × ℝ in 𝓝 (X₀, δ₀), ∀ y₀ : ℂ, ‖y₀‖ ≤ R → ∀ s : ℝ,
      (s ≤ -S → ‖n34_e_R q.1 (y₀ + s * cexp (-(q.2 * I)))‖ ≤ C) ∧
      (S ≤ s → ‖cexp (π * I * (y₀ + s * cexp (-(q.2 * I))) ^ 2) *
        n34_e_R q.1 (y₀ + s * cexp (-(q.2 * I)))‖ ≤ C) := by
  have hpi := Real.pi_pos
  have hb0 := z9_b_ne_zero hX₀
  have hX0 := z9_ne_zero hX₀
  obtain ⟨d1, d2⟩ := n33_dir_pos hb0 hδ₀ hδ₀'
  set e₀ := cexp (-(δ₀ * I))
  set γ := min (z9_b X₀ * e₀).re (e₀ / z9_b X₀).re / 2
  have hγ : 0 < γ := by positivity
  have hγ1 : γ < (z9_b X₀ * e₀).re := by
    have := min_le_left (z9_b X₀ * e₀).re (e₀ / z9_b X₀).re; simp only [γ]; linarith
  have hγ2 : γ < (e₀ / z9_b X₀).re := by
    have := min_le_right (z9_b X₀ * e₀).re (e₀ / z9_b X₀).re; simp only [γ]; linarith
  set B := ‖z9_b X₀‖ + ‖(z9_b X₀)⁻¹‖ + 1
  have hb : ContinuousAt (fun q : ℂ × ℝ ↦ z9_b q.1) (X₀, δ₀) :=
    n34_e_continuousAt_b (n33_upper_slit hX₀) continuous_fst.continuousAt rfl
  have he : ContinuousAt (fun q : ℂ × ℝ ↦ cexp (-(q.2 * I))) (X₀, δ₀) := by fun_prop
  have hlam := n34_e_continuousAt_lam hX0
  have hlam0 := z9_lam_pos hX₀
  have hK0 := n33_K0_ne hX₀
  set k₀ := ‖z9_K0 X₀‖ / 2
  have hk₀ : 0 < k₀ := by positivity
  have ev1 : ∀ᶠ q : ℂ × ℝ in 𝓝 (X₀, δ₀), γ < (z9_b q.1 * cexp (-(q.2 * I))).re :=
    (continuous_re.continuousAt.comp (hb.mul he)).eventually (lt_mem_nhds hγ1)
  have ev2 : ∀ᶠ q : ℂ × ℝ in 𝓝 (X₀, δ₀), γ < (cexp (-(q.2 * I)) / z9_b q.1).re :=
    (continuous_re.continuousAt.comp (he.div hb hb0)).eventually (lt_mem_nhds hγ2)
  have ev3 : ∀ᶠ q : ℂ × ℝ in 𝓝 (X₀, δ₀), ‖z9_b q.1‖ < B :=
    (continuous_norm.continuousAt.comp hb).eventually (gt_mem_nhds (by
      show ‖z9_b X₀‖ < B
      have := norm_nonneg (z9_b X₀)⁻¹; simp only [B]; linarith))
  have ev4 : ∀ᶠ q : ℂ × ℝ in 𝓝 (X₀, δ₀), ‖(z9_b q.1)⁻¹‖ < B :=
    (continuous_norm.continuousAt.comp (hb.inv₀ hb0)).eventually (gt_mem_nhds (by
      show ‖(z9_b X₀)⁻¹‖ < B
      have := norm_nonneg (z9_b X₀); simp only [B]; linarith))
  have ev5 : ∀ᶠ q : ℂ × ℝ in 𝓝 (X₀, δ₀), X₀.im / 2 < q.1.im :=
    continuousAt_const.eventually_lt (continuous_im.comp continuous_fst).continuousAt
      (by linarith)
  have ev6 : ∀ᶠ q : ℂ × ℝ in 𝓝 (X₀, δ₀), z9_lam X₀ / 2 < z9_lam q.1 :=
    continuousAt_const.eventually_lt (hlam.comp (f := fun q : ℂ × ℝ ↦ q.1) (x := (X₀, δ₀))
      continuous_fst.continuousAt) (by linarith)
  have ev7 : ∀ᶠ q : ℂ × ℝ in 𝓝 (X₀, δ₀), k₀ < ‖z9_K0 q.1‖ :=
    ((continuous_norm.continuousAt.comp (n33_differentiableAt_K0 hX₀).continuousAt).comp
      (f := fun q : ℂ × ℝ ↦ q.1) (x := (X₀, δ₀)) continuous_fst.continuousAt).eventually
        (lt_mem_nhds (by
        show k₀ < ‖z9_K0 X₀‖
        have := norm_pos_iff.2 hK0; simp only [k₀]; linarith))
  set ρ := max (Real.exp (-(π * X₀.im))) (Real.exp (-(z9_lam X₀ / 2)))
  have hρ1 : ρ < 1 := max_lt (Real.exp_lt_one_iff.2 (by nlinarith))
    (Real.exp_lt_one_iff.2 (by linarith))
  set a := 1 / (1 - ρ)
  set C := Real.exp a / Real.exp (-a) + Real.exp a / (k₀ * Real.exp (-a))
  refine ⟨C, by positivity, (B * R + 1) / γ, ?_⟩
  filter_upwards [ev1, ev2, ev3, ev4, ev5, ev6, ev7] with q h1 h2 h3 h4 h5 h6 h7 y₀ hy s
  have hqX : 0 < q.1.im := by linarith
  have hQ : ‖z9_Q q.1‖ ≤ ρ := by
    rw [z9_norm_Q]
    exact (Real.exp_le_exp.2 (by nlinarith)).trans (le_max_left _ _)
  have hQt : ‖z9_Qt q.1‖ ≤ ρ := by
    rw [z9_norm_Qt]
    exact (Real.exp_le_exp.2 (by linarith)).trans (le_max_right _ _)
  set e := cexp (-(q.2 * I))
  have hea := Real.exp_pos a
  have hena := Real.exp_pos (-a)
  constructor
  · intro hs
    obtain ⟨⟨hN1, -⟩, ⟨-, hD2⟩⟩ := n34_e_far_pt hqX hγ h1.le h2.le h3.le h4.le hy hQ hQt hρ1 hs
    have hN0 : z9_N q.1 (y₀ + s * e) ≠ 0 := norm_pos_iff.1 (lt_of_lt_of_le hena hN1)
    rw [n34_e_R_of_ne hN0, z9_Phi, inv_div, norm_div]
    have : ‖z9_D q.1 (y₀ + s * e)‖ / ‖z9_N q.1 (y₀ + s * e)‖ ≤ Real.exp a / Real.exp (-a) :=
      div_le_div₀ hea.le hD2 hena hN1
    have : 0 ≤ Real.exp a / (k₀ * Real.exp (-a)) := by positivity
    linarith
  · intro hs
    have hs' : -s ≤ -((B * R + 1) / γ) := by linarith
    have hy' : ‖-y₀‖ ≤ R := by rwa [norm_neg]
    obtain ⟨⟨-, hN2⟩, ⟨hD1, -⟩⟩ := n34_e_far_pt hqX hγ h1.le h2.le h3.le h4.le hy' hQ hQt hρ1 hs'
    have e1 : -y₀ + ((-s : ℝ) : ℂ) * e = -(y₀ + s * e) := by push_cast; ring
    rw [e1] at hN2 hD1
    have hD0 : z9_D q.1 (-(y₀ + s * e)) ≠ 0 := norm_pos_iff.1 (lt_of_lt_of_le hena hD1)
    have hK : z9_K0 q.1 ≠ 0 := n33_K0_ne hqX
    rw [n34_e_R_inv hqX hD0]
    set y := y₀ + s * e
    have e2 : cexp (π * I * y ^ 2) * (z9_N q.1 (-y) / (z9_K0 q.1 * cexp (π * I * y ^ 2) *
        z9_D q.1 (-y))) = z9_N q.1 (-y) / (z9_K0 q.1 * z9_D q.1 (-y)) := by
      have := Complex.exp_ne_zero (π * I * y ^ 2)
      field_simp
    rw [e2, norm_div, norm_mul]
    have h8 : k₀ * Real.exp (-a) ≤ ‖z9_K0 q.1‖ * ‖z9_D q.1 (-y)‖ :=
      mul_le_mul h7.le hD1 hena.le (norm_nonneg _)
    have : ‖z9_N q.1 (-y)‖ / (‖z9_K0 q.1‖ * ‖z9_D q.1 (-y)‖) ≤
        Real.exp a / (k₀ * Real.exp (-a)) := div_le_div₀ hea.le hN2 (by positivity) h8
    have : 0 ≤ Real.exp a / Real.exp (-a) := by positivity
    linarith

/-- **The far parts below the axis** (`1/Φ_b = 1/Φ_{1/b}`, the product at the modulus `1/x`). -/
theorem n34_e_far_lower {x₀ : ℂ} {δ₀ : ℝ} (R : ℝ) (hx₀ : x₀.im < 0) (hδ₀ : 0 < δ₀)
    (hδ₀' : δ₀ < π / 2 - |arg (z9_b x₀)|) :
    ∃ C > 0, ∃ S : ℝ, ∀ᶠ q : ℂ × ℝ in 𝓝 (x₀, δ₀), ∀ y₀ : ℂ, ‖y₀‖ ≤ R → ∀ s : ℝ,
      (s ≤ -S → ‖n34_e_R q.1⁻¹ (y₀ + s * cexp (-(q.2 * I)))‖ ≤ C) ∧
      (S ≤ s → ‖cexp (π * I * (y₀ + s * cexp (-(q.2 * I))) ^ 2) *
        n34_e_R q.1⁻¹ (y₀ + s * cexp (-(q.2 * I)))‖ ≤ C) := by
  have hX := n34_e_im_inv_pos hx₀
  have hslit := n33_lower_slit hx₀
  have harg : |arg (z9_b x₀⁻¹)| = |arg (z9_b x₀)| := by rw [n33_arg_b_inv hslit, abs_neg]
  obtain ⟨C, hC, S, hev⟩ := n34_e_far_upper R hX hδ₀ (by rwa [harg])
  refine ⟨C, hC, S, ?_⟩
  have hx0 := slitPlane_ne_zero hslit
  have ht : ContinuousAt (fun q : ℂ × ℝ ↦ (q.1⁻¹, q.2)) (x₀, δ₀) :=
    ((continuousAt_inv₀ hx0).comp continuous_fst.continuousAt).prodMk continuous_snd.continuousAt
  exact ht.tendsto.eventually hev

/-! ### The far part near a point of the positive axis -/

/-- **The far part near `a > 0`**, for families: `C⁻¹ ≤ |Ψ(y)| ≤ C` for `s ≤ −s₁`, uniformly for
`(x, δ)` near `(a, δ₀)` and `‖y₀‖ ≤ R`. -/
theorem n34_e_far_axis {a δ₀ c R : ℝ} (hR : 0 ≤ R) (ha : 0 < a) (hδ : 0 < δ₀) (hδ2 : δ₀ < π / 2)
    (hc : 0 < c) (hc1 : c < 1) (hca : c < ((a : ℂ)⁻¹).re) :
    ∃ C > 0, ∃ s₁ : ℝ, 0 ≤ s₁ ∧ ∀ᶠ q : ℂ × ℝ in 𝓝 ((a : ℂ), δ₀), ∀ y₀ : ℂ, ‖y₀‖ ≤ R →
      ∀ s : ℝ, s ≤ -s₁ →
      C⁻¹ ≤ ‖n29_Psi q.1 c (y₀ + s * cexp (-(q.2 * I)))‖ ∧
        ‖n29_Psi q.1 c (y₀ + s * cexp (-(q.2 * I)))‖ ≤ C := by
  have hpi := Real.pi_pos
  have ha' : 0 < (a : ℂ).re := by simpa using ha
  set l := π * (1 + a / 2)
  obtain ⟨r₁, hr₁, κ, hκ, hball⟩ := fadDen_lower (l := l) ha' hc hc1 hca (by
    simp only [ofReal_re, l]; nlinarith)
  have hl : π < l := by simp only [l]; nlinarith
  set sa := Real.sqrt a
  have hsa : 0 < sa := Real.sqrt_pos.2 ha
  have hcos := Real.cos_pos_of_mem_Ioo ⟨by linarith, hδ2⟩
  have hsin := Real.sin_pos_of_pos_of_lt_pi hδ (by linarith)
  set γ₁ := Real.cos δ₀ / (2 * sa)
  have hγ₁ : 0 < γ₁ := by positivity
  set B := sa + 1
  set B' := sa⁻¹ + 1
  set ε := γ₁ / (2 * B)
  set η := sa * Real.sin δ₀ / 2
  have hB : 0 < B := by positivity
  have hB' : 0 < B' := by positivity
  have hε : 0 < ε := by positivity
  have hη : 0 < η := by positivity
  have hεB : ε * B ≤ γ₁ / 2 := by simp only [ε]; field_simp; rfl
  set e₀ := cexp (-(δ₀ * I))
  have he₀ : e₀ = cexp (((-δ₀ : ℝ) : ℂ) * I) := by simp [e₀]
  have hcb : ContinuousAt z9_b (a : ℂ) := (n29_differentiableAt_b ha').continuousAt
  have hb0 := n29_b_real ha
  have hre0 : 0 < (z9_b (a : ℂ) * e₀).re := by
    rw [hb0, he₀, Complex.exp_mul_I]; simp [← Complex.ofReal_cos, ← Complex.ofReal_sin]
    exact mul_pos hsa hcos
  have him0 : (z9_b (a : ℂ) * e₀).im < -η := by
    rw [hb0, he₀, Complex.exp_mul_I]; simp [← Complex.ofReal_cos, ← Complex.ofReal_sin]
    simp only [η]; nlinarith [mul_pos hsa hsin]
  have hγ0 : γ₁ < (e₀ / z9_b (a : ℂ)).re := by
    rw [hb0, he₀, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin]
    rw [show ((Real.cos (-δ₀) : ℂ) + (Real.sin (-δ₀) : ℂ) * I) / (sa : ℂ) =
      ((Real.cos (-δ₀) / sa : ℝ) : ℂ) + ((Real.sin (-δ₀) / sa : ℝ) : ℂ) * I by
        push_cast; ring]
    simp only [add_re, ofReal_re, mul_re, ofReal_im, I_re, I_im, mul_zero, mul_one, sub_zero,
      Real.cos_neg, γ₁]
    rw [add_zero, div_lt_div_iff₀ (by positivity) hsa]; nlinarith
  have hB0 : ‖z9_b (a : ℂ)‖ < B := by
    rw [hb0, Complex.norm_real, Real.norm_of_nonneg hsa.le]; simp [B]
  have hB'0 : ‖(z9_b (a : ℂ))⁻¹‖ < B' := by
    rw [hb0, norm_inv, Complex.norm_real, Real.norm_of_nonneg hsa.le]; simp [B']
  have him1 : |((a : ℂ)⁻¹).im| < ε := by
    rw [show ((a : ℂ)⁻¹).im = 0 by simp]; simpa using hε
  have hb0ne : z9_b (a : ℂ) ≠ 0 := n29_b_ne ha'
  have hb : ContinuousAt (fun q : ℂ × ℝ ↦ z9_b q.1) ((a : ℂ), δ₀) :=
    hcb.comp (f := fun q : ℂ × ℝ ↦ q.1) continuous_fst.continuousAt
  have he : ContinuousAt (fun q : ℂ × ℝ ↦ cexp (-(q.2 * I))) ((a : ℂ), δ₀) := by fun_prop
  have ev1 : ∀ᶠ q : ℂ × ℝ in 𝓝 ((a : ℂ), δ₀), 0 < (z9_b q.1 * cexp (-(q.2 * I))).re :=
    ((continuous_re.continuousAt).comp (hb.mul he)).eventually (lt_mem_nhds hre0)
  have ev2 : ∀ᶠ q : ℂ × ℝ in 𝓝 ((a : ℂ), δ₀), (z9_b q.1 * cexp (-(q.2 * I))).im < -η :=
    ((continuous_im.continuousAt).comp (hb.mul he)).eventually (gt_mem_nhds him0)
  have ev3 : ∀ᶠ q : ℂ × ℝ in 𝓝 ((a : ℂ), δ₀), γ₁ < (cexp (-(q.2 * I)) / z9_b q.1).re :=
    ((continuous_re.continuousAt).comp (he.div hb hb0ne)).eventually (lt_mem_nhds hγ0)
  have ev4 : ∀ᶠ q : ℂ × ℝ in 𝓝 ((a : ℂ), δ₀), ‖z9_b q.1‖ < B :=
    ((continuous_norm.continuousAt).comp hb).eventually (gt_mem_nhds hB0)
  have ev4' : ∀ᶠ q : ℂ × ℝ in 𝓝 ((a : ℂ), δ₀), ‖(z9_b q.1)⁻¹‖ < B' :=
    ((continuous_norm.continuousAt).comp (hb.inv₀ hb0ne)).eventually (gt_mem_nhds hB'0)
  have hane : (a : ℂ) ≠ 0 := by exact_mod_cast ha.ne'
  have ev5 : ∀ᶠ q : ℂ × ℝ in 𝓝 ((a : ℂ), δ₀), |(q.1⁻¹).im| < ε :=
    ((continuous_abs.continuousAt).comp ((continuous_im.continuousAt).comp
      ((continuousAt_inv₀ hane).comp (f := fun q : ℂ × ℝ ↦ q.1) (x := ((a : ℂ), δ₀))
        continuous_fst.continuousAt))).eventually
        (gt_mem_nhds him1)
  have ev6 : ∀ᶠ q : ℂ × ℝ in 𝓝 ((a : ℂ), δ₀), q.1 ∈ closedBall (a : ℂ) r₁ :=
    continuous_fst.continuousAt.eventually (closedBall_mem_nhds _ hr₁)
  set A := Real.exp (2 * π * B * R) * (2 / (κ * (l - π)))
  set D := 2 * π * R * B' + π * γ₁ * R
  set M := Real.exp D * (B / (π * γ₁) + B * R + 1 / 2)
  set s₁ := max (B * R / η) ((D + Real.log 2) / (π * γ₁))
  have hK : 0 ≤ 2 / (κ * (l - π)) := div_nonneg (by norm_num) (mul_pos hκ (by linarith)).le
  refine ⟨Real.exp (A + M) + Real.exp (A + 2 * M), by positivity, s₁, ?_, ?_⟩
  · exact le_max_of_le_left (by positivity)
  filter_upwards [ev1, ev2, ev3, ev4, ev4', ev5, ev6] with q h1 h2 h3 h4 h4' h5 h6 y₀ hy s hs
  have hD : 0 ≤ D := by positivity
  have hs₁0 : 0 ≤ s₁ := le_max_of_le_left (by positivity)
  obtain ⟨hx, hcx, hden⟩ := hball q.1 h6
  have hs0 : s ≤ 0 := by linarith
  have hsabs : s₁ ≤ |s| := by rw [abs_of_nonpos hs0]; linarith
  set e := cexp (-(q.2 * I))
  have hN0 : 0 ≤ (n29_w q.1 (y₀ + s * e)).im := by
    have e1 : (n29_w q.1 (y₀ + s * e)).im =
        2 * π * ((z9_b q.1 * y₀).im + s * (z9_b q.1 * e).im) := by
      rw [n29_w]; simp only [mul_add, add_im]
      rw [show 2 * π * z9_b q.1 * (s * e) = ((2 * π * s : ℝ) : ℂ) * (z9_b q.1 * e) by
          push_cast; ring,
        show 2 * π * z9_b q.1 * y₀ = ((2 * π : ℝ) : ℂ) * (z9_b q.1 * y₀) by push_cast; ring,
        im_ofReal_mul, im_ofReal_mul]; ring
    have h7 : -(B * R) ≤ (z9_b q.1 * y₀).im := by
      have := neg_abs_le (z9_b q.1 * y₀).im
      have h8 : |(z9_b q.1 * y₀).im| ≤ B * R := by
        refine (abs_im_le_norm _).trans ?_
        rw [norm_mul]; exact mul_le_mul h4.le hy (norm_nonneg _) hB.le
      linarith
    have h9 : B * R ≤ |s| * η := by
      have : B * R / η ≤ |s| := (le_max_left _ _).trans hsabs
      rwa [div_le_iff₀ hη] at this
    rw [e1, abs_of_nonpos hs0] at *
    nlinarith [mul_le_mul_of_nonpos_left h2.le hs0]
  have core := n33_m_core (y₀ := y₀) (s := s) (δ := q.2) hs0 hx hc hc1 hcx hκ hden hl h1.le hγ₁
    h3.le h4.le h4'.le h5.le hεB hN0
  have hyn := norm_nonneg y₀
  have hmA : Real.exp (2 * π * B * ‖y₀‖) * (2 / (κ * (l - π))) ≤ A := by
    simp only [A]; gcongr
  have hmD : 2 * π * ‖y₀‖ * B' + π * γ₁ * ‖y₀‖ ≤ D := by
    simp only [D]; gcongr
  have hmM : Real.exp (2 * π * ‖y₀‖ * B' + π * γ₁ * ‖y₀‖) *
      (B / (π * γ₁) + B * ‖y₀‖ + 1 / 2) ≤ M := by
    simp only [M]; gcongr
  refine ⟨?_, core.1.trans ?_⟩
  · have hhalf : Real.exp D * Real.exp (-(π * γ₁ * |s|)) ≤ 1 / 2 := by
      have h7 : D + Real.log 2 ≤ π * γ₁ * |s| := by
        have := mul_le_mul_of_nonneg_left ((le_max_right _ _).trans hsabs)
          (show 0 ≤ π * γ₁ by positivity)
        rwa [mul_div_cancel₀ _ (by positivity)] at this
      rw [← Real.exp_add]
      calc Real.exp (D + -(π * γ₁ * |s|)) ≤ Real.exp (-Real.log 2) :=
            Real.exp_le_exp.2 (by linarith)
        _ = 1 / 2 := by rw [Real.exp_neg, Real.exp_log (by norm_num)]; norm_num
    have hhalf' : Real.exp (2 * π * ‖y₀‖ * B' + π * γ₁ * ‖y₀‖) *
        Real.exp (-(π * γ₁ * |s|)) ≤ 1 / 2 :=
      le_trans (by gcongr) hhalf
    refine le_trans ?_ (core.2 hhalf')
    have h8 : Real.exp (-(A + 2 * M)) ≤ Real.exp (-(Real.exp (2 * π * B * ‖y₀‖) *
        (2 / (κ * (l - π)))) - 2 * (Real.exp (2 * π * ‖y₀‖ * B' + π * γ₁ * ‖y₀‖) *
          (B / (π * γ₁) + B * ‖y₀‖ + 1 / 2))) := Real.exp_le_exp.2 (by linarith)
    refine le_trans ?_ h8
    rw [Real.exp_neg]
    exact inv_anti₀ (Real.exp_pos _) (by linarith [Real.exp_pos (A + M)])
  · have h8 : Real.exp (Real.exp (2 * π * B * ‖y₀‖) * (2 / (κ * (l - π))) +
        Real.exp (2 * π * ‖y₀‖ * B' + π * γ₁ * ‖y₀‖) * (B / (π * γ₁) + B * ‖y₀‖ + 1 / 2)) ≤
        Real.exp (A + M) := Real.exp_le_exp.2 (by linarith)
    linarith [Real.exp_pos (A + 2 * M)]

end MockTheta.N34
