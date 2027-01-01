module

public import MockTheta.N27CPf
public import MockTheta.N27CLine
import Mathlib.Tactic

/-!
# Lemma P10 of v55: the integrals `𝒦_{w̃}(c)`, `𝒦″(c)` as sums of Mordell integrals

For `Im x < 0`, on the line `s = i(M/x + η)`, `M ∈ ℝ`, `−½ < η < ½` (`L* + iη` of v55 §1,
v56 §1), with `w = e^{2πs}`, `P = e^{πi/x}`:

* `n27_K2int_eq`: `𝒦″(c) = Σ_k ρ″_k·P^{(k+½)²}·e^{−2πic(k+½)/x}·μ(c − k − ½)` (`n27_K2`);
* `n27_Kint_eq`: for `w̃ = e^{2πic₀/x}` with `w̃P^{2k+1} ≠ 1` and
  `−½ < η − Im c₀/Im x < ½`: `𝒦_{w̃}(c) = e^{πic₀²/x+2πicc₀/x}·μ(c + c₀)/(Pw̃; P²)_∞ +
  Σ_k ρ_k(w̃)·P^{(k+½)²}·e^{−2πic(k+½)/x}·μ(c − k − ½)` (`n27_K`; the proof of Theorem 38 of v56);
* `n27_lemmaP10`: Lemma P10 of v55 (`w̃ = 1`, `η = 0`), parts (i) and (ii).

Proof (as in the text): the partial fractions of `N27CPf.lean` are integrated term by term
(`|1 + P^{2k+1}w|` is bounded below on the line uniformly in `k` and `M`, because multiplying
`w` by `P^{2k+1}` is the shift `M ↦ M + k + ½` along the line, `n27_p10_inv_bound`;
`Σ_k |ρ_k| < ∞`; the Gaussian is integrable); after the substitution `M ↦ M − (k + ½)`
(resp. `s ↦ s + ic₀/x` for the first term, which moves the line to height
`η − Im c₀/Im x`), every term is a Mordell integral along a line `L* + ih`, `|h| < ½`, which is
`μ` by `n27_p10_line`.
-/

@[expose] public section

open Complex Set Filter Topology MeasureTheory
open scoped QTheory Real

noncomputable section

namespace MockTheta.N27

open QSeries.Analytic

variable {x : ℂ}

/-- The Gaussian `E_c(s) = e^{−πixs²+2πcs}`. -/
def n27_p10_E (x c s : ℂ) : ℂ := cexp (-(π * I * x * s ^ 2) + 2 * π * c * s)

lemma n27_p10_F_eq (x c s : ℂ) :
    n27_p10_F x c s = n27_p10_E x c s / (1 + cexp (2 * π * s)) := rfl

lemma n27_p10_s_re (x : ℂ) (η M : ℝ) :
    (I * (M / x + η)).re = M * x.im / Complex.normSq x := by
  simp [Complex.div_re, Complex.div_im]

lemma n27_p10_s_im (x : ℂ) (η M : ℝ) :
    (I * (M / x + η)).im = M * x.re / Complex.normSq x + η := by
  simp [Complex.div_re, Complex.div_im]

/-- The points of the line `i(M/x + η)`, `|η| < ½`, are off the poles of `1/(1 + e^{2πs})`. -/
lemma n27_p10_line_adm (hx : x.im < 0) {η : ℝ} (hη : |η| < 1 / 2) (M : ℝ) :
    (I * (M / x + η)).re ≠ 0 ∨ |(I * (M / x + η)).im| < 1 / 2 := by
  have hx0 : x ≠ 0 := fun h ↦ by simp [h] at hx
  have hn : 0 < Complex.normSq x := Complex.normSq_pos.mpr hx0
  by_cases hM : M = 0
  · right; rw [n27_p10_s_im, hM]; simpa using hη
  · left
    rw [n27_p10_s_re]
    exact div_ne_zero (mul_ne_zero hM hx.ne) hn.ne'

/-- `|1/(1 + e^{2πs})|` is bounded on the line `s = i(M/x + η)`, `|η| < ½`. -/
lemma n27_p10_inv_bound (hx : x.im < 0) {η : ℝ} (hη : |η| < 1 / 2) :
    ∃ B : ℝ, ∀ M : ℝ, ‖(1 + cexp (2 * π * (I * (M / x + η))))⁻¹‖ ≤ B := by
  have hx0 : x ≠ 0 := fun h ↦ by simp [h] at hx
  have hn : 0 < Complex.normSq x := Complex.normSq_pos.mpr hx0
  set M₁ := Complex.normSq x / (2 * π * (-x.im)) with hM₁
  have hcont : Continuous fun M : ℝ ↦ (1 + cexp (2 * π * (I * (M / x + η))))⁻¹ := by
    refine Continuous.inv₀ (by fun_prop) fun M ↦ n27_p10_den_ne (n27_p10_line_adm hx hη M)
  obtain ⟨B₀, hB₀⟩ := (isCompact_Icc (a := -M₁) (b := M₁)).exists_bound_of_continuousOn
    hcont.continuousOn
  refine ⟨max 2 B₀, fun M ↦ ?_⟩
  by_cases hM : |M| ≤ M₁
  · exact (hB₀ M (abs_le.mp hM)).trans (le_max_right _ _)
  · push Not at hM
    have hre : 1 ≤ |(2 * π * (I * (M / x + η)) : ℂ).re| := by
      have e : (2 * π * (I * (M / x + η)) : ℂ).re = 2 * π * (I * (M / x + η)).re := by simp
      rw [e, n27_p10_s_re, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 2 * π), abs_div,
        abs_mul, abs_of_pos hn, abs_of_neg hx]
      have hp := Real.pi_pos
      have hxi : 0 < -x.im := by linarith
      rw [hM₁, div_lt_iff₀ (by positivity)] at hM
      rw [mul_div_assoc', le_div_iff₀ hn]
      nlinarith
    have h := n27_p10_norm_one_add_exp hre
    rw [norm_inv]
    calc ‖1 + cexp (2 * π * (I * (M / x + η)))‖⁻¹ ≤ (1 / 2)⁻¹ :=
          inv_anti₀ (by norm_num) h
      _ = 2 := by norm_num
      _ ≤ max 2 B₀ := le_max_left _ _

/-- The Gaussian is integrable on the line. -/
lemma n27_p10_integrable_E (hx : x.im < 0) (c : ℂ) (η : ℝ) :
    Integrable fun M : ℝ ↦ n27_p10_E x c (I * (M / x + η)) := by
  have hx0 : x ≠ 0 := fun h ↦ by simp [h] at hx
  have hn : 0 < Complex.normSq x := Complex.normSq_pos.mpr hx0
  have hb : (π * I / x : ℂ).re < 0 := by
    have : (↑π * I / x).re = π * x.im / Complex.normSq x := by
      rw [div_eq_mul_inv, Complex.mul_re, Complex.inv_re, Complex.inv_im]
      simp
      ring
    rw [this]
    exact div_neg_of_neg_of_pos (mul_neg_of_pos_of_neg Real.pi_pos hx) hn
  refine (integrable_cexp_quadratic' hb (2 * π * I * η + 2 * π * I * c / x)
    (π * I * x * η ^ 2 + 2 * π * I * c * η)).congr (Eventually.of_forall fun M ↦ ?_)
  simp only [n27_p10_E]
  congr 1
  field_simp
  ring_nf
  simp only [I_sq]
  ring

/-- `P^{2k+1}·e^{2πs(M)} = e^{2πs(M + k + ½)}`: multiplication by `P^{2k+1}` is a shift along
the line. -/
lemma n27_p10_shift (hx : x.im < 0) (η M : ℝ) (k : ℕ) :
    n27_P x ^ (2 * k + 1) * cexp (2 * π * (I * (M / x + η))) =
      cexp (2 * π * (I * (((M + (k + 1 / 2) : ℝ) : ℂ) / x + η))) := by
  have hx0 : x ≠ 0 := fun h ↦ by simp [h] at hx
  rw [n27_P, ← Complex.exp_nat_mul, ← Complex.exp_add]
  congr 1
  push_cast
  field_simp
  ring

/-- The `k`-th term after the substitution `M ↦ M + k + ½`. -/
lemma n27_p10_term_eq (hx : x.im < 0) (c : ℂ) (η M : ℝ) (k : ℕ) :
    n27_p10_E x c (I * (M / x + η)) / (1 + n27_P x ^ (2 * k + 1) * cexp (2 * π * (I * (M / x + η))))
      = n27_Pp x ((k + 1 / 2) ^ 2) * cexp (-(2 * π * I * c * (k + 1 / 2) / x)) *
        n27_p10_F x (c - k - 1 / 2) (I * (((M + (k + 1 / 2) : ℝ) : ℂ) / x + η)) := by
  have hx0 : x ≠ 0 := fun h ↦ by simp [h] at hx
  rw [n27_p10_shift hx, n27_p10_F_eq, ← mul_div_assoc]
  congr 1
  rw [n27_p10_E, n27_p10_E, n27_Pp, ← Complex.exp_add, ← Complex.exp_add]
  congr 1
  push_cast
  field_simp
  ring_nf
  simp only [I_sq]
  ring

/-- **Term-by-term integration.** For `Σ_k |r_k| < ∞` and `|η| < ½`:
`−(i/x)·∫ Σ_k r_k·E_c(s)/(1 + P^{2k+1}e^{2πs}) dM =
  Σ_k r_k·P^{(k+½)²}·e^{−2πic(k+½)/x}·μ(c − k − ½)`, the integrand being integrable. -/
lemma n27_p10_terms (hx : x.im < 0) (c : ℂ) {η : ℝ} (hη1 : -(1 / 2) < η) (hη2 : η < 1 / 2)
    (r : ℕ → ℂ) (hr : Summable fun k ↦ ‖r k‖) :
    Integrable (fun M : ℝ ↦ ∑' k : ℕ, r k * (n27_p10_E x c (I * (M / x + η)) /
        (1 + n27_P x ^ (2 * k + 1) * cexp (2 * π * (I * (M / x + η)))))) ∧
      HasSum (fun k : ℕ ↦ r k * n27_Pp x ((k + 1 / 2) ^ 2) *
          cexp (-(2 * π * I * c * (k + 1 / 2) / x)) * n27_mu x (c - k - 1 / 2))
        (-(I / x) * ∫ M : ℝ, ∑' k : ℕ, r k * (n27_p10_E x c (I * (M / x + η)) /
          (1 + n27_P x ^ (2 * k + 1) * cexp (2 * π * (I * (M / x + η)))))) := by
  have hη : |η| < 1 / 2 := abs_lt.mpr ⟨hη1, hη2⟩
  obtain ⟨B, hB⟩ := n27_p10_inv_bound hx hη
  set f : ℕ → ℝ → ℂ := fun k M ↦ r k * (n27_p10_E x c (I * (M / x + η)) /
    (1 + n27_P x ^ (2 * k + 1) * cexp (2 * π * (I * (M / x + η))))) with hf
  have iE := n27_p10_integrable_E hx c η
  -- the terms
  have hfk : ∀ k M, f k M = (r k * n27_Pp x ((k + 1 / 2) ^ 2) *
      cexp (-(2 * π * I * c * (k + 1 / 2) / x))) *
        (fun M : ℝ ↦ n27_p10_F x (c - k - 1 / 2) (I * (M / x + η))) (M + (k + 1 / 2)) := by
    intro k M
    simp only [hf, n27_p10_term_eq hx]
    ring
  have hint : ∀ k, Integrable (f k) := by
    intro k
    have := ((n27_p10_line hx (c - k - 1 / 2) hη1 hη2).1.comp_add_right
      ((k : ℝ) + 1 / 2)).const_mul (r k * n27_Pp x ((k + 1 / 2) ^ 2) *
        cexp (-(2 * π * I * c * (k + 1 / 2) / x)))
    exact this.congr (Eventually.of_forall fun M ↦ (hfk k M).symm)
  have hval : ∀ k, -(I / x) * ∫ M, f k M = r k * n27_Pp x ((k + 1 / 2) ^ 2) *
      cexp (-(2 * π * I * c * (k + 1 / 2) / x)) * n27_mu x (c - k - 1 / 2) := by
    intro k
    simp_rw [hfk k]
    rw [integral_const_mul, integral_add_right_eq_self
      (fun M : ℝ ↦ n27_p10_F x (c - k - 1 / 2) (I * (M / x + η))),
      ← (n27_p10_line hx (c - k - 1 / 2) hη1 hη2).2]
    ring
  -- the bound
  have hbd : ∀ k M, ‖f k M‖ ≤ ‖r k‖ * (B * ‖n27_p10_E x c (I * (M / x + η))‖) := by
    intro k M
    simp only [hf]
    rw [norm_mul, div_eq_mul_inv, norm_mul, n27_p10_shift hx]
    have := hB (M + (k + 1 / 2))
    calc ‖r k‖ * (‖n27_p10_E x c (I * (M / x + η))‖ *
          ‖(1 + cexp (2 * π * (I * (((M + (k + 1 / 2) : ℝ) : ℂ) / x + η))))⁻¹‖)
        ≤ ‖r k‖ * (‖n27_p10_E x c (I * (M / x + η))‖ * B) := by gcongr
      _ = ‖r k‖ * (B * ‖n27_p10_E x c (I * (M / x + η))‖) := by ring
  have hsum : Summable fun k ↦ ∫ M, ‖f k M‖ := by
    refine (hr.mul_right (B * ∫ M : ℝ, ‖n27_p10_E x c (I * (M / x + η))‖)).of_nonneg_of_le
      (fun k ↦ integral_nonneg fun M ↦ norm_nonneg _) fun k ↦ ?_
    rw [← integral_const_mul, ← integral_const_mul]
    refine integral_mono (hint k).norm ((iE.norm.const_mul B).const_mul _) fun M ↦ ?_
    simp only
    have := hbd k M
    linarith
  have hS := hasSum_integral_of_summable_integral_norm hint hsum
  refine ⟨?_, ?_⟩
  · -- integrability of the sum
    have hpt : ∀ M, HasSum (fun k ↦ f k M) (∑' k, f k M) := by
      intro M
      refine (Summable.of_norm_bounded ?_ fun k ↦ hbd k M).hasSum
      exact hr.mul_right _
    refine Integrable.mono' ((iE.norm.const_mul B).const_mul (∑' k, ‖r k‖)) ?_
      (Eventually.of_forall fun M ↦ ?_)
    · refine aestronglyMeasurable_of_tendsto_ae (u := atTop)
        (f := fun n M ↦ ∑ k ∈ Finset.range n, f k M) (fun n ↦ ?_)
        (Eventually.of_forall fun M ↦ (hpt M).tendsto_sum_nat)
      exact (integrable_finsetSum _ fun k _ ↦ hint k).aestronglyMeasurable
    · exact tsum_of_norm_bounded ((hr.hasSum.mul_right
        (B * ‖n27_p10_E x c (I * (M / x + η))‖))) fun k ↦ hbd k M
  · have := hS.mul_left (-(I / x))
    simp only [hval] at this
    exact this

/-- The first term of v56: `w/w̃ = e^{2π(s − ic₀/x)}`, and `s − ic₀/x` runs over the line of
height `η − Im c₀/Im x`. -/
lemma n27_p10_first_eq (hx : x.im < 0) (c c₀ : ℂ) (η M : ℝ) :
    n27_p10_E x c (I * (M / x + η)) / (1 + cexp (2 * π * (I * (M / x + η))) /
        cexp (2 * π * I * c₀ / x)) =
      cexp (π * I * c₀ ^ 2 / x + 2 * π * I * c * c₀ / x) *
        (fun M : ℝ ↦ n27_p10_F x (c + c₀) (I * (M / x + (η - c₀.im / x.im : ℝ))))
          (M + -(c₀.re - c₀.im / x.im * x.re)) := by
  have hx0 : x ≠ 0 := fun h ↦ by simp [h] at hx
  have hxi : x.im ≠ 0 := hx.ne
  set h := c₀.im / x.im with hh
  set M₀ := c₀.re - h * x.re with hM₀
  have hc₀ : c₀ = M₀ + h * x := by
    apply Complex.ext
    · simp [hM₀]
    · simp [hh, hxi]
  simp only
  rw [n27_p10_F_eq, ← mul_div_assoc, ← Complex.exp_sub]
  congr 1
  · rw [n27_p10_E, n27_p10_E, ← Complex.exp_add]
    congr 1
    rw [hc₀]
    push_cast
    field_simp
    ring_nf
    simp only [I_sq]
    ring
  · congr 2
    rw [hc₀]
    push_cast
    field_simp
    ring

/-- **Lemma P10 (ii) of v55 for `𝒦″`**, on every line `L* + iη`, `−½ < η < ½`. -/
theorem n27_K2int_eq {x : ℂ} (hx : x.im < 0) (c : ℂ) {η : ℝ}
    (hη : -(1 / 2) < η) (hη2 : η < 1 / 2) :
    Summable (fun k : ℕ ↦ n27_rho2 x k * n27_Pp x ((k + 1 / 2) ^ 2) *
      cexp (-(2 * π * I * c * (k + 1 / 2) / x)) * n27_mu x (c - k - 1 / 2)) ∧
    n27_K2int x η c = n27_K2 x c := by
  have hηa : |η| < 1 / 2 := abs_lt.mpr ⟨hη, hη2⟩
  obtain ⟨-, hS⟩ := n27_p10_terms hx c hη hη2 (n27_rho2 x) (n27_p10_summable_rho2 hx)
  refine ⟨hS.summable, ?_⟩
  rw [n27_K2, hS.tsum_eq, n27_K2int]
  congr 2
  funext M
  have hw : ∀ k : ℕ, 1 + n27_P x ^ (2 * k + 1) * cexp (2 * π * (I * (M / x + η))) ≠ 0 :=
    fun k ↦ by rw [n27_p10_shift hx]; exact n27_p10_den_ne (n27_p10_line_adm hx hηa _)
  have h2 := ((n27_p10_hasSum_pf2 hx hw).mul_left
    (n27_p10_E x c (I * (M / x + η)))).tsum_eq
  rw [← n27_p10_E, div_eq_mul_one_div, ← h2]
  congr 1
  funext k
  ring

/-- **Lemma P10 (ii) of v55 for `𝒦_{w̃}`, general `w̃ = e^{2πic₀/x}`** (the proof of Theorem 38
of v56), on every line `L* + iη` with `−½ < η < ½` and `−½ < η − Im c₀/Im x < ½`. -/
theorem n27_Kint_eq {x : ℂ} (hx : x.im < 0) (c c₀ : ℂ) {η : ℝ}
    (hη : -(1 / 2) < η) (hη2 : η < 1 / 2)
    (hc : -(1 / 2) < η - c₀.im / x.im) (hc2 : η - c₀.im / x.im < 1 / 2)
    (hω : ∀ k : ℕ, cexp (2 * π * I * c₀ / x) * n27_P x ^ (2 * k + 1) ≠ 1) :
    Summable (fun k : ℕ ↦ n27_rho x (cexp (2 * π * I * c₀ / x)) k * n27_Pp x ((k + 1 / 2) ^ 2) *
      cexp (-(2 * π * I * c * (k + 1 / 2) / x)) * n27_mu x (c - k - 1 / 2)) ∧
    n27_Kint x (cexp (2 * π * I * c₀ / x)) η c = n27_K x c₀ c := by
  have hηa : |η| < 1 / 2 := abs_lt.mpr ⟨hη, hη2⟩
  have hca : |η - c₀.im / x.im| < 1 / 2 := abs_lt.mpr ⟨hc, hc2⟩
  set ω := cexp (2 * π * I * c₀ / x) with hωdef
  have hω0 : ω ≠ 0 := Complex.exp_ne_zero _
  obtain ⟨iS, hS⟩ := n27_p10_terms hx c hη hη2 (n27_rho x ω) (n27_p10_summable_rho hx hω)
  refine ⟨hS.summable, ?_⟩
  set A := 1 / (n27_P x * ω; n27_P x ^ 2)_∞ with hA
  set K := cexp (π * I * c₀ ^ 2 / x + 2 * π * I * c * c₀ / x) with hK
  set h' : ℝ := η - c₀.im / x.im
  set M₀ : ℝ := c₀.re - c₀.im / x.im * x.re
  obtain ⟨iF, eF⟩ := n27_p10_line hx (c + c₀) hc hc2
  -- the first term
  set g₁ : ℝ → ℂ := fun M ↦ n27_p10_E x c (I * (M / x + η)) /
    (1 + cexp (2 * π * (I * (M / x + η))) / ω)
  have hg₁ : ∀ M, g₁ M = K * (fun M : ℝ ↦ n27_p10_F x (c + c₀) (I * (M / x + h'))) (M + -M₀) :=
    fun M ↦ n27_p10_first_eq hx c c₀ η M
  have ig₁ : Integrable g₁ :=
    ((iF.comp_add_right (-M₀)).const_mul K).congr (Eventually.of_forall fun M ↦ (hg₁ M).symm)
  have vg₁ : -(I / x) * ∫ M, g₁ M = K * n27_mu x (c + c₀) := by
    simp_rw [hg₁]
    rw [integral_const_mul, integral_add_right_eq_self
      (fun M : ℝ ↦ n27_p10_F x (c + c₀) (I * (M / x + h'))), ← eF]
    ring
  -- the integrand
  set S : ℝ → ℂ := fun M ↦ ∑' k : ℕ, n27_rho x ω k * (n27_p10_E x c (I * (M / x + η)) /
    (1 + n27_P x ^ (2 * k + 1) * cexp (2 * π * (I * (M / x + η)))))
  have hpt : ∀ M : ℝ, cexp (-(π * I * x * (I * (M / x + η)) ^ 2) +
      2 * π * c * (I * (M / x + η))) /
      ((1 + cexp (2 * π * (I * (M / x + η))) / ω) *
        (-n27_P x * cexp (2 * π * (I * (M / x + η))); n27_P x ^ 2)_∞) = A * g₁ M + S M := by
    intro M
    simp only [S, g₁]
    set W := cexp (2 * π * (I * (M / x + η)))
    have hw : ∀ k : ℕ, 1 + n27_P x ^ (2 * k + 1) * W ≠ 0 :=
      fun k ↦ by rw [n27_p10_shift hx]; exact n27_p10_den_ne (n27_p10_line_adm hx hηa _)
    have hwω : 1 + W / ω ≠ 0 := by
      have e := n27_p10_first_eq hx c c₀ η M
      intro h0
      have e1 : 1 + W / ω = 1 + cexp (2 * π * (I * ((((M + -M₀ : ℝ)) : ℂ) / x + h'))) := by
        simp only [W, hωdef, ← Complex.exp_sub]
        congr 2
        have hx0 : x ≠ 0 := fun h ↦ by simp [h] at hx
        have hxi : x.im ≠ 0 := hx.ne
        have hc₀ : c₀ = M₀ + (c₀.im / x.im : ℝ) * x := by
          apply Complex.ext
          · simp [M₀]
          · simp [hxi]
        conv_lhs => rw [hc₀]
        simp only [h']
        push_cast
        field_simp
        ring
      rw [e1] at h0
      exact n27_p10_den_ne (n27_p10_line_adm hx hca _) h0
    have h1 := ((n27_p10_hasSum_pf1 hx hω0 hω hw hwω).mul_left
      (n27_p10_E x c (I * (M / x + η)))).tsum_eq
    have e2 : ∑' k : ℕ, n27_rho x ω k * (n27_p10_E x c (I * (M / x + η)) /
        (1 + n27_P x ^ (2 * k + 1) * W)) = ∑' k : ℕ, n27_p10_E x c (I * (M / x + η)) *
          (n27_rho x ω k / (1 + n27_P x ^ (2 * k + 1) * W)) := by
      congr 1; funext k; ring
    rw [e2, h1, ← n27_p10_E, hA]
    ring
  rw [n27_Kint]
  simp_rw [hpt]
  rw [integral_add (ig₁.const_mul A) iS, integral_const_mul, mul_add, ← hS.tsum_eq, n27_K]
  congr 1
  rw [← mul_assoc, mul_comm (-(I / x)) A, mul_assoc, vg₁, hA, hK]
  ring

/-- **Lemma P10 of v55.** For `Im x < 0`, `P = e^{πi/x}`, `r₀ = 1/(P; P²)_∞`, `ρ_k = ρ_k(1)`,
`ρ″_k` (`n27_rho`, `n27_rho2`):

(i) for every `w` that is not a pole (`1 + w ≠ 0`, `1 + P^{2k+1}w ≠ 0`):
`1/((1 + w)(−Pw; P²)_∞) = r₀/(1 + w) + Σ_k ρ_k/(1 + P^{2k+1}w)` and
`1/(−Pw; P²)_∞ = Σ_k ρ″_k/(1 + P^{2k+1}w)`;

(ii) for every `c`: `𝒦(c) = r₀·μ(c) + Σ_k ρ_k·P^{(k+½)²}·e^{−2πic(k+½)/x}·μ(c − k − ½)` and
`𝒦″(c) = Σ_k ρ″_k·P^{(k+½)²}·e^{−2πic(k+½)/x}·μ(c − k − ½)`, the series converging.

Scope: the whole lemma; (i) is stated as `HasSum` of the series `Σ_k ρ_k/(1 + P^{2k+1}w)` with
value `1/((1 + w)(−Pw; P²)_∞) − r₀/(1 + w)`; in (ii) `𝒦`, `𝒦″` are the integrals along `L*`
(`n27_Kint x 1 0 c`, `n27_K2int x 0 c`, the line `s = i·M/x`). The general forms (any `w̃` with
`w̃P^{2k+1} ≠ 1`, any admissible height `η`) are `n27_Kint_eq`, `n27_K2int_eq`.
[formalises: v55 Lemma P10] -/
theorem n27_lemmaP10 {x : ℂ} (hx : x.im < 0) :
    (∀ w : ℂ, 1 + w ≠ 0 → (∀ k : ℕ, 1 + n27_P x ^ (2 * k + 1) * w ≠ 0) →
      HasSum (fun k : ℕ ↦ n27_rho x 1 k / (1 + n27_P x ^ (2 * k + 1) * w))
        (1 / ((1 + w) * (-n27_P x * w; n27_P x ^ 2)_∞) -
          1 / (n27_P x; n27_P x ^ 2)_∞ / (1 + w))) ∧
    (∀ w : ℂ, (∀ k : ℕ, 1 + n27_P x ^ (2 * k + 1) * w ≠ 0) →
      HasSum (fun k : ℕ ↦ n27_rho2 x k / (1 + n27_P x ^ (2 * k + 1) * w))
        (1 / (-n27_P x * w; n27_P x ^ 2)_∞)) ∧
    (∀ c : ℂ, Summable (fun k : ℕ ↦ n27_rho x 1 k * n27_Pp x ((k + 1 / 2) ^ 2) *
        cexp (-(2 * π * I * c * (k + 1 / 2) / x)) * n27_mu x (c - k - 1 / 2)) ∧
      n27_Kint x 1 0 c = 1 / (n27_P x; n27_P x ^ 2)_∞ * n27_mu x c +
        ∑' k : ℕ, n27_rho x 1 k * n27_Pp x ((k + 1 / 2) ^ 2) *
          cexp (-(2 * π * I * c * (k + 1 / 2) / x)) * n27_mu x (c - k - 1 / 2)) ∧
    (∀ c : ℂ, Summable (fun k : ℕ ↦ n27_rho2 x k * n27_Pp x ((k + 1 / 2) ^ 2) *
        cexp (-(2 * π * I * c * (k + 1 / 2) / x)) * n27_mu x (c - k - 1 / 2)) ∧
      n27_K2int x 0 c = ∑' k : ℕ, n27_rho2 x k * n27_Pp x ((k + 1 / 2) ^ 2) *
          cexp (-(2 * π * I * c * (k + 1 / 2) / x)) * n27_mu x (c - k - 1 / 2)) := by
  have hP1 : ∀ k : ℕ, (1 : ℂ) * n27_P x ^ (2 * k + 1) ≠ 1 := fun k h ↦ by
    have h1 : ‖n27_P x ^ (2 * k + 1)‖ < 1 := by
      rw [norm_pow]; exact pow_lt_one₀ (norm_nonneg _) (n27_p10_normP hx) (by omega)
    rw [one_mul] at h; rw [h, norm_one] at h1; exact lt_irrefl _ h1
  refine ⟨fun w hw0 hw ↦ ?_, fun w hw ↦ n27_p10_hasSum_pf2 hx hw, fun c ↦ ?_, fun c ↦ ?_⟩
  · have := n27_p10_hasSum_pf1 hx one_ne_zero hP1 hw (by rwa [div_one])
    simpa only [div_one, mul_one] using this
  · have hω : ∀ k : ℕ, cexp (2 * π * I * 0 / x) * n27_P x ^ (2 * k + 1) ≠ 1 := by
      simpa using hP1
    have := n27_Kint_eq hx c 0 (η := 0) (by norm_num) (by norm_num) (by simp) (by simp) hω
    simp only [mul_zero, zero_div, Complex.exp_zero] at this
    refine ⟨this.1, ?_⟩
    rw [this.2, n27_K]
    simp
    ring
  · exact n27_K2int_eq hx c (by norm_num) (by norm_num)

end MockTheta.N27
