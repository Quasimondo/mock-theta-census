module

public import MockTheta.N73FT106
public import MockTheta.N73FT98
public import MockTheta.N65EP74
import Mathlib.Tactic

/-!
# The `K₀`-series of Lemma P79 (iii) as Fourier series in the setting of Lemma P71

For a class `a` with `Q(a + n) ∈ κ + ℤ` and `|Q(a + n)| ≥ μ > 0` for all `n ∈ ℤ²`, the double
series `u_a(x + iy) = √y·Σ_n w(r)(−1)^{n+ν}K₀(2π|Q(r)|y)e(Q(r)x)` (`n60f_u`) is regrouped by
frequency: `u_a(x + iy) = √y·Σ_m A_m K₀(2π|m + κ|y)e((m + κ)x)` with
`A_m = Σ_{Q(a+n) = m+κ} w(r)(−1)^{n+ν}` (`n73f_A`, a finite sum, `O(√|m + κ|)`).

* `n73f_regroup`: a summable family on `ℤ²` summed fibrewise over the frequencies;
* `n73f_besselK_zero`: `besselK 0 t = K₀(t)` for real `t`;
* `n73f_hexp`, `n73f_A_zero`, `n73f_A_growth`: the hypotheses of Lemma P71 on the expansion;
* `n73f_u_diff`: `u_a` is ℝ-differentiable on the upper half-plane (termwise);
* `n73f_setting_U`: the vector `U_k` of Theorem 108 is a vector as in Lemma P71 with `s = ½`,
  `κ = (Q(a))_a`, `W = W_k` (`n73f_Setting`).
-/

@[expose] public section

open Complex Set Filter Topology QSeries.Analytic MockTheta.N65 MockTheta.N60
open scoped Real

noncomputable section

namespace MockTheta.N73

/-- A summable family on `ℤ²` with values `Q(n) ∈ κ + ℤ`, summed over the fibres
`Q(n) = m + κ`, `m ∈ ℤ`. -/
lemma n73f_regroup {Q : ℤ × ℤ → ℝ} {κ : ℝ} (hκ : ∀ n, ∃ z : ℤ, Q n = κ + z) {g : ℤ × ℤ → ℂ}
    (hg : Summable g) :
    ∑' n, g n = ∑' m : ℤ, ∑' n : {n : ℤ × ℤ // Q n = m + κ}, g n := by
  choose q hq using hκ
  let e : (Σ m : ℤ, {n : ℤ × ℤ // Q n = m + κ}) ≃ ℤ × ℤ :=
    { toFun := fun p ↦ p.2.1
      invFun := fun n ↦ ⟨q n, n, by rw [hq n]; ring⟩
      left_inv := by
        rintro ⟨m, n, hn⟩
        have h : ((q n : ℤ) : ℝ) = m := by have := (hq n).symm.trans hn; linarith
        have h' : q n = m := by exact_mod_cast h
        exact Sigma.subtype_ext h' rfl
      right_inv := fun n ↦ rfl }
  rw [← e.tsum_eq]
  exact (e.summable_iff.2 hg).tsum_sigma

/-- `besselK 0 t = K₀(t) = ∫₀^∞ e^{−t cosh u} du` for real `t`. -/
lemma n73f_besselK_zero (t : ℝ) : besselK 0 (t : ℂ) = (V209.K0 t : ℂ) := by
  have h1 : (fun u : ℝ ↦ cexp (-((t : ℂ) * Real.cosh u) + 0 * u)) =
      fun u : ℝ ↦ ((Real.exp (-t * Real.cosh |u|) : ℝ) : ℂ) := by
    funext u; rw [Real.cosh_abs]; push_cast; ring_nf
  rw [besselK, h1, integral_complex_ofReal,
    integral_comp_abs (f := fun u ↦ Real.exp (-t * Real.cosh u)), V209.K0]
  push_cast; ring

section Coset

variable {k : ℕ} {a : ℝ × ℝ} {κ μ : ℝ}

/-- `A_m = Σ_{Q(a+n) = m+κ} w(r)(−1)^{n+ν}`, the coefficient of frequency `m + κ`. -/
def n73f_A (k : ℕ) (a : ℝ × ℝ) (κ : ℝ) (m : ℤ) : ℂ :=
  ∑' n : {n : ℤ × ℤ // n60f_Q k (n60f_pt a n) = m + κ}, n65e_lW k a n

lemma n73f_term_eq (τ : ℂ) (n : ℤ × ℤ) : n60f_term k a τ n = n65e_lW k a n *
    ((V209.K0 (2 * π * |n60f_Q k (n60f_pt a n)| * τ.im) : ℂ) *
      cexp (2 * π * I * n60f_Q k (n60f_pt a n) * τ.re)) := by
  rw [n60f_term, n65e_lW]; ring

/-- **The Fourier expansion** (the hypothesis `hexp` of Lemma P71 with `s = ½`). -/
lemma n73f_hexp (hμ : 0 < μ) (ha : ∀ n, μ ≤ |n60f_Q k (n60f_pt a n)|)
    (hκ : ∀ n, ∃ z : ℤ, n60f_Q k (n60f_pt a n) = κ + z) (x y : ℝ) (hy : 0 < y) :
    n60f_u k a (x + y * I) = (Real.sqrt y : ℂ) * ∑' m : ℤ,
      n73f_A k a κ m * besselK ((1 / 2 : ℂ) - 1 / 2) ((2 * π * |(m : ℝ) + κ| * y : ℝ) : ℂ) *
        cexp (2 * π * I * (((m : ℝ) + κ : ℝ) : ℂ) * x) := by
  have him : (x + y * I).im = y := by simp
  have hre : (x + y * I).re = x := by simp
  rw [n60f_u_eq, him, n73f_regroup hκ (n60f_summable hμ ha (by rwa [him])).of_norm]
  congr 1
  refine tsum_congr fun m ↦ ?_
  rw [sub_self, n73f_besselK_zero, n73f_A, ← tsum_mul_right, ← tsum_mul_right]
  refine tsum_congr fun n ↦ ?_
  rw [n73f_term_eq, him, hre, n.2]
  ring

/-- `A_m = 0` if `m + κ = 0` (there are no such terms). -/
lemma n73f_A_zero (hμ : 0 < μ) (ha : ∀ n, μ ≤ |n60f_Q k (n60f_pt a n)|) (m : ℤ)
    (hm : (m : ℝ) + κ = 0) : n73f_A k a κ m = 0 := by
  have : IsEmpty {n : ℤ × ℤ // n60f_Q k (n60f_pt a n) = m + κ} :=
    ⟨fun ⟨n, hn⟩ ↦ by have := ha n; rw [hn, hm, abs_zero] at this; linarith⟩
  exact tsum_empty

/-- `|A_m| ≤ 2·#{n : Q(a+n) = m + κ, w ≠ 0}`. -/
lemma n73f_A_le (m : ℤ) :
    ‖n73f_A k a κ m‖ ≤ 2 * (n60f_freqSet k a (m + κ)).ncard := by
  obtain ⟨hfin, -⟩ := n60f_freqSet_card (k := k) a (m + κ)
  change ‖∑' n : ({n : ℤ × ℤ | n60f_Q k (n60f_pt a n) = m + κ} : Set (ℤ × ℤ)),
    n65e_lW k a n‖ ≤ _
  rw [tsum_subtype {n : ℤ × ℤ | n60f_Q k (n60f_pt a n) = m + κ} (n65e_lW k a),
    tsum_eq_sum (s := hfin.toFinset), Set.ncard_eq_toFinset_card _ hfin]
  · refine (norm_sum_le _ _).trans ?_
    rw [Finset.card_eq_sum_ones, Nat.cast_sum, Finset.mul_sum]
    refine Finset.sum_le_sum fun n _ ↦ ?_
    simp only [Set.indicator]
    split_ifs
    · rw [n65e_norm_lW, Nat.cast_one, mul_one]; exact n60f_w_le_two _
    · simp
  · intro n hn
    simp only [Set.Finite.mem_toFinset, n60f_freqSet, Set.mem_ofPred_eq, not_and] at hn
    simp only [Set.indicator, Set.mem_ofPred_eq]
    split_ifs with h
    · by_contra hW
      have : n60f_rhoA k (n60f_pt a n) + n60f_rhoP k (n60f_pt a n) ≠ 0 := by
        intro h0; apply hW; rw [← norm_eq_zero, n65e_norm_lW, h0]
      exact hn this h
    · rfl

/-- **The growth of the coefficients**: `|A_m| ≤ B·|m + κ|^{1/2}`. -/
lemma n73f_A_growth (hμ : 0 < μ) (ha : ∀ n, μ ≤ |n60f_Q k (n60f_pt a n)|) (m : ℤ) :
    ‖n73f_A k a κ m‖ ≤ (8 * √8 + 4 / √μ) * |(m : ℝ) + κ| ^ (1 / 2 : ℝ) := by
  obtain ⟨-, hc⟩ := n60f_freqSet_card (k := k) a (m + κ)
  have hA := n73f_A_le (k := k) (a := a) (κ := κ) m
  rw [← Real.sqrt_eq_rpow]
  set c := |(m : ℝ) + κ|
  by_cases h0 : (n60f_freqSet k a (m + κ)).ncard = 0
  · have h' : ‖n73f_A k a κ m‖ ≤ 0 := by simpa [h0] using hA
    exact h'.trans (by positivity)
  obtain ⟨n, hn⟩ := Set.nonempty_of_ncard_ne_zero h0
  have hcμ : μ ≤ c := by have := ha n; rwa [hn.2] at this
  have hsμ : 0 < √μ := Real.sqrt_pos.2 hμ
  have hsc : √μ ≤ √c := Real.sqrt_le_sqrt hcμ
  have h8 : √(8 * c) = √8 * √c := Real.sqrt_mul (by norm_num) c
  rw [h8] at hc
  have h2 : 2 ≤ 2 / √μ * √c := by
    rw [div_mul_eq_mul_div, le_div_iff₀ hsμ]; nlinarith
  calc ‖n73f_A k a κ m‖ ≤ 2 * (4 * (√8 * √c) + 2) := hA.trans (by linarith)
    _ ≤ (8 * √8 + 4 / √μ) * √c := by
        have : 4 / √μ * √c = 2 * (2 / √μ * √c) := by ring
        nlinarith

/-! ### Real differentiability -/

/-- The term `w(r)(−1)^{n+ν}·e(Q x)·√y K₀(αy)` as a function of `τ = x + iy`. -/
def n73f_f (k : ℕ) (a : ℝ × ℝ) (n : ℤ × ℤ) (τ : ℂ) : ℂ :=
  n65e_lW k a n * (n65e_lE k a n τ.re * ((sqrtK0 (n65e_lal k a n) τ.im : ℝ) : ℂ))

/-- Its derivative (a real-linear map `ℂ → ℂ`). -/
def n73f_f' (k : ℕ) (a : ℝ × ℝ) (n : ℤ × ℤ) (τ : ℂ) : ℂ →L[ℝ] ℂ :=
  n65e_lW k a n • (n65e_lE k a n τ.re • ((sqrtK0D (n65e_lal k a n) τ.im : ℝ) : ℂ) •
      (ofRealCLM.comp imCLM) +
    ((sqrtK0 (n65e_lal k a n) τ.im : ℝ) : ℂ) • (2 * π * I * n65e_lQ k a n * n65e_lE k a n τ.re) •
      (ofRealCLM.comp reCLM))

lemma n73f_hasFDerivAt_f (n : ℤ × ℤ) (hα : 0 < n65e_lal k a n) {τ : ℂ} (hτ : 0 < τ.im) :
    HasFDerivAt (n73f_f k a n) (n73f_f' k a n τ) τ := by
  have hc : HasFDerivAt (fun τ : ℂ ↦ n65e_lE k a n τ.re)
      ((2 * π * I * n65e_lQ k a n * n65e_lE k a n τ.re) • (ofRealCLM.comp reCLM)) τ := by
    have h := (n65e_hasDerivAt_lE (k := k) (a := a) n τ.re).hasFDerivAt.comp τ
      reCLM.hasFDerivAt
    refine h.congr_fderiv (ContinuousLinearMap.ext fun v ↦ ?_)
    simp [mul_comm]
  have hd : HasFDerivAt (fun τ : ℂ ↦ ((sqrtK0 (n65e_lal k a n) τ.im : ℝ) : ℂ))
      (((sqrtK0D (n65e_lal k a n) τ.im : ℝ) : ℂ) • (ofRealCLM.comp imCLM)) τ := by
    have h := ((hasDerivAt_sqrtK0 hα hτ).ofReal_comp).hasFDerivAt.comp τ imCLM.hasFDerivAt
    refine h.congr_fderiv (ContinuousLinearMap.ext fun v ↦ ?_)
    simp [mul_comm]
  have h := (hc.mul hd).const_mul (n65e_lW k a n)
  exact h

lemma n73f_norm_f'_le (n : ℤ × ℤ) (τ : ℂ) : ‖n73f_f' k a n τ‖ ≤ ‖n65e_lW k a n‖ *
    (|sqrtK0D (n65e_lal k a n) τ.im| + |sqrtK0 (n65e_lal k a n) τ.im| * n65e_lal k a n) := by
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun v ↦ ?_
  have hre := abs_re_le_norm v
  have him := abs_im_le_norm v
  simp only [n73f_f', ContinuousLinearMap.smul_apply, ContinuousLinearMap.add_apply,
    ContinuousLinearMap.comp_apply, reCLM_apply, imCLM_apply, ofRealCLM_apply, smul_eq_mul]
  rw [norm_mul, mul_assoc ‖n65e_lW k a n‖]
  refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg (n65e_lW k a n))
  refine (norm_add_le _ _).trans ?_
  simp only [norm_mul, n65e_norm_lE, norm_real, Real.norm_eq_abs, Complex.norm_ofNat,
    abs_of_pos Real.pi_pos, norm_I, mul_one, one_mul]
  have hl : n65e_lal k a n = 2 * π * |n65e_lQ k a n| := rfl
  rw [← hl]
  have p1 := abs_nonneg (sqrtK0D (n65e_lal k a n) τ.im)
  have p2 := abs_nonneg (sqrtK0 (n65e_lal k a n) τ.im)
  have p3 : 0 ≤ n65e_lal k a n := by positivity
  have h1 := mul_le_mul_of_nonneg_left him p1
  have h2 := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hre p3) p2
  nlinarith

/-- `u_a` is ℝ-differentiable on the upper half-plane. -/
lemma n73f_u_diff (hμ : 0 < μ) (ha : ∀ n, μ ≤ |n60f_Q k (n60f_pt a n)|) :
    DifferentiableOn ℝ (n60f_u k a) {z | 0 < z.im} := by
  intro τ₀ hτ₀
  simp only [Set.mem_ofPred_eq] at hτ₀
  set y₁ := τ₀.im / 2
  set y₂ := 2 * τ₀.im
  have hy₁ : 0 < y₁ := by positivity
  set s : Set ℂ := {τ | y₁ < τ.im} ∩ {τ | τ.im < y₂}
  have hs : IsOpen s := (isOpen_lt continuous_const continuous_im).inter
    (isOpen_lt continuous_im continuous_const)
  have hsc : IsPreconnected s :=
    ((convex_halfSpace_im_gt y₁).inter (convex_halfSpace_im_lt y₂)).isPreconnected
  have hτs : τ₀ ∈ s := ⟨by simp only [Set.mem_ofPred_eq, y₁]; linarith,
    by simp only [Set.mem_ofPred_eq, y₂]; linarith⟩
  have hpos : ∀ τ ∈ s, 0 < τ.im := fun τ hτ ↦ hy₁.trans hτ.1
  obtain ⟨M, hM, hMb⟩ := n65e_lkey hμ ha hy₁
  have hα : ∀ n, 0 < n65e_lal k a n := fun n ↦ by
    have := hμ.trans_le (ha n); simp only [n65e_lal]; positivity
  set C := (2 * √y₁)⁻¹ + √y₂
  have hbd : ∀ n τ, τ ∈ s → ‖n73f_f' k a n τ‖ ≤ C * M n := by
    intro n τ hτ
    have hτ1 : y₁ ≤ τ.im := hτ.1.le
    have hτ2 : τ.im ≤ y₂ := hτ.2.le
    refine (n73f_norm_f'_le n τ).trans ?_
    set α := n65e_lal k a n
    have h1 := abs_sqrtK0D_le (hα n).le hy₁ hτ1 hτ2
    have h2 := abs_sqrtK0_le (α := α) hτ2
    have hK0 := coshMoment_nonneg 0 (α * τ.im)
    have hK1 := coshMoment_nonneg 1 (α * τ.im)
    have hW := norm_nonneg (n65e_lW k a n)
    have hMn := hMb n τ.im hτ1
    have hs1 : 0 ≤ (2 * √y₁)⁻¹ := by positivity
    have hs2 : 0 ≤ √y₂ := Real.sqrt_nonneg _
    have hαα : α ≤ 1 + α ^ 2 := by nlinarith [sq_nonneg (α - 1)]
    have key : |sqrtK0D α τ.im| + |sqrtK0 α τ.im| * α ≤
        C * ((1 + α ^ 2) * (coshMoment 0 (α * τ.im) + coshMoment 1 (α * τ.im))) := by
      have e1 : |sqrtK0 α τ.im| * α ≤ √y₂ * coshMoment 0 (α * τ.im) * α :=
        mul_le_mul_of_nonneg_right h2 (hα n).le
      have hA : 0 ≤ coshMoment 0 (α * τ.im) + coshMoment 1 (α * τ.im) := by linarith
      have e2 : (2 * √y₁)⁻¹ * coshMoment 0 (α * τ.im) ≤
          (2 * √y₁)⁻¹ * ((1 + α ^ 2) * (coshMoment 0 (α * τ.im) + coshMoment 1 (α * τ.im))) := by
        refine mul_le_mul_of_nonneg_left ?_ hs1; nlinarith [sq_nonneg α]
      have e3 : α * √y₂ * coshMoment 1 (α * τ.im) + √y₂ * coshMoment 0 (α * τ.im) * α ≤
          √y₂ * ((1 + α ^ 2) * (coshMoment 0 (α * τ.im) + coshMoment 1 (α * τ.im))) := by
        have : α * (coshMoment 0 (α * τ.im) + coshMoment 1 (α * τ.im)) ≤
            (1 + α ^ 2) * (coshMoment 0 (α * τ.im) + coshMoment 1 (α * τ.im)) :=
          mul_le_mul_of_nonneg_right hαα hA
        nlinarith [mul_le_mul_of_nonneg_left this hs2]
      simp only [C]; nlinarith
    calc ‖n65e_lW k a n‖ * (|sqrtK0D α τ.im| + |sqrtK0 α τ.im| * α)
        ≤ ‖n65e_lW k a n‖ *
          (C * ((1 + α ^ 2) * (coshMoment 0 (α * τ.im) + coshMoment 1 (α * τ.im)))) :=
          mul_le_mul_of_nonneg_left key hW
      _ = C * (‖n65e_lW k a n‖ * ((1 + α ^ 2) *
          (coshMoment 0 (α * τ.im) + coshMoment 1 (α * τ.im)))) := by ring
      _ ≤ C * M n := mul_le_mul_of_nonneg_left hMn (by positivity)
  have hf0 : Summable fun n ↦ n73f_f k a n τ₀ := by
    refine (hM.mul_left (√y₂)).of_norm_bounded fun n ↦ ?_
    have hτ1 : y₁ ≤ τ₀.im := hτs.1.le
    have hb := n65e_norm_lT_le (k := k) (a := a) n τ₀.re τ₀.im
    have hMn := hMb n τ₀.im hτ1
    have e : n73f_f k a n τ₀ = n65e_lT k a n τ₀.re τ₀.im := by
      simp only [n73f_f, n65e_lT]; ring
    rw [e]
    refine hb.trans ?_
    set α := n65e_lal k a n
    have hK0 := coshMoment_nonneg 0 (α * τ₀.im)
    have hK1 := coshMoment_nonneg 1 (α * τ₀.im)
    have hW := norm_nonneg (n65e_lW k a n)
    have hsq : √τ₀.im ≤ √y₂ := Real.sqrt_le_sqrt (by simp only [y₂]; linarith)
    have : √τ₀.im * coshMoment 0 (α * τ₀.im) ≤
        √y₂ * ((1 + α ^ 2) * (coshMoment 0 (α * τ₀.im) + coshMoment 1 (α * τ₀.im))) := by
      refine mul_le_mul hsq ?_ hK0 (Real.sqrt_nonneg _); nlinarith [sq_nonneg α]
    calc ‖n65e_lW k a n‖ * (√τ₀.im * coshMoment 0 (α * τ₀.im))
        ≤ ‖n65e_lW k a n‖ *
          (√y₂ * ((1 + α ^ 2) * (coshMoment 0 (α * τ₀.im) + coshMoment 1 (α * τ₀.im)))) :=
          mul_le_mul_of_nonneg_left this hW
      _ = √y₂ * (‖n65e_lW k a n‖ * ((1 + α ^ 2) *
          (coshMoment 0 (α * τ₀.im) + coshMoment 1 (α * τ₀.im)))) := by ring
      _ ≤ √y₂ * M n := mul_le_mul_of_nonneg_left hMn (Real.sqrt_nonneg _)
  have hD := hasFDerivAt_tsum_of_isPreconnected (hM.mul_left C) hs hsc
    (fun n τ hτ ↦ n73f_hasFDerivAt_f n (hα n) (hpos τ hτ)) hbd hτs hf0 hτs
  have heq : (fun τ ↦ ∑' n, n73f_f k a n τ) =ᶠ[𝓝 τ₀] n60f_u k a := by
    filter_upwards [hs.mem_nhds hτs] with τ hτ
    conv_rhs => rw [← Complex.re_add_im τ]
    rw [n65e_u_eq]
    refine tsum_congr fun n ↦ ?_
    simp only [n73f_f, n65e_lT]; ring
  exact (hD.differentiableAt.congr_of_eventuallyEq heq.symm).differentiableWithinAt

end Coset

/-! ### The vector `U_k` -/

section Vector

variable (k : ℕ)

/-- The class `a_x = (α/(2p), β/(2p′))`, `α = 2i + 1`, `β = 2t + 1`, of `x = (i, t)`. -/
abbrev n73f_cls (x : Fin (k + 1) × Fin k) : ℝ × ℝ :=
  n60f_ev k (2 * ((x.1 : ℕ) : ℤ) + 1) (2 * ((x.2 : ℕ) : ℤ) + 1)

/-- `κ_x = Q(a_x) = α²/(8p) − β²/(8p′)`. -/
def n73f_kap (x : Fin (k + 1) × Fin k) : ℝ := n60f_Q k (n73f_cls k x)

/-- The Fourier coefficients of `U_k`. -/
def n73f_AU (x : Fin (k + 1) × Fin k) (m : ℤ) : ℂ := n73f_A k (n73f_cls k x) (n73f_kap k x) m

/-- `W_k` as a complex matrix. -/
def n73f_WC : Matrix (Fin (k + 1) × Fin k) (Fin (k + 1) × Fin k) ℂ :=
  (n73f_W k).map (fun r : ℝ ↦ (r : ℂ))

/-- `U_k` as a family of functions. -/
def n73f_UU (x : Fin (k + 1) × Fin k) (τ : ℂ) : ℂ := n73f_U k τ x

variable {k}

/-- `μ_k = 1/(4pp′)`. -/
abbrev n73f_mu (k : ℕ) : ℝ := 1 / (4 * (n60f_N1 k : ℝ) * n60f_N2 k)

lemma n73f_mu_pos : 0 < n73f_mu k := by
  have := n60f_N1_pos k; have := n60f_N2_pos k; positivity

lemma n73f_odd_x (x : Fin (k + 1) × Fin k) :
    Odd (2 * ((x.1 : ℕ) : ℤ) + 1) ∧ Odd (2 * ((x.2 : ℕ) : ℤ) + 1) := by
  have h1 := n73f_odd_nat (x.1 : ℕ); have h2 := n73f_odd_nat (x.2 : ℕ)
  push_cast at h1 h2; exact ⟨h1, h2⟩

lemma n73f_ha (x : Fin (k + 1) × Fin k) (n : ℤ × ℤ) :
    n73f_mu k ≤ |n60f_Q k (n60f_pt (n73f_cls k x) n)| :=
  n60f_Q_ge _ _ (n73f_odd_x x).1 (n73f_odd_x x).2 n

lemma n73f_hk (x : Fin (k + 1) × Fin k) (n : ℤ × ℤ) :
    ∃ z : ℤ, n60f_Q k (n60f_pt (n73f_cls k x) n) = n73f_kap k x + z :=
  n60f_Q_int _ _ (n73f_odd_x x).1 (n73f_odd_x x).2 n

lemma n73f_WC_sq : n73f_WC k * n73f_WC k = 1 := by
  have e : n73f_WC k = (n73f_W k).map Complex.ofRealHom := rfl
  rw [e, ← Matrix.map_mul, (n73f_theorem108_c k).2]
  exact Matrix.map_one _ (map_zero _) (map_one _)

/-- **`U_k` in the setting of Lemma P71** with `s = ½`: the vector of the `K₀`-series of
Theorem 108 has the Fourier expansion `u_x(x′ + iy) = √y·Σ_m A_{x,m}K₀(2π|m + κ_x|y)e((m + κ_x)x′)`
with `κ_x = Q(a_x)`, `A_{x,m} = O(√|m + κ_x|)`, `A_{x,m} = 0` if `m + κ_x = 0`, satisfies
`U_k(−1/τ) = W_k·U_k(τ)`, `W_k² = 1` (Theorem 108), and is ℝ-differentiable. -/
theorem n73f_setting_U :
    n73f_Setting (n73f_kap k) (n73f_AU k) (n73f_WC k) (n73f_UU k) where
  hW := n73f_WC_sq
  hA0 := fun x m hm ↦ n73f_A_zero n73f_mu_pos (n73f_ha x) m hm
  hgrowth := ⟨1 / 2, 8 * √8 + 4 / √(n73f_mu k), fun x m ↦
    n73f_A_growth n73f_mu_pos (n73f_ha x) m⟩
  hexp := fun x x' y hy ↦ n73f_hexp n73f_mu_pos (n73f_ha x) (n73f_hk x) x' y hy
  hmod := fun x z hz ↦ by
    have h := congrFun ((n73f_theorem108_b (k := k)).2 z hz) x
    simp only [n73f_UU, h, Matrix.mulVec, dotProduct, n73f_WC, Matrix.map_apply]
  hsmooth := fun x ↦ n73f_u_diff n73f_mu_pos (n73f_ha x)

end Vector

end MockTheta.N73
