module

public import MockTheta.N67CThm19
import Mathlib.Tactic

/-!
# v28 Theorem 19 whole: the classes of the Lemma for finite-index subgroups of `SL₂(ℤ)`

`N67CThm19` proves Theorem 19 (c) for the classes of the Lemma of v28 §1 defined through their
behaviour at the cusp `0`. Here the classes are defined as in the text:

* `n77_nn_WHF` (a): weakly holomorphic modular forms of real weight `k` for a subgroup `Γ` of
  finite index in `SL₂(ℤ)`, with a multiplier of modulus `1`: holomorphic on the upper
  half-plane, `f(γτ) = ν(γ)(cτ + d)^k f(τ)` for `γ ∈ Γ`, and meromorphic at every cusp
  (`(f|ₖσ)(τ) = e^{2πiκτ/h}·Φ(e^{2πiτ/h})` with `Φ` meromorphic at `0`, for every `σ ∈ SL₂(ℤ)`);
* `n77_nn_HMF`: harmonic weak Maass forms of real weight `k` for such `Γ` (`C²`, `Δₖ F = 0`, the
  transformation law, at most linear exponential growth at every cusp);
* `n77_nn_mock` (b): `f = F − f⁻` with `F` a harmonic weak Maass form and `f⁻` its
  non-holomorphic part `Σ_{n>0} c(n)Γ(1 − k, 4πny/h)e^{−2πinx/h}`, `c(n) = O(n^A)`
  (`N67.n67_c_nonHol`);
* (c) partial and false theta functions are `N67.n67_c_falseTheta` (defined by their series);
* `n77_nn_Mixed`: the class generated under sums and products.

`n77_nn_lemma`: all of these have modular growth at `0` (the Lemma), and `n77_nn_thm19` (tagged)
is Theorem 19 with these classes.

The key step `n77_nn_hm_growth`: for `Γ` of finite index, `S T^n S⁻¹ = (1 0; −n 1) ∈ Γ` for some
`n ≥ 1`, so `|(F|ₖS)(τ)|` is `n`-periodic in `Re τ`; with continuity on a compact box and the
growth at the cusp `0` this gives `|F(x)| ≤ C|x|^{−k}e^{c·Im(−1/x)}` for `Im(−1/x) ≥ δ`.
-/

@[expose] public section

open Complex Filter Topology Set Matrix
open scoped Real MatrixGroups

noncomputable section

namespace MockTheta.N77

open MockTheta.N21 MockTheta.N62 MockTheta.N67 MockTheta.V189 MockTheta.Z9 MockTheta.N53
open QSeries.Modular QSeries.Analytic

/-! ### Definitions -/

/-- The Möbius action `στ = (aτ + b)/(cτ + d)` of `σ ∈ SL₂(ℤ)` on `ℂ`. -/
def n77_nn_mob (σ : SL(2, ℤ)) (τ : ℂ) : ℂ :=
  (((σ : Matrix (Fin 2) (Fin 2) ℤ) 0 0 : ℂ) * τ + ((σ : Matrix (Fin 2) (Fin 2) ℤ) 0 1 : ℂ)) /
    (((σ : Matrix (Fin 2) (Fin 2) ℤ) 1 0 : ℂ) * τ + ((σ : Matrix (Fin 2) (Fin 2) ℤ) 1 1 : ℂ))

/-- The automorphy factor `cτ + d` of `σ ∈ SL₂(ℤ)`. -/
def n77_nn_j (σ : SL(2, ℤ)) (τ : ℂ) : ℂ :=
  ((σ : Matrix (Fin 2) (Fin 2) ℤ) 1 0 : ℂ) * τ + ((σ : Matrix (Fin 2) (Fin 2) ℤ) 1 1 : ℂ)

/-- The slash operator of real weight `k`: `(f|ₖσ)(τ) = (cτ + d)^{−k}·f(στ)` (principal branch). -/
def n77_nn_slash (k : ℝ) (σ : SL(2, ℤ)) (f : ℂ → ℂ) (τ : ℂ) : ℂ :=
  n77_nn_j σ τ ^ (-(k : ℂ)) * f (n77_nn_mob σ τ)

/-- The transformation law of weight `k` under `Γ` with a multiplier `ν` of modulus `1`:
`f(γτ) = ν(γ)·(cτ + d)^k·f(τ)` for `γ ∈ Γ` and `Im τ > 0`. -/
def n77_nn_transf (Γ : Subgroup SL(2, ℤ)) (k : ℝ) (f : ℂ → ℂ) : Prop :=
  ∃ ν : SL(2, ℤ) → ℂ, ∀ γ ∈ Γ, ‖ν γ‖ = 1 ∧
    ∀ τ : ℂ, 0 < τ.im → f (n77_nn_mob γ τ) = ν γ * n77_nn_j γ τ ^ (k : ℂ) * f τ

/-- Meromorphic at every cusp: for every `σ ∈ SL₂(ℤ)` there are a width `h > 0`, an offset `κ`
and `Φ`, holomorphic on `0 < |q| < 1` and meromorphic at `q = 0`, with
`(f|ₖσ)(τ) = e^{2πiκτ/h}·Φ(e^{2πiτ/h})` on the upper half-plane. -/
def n77_nn_merCusps (k : ℝ) (f : ℂ → ℂ) : Prop :=
  ∀ σ : SL(2, ℤ), ∃ (h κ : ℝ) (Φ : ℂ → ℂ), 0 < h ∧
    DifferentiableOn ℂ Φ (Metric.ball 0 1 \ {0}) ∧ MeromorphicAt Φ 0 ∧
    ∀ τ : ℂ, 0 < τ.im →
      n77_nn_slash k σ f τ = cexp (2 * π * I * κ * τ / h) * Φ (cexp (2 * π * I * τ / h))

/-- At most linear exponential growth at every cusp: for every `σ ∈ SL₂(ℤ)` there are `C`, `c`,
`y₀` with `|(f|ₖσ)(τ)| ≤ C·e^{c·Im τ}` for `Im τ ≥ y₀`. -/
def n77_nn_cuspGrowth (k : ℝ) (f : ℂ → ℂ) : Prop :=
  ∀ σ : SL(2, ℤ), ∃ C c y₀ : ℝ, ∀ τ : ℂ, 0 < τ.im → y₀ ≤ τ.im →
    ‖n77_nn_slash k σ f τ‖ ≤ C * Real.exp (c * τ.im)

/-- **(a)** Weakly holomorphic modular forms of real weight `k` for a subgroup of finite index
in `SL₂(ℤ)` with a multiplier of modulus `1`. -/
def n77_nn_WHF (f : ℂ → ℂ) : Prop :=
  ∃ (Γ : Subgroup SL(2, ℤ)) (k : ℝ), Γ.FiniteIndex ∧ DifferentiableOn ℂ f {τ | 0 < τ.im} ∧
    n77_nn_transf Γ k f ∧ n77_nn_merCusps k f

/-- `∂F/∂x` (real derivative in the direction `1`). -/
def n77_nn_dx (F : ℂ → ℂ) (τ : ℂ) : ℂ := fderiv ℝ F τ 1

/-- `∂F/∂y` (real derivative in the direction `i`). -/
def n77_nn_dy (F : ℂ → ℂ) (τ : ℂ) : ℂ := fderiv ℝ F τ I

/-- The weight `k` hyperbolic Laplacian
`Δₖ = −y²(∂²/∂x² + ∂²/∂y²) + iky(∂/∂x + i∂/∂y)`. -/
def n77_nn_lap (k : ℝ) (F : ℂ → ℂ) (τ : ℂ) : ℂ :=
  -((τ.im : ℂ) ^ 2) * (n77_nn_dx (n77_nn_dx F) τ + n77_nn_dy (n77_nn_dy F) τ) +
    I * k * τ.im * (n77_nn_dx F τ + I * n77_nn_dy F τ)

/-- Harmonic weak Maass forms of real weight `k` for a subgroup of finite index in `SL₂(ℤ)` with
a multiplier of modulus `1`: `C²` on the upper half-plane, `Δₖ F = 0`, the transformation law,
and at most linear exponential growth at every cusp. -/
def n77_nn_HMF (F : ℂ → ℂ) : Prop :=
  ∃ (Γ : Subgroup SL(2, ℤ)) (k : ℝ), Γ.FiniteIndex ∧ ContDiffOn ℝ 2 F {τ | 0 < τ.im} ∧
    (∀ τ : ℂ, 0 < τ.im → n77_nn_lap k F τ = 0) ∧ n77_nn_transf Γ k F ∧ n77_nn_cuspGrowth k F

/-- **(b)** Mock modular forms: `f = F − f⁻` on the upper half-plane with `F` a harmonic weak
Maass form and `f⁻ = Σ_{n>0} c(n)·Γ(1 − k, 4πny/h)·e^{−2πinx/h}`, `c(n) = O(n^A)`. -/
def n77_nn_mock (f : ℂ → ℂ) : Prop :=
  ∃ F fm : ℂ → ℂ, n77_nn_HMF F ∧ n67_c_nonHol fm ∧ ∀ x : ℂ, 0 < x.im → f x = F x - fm x

/-- The class generated by (a), (b), (c) under sums and products (mixed mock modular forms), up
to equality on the upper half-plane. -/
inductive n77_nn_Mixed : (ℂ → ℂ) → Prop
  | wh {f : ℂ → ℂ} : n77_nn_WHF f → n77_nn_Mixed f
  | mock {f : ℂ → ℂ} : n77_nn_mock f → n77_nn_Mixed f
  | theta {f : ℂ → ℂ} : n67_c_falseTheta f → n77_nn_Mixed f
  | add {f g : ℂ → ℂ} : n77_nn_Mixed f → n77_nn_Mixed g → n77_nn_Mixed fun x ↦ f x + g x
  | mul {f g : ℂ → ℂ} : n77_nn_Mixed f → n77_nn_Mixed g → n77_nn_Mixed fun x ↦ f x * g x
  | congr {f g : ℂ → ℂ} : n77_nn_Mixed f → (∀ x : ℂ, 0 < x.im → g x = f x) → n77_nn_Mixed g

/-! ### Meromorphic at the cusps gives linear exponential growth -/

lemma n77_nn_norm_cexp (w h : ℝ) (τ : ℂ) :
    ‖cexp (2 * π * I * (w : ℂ) * τ / h)‖ = Real.exp (-(2 * π * w * τ.im / h)) := by
  rw [Complex.norm_exp, n67_c_re_aux]

lemma n77_nn_mer_growth {k : ℝ} {f : ℂ → ℂ} (hf : n77_nn_merCusps k f) :
    n77_nn_cuspGrowth k f := by
  intro σ
  obtain ⟨h, κ, Φ, hh, -, ⟨n, hn⟩, hfx⟩ := hf σ
  set ψ : ℂ → ℂ := fun z ↦ (z - 0) ^ n • Φ z
  have hc : ContinuousAt ψ 0 := hn.continuousAt
  obtain ⟨r, hr, hball⟩ := Metric.continuousAt_iff.1 hc 1 one_pos
  set B := ‖ψ 0‖ + 1
  set y₀ := h * (1 + |Real.log r|) / (2 * π)
  have hpi := Real.pi_pos
  refine ⟨B, 2 * π * (n - κ) / h, y₀, fun τ hτ hy ↦ ?_⟩
  set q := cexp (2 * π * I * τ / h)
  have hq : ‖q‖ = Real.exp (-(2 * π * τ.im / h)) := by
    have := n77_nn_norm_cexp 1 h τ
    simp only [ofReal_one, mul_one] at this
    exact this
  have hq0 : q ≠ 0 := Complex.exp_ne_zero _
  have hqr : ‖q‖ < r := by
    rw [hq]
    have h1 : -(2 * π * τ.im / h) ≤ -(1 + |Real.log r|) := by
      have : 2 * π * y₀ / h = 1 + |Real.log r| := by
        simp only [y₀]; field_simp
      rw [neg_le_neg_iff, ← this]
      gcongr
    calc Real.exp (-(2 * π * τ.im / h)) ≤ Real.exp (-(1 + |Real.log r|)) := Real.exp_le_exp.2 h1
      _ < Real.exp (Real.log r) := by
          apply Real.exp_lt_exp.2; linarith [neg_abs_le (Real.log r)]
      _ = r := Real.exp_log hr
  have hψ : ‖ψ q‖ ≤ B := by
    have := hball (x := q) (by simpa using hqr)
    have h2 := norm_sub_norm_le (ψ q) (ψ 0)
    simp only [dist_eq_norm] at this
    simp only [B]; linarith
  have hΦ : ‖Φ q‖ = ‖ψ q‖ / ‖q‖ ^ n := by
    simp only [ψ, sub_zero, smul_eq_mul, norm_mul, norm_pow]
    field_simp
  have hqn : ‖q‖ ^ n = Real.exp (-(2 * π * n * τ.im / h)) := by
    rw [hq, ← Real.exp_nat_mul]; congr 1; ring
  rw [hfx τ hτ, norm_mul, n77_nn_norm_cexp, hΦ, hqn]
  have hE := Real.exp_pos (-(2 * π * n * τ.im / h))
  refine (mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right hψ hE.le)
    (Real.exp_pos _).le).trans (le_of_eq ?_)
  rw [div_eq_mul_inv B, ← Real.exp_neg, mul_left_comm, ← Real.exp_add]; congr 2; ring

/-! ### Periodicity at the cusp `0` for finite-index subgroups -/

/-- `L = S T S⁻¹ = (1 0; −1 1)`. -/
def n77_nn_L : SL(2, ℤ) := ⟨!![1, 0; -1, 1], by simp [Matrix.det_fin_two]⟩

lemma n77_nn_L_pow (n : ℕ) :
    ((n77_nn_L ^ n : SL(2, ℤ)) : Matrix (Fin 2) (Fin 2) ℤ) = !![1, 0; -(n : ℤ), 1] := by
  induction n with
  | zero => ext i j; fin_cases i <;> fin_cases j <;> rfl
  | succ n ih =>
    rw [pow_succ, Matrix.SpecialLinearGroup.coe_mul, ih]
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [n77_nn_L, Matrix.mul_apply, Fin.sum_univ_two] <;> ring

lemma n77_nn_im_inv {τ : ℂ} (hτ : 0 < τ.im) : 0 < (-1 / τ).im := by
  have hτ0 : τ ≠ 0 := fun h ↦ by simp [h] at hτ
  rw [neg_div, neg_im, div_im, one_im, one_re, zero_mul, zero_div, zero_sub, one_mul, neg_neg]
  exact div_pos hτ (Complex.normSq_pos.2 hτ0)

/-- `|(F|ₖS)(τ)| = |τ|^{−k}·|F(−1/τ)|`. -/
lemma n77_nn_slash_S (k : ℝ) (F : ℂ → ℂ) (τ : ℂ) :
    ‖n77_nn_slash k ModularGroup.S F τ‖ = ‖τ‖ ^ (-k) * ‖F (-1 / τ)‖ := by
  have h1 : n77_nn_j ModularGroup.S τ = τ := by simp [n77_nn_j, ModularGroup.coe_S]
  have h2 : n77_nn_mob ModularGroup.S τ = -1 / τ := by simp [n77_nn_mob, ModularGroup.coe_S]
  rw [n77_nn_slash, h1, h2, norm_mul, show -(k : ℂ) = ((-k : ℝ) : ℂ) by push_cast; ring,
    Complex.norm_cpow_real]

/-- The periodicity: `|(F|ₖS)(τ + n)| = |(F|ₖS)(τ)|` when `Lⁿ ∈ Γ`. -/
lemma n77_nn_period {Γ : Subgroup SL(2, ℤ)} {k : ℝ} {F : ℂ → ℂ} (hT : n77_nn_transf Γ k F)
    {n : ℕ} (hn : n77_nn_L ^ n ∈ Γ) {τ : ℂ} (hτ : 0 < τ.im) :
    ‖τ + n‖ ^ (-k) * ‖F (-1 / (τ + n))‖ = ‖τ‖ ^ (-k) * ‖F (-1 / τ)‖ := by
  obtain ⟨ν, hν⟩ := hT
  obtain ⟨hν1, hlaw⟩ := hν _ hn
  have hτ0 : τ ≠ 0 := fun h ↦ by simp [h] at hτ
  have hτn : τ + n ≠ 0 := fun h ↦ by
    have := congrArg Complex.im h; simp at this; linarith
  have hx := n77_nn_im_inv hτ
  have hmob : n77_nn_mob (n77_nn_L ^ n) (-1 / τ) = -1 / (τ + n) := by
    rw [n77_nn_mob, n77_nn_L_pow]; simp; field_simp
    have := mul_inv_cancel₀ hτn
    linear_combination -this
  have hj : n77_nn_j (n77_nn_L ^ n) (-1 / τ) = (τ + n) / τ := by
    rw [n77_nn_j, n77_nn_L_pow]; simp; field_simp; ring
  have h := hlaw _ hx
  rw [hmob, hj] at h
  rw [h, norm_mul, norm_mul, hν1, one_mul, Complex.norm_cpow_real, norm_div,
    Real.div_rpow (norm_nonneg _) (norm_nonneg _), Real.rpow_neg (norm_nonneg _),
    Real.rpow_neg (norm_nonneg _)]
  have a1 : 0 < ‖τ + n‖ ^ k := Real.rpow_pos_of_pos (norm_pos_iff.2 hτn) _
  have a2 : 0 < ‖τ‖ ^ k := Real.rpow_pos_of_pos (norm_pos_iff.2 hτ0) _
  field_simp

lemma n77_nn_period_int {Γ : Subgroup SL(2, ℤ)} {k : ℝ} {F : ℂ → ℂ} (hT : n77_nn_transf Γ k F)
    {n : ℕ} (hn : n77_nn_L ^ n ∈ Γ) (m : ℤ) {τ : ℂ} (hτ : 0 < τ.im) :
    ‖τ + m * n‖ ^ (-k) * ‖F (-1 / (τ + m * n))‖ = ‖τ‖ ^ (-k) * ‖F (-1 / τ)‖ := by
  have hnat : ∀ (j : ℕ) (σ : ℂ), 0 < σ.im →
      ‖σ + j * n‖ ^ (-k) * ‖F (-1 / (σ + j * n))‖ = ‖σ‖ ^ (-k) * ‖F (-1 / σ)‖ := by
    intro j
    induction j with
    | zero => intro σ _; simp
    | succ j ih =>
      intro σ hσ
      have hσ' : 0 < (σ + j * n).im := by simpa using hσ
      have e : σ + ((j + 1 : ℕ) : ℂ) * n = (σ + j * n) + n := by push_cast; ring
      rw [e, n77_nn_period hT hn hσ', ih σ hσ]
  rcases Int.eq_nat_or_neg m with ⟨j, rfl | rfl⟩
  · exact_mod_cast hnat j τ hτ
  · have hσ : 0 < (τ - j * n).im := by simpa using hτ
    have h := hnat j _ hσ
    rw [sub_add_cancel] at h
    have e : τ + ((-(j : ℤ) : ℤ) : ℂ) * n = τ - j * n := by push_cast; ring
    rw [e]; exact h.symm

/-- **The growth at the cusp `0`**: for `Γ` of finite index, a function continuous on the upper
half-plane with the transformation law and growth `|(F|ₖS)(τ)| ≤ C·e^{c·Im τ}` for `Im τ ≥ y₀`
satisfies `N67.n67_c_HMgrowth`. -/
theorem n77_nn_hm_growth {Γ : Subgroup SL(2, ℤ)} {k : ℝ} {F : ℂ → ℂ} (hΓ : Γ.FiniteIndex)
    (hcont : ContinuousOn F {τ | 0 < τ.im}) (hT : n77_nn_transf Γ k F)
    (hG : ∃ C c y₀ : ℝ, ∀ τ : ℂ, 0 < τ.im → y₀ ≤ τ.im →
      ‖n77_nn_slash k ModularGroup.S F τ‖ ≤ C * Real.exp (c * τ.im)) :
    n67_c_HMgrowth F := by
  obtain ⟨C, c, y₀, hC⟩ := hG
  obtain ⟨n, hn0, -, hn⟩ := Subgroup.exists_pow_mem_of_index_ne_zero hΓ.index_ne_zero n77_nn_L
  set g : ℂ → ℝ := fun τ ↦ ‖τ‖ ^ (-k) * ‖F (-1 / τ)‖
  refine ⟨k, max c 0, fun δ hδ ↦ ?_⟩
  set Y := max δ y₀
  set K : Set (ℝ × ℝ) := Icc 0 (n : ℝ) ×ˢ Icc δ Y
  have hK : IsCompact K := isCompact_Icc.prod isCompact_Icc
  set e : ℝ × ℝ → ℂ := fun p ↦ (p.1 : ℂ) + p.2 * I
  have hgc : ContinuousOn (fun p ↦ g (e p)) K := by
    have he : Continuous e := by fun_prop
    have him : ∀ p ∈ K, 0 < (e p).im := fun p hp ↦ by
      simp only [e, add_im, ofReal_im, mul_im, ofReal_re, I_im, I_re, mul_zero, zero_add,
        mul_one]
      linarith [hp.2.1]
    have hne : ∀ p ∈ K, e p ≠ 0 := fun p hp h ↦ by
      have := him p hp; rw [h] at this; simp at this
    refine ContinuousOn.mul ?_ ?_
    · exact (he.norm.continuousOn).rpow_const fun p hp ↦ Or.inl (norm_ne_zero_iff.2 (hne p hp))
    · refine (hcont.comp (ContinuousOn.div continuousOn_const he.continuousOn hne) ?_).norm
      intro p hp; exact n77_nn_im_inv (him p hp)
  obtain ⟨M, hM⟩ := hK.exists_bound_of_continuousOn hgc
  refine ⟨max M |C|, fun x hx hδx ↦ ?_⟩
  set τ := -1 / x
  have hτ : 0 < τ.im := lt_of_lt_of_le hδ hδx
  have hx0 : x ≠ 0 := fun h ↦ by simp [h] at hx
  have hxτ : -1 / τ = x := by simp only [τ]; field_simp
  have hnorm : ‖F x‖ = ‖x‖ ^ (-k) * g τ := by
    simp only [g, hxτ, τ, norm_div, norm_neg, norm_one]
    have : 0 < ‖x‖ ^ k := Real.rpow_pos_of_pos (norm_pos_iff.2 hx0) _
    rw [Real.div_rpow zero_le_one (norm_nonneg _), Real.one_rpow, Real.rpow_neg (norm_nonneg _)]
    field_simp
  have hgτ : g τ ≤ max M |C| * Real.exp (max c 0 * τ.im) := by
    have hE : 1 ≤ Real.exp (max c 0 * τ.im) :=
      Real.one_le_exp (mul_nonneg (le_max_right _ _) hτ.le)
    rcases le_or_gt y₀ τ.im with hy | hy
    · have h1 := hC τ hτ hy
      rw [n77_nn_slash_S] at h1
      refine h1.trans ?_
      have : Real.exp (c * τ.im) ≤ Real.exp (max c 0 * τ.im) :=
        Real.exp_le_exp.2 (mul_le_mul_of_nonneg_right (le_max_left _ _) hτ.le)
      calc C * Real.exp (c * τ.im) ≤ |C| * Real.exp (c * τ.im) := by
            gcongr; exact le_abs_self C
        _ ≤ |C| * Real.exp (max c 0 * τ.im) := by gcongr
        _ ≤ max M |C| * Real.exp (max c 0 * τ.im) := by gcongr; exact le_max_right _ _
    · have hnpos : (0 : ℝ) < n := by exact_mod_cast hn0
      set m : ℤ := ⌊τ.re / n⌋
      set τ' := τ + (-m : ℤ) * (n : ℂ)
      have hτ'i : τ'.im = τ.im := by simp [τ']
      have hτ'r : τ'.re = τ.re - m * n := by simp [τ']; ring
      have hp : (τ'.re, τ'.im) ∈ K := by
        refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩
        · rw [hτ'r]
          have := Int.floor_le (τ.re / n)
          rw [le_div_iff₀ hnpos] at this; simp only [m]; linarith
        · rw [hτ'r]
          have := Int.lt_floor_add_one (τ.re / n)
          rw [div_lt_iff₀ hnpos] at this; simp only [m]; nlinarith
        · rw [hτ'i]; exact hδx
        · rw [hτ'i]; exact hy.le.trans (le_max_right _ _)
      have h1 := hM _ hp
      have hep : e (τ'.re, τ'.im) = τ' := by simp [e, Complex.re_add_im]
      rw [hep, Real.norm_eq_abs] at h1
      have hgg : g τ' = g τ := n77_nn_period_int hT hn (-m) hτ
      rw [hgg] at h1
      calc g τ ≤ M := (le_abs_self _).trans h1
        _ ≤ max M |C| := le_max_left _ _
        _ ≤ max M |C| * Real.exp (max c 0 * τ.im) := le_mul_of_one_le_right
            ((le_max_right _ _).trans' (abs_nonneg C)) hE
  rw [hnorm]
  have hxk : 0 ≤ ‖x‖ ^ (-k) := Real.rpow_nonneg (norm_nonneg _) _
  calc ‖x‖ ^ (-k) * g τ ≤ ‖x‖ ^ (-k) * (max M |C| * Real.exp (max c 0 * τ.im)) := by gcongr
    _ = max M |C| * ‖x‖ ^ (-k) * Real.exp (max c 0 * τ.im) := by ring

/-! ### The Lemma -/

/-- (a) of the Lemma for weakly holomorphic modular forms of finite-index subgroups. -/
theorem n77_nn_whf_mg {f : ℂ → ℂ} (hf : n77_nn_WHF f) : n67_c_modGrowth f := by
  obtain ⟨Γ, k, hΓ, hd, hT, hm⟩ := hf
  exact n67_c_hm_mg (n77_nn_hm_growth hΓ hd.continuousOn hT (n77_nn_mer_growth hm _))

/-- Harmonic weak Maass forms of finite-index subgroups have modular growth at `0`. -/
theorem n77_nn_hmf_mg {F : ℂ → ℂ} (hF : n77_nn_HMF F) : n67_c_modGrowth F := by
  obtain ⟨Γ, k, hΓ, hd, -, hT, hg⟩ := hF
  exact n67_c_hm_mg (n77_nn_hm_growth hΓ hd.continuousOn hT (hg _))

/-- (b) of the Lemma. -/
theorem n77_nn_mock_mg {f : ℂ → ℂ} (hf : n77_nn_mock f) : n67_c_modGrowth f := by
  obtain ⟨F, fm, hF, hfm, hfx⟩ := hf
  refine n67_c_mg_congr (n67_c_mg_add (n77_nn_hmf_mg hF) (n67_c_mg_neg (n67_c_nonHol_mg hfm)))
    fun x hx ↦ ?_
  rw [hfx x hx, sub_eq_add_neg]

/-- **The Lemma of v28 §1** with the classes defined as in the text: weakly holomorphic modular
forms and mock modular forms (harmonic weak Maass forms minus their non-holomorphic parts) of real
weight for subgroups of finite index in `SL₂(ℤ)` with multipliers of modulus `1`, partial and
false theta functions, and finite sums of products of these have modular growth at `0`. -/
theorem n77_nn_lemma {f : ℂ → ℂ} (hf : n77_nn_Mixed f) : n67_c_modGrowth f := by
  induction hf with
  | wh h => exact n77_nn_whf_mg h
  | mock h => exact n77_nn_mock_mg h
  | theta h => exact n67_c_theta_mg h
  | add _ _ h1 h2 => exact n67_c_mg_add h1 h2
  | mul _ _ h1 h2 => exact n67_c_mg_mul h1 h2
  | congr _ hfg h => exact n67_c_mg_congr h hfg

/-! ### Theorem 19 -/

/-- **v28 Theorem 19**: (a) for `0 < ε ≤ 10°`,
`|ψ₁*|, |ψ₀*| = A·|t|^{−1/2}·e^{λ₁(ε)/|t|}·(1 + o(1))` along `arg x = ε`; (b) for
`0 < ε ≤ 2.5°`, `|f₁*|, |f₀*| = 2A·|t|^{−1/2}·e^{λ₂(ε)/|t|}·(1 + o(1))`; (c) none of the four
functions has modular growth at `0`, so none is a weakly holomorphic modular form, a mock modular
form, a false theta function or a finite sum of products of these, of any weight and level.

Scope: `ψ₁* = n21_F q (−1)`, `ψ₀* = q·n21_F q (−q)`, `f₁* = n21_Fc q (−1)`,
`f₀* = n21_Fc q (−q⁻¹)` as functions of `x` (`q = e(x)`), `1 + o(1)` the limit of the ratio as
`r = |x| → 0⁺` (`N62.n62_u_thm19`); in (c) the classes are those of the Lemma for subgroups of
finite index in `SL₂(ℤ)` (`n77_nn_Mixed`; weight real, multiplier any function of modulus `1`
on `Γ`, weakly holomorphic = holomorphic and meromorphic at every cusp, harmonic weak Maass
forms with linear exponential growth at every cusp, `f⁻` with `c(n) = O(n^A)`); the multiplier
need not satisfy the cocycle relation and the weights of `F` and `f⁻` are independent, which only
enlarges the classes and so strengthens (c). Nothing of the statement is left unformalised.
[formalises: v28 Theorem 19] -/
theorem n77_nn_thm19 :
    (∀ ε : ℝ, 0 < ε →
      (ε ≤ π / 18 →
        Tendsto (fun r : ℝ ↦ ‖n21_F (qOf (r * cexp (ε * I))) (-1)‖ /
          (n62_A * (2 * π * r) ^ (-(1 / 2) : ℝ) *
            Real.exp ((Cl2 (π / 3) * Real.cos ε - π ^ 2 / 3 * Real.sin ε) / (2 * π * r))))
          (𝓝[>] 0) (𝓝 1) ∧
        Tendsto (fun r : ℝ ↦ ‖qOf (r * cexp (ε * I)) *
            n21_F (qOf (r * cexp (ε * I))) (-qOf (r * cexp (ε * I)))‖ /
          (n62_A * (2 * π * r) ^ (-(1 / 2) : ℝ) *
            Real.exp ((Cl2 (π / 3) * Real.cos ε - π ^ 2 / 3 * Real.sin ε) / (2 * π * r))))
          (𝓝[>] 0) (𝓝 1)) ∧
      (ε ≤ π / 72 →
        Tendsto (fun r : ℝ ↦ ‖n21_Fc (qOf (r * cexp (ε * I))) (-1)‖ /
          (2 * n62_A * (2 * π * r) ^ (-(1 / 2) : ℝ) *
            Real.exp ((Cl2 (π / 3) * Real.cos ε - 7 * π ^ 2 / 3 * Real.sin ε) / (2 * π * r))))
          (𝓝[>] 0) (𝓝 1) ∧
        Tendsto (fun r : ℝ ↦ ‖n21_Fc (qOf (r * cexp (ε * I))) (-(qOf (r * cexp (ε * I)))⁻¹)‖ /
          (2 * n62_A * (2 * π * r) ^ (-(1 / 2) : ℝ) *
            Real.exp ((Cl2 (π / 3) * Real.cos ε - 7 * π ^ 2 / 3 * Real.sin ε) / (2 * π * r))))
          (𝓝[>] 0) (𝓝 1))) ∧
      (¬ n67_c_modGrowth (fun x ↦ n21_F (qOf x) (-1)) ∧
        ¬ n77_nn_Mixed (fun x ↦ n21_F (qOf x) (-1))) ∧
      (¬ n67_c_modGrowth (fun x ↦ qOf x * n21_F (qOf x) (-qOf x)) ∧
        ¬ n77_nn_Mixed (fun x ↦ qOf x * n21_F (qOf x) (-qOf x))) ∧
      (¬ n67_c_modGrowth (fun x ↦ n21_Fc (qOf x) (-1)) ∧
        ¬ n77_nn_Mixed (fun x ↦ n21_Fc (qOf x) (-1))) ∧
      (¬ n67_c_modGrowth (fun x ↦ n21_Fc (qOf x) (-(qOf x)⁻¹)) ∧
        ¬ n77_nn_Mixed (fun x ↦ n21_Fc (qOf x) (-(qOf x)⁻¹))) := by
  obtain ⟨⟨h1, -⟩, ⟨h2, -⟩, ⟨h3, -⟩, ⟨h4, -⟩⟩ := n67_c_thm19c
  exact ⟨fun _ h0 ↦ n62_u_thm19 h0, ⟨h1, fun h ↦ h1 (n77_nn_lemma h)⟩,
    ⟨h2, fun h ↦ h2 (n77_nn_lemma h)⟩, ⟨h3, fun h ↦ h3 (n77_nn_lemma h)⟩,
    ⟨h4, fun h ↦ h4 (n77_nn_lemma h)⟩⟩

end MockTheta.N77
