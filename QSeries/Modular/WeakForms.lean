module

public import QSeries.Modular.ExpGrouping

/-!
# Weakly holomorphic modular forms and weak Jacobi forms; their expansion at the cusp `0`

Definitions (`SL(2, ℤ)` acting by `γτ = (aτ + b)/(cτ + d)`, `j(γ, τ) = cτ + d`, powers
`j(γ, τ)^k` principal (`Complex.cpow`), `e(x) = e^{2πix}`):

* `IsWeaklyHolomorphicModularForm k Γ v f`: weight `k`, finite-index `Γ ⊆ SL(2, ℤ)`, multiplier
  `v` with `|v(γ)| = 1` on `Γ`; `f` holomorphic on `ℍ`, `f(γτ) = v(γ)(cτ + d)^k f(τ)` for
  `γ ∈ Γ`, and meromorphic at every cusp: for every `σ ∈ SL(2, ℤ)`
  `(cτ + d)^{−k} f(στ) = Σ_{n ≥ n₀} c(n) e((n + κ)τ/N)` on `ℍ` (some `N ≥ 1`, `κ ∈ ℝ`).
* `IsWeakJacobiForm k m Γ v φ`: weight `k`, index `m ≥ 0`; `φ` holomorphic on `ℍ × ℂ`,
  `φ(γτ, z/(cτ + d)) = v(γ)(cτ + d)^k e(mcz²/(cτ + d)) φ(τ, z)` for `γ ∈ Γ`, the elliptic law
  `φ(τ, z + λτ + μ) = χ(λ, μ) e(−m(λ²τ + 2λz)) φ(τ, z)` with `|χ| = 1` (this allows the sign
  `(−1)^{2m(λ+μ)}` of half-integral index), and at every cusp `σ`
  `(cτ + d)^{−k} e(−mcz²/(cτ + d)) φ(στ, z/(cτ + d)) = Σ c(n, r) e((n + κ)τ/N) e((r + ρ)z)`
  with `c(n, r) = 0` unless `n ≥ n₀` and `(r + ρ)² ≤ 4m(n + κ)/N + D₀` (the weak Jacobi support
  condition `4mn − r² ≥ −D₀`; `n₀` is arbitrary, so weakly holomorphic Jacobi forms are
  included).

The series are unconditional sums (`HasSum`), i.e. absolutely convergent, as Fourier series of
holomorphic periodic functions are. The weight `k` may be any complex number (the usual case is
`k ∈ ½ℤ`); the branch of `(cτ + d)^k` only changes the coefficients by a constant factor.

Main results: at the cusp `0` (`σ = S`), for `Im τ > 0`, either `f ≡ 0` on `ℍ` or
`f(τ) = τ^{−k} Σ_j A_j e(ν_j(−1/τ))` with `A₀ ≠ 0`, `ν_j ≥ ν₀ + δ` (`j ≥ 1`, `δ > 0`) and
`Σ_j |A_j|e^{−2πν_j y} < ∞` for `y > 0` (`IsWeaklyHolomorphicModularForm.expansion_zero`); the
same for `τ ↦ φ(τ, b)` at every real `b` (`IsWeakJacobiForm.expansion_zero`).
-/

@[expose] public section

noncomputable section

open Complex Finset
open scoped Real MatrixGroups

namespace QSeries.Modular

/-- `γτ = (aτ + b)/(cτ + d)`. -/
def slMoeb (γ : SL(2, ℤ)) (τ : ℂ) : ℂ :=
  ((γ 0 0 : ℂ) * τ + (γ 0 1 : ℂ)) / ((γ 1 0 : ℂ) * τ + (γ 1 1 : ℂ))

/-- `j(γ, τ) = cτ + d`. -/
def slFac (γ : SL(2, ℤ)) (τ : ℂ) : ℂ := (γ 1 0 : ℂ) * τ + (γ 1 1 : ℂ)

/-- Weakly holomorphic modular forms of weight `k` on `Γ` with multiplier `v`. -/
structure IsWeaklyHolomorphicModularForm (k : ℂ) (Γ : Subgroup SL(2, ℤ)) (v : SL(2, ℤ) → ℂ)
    (f : ℂ → ℂ) : Prop where
  finiteIndex : Γ.FiniteIndex
  unitary : ∀ γ ∈ Γ, ‖v γ‖ = 1
  holo : DifferentiableOn ℂ f {τ | 0 < τ.im}
  transf : ∀ γ ∈ Γ, ∀ τ : ℂ, 0 < τ.im → f (slMoeb γ τ) = v γ * slFac γ τ ^ k * f τ
  cusp : ∀ σ : SL(2, ℤ), ∃ (N : ℕ) (κ : ℝ) (n₀ : ℤ) (c : ℤ → ℂ), 0 < N ∧
    (∀ n, n < n₀ → c n = 0) ∧ ∀ τ : ℂ, 0 < τ.im →
      HasSum (fun n : ℤ ↦ c n * cexp (2 * π * I * (((n + κ) / N : ℝ) : ℂ) * τ))
        (slFac σ τ ^ (-k) * f (slMoeb σ τ))

/-- Weak Jacobi forms of weight `k` and index `m` on `Γ` with multiplier `v`. -/
structure IsWeakJacobiForm (k : ℂ) (m : ℝ) (Γ : Subgroup SL(2, ℤ)) (v : SL(2, ℤ) → ℂ)
    (φ : ℂ → ℂ → ℂ) : Prop where
  index_nonneg : 0 ≤ m
  finiteIndex : Γ.FiniteIndex
  unitary : ∀ γ ∈ Γ, ‖v γ‖ = 1
  holo : DifferentiableOn ℂ (fun p : ℂ × ℂ ↦ φ p.1 p.2) {p | 0 < p.1.im}
  modular : ∀ γ ∈ Γ, ∀ τ z : ℂ, 0 < τ.im →
    φ (slMoeb γ τ) (z / slFac γ τ) =
      v γ * slFac γ τ ^ k * cexp (2 * π * I * m * (γ 1 0 : ℂ) * z ^ 2 / slFac γ τ) * φ τ z
  elliptic : ∃ χ : ℤ × ℤ → ℂ, (∀ p, ‖χ p‖ = 1) ∧ ∀ (l n : ℤ) (τ z : ℂ), 0 < τ.im →
    φ τ (z + l * τ + n) = χ (l, n) * cexp (-(2 * π * I * m * (l ^ 2 * τ + 2 * l * z))) * φ τ z
  cusp : ∀ σ : SL(2, ℤ), ∃ (N : ℕ) (κ ρ : ℝ) (n₀ : ℤ) (D₀ : ℝ) (c : ℤ × ℤ → ℂ), 0 < N ∧
    (∀ p, c p ≠ 0 → n₀ ≤ p.1 ∧ (p.2 + ρ) ^ 2 ≤ 4 * m * ((p.1 + κ) / N) + D₀) ∧
    ∀ τ z : ℂ, 0 < τ.im →
      HasSum (fun p : ℤ × ℤ ↦ c p * cexp (2 * π * I * (((p.1 + κ) / N : ℝ) : ℂ) * τ) *
          cexp (2 * π * I * ((p.2 + ρ : ℝ) : ℂ) * z))
        (slFac σ τ ^ (-k) * cexp (-(2 * π * I * m * (σ 1 0 : ℂ) * z ^ 2 / slFac σ τ)) *
          φ (slMoeb σ τ) (z / slFac σ τ))

/-! ### Sanity checks: the constant `1` -/

lemma isWeaklyHolomorphicModularForm_one :
    IsWeaklyHolomorphicModularForm 0 ⊤ (fun _ ↦ 1) fun _ ↦ 1 := by
  refine ⟨inferInstance, fun _ _ ↦ norm_one, differentiableOn_const _, fun _ _ _ _ ↦ by simp,
    fun σ ↦ ⟨1, 0, 0, fun n ↦ if n = 0 then 1 else 0, one_pos, fun n hn ↦ by simp [hn.ne],
      fun τ _ ↦ ?_⟩⟩
  convert hasSum_ite_eq (0 : ℤ) (1 : ℂ) using 1
  · funext n; split_ifs with h <;> simp [h]
  · simp

lemma isWeakJacobiForm_one : IsWeakJacobiForm 0 0 ⊤ (fun _ ↦ 1) fun _ _ ↦ 1 := by
  refine ⟨le_rfl, inferInstance, fun _ _ ↦ norm_one, differentiableOn_const _,
    fun _ _ _ _ _ ↦ by simp, ⟨fun _ ↦ 1, fun _ ↦ norm_one, fun _ _ _ _ _ ↦ by simp⟩,
    fun σ ↦ ⟨1, 0, 0, 0, 0, fun p ↦ if p = 0 then 1 else 0, one_pos, fun p hp ↦ ?_,
      fun τ z _ ↦ ?_⟩⟩
  · have : p = 0 := by by_contra h; simp [h] at hp
    subst this; simp
  · convert hasSum_ite_eq (0 : ℤ × ℤ) (1 : ℂ) using 1
    · funext p; split_ifs with h <;> simp [h]
    · simp

/-! ### The cusp `0` -/

lemma slFac_S (τ : ℂ) : slFac ModularGroup.S τ = τ := by
  simp [slFac, ModularGroup.coe_S]

lemma slMoeb_S (τ : ℂ) : slMoeb ModularGroup.S τ = -1 / τ := by
  simp [slMoeb, ModularGroup.coe_S]

lemma S_entry_one_zero : ((ModularGroup.S 1 0 : ℤ) : ℂ) = 1 := by
  simp [ModularGroup.coe_S]

/-- `(−1/τ)^k = e^{πik}τ^{−k}` on `ℍ` (principal powers). -/
lemma upper_neg_inv_cpow {τ : ℂ} (hτ : 0 < τ.im) (k : ℂ) :
    (-1 / τ) ^ k = cexp (π * I * k) * τ ^ (-k) := by
  have hτ0 : τ ≠ 0 := fun h ↦ by simp [h] at hτ
  have hne : -1 / τ ≠ 0 := div_ne_zero (by norm_num) hτ0
  have hinv : τ⁻¹.im < 0 := by
    rw [Complex.inv_im]; exact div_neg_of_neg_of_pos (by linarith) (Complex.normSq_pos.2 hτ0)
  have harg : arg (-1 / τ) = -arg τ + π := by
    rw [neg_div, one_div, Complex.arg_neg_eq_arg_add_pi_of_im_neg hinv, Complex.arg_inv]
    have : arg τ ≠ π := fun h ↦ by
      have := Complex.arg_eq_pi_iff.1 h; linarith [this.2]
    simp [this]
  have hlog : Complex.log (-1 / τ) = -Complex.log τ + π * I := by
    apply Complex.ext
    · simp only [Complex.log_re, Complex.add_re, Complex.neg_re, Complex.mul_re,
        Complex.ofReal_re, Complex.I_re, Complex.ofReal_im, Complex.I_im]
      rw [norm_div, norm_neg, norm_one, one_div, Real.log_inv]; ring
    · simp only [Complex.log_im, Complex.add_im, Complex.neg_im, Complex.mul_im,
        Complex.ofReal_re, Complex.I_re, Complex.ofReal_im, Complex.I_im, harg]
      ring
  rw [cpow_def_of_ne_zero hne, hlog, cpow_def_of_ne_zero hτ0, ← Complex.exp_add]
  congr 1; ring

lemma upper_im_neg_inv_pos {τ : ℂ} (hτ : 0 < τ.im) : 0 < (-1 / τ).im := by
  have hτ0 : τ ≠ 0 := fun h ↦ by simp [h] at hτ
  rw [neg_div, Complex.neg_im, one_div, Complex.inv_im, neg_div, neg_neg]
  exact div_pos hτ (Complex.normSq_pos.2 hτ0)

lemma neg_inv_neg_inv_self (τ : ℂ) : -1 / (-1 / τ) = τ := by
  rcases eq_or_ne τ 0 with h | h
  · simp [h]
  · field_simp

/-- From an expansion `w^{−k}F(−1/w) = Σ_i b_i e(μ_i w)` at the cusp `0` to the expansion of
`F` itself. -/
lemma expansion_of_cuspZero {ι : Type*} [Denumerable ι] {F : ℂ → ℂ} {k : ℂ} (b : ι → ℂ) (μ : ι → ℝ)
    (hsum : ∀ y : ℝ, 0 < y → Summable fun i ↦ ‖b i‖ * Real.exp (-(2 * π * μ i * y)))
    (hfin : ∀ B : ℝ, {i | b i ≠ 0 ∧ μ i ≤ B}.Finite)
    (hF : ∀ w : ℂ, 0 < w.im → w ^ (-k) * F (-1 / w) = ∑' i, b i * cexp (2 * π * I * μ i * w)) :
    (∀ τ : ℂ, 0 < τ.im → F τ = 0) ∨
    ∃ (A : ℕ → ℂ) (ν : ℕ → ℝ) (δ : ℝ), 0 < δ ∧ A 0 ≠ 0 ∧ (∀ j, j ≠ 0 → ν 0 + δ ≤ ν j) ∧
      (∀ y : ℝ, 0 < y → Summable fun j ↦ ‖A j‖ * Real.exp (-(2 * π * ν j * y))) ∧
      ∀ τ : ℂ, 0 < τ.im → F τ = τ ^ (-k) * ∑' j, A j * cexp (2 * π * I * ν j * (-1 / τ)) := by
  have key : ∀ τ : ℂ, 0 < τ.im →
      F τ = cexp (π * I * k) * τ ^ (-k) * ∑' i, b i * cexp (2 * π * I * μ i * (-1 / τ)) := by
    intro τ hτ
    have hw := upper_im_neg_inv_pos hτ
    have hw0 : -1 / τ ≠ 0 := fun h ↦ by simp [h] at hw
    rw [← hF _ hw, neg_inv_neg_inv_self, ← mul_assoc, ← upper_neg_inv_cpow hτ,
      ← cpow_add _ _ hw0, add_neg_cancel, cpow_zero, one_mul]
  rcases expSeries_group b μ hsum hfin with h | ⟨A, ν, δ, hδ, hA0, hν, hsA, hEq⟩
  · left
    intro τ hτ
    rw [key τ hτ, h _ (upper_im_neg_inv_pos hτ), mul_zero]
  · right
    refine ⟨fun j ↦ cexp (π * I * k) * A j, ν, δ, hδ,
      mul_ne_zero (Complex.exp_ne_zero _) hA0, hν, fun y hy ↦ ?_, fun τ hτ ↦ ?_⟩
    · refine ((hsA y hy).mul_left ‖cexp (π * I * k)‖).congr fun j ↦ ?_
      simp only [norm_mul]; ring
    · rw [key τ hτ, hEq _ (upper_im_neg_inv_pos hτ)]
      simp only [mul_assoc]
      rw [tsum_mul_left]
      ring

/-- **Weakly holomorphic modular forms at the cusp `0`.** -/
theorem IsWeaklyHolomorphicModularForm.expansion_zero {k : ℂ} {Γ : Subgroup SL(2, ℤ)}
    {v : SL(2, ℤ) → ℂ} {f : ℂ → ℂ} (hf : IsWeaklyHolomorphicModularForm k Γ v f) :
    (∀ τ : ℂ, 0 < τ.im → f τ = 0) ∨
    ∃ (A : ℕ → ℂ) (ν : ℕ → ℝ) (δ : ℝ), 0 < δ ∧ A 0 ≠ 0 ∧ (∀ j, j ≠ 0 → ν 0 + δ ≤ ν j) ∧
      (∀ y : ℝ, 0 < y → Summable fun j ↦ ‖A j‖ * Real.exp (-(2 * π * ν j * y))) ∧
      ∀ τ : ℂ, 0 < τ.im → f τ = τ ^ (-k) * ∑' j, A j * cexp (2 * π * I * ν j * (-1 / τ)) := by
  obtain ⟨N, κ, n₀, c, hN, hc, hS⟩ := hf.cusp ModularGroup.S
  have hN' : (0 : ℝ) < N := by exact_mod_cast hN
  refine expansion_of_cuspZero c (fun n ↦ (n + κ) / N) (fun y hy ↦ ?_) (fun B ↦ ?_) (fun w hw ↦ ?_)
  · have h := (hS (y * I) (by simpa using hy)).summable.norm
    refine h.congr fun n ↦ ?_
    rw [norm_mul, norm_cexp_two_pi_I_real_mul]; simp
  · refine (Set.finite_Icc n₀ ⌈B * N - κ⌉).subset fun n hn ↦ ?_
    obtain ⟨hn0, hnB⟩ := hn
    refine ⟨?_, ?_⟩
    · by_contra h; exact hn0 (hc n (not_le.1 h))
    · rw [div_le_iff₀ hN'] at hnB
      have : (n : ℝ) ≤ ⌈B * N - κ⌉ := (by linarith : (n : ℝ) ≤ B * N - κ).trans (Int.le_ceil _)
      exact_mod_cast this
  · have := (hS w hw).tsum_eq
    rw [slFac_S, slMoeb_S] at this
    exact this.symm

/-- **Weak Jacobi forms specialised at a real `ζ = b`, at the cusp `0`.** -/
theorem IsWeakJacobiForm.expansion_zero {k : ℂ} {m : ℝ} {Γ : Subgroup SL(2, ℤ)}
    {v : SL(2, ℤ) → ℂ} {φ : ℂ → ℂ → ℂ} (hφ : IsWeakJacobiForm k m Γ v φ) (b : ℝ) :
    (∀ τ : ℂ, 0 < τ.im → φ τ b = 0) ∨
    ∃ (A : ℕ → ℂ) (ν : ℕ → ℝ) (δ : ℝ), 0 < δ ∧ A 0 ≠ 0 ∧ (∀ j, j ≠ 0 → ν 0 + δ ≤ ν j) ∧
      (∀ y : ℝ, 0 < y → Summable fun j ↦ ‖A j‖ * Real.exp (-(2 * π * ν j * y))) ∧
      ∀ τ : ℂ, 0 < τ.im → φ τ b = τ ^ (-k) * ∑' j, A j * cexp (2 * π * I * ν j * (-1 / τ)) := by
  obtain ⟨N, κ, ρ, n₀, D₀, c, hN, hc, hS⟩ := hφ.cusp ModularGroup.S
  have hm := hφ.index_nonneg
  have hN' : (0 : ℝ) < N := by exact_mod_cast hN
  set μ : ℤ × ℤ → ℝ := fun p ↦ (p.1 + κ) / N + (p.2 + ρ) * b + m * b ^ 2
  -- the terms at `(w, bw)`
  have hterm : ∀ (p : ℤ × ℤ) (w : ℂ),
      c p * cexp (2 * π * I * (((p.1 + κ) / N : ℝ) : ℂ) * w) *
        cexp (2 * π * I * ((p.2 + ρ : ℝ) : ℂ) * (b * w)) * cexp (2 * π * I * (m * b ^ 2 : ℝ) * w)
        = c p * cexp (2 * π * I * μ p * w) := by
    intro p w
    rw [mul_assoc, mul_assoc, ← Complex.exp_add, ← Complex.exp_add]
    congr 2
    simp only [μ]; push_cast; ring
  refine expansion_of_cuspZero (F := fun τ ↦ φ τ b) c μ (fun y hy ↦ ?_) (fun B ↦ ?_) (fun w hw ↦ ?_)
  · have h := ((hS (y * I) (b * (y * I)) (by simpa using hy)).summable.norm).mul_right
      (Real.exp (-(2 * π * (m * b ^ 2) * y)))
    refine h.congr fun p ↦ ?_
    have e := norm_cexp_two_pi_I_real_mul (m * b ^ 2) (y * I)
    rw [show (↑y * I).im = y by simp] at e
    rw [← e, ← norm_mul, hterm, norm_mul, norm_cexp_two_pi_I_real_mul]; simp
  · -- finiteness below `B`
    set C := 4 * m * B + D₀
    set R := |C| + 1
    set B' := B + (R + 2 * m * |b|) * |b|
    refine ((Set.finite_Icc n₀ ⌈B' * N - κ⌉).prod
      (Set.finite_Icc ⌊-ρ - 2 * m * b - R⌋ ⌈-ρ - 2 * m * b + R⌉)).subset ?_
    rintro ⟨n, r⟩ ⟨hp0, hpB⟩
    obtain ⟨hn0, hD⟩ := hc _ hp0
    simp only at hn0 hD hpB
    simp only [μ] at hpB
    set x : ℝ := (n + κ) / N
    have hX : (r + ρ + 2 * m * b) ^ 2 ≤ C := by
      have : (r + ρ + 2 * m * b) ^ 2 = (r + ρ) ^ 2 + 4 * m * ((r + ρ) * b + m * b ^ 2) := by ring
      rw [this]
      have h1 : 4 * m * x + 4 * m * ((r + ρ) * b + m * b ^ 2) ≤ 4 * m * B := by
        have := mul_le_mul_of_nonneg_left hpB (by linarith : (0 : ℝ) ≤ 4 * m)
        linarith
      simp only [C]; linarith
    have hXa : |(r : ℝ) + ρ + 2 * m * b| ≤ R := by
      rcases le_or_gt |(r : ℝ) + ρ + 2 * m * b| 1 with h | h
      · simp only [R]; linarith [abs_nonneg C]
      · have : |(r : ℝ) + ρ + 2 * m * b| ≤ (r + ρ + 2 * m * b) ^ 2 := by
          rw [← sq_abs]; nlinarith
        simp only [R]; linarith [le_abs_self C]
    obtain ⟨hXl, hXu⟩ := abs_le.1 hXa
    have hrρ : |(r : ℝ) + ρ| ≤ R + 2 * m * |b| := by
      have : |(r : ℝ) + ρ| ≤ |(r : ℝ) + ρ + 2 * m * b| + |2 * m * b| := by
        have := abs_sub ((r : ℝ) + ρ + 2 * m * b) (2 * m * b)
        simpa using this
      rw [abs_mul, abs_of_nonneg (by linarith : (0 : ℝ) ≤ 2 * m)] at this
      linarith
    have hx : x ≤ B' := by
      have h1 : -((r + ρ) * b) ≤ |(r : ℝ) + ρ| * |b| := by
        rw [← abs_mul]; exact neg_le_abs _
      have h2 : |(r : ℝ) + ρ| * |b| ≤ (R + 2 * m * |b|) * |b| :=
        mul_le_mul_of_nonneg_right hrρ (abs_nonneg _)
      have h3 : 0 ≤ m * b ^ 2 := by positivity
      simp only [B']; linarith
    refine ⟨⟨hn0, ?_⟩, ?_, ?_⟩
    · have : (n : ℝ) ≤ B' * N - κ := by
        have := (div_le_iff₀ hN').1 hx; linarith
      exact_mod_cast this.trans (Int.le_ceil _)
    · have : (⌊-ρ - 2 * m * b - R⌋ : ℝ) ≤ r := (Int.floor_le _).trans (by linarith)
      exact_mod_cast this
    · have : (r : ℝ) ≤ ⌈-ρ - 2 * m * b + R⌉ := (by linarith : (r : ℝ) ≤ _).trans (Int.le_ceil _)
      exact_mod_cast this
  · have hw0 : w ≠ 0 := fun h ↦ by simp [h] at hw
    have h := (hS w (b * w) hw).tsum_eq
    rw [slFac_S, slMoeb_S, S_entry_one_zero, mul_div_cancel_right₀ _ hw0] at h
    have h2 : ∑' p, c p * cexp (2 * π * I * μ p * w) = cexp (2 * π * I * (m * b ^ 2 : ℝ) * w) *
        ∑' p, c p * cexp (2 * π * I * (((p.1 + κ) / N : ℝ) : ℂ) * w) *
          cexp (2 * π * I * ((p.2 + ρ : ℝ) : ℂ) * (b * w)) := by
      rw [← tsum_mul_left]
      refine tsum_congr fun p ↦ ?_
      rw [← hterm]; ring
    rw [h2, h, ← mul_assoc, ← mul_assoc]
    congr 1
    rw [mul_comm _ (w ^ (-k)), mul_assoc, ← Complex.exp_add]
    have : 2 * π * I * ((m * b ^ 2 : ℝ) : ℂ) * w + -(2 * π * I * m * 1 * (b * w) ^ 2 / w) = 0 := by
      field_simp; push_cast; ring
    rw [this, Complex.exp_zero, mul_one]

end QSeries.Modular
