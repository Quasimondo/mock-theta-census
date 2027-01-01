module

public import MockTheta.N77U2C150
public import QSeries.Modular.WeakForms
import Mathlib.Tactic

/-!
# v282 Corollary 150: `𝓑(e^{2πia}; q)` is not modular and not a Jacobi specialisation

For every `a ∈ (0, 1)`, `τ ↦ 𝓑(e^{2πia}; e^{2πiτ})` is not `q^α` times a weakly holomorphic
modular form (`IsWeaklyHolomorphicModularForm`: any weight, finite-index `Γ′`, unitary
multiplier) and not `q^α` times the specialisation `ζ = a` of a weak Jacobi form
(`IsWeakJacobiForm`); neither `𝓑(e^{2πiζ}; e^{2πiτ})` nor `B₀(e^{2πiζ}; e^{2πiτ})` is a weak
Jacobi form. Route: at the cusp `0` such a function is `≡ 0` or has an expansion
`τ^{−k}Σ_j A_j e^{2πiν_j(−1/τ)}` with a leading term and a gap (`QSeries.Modular`,
`*.expansion_zero`), i.e. lies in `n77_u2_SExp`; both have a ray slope independent of the ray,
while the slope of `𝓑` is strictly monotone by Theorem 325 (as in `n77_u2_BB_not_SExp`).
-/

@[expose] public section

open Complex Filter Topology Set
open scoped Real MatrixGroups

noncomputable section

namespace MockTheta.N77

open MockTheta.N21 MockTheta.N46 MockTheta.N53 MockTheta.V189 QSeries.Modular

/-- `g` has the same ray slope `lim (2πr/sin ε)·log|g(re^{iε})|` on every ray `0 < ε < π`. -/
def n77_u8_ConstSlope (g : ℂ → ℂ) : Prop :=
  ∃ L : ℝ, ∀ ε : ℝ, 0 < ε → ε < π →
    Tendsto (fun r : ℝ ↦ 2 * π * r / Real.sin ε * Real.log ‖g ((r : ℂ) * cexp (ε * I))‖)
      (𝓝[>] 0) (𝓝 L)

lemma n77_u8_slope_of_zero {g : ℂ → ℂ} (h : ∀ τ : ℂ, 0 < τ.im → g τ = 0) :
    n77_u8_ConstSlope g := by
  refine ⟨0, fun ε h0 h1 ↦ tendsto_const_nhds.congr' ?_⟩
  filter_upwards [self_mem_nhdsWithin] with r hr
  have hr : 0 < r := hr
  have him : 0 < ((r : ℂ) * cexp (ε * I)).im := by
    rw [Complex.im_ofReal_mul, Complex.exp_ofReal_mul_I_im]
    exact mul_pos hr (Real.sin_pos_of_pos_of_lt_pi h0 h1)
  rw [h _ him]; simp

/-- From the expansion at the cusp `0` (or `≡ 0`) to a constant slope. -/
lemma n77_u8_slope_of_expansion {g F : ℂ → ℂ} {C α k : ℂ} (hC : C ≠ 0)
    (hg : ∀ τ : ℂ, 0 < τ.im → g τ = C * cexp (2 * π * I * α * τ) * F τ)
    (hF : (∀ τ : ℂ, 0 < τ.im → F τ = 0) ∨
      ∃ (A : ℕ → ℂ) (ν : ℕ → ℝ) (δ : ℝ), 0 < δ ∧ A 0 ≠ 0 ∧ (∀ j, j ≠ 0 → ν 0 + δ ≤ ν j) ∧
        (∀ y : ℝ, 0 < y → Summable fun j ↦ ‖A j‖ * Real.exp (-(2 * π * ν j * y))) ∧
        ∀ τ : ℂ, 0 < τ.im → F τ = τ ^ (-k) * ∑' j, A j * cexp (2 * π * I * ν j * (-1 / τ))) :
    n77_u8_ConstSlope g := by
  rcases hF with h | ⟨A, ν, δ, hδ, hA0, hν, hs, hEq⟩
  · exact n77_u8_slope_of_zero fun τ hτ ↦ by rw [hg τ hτ, h τ hτ, mul_zero]
  · refine n77_u2_SExp_lim ⟨α, k, fun j ↦ C * A j, ν, δ, hδ, mul_ne_zero hC hA0, hν,
      fun y hy ↦ ?_, fun τ hτ ↦ ?_⟩
    · refine ((hs y hy).mul_left ‖C‖).congr fun j ↦ ?_
      rw [norm_mul]; ring
    · rw [hg τ hτ, hEq τ hτ]
      simp only [mul_assoc]
      rw [tsum_mul_left]
      ring

/-- The slope of `𝓑(e^{2πia}; ·)` is not constant (`a ∈ (0, 1)`), by Theorem 325. -/
theorem n77_u8_BB_not_slope {a : ℝ} (ha0 : 0 < a) (ha1 : a < 1) :
    ¬ n77_u8_ConstSlope fun τ ↦ n77_u1_BB (cexp (2 * π * I * a)) (qOf τ) := by
  intro h
  obtain ⟨L, hL⟩ := h
  have hpi := Real.pi_pos
  have hε1 : π / 18 ≤ π / 18 ∧ π / 18 ≤ 17 * π / 180 := ⟨le_rfl, by linarith⟩
  have hε2 : π / 18 ≤ 17 * π / 180 ∧ 17 * π / 180 ≤ 17 * π / 180 := ⟨by linarith, le_rfl⟩
  rcases le_or_gt (1 / 2) a with hha | hha
  · have hlim : ∀ ε : ℝ, π / 18 ≤ ε → ε ≤ 17 * π / 180 →
        L = n77_p9_rg a ε / Real.sin ε := by
      intro ε h0 h1
      have hε0 : 0 < ε := lt_of_lt_of_le (by positivity) h0
      have hs : 0 < Real.sin ε := Real.sin_pos_of_pos_of_lt_pi hε0 (by linarith)
      have hg := ((n77_u2_theorem325_2).1 a ε hha ha1 h0 h1)
      have hpos : 0 < n77_p9_rg a ε := lt_of_lt_of_le hg.2 hg.1
      have h325 := ((n77_u2_theorem325_1 ha0 ha1 h0 (by linarith)).1 hpos).2
      exact tendsto_nhds_unique (hL ε hε0 (by linarith)) (n77_u2_slope_of_lim hs h325)
    have := n77_u2_slope_lt ha0 ha1
    rw [← hlim _ hε1.1 hε1.2, ← hlim _ hε2.1 hε2.2] at this
    exact lt_irrefl _ this
  · have hb0 : 0 < 1 - a := by linarith
    have hb1 : 1 - a < 1 := by linarith
    have hlim : ∀ ε : ℝ, π / 18 ≤ ε → ε ≤ 17 * π / 180 →
        L = n77_p9_rg (1 - a) ε / Real.sin ε := by
      intro ε h0 h1
      have hε0 : 0 < ε := lt_of_lt_of_le (by positivity) h0
      have hs : 0 < Real.sin (π - ε) := by
        rw [Real.sin_pi_sub]; exact Real.sin_pos_of_pos_of_lt_pi hε0 (by linarith)
      have hpos : 0 < n77_p9_rg (1 - a) ε :=
        (n77_u2_theorem325_2).2 a ε ha0 hha.le h0 h1
      have h325 := ((n77_u2_theorem325_1 ha0 ha1 h0 (by linarith)).2.2.2.1 hpos).2
      have := tendsto_nhds_unique (hL (π - ε) (by linarith) (by linarith))
        (n77_u2_slope_of_lim hs h325)
      rwa [Real.sin_pi_sub] at this
    have := n77_u2_slope_lt hb0 hb1
    rw [← hlim _ hε1.1 hε1.2, ← hlim _ hε2.1 hε2.2] at this
    exact lt_irrefl _ this

/-- **Corollary 150 (1).** For every `a ∈ (0, 1)`, `τ ↦ 𝓑(e^{2πia}; e^{2πiτ})` is not
`e^{2πiατ}f(τ)` for a weakly holomorphic modular form `f` (any weight `k`, finite-index `Γ′`,
unitary multiplier `v`, any `α ∈ ℂ`).

Scope: `𝓑 = n77_u1_BB`, `q = qOf τ`; weakly holomorphic modular forms as in
`QSeries.Modular.IsWeaklyHolomorphicModularForm` (holomorphic on `ℍ`, the law
`f(γτ) = v(γ)(cτ + d)^k f(τ)` with the principal power, Fourier expansions
`Σ_{n ≥ n₀} c(n)e^{2πi(n+κ)τ/N}` of `(cτ + d)^{−k}f(στ)` at every cusp); `k` and `α` may be any
complex numbers (the text: `k ∈ ½ℤ`, a fractional `q^α`).
[formalises: v282 Corollary 150 (1)] -/
theorem n77_u8_cor150_1 :
    ∀ a : ℝ, 0 < a → a < 1 → ∀ (k : ℂ) (Γ : Subgroup SL(2, ℤ)) (v : SL(2, ℤ) → ℂ)
      (f : ℂ → ℂ) (α : ℂ), IsWeaklyHolomorphicModularForm k Γ v f →
      ¬ ∀ τ : ℂ, 0 < τ.im →
        n77_u1_BB (cexp (2 * π * I * a)) (qOf τ) = cexp (2 * π * I * α * τ) * f τ := by
  intro a ha0 ha1 k Γ v f α hf h
  exact n77_u8_BB_not_slope ha0 ha1 (n77_u8_slope_of_expansion (C := 1) one_ne_zero
    (fun τ hτ ↦ by rw [h τ hτ, one_mul]) hf.expansion_zero)

/-- `𝓑(e^{2πia}; q)` is not `C·q^α φ(τ, b)` for a weak Jacobi form `φ`, `C ≠ 0`, real `b`. -/
theorem n77_u8_BB_not_jac {a : ℝ} (ha0 : 0 < a) (ha1 : a < 1) {k : ℂ} {m : ℝ}
    {Γ : Subgroup SL(2, ℤ)} {v : SL(2, ℤ) → ℂ} {φ : ℂ → ℂ → ℂ}
    (hφ : IsWeakJacobiForm k m Γ v φ) {C α : ℂ} (hC : C ≠ 0) (b : ℝ) :
    ¬ ∀ τ : ℂ, 0 < τ.im →
      n77_u1_BB (cexp (2 * π * I * a)) (qOf τ) = C * cexp (2 * π * I * α * τ) * φ τ b :=
  fun h ↦ n77_u8_BB_not_slope ha0 ha1
    (n77_u8_slope_of_expansion hC h (hφ.expansion_zero b))

lemma n77_u8_exp_half_ne : cexp (2 * π * I * ((1 / 2 : ℝ) : ℂ)) ≠ 0 := Complex.exp_ne_zero _

/-- `𝓑(e^{2πi/2}; q) = C·q^{−m}·φ(τ, −1/2)` when `φ(τ, z) = B₀(e^{2πiz}; q)` satisfies the
elliptic law. -/
lemma n77_u8_BB_B0 {m : ℝ} {χ : ℤ × ℤ → ℂ}
    (hell : ∀ (l n : ℤ) (τ z : ℂ), 0 < τ.im →
      n77_u1_B0 (cexp (2 * π * I * (z + l * τ + n))) (qOf τ) =
        χ (l, n) * cexp (-(2 * π * I * m * (l ^ 2 * τ + 2 * l * z))) *
          n77_u1_B0 (cexp (2 * π * I * z)) (qOf τ))
    {τ : ℂ} (hτ : 0 < τ.im) :
    n77_u1_BB (cexp (2 * π * I * ((1 / 2 : ℝ) : ℂ))) (qOf τ) =
      (1 / (2 * cexp (2 * π * I * ((1 / 2 : ℝ) : ℂ))) * χ (1, 0) * cexp (2 * π * I * m)) *
        cexp (2 * π * I * (-m : ℝ) * τ) *
          n77_u1_B0 (cexp (2 * π * I * ((-1 / 2 : ℝ) : ℂ))) (qOf τ) := by
  have h1 := (n77_u1_lemmaP392_1 (qOf_ne_zero τ) (norm_qOf_lt_one hτ) n77_u8_exp_half_ne).2.2.2.1
  have hz : qOf τ / cexp (2 * π * I * ((1 / 2 : ℝ) : ℂ)) =
      cexp (2 * π * I * (((-1 / 2 : ℝ) : ℂ) + (1 : ℤ) * τ + (0 : ℤ))) := by
    rw [qOf, ← Complex.exp_sub]; congr 1; push_cast; ring
  rw [h1, hz, hell 1 0 τ _ hτ]
  have he : cexp (-(2 * π * I * m * (((1 : ℤ) : ℂ) ^ 2 * τ + 2 * ((1 : ℤ) : ℂ) *
      ((-1 / 2 : ℝ) : ℂ)))) = cexp (2 * π * I * m) * cexp (2 * π * I * (-m : ℝ) * τ) := by
    rw [← Complex.exp_add]; congr 1; push_cast; ring
  rw [he]; ring

/-- **Corollary 150 (2).** For every `a ∈ (0, 1)`, `τ ↦ 𝓑(e^{2πia}; e^{2πiτ})` is not
`e^{2πiατ}φ(τ, a)` for a weak Jacobi form `φ` (any weight `k`, index `m ≥ 0`, finite-index `Γ′`,
unitary multiplier, `α ∈ ℂ`); neither `(τ, z) ↦ 𝓑(e^{2πiz}; e^{2πiτ})` nor
`(τ, z) ↦ B₀(e^{2πiz}; e^{2πiτ})` is a weak Jacobi form.

Scope: `𝓑 = n77_u1_BB`, `B₀ = n77_u1_B0`, `q = qOf τ`; weak Jacobi forms as in
`QSeries.Modular.IsWeakJacobiForm` (holomorphic on `ℍ × ℂ`, modular law with multiplier,
elliptic law up to a unitary character, expansions `Σ c(n, r)e^{2πi(n+κ)τ/N}e^{2πi(r+ρ)z}` at
every cusp with `c(n, r) = 0` unless `n ≥ n₀` and `(r + ρ)² ≤ 4m(n + κ)/N + D₀`, the text's support
condition; `n₀` arbitrary, so weakly holomorphic Jacobi forms are included); `k`, `α` complex,
`m` real `≥ 0` (the text: `k ∈ ½ℤ`, `m ∈ ½ℤ≥0`).
[formalises: v282 Corollary 150 (2)] -/
theorem n77_u8_cor150_2 :
    (∀ a : ℝ, 0 < a → a < 1 → ∀ (k : ℂ) (m : ℝ) (Γ : Subgroup SL(2, ℤ)) (v : SL(2, ℤ) → ℂ)
      (φ : ℂ → ℂ → ℂ) (α : ℂ), IsWeakJacobiForm k m Γ v φ →
      ¬ ∀ τ : ℂ, 0 < τ.im →
        n77_u1_BB (cexp (2 * π * I * a)) (qOf τ) = cexp (2 * π * I * α * τ) * φ τ a) ∧
    (∀ (k : ℂ) (m : ℝ) (Γ : Subgroup SL(2, ℤ)) (v : SL(2, ℤ) → ℂ),
      ¬ IsWeakJacobiForm k m Γ v fun τ z ↦ n77_u1_BB (cexp (2 * π * I * z)) (qOf τ)) ∧
    (∀ (k : ℂ) (m : ℝ) (Γ : Subgroup SL(2, ℤ)) (v : SL(2, ℤ) → ℂ),
      ¬ IsWeakJacobiForm k m Γ v fun τ z ↦ n77_u1_B0 (cexp (2 * π * I * z)) (qOf τ)) := by
  have hh0 : (0 : ℝ) < 1 / 2 := by norm_num
  have hh1 : (1 / 2 : ℝ) < 1 := by norm_num
  refine ⟨fun a ha0 ha1 k m Γ v φ α hφ h ↦ ?_, fun k m Γ v hφ ↦ ?_, fun k m Γ v hφ ↦ ?_⟩
  · exact n77_u8_BB_not_jac ha0 ha1 hφ one_ne_zero a fun τ hτ ↦ by rw [h τ hτ, one_mul]
  · refine n77_u8_BB_not_jac hh0 hh1 hφ (C := 1) (α := 0) one_ne_zero (1 / 2) fun τ _ ↦ ?_
    simp
  · obtain ⟨χ, hχ, hell⟩ := hφ.elliptic
    have hC : (1 / (2 * cexp (2 * π * I * ((1 / 2 : ℝ) : ℂ))) * χ (1, 0) *
        cexp (2 * π * I * m)) ≠ 0 := by
      refine mul_ne_zero (mul_ne_zero ?_ ?_) (Complex.exp_ne_zero _)
      · exact one_div_ne_zero (mul_ne_zero two_ne_zero n77_u8_exp_half_ne)
      · intro h; have := hχ (1, 0); rw [h, norm_zero] at this; exact zero_ne_one this
    exact n77_u8_BB_not_jac hh0 hh1 hφ hC (-1 / 2) fun τ hτ ↦ n77_u8_BB_B0 hell hτ

/-- **v282 Corollary 150.** (1) For every `a ∈ (0, 1)`, `τ ↦ 𝓑(e^{2πia}; e^{2πiτ})` is not
`q^α` times a weakly holomorphic modular form; (2) nor `q^α` times the specialisation `ζ = a` of
a weak Jacobi form, and neither `𝓑(e^{2πiζ}; q)` nor `B₀(e^{2πiζ}; q)` is a weak Jacobi form;
(3) `𝓑(−1; q) = ψ₁*(q) − ½f₁*(q)` is not `q^α` times a weakly holomorphic modular form, and on
`10° ≤ ε ≤ 17°` its ray growth rate is `v₃ cos ε − (π²/3) sin ε > 0`.

Scope: as in `n77_u8_cor150_1`, `n77_u8_cor150_2` (definitions in `QSeries.Modular.WeakForms`;
`k`, `α` complex, `m ≥ 0` real) and `n77_u2_cor150` (`ψ₁* = n21_F q (−1)`,
`f₁* = n77_u1_f (−q) q`, `v₃ = Cl2 (π/3)`).
[formalises: v282 Corollary 150] -/
theorem n77_u8_cor150 :
    (∀ a : ℝ, 0 < a → a < 1 → ∀ (k : ℂ) (Γ : Subgroup SL(2, ℤ)) (v : SL(2, ℤ) → ℂ)
      (f : ℂ → ℂ) (α : ℂ), IsWeaklyHolomorphicModularForm k Γ v f →
      ¬ ∀ τ : ℂ, 0 < τ.im →
        n77_u1_BB (cexp (2 * π * I * a)) (qOf τ) = cexp (2 * π * I * α * τ) * f τ) ∧
    ((∀ a : ℝ, 0 < a → a < 1 → ∀ (k : ℂ) (m : ℝ) (Γ : Subgroup SL(2, ℤ)) (v : SL(2, ℤ) → ℂ)
      (φ : ℂ → ℂ → ℂ) (α : ℂ), IsWeakJacobiForm k m Γ v φ →
      ¬ ∀ τ : ℂ, 0 < τ.im →
        n77_u1_BB (cexp (2 * π * I * a)) (qOf τ) = cexp (2 * π * I * α * τ) * φ τ a) ∧
    (∀ (k : ℂ) (m : ℝ) (Γ : Subgroup SL(2, ℤ)) (v : SL(2, ℤ) → ℂ),
      ¬ IsWeakJacobiForm k m Γ v fun τ z ↦ n77_u1_BB (cexp (2 * π * I * z)) (qOf τ)) ∧
    (∀ (k : ℂ) (m : ℝ) (Γ : Subgroup SL(2, ℤ)) (v : SL(2, ℤ) → ℂ),
      ¬ IsWeakJacobiForm k m Γ v fun τ z ↦ n77_u1_B0 (cexp (2 * π * I * z)) (qOf τ))) ∧
    ((∀ q : ℂ, q ≠ 0 → ‖q‖ < 1 → n77_u1_BB (-1) q = n21_F q (-1) - 1 / 2 * n77_u1_f (-q) q) ∧
    (∀ (k : ℂ) (Γ : Subgroup SL(2, ℤ)) (v : SL(2, ℤ) → ℂ) (f : ℂ → ℂ) (α : ℂ),
      IsWeaklyHolomorphicModularForm k Γ v f →
      ¬ ∀ τ : ℂ, 0 < τ.im → n77_u1_BB (-1) (qOf τ) = cexp (2 * π * I * α * τ) * f τ) ∧
    (∀ ε : ℝ, π / 18 ≤ ε → ε ≤ 17 * π / 180 →
      0 < Cl2 (π / 3) * Real.cos ε - π ^ 2 / 3 * Real.sin ε ∧
      Tendsto (fun r : ℝ ↦ 2 * π * r * Real.log ‖n77_u1_BB (-1) (qOf (n77_p9_ray ε r))‖)
        (𝓝[>] 0) (𝓝 (Cl2 (π / 3) * Real.cos ε - π ^ 2 / 3 * Real.sin ε)))) := by
  refine ⟨n77_u8_cor150_1, n77_u8_cor150_2, n77_u2_cor150.2.1,
    fun k Γ v f α hf ↦ ?_, n77_u2_cor150.2.2.2⟩
  have := n77_u8_cor150_1 (1 / 2) (by norm_num) (by norm_num) k Γ v f α hf
  rwa [n77_u2_exp_half] at this

end MockTheta.N77
