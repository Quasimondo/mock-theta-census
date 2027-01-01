module

public import QSeries.Indefinite.DeltaLevel
public import QSeries.Modular.ProjValence
public import QSeries.Modular.QSeriesBounds
import Mathlib.Tactic

/-!
# The valence step of v247 Theorem 269

Let `Δ = L̂_u − R̂_{u′}` (`QSeries.Indefinite.ShadowCancel`) with the shadow relations of
`delta_moebius`, and suppose `Δ(τ) = q^{s/10}·Σ_n a(n)qⁿ` with `s = ±1` and polynomially bounded
`a`. If `a(n) = 0` for `n ≤ 288`, then `a = 0` (`delta_vanish`).

Proof: `F = Δ²` satisfies `F(γτ) = C_γ(cτ + d)³F(τ)` on `Γ(80)` (`delta_sq_moebius`,
`projInv_of_lev80`; the period `80` comes from the `q`-expansion). `F` has polynomial growth
and `F = O(e^{−2π·577.8·Im τ})` at `i∞`, and `3·#unimodRows(80) = 3·4608 < 24·577.8`, so
`F = 0` by the projective valence bound `QSeries.Modular.eq_zero_of_projInvariant`.
-/

@[expose] public section

noncomputable section

open Complex Real QSeries.Modular
open scoped UpperHalfPlane Manifold

namespace QSeries.Indefinite

lemma norm_cexp_tenth (s : ℤ) (τ : ℂ) :
    ‖cexp (2 * π * I * τ * s / 10)‖ = rexp (-(2 * π * τ.im * s / 10)) := by
  rw [Complex.norm_exp]; congr 1; simp; ring

lemma cexp_tenth_add_eighty (s : ℤ) (τ : ℂ) :
    cexp (2 * π * I * (τ + 80) * s / 10) = cexp (2 * π * I * τ * s / 10) := by
  rw [show 2 * π * I * (τ + 80) * s / 10 = 2 * π * I * τ * s / 10 + (8 * s : ℤ) * (2 * π * I)
    by push_cast; ring, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]

lemma unimodRows_eighty : (unimodRows 80).card = 4608 := by decide +kernel

/-- **The valence step**: `Δ = q^{s/10}Σ a(n)qⁿ` with `a(n) = 0` for `n ≤ 288` vanishes. -/
theorem delta_vanish {u ε u' w0 : ℤ} (hw0 : w0 = 1 ∨ w0 = 3) (hdiv : 10 ∣ w0 ^ 2 + ε)
    (hsh5 : ∀ z : ℂ, 0 < z.im → Th5hat u z - Th5hol u z = th4 z * H5 w0 z)
    (hsh10 : ∀ τ : ℂ, 0 < τ.im → F10hat u' τ - F10hol u' τ = th4 τ * G10 w0 τ)
    {s : ℤ} (hs : s = 1 ∨ s = -1) {a : ℕ → ℂ} (ha : PolyBdC a)
    (hΔ : ∀ τ : ℂ, 0 < τ.im → Lhat u ε τ - Rhat u' τ = cexp (2 * π * I * τ * s / 10) * qser a τ)
    (hB : ∀ n < 289, a n = 0) : ∀ n, a n = 0 := by
  set D : ℂ → ℂ := fun τ ↦ Lhat u ε τ - Rhat u' τ with hD
  set F : ℂ → ℂ := fun τ ↦ D τ ^ 2 with hF
  have hs1 : -1 ≤ (s : ℝ) := by rcases hs with h | h <;> simp [h]
  have hs2 : (s : ℝ) ≤ 1 := by rcases hs with h | h <;> simp [h]
  -- the laws
  have hlaw : ∀ (a b d : ℤ) (C : ℕ), Lev80 a b d C → ∃ K : ℂ, ∀ τ : ℂ, 0 < τ.im →
      F ((a * τ + b) / (C * τ + d)) = K * (C * τ + d) ^ 3 * F τ :=
    fun a b d C hγ ↦ delta_sq_moebius hw0 hdiv hsh5 hsh10 hγ
  have hper : ∀ τ : ℂ, 0 < τ.im → F (τ + 80) = F τ := by
    intro τ hτ
    have h80 : 0 < (τ + 80).im := by simpa using hτ
    simp only [hF, hD]
    rw [hΔ _ h80, hΔ _ hτ, cexp_tenth_add_eighty,
      show τ + 80 = τ + ((80 : ℤ) : ℂ) by push_cast; ring, qser_add_int]
  -- the bounds on `D`
  obtain ⟨K1, A, hK1⟩ := qser_growth ha
  obtain ⟨K2, hK2⟩ := qser_decay ha hB
  have hdec : ∀ τ : ℂ, 1 ≤ τ.im → ‖D τ‖ ≤ |K2| * rexp (-(2 * π * (2889 / 10) * τ.im)) := by
    intro τ hτ
    simp only [hD]
    rw [hΔ τ (by linarith), norm_mul, norm_cexp_tenth]
    have h1 := (hK2 τ hτ).trans (mul_le_mul_of_nonneg_right (le_abs_self K2) (exp_pos _).le)
    calc rexp (-(2 * π * τ.im * s / 10)) * ‖qser a τ‖ ≤
        rexp (-(2 * π * τ.im * s / 10)) * (|K2| * rexp (-(2 * π * ((289 : ℕ) : ℝ) * τ.im))) :=
          mul_le_mul_of_nonneg_left h1 (exp_pos _).le
      _ = |K2| * rexp (-(2 * π * τ.im * s / 10) - 2 * π * 289 * τ.im) := by
          rw [Real.exp_sub]; push_cast; field_simp
          rw [mul_assoc, ← Real.exp_add]; simp
      _ ≤ |K2| * rexp (-(2 * π * (2889 / 10) * τ.im)) := by
          gcongr
          nlinarith [pi_pos, mul_le_mul_of_nonneg_left hs1 (by positivity : 0 ≤ 2 * π * τ.im)]
  set M : ℝ := |K2| + rexp (π / 5) * |K1| with hM
  have hgrD : ∀ τ : ℂ, 0 < τ.im → ‖D τ‖ ≤ M * (1 + τ.im⁻¹ ^ A) := by
    intro τ hτ
    have hx : 0 ≤ τ.im⁻¹ ^ A := by positivity
    rcases le_or_gt 1 τ.im with h1 | h1
    · refine (hdec τ h1).trans ?_
      have : rexp (-(2 * π * (2889 / 10) * τ.im)) ≤ 1 := by
        rw [Real.exp_le_one_iff]; have := pi_pos; nlinarith
      calc |K2| * rexp (-(2 * π * (2889 / 10) * τ.im)) ≤ |K2| * 1 :=
            mul_le_mul_of_nonneg_left this (abs_nonneg _)
        _ ≤ M * (1 + τ.im⁻¹ ^ A) := by
          simp only [hM]
          have : 0 ≤ rexp (π / 5) * |K1| := by positivity
          nlinarith [abs_nonneg K2]
    · simp only [hD]
      rw [hΔ τ hτ, norm_mul, norm_cexp_tenth]
      have he : rexp (-(2 * π * τ.im * s / 10)) ≤ rexp (π / 5) := by
        gcongr
        nlinarith [pi_pos, mul_le_mul_of_nonneg_left hs1 (by positivity : 0 ≤ 2 * π * τ.im)]
      have hq := (hK1 τ hτ).trans (mul_le_mul_of_nonneg_right (le_abs_self K1)
        (by positivity))
      calc rexp (-(2 * π * τ.im * s / 10)) * ‖qser a τ‖ ≤
          rexp (π / 5) * (|K1| * (1 + τ.im⁻¹ ^ A)) :=
            mul_le_mul he hq (norm_nonneg _) (exp_pos _).le
        _ ≤ M * (1 + τ.im⁻¹ ^ A) := by
          simp only [hM]
          have : 0 ≤ |K2| * (1 + τ.im⁻¹ ^ A) := by positivity
          nlinarith
  -- the valence bound
  set f : ℍ → ℂ := fun τ ↦ F τ with hf
  have hFd : DifferentiableOn ℂ F {τ : ℂ | 0 < τ.im} :=
    (delta_differentiableOn hdiv hsh5 hsh10).pow 2
  have hmd : MDifferentiable 𝓘(ℂ) 𝓘(ℂ) f := by
    rw [UpperHalfPlane.mdifferentiable_iff]
    refine hFd.congr fun τ hτ ↦ ?_
    simp only [hf, Function.comp_apply]
    rw [UpperHalfPlane.ofComplex_apply_of_im_pos hτ]
  have hzero := eq_zero_of_projInvariant (N := 80) (by norm_num) (k := 3) f hmd
    (fun γ hγ ↦ projInv_of_lev80 hlaw hper γ hγ)
    ⟨2 * M ^ 2, 2 * A, fun τ ↦ by
      have h := hgrD τ τ.im_pos
      have hx : 0 ≤ τ.im⁻¹ ^ A := by have := τ.im_pos; positivity
      simp only [hf, hF, norm_pow]
      calc ‖D τ‖ ^ 2 ≤ (M * (1 + τ.im⁻¹ ^ A)) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) h 2
        _ ≤ 2 * M ^ 2 * (1 + τ.im⁻¹ ^ (2 * A)) := by
          rw [pow_mul']
          set x := τ.im⁻¹ ^ A
          nlinarith [mul_nonneg (sq_nonneg M) (sq_nonneg (x - 1))]⟩
    (5778 / 10) ⟨|K2| ^ 2, 1, fun τ hτ ↦ by
      have h := hdec τ hτ
      simp only [hf, hF, norm_pow]
      calc ‖D τ‖ ^ 2 ≤ (|K2| * rexp (-(2 * π * (2889 / 10) * τ.im))) ^ 2 :=
            pow_le_pow_left₀ (norm_nonneg _) h 2
        _ = |K2| ^ 2 * rexp (-(2 * π * (5778 / 10) * τ.im)) := by
          rw [mul_pow, ← Real.exp_nat_mul]; congr 2; push_cast; ring⟩
    (by rw [unimodRows_eighty]; norm_num)
  -- conclusion
  have hq : ∀ τ : ℂ, 0 < τ.im → qser a τ = 0 := by
    intro τ hτ
    have h := hzero ⟨τ, hτ⟩
    simp only [hf, hF, hD, pow_eq_zero_iff two_ne_zero] at h
    rw [hΔ τ hτ] at h
    exact (mul_eq_zero.1 h).resolve_left (Complex.exp_ne_zero _)
  exact qser_eq_zero ha hq

end QSeries.Indefinite
