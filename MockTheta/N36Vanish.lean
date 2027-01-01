module

public import MockTheta.N36Group
public import QSeries.Modular.ProjValenceSet
public import QSeries.Modular.QSeriesBounds
public import QSeries.Modular.ThetaPairForm
import Mathlib.Tactic

/-!
# The valence step of v245 Theorem 265

Let `Δ(τ) = e(ατ)·Σ_n D(n)qⁿ` with `α ≥ 0` and polynomially bounded `D`, and suppose that
`Δ(γτ) = K_γ·(−i(Cτ + d)/C)^{9/2}·Δ(τ)` for all `γ = (a b; C d)` with `C > 0`, `40 ∣ C`,
`160 ∣ b`, `d ≡ 1 (mod 10)` (`n36_G`). If `D(n) = 0` for `n < 55`, then `D = 0`
(`n36_vanish`).

Proof: `F = Δ²` satisfies `F(γτ) = K·(Cτ + d)⁹·F(τ)` for these `γ` and `F(τ + 1) = e(2α)F(τ)`,
hence (`n36_lawH`) for all `γ` with `40 ∣ c`, `d ≡ ±1 (mod 10)`: on `Γ(40)` and on the `320`
matrices `n36_S`, pairwise inequivalent modulo `Γ(40)`. `F = O(e^{−2π·110·Im τ})` at `i∞`, and
`9·40·#unimodRows(40) = 414720 < 12·320·110`, so `F = 0` by
`QSeries.Modular.eq_zero_of_projInvariant_set_rows`.
-/

@[expose] public section

noncomputable section

open Complex Real QSeries.Modular
open scoped UpperHalfPlane Manifold

namespace MockTheta.N36

lemma n36_norm_cexp_alpha (α : ℝ) (τ : ℂ) :
    ‖cexp (2 * π * I * α * τ)‖ = rexp (-(2 * π * α * τ.im)) := by
  rw [Complex.norm_exp]; congr 1; simp

/-- **The valence step**: `Δ = e(ατ)·Σ D(n)qⁿ` with the `n36_G` laws and `D(n) = 0` for
`n < 55` vanishes. -/
theorem n36_vanish {Δ : ℂ → ℂ} {α : ℝ} (hα : 0 ≤ α) {D : ℕ → ℂ} (hD : PolyBdC D)
    (hΔ : ∀ τ : ℂ, 0 < τ.im → Δ τ = cexp (2 * π * I * α * τ) * qser D τ)
    (hlaw : ∀ (a b d : ℤ) (C : ℕ), n36_G a b d C → ∃ K : ℂ, ∀ τ : ℂ, 0 < τ.im →
      Δ ((a * τ + b) / (C * τ + d)) = K * n36_s C d τ ^ 9 * Δ τ)
    (hB : ∀ n < 55, D n = 0) : ∀ n, D n = 0 := by
  set F : ℂ → ℂ := fun τ ↦ Δ τ ^ 2 with hF
  -- the laws of `F`
  have hG : ∀ (a b d : ℤ) (C : ℕ), n36_G a b d C → ∃ K : ℂ, ∀ τ : ℂ, 0 < τ.im →
      F ((a * τ + b) / (C * τ + d)) = K * (C * τ + d) ^ 9 * F τ := by
    intro a b d C hγ
    obtain ⟨K, hK⟩ := hlaw a b d C hγ
    refine ⟨K ^ 2 * (-I / C) ^ 9, fun τ hτ ↦ ?_⟩
    simp only [hF]
    rw [hK τ hτ]
    have hs : n36_s C d τ ^ 2 = -I / C * (C * τ + d) := by
      rw [n36_s, cpow_half_sq]; ring
    calc (K * n36_s C d τ ^ 9 * Δ τ) ^ 2 = K ^ 2 * (n36_s C d τ ^ 2) ^ 9 * Δ τ ^ 2 := by ring
      _ = _ := by rw [hs]; ring
  have hT : ∀ τ : ℂ, 0 < τ.im → F (τ + 1) = cexp (2 * π * I * α) ^ 2 * F τ := by
    intro τ hτ
    have h1 : 0 < (τ + 1).im := by simpa using hτ
    simp only [hF]
    rw [hΔ _ h1, hΔ _ hτ, show τ + 1 = τ + ((1 : ℤ) : ℂ) by push_cast; ring, qser_add_int]
    have : cexp (2 * π * I * α * (τ + ((1 : ℤ) : ℂ))) =
        cexp (2 * π * I * α) * cexp (2 * π * I * α * τ) := by
      rw [← Complex.exp_add]; congr 1; push_cast; ring
    rw [this]; ring
  have hc : cexp (2 * π * I * α) ^ 2 ≠ 0 := pow_ne_zero _ (Complex.exp_ne_zero _)
  -- the bounds on `Δ`
  obtain ⟨K1, A, hK1⟩ := qser_growth hD
  obtain ⟨K2, hK2⟩ := qser_decay hD hB
  have he : ∀ τ : ℂ, 0 < τ.im → rexp (-(2 * π * α * τ.im)) ≤ 1 := fun τ hτ ↦ by
    rw [Real.exp_le_one_iff]; have := pi_pos; have : 0 ≤ α * τ.im := by positivity
    nlinarith
  have hdec : ∀ τ : ℂ, 1 ≤ τ.im → ‖Δ τ‖ ≤ |K2| * rexp (-(2 * π * 55 * τ.im)) := by
    intro τ hτ
    rw [hΔ τ (by linarith), norm_mul, n36_norm_cexp_alpha]
    have h1 := (hK2 τ hτ).trans (mul_le_mul_of_nonneg_right (le_abs_self K2) (exp_pos _).le)
    push_cast at h1
    calc rexp (-(2 * π * α * τ.im)) * ‖qser D τ‖ ≤ 1 * ‖qser D τ‖ :=
          mul_le_mul_of_nonneg_right (he τ (by linarith)) (norm_nonneg _)
      _ ≤ _ := by rw [one_mul]; exact h1
  have hgrD : ∀ τ : ℂ, 0 < τ.im → ‖Δ τ‖ ≤ |K1| * (1 + τ.im⁻¹ ^ A) := by
    intro τ hτ
    rw [hΔ τ hτ, norm_mul, n36_norm_cexp_alpha]
    have hq := (hK1 τ hτ).trans (mul_le_mul_of_nonneg_right (le_abs_self K1)
      (by positivity))
    calc rexp (-(2 * π * α * τ.im)) * ‖qser D τ‖ ≤ 1 * ‖qser D τ‖ :=
          mul_le_mul_of_nonneg_right (he τ hτ) (norm_nonneg _)
      _ ≤ _ := by rw [one_mul]; exact hq
  -- the valence bound
  set f : ℍ → ℂ := fun τ ↦ F τ with hf
  have hΔd : DifferentiableOn ℂ Δ {τ : ℂ | 0 < τ.im} := by
    have h := ((differentiable_id.const_mul (2 * π * I * α)).cexp.differentiableOn).mul
      (qser_differentiableOn hD)
    exact h.congr fun τ hτ ↦ hΔ τ hτ
  have hmd : MDifferentiable 𝓘(ℂ) 𝓘(ℂ) f := by
    rw [UpperHalfPlane.mdifferentiable_iff]
    refine (hΔd.pow 2).congr fun τ hτ ↦ ?_
    simp only [hf, hF, Function.comp_apply]
    rw [UpperHalfPlane.ofComplex_apply_of_im_pos hτ]
    rfl
  have hlawH := fun γ hγ hd ↦ n36_lawH (F := F) hG hc hT γ hγ hd
  have hzero := eq_zero_of_projInvariant_set_rows (N := 40) (by norm_num) (k := 9) f hmd
    (fun γ hγ ↦ by
      obtain ⟨_, _, h10, h11⟩ := CongruenceSubgroup.Gamma_mem.1 hγ
      refine hlawH γ ((ZMod.intCast_zmod_eq_zero_iff_dvd _ _).1 h10) (Or.inl ?_)
      have : ((γ 1 1 : ℤ) : ZMod 40) = ((1 : ℤ) : ZMod 40) := by simpa using h11
      rw [ZMod.intCast_eq_intCast_iff_dvd_sub] at this
      omega)
    n36_S (fun s hs ↦ hlawH s (n36_S_mem s hs).1 (n36_S_mem s hs).2) n36_S_inj
    ⟨2 * |K1| ^ 2, 2 * A, fun τ ↦ by
      have h := hgrD τ τ.im_pos
      have hx : 0 ≤ τ.im⁻¹ ^ A := by have := τ.im_pos; positivity
      simp only [hf, hF, norm_pow]
      calc ‖Δ τ‖ ^ 2 ≤ (|K1| * (1 + τ.im⁻¹ ^ A)) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) h 2
        _ ≤ 2 * |K1| ^ 2 * (1 + τ.im⁻¹ ^ (2 * A)) := by
          rw [pow_mul']
          set x := τ.im⁻¹ ^ A
          nlinarith [mul_nonneg (sq_nonneg |K1|) (sq_nonneg (x - 1))]⟩
    110 ⟨|K2| ^ 2, 1, fun τ hτ ↦ by
      have h := hdec τ hτ
      simp only [hf, hF, norm_pow]
      calc ‖Δ τ‖ ^ 2 ≤ (|K2| * rexp (-(2 * π * 55 * τ.im))) ^ 2 :=
            pow_le_pow_left₀ (norm_nonneg _) h 2
        _ = |K2| ^ 2 * rexp (-(2 * π * 110 * τ.im)) := by
          rw [mul_pow, ← Real.exp_nat_mul]; congr 2; push_cast; ring⟩
    (by rw [unimodRows_forty, n36_S_card]; norm_num)
  -- conclusion
  have hq : ∀ τ : ℂ, 0 < τ.im → qser D τ = 0 := by
    intro τ hτ
    have h := hzero ⟨τ, hτ⟩
    simp only [hf, hF, pow_eq_zero_iff two_ne_zero] at h
    rw [hΔ τ hτ] at h
    exact (mul_eq_zero.1 h).resolve_left (Complex.exp_ne_zero _)
  exact qser_eq_zero hD hq

/-- **The valence step for a difference**: if `V = e(ατ)·Σ a(n)qⁿ` and `R = e(ατ)·Σ b(n)qⁿ`
satisfy the same `n36_G` laws and `a(n) = b(n)` for `n < 55`, then `a = b`. -/
theorem n36_vanish_sub {V R : ℂ → ℂ} {α : ℝ} (hα : 0 ≤ α) {a b : ℕ → ℂ} (ha : PolyBdC a)
    (hb : PolyBdC b) (hV : ∀ τ : ℂ, 0 < τ.im → V τ = cexp (2 * π * I * α * τ) * qser a τ)
    (hR : ∀ τ : ℂ, 0 < τ.im → R τ = cexp (2 * π * I * α * τ) * qser b τ)
    (hlaw : ∀ (a b d : ℤ) (C : ℕ), n36_G a b d C → ∃ K : ℂ, ∀ τ : ℂ, 0 < τ.im →
      V ((a * τ + b) / (C * τ + d)) = K * n36_s C d τ ^ 9 * V τ ∧
      R ((a * τ + b) / (C * τ + d)) = K * n36_s C d τ ^ 9 * R τ)
    (hB : ∀ n < 55, a n = b n) : ∀ n, a n = b n := by
  have hab : PolyBdC fun n ↦ a n - b n := by
    obtain ⟨K1, D1, h1⟩ := ha
    obtain ⟨K2, D2, h2⟩ := hb
    have hK1 : 0 ≤ K1 := le_trans (norm_nonneg _) (by simpa using h1 0)
    have hK2 : 0 ≤ K2 := le_trans (norm_nonneg _) (by simpa using h2 0)
    refine ⟨K1 + K2, D1 + D2, fun n ↦ ?_⟩
    have hn : (1 : ℝ) ≤ (n : ℝ) + 1 := by have := n.cast_nonneg (α := ℝ); linarith
    have e1 : ((n : ℝ) + 1) ^ D1 ≤ ((n : ℝ) + 1) ^ (D1 + D2) := pow_le_pow_right₀ hn (by omega)
    have e2 : ((n : ℝ) + 1) ^ D2 ≤ ((n : ℝ) + 1) ^ (D1 + D2) := pow_le_pow_right₀ hn (by omega)
    calc ‖a n - b n‖ ≤ ‖a n‖ + ‖b n‖ := norm_sub_le _ _
      _ ≤ K1 * ((n : ℝ) + 1) ^ (D1 + D2) + K2 * ((n : ℝ) + 1) ^ (D1 + D2) := by
          gcongr
          · exact (h1 n).trans (mul_le_mul_of_nonneg_left e1 hK1)
          · exact (h2 n).trans (mul_le_mul_of_nonneg_left e2 hK2)
      _ = _ := by ring
  have h := n36_vanish (Δ := fun τ ↦ V τ - R τ) hα hab (fun τ hτ ↦ by
      rw [hV τ hτ, hR τ hτ, ← mul_sub]
      congr 1
      rw [qser, qser, qser, ← (qser_summable ha hτ).of_norm.tsum_sub
        (qser_summable hb hτ).of_norm]
      exact tsum_congr fun n ↦ by ring)
    (fun a' b' d C hγ ↦ by
      obtain ⟨K, hK⟩ := hlaw a' b' d C hγ
      exact ⟨K, fun τ hτ ↦ by rw [(hK τ hτ).1, (hK τ hτ).2]; ring⟩)
    (fun n hn ↦ by rw [hB n hn, sub_self])
  exact fun n ↦ sub_eq_zero.1 (h n)

end MockTheta.N36
