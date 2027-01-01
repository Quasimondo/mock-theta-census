module

public import QSeries.ClassNumber.ScaledTheta
import Mathlib.Tactic

/-!
# Products of four odd theta series

For `a₁, …, a₄ ≥ 1` the product `Π oddTh(aᵢτ)` of the odd theta series
`oddTh(aτ) = Σ_{n ≥ 1 odd} q^{an²}` (`QSeries.ClassNumber.oddTh`) has the `q`-expansion
`Σ_D N(D) q^D` with `N(D) = #{(n₁, …, n₄) odd ≥ 1 : a₁n₁² + ⋯ + a₄n₄² = D}` (`oddCount`,
`hasSum_oddTh_four`); `oddCount_eq_sqrt` cuts the box to `nᵢ ≤ √D` (for kernel evaluation).
-/

@[expose] public section

noncomputable section

open Complex Real Finset QSeries.Indefinite

namespace QSeries.ClassNumber

/-- The term `[n odd] e^{2πiσn²}` of `oddTh σ`. -/
def oddTerm (σ : ℂ) (n : ℕ) : ℂ := if n % 2 = 1 then cexp (2 * π * I * σ * (n : ℂ) ^ 2) else 0

lemma summable_norm_oddTerm {σ : ℂ} (hσ : 0 < σ.im) : Summable fun n ↦ ‖oddTerm σ n‖ := by
  have h := (summable_norm_th3Term σ hσ).comp_injective Nat.cast_injective
  refine h.of_nonneg_of_le (fun _ ↦ norm_nonneg _) fun n ↦ ?_
  simp only [oddTerm, Function.comp_apply, th3Term, Int.cast_natCast]
  split_ifs <;> simp

lemma hasSum_oddTerm {σ : ℂ} (hσ : 0 < σ.im) : HasSum (oddTerm σ) (oddTh σ) :=
  (summable_norm_oddTerm hσ).of_norm.hasSum

/-- `#{(n₁, …, n₄) odd ≥ 1 : a₁n₁² + a₂n₂² + a₃n₃² + a₄n₄² = D}` (in the box `nᵢ ≤ D`). -/
def oddCount (a1 a2 a3 a4 D : ℕ) : ℕ :=
  (((range (D + 1) ×ˢ range (D + 1)) ×ˢ (range (D + 1) ×ˢ range (D + 1))).filter fun v ↦
    v.1.1 % 2 = 1 ∧ v.1.2 % 2 = 1 ∧ v.2.1 % 2 = 1 ∧ v.2.2 % 2 = 1 ∧
      a1 * v.1.1 ^ 2 + a2 * v.1.2 ^ 2 + a3 * v.2.1 ^ 2 + a4 * v.2.2 ^ 2 = D).card

lemma summable_norm_pair {f g : ℕ → ℂ} (hf : Summable fun n ↦ ‖f n‖)
    (hg : Summable fun n ↦ ‖g n‖) : Summable fun z : ℕ × ℕ ↦ ‖f z.1 * g z.2‖ := by
  have := hf.mul_norm hg
  simpa [norm_mul] using this

/-- **The `q`-expansion of `Π oddTh(aᵢτ)`**: `Σ_D N(D) q^D`. -/
theorem hasSum_oddTh_four {a1 a2 a3 a4 : ℕ} (h1 : 0 < a1) (h2 : 0 < a2) (h3 : 0 < a3)
    (h4 : 0 < a4) {τ : ℂ} (hτ : 0 < τ.im) :
    HasSum (fun D : ℕ ↦ (oddCount a1 a2 a3 a4 D : ℂ) * cexp (2 * π * I * τ * D))
      (oddTh (a1 * τ) * oddTh (a2 * τ) * (oddTh (a3 * τ) * oddTh (a4 * τ))) := by
  have him : ∀ a : ℕ, 0 < a → 0 < ((a : ℂ) * τ).im := fun a ha ↦ by
    simp only [Complex.mul_im, Complex.natCast_re, Complex.natCast_im, zero_mul, add_zero]
    positivity
  have s1 := summable_norm_oddTerm (him a1 h1)
  have s2 := summable_norm_oddTerm (him a2 h2)
  have s3 := summable_norm_oddTerm (him a3 h3)
  have s4 := summable_norm_oddTerm (him a4 h4)
  have s12 := summable_norm_pair s1 s2
  have s34 := summable_norm_pair s3 s4
  have hp := summable_mul_of_summable_norm s12 s34
  rw [← (hasSum_oddTerm (him a1 h1)).tsum_eq, ← (hasSum_oddTerm (him a2 h2)).tsum_eq,
    ← (hasSum_oddTerm (him a3 h3)).tsum_eq, ← (hasSum_oddTerm (him a4 h4)).tsum_eq,
    tsum_mul_tsum_of_summable_norm s1 s2, tsum_mul_tsum_of_summable_norm s3 s4,
    tsum_mul_tsum_of_summable_norm s12 s34]
  let g : (ℕ × ℕ) × (ℕ × ℕ) → ℕ := fun v ↦
    a1 * v.1.1 ^ 2 + a2 * v.1.2 ^ 2 + a3 * v.2.1 ^ 2 + a4 * v.2.2 ^ 2
  let T : ℕ → Finset ((ℕ × ℕ) × (ℕ × ℕ)) := fun D ↦
    ((range (D + 1) ×ˢ range (D + 1)) ×ˢ (range (D + 1) ×ˢ range (D + 1))).filter fun v ↦
      v.1.1 % 2 = 1 ∧ v.1.2 % 2 = 1 ∧ v.2.1 % 2 = 1 ∧ v.2.2 % 2 = 1 ∧
        a1 * v.1.1 ^ 2 + a2 * v.1.2 ^ 2 + a3 * v.2.1 ^ 2 + a4 * v.2.2 ^ 2 = D
  have hT : ∀ v : (ℕ × ℕ) × (ℕ × ℕ), oddTerm (a1 * τ) v.1.1 * oddTerm (a2 * τ) v.1.2 *
      (oddTerm (a3 * τ) v.2.1 * oddTerm (a4 * τ) v.2.2) ≠ 0 → v ∈ T (g v) := fun v hv ↦ by
    have o1 : v.1.1 % 2 = 1 := by by_contra h; apply hv; simp [oddTerm, h]
    have o2 : v.1.2 % 2 = 1 := by by_contra h; apply hv; simp [oddTerm, h]
    have o3 : v.2.1 % 2 = 1 := by by_contra h; apply hv; simp [oddTerm, h]
    have o4 : v.2.2 % 2 = 1 := by by_contra h; apply hv; simp [oddTerm, h]
    have b1 : v.1.1 ≤ v.1.1 ^ 2 := Nat.le_self_pow two_ne_zero _
    have b2 : v.1.2 ≤ v.1.2 ^ 2 := Nat.le_self_pow two_ne_zero _
    have b3 : v.2.1 ≤ v.2.1 ^ 2 := Nat.le_self_pow two_ne_zero _
    have b4 : v.2.2 ≤ v.2.2 ^ 2 := Nat.le_self_pow two_ne_zero _
    simp only [T, g, mem_filter, mem_product, mem_range]
    refine ⟨⟨⟨?_, ?_⟩, ?_, ?_⟩, o1, o2, o3, o4, trivial⟩ <;> nlinarith
  have hg : ∀ D, ∀ v ∈ T D, g v = D := fun D v hv ↦ by
    simp only [T, mem_filter] at hv
    exact hv.2.2.2.2.2
  convert hasSum_fiber_finset hp.hasSum g T hT hg using 1
  funext D
  rw [oddCount, ← nsmul_eq_mul, ← sum_const]
  refine sum_congr rfl fun v hv ↦ ?_
  simp only [T, mem_filter] at hv
  obtain ⟨-, o1, o2, o3, o4, hD⟩ := hv
  simp only [oddTerm, o1, o2, o3, o4, ↓reduceIte]
  rw [← Complex.exp_add, ← Complex.exp_add, ← Complex.exp_add, ← hD]
  congr 1
  push_cast
  ring

/-- The box of `oddCount` can be cut to `nᵢ ≤ √D`. -/
theorem oddCount_eq_sqrt {a1 a2 a3 a4 : ℕ} (h1 : 0 < a1) (h2 : 0 < a2) (h3 : 0 < a3)
    (h4 : 0 < a4) (D : ℕ) :
    oddCount a1 a2 a3 a4 D =
      (((range (Nat.sqrt D + 1) ×ˢ range (Nat.sqrt D + 1)) ×ˢ
        (range (Nat.sqrt D + 1) ×ˢ range (Nat.sqrt D + 1))).filter fun v ↦
        v.1.1 % 2 = 1 ∧ v.1.2 % 2 = 1 ∧ v.2.1 % 2 = 1 ∧ v.2.2 % 2 = 1 ∧
          a1 * v.1.1 ^ 2 + a2 * v.1.2 ^ 2 + a3 * v.2.1 ^ 2 + a4 * v.2.2 ^ 2 = D).card := by
  rw [oddCount]
  congr 1
  ext v
  simp only [mem_filter, mem_product, mem_range]
  have hs : Nat.sqrt D ≤ D := Nat.sqrt_le_self D
  constructor
  · rintro ⟨-, o1, o2, o3, o4, hD⟩
    have q : ∀ (a n : ℕ), 0 < a → a * n ^ 2 ≤ D → n < Nat.sqrt D + 1 := fun a n ha h ↦ by
      have : n ^ 2 ≤ D := le_trans (Nat.le_mul_of_pos_left _ ha) h
      exact Nat.lt_succ_of_le (Nat.le_sqrt'.2 this)
    exact ⟨⟨⟨q a1 _ h1 (by omega), q a2 _ h2 (by omega)⟩, q a3 _ h3 (by omega),
      q a4 _ h4 (by omega)⟩, o1, o2, o3, o4, hD⟩
  · rintro ⟨⟨⟨b1, b2⟩, b3, b4⟩, rest⟩
    exact ⟨⟨⟨by omega, by omega⟩, by omega, by omega⟩, rest⟩

end QSeries.ClassNumber
