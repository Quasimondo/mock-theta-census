module

public import QSeries.IndefTwo.ThetaHatLin
import Mathlib.Tactic

/-!
# Character sums over cosets of `N₁ℤ × N₂ℤ` and integral twists

* `summable_of_coset`: a function on `ℤ²` is summable if its restrictions to the `N₁N₂` cosets of
  `N₁ℤ × N₂ℤ` are absolutely summable;
* `tsum_coset_char`: for an `(N₁, N₂)`-periodic weight `χ` and a function `T` on `ℝ²`,
  `Σ_{j,l} χ(j, l)·Σ_{n∈ℤ²} T((j/N₁, l/N₂) + n) = Σ_{x∈ℤ²} χ(x)·T(x₁/N₁, x₂/N₂)`
  (`summable_coset_char`: the right side converges absolutely);
* `thetaHatLin_twist`: `Θ̂_w(a, b) = e(B(a, b))·Θ̂_w(a, 0)` if `B(ℤ², b) ⊆ ℤ`.
-/

@[expose] public section

noncomputable section

open Complex Real
open QSeries.Indefinite

namespace QSeries.IndefTwo

/-- A function on `ℤ²` whose restrictions to the cosets of `N₁ℤ × N₂ℤ` are absolutely summable is
summable. -/
theorem summable_of_coset (N1 N2 : ℕ) [NeZero N1] [NeZero N2] (F : ℤ × ℤ → ℂ)
    (h : ∀ (j : Fin N1) (l : Fin N2),
      Summable fun n : ℤ × ℤ ↦ ‖F (n.1 * N1 + j, n.2 * N2 + l)‖) : Summable F := by
  let e : (Fin N1 × Fin N2) × (ℤ × ℤ) ≃ ℤ × ℤ :=
    ((Equiv.prodProdProdComm (Fin N1) (Fin N2) ℤ ℤ).trans
      ((Equiv.prodComm _ _).prodCongr (Equiv.prodComm _ _))).trans
      ((Int.divModEquiv N1).symm.prodCongr (Int.divModEquiv N2).symm)
  have he : ∀ p, e p = (p.2.1 * N1 + p.1.1, p.2.2 * N2 + p.1.2) := fun p ↦ by
    simp [e, Int.divModEquiv]
  rw [← e.summable_iff]
  refine Summable.of_norm ?_
  refine (summable_prod_of_nonneg (fun _ ↦ norm_nonneg _)).2 ⟨fun x ↦ ?_, ?_⟩
  · simpa only [Function.comp, he] using h x.1 x.2
  · exact Summable.of_finite

/-- **Integral twists**: if `B(n, b) ∈ ℤ` for all `n ∈ ℤ²`, then
`Θ̂_w(a, b) = e(B(a, b))·Θ̂_w(a, 0)`. -/
theorem thetaHatLin_twist (N1 N2 : ℝ) (w c1 c2 a b : ℝ × ℝ) (τ : ℂ)
    (hb : ∀ n : ℤ × ℤ, ∃ z : ℤ, Bf N1 N2 ((n.1 : ℝ), (n.2 : ℝ)) b = z) :
    thetaHatLin N1 N2 w c1 c2 a b τ =
      cexp (2 * π * I * Bf N1 N2 a b) * thetaHatLin N1 N2 w c1 c2 a 0 τ := by
  rw [thetaHatLin, thetaHatLin, ← tsum_mul_left]
  refine tsum_congr fun n ↦ ?_
  obtain ⟨z, hz⟩ := hb n
  have hB : Bf N1 N2 (lpt a n) b = Bf N1 N2 a b + z := by
    rw [← hz]; simp only [Bf, lpt, Prod.fst_add, Prod.snd_add]; ring
  have h0 : Bf N1 N2 (lpt a n) 0 = 0 := by simp [Bf]
  simp only [linTerm, hB, h0]
  have he : cexp (2 * π * I * ((Bf N1 N2 a b + z : ℝ) : ℂ)) = cexp (2 * π * I * Bf N1 N2 a b) := by
    push_cast
    rw [show 2 * π * I * (Bf N1 N2 a b + z) = 2 * π * I * Bf N1 N2 a b + z * (2 * π * I) by ring,
      Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]
  rw [he]
  simp only [ofReal_zero, mul_zero, Complex.exp_zero, mul_one]
  ring

/-- The coset points: `(n₁N₁ + j)/N₁, (n₂N₂ + l)/N₂` is `lpt (j/N₁, l/N₂) n`. -/
lemma coset_pt (N1 N2 : ℕ) [NeZero N1] [NeZero N2] (j l : ℕ) (n : ℤ × ℤ) :
    ((((n.1 * N1 + j : ℤ) : ℝ) / N1, ((n.2 * N2 + l : ℤ) : ℝ) / N2) : ℝ × ℝ) =
      lpt (((j : ℝ) / N1, (l : ℝ) / N2)) n := by
  have h1 : (N1 : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (NeZero.ne N1)
  have h2 : (N2 : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (NeZero.ne N2)
  simp only [lpt, Prod.mk_add_mk, Prod.mk.injEq]
  push_cast
  constructor <;> field_simp <;> ring

variable (N1 N2 : ℕ) [NeZero N1] [NeZero N2] (χ : ℤ × ℤ → ℂ)
  (hχ : ∀ x n : ℤ × ℤ, χ (n.1 * N1 + x.1, n.2 * N2 + x.2) = χ x) (T : ℝ × ℝ → ℂ)
  (hT : ∀ (j : Fin N1) (l : Fin N2),
    Summable fun n ↦ ‖T (lpt ((((j : ℕ) : ℝ) / N1, ((l : ℕ) : ℝ) / N2)) n)‖)
  (hb : ∃ B : ℝ, ∀ x, ‖χ x‖ ≤ B)

include hχ hT hb in
/-- Absolute convergence of `Σ_{x∈ℤ²} χ(x)·T(x₁/N₁, x₂/N₂)` for a bounded periodic `χ`. -/
theorem summable_coset_char :
    Summable fun x : ℤ × ℤ ↦ χ x * T (((x.1 : ℝ) / N1, (x.2 : ℝ) / N2)) := by
  obtain ⟨B, hB⟩ := hb
  refine summable_of_coset N1 N2 _ fun j l ↦ ?_
  refine Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun n ↦ ?_) ((hT j l).mul_left B)
  rw [norm_mul]
  have e := coset_pt N1 N2 j l n
  dsimp only
  rw [e]
  exact mul_le_mul_of_nonneg_right (hB _) (norm_nonneg _)

include hχ hT hb in
/-- **Character sums over cosets**: `Σ_{j,l} χ(j, l)·Σ_n T((j/N₁, l/N₂) + n) =
Σ_{x∈ℤ²} χ(x)·T(x₁/N₁, x₂/N₂)` for an `(N₁, N₂)`-periodic bounded `χ`. -/
theorem tsum_coset_char :
    ∑ j : Fin N1, ∑ l : Fin N2, χ ((j : ℕ), (l : ℕ)) *
        ∑' n, T (lpt ((((j : ℕ) : ℝ) / N1, ((l : ℕ) : ℝ) / N2)) n) =
      ∑' x : ℤ × ℤ, χ x * T (((x.1 : ℝ) / N1, (x.2 : ℝ) / N2)) := by
  rw [tsum_coset N1 N2 _ (summable_coset_char N1 N2 χ hχ T hT hb)]
  refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun l _ ↦ ?_
  rw [← tsum_mul_left]
  refine tsum_congr fun n ↦ ?_
  have e := coset_pt N1 N2 j l n
  dsimp only
  rw [e]
  congr 1
  have := hχ ((j : ℕ), (l : ℕ)) n
  simpa using this.symm

end QSeries.IndefTwo
