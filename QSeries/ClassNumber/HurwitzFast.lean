module

public import QSeries.ClassNumber.Hurwitz
import Mathlib.Tactic

/-!
# A fast formula for the Hurwitz class number

`BQF.red N` is cut out of a box of size `~2N³`, which is too large for kernel evaluation. A
reduced form `[a, b, c]` of discriminant `−N` has `3a² ≤ N`, and `c = (b² + N)/(4a)` is
determined by `(a, b)`; so `H(N)` is a sum over the pairs `(a, b)` with `1 ≤ a ≤ √N`,
`|b| ≤ √N` (`redAB`, `red_eq_image`, `hurwitzH_eq_sum_redAB`). This is the form used for
kernel checks of class number identities.
-/

@[expose] public section

open Finset

namespace QSeries.ClassNumber

open QSeries.Arithmetic.BQF

/-- The third coefficient `c = (b² + N)/(4a)` determined by `(a, b)`. -/
def redC (N : ℕ) (p : ℤ × ℤ) : ℤ := (p.2 ^ 2 + N) / (4 * p.1)

/-- The pairs `(a, b)` of reduced forms `[a, b, (b² + N)/(4a)]` of discriminant `−N`. -/
def redAB (N : ℕ) : Finset (ℤ × ℤ) :=
  ((Icc (1 : ℤ) (Nat.sqrt N : ℤ)) ×ˢ (Icc (-(Nat.sqrt N : ℤ)) (Nat.sqrt N : ℤ))).filter
    fun p ↦ (p.2 ^ 2 + N) % (4 * p.1) = 0 ∧ |p.2| ≤ p.1 ∧ p.1 ≤ redC N p ∧
      ((|p.2| = p.1 ∨ p.1 = redC N p) → 0 ≤ p.2)

lemma le_sqrt_of_sq_le {a : ℤ} {N : ℕ} (ha : 0 ≤ a) (h : a ^ 2 ≤ N) : a ≤ (Nat.sqrt N : ℤ) := by
  lift a to ℕ using ha
  have h' : a ^ 2 ≤ N := by exact_mod_cast h
  exact_mod_cast Nat.le_sqrt'.2 h'

/-- `red N` is the image of `redAB N` under `(a, b) ↦ [a, b, (b² + N)/(4a)]`. -/
theorem red_eq_image {N : ℕ} (hN : 0 < N) :
    red N = (redAB N).image fun p ↦ (p.1, p.2, redC N p) := by
  ext ⟨a, b, c⟩
  rw [mem_red hN, mem_image]
  constructor
  · intro hf
    have ha := IsRed.pos hN hf
    obtain ⟨h1, h2, h3, h4⟩ := hf
    have h4a : (4 * a) ≠ 0 := by positivity
    have hc : redC N (a, b) = c := by
      unfold redC
      simp only
      rw [h1, mul_comm (4 * a) c, Int.mul_ediv_cancel _ h4a]
    have hb1 := neg_abs_le b
    have hb2 := le_abs_self b
    have hbb : b ^ 2 ≤ a ^ 2 := sq_le_sq' (by linarith) (by linarith)
    have hac : a * a ≤ a * c := mul_le_mul_of_nonneg_left h3 (by linarith)
    have haN : a ^ 2 ≤ N := by nlinarith
    have hbN : b ^ 2 ≤ N := by nlinarith
    have hsa := le_sqrt_of_sq_le ha.le haN
    have hsb := le_sqrt_of_sq_le (abs_nonneg b) (by rwa [sq_abs])
    refine ⟨(a, b), ?_, by rw [hc]⟩
    simp only [redAB, mem_filter, mem_product, mem_Icc, hc]
    refine ⟨⟨⟨by omega, hsa⟩, ⟨by linarith, by linarith⟩⟩, ?_, h2, h3, h4⟩
    rw [h1, mul_comm (4 * a) c]
    exact Int.mul_emod_left c (4 * a)
  · rintro ⟨⟨a', b'⟩, hp, he⟩
    simp only [Prod.mk.injEq] at he
    obtain ⟨rfl, rfl, rfl⟩ := he
    simp only [redAB, mem_filter, mem_product, mem_Icc] at hp
    obtain ⟨⟨⟨ha1, -⟩, -⟩, hdvd, h2, h3, h4⟩ := hp
    refine ⟨?_, h2, h3, h4⟩
    simp only
    unfold redC
    simp only
    rw [Int.mul_ediv_cancel' (Int.dvd_of_emod_eq_zero hdvd)]

lemma redC_injOn (N : ℕ) :
    Set.InjOn (fun p : ℤ × ℤ ↦ (p.1, p.2, redC N p)) (redAB N : Set (ℤ × ℤ)) := by
  intro p _ q _ h
  simp only [Prod.mk.injEq] at h
  exact Prod.ext h.1 h.2.1

/-- **Fast formula**: `H(N) = Σ_{(a, b) ∈ redAB N} w([a, b, (b² + N)/(4a)])` for `N > 0`. -/
theorem hurwitzH_eq_sum_redAB {N : ℕ} (hN : 0 < N) :
    hurwitzH N = ∑ p ∈ redAB N, formWeight (p.1, p.2, redC N p) := by
  rw [hurwitzH_of_pos hN, red_eq_image hN, sum_image (redC_injOn N)]

/-- The kernel-friendly class number: `H(N)` for `N > 0` by `redAB`, `−1/12` for `N = 0`. -/
def hurwitzFast (N : ℕ) : ℚ :=
  if N = 0 then -1 / 12 else ∑ p ∈ redAB N, formWeight (p.1, p.2, redC N p)

theorem hurwitzH_eq_fast (N : ℕ) : hurwitzH N = hurwitzFast N := by
  rcases Nat.eq_zero_or_pos N with rfl | hN
  · simp [hurwitzH, hurwitzFast]
  · rw [hurwitzH_eq_sum_redAB hN]
    simp [hurwitzFast, hN.ne']

example : hurwitzFast 23 = 3 := by decide +kernel

example : hurwitzFast 12 = 4 / 3 := by decide +kernel

end QSeries.ClassNumber
