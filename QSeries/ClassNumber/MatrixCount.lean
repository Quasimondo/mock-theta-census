module

public import QSeries.ClassNumber.Hurwitz
import Mathlib.Tactic

/-!
# Class number sums as counts of integer matrices

For `n ≥ 1`, the class number sum `Σ_{t² < 4n} H(4n − t²)` of the Kronecker–Hurwitz relation
`Σ_{t∈ℤ} H(4n − t²) = 2σ(n) − λ(n)` is a weighted count of integer matrices
`X = [[A, u], [w, C]]` of determinant `n` whose symmetric part `Ax² + (u + w)xy + Cy²` is a
reduced positive definite form (`sum_hurwitzH_eq_sum_redMat`): the pair `(t, [a, b, c])` with
`b² − 4ac = t² − 4n` corresponds to `A = a`, `u = (b − t)/2`, `w = (b + t)/2`, `C = c` (the
parity `b ≡ t (mod 2)` is forced, `parity_of_sq`). Here `t = w − u`, and `SL₂(ℤ)`-classes of
such `X` under `X ↦ γᵀXγ` are the conjugacy classes of elliptic matrices `J⁻¹X` of determinant
`n` and trace `−t`.

This reduces the relation to the count `Σ_{X} (weight) = Σ_{d∣n} max(d, n/d) + [n = □]/6`
(checked numerically for `n < 60`), which is not proved here.
-/

@[expose] public section

open Finset

namespace QSeries.ClassNumber

open QSeries.Arithmetic.BQF

/-- The traces `t` with `t² < 4n`. -/
def traceSet (n : ℕ) : Finset ℤ := (Icc (-(2 * n : ℤ)) (2 * n)).filter fun t ↦ t ^ 2 < 4 * n

/-- The symmetric part `[A, u + w, C]` of `X = (A, u, w, C) = [[A, u], [w, C]]`. -/
def symPart (X : ℤ × ℤ × ℤ × ℤ) : Form := (X.1, X.2.1 + X.2.2.1, X.2.2.2)

/-- `X = [[A, u], [w, C]]` has determinant `n`, `A > 0`, and reduced symmetric part. -/
def IsRedMat (n : ℕ) (X : ℤ × ℤ × ℤ × ℤ) : Prop :=
  X.1 * X.2.2.2 - X.2.1 * X.2.2.1 = n ∧ 0 < X.1 ∧ |X.2.1 + X.2.2.1| ≤ X.1 ∧ X.1 ≤ X.2.2.2 ∧
    ((|X.2.1 + X.2.2.1| = X.1 ∨ X.1 = X.2.2.2) → 0 ≤ X.2.1 + X.2.2.1)

/-- The matrices of `IsRedMat n` (they lie in the box, `mem_redMat`). -/
def redMat (n : ℕ) : Finset (ℤ × ℤ × ℤ × ℤ) :=
  ((Icc (1 : ℤ) n) ×ˢ (Icc (-(2 * n : ℤ)) (2 * n)) ×ˢ (Icc (-(2 * n : ℤ)) (2 * n)) ×ˢ
    (Icc (1 : ℤ) (2 * n))).filter fun X ↦
    X.1 * X.2.2.2 - X.2.1 * X.2.2.1 = n ∧ 0 < X.1 ∧ |X.2.1 + X.2.2.1| ≤ X.1 ∧
      X.1 ≤ X.2.2.2 ∧ ((|X.2.1 + X.2.2.1| = X.1 ∨ X.1 = X.2.2.2) → 0 ≤ X.2.1 + X.2.2.1)

/-- If `4 ∣ b² − t²` then `b ≡ t (mod 2)`. -/
lemma parity_of_sq {b t : ℤ} (h : (4 : ℤ) ∣ b ^ 2 - t ^ 2) : (2 : ℤ) ∣ b - t := by
  by_contra hc
  have ho : Odd (b - t) := Int.not_even_iff_odd.mp (fun he ↦ hc (even_iff_two_dvd.mp he))
  have ho2 : Odd (b + t) := by
    have : b + t = (b - t) + 2 * t := by ring
    rw [this]; exact ho.add_even (even_two_mul t)
  have : Odd (b ^ 2 - t ^ 2) := by
    have : b ^ 2 - t ^ 2 = (b - t) * (b + t) := by ring
    rw [this]; exact ho.mul ho2
  exact (Int.not_even_iff_odd.mpr this) (even_iff_two_dvd.mpr ((dvd_trans ⟨2, by norm_num⟩ h)))

lemma mem_redMat {n : ℕ} (X : ℤ × ℤ × ℤ × ℤ) : X ∈ redMat n ↔ IsRedMat n X := by
  obtain ⟨A, u, w, C⟩ := X
  simp only [redMat, IsRedMat, mem_filter, mem_product, mem_Icc]
  constructor
  · exact fun h ↦ h.2
  · rintro ⟨hdet, hA, hB, hAC, hbd⟩
    refine ⟨?_, hdet, hA, hB, hAC, hbd⟩
    have hB' := abs_le.mp hB
    -- `4n − t² = 4AC − B² ≥ 3A²` with `B = u + w`, `t = w − u`
    have key : 4 * (n : ℤ) - (w - u) ^ 2 = 4 * A * C - (u + w) ^ 2 := by
      rw [← hdet]; ring
    have hB2 : (u + w) ^ 2 ≤ A ^ 2 := by nlinarith
    have hAC2 : A * A ≤ A * C := by nlinarith
    have h3 : 3 * A ^ 2 + (w - u) ^ 2 ≤ 4 * n := by nlinarith
    have hAn : A ≤ n := by nlinarith
    have hCn : C ≤ 2 * n := by nlinarith
    have ht : (w - u) ^ 2 ≤ 4 * (n : ℤ) := by nlinarith
    have ht' : |w - u| ≤ 2 * n := by
      rw [abs_le]; constructor <;> nlinarith
    rw [abs_le] at ht'
    refine ⟨⟨by omega, hAn⟩, ⟨by omega, by omega⟩, ⟨by omega, by omega⟩, ⟨by omega, hCn⟩⟩

/-- **Matrix form of the class number sum.** For `n ≥ 1`,
`Σ_{t² < 4n} H(4n − t²) = Σ_{X} w(sym X)` over the integer matrices `X = [[A, u], [w, C]]` of
determinant `n` with `A > 0` and reduced symmetric part `[A, u + w, C]`, weighted by
`formWeight`. -/
theorem sum_hurwitzH_eq_sum_redMat {n : ℕ} (hn : 0 < n) :
    ∑ t ∈ traceSet n, hurwitzH (4 * n - t ^ 2).toNat =
      ∑ X ∈ redMat n, formWeight (symPart X) := by
  have hpos : ∀ t ∈ traceSet n, 0 < (4 * (n : ℤ) - t ^ 2).toNat := by
    intro t ht
    simp only [traceSet, mem_filter] at ht
    omega
  rw [sum_congr rfl fun t ht ↦ hurwitzH_of_pos (hpos t ht), sum_sigma']
  have hcast : ∀ t ∈ traceSet n, (((4 * (n : ℤ) - t ^ 2).toNat : ℕ) : ℤ) = 4 * n - t ^ 2 := by
    intro t ht
    have := hpos t ht
    omega
  refine sum_bij' (fun x _ ↦ (x.2.1, (x.2.2.1 - x.1) / 2, (x.2.2.1 + x.1) / 2, x.2.2.2))
    (fun X _ ↦ ⟨X.2.2.1 - X.2.1, symPart X⟩) ?_ ?_ ?_ ?_ ?_
  · rintro ⟨t, a, b, c⟩ hx
    rw [mem_sigma] at hx
    obtain ⟨ht, hf⟩ := hx
    have hD := hcast t ht
    have hf' := (mem_red (hpos t ht) _).mp hf
    simp only [IsRed] at hf'
    obtain ⟨hdisc, hb, hac, hbd⟩ := hf'
    rw [hD] at hdisc
    obtain ⟨k, hk⟩ := parity_of_sq (b := b) (t := t) ⟨a * c - n, by linear_combination hdisc⟩
    have hb' : b = t + 2 * k := by linarith
    subst hb'
    have e1 : (t + 2 * k - t) / 2 = k := by omega
    have e2 : (t + 2 * k + t) / 2 = t + k := by omega
    rw [mem_redMat]
    simp only [IsRedMat, e1, e2]
    have ha : 0 < a := by
      rcases abs_nonneg (t + 2 * k) |>.lt_or_eq with h | h
      · linarith
      · have h0 : t + 2 * k = 0 := by
          rcases abs_eq_zero.mp h.symm with h'; exact h'
        have : 0 < 4 * (n : ℤ) - t ^ 2 := by
          simp only [traceSet, mem_filter] at ht; omega
        nlinarith
    refine ⟨?_, ha, ?_, hac, ?_⟩
    · have h4 : 4 * (a * c - k * (t + k) - n) = 0 := by linear_combination (-1 : ℤ) * hdisc
      omega
    · rwa [show k + (t + k) = t + 2 * k by ring]
    · rwa [show k + (t + k) = t + 2 * k by ring]
  · rintro X hX
    rw [mem_redMat] at hX
    obtain ⟨hdet, hA, hB, hAC, hbd⟩ := hX
    rw [mem_sigma]
    have ht : X.2.2.1 - X.2.1 ∈ traceSet n := by
      simp only [traceSet, mem_filter, mem_Icc]
      have hB' := abs_le.mp hB
      have hB2 : (X.2.1 + X.2.2.1) ^ 2 ≤ X.1 ^ 2 := by nlinarith
      have hAC2 : X.1 * X.1 ≤ X.1 * X.2.2.2 := by nlinarith
      have key : (X.2.2.1 - X.2.1) ^ 2 + 3 * X.1 ^ 2 ≤ 4 * n := by
        rw [← hdet]; nlinarith
      have hlt : (X.2.2.1 - X.2.1) ^ 2 < 4 * n := by nlinarith
      refine ⟨⟨?_, ?_⟩, hlt⟩ <;> nlinarith
    refine ⟨ht, ?_⟩
    rw [mem_red (hpos _ ht), IsRed, hcast _ ht]
    simp only [symPart]
    exact ⟨by rw [← hdet]; ring, hB, hAC, hbd⟩
  · rintro ⟨t, a, b, c⟩ hx
    rw [mem_sigma] at hx
    obtain ⟨ht, hf⟩ := hx
    have hD := hcast t ht
    have hf' := (mem_red (hpos t ht) _).mp hf
    obtain ⟨hdisc, -⟩ := hf'
    rw [hD] at hdisc
    obtain ⟨k, hk⟩ := parity_of_sq (b := b) (t := t) ⟨a * c - n, by linear_combination hdisc⟩
    have hb' : b = t + 2 * k := by linarith
    subst hb'
    have e1 : (t + 2 * k - t) / 2 = k := by omega
    have e2 : (t + 2 * k + t) / 2 = t + k := by omega
    simp only [symPart, e1, e2]
    rw [show t + k - k = t by ring, show k + (t + k) = t + 2 * k by ring]
  · rintro ⟨A, u, w, C⟩ _
    simp only [symPart]
    rw [show (u + w + (w - u)) / 2 = w by omega, show (u + w - (w - u)) / 2 = u by omega]
  · rintro ⟨t, a, b, c⟩ hx
    rw [mem_sigma] at hx
    obtain ⟨ht, hf⟩ := hx
    have hD := hcast t ht
    have hf' := (mem_red (hpos t ht) _).mp hf
    obtain ⟨hdisc, -⟩ := hf'
    rw [hD] at hdisc
    obtain ⟨k, hk⟩ := parity_of_sq (b := b) (t := t) ⟨a * c - n, by linear_combination hdisc⟩
    have hb' : b = t + 2 * k := by linarith
    subst hb'
    have e1 : (t + 2 * k - t) / 2 = k := by omega
    have e2 : (t + 2 * k + t) / 2 = t + k := by omega
    simp only [symPart, e1, e2]
    rw [show k + (t + k) = t + 2 * k by ring]

end QSeries.ClassNumber
