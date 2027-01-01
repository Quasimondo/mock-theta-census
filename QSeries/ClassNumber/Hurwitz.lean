module

public import QSeries.Arithmetic.BinQuadForm
import Mathlib.Tactic

/-!
# Hurwitz class numbers

The Hurwitz class number `H(N)` (`hurwitzH`) is the number of `SL₂(ℤ)`-classes of positive
definite binary quadratic forms of discriminant `−N` (primitive or not), the classes of
`a(x² + y²)` and `a(x² + xy + y²)` counted with weights `1/2` and `1/3`, and `H(0) = −1/12`. We
compute it as a weighted count of the reduced forms `BQF.red N` (`formWeight`).

* `red_eq_empty_of_mod`, `hurwitzH_eq_zero_of_mod`: `H(N) = 0` for `N ≡ 1, 2 (mod 4)`;
* `hurwitzH_nonneg`, `hurwitzH_pos`: `H(N) ≥ 0` for `N > 0`, `> 0` for `N ≡ 0, 3 (mod 4)`;
* the class number sums `classSum M = Σ_{s ∈ ℤ} H(M − s²)` (`classSum`) and the trivial case of
  the Kronecker–Hurwitz relations, `classSum M = 0` for `M ≡ 2 (mod 4)`
  (`classSum_eq_zero_of_mod_four`); small values.

This is the arithmetic side of Zagier's weight-3/2 Eisenstein series `Σ H(N)q^N + …`; the
relations for `M` odd and `4 ∣ M` are not proved here.
-/

@[expose] public section

open Finset

namespace QSeries.ClassNumber

open QSeries.Arithmetic.BQF

/-- The weight of a reduced form: `1/3` for `[a, a, a]`, `1/2` for `[a, 0, a]`, `1` otherwise. -/
def formWeight (f : Form) : ℚ :=
  if f.2.1 = f.1 ∧ f.1 = f.2.2 then 1 / 3 else if f.2.1 = 0 ∧ f.1 = f.2.2 then 1 / 2 else 1

/-- The Hurwitz class number `H(N)`: the weighted number of reduced forms of discriminant `−N`
for `N > 0`, and `H(0) = −1/12`. -/
def hurwitzH (N : ℕ) : ℚ :=
  if N = 0 then -1 / 12 else ∑ f ∈ red N, formWeight f

lemma formWeight_pos (f : Form) : 0 < formWeight f := by
  unfold formWeight; split_ifs <;> norm_num

lemma hurwitzH_zero : hurwitzH 0 = -1 / 12 := by simp [hurwitzH]

lemma hurwitzH_of_pos {N : ℕ} (hN : 0 < N) : hurwitzH N = ∑ f ∈ red N, formWeight f := by
  simp [hurwitzH, hN.ne']

/-- A positive definite form has discriminant `≡ 0, 1 (mod 4)`: there are no reduced forms of
discriminant `−N` for `N ≡ 1, 2 (mod 4)`. -/
theorem red_eq_empty_of_mod {N : ℕ} (hN : N % 4 = 1 ∨ N % 4 = 2) : red N = ∅ := by
  ext f
  simp only [red, mem_filter, Finset.notMem_empty, iff_false, not_and]
  intro _ h _
  have h4 : ((f.2.1 ^ 2 + N : ℤ)) % 4 = 0 := by
    rw [h]; rw [show 4 * f.1 * f.2.2 = 4 * (f.1 * f.2.2) by ring]; simp
  have hb : f.2.1 ^ 2 % 4 = 0 ∨ f.2.1 ^ 2 % 4 = 1 := by
    rcases Int.emod_two_eq_zero_or_one f.2.1 with h2 | h2
    · left
      obtain ⟨k, hk⟩ : (2 : ℤ) ∣ f.2.1 := Int.dvd_of_emod_eq_zero h2
      rw [hk]; ring_nf; simp
    · right
      have : f.2.1 = 2 * (f.2.1 / 2) + 1 := by omega
      rw [this]; ring_nf; omega
  have hN' : (N : ℤ) % 4 = 1 ∨ (N : ℤ) % 4 = 2 := by omega
  omega

/-- `H(N) = 0` for `N ≡ 1, 2 (mod 4)`. -/
theorem hurwitzH_eq_zero_of_mod {N : ℕ} (hN : N % 4 = 1 ∨ N % 4 = 2) : hurwitzH N = 0 := by
  have h0 : N ≠ 0 := by omega
  simp [hurwitzH, h0, red_eq_empty_of_mod hN]

/-- `H(N) ≥ 0` for `N > 0`. -/
theorem hurwitzH_nonneg {N : ℕ} (hN : 0 < N) : 0 ≤ hurwitzH N := by
  rw [hurwitzH_of_pos hN]
  exact sum_nonneg fun f _ ↦ (formWeight_pos f).le

/-- The principal form `[1, b, (b² + N)/4]` (`b = 0` or `1`) is reduced, so `H(N) > 0` for
`N ≡ 0, 3 (mod 4)`, `N > 0`. -/
theorem hurwitzH_pos {N : ℕ} (hN : 0 < N) (h4 : N % 4 = 0 ∨ N % 4 = 3) : 0 < hurwitzH N := by
  rw [hurwitzH_of_pos hN]
  obtain ⟨b, hb⟩ : ∃ b : ℤ, (b = 0 ∨ b = 1) ∧ (b ^ 2 + N) % 4 = 0 := by
    rcases h4 with h | h
    · exact ⟨0, by simp, by omega⟩
    · exact ⟨1, by simp, by omega⟩
  set c := (b ^ 2 + N) / 4 with hc
  have hmem : ((1 : ℤ), b, c) ∈ red N := by
    simp only [red, mem_filter, mem_product, mem_Icc]
    rcases hb.1 with rfl | rfl <;> refine ⟨⟨?_, ?_, ?_⟩, ?_, ?_, ?_, ?_⟩
    all_goals (try norm_num)
    all_goals omega
  exact sum_pos (fun f _ ↦ formWeight_pos f) ⟨_, hmem⟩

/-- The class number sum `Σ_{s ∈ ℤ} H(M − s²)` (the terms with `s² ≤ M`). -/
def classSum (M : ℕ) : ℚ :=
  ∑ s ∈ Icc (-(M.sqrt : ℤ)) M.sqrt, hurwitzH (M - (s.natAbs) ^ 2)

/-- The Kronecker–Hurwitz relation for `M ≡ 2 (mod 4)`: `Σ_s H(M − s²) = 0`. -/
theorem classSum_eq_zero_of_mod_four {M : ℕ} (hM : M % 4 = 2) : classSum M = 0 := by
  unfold classSum
  refine sum_eq_zero fun s hs ↦ ?_
  have hle : s.natAbs ^ 2 ≤ M := by
    rw [mem_Icc] at hs
    have : s.natAbs ≤ M.sqrt := by omega
    exact (Nat.pow_le_pow_left this 2).trans (Nat.sqrt_le' M)
  apply hurwitzH_eq_zero_of_mod
  have hsq : s.natAbs ^ 2 % 4 = 0 ∨ s.natAbs ^ 2 % 4 = 1 := by
    rcases Nat.even_or_odd s.natAbs with ⟨k, hk⟩ | ⟨k, hk⟩ <;> rw [hk] <;> ring_nf <;> omega
  omega

/-! ## Small values -/

lemma hurwitzH_three : hurwitzH 3 = 1 / 3 := by
  rw [hurwitzH_of_pos (by norm_num)]; decide +kernel

lemma hurwitzH_four : hurwitzH 4 = 1 / 2 := by
  rw [hurwitzH_of_pos (by norm_num)]; decide +kernel

lemma hurwitzH_seven : hurwitzH 7 = 1 := by
  rw [hurwitzH_of_pos (by norm_num)]; decide +kernel

lemma hurwitzH_twelve : hurwitzH 12 = 4 / 3 := by
  rw [hurwitzH_of_pos (by norm_num)]; decide +kernel

end QSeries.ClassNumber
