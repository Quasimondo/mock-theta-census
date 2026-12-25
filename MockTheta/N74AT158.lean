module

public import MockTheta.N74AT160
import Mathlib.Tactic

/-!
# v166 Theorem 158: the expansion of both classes near `q = −1`

The case `ζ = −1` (`N = 2`, `M = 1`) of v168 Theorem 160 (`n74_a_T160`): there
`π²/(15N²) = π²/60` and `ν(J) = ⌊(J + 1)/2⌋ = ⌈J/2⌉`.
-/

@[expose] public section

open Finset Complex QSeries.Analytic Filter Topology

noncomputable section

namespace MockTheta.N74

open MockTheta.N55

lemma n74_a_neg_one_prim : IsPrimitiveRoot (-1 : ℂ) (2 * 1) :=
  IsPrimitiveRoot.neg_one 0 (by norm_num)

lemma n74_a_H_one : n74_a_H 1 = Real.pi ^ 2 / 60 := by
  unfold n74_a_H; norm_num

/-- **v166 Theorem 158** (the error bounds). At `q = −e^{−t}`, for even `e = 2k ≥ 0` and
`J ≥ 0` there are `C, t₀ > 0` with, for `0 < t ≤ t₀`:
for `r ≥ 1`, `|𝔉_B(2r − 1, e) + 2Σ_{j=1}^{J}(−q)_{j−1}q^{j(1−r)}Φ(e − 2j)| ≤
C·t^{⌈J/2⌉−2}e^{π²/(60t)}`; for odd `d = 2k₀ − 1`, `|𝔉_A(d, e) − Σ_{0≤n<k₀}T_n(e)π_{k₀−n} −
2Σ_{j=1}^{J}(−1)^{j−1}(−q)_{j−1}q^{j(1−k₀)}Φ^{≥k₀}(e + 2j)| ≤ C·t^{⌈J/2⌉−3}e^{π²/(60t)}`.

Scope: the case `ζ = −1` of `n74_a_T160` (same notation: `q = (−1)·e^{−t}`, `𝔉_B = n74_a_FB`,
`𝔉_A = n74_a_FA`, `Φ = n74_a_Phi`, `Φ^{≥k₀} = n74_a_Phige` with `max(k₀, 0)`, the text's `j`
is `j + 1`, `⌈J/2⌉ = (J + 1)/2`). Not formalised: the side remarks of §0 item 4 (the
divergence of the full series over `j` for class B, and that `Φ(e ∓ 2j)` is a combination of
`f₀, f₁, 1`, which is Lemma P156).
[formalises: v166 Theorem 158 (the error bounds)] -/
theorem n74_a_T158 (k J : ℕ) :
    (∀ r : ℕ, 1 ≤ r → ∃ C t₀ : ℝ, 0 < t₀ ∧ ∀ t : ℝ, 0 < t → t ≤ t₀ →
      ‖n74_a_FB (-1) t r k + 2 * ∑ j ∈ range J,
          qPochhammer (-(-1 * cexp (-t))) (-1 * cexp (-t)) j *
          (-1 * cexp (-t)) ^ (((j + 1 : ℕ) : ℤ) * (1 - r)) * n74_a_Phi (-1) t (k - (j + 1 : ℕ))‖ ≤
        C * t ^ ((J + 1) / 2) / t ^ 2 * Real.exp (Real.pi ^ 2 / 60 / t)) ∧
    (∀ k₀ : ℤ, ∃ C t₀ : ℝ, 0 < t₀ ∧ ∀ t : ℝ, 0 < t → t ≤ t₀ →
      ‖n74_a_FA (-1) t k₀ k - ∑ n ∈ range k₀.toNat,
          n74_a_T (-1) t k n * n55d_G (-1 * cexp (-t)) (-(-1 * cexp (-t)) ^ (k₀ - n)) -
        2 * ∑ j ∈ range J, (-1) ^ j * qPochhammer (-(-1 * cexp (-t))) (-1 * cexp (-t)) j *
          (-1 * cexp (-t)) ^ (((j + 1 : ℕ) : ℤ) * (1 - k₀)) *
            n74_a_Phige (-1) t k₀.toNat (k + (j + 1 : ℕ))‖ ≤
        C * t ^ ((J + 1) / 2) / t ^ 3 * Real.exp (Real.pi ^ 2 / 60 / t)) := by
  have h := n74_a_T160 n74_a_neg_one_prim one_pos k J
  rw [n74_a_H_one] at h
  simpa using h

end MockTheta.N74
