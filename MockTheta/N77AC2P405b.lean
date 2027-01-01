module

public import MockTheta.N77AC1P405
public import MockTheta.N77AC1T330
public import QSeries.Analytic.RogersFineInf
import Mathlib.Tactic

/-!
# v286 Lemma P405 (b): `g₃,₃(w⁻¹; Q⁻¹) = ψ₁(w; Q)`

`ψ₁(w; Q) = −w Σ_n (−1)ⁿ w^{3n} Q^{(3n²−n)/2}(1 + wQⁿ)` (`n77_ac2_psi1`; the exponent is written
`3·n(n−1)/2 + n`). The proof is the text's: invert the Pochhammer symbols
(`n77_ac1_poch_inv`) and apply the Rogers–Fine identity in the limit `α → ∞`
(`QSeries.Analytic.RogersFineInf.hasSum_rfInf`) with base `Q`, `β = wQ`, `c = w²`.
-/

@[expose] public section

open Finset Filter Topology
open scoped QTheory

noncomputable section

namespace MockTheta.N77

open QSeries.Analytic.RogersFineInf QSeries.Analytic.RogersFineZero

/-- The terms `(−1)ⁿ w^{3n} Q^{(3n²−n)/2}(1 + wQⁿ)` of `ψ₁(w; Q)/(−w)`. -/
def n77_ac2_psi1t (w Q : ℂ) (n : ℕ) : ℂ :=
  (-1) ^ n * w ^ (3 * n) * Q ^ (3 * n.choose 2 + n) * (1 + w * Q ^ n)

/-- `ψ₁(w; Q) = −w Σ_n (−1)ⁿ w^{3n} Q^{(3n²−n)/2}(1 + wQⁿ)`. -/
def n77_ac2_psi1 (w Q : ℂ) : ℂ := -w * ∑' n : ℕ, n77_ac2_psi1t w Q n

/-- The terms `(Q⁻¹/w⁻¹)ⁿ/(w⁻¹; Q⁻¹)_{n+1}` of `g₃,₃(w⁻¹; Q⁻¹)`. -/
def n77_ac2_g33it (w Q : ℂ) (n : ℕ) : ℂ := (Q⁻¹ / w⁻¹) ^ n / (w⁻¹; Q⁻¹)_(n + 1)

/-- The terms `(−1)^{n+1} w^{2n+1} Q^{n(n−1)/2}/(w; Q)_{n+1}` of the middle series. -/
def n77_ac2_g33mt (w Q : ℂ) (n : ℕ) : ℂ :=
  (-1) ^ (n + 1) * w ^ (2 * n + 1) * Q ^ n.choose 2 / (w; Q)_(n + 1)

lemma n77_ac2_poch_ne {w Q : ℂ} (hw : ∀ k : ℕ, w * Q ^ k ≠ 1) (n : ℕ) : (w; Q)_n ≠ 0 := by
  rw [qPochhammer, prod_ne_zero_iff]
  intro i _ h
  exact hw i (by linear_combination -h)

lemma n77_ac2_Bp (w Q : ℂ) (n : ℕ) : Bp Q (w * Q) (w ^ 2) n = (w * Q) ^ n * (w; Q)_n := by
  induction n with
  | zero => simp [Bp]
  | succ n ih =>
    rw [Bp, prod_range_succ, ← Bp, ih, qPochhammer_succ']
    ring

lemma n77_ac2_g33it_eq {w Q : ℂ} (hQ : Q ≠ 0) (hw0 : w ≠ 0) (hw : ∀ k : ℕ, w * Q ^ k ≠ 1)
    (n : ℕ) : n77_ac2_g33it w Q n = n77_ac2_g33mt w Q n := by
  have h := n77_ac1_poch_inv (a := w) (q := Q) hw0 hQ (n + 1)
  have hp := n77_ac2_poch_ne hw (n + 1)
  have hX : w ^ (n + 1) * Q ^ (n + 1).choose 2 ≠ 0 := by positivity
  have hP : (w⁻¹; Q⁻¹)_(n + 1) = (-1) ^ (n + 1) * (w; Q)_(n + 1) /
      (w ^ (n + 1) * Q ^ (n + 1).choose 2) := by
    rw [eq_div_iff hX, ← mul_assoc, h]
  have hs : ((-1 : ℂ) ^ (n + 1)) * (-1) ^ (n + 1) = 1 := by rw [← mul_pow]; simp
  have hQw : (w ^ n / Q ^ n) * (w ^ (n + 1) * Q ^ (n.choose 2 + n)) =
      w ^ (2 * n + 1) * Q ^ n.choose 2 := by
    rw [pow_add Q]; field_simp; ring
  rw [n77_ac2_g33it, n77_ac2_g33mt, hP, choose_succ, div_div_eq_mul_div,
    show Q⁻¹ / w⁻¹ = w / Q by field_simp, div_pow, hQw,
    div_eq_div_iff (mul_ne_zero (pow_ne_zero _ (by norm_num)) hp) hp]
  linear_combination (-(w ^ (2 * n + 1) * Q ^ n.choose 2 * (w; Q)_(n + 1))) * hs

/-- **v286 Lemma P405 (b)**: `g₃,₃(w⁻¹; Q⁻¹) = Σ_n (−1)^{n+1}w^{2n+1}Q^{n(n−1)/2}/(w; Q)_{n+1}
= ψ₁(w; Q)`, with both series convergent (and termwise equal) and the series of `ψ₁` convergent.
Scope: `0 < ‖Q‖ < 1`, `w ≠ 0` and `wQ^k ≠ 1` for `k ≥ 0` (the text excludes all of `Q^ℤ`);
`g₃,₃(w⁻¹; Q⁻¹)` is `n77_ac1_g33 w⁻¹ Q⁻¹`, and the sums are stated as `HasSum`.
[formalises: v286 Lemma P405 (b)] -/
theorem n77_ac2_lemmaP405_b {w Q : ℂ} (hQ0 : Q ≠ 0) (hQ : ‖Q‖ < 1) (hw0 : w ≠ 0)
    (hw : ∀ k : ℕ, w * Q ^ k ≠ 1) :
    HasSum (n77_ac2_g33it w Q) (n77_ac2_psi1 w Q) ∧
      HasSum (n77_ac2_g33mt w Q) (n77_ac2_psi1 w Q) ∧
      HasSum (n77_ac2_psi1t w Q) (n77_ac2_psi1 w Q / (-w)) ∧
      n77_ac1_g33 w⁻¹ Q⁻¹ = n77_ac2_psi1 w Q := by
  have hwp := n77_ac2_poch_ne hw
  have hβ : ∀ n, (w * Q; Q)_n ≠ 0 := fun n ↦ by
    have := poch_shift_ne hwp 1 n; rwa [pow_one] at this
  have hw1 : (1 : ℂ) - w ≠ 0 := by have := hwp 1; rwa [qPochhammer_one] at this
  have hRF := hasSum_rfInf (c := w ^ 2) hQ hβ
  -- `R = (1 − w)·ψ₁-terms`
  have hR : ∀ n, R Q (w * Q) (w ^ 2) n = (1 - w) * n77_ac2_psi1t w Q n := by
    intro n
    have e1 : (w; Q)_(n + 1) = (w; Q)_n * (1 - w * Q ^ n) := qPochhammer_succ'
    have e2 : (w; Q)_(n + 1) = (1 - w) * (w * Q; Q)_n := qPochhammer_succ
    have hn1 := hwp (n + 1)
    rw [e1] at hn1
    have hf : (1 : ℂ) - w * Q ^ n ≠ 0 := right_ne_zero_of_mul hn1
    have e3 : (w * Q; Q)_n = (w; Q)_n * (1 - w * Q ^ n) / (1 - w) := by
      rw [← e1, e2]; field_simp
    have hn := hwp n
    rw [R, n77_ac2_Bp, e3, n77_ac2_psi1t]
    field_simp
    rw [show (-w ^ 2) ^ n = (-1) ^ n * w ^ (2 * n) by rw [neg_pow, pow_mul],
      show w ^ (3 * n) = w ^ (2 * n) * w ^ n by rw [← pow_add]; ring_nf, pow_add, mul_pow,
      show Q ^ (2 * n) = Q ^ n * Q ^ n by rw [← pow_add]; ring_nf]
    ring
  have hRF' : HasSum (n77_ac2_psi1t w Q) ((1 - w)⁻¹ * Gs Q (w * Q) (w ^ 2)) := by
    have := hRF.mul_left (1 - w)⁻¹
    refine this.congr_fun fun n ↦ ?_
    rw [hR]; field_simp
  have hpsi : n77_ac2_psi1 w Q = -w * ((1 - w)⁻¹ * Gs Q (w * Q) (w ^ 2)) := by
    rw [n77_ac2_psi1, hRF'.tsum_eq]
  -- the middle series
  have hG := (summable_G_terms (c := w ^ 2) hQ hβ).hasSum.mul_left (-w * (1 - w)⁻¹)
  have hmid : HasSum (n77_ac2_g33mt w Q) (n77_ac2_psi1 w Q) := by
    rw [hpsi, show -w * ((1 - w)⁻¹ * Gs Q (w * Q) (w ^ 2)) =
      -w * (1 - w)⁻¹ * Gs Q (w * Q) (w ^ 2) by ring]
    refine hG.congr_fun fun n ↦ ?_
    have e2 : (w; Q)_(n + 1) = (1 - w) * (w * Q; Q)_n := qPochhammer_succ
    have hn := hβ n
    rw [n77_ac2_g33mt, e2, show (-w ^ 2) ^ n = (-1) ^ n * w ^ (2 * n) by rw [neg_pow, pow_mul]]
    field_simp
    ring
  have hinv : HasSum (n77_ac2_g33it w Q) (n77_ac2_psi1 w Q) :=
    hmid.congr_fun fun n ↦ n77_ac2_g33it_eq hQ0 hw0 hw n
  refine ⟨hinv, hmid, ?_, ?_⟩
  · rw [hpsi, show -w * ((1 - w)⁻¹ * Gs Q (w * Q) (w ^ 2)) / -w =
      (1 - w)⁻¹ * Gs Q (w * Q) (w ^ 2) by field_simp]
    exact hRF'
  · rw [← hinv.tsum_eq, n77_ac1_g33]
    rfl

end MockTheta.N77
