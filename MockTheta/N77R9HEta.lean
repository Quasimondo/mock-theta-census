module

public import MockTheta.N74NP95
public import QSeries.Analytic.QPochhammerInfSplit
public import QSeries.Analytic.QPochhammerHolo
import Mathlib.Tactic

/-!
# v281 Theorem 318 (2): `ℋ(±1)`, `ℋ(±1/p)` as eta quotients

With `ℋ = ℱ − ℱ̃` (`N74.n74_n_H`) and `E_d = (p^d; p^d)_∞`, for `0 < |p| < 1`:
`ℋ(1)·E₂² = 2(1 − p)E₄³`, `ℋ(1/p)·E₁³E₄³ = (1 − p)E₂⁷`, `ℋ(−1) = 0`,
`ℋ(−1/p) = (1 − p)(p; p²)_∞` and `ℋ(−1/p)·E₂ = (1 − p)E₁`; from `v114` Lemma P95 (iii)
(`N65.n65e_lemmaP95_iii`) and `(a; q)_∞(−a; q)_∞ = (a²; q²)_∞`, `(a; q)_∞ = (a; q²)_∞(aq; q²)_∞`.
-/

open Complex QSeries.Analytic
open scoped QTheory

@[expose] public section

noncomputable section

namespace MockTheta.N77

open MockTheta.N74 MockTheta.N65

variable {p : ℂ}

/-- `E_d = (p^d; p^d)_∞`. -/
def n77_r9_E (p : ℂ) (d : ℕ) : ℂ := qPochhammerInf (p ^ d) (p ^ d)

lemma n77_r9_poch_ne (hp : ‖p‖ < 1) {a q : ℂ} (ha : ‖a‖ < 1) (hq : ‖q‖ ≤ ‖p‖) :
    qPochhammerInf a q ≠ 0 := by
  refine qPochhammerInf_ne_zero a (hq.trans_lt hp) fun i h ↦ ?_
  have : ‖a * q ^ i‖ < 1 := by
    rw [norm_mul, norm_pow]
    exact (mul_le_of_le_one_right (norm_nonneg _)
      (pow_le_one₀ (norm_nonneg _) (hq.trans hp.le))).trans_lt ha
  rw [h, norm_one] at this; exact lt_irrefl _ this

lemma n77_r9_np (hp : ‖p‖ < 1) (k : ℕ) (hk : 1 ≤ k) : ‖p ^ k‖ ≤ ‖p‖ := by
  rw [norm_pow]; exact pow_le_of_le_one (norm_nonneg _) hp.le (by omega)

lemma n77_r9_np_lt (hp : ‖p‖ < 1) (k : ℕ) (hk : 1 ≤ k) : ‖p ^ k‖ < 1 :=
  (n77_r9_np hp k hk).trans_lt hp

lemma n77_r9_npn (hp : ‖p‖ < 1) (k : ℕ) (hk : 1 ≤ k) : ‖-p ^ k‖ < 1 := by
  rw [norm_neg]; exact n77_r9_np_lt hp k hk

/-- **The eta-quotient forms of `ℋ(±1)`, `ℋ(±1/p)`** (v281 Theorem 318 (2), first display): for
`0 < |p| < 1`, `ℋ(1) = 2(1 − p)E₄³/E₂²`, `ℋ(1/p) = (1 − p)E₂⁷/(E₁³E₄³)`, `ℋ(−1) = 0` and
`ℋ(−1/p) = (1 − p)(p; p²)_∞ = (1 − p)E₁/E₂`, with `ℋ = n74_n_H` and `E_d = (p^d; p^d)_∞`.

Scope: the quotients are stated multiplied out (`E₂ ≠ 0` etc. are not needed in the statement).
[formalises: v281 Theorem 318 (2, eta-quotient forms)] -/
theorem n77_r9_H_eta (hp0 : p ≠ 0) (hp : ‖p‖ < 1) :
    n74_n_H p 1 * n77_r9_E p 2 ^ 2 = 2 * (1 - p) * n77_r9_E p 4 ^ 3 ∧
    n74_n_H p (1 / p) * (n77_r9_E p 1 ^ 3 * n77_r9_E p 4 ^ 3) = (1 - p) * n77_r9_E p 2 ^ 7 ∧
    n74_n_H p (-1) = 0 ∧
    n74_n_H p (-1 / p) = (1 - p) * qPochhammerInf p (p ^ 2) ∧
    n74_n_H p (-1 / p) * n77_r9_E p 2 = (1 - p) * n77_r9_E p 1 := by
  have h3 := (n65e_lemmaP95_iii hp hp0).1
  have hp2 : ‖p ^ 2‖ < 1 := n77_r9_np_lt hp 2 (by norm_num)
  -- the basic products
  set A := qPochhammerInf p (p ^ 2) with hA
  set Am := qPochhammerInf (-p) (p ^ 2) with hAm
  set N := qPochhammerInf (-p ^ 2) (p ^ 2) with hN
  set E1 := n77_r9_E p 1
  set E2 := n77_r9_E p 2
  set E4 := n77_r9_E p 4
  have hA0 : A ≠ 0 := n77_r9_poch_ne hp hp (n77_r9_np hp 2 (by norm_num))
  have hE2 : E2 ≠ 0 := n77_r9_poch_ne hp hp2 (n77_r9_np hp 2 (by norm_num))
  -- `E₁ = A·E₂`, `A·Am = (p²; p⁴)`, `E₂ = (p²; p⁴)E₄`, `E₄ = E₂·N`
  have r1 : E1 = A * E2 := by
    simp only [E1, E2, n77_r9_E, pow_one, hA]
    rw [qPochhammerInf_split_an p hp, ← sq]
  have r2 : A * Am = qPochhammerInf (p ^ 2) (p ^ 4) := by
    rw [hA, hAm, qPochhammerInf_mul_neg_an p hp2, ← pow_mul]
  have r3 : E2 = qPochhammerInf (p ^ 2) (p ^ 4) * E4 := by
    simp only [E2, E4, n77_r9_E]
    rw [qPochhammerInf_split_an (p ^ 2) hp2, ← pow_mul, ← pow_add]
  have r4 : E4 = E2 * N := by
    simp only [E2, E4, n77_r9_E, hN]
    rw [qPochhammerInf_mul_neg_an (p ^ 2) hp2, ← pow_mul]
  have hAAN : A * Am * N = 1 := by
    have : E2 * (A * Am * N) = E2 * 1 := by
      rw [mul_one, r2]; linear_combination (-(qPochhammerInf (p ^ 2) (p ^ 4))) * r4 - r3
    exact mul_left_cancel₀ hE2 this
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · -- `y = 1`
    have hP : n65e_P p 1 = Am := by simp [n65e_P, hAm]
    have hAm0 : Am ≠ 0 := by intro h; rw [h] at hAAN; simp at hAAN
    have h := h3 1 one_ne_zero (by rw [hP]; exact hAm0)
    rw [hP] at h
    have hj : n65e_j (-1 * p ^ 2) (p ^ 2) = 2 * N ^ 2 * E2 := by
      have hm1 : qPochhammerInf (p ^ 2 / (-1 * p ^ 2)) (p ^ 2) = 2 * N := by
        rw [show p ^ 2 / (-1 * p ^ 2) = -1 by field_simp, qPochhammerInf_eq_one_sub_mul _ hp2, hN]
        ring_nf
      rw [n65e_j, hm1, show -1 * p ^ 2 = -p ^ 2 by ring]
      simp only [E2, n77_r9_E]; ring
    rw [hj] at h
    have hH : n74_n_H p 1 * (A * Am) = (1 - p) * (2 * N ^ 2 * E2) := by
      rw [n74_n_H, h]; field_simp
    linear_combination (n74_n_H p 1 * E2) * r3 - (n74_n_H p 1 * E2 * E4) * r2 + (E2 * E4) * hH
      - (2 * (1 - p) * E4 * (N * E2 + E4)) * r4
  · -- `y = 1/p`
    have hP : n65e_P p (1 / p) = N := by
      simp only [n65e_P, hN]; congr 1; field_simp
    have hN0 : N ≠ 0 := by intro h; rw [h] at hAAN; simp at hAAN
    have h := h3 (1 / p) (by simpa using hp0) (by rw [hP]; exact hN0)
    rw [hP] at h
    have hj : n65e_j (-(1 / p) * p ^ 2) (p ^ 2) = Am ^ 2 * E2 := by
      rw [n65e_j, show -(1 / p) * p ^ 2 = -p by field_simp,
        show p ^ 2 / -p = -p by field_simp]
      simp only [E2, n77_r9_E, hAm]; ring
    rw [hj] at h
    have hH : n74_n_H p (1 / p) * (A * N) = (1 - p) * (Am ^ 2 * E2) := by
      rw [n74_n_H, h]; field_simp
    rw [r1, r4]
    linear_combination (A ^ 2 * N ^ 2 * E2 ^ 6) * hH
      + ((1 - p) * E2 ^ 7 * (A * Am * N + 1)) * hAAN
  · -- `y = −1`
    have hP : n65e_P p (-1) = A := by simp [n65e_P, hA]
    have h := h3 (-1) (by norm_num) (by rw [hP]; exact hA0)
    have hj : n65e_j (-(-1) * p ^ 2) (p ^ 2) = 0 := by
      rw [n65e_j, show p ^ 2 / (-(-1) * p ^ 2) = 1 by field_simp, qPochhammerInf_one hp2]
      ring
    rw [n74_n_H, h, hj]; simp
  · -- `y = −1/p`
    have hP : n65e_P p (-1 / p) = E2 := by
      simp only [n65e_P, E2, n77_r9_E]; congr 1; field_simp
    have h := h3 (-1 / p) (by simpa using hp0) (by rw [hP]; exact hE2)
    have hj : n65e_j (-(-1 / p) * p ^ 2) (p ^ 2) = A ^ 2 * E2 := by
      rw [n65e_j, show -(-1 / p) * p ^ 2 = p by field_simp,
        show p ^ 2 / p = p by field_simp]
      simp only [E2, n77_r9_E, hA]; ring
    rw [n74_n_H, h, hj, hP]
    field_simp
  · -- `ℋ(−1/p)·E₂ = (1 − p)E₁`
    have hP : n65e_P p (-1 / p) = E2 := by
      simp only [n65e_P, E2, n77_r9_E]; congr 1; field_simp
    have h := h3 (-1 / p) (by simpa using hp0) (by rw [hP]; exact hE2)
    have hj : n65e_j (-(-1 / p) * p ^ 2) (p ^ 2) = A ^ 2 * E2 := by
      rw [n65e_j, show -(-1 / p) * p ^ 2 = p by field_simp,
        show p ^ 2 / p = p by field_simp]
      simp only [E2, n77_r9_E, hA]; ring
    rw [n74_n_H, h, hj, hP, r1]
    field_simp

end MockTheta.N77
