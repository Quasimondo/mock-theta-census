module

public import MockTheta.N64DCor72b
import Mathlib.Tactic

/-!
# Coefficients of the `K₀`-series of v209 on a class, row by row

For a class `od k X₀ Y₀` (`X = X₀ + (8k + 8)n`, `Y = Y₀ + (8k + 4)ν`), the coefficient at the
frequency `D₀/(16(2k + 1)(2k + 2))` of the series with the coefficients `w(r)(a + b(−1)^{n+ν})`
is half the integer `n75_q_ctL` (`n75_q_ct_sum`): on each row `ν` the equation
`(2k + 1)X² − (2k + 2)Y² = D₀` has at most the two solutions `X = ±r`, found by an integer
square root (`n75_q_rowG_eq`), and only the rows `|ν| ≤ (s + |Y₀|)/(8k + 4)` with `2|D₀| ≤ s²`
contribute.
-/

@[expose] public section

open Complex Finset
open scoped Real

noncomputable section

namespace MockTheta.N75

open MockTheta.ZwegersS MockTheta.V209 MockTheta.N64

/-! ### One row -/

/-- `E = D₀ + P·(Y₀ + B·ν)²`. -/
def n75_q_E (P Bm Y₀ D₀ ν : ℤ) : ℤ := D₀ + P * (Y₀ + Bm * ν) ^ 2

/-- The term at `X = t` of the row `ν`. -/
def n75_q_pickG (A X₀ : ℤ) (φ : ℤ × ℤ → ℤ) (ν t : ℤ) : ℤ :=
  if (t - X₀) % A = 0 then φ ((t - X₀) / A, ν) else 0

/-- The sum over the row `ν`: `M·X² = E` has the solutions `X = ±√(E/M)`. -/
def n75_q_rowG (A Bm M P X₀ Y₀ D₀ : ℤ) (φ : ℤ × ℤ → ℤ) (ν : ℤ) : ℤ :=
  if n75_q_E P Bm Y₀ D₀ ν % M = 0 ∧ Int.sqrt (n75_q_E P Bm Y₀ D₀ ν / M) *
      Int.sqrt (n75_q_E P Bm Y₀ D₀ ν / M) = n75_q_E P Bm Y₀ D₀ ν / M then
    n75_q_pickG A X₀ φ ν (Int.sqrt (n75_q_E P Bm Y₀ D₀ ν / M)) +
      if Int.sqrt (n75_q_E P Bm Y₀ D₀ ν / M) ≠ 0 then
        n75_q_pickG A X₀ φ ν (-Int.sqrt (n75_q_E P Bm Y₀ D₀ ν / M)) else 0
  else 0

lemma n75_q_tsum_singleA {A : ℤ} (hA : A ≠ 0) (X₀ t : ℤ) (F : ℤ → ℂ) :
    ∑' n1 : ℤ, (if X₀ + A * n1 = t then F n1 else 0) =
      if (t - X₀) % A = 0 then F ((t - X₀) / A) else 0 := by
  split_ifs with h
  · have hq : X₀ + A * ((t - X₀) / A) = t := by
      rw [Int.mul_ediv_cancel' (Int.dvd_of_emod_eq_zero h)]; ring
    rw [tsum_eq_single ((t - X₀) / A) fun n1 hn ↦ ite_eq_right_iff.2 fun he ↦ absurd
      (mul_left_cancel₀ hA (by linarith)) hn]
    rw [ite_eq_left hq]
  · refine (tsum_congr fun n1 ↦ ite_eq_right_iff.2 fun he ↦ absurd ?_ h).trans tsum_zero
    rw [← he, show X₀ + A * n1 - X₀ = A * n1 by ring, Int.mul_emod_right]

lemma n75_q_rowG_eq {A Bm M P X₀ Y₀ D₀ : ℤ} (hA : A ≠ 0) (hM : M ≠ 0) {φ : ℤ × ℤ → ℤ}
    (hφ : ∀ n, φ n ≠ 0 → M * (X₀ + A * n.1) ^ 2 - P * (Y₀ + Bm * n.2) ^ 2 = D₀) (ν : ℤ) :
    ∑' n1 : ℤ, (φ (n1, ν) : ℂ) = n75_q_rowG A Bm M P X₀ Y₀ D₀ φ ν := by
  set E := n75_q_E P Bm Y₀ D₀ ν with hE
  have hsol : ∀ n1, φ (n1, ν) ≠ 0 → E % M = 0 ∧ E / M = (X₀ + A * n1) ^ 2 := by
    intro n1 h
    have h1 := hφ (n1, ν) h
    simp only at h1
    have hE' : E = M * (X₀ + A * n1) ^ 2 := by rw [hE, n75_q_E]; linarith
    rw [hE']
    exact ⟨Int.mul_emod_right _ _, Int.mul_ediv_cancel_left _ hM⟩
  unfold n75_q_rowG
  rw [← hE]
  split_ifs with hg hr
  · set r := Int.sqrt (E / M)
    have hdec : ∀ n1 : ℤ, (φ (n1, ν) : ℂ) =
        (if X₀ + A * n1 = r then (φ (n1, ν) : ℂ) else 0) +
        (if X₀ + A * n1 = -r then (φ (n1, ν) : ℂ) else 0) := by
      intro n1
      by_cases hc : φ (n1, ν) = 0
      · simp [hc]
      obtain ⟨-, hX⟩ := hsol n1 hc
      have hsq : (X₀ + A * n1) ^ 2 = r ^ 2 := by rw [← hX, ← hg.2]; ring
      rcases sq_eq_sq_iff_eq_or_eq_neg.1 hsq with h1 | h1
      · have h2 : X₀ + A * n1 ≠ -r := by rw [h1]; intro h3; exact hr (by linarith)
        rw [ite_eq_left h1, ite_eq_right h2]; ring
      · have h2 : X₀ + A * n1 ≠ r := by rw [h1]; intro h3; exact hr (by linarith)
        rw [ite_eq_right h2, ite_eq_left h1]; ring
    have hs1 : Summable fun n1 : ℤ ↦ (if X₀ + A * n1 = r then (φ (n1, ν) : ℂ) else 0) :=
      summable_of_ne_finset_zero (s := {(r - X₀) / A}) fun n hn ↦ ite_eq_right_iff.2 fun he ↦
        absurd (Finset.mem_singleton.2 (by
          rw [← he, show X₀ + A * n - X₀ = A * n by ring, Int.mul_ediv_cancel_left _ hA])) hn
    have hs2 : Summable fun n1 : ℤ ↦ (if X₀ + A * n1 = -r then (φ (n1, ν) : ℂ) else 0) :=
      summable_of_ne_finset_zero (s := {(-r - X₀) / A}) fun n hn ↦ ite_eq_right_iff.2 fun he ↦
        absurd (Finset.mem_singleton.2 (by
          rw [← he, show X₀ + A * n - X₀ = A * n by ring, Int.mul_ediv_cancel_left _ hA])) hn
    rw [tsum_congr hdec, hs1.tsum_add hs2, n75_q_tsum_singleA hA, n75_q_tsum_singleA hA,
      n75_q_pickG, n75_q_pickG]
    push_cast
    rfl
  · have hr' : Int.sqrt (E / M) = 0 := by simpa using hr
    have h0 : E / M = 0 := by rw [← hg.2, hr', mul_zero]
    have hdec : ∀ n1 : ℤ, (φ (n1, ν) : ℂ) =
        (if X₀ + A * n1 = Int.sqrt (E / M) then (φ (n1, ν) : ℂ) else 0) := by
      intro n1
      by_cases hc : φ (n1, ν) = 0
      · simp [hc]
      obtain ⟨-, hX⟩ := hsol n1 hc
      have hsq : (X₀ + A * n1) ^ 2 = 0 := by rw [← hX, h0]
      rw [hr', ite_eq_left (pow_eq_zero_iff two_ne_zero |>.1 hsq)]
    rw [tsum_congr hdec, n75_q_tsum_singleA hA, n75_q_pickG]
    push_cast
    simp
  · rw [Int.cast_zero]
    refine (tsum_congr fun n1 ↦ ?_).trans tsum_zero
    by_contra hc
    have hc' : φ (n1, ν) ≠ 0 := fun h0 ↦ hc (by rw [h0]; simp)
    obtain ⟨h3, hX⟩ := hsol n1 hc'
    apply hg
    refine ⟨h3, ?_⟩
    rw [hX, sq, Int.sqrt_eq, Int.natAbs_mul_self']

lemma n75_q_list_sumI (m : ℕ) (f : ℕ → ℤ) :
    ((List.range m).map f).sum = ∑ i ∈ range m, f i := by
  induction m with
  | zero => simp
  | succ m ih => rw [List.range_succ, List.map_append, List.sum_append, ih, sum_range_succ]; simp

/-- The lattice sum as a sum over the rows `|ν| ≤ B`. -/
lemma n75_q_tsum_rows {φ : ℤ × ℤ → ℤ} (S : Finset (ℤ × ℤ)) (hS : ∀ n, φ n ≠ 0 → n ∈ S)
    (B : ℕ) (hB : ∀ n, φ n ≠ 0 → -(B : ℤ) ≤ n.2 ∧ n.2 ≤ B) (row : ℤ → ℤ)
    (hrow : ∀ ν, ∑' n1 : ℤ, (φ (n1, ν) : ℂ) = row ν) :
    ∑' n, (φ n : ℂ) = (((List.range (2 * B + 1)).map fun i : ℕ ↦ row (-(B : ℤ) + i)).sum : ℤ) := by
  set f : ℤ × ℤ → ℂ := fun n ↦ (φ n : ℂ)
  have hsum : Summable f := summable_of_ne_finset_zero (s := S) fun n hn ↦ by
    by_contra h; exact hn (hS n fun h0 ↦ h (by simp [f, h0]))
  change ∑' n, f n = _
  have hs' : Summable fun c ↦ f (Equiv.prodComm ℤ ℤ c) := hsum.comp_injective (Equiv.injective _)
  rw [← (Equiv.prodComm ℤ ℤ).tsum_eq f, hs'.tsum_prod' fun ν ↦
    hs'.comp_injective (fun a b h ↦ (Prod.ext_iff.1 h).2)]
  simp only [Equiv.prodComm_apply, Prod.swap_prod_mk, f]
  simp_rw [hrow]
  have hzero : ∀ ν ∉ Finset.Icc (-(B : ℤ)) B, (row ν : ℂ) = 0 := by
    intro ν hν'
    rw [← hrow]
    refine (tsum_congr fun n1 ↦ ?_).trans tsum_zero
    by_contra hc
    exact hν' (Finset.mem_Icc.2 (hB (n1, ν) fun h0 ↦ hc (by simp [h0])))
  rw [tsum_eq_sum hzero, Int.Icc_eq_finset_map, Finset.sum_map, n75_q_list_sumI]
  push_cast
  refine Finset.sum_congr (by congr 1; omega) fun i _ ↦ ?_
  simp

/-! ### The terms on a class -/

/-- The integer term `2w(r)(a + b(−1)^{n+ν})` at the frequency `D₀/(16(2k + 1)(2k + 2))`. -/
def n75_q_ct (k : ℕ) (X₀ Y₀ D₀ a b : ℤ) (n : ℤ × ℤ) : ℤ :=
  if (2 * k + 1) * (X₀ + (8 * k + 8) * n.1) ^ 2 - (2 * k + 2) * (Y₀ + (8 * k + 4) * n.2) ^ 2 = D₀
  then (n64_h3 ((2 * k + 2) * |Y₀ + (8 * k + 4) * n.2|) ((2 * k + 1) * |X₀ + (8 * k + 8) * n.1|) +
    n64_h3 |X₀ + (8 * k + 8) * n.1| |Y₀ + (8 * k + 4) * n.2|) * (a + b * n64_sgn (n.1 + n.2))
  else 0

variable {k : ℕ}

lemma n75_q_ct_eq (X₀ Y₀ D₀ a b : ℤ) (n : ℤ × ℤ) :
    (if QQ k (pt (od k X₀ Y₀) n) = (D₀ : ℝ) / (16 * (2 * k + 1) * (2 * k + 2)) then
      ((rhoA k (pt (od k X₀ Y₀) n) + rhoP k (pt (od k X₀ Y₀) n) : ℝ) : ℂ) *
        ((a : ℂ) + b * (-1) ^ (n.1 + n.2))
      else 0) = (n75_q_ct k X₀ Y₀ D₀ a b n : ℂ) / 2 := by
  rw [pt_od, rho_eq_wXY, Xr_od, Yr_od, QQ_od, wXY]
  set X := X₀ + (8 * k + 8) * n.1
  set Y := Y₀ + (8 * k + 4) * n.2
  have hk : (0 : ℝ) ≤ k := Nat.cast_nonneg k
  have hQ : ((X : ℝ) ^ 2 / (16 * (2 * k + 2)) - (Y : ℝ) ^ 2 / (16 * (2 * k + 1)) =
      (D₀ : ℝ) / (16 * (2 * k + 1) * (2 * k + 2))) ↔
      (2 * k + 1) * X ^ 2 - (2 * k + 2) * Y ^ 2 = D₀ := by
    rw [← @Int.cast_inj ℝ]
    push_cast
    constructor <;> intro h
    · field_simp at h; linarith
    · field_simp; linarith
  unfold n75_q_ct
  simp only [X, Y] at hQ ⊢
  by_cases hD : (2 * k + 1) * (X₀ + (8 * k + 8) * n.1) ^ 2 -
      (2 * k + 2) * (Y₀ + (8 * k + 4) * n.2) ^ 2 = D₀
  · rw [ite_eq_left (hQ.2 hD), ite_eq_left hD]
    rw [← Int.cast_abs, ← Int.cast_abs]
    have c1 : (2 * k + 2 : ℝ) * ((|Y₀ + (8 * k + 4) * n.2| : ℤ) : ℝ) =
        (((2 * k + 2) * |Y₀ + (8 * k + 4) * n.2| : ℤ) : ℝ) := by push_cast; ring
    have c2 : (2 * k + 1 : ℝ) * ((|X₀ + (8 * k + 8) * n.1| : ℤ) : ℝ) =
        (((2 * k + 1) * |X₀ + (8 * k + 8) * n.1| : ℤ) : ℝ) := by push_cast; ring
    rw [c1, c2, n64_half3_cast, n64_half3_cast, n64_sgn_cast]
    push_cast; ring
  · rw [ite_eq_right (mt hQ.1 hD), ite_eq_right hD]; simp

lemma n75_q_sgn_ne (m : ℤ) : n64_sgn m ≠ 0 := by
  unfold n64_sgn; split_ifs <;> decide

lemma n75_q_ct_cterm {X₀ Y₀ D₀ a b : ℤ} {n : ℤ × ℤ} (h : n75_q_ct k X₀ Y₀ D₀ a b n ≠ 0) :
    n64_cterm k X₀ Y₀ D₀ n ≠ 0 := by
  unfold n75_q_ct at h
  unfold n64_cterm
  split_ifs at h ⊢ with hD
  · exact mul_ne_zero (left_ne_zero_of_mul h) (n75_q_sgn_ne _)
  · exact h

lemma n75_q_ct_D {X₀ Y₀ D₀ a b : ℤ} (n : ℤ × ℤ) (h : n75_q_ct k X₀ Y₀ D₀ a b n ≠ 0) :
    (2 * k + 1) * (X₀ + (8 * k + 8) * n.1) ^ 2 - (2 * k + 2) * (Y₀ + (8 * k + 4) * n.2) ^ 2 =
      D₀ := by
  unfold n75_q_ct at h
  split_ifs at h with hD
  · exact hD
  · exact absurd rfl h

/-- The integer `2c` computed row by row, with the box size `s`. -/
def n75_q_ctL (k : ℕ) (X₀ Y₀ D₀ a b : ℤ) (s : ℕ) : ℤ :=
  ((List.range (2 * ((s + |Y₀|) / (8 * k + 4)).toNat + 1)).map fun i : ℕ ↦
    n75_q_rowG (8 * k + 8) (8 * k + 4) (2 * k + 1) (2 * k + 2) X₀ Y₀ D₀
      (n75_q_ct k X₀ Y₀ D₀ a b) (-(((s + |Y₀|) / (8 * k + 4)).toNat : ℤ) + i)).sum

/-- **The lattice sum of the terms** is `n75_q_ctL`, when `2|D₀| ≤ s²`. -/
lemma n75_q_ct_sum {X₀ Y₀ D₀ a b : ℤ} {s : ℕ} (hs : 2 * |D₀| ≤ (s : ℤ) * s) :
    ∑' n, (n75_q_ct k X₀ Y₀ D₀ a b n : ℂ) = (n75_q_ctL k X₀ Y₀ D₀ a b s : ℂ) := by
  have hk : (0 : ℤ) ≤ k := Int.natCast_nonneg k
  have hbox : ∀ n, n75_q_ct k X₀ Y₀ D₀ a b n ≠ 0 → n ∈ n64_box k X₀ Y₀ s := fun n hn ↦
    n64_mem_box hs n (n75_q_ct_cterm hn)
  have hB0 : 0 ≤ (s + |Y₀|) / (8 * k + 4) :=
    Int.ediv_nonneg (by positivity) (by positivity)
  rw [n75_q_tsum_rows (n64_box k X₀ Y₀ s) hbox ((s + |Y₀|) / (8 * k + 4)).toNat (fun n hn ↦ by
      have := hbox n hn
      rw [n64_box, mem_product, mem_Icc, mem_Icc] at this
      rw [Int.toNat_of_nonneg hB0]
      exact this.2) _ fun ν ↦ n75_q_rowG_eq (by positivity) (by positivity) n75_q_ct_D ν,
    n75_q_ctL]

end MockTheta.N75
