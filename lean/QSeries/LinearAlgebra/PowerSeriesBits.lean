module

public import Mathlib.RingTheory.PowerSeries.Basic
public import Mathlib.Algebra.BigOperators.Intervals
public import Mathlib.Data.ZMod.Defs
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic

/-!
# Truncated power series over `𝔽₂` packed into natural numbers

`Rep2 K n P`: the bits `0, …, K − 1` of `n < 2^K` are the coefficients of `P ∈ 𝔽₂⟦X⟧` below `X^K`.
Sums are `xor`, multiplication by `X^e` is a shift followed by a mask, so that truncated products
such as `Π_{i<n}(1 + X^{i+1})` cost a few big-number operations each; the kernel evaluates these
natively (`decide +kernel`).
-/

@[expose] public section

namespace QSeries.LinearAlgebra

open Finset PowerSeries

/-- The bit `k` of `n` in `𝔽₂`. -/
def bitV (n k : ℕ) : ZMod 2 := if n.testBit k then 1 else 0

lemma bitV_zero (k : ℕ) : bitV 0 k = 0 := by simp [bitV]

lemma bitV_xor (a b k : ℕ) : bitV (a ^^^ b) k = bitV a k + bitV b k := by
  simp only [bitV, Nat.testBit_xor]
  cases a.testBit k <;> cases b.testBit k <;> decide

/-- `X^e·a`, truncated below `X^K`. -/
def shiftMask (K e a : ℕ) : ℕ := (a <<< e) &&& (2 ^ K - 1)

lemma shiftMask_lt (K e a : ℕ) : shiftMask K e a < 2 ^ K :=
  Nat.and_lt_two_pow _ (Nat.sub_lt (Nat.two_pow_pos _) one_pos)

lemma bitV_shiftMask (K e a k : ℕ) :
    bitV (shiftMask K e a) k = if k < K ∧ e ≤ k then bitV a (k - e) else 0 := by
  simp only [bitV, shiftMask, Nat.testBit_and, Nat.testBit_shiftLeft, Nat.testBit_two_pow_sub_one]
  by_cases h1 : k < K <;> by_cases h2 : e ≤ k <;> simp [h1, h2]

/-- `n` represents `P` below `X^K`. -/
def Rep2 (K n : ℕ) (P : (ZMod 2)⟦X⟧) : Prop := n < 2 ^ K ∧ ∀ k < K, coeff k P = bitV n k

lemma rep2_zero (K : ℕ) : Rep2 K 0 0 :=
  ⟨Nat.two_pow_pos _, fun k _ ↦ by simp [bitV_zero]⟩

lemma rep2_one {K : ℕ} (hK : 0 < K) : Rep2 K 1 1 := by
  refine ⟨Nat.one_lt_two_pow (by omega), fun k _ ↦ ?_⟩
  rw [coeff_one, bitV]
  rcases k with _ | k
  · simp
  · simp [Nat.testBit_succ]

lemma rep2_add {K a b : ℕ} {P Q : (ZMod 2)⟦X⟧} (ha : Rep2 K a P) (hb : Rep2 K b Q) :
    Rep2 K (a ^^^ b) (P + Q) :=
  ⟨Nat.xor_lt_two_pow ha.1 hb.1, fun k hk ↦ by rw [map_add, ha.2 k hk, hb.2 k hk, bitV_xor]⟩

lemma rep2_shift {K e a : ℕ} {P : (ZMod 2)⟦X⟧} (ha : Rep2 K a P) :
    Rep2 K (shiftMask K e a) (X ^ e * P) := by
  refine ⟨shiftMask_lt _ _ _, fun k hk ↦ ?_⟩
  rw [bitV_shiftMask, coeff_X_pow_mul']
  by_cases h : e ≤ k
  · rw [ite_eq_left h, ite_eq_left ⟨hk, h⟩, ha.2 _ (by omega)]
  · rw [ite_eq_right h, ite_eq_right (by tauto)]

lemma rep2_mulBin {K j a : ℕ} {P : (ZMod 2)⟦X⟧} (ha : Rep2 K a P) :
    Rep2 K (a ^^^ shiftMask K j a) (P * (1 + X ^ j)) := by
  rw [mul_add, mul_one, mul_comm P]
  exact rep2_add ha (rep2_shift ha)

/-- Multiplication by `Π_{i<m}(1 + X^{i+1})`. -/
def mulPoch2 (K m a : ℕ) : ℕ := (List.range m).foldl (fun L i ↦ L ^^^ shiftMask K (i + 1) L) a

lemma rep2_mulPoch {K a : ℕ} (m : ℕ) {P : (ZMod 2)⟦X⟧} (ha : Rep2 K a P) :
    Rep2 K (mulPoch2 K m a) (P * ∏ i ∈ range m, (1 + X ^ (i + 1))) := by
  induction m with
  | zero => simpa [mulPoch2] using ha
  | succ m ih =>
    rw [mulPoch2, List.range_succ, List.foldl_append, ← mulPoch2, prod_range_succ, ← mul_assoc]
    exact rep2_mulBin ih

/-- A sum `Σ_{n<B} f n`. -/
def sum2 (B : ℕ) (f : ℕ → ℕ) : ℕ := (List.range B).foldl (fun acc n ↦ acc ^^^ f n) 0

lemma rep2_sum (K B : ℕ) (f : ℕ → ℕ) (F : ℕ → (ZMod 2)⟦X⟧) (hf : ∀ n < B, Rep2 K (f n) (F n)) :
    Rep2 K (sum2 B f) (∑ n ∈ range B, F n) := by
  induction B with
  | zero => simpa [sum2] using rep2_zero K
  | succ B ih =>
    rw [sum2, List.range_succ, List.foldl_append, ← sum2, sum_range_succ]
    exact rep2_add (ih fun n hn ↦ hf n (by omega)) (hf B (by omega))

/-- The truncated product. -/
def mul2 (K a b : ℕ) : ℕ :=
  (List.range K).foldl (fun acc i ↦ if a.testBit i then acc ^^^ shiftMask K i b else acc) 0

lemma rep2_mul {K a b : ℕ} {P Q : (ZMod 2)⟦X⟧} (ha : Rep2 K a P) (hb : Rep2 K b Q) :
    Rep2 K (mul2 K a b) (P * Q) := by
  have hstep : ∀ (acc i : ℕ) (R : (ZMod 2)⟦X⟧), Rep2 K acc R → i < K →
      Rep2 K (if a.testBit i then acc ^^^ shiftMask K i b else acc)
        (R + C (coeff i P) * (X ^ i * Q)) := by
    intro acc i R hR hi
    rw [ha.2 i hi, bitV]
    split_ifs
    · rw [map_one, one_mul]; exact rep2_add hR (rep2_shift hb)
    · rw [map_zero, zero_mul, add_zero]; exact hR
  have h : ∀ m ≤ K, Rep2 K
      ((List.range m).foldl (fun acc i ↦ if a.testBit i then acc ^^^ shiftMask K i b else acc) 0)
        (∑ i ∈ range m, C (coeff i P) * (X ^ i * Q)) := by
    intro m hm
    induction m with
    | zero => simpa using rep2_zero K
    | succ m ih =>
      rw [List.range_succ, List.foldl_append, sum_range_succ]
      exact hstep _ _ _ (ih (by omega)) (by omega)
  have h1 := h K le_rfl
  refine ⟨h1.1, fun k hk ↦ ?_⟩
  rw [mul2, ← h1.2 k hk, map_sum, coeff_mul, Nat.sum_antidiagonal_eq_sum_range_succ_mk]
  simp only [coeff_C_mul, coeff_X_pow_mul']
  rw [← sum_range_add_sum_Ico _ (show k + 1 ≤ K by omega)]
  rw [sum_eq_zero (s := Ico (k + 1) K) fun i hi ↦ by
    rw [ite_eq_right (by simp at hi; omega), mul_zero], add_zero]
  exact sum_congr rfl fun i hi ↦ by rw [ite_eq_left (by simp at hi; omega)]

end QSeries.LinearAlgebra
