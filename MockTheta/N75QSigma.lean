module

public import MockTheta.Corollary57
import Mathlib.Tactic

/-!
# The coefficients of Cohen's `σ`, `σ*` and the numbers `T(n)`, by kernel computation

`σ(q) = 1 + Σ_{n≥0} (−1)ⁿq^{n+1}(q; q)_n` and `σ*(q) = −2Σ_{n≥0} q^{n+1}(q²; q²)_n`
(`MockTheta.ZS.sigmaQ`, `sigmaStar`, in `ℚ⟦X⟧`): the coefficient of `q^m` is a finite sum over
`n < m` of coefficients of `(q^s; q^s)_n` (`n75_q_coeff_sigmaQ`, `n75_q_coeff_sigmaStar`), and those
are computed by the recursion `(q^s; q^s)_{n+1} = (q^s; q^s)_n(1 − q^{s(n+1)})` on lists
(`n75_q_pl`, `n75_q_pl_spec`). Cohen's `T(n)` (`n ≡ 1 mod 24`; v204 §4):
`q^{1/24}σ(q) = Σ_{n>0} T(n)q^{n/24}`, `q^{−1/24}σ*(q) = Σ_{n<0} T(n)q^{|n|/24}` (`n75_q_T`), with
its computable version `n75_q_Tc` for `|n| ≤ 24N` (`n75_q_T_eq`).
-/

@[expose] public section

open PowerSeries Finset
open scoped QTheory PowerSeries.DiscreteTopology

namespace MockTheta.N75

open MockTheta.ZS

/-! ### The Pochhammer symbols -/

lemma n75_q_poch_succ (s n : ℕ) :
    ((X : ℚ⟦X⟧) ^ s; X ^ s)_(n + 1) = ((X : ℚ⟦X⟧) ^ s; X ^ s)_n * (1 - X ^ (s * (n + 1))) := by
  rw [qPochhammer, prod_range_succ, ← qPochhammer, ← pow_mul, ← pow_add]
  ring_nf

lemma n75_q_coeff_poch_succ (s n m : ℕ) :
    coeff m (((X : ℚ⟦X⟧) ^ s; X ^ s)_(n + 1)) = coeff m (((X : ℚ⟦X⟧) ^ s; X ^ s)_n) -
      if s * (n + 1) ≤ m then coeff (m - s * (n + 1)) (((X : ℚ⟦X⟧) ^ s; X ^ s)_n) else 0 := by
  rw [n75_q_poch_succ, mul_sub, mul_one, map_sub, coeff_mul_X_pow']

/-- One step of the recursion on the coefficient lists (length `N + 1`). -/
def n75_q_step (s N n : ℕ) (L : List ℤ) : List ℤ :=
  (List.range (N + 1)).map fun m ↦ L.getD m 0 - if s * (n + 1) ≤ m then L.getD (m - s * (n + 1)) 0
    else 0

/-- The coefficients of `(q^s; q^s)_n` below `q^{N+1}`. -/
def n75_q_pl (s N : ℕ) : ℕ → List ℤ
  | 0 => (List.range (N + 1)).map fun m ↦ if m = 0 then 1 else 0
  | n + 1 => n75_q_step s N n (n75_q_pl s N n)

lemma n75_q_getD_map_range (N m : ℕ) (hm : m ≤ N) (f : ℕ → ℤ) :
    ((List.range (N + 1)).map f).getD m 0 = f m := by
  simp [List.getD, List.getElem?_map, List.getElem?_range (by omega : m < N + 1)]

lemma n75_q_pl_spec (s N n m : ℕ) (hm : m ≤ N) :
    (((n75_q_pl s N n).getD m 0 : ℤ) : ℚ) = coeff m (((X : ℚ⟦X⟧) ^ s; X ^ s)_n) := by
  induction n generalizing m with
  | zero =>
    rw [n75_q_pl, n75_q_getD_map_range N m hm, qPochhammer, prod_range_zero, coeff_one]
    split_ifs <;> simp
  | succ n ih =>
    rw [n75_q_pl, n75_q_step, n75_q_getD_map_range N m hm, n75_q_coeff_poch_succ]
    push_cast
    rw [ih m hm]
    split_ifs with h
    · rw [ih _ (by omega)]
    · simp

/-! ### `σ` and `σ*` -/

lemma n75_q_coeff_negpow (i m : ℕ) (P : ℚ⟦X⟧) :
    coeff m ((-1 : ℚ⟦X⟧) ^ i * P) = (-1) ^ i * coeff m P := by
  rw [show ((-1 : ℚ⟦X⟧) ^ i) = C ((-1 : ℚ) ^ i) by simp, coeff_C_mul]

/-- `[q^m]σ(q) = [m = 0] + Σ_{i<m} (−1)^i [q^{m−1−i}](q; q)_i`. -/
lemma n75_q_coeff_sigmaQ (m : ℕ) : coeff m (sigmaQ (X : ℚ⟦X⟧)) = (if m = 0 then 1 else 0) +
    ∑ i ∈ range m, (-1) ^ i * coeff (m - 1 - i) (((X : ℚ⟦X⟧) ^ 1; X ^ 1)_i) := by
  have e : ∑' n : ℕ, (-1 : ℚ⟦X⟧) ^ n * X ^ (n + 1) * (X; X)_n =
      ∑' n : ℕ, (X * ((-1) ^ n * (X; X)_n)) * X ^ n :=
    tsum_congr fun n ↦ by ring
  rw [sigmaQ, map_add, coeff_one, e, PowerSeries.DiscreteTopology.coeff_tsum_mul_pow_eq_succ,
    sum_range_succ]
  have hlast : coeff m (X * ((-1 : ℚ⟦X⟧) ^ m * (X; X)_m) * X ^ m) = 0 := by
    rw [show X * ((-1 : ℚ⟦X⟧) ^ m * (X; X)_m) * X ^ m = X ^ (m + 1) * ((-1) ^ m * (X; X)_m) by
      ring, coeff_X_pow_mul', if_neg (by omega)]
  rw [hlast, add_zero]
  congr 1
  refine sum_congr rfl fun i hi ↦ ?_
  have hi' := mem_range.1 hi
  rw [show X * ((-1 : ℚ⟦X⟧) ^ i * (X; X)_i) * X ^ i = X ^ (i + 1) * ((-1) ^ i * (X; X)_i) by ring,
    coeff_X_pow_mul', if_pos (by omega), n75_q_coeff_negpow, pow_one,
    show m - (i + 1) = m - 1 - i by omega]

/-- `[q^m]σ*(q) = −2Σ_{i<m} [q^{m−1−i}](q²; q²)_i`. -/
lemma n75_q_coeff_sigmaStar (m : ℕ) : coeff m (sigmaStar (X : ℚ⟦X⟧)) =
    -2 * ∑ i ∈ range m, coeff (m - 1 - i) (((X : ℚ⟦X⟧) ^ 2; X ^ 2)_i) := by
  have e : ∑' n : ℕ, (X : ℚ⟦X⟧) ^ (n + 1) * (X ^ 2; X ^ 2)_n =
      ∑' n : ℕ, (X * (X ^ 2; X ^ 2)_n) * X ^ n :=
    tsum_congr fun n ↦ by ring
  rw [sigmaStar, show (-2 : ℚ⟦X⟧) = C (-2) by rw [map_neg, map_ofNat], coeff_C_mul, e,
    PowerSeries.DiscreteTopology.coeff_tsum_mul_pow_eq_succ, sum_range_succ]
  have hlast : coeff m (X * ((X : ℚ⟦X⟧) ^ 2; X ^ 2)_m * X ^ m) = 0 := by
    rw [show X * ((X : ℚ⟦X⟧) ^ 2; X ^ 2)_m * X ^ m = X ^ (m + 1) * (X ^ 2; X ^ 2)_m by ring,
      coeff_X_pow_mul', if_neg (by omega)]
  rw [hlast, add_zero]
  congr 1
  refine sum_congr rfl fun i hi ↦ ?_
  have hi' := mem_range.1 hi
  rw [show X * ((X : ℚ⟦X⟧) ^ 2; X ^ 2)_i * X ^ i = X ^ (i + 1) * (X ^ 2; X ^ 2)_i by ring,
    coeff_X_pow_mul', if_pos (by omega), show m - (i + 1) = m - 1 - i by omega]

/-- The computed coefficient of `q^m` in `σ`. -/
def n75_q_sigc (N m : ℕ) : ℤ :=
  (if m = 0 then 1 else 0) +
    ((List.range m).map fun i ↦ (-1) ^ i * (n75_q_pl 1 N i).getD (m - 1 - i) 0).sum

/-- The computed coefficient of `q^m` in `σ*`. -/
def n75_q_sstc (N m : ℕ) : ℤ :=
  -2 * ((List.range m).map fun i ↦ (n75_q_pl 2 N i).getD (m - 1 - i) 0).sum

lemma n75_q_list_sum (m : ℕ) (f : ℕ → ℤ) : ((List.range m).map f).sum = ∑ i ∈ range m, f i := by
  induction m with
  | zero => simp
  | succ m ih => rw [List.range_succ, List.map_append, List.sum_append, ih, sum_range_succ]; simp

lemma n75_q_sigc_spec (N m : ℕ) (hm : m ≤ N) :
    ((n75_q_sigc N m : ℤ) : ℚ) = coeff m (sigmaQ (X : ℚ⟦X⟧)) := by
  rw [n75_q_coeff_sigmaQ, n75_q_sigc, n75_q_list_sum]
  push_cast
  congr 1
  refine sum_congr rfl fun i hi ↦ ?_
  rw [n75_q_pl_spec 1 N i _ (by omega)]

lemma n75_q_sstc_spec (N m : ℕ) (hm : m ≤ N) :
    ((n75_q_sstc N m : ℤ) : ℚ) = coeff m (sigmaStar (X : ℚ⟦X⟧)) := by
  rw [n75_q_coeff_sigmaStar, n75_q_sstc, n75_q_list_sum]
  push_cast
  congr 1
  refine sum_congr rfl fun i hi ↦ ?_
  rw [n75_q_pl_spec 2 N i _ (by omega)]

/-! ### Cohen's `T(n)` -/

/-- Cohen's `T(n)`: for `n ≡ 1 (mod 24)`, `T(n) = [q^{(n−1)/24}]σ(q)` if `n > 0` and
`T(n) = [q^{(1−n)/24}]σ*(q)` if `n < 0`; `0` for the other `n`. -/
noncomputable def n75_q_T (n : ℤ) : ℚ :=
  if n % 24 = 1 then
    (if 0 < n then coeff ((n - 1) / 24).toNat (sigmaQ (X : ℚ⟦X⟧))
      else coeff ((1 - n) / 24).toNat (sigmaStar (X : ℚ⟦X⟧)))
  else 0

/-- `T(n)` computed, for `|n| ≤ 24N`. -/
def n75_q_Tc (N : ℕ) (n : ℤ) : ℤ :=
  if n % 24 = 1 then
    (if 0 < n then n75_q_sigc N ((n - 1) / 24).toNat else n75_q_sstc N ((1 - n) / 24).toNat)
  else 0

lemma n75_q_T_eq (N : ℕ) (n : ℤ) (hn : |n| ≤ 24 * N) : n75_q_T n = n75_q_Tc N n := by
  rw [n75_q_T, n75_q_Tc]
  split_ifs with h1 h2
  · rw [n75_q_sigc_spec N _ (by have := abs_le.1 hn; omega)]
  · rw [n75_q_sstc_spec N _ (by have := abs_le.1 hn; omega)]
  · simp

end MockTheta.N75
