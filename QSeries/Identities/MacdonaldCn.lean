module

public import QSeries.Identities.MacdonaldTheta
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.Tactic

/-!
# The two sides of the Macdonald identity of type `Cₙ`, and their quasi-periodicity

With `N = 2n + 2` and the theta functions written as in `MacdonaldTheta.lean`:

* `fc j i = x_i^{j−n−1} Θ(−p^j x_i^N; p^N) − x_i^{n+1−j} Θ(−p^j x_i^{−N}; p^N)`, where
  `Θ(a; q) = (q, a, q/a; q)∞`, and `Lc = det (fc (j + 1) i)`;
* `Wc = ∏ᵢ xᵢ⁻¹ Θ(xᵢ²; p) · ∏_{i<k} xᵢ⁻¹ Θ(xᵢx_k; p) Θ(xᵢ/x_k; p)`.

Both satisfy `F(…, p xₐ, …) = p^{−(n+1)} xₐ^{−N} F(x)` in every variable (`isQP_Lc`, `isQP_Wc`).
-/

@[expose] public section

open PowerSeries Finset Filter Topology
open scoped PowerSeries.DiscreteTopology LaurentSeries QTheory

namespace QSeries.Macdonald

variable {n : ℕ} {K : Type*} [CommRing K] [Nontrivial K]

omit [Nontrivial K] in
lemma pz_sum {ι : Type*} (s : Finset ι) (f : ι → ℤ) :
    ∏ k ∈ s, (pz (f k) : K⸨X⸩) = pz (∑ k ∈ s, f k) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [pz_zero]
  | insert a s ha ih => rw [Finset.prod_insert ha, Finset.sum_insert ha, ih, pz_add]

/-- `Θ(x^v; p) = (p, x^v, p x^{−v}; p)∞`. -/
noncomputable abbrev th (v : Fin n → ℤ) : MS n K := thq 1 0 1 v

lemma isQP_th {v : Fin n → ℤ} (hv : v ≠ 0) (i : Fin n) (t : ℤ) (hvi : v i = t) :
    IsQP i (t * t) ((t * t) • Pi.single i 1 - t • v)
      (ofP (C (((-1 : Kˣ) ^ (-t) : Kˣ) : K)) * pz (-(t * (t - 1) / 2))) (th v : MS n K) := by
  have := isQP_thq (K := K) (r := 1) (j := 0) one_pos (Nat.zero_le 1) 1 hv i t
    (by rw [hvi, Nat.cast_one, mul_one])
  rw [hvi] at this
  refine this.congr rfl rfl ?_
  congr 2
  push_cast
  ring

lemma isQP_th_zero {v : Fin n → ℤ} (hv : v ≠ 0) (i : Fin n) (hvi : v i = 0) :
    IsQP i 0 0 1 (th v : MS n K) :=
  (isQP_th hv i 0 hvi).congr (by simp) (by simp) (by simp [pz_zero])

lemma isQP_th_one {v : Fin n → ℤ} (hv : v ≠ 0) (i : Fin n) (hvi : v i = 1) :
    IsQP i 1 (Pi.single i 1 - v) (-1) (th v : MS n K) :=
  (isQP_th hv i 1 hvi).congr (by simp) (by simp) (by simp [pz_zero])

lemma isQP_th_neg_one {v : Fin n → ℤ} (hv : v ≠ 0) (i : Fin n) (hvi : v i = -1) :
    IsQP i 1 (Pi.single i 1 + v) (-pz (-1)) (th v : MS n K) :=
  (isQP_th hv i (-1) hvi).congr (by simp) (by simp) (by simp)

lemma isQP_th_two {v : Fin n → ℤ} (hv : v ≠ 0) (i : Fin n) (hvi : v i = 2) :
    IsQP i 4 (4 • Pi.single i 1 - 2 • v) (pz (-1)) (th v : MS n K) :=
  (isQP_th hv i 2 hvi).congr (by norm_num) (by norm_num) (by simp)

variable (n) in
/-- `N = 2n + 2`. -/
abbrev NN : ℕ := 2 * n + 2

/-- The entry `x_i^{j−n−1} Θ(−p^j x_i^N; p^N) − x_i^{n+1−j} Θ(−p^j x_i^{−N}; p^N)`. -/
noncomputable def fc (j : ℕ) (i : Fin n) : MS n K :=
  xm (((j : ℤ) - n - 1) • Pi.single i 1) * thq (NN n) j (-1) ((NN n : ℤ) • Pi.single i 1) -
    xm (((n : ℤ) + 1 - j) • Pi.single i 1) * thq (NN n) j (-1) (-((NN n : ℤ) • Pi.single i 1))

lemma single_ne_zero' (i : Fin n) (z : ℤ) (hz : z ≠ 0) :
    (z • Pi.single i 1 : Fin n → ℤ) ≠ 0 := by
  intro h
  have := congrFun h i
  simp [hz] at this

theorem isQP_fc_self {j : ℕ} (hj : j ≤ NN n) (i : Fin n) :
    IsQP i (NN n) 0 (pz (-(n + 1))) (fc j i : MS n K) := by
  have hN : (NN n : ℤ) ≠ 0 := by positivity
  have hr : 0 < NN n := by positivity
  have h1 := (isQP_xm (K := K) i (((j : ℤ) - n - 1) • Pi.single i 1)).mul
    (isQP_thq hr hj (-1) (single_ne_zero' i _ hN) i 1 (by simp))
  have h2 := (isQP_xm (K := K) i (((n : ℤ) + 1 - j) • Pi.single i 1)).mul
    (isQP_thq hr hj (-1) (neg_ne_zero.2 (single_ne_zero' i _ hN)) i (-1) (by simp))
  refine (h1.congr ?_ ?_ ?_).sub (h2.congr ?_ ?_ ?_)
  · simp
  · simp
  · simp only [neg_neg, one_zpow, Units.val_one, map_one, one_mul, ← pz_add]
    congr 1; norm_num; ring
  · simp
  · simp
  · simp only [neg_neg, one_zpow, Units.val_one, map_one, one_mul, ← pz_add]
    congr 1; norm_num; ring

omit [Nontrivial K] in
lemma isQP_xm_other {a : Fin n} {m : Fin n → ℤ} (hm : m a = 0) : IsQP a 0 0 1 (xm m : MS n K) :=
  (isQP_xm a m).congr rfl rfl (by rw [hm, pz_zero])

lemma isQP_thq_other {r j : ℕ} (hr : 0 < r) (hj : j ≤ r) (ε : Kˣ) {v : Fin n → ℤ} (hv : v ≠ 0)
    {a : Fin n} (hva : v a = 0) : IsQP a 0 0 1 (thq r j ε v : MS n K) :=
  (isQP_thq hr hj ε hv a 0 (by simp [hva])).congr (by simp) (by simp) (by simp [pz_zero])

theorem isQP_fc_other {j : ℕ} (hj : j ≤ NN n) {a i : Fin n} (hai : a ≠ i) :
    IsQP a 0 0 1 (fc j i : MS n K) := by
  have hN : (NN n : ℤ) ≠ 0 := by positivity
  have hr : 0 < NN n := by positivity
  have hs : (Pi.single i 1 : Fin n → ℤ) a = 0 := Pi.single_eq_of_ne hai _
  refine ((isQP_xm_other ?_).mul (isQP_thq_other hr hj _ (single_ne_zero' i _ hN) ?_)).congr
    rfl rfl (one_mul 1) |>.sub (((isQP_xm_other ?_).mul (isQP_thq_other hr hj _
      (neg_ne_zero.2 (single_ne_zero' i _ hN)) ?_)).congr rfl rfl (one_mul 1)) |>.congr
      (add_zero 0) (add_zero 0) rfl <;> simp [hs]

variable (n K) in
/-- The determinant side, `det (fc (j + 1) i)`. -/
noncomputable def Lc : MS n K := (Matrix.of fun i j : Fin n ↦ (fc (j.val + 1) i : MS n K)).det

lemma sum_perm_ite {α : Type*} [AddCommMonoid α] (σ : Equiv.Perm (Fin n)) (a : Fin n) (x : α) :
    ∑ i, (if σ i = a then x else 0) = x := by
  simp_rw [← Equiv.eq_symm_apply]
  simp

theorem isQP_Lc (a : Fin n) : IsQP a (NN n) 0 (pz (-(n + 1))) (Lc n K) := by
  rw [Lc, Matrix.det_apply]
  refine IsQP.sum fun σ _ ↦ ?_
  rw [Units.smul_def]
  refine IsQP.zsmul ?_ _
  have h := IsQP.prod (K := K) (s := univ) (i := a)
    (N := fun i ↦ if σ i = a then (NN n : ℤ) else 0) (μ := fun _ ↦ 0)
    (c := fun i ↦ pz (if σ i = a then -((n : ℤ) + 1) else 0))
    (F := fun i ↦ (Matrix.of fun i j : Fin n ↦ (fc (j.val + 1) i : MS n K)) (σ i) i)
    (fun i _ ↦ by
      have hj : i.val + 1 ≤ NN n := by have := i.isLt; simp only [NN]; omega
      by_cases h : σ i = a
      · simp only [h, ite_true, Matrix.of_apply]
        rw [← h]; exact isQP_fc_self hj (σ i)
      · simp only [h, ite_false, Matrix.of_apply, pz_zero]
        exact isQP_fc_other hj (Ne.symm h))
  refine h.congr (sum_perm_ite σ a _) (by simp) ?_
  rw [pz_sum, sum_perm_ite]

/-- `xᵢ⁻¹ Θ(xᵢ²; p)`. -/
noncomputable def Af (i : Fin n) : MS n K := xm (-Pi.single i 1) * th ((2 : ℤ) • Pi.single i 1)

/-- `xᵢ⁻¹ Θ(xᵢx_k; p) Θ(xᵢ/x_k; p)`. -/
noncomputable def Bf (i k : Fin n) : MS n K :=
  xm (-Pi.single i 1) * th (Pi.single i 1 + Pi.single k 1) * th (Pi.single i 1 - Pi.single k 1)

variable (n K) in
/-- The product side `∏ᵢ xᵢ⁻¹ Θ(xᵢ²) ∏_{i<k} xᵢ⁻¹ Θ(xᵢx_k) Θ(xᵢ/x_k)`. -/
noncomputable def Wc : MS n K := (∏ i, Af i) * ∏ i, ∏ k ∈ Ioi i, Bf i k

theorem isQP_Af (i a : Fin n) :
    IsQP a (if i = a then 4 else 0) 0 (pz (if i = a then -2 else 0)) (Af i : MS n K) := by
  have hv : ((2 : ℤ) • Pi.single i 1 : Fin n → ℤ) ≠ 0 := single_ne_zero' i 2 (by norm_num)
  by_cases h : i = a
  · subst h
    simp only [ite_true]
    exact ((isQP_xm i _).mul (isQP_th_two hv i (by simp))).congr (by simp)
      (by simp only [zero_add]; ring) (by rw [← pz_add]; simp)
  · simp only [h, ite_false, pz_zero]
    exact ((isQP_xm_other (by simp [Pi.single_eq_of_ne' h])).mul
      (isQP_th_zero hv a (by simp [Pi.single_eq_of_ne' h]))).congr (by simp) (by simp) (by simp)

theorem isQP_Bf {i k : Fin n} (hik : i < k) (a : Fin n) :
    IsQP a (2 * if a = i ∨ a = k then 1 else 0) 0 (pz (-(if a = i ∨ a = k then 1 else 0)))
      (Bf i k : MS n K) := by
  have hne : i ≠ k := hik.ne
  have hv1 : (Pi.single i 1 + Pi.single k 1 : Fin n → ℤ) ≠ 0 := by
    intro h; have := congrFun h i; simp [Pi.single_eq_of_ne hne] at this
  have hv2 : (Pi.single i 1 - Pi.single k 1 : Fin n → ℤ) ≠ 0 := by
    intro h; have := congrFun h i; simp [Pi.single_eq_of_ne hne] at this
  by_cases hai : a = i
  · subst hai
    simp only [true_or, ite_true]
    exact (((isQP_xm a _).mul (isQP_th_one hv1 a (by simp [Pi.single_eq_of_ne hne]))).mul
      (isQP_th_one hv2 a (by simp [Pi.single_eq_of_ne hne]))).congr (by norm_num)
      (by abel) (by simp)
  by_cases hak : a = k
  · subst hak
    simp only [or_true, ite_true]
    exact (((isQP_xm_other (by simp [Pi.single_eq_of_ne' hne])).mul
      (isQP_th_one hv1 a (by simp [Pi.single_eq_of_ne' hne]))).mul
      (isQP_th_neg_one hv2 a (by simp [Pi.single_eq_of_ne' hne]))).congr (by norm_num)
      (by abel) (by simp)
  · simp only [hai, hak, or_self, ite_false, mul_zero, neg_zero, pz_zero]
    exact (((isQP_xm_other (by simp [Pi.single_eq_of_ne hai])).mul
      (isQP_th_zero hv1 a (by simp [Pi.single_eq_of_ne hai, Pi.single_eq_of_ne hak]))).mul
      (isQP_th_zero hv2 a (by simp [Pi.single_eq_of_ne hai, Pi.single_eq_of_ne hak]))).congr
      (by simp) (by simp) (by simp)

lemma pair_count (a : Fin n) :
    ∑ i, ∑ k ∈ Ioi i, (if a = i ∨ a = k then (1 : ℤ) else 0) = n - 1 := by
  have h : ∀ i, ∑ k ∈ Ioi i, (if a = i ∨ a = k then (1 : ℤ) else 0) =
      (if a = i then ((Ioi i).card : ℤ) else 0) + (if i < a then 1 else 0) := by
    intro i
    rw [show ∑ k ∈ Ioi i, (if a = i ∨ a = k then (1 : ℤ) else 0) =
      ∑ k ∈ Ioi i, ((if a = i then (1 : ℤ) else 0) + if a = k then 1 else 0) from
      Finset.sum_congr rfl fun k hk ↦ by
        have : i < k := Finset.mem_Ioi.1 hk
        by_cases h1 : a = i <;> by_cases h2 : a = k <;> simp_all [this.ne]]
    rw [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul, mul_ite, mul_one, mul_zero]
    congr 1
    rw [Finset.sum_ite_eq]
    simp
  simp_rw [h]
  rw [Finset.sum_add_distrib, Finset.sum_ite_eq]
  simp only [Finset.mem_univ, ite_true]
  rw [Fin.card_Ioi]
  rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one]
  have : (univ.filter fun i : Fin n ↦ i < a) = Iio a := by ext; simp
  rw [this, Fin.card_Iio]
  have := a.isLt
  omega

theorem isQP_Wc (a : Fin n) : IsQP a (NN n) 0 (pz (-(n + 1))) (Wc n K) := by
  have hA := IsQP.prod (s := univ) (fun i _ ↦ isQP_Af (K := K) i a)
  have hB := IsQP.prod (s := univ) (fun i _ ↦ IsQP.prod (s := Ioi i)
    (fun k hk ↦ isQP_Bf (K := K) (Finset.mem_Ioi.1 hk) a))
  refine (hA.mul hB).congr ?_ (by simp) ?_
  · rw [Finset.sum_ite_eq']
    simp only [Finset.mem_univ, ite_true]
    simp_rw [← Finset.mul_sum]
    rw [pair_count]
    simp only [NN]; push_cast; ring
  · rw [pz_sum]
    simp_rw [pz_sum]
    rw [← pz_add, Finset.sum_ite_eq']
    simp only [Finset.mem_univ, ite_true, Finset.sum_neg_distrib]
    rw [pair_count]
    congr 1; ring

end QSeries.Macdonald
