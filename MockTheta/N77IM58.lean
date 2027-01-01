module

public import MockTheta.R182
public import MockTheta.N25DBridge
public import MockTheta.N75FObs
public import QSeries.LinearAlgebra.ModPIndep
import Mathlib.Data.List.GetD
import Mathlib.Tactic

/-!
# v182 Observation M58 (a)–(c): no relations of bounded degree

The coefficients of `𝔊(d, e)`, `Ψ(e)`, `ψ₀`, `ψ₁` and of the diagonals `S_d` below `q^K` are
those of finite sums `T ∈ ℤ⟦X⟧`; their reductions modulo `2` are computed bit-packed
(`QSeries.LinearAlgebra.Rep2`), and the absence of polynomial relations of degree `≤ D` follows
from an elimination over `𝔽₂` in the kernel (`QSeries.LinearAlgebra.no_poly_relation_two`):
`K = 162, D = 17` for the five members other than d1152 with `Ψ(0), Ψ(2), Ψ(4), 1` (this gives
(a) with the relation of Lemma P176 (b)), `K = 119, D = 16` for (b), `K = 65, D = 12` for (c).
-/

@[expose] public section

open Finset PowerSeries QSeries.LinearAlgebra
open scoped QTheory LaurentSeries

noncomputable section

namespace MockTheta.N77

open MockTheta.RK MockTheta.N25 MockTheta.T4 MockTheta.Theorem31 MockTheta.N75

/-! ### Coefficients of sums in `ℚ⸨X⸩` -/

lemma n77_ii_coeff_tsum {ι : Type*} {f : ι → ℚ⸨X⸩} (hf : Summable f) (k : ℤ) (s : Finset ι)
    (hs : ∀ x ∉ s, (f x).coeff k = 0) : (∑' x, f x).coeff k = ∑ x ∈ s, (f x).coeff k := by
  have h := hf.hasSum.map (HahnSeries.coeff.addMonoidHom k)
    (LaurentSeries.uniformContinuous_coeff k).continuous
  exact h.unique (hasSum_sum_of_ne_finset_zero (f := fun b ↦ (f b).coeff k) hs)

lemma n77_ii_ι_coeff_nat (P : ℤ⟦X⟧) (k : ℕ) : (n25_dι P).coeff (k : ℤ) = ((coeff k P : ℤ) : ℚ) := by
  rw [n25_dι_coeff, n25_dext_natCast]

lemma n77_ii_ι_coeff_neg (P : ℤ⟦X⟧) {k : ℤ} (hk : k < 0) : (n25_dι P).coeff k = 0 := by
  rw [n25_dι_coeff, n25_dext_neg _ hk, Int.cast_zero]

lemma n77_ii_tsum_ι {ι : Type*} (T : ι → ℤ⟦X⟧) (hs : Summable fun x ↦ n25_dι (T x))
    (s : Finset ι) {K : ℕ} (hT : ∀ x ∉ s, ∀ k < K, coeff k (T x) = 0) {k : ℕ} (hk : k < K) :
    (∑' x, n25_dι (T x)).coeff (k : ℤ) = ((coeff k (∑ x ∈ s, T x) : ℤ) : ℚ) := by
  rw [n77_ii_coeff_tsum hs k s (fun x hx ↦ by rw [n77_ii_ι_coeff_nat, hT x hx k hk,
    Int.cast_zero]), map_sum]
  push_cast
  exact sum_congr rfl fun x _ ↦ n77_ii_ι_coeff_nat _ _

lemma n77_ii_tsum_ι_neg {ι : Type*} (T : ι → ℤ⟦X⟧) (hs : Summable fun x ↦ n25_dι (T x))
    {k : ℤ} (hk : k < 0) : (∑' x, n25_dι (T x)).coeff k = 0 := by
  rw [n77_ii_coeff_tsum hs k ∅ (fun x _ ↦ n77_ii_ι_coeff_neg _ hk), sum_empty]

lemma n77_ii_coeff_Xpow_mul {K e : ℕ} (P : ℤ⟦X⟧) (he : K ≤ e) {k : ℕ} (hk : k < K) :
    coeff k (X ^ e * P) = 0 := by
  rw [coeff_X_pow_mul', ite_eq_right (by omega)]


/-! ### Reduction modulo `2` -/

/-- Reduction modulo `2`. -/
abbrev n77_ii_μ : ℤ⟦X⟧ →+* (ZMod 2)⟦X⟧ := PowerSeries.map (Int.castRingHom (ZMod 2))

lemma n77_ii_μ_poch (n : ℕ) :
    n77_ii_μ (n25_dposPoch n) = ∏ i ∈ range n, (1 + (X : (ZMod 2)⟦X⟧) ^ (i + 1)) := by
  rw [n25_dposPoch, map_prod]
  simp

lemma n77_ii_rep_poch {K : ℕ} (hK : 0 < K) (n : ℕ) :
    Rep2 K (mulPoch2 K n 1) (n77_ii_μ (n25_dposPoch n)) := by
  rw [n77_ii_μ_poch]
  simpa using rep2_mulPoch n (rep2_one hK)

lemma n77_ii_rep_ge {K e : ℕ} (P : (ZMod 2)⟦X⟧) (he : K ≤ e) : Rep2 K 0 (X ^ e * P) :=
  ⟨Nat.two_pow_pos _, fun k hk ↦ by rw [coeff_X_pow_mul', ite_eq_right (by omega), bitV_zero]⟩

/-- `X^e·a` if `e < K`, else `0`. -/
def n77_ii_sh (K e a : ℕ) : ℕ := if e < K then shiftMask K e a else 0

lemma n77_ii_rep_sh {K e a : ℕ} {P : (ZMod 2)⟦X⟧} (ha : Rep2 K a P) :
    Rep2 K (n77_ii_sh K e a) (X ^ e * P) := by
  unfold n77_ii_sh
  split_ifs with h
  · exact rep2_shift ha
  · exact n77_ii_rep_ge _ (by omega)

lemma n77_ii_bit {K n : ℕ} {T : ℤ⟦X⟧} (h : Rep2 K n (n77_ii_μ T)) {k : ℕ} (hk : k < K) :
    bitV n k = ((coeff k T : ℤ) : ZMod 2) := by
  rw [← h.2 k hk, coeff_map]; rfl

/-! ### `𝔊(2d, 2e)` -/

/-- The exponent `m² − mn + n² + dm + en` in `ℕ`. -/
def n77_ii_ex (d e m n : ℕ) : ℕ := m * m + n * n + d * m + e * n - m * n

/-- The truncation of `𝔊(2d, 2e)` (box `B`). -/
noncomputable def n77_ii_TG (B d e : ℕ) : ℤ⟦X⟧ :=
  ∑ m ∈ range B, (∑ n ∈ range B, X ^ n77_ii_ex d e m n * n25_dposPoch n) * n25_dposPoch m

/-- `𝔊(2d, 2e)` modulo `2` below `q^K`, bit-packed. -/
def n77_ii_gg2 (K B d e : ℕ) : ℕ :=
  sum2 B fun m ↦ mulPoch2 K m (sum2 B fun n ↦ n77_ii_sh K (n77_ii_ex d e m n) (mulPoch2 K n 1))

lemma n77_ii_rep_gg {K : ℕ} (hK : 0 < K) (B d e : ℕ) :
    Rep2 K (n77_ii_gg2 K B d e) (n77_ii_μ (n77_ii_TG B d e)) := by
  simp only [n77_ii_TG, map_sum, map_mul, map_pow, map_X]
  refine rep2_sum K B _ _ fun m _ ↦ ?_
  rw [n77_ii_μ_poch]
  exact rep2_mulPoch m (rep2_sum K B _ _ fun n _ ↦ n77_ii_rep_sh (n77_ii_rep_poch hK n))

lemma n77_ii_ex_ge {d e m n B K : ℕ} (hB : 2 * K ≤ B * B) (h : B ≤ m ∨ B ≤ n) :
    K ≤ n77_ii_ex d e m n := by
  have h1 : 2 * (m * n) ≤ m * m + n * n := by nlinarith [sq_nonneg ((m : ℤ) - n)]
  have h2 : B * B ≤ m * m ∨ B * B ≤ n * n := by
    rcases h with h | h
    · exact Or.inl (Nat.mul_le_mul h h)
    · exact Or.inr (Nat.mul_le_mul h h)
  unfold n77_ii_ex
  rcases h2 with h2 | h2 <;> omega

lemma n77_ii_gt_eq (d e m n : ℕ) : rk_gt (K := ℚ) d e (m, n) =
    n25_dι (X ^ n77_ii_ex d e m n * n25_dposPoch m * n25_dposPoch n) := by
  have h1 : m * n ≤ m * m + n * n + d * m + e * n := by nlinarith [sq_nonneg ((m : ℤ) - n)]
  have hx : rk_X d e m n = ((n77_ii_ex d e m n : ℕ) : ℤ) := by
    rw [rk_X, n77_ii_ex, Nat.cast_sub h1]; push_cast; ring
  rw [rk_gt, hx, zpow_natCast, map_mul, map_mul, map_pow, n25_dι_X, n25_dι_posPoch,
    n25_dι_posPoch]

lemma n77_ii_GG_eq (d e : ℕ) : rk_GG (K := ℚ) d e =
    ∑' p : ℕ × ℕ, n25_dι (X ^ n77_ii_ex d e p.1 p.2 * n25_dposPoch p.1 * n25_dposPoch p.2) :=
  tsum_congr fun p ↦ n77_ii_gt_eq d e p.1 p.2

lemma n77_ii_GG_summable (d e : ℕ) : Summable fun p : ℕ × ℕ ↦
    n25_dι (X ^ n77_ii_ex d e p.1 p.2 * n25_dposPoch p.1 * n25_dposPoch p.2) := by
  convert rk_summable_gt (K := ℚ) d e using 1
  funext p
  exact (n77_ii_gt_eq d e p.1 p.2).symm

lemma n77_ii_GG_neg (d e : ℕ) {k : ℤ} (hk : k < 0) : (rk_GG (K := ℚ) d e).coeff k = 0 := by
  rw [n77_ii_GG_eq]; exact n77_ii_tsum_ι_neg _ (n77_ii_GG_summable d e) hk

lemma n77_ii_GG_coeff {d e K B : ℕ} (hB : 2 * K ≤ B * B) {k : ℕ} (hk : k < K) :
    (rk_GG (K := ℚ) d e).coeff (k : ℤ) = ((coeff k (n77_ii_TG B d e) : ℤ) : ℚ) := by
  rw [n77_ii_GG_eq, n77_ii_tsum_ι _ (n77_ii_GG_summable d e) (range B ×ˢ range B) (K := K)
    (fun p hp k hk ↦ ?_) hk]
  · rw [n77_ii_TG, sum_product]
    congr 2
    refine sum_congr rfl fun m _ ↦ ?_
    rw [sum_mul]
    exact sum_congr rfl fun n _ ↦ by ring
  · rw [mul_assoc]
    refine n77_ii_coeff_Xpow_mul _ (n77_ii_ex_ge hB ?_) hk
    simp only [mem_product, mem_range, not_and_or, not_lt] at hp
    exact hp

/-! ### `Ψ(2e)` and the diagonals `S_d` -/

/-- The truncation of `Ψ(2e)`. -/
noncomputable def n77_ii_TΨ (B e : ℕ) : ℤ⟦X⟧ :=
  ∑ n ∈ range B, X ^ (n * n + e * n) * n25_dposPoch n

/-- `Ψ(2e)` modulo `2` below `q^K`, bit-packed. -/
def n77_ii_psi2 (K B e : ℕ) : ℕ := sum2 B fun n ↦ n77_ii_sh K (n * n + e * n) (mulPoch2 K n 1)

lemma n77_ii_rep_psi {K : ℕ} (hK : 0 < K) (B e : ℕ) :
    Rep2 K (n77_ii_psi2 K B e) (n77_ii_μ (n77_ii_TΨ B e)) := by
  simp only [n77_ii_TΨ, map_sum, map_mul, map_pow, map_X]
  exact rep2_sum K B _ _ fun n _ ↦ n77_ii_rep_sh (n77_ii_rep_poch hK n)

lemma n77_ii_ψt_eq (e n : ℕ) :
    rk_ψt (K := ℚ) e n = n25_dι (X ^ (n * n + e * n) * n25_dposPoch n) := by
  rw [rk_ψt, show (n : ℤ) ^ 2 + (e : ℤ) * n = ((n * n + e * n : ℕ) : ℤ) by push_cast; ring,
    zpow_natCast, map_mul, map_pow, n25_dι_X, n25_dι_posPoch]

lemma n77_ii_Ψ_summable (e : ℕ) :
    Summable fun n : ℕ ↦ n25_dι (X ^ (n * n + e * n) * n25_dposPoch n) := by
  convert rk_summable_ψt (K := ℚ) e using 1
  funext n
  exact (n77_ii_ψt_eq e n).symm

lemma n77_ii_Ψ_neg (e : ℕ) {k : ℤ} (hk : k < 0) : (rk_Ψ (K := ℚ) e).coeff k = 0 := by
  rw [rk_Ψ, tsum_congr (n77_ii_ψt_eq e)]; exact n77_ii_tsum_ι_neg _ (n77_ii_Ψ_summable e) hk

lemma n77_ii_sq_ge {K B n : ℕ} (hB : K ≤ B * B) (hn : n ∉ range B) (c : ℕ) :
    K ≤ n * n + c * n := by
  have h := not_lt.1 (mem_range.not.1 hn)
  have := Nat.mul_le_mul h h
  nlinarith

lemma n77_ii_Ψ_coeff {e K B : ℕ} (hB : K ≤ B * B) {k : ℕ} (hk : k < K) :
    (rk_Ψ (K := ℚ) e).coeff (k : ℤ) = ((coeff k (n77_ii_TΨ B e) : ℤ) : ℚ) := by
  rw [rk_Ψ, tsum_congr (n77_ii_ψt_eq e), n77_ii_tsum_ι _ (n77_ii_Ψ_summable e) (range B)
    (K := K) (fun n hn k hk ↦ n77_ii_coeff_Xpow_mul _ (n77_ii_sq_ge hB hn e) hk) hk]
  rfl

/-- The truncation of `S_d = A_d(0)`. -/
noncomputable def n77_ii_TA (B d : ℕ) : ℤ⟦X⟧ :=
  ∑ n ∈ range B, X ^ (n * n + d * n) * (n25_dposPoch (n + d) * n25_dposPoch n)

/-- `S_d` modulo `2` below `q^K`, bit-packed. -/
def n77_ii_ad2 (K B d : ℕ) : ℕ :=
  sum2 B fun n ↦ n77_ii_sh K (n * n + d * n) (mulPoch2 K n (mulPoch2 K (n + d) 1))

lemma n77_ii_rep_ad {K : ℕ} (hK : 0 < K) (B d : ℕ) :
    Rep2 K (n77_ii_ad2 K B d) (n77_ii_μ (n77_ii_TA B d)) := by
  simp only [n77_ii_TA, map_sum, map_mul, map_pow, map_X]
  refine rep2_sum K B _ _ fun n _ ↦ n77_ii_rep_sh ?_
  rw [n77_ii_μ_poch n]
  exact rep2_mulPoch n (n77_ii_rep_poch hK (n + d))

lemma n77_ii_Adt_eq (d n : ℕ) : rk_Adt (K := ℚ) d 0 n =
    n25_dι (X ^ (n * n + d * n) * (n25_dposPoch (n + d) * n25_dposPoch n)) := by
  rw [rk_Adt, show (n : ℤ) ^ 2 + ((d + 0 : ℕ) : ℤ) * n = ((n * n + d * n : ℕ) : ℤ) by
    push_cast; ring, zpow_natCast, map_mul, map_mul, map_pow, n25_dι_X,
    n25_dι_posPoch, n25_dι_posPoch]
  ring

lemma n77_ii_Ad_summable (d : ℕ) : Summable fun n : ℕ ↦
    n25_dι (X ^ (n * n + d * n) * (n25_dposPoch (n + d) * n25_dposPoch n)) := by
  convert rk_summable_At (K := ℚ) d 0 using 1
  funext n
  exact (n77_ii_Adt_eq d n).symm

lemma n77_ii_Ad_neg (d : ℕ) {k : ℤ} (hk : k < 0) : (rk_Ad (K := ℚ) d 0).coeff k = 0 := by
  rw [rk_Ad, tsum_congr (n77_ii_Adt_eq d)]; exact n77_ii_tsum_ι_neg _ (n77_ii_Ad_summable d) hk

lemma n77_ii_Ad_coeff {d K B : ℕ} (hB : K ≤ B * B) {k : ℕ} (hk : k < K) :
    (rk_Ad (K := ℚ) d 0).coeff (k : ℤ) = ((coeff k (n77_ii_TA B d) : ℤ) : ℚ) := by
  rw [rk_Ad, tsum_congr (n77_ii_Adt_eq d), n77_ii_tsum_ι _ (n77_ii_Ad_summable d) (range B)
    (K := K) (fun n hn k hk ↦ n77_ii_coeff_Xpow_mul _ (n77_ii_sq_ge hB hn d) hk) hk]
  rfl

/-! ### `ψ₀`, `ψ₁` and `1` -/

lemma n77_ii_ψ0_eq : t4_ψ0 (K := ℚ) = n25_dι n25_dpsi0 := by
  ext d
  rw [n25_d_coeff_ψ0, n25_dι_coeff]; rfl

lemma n77_ii_ψ1_eq : t4_ψ1 (K := ℚ) = n25_dι n25_dpsi1 := by
  ext d
  rw [n25_d_coeff_ψ1, n25_dι_coeff]; rfl

lemma n77_ii_sum_range_eq {f : ℕ → ℤ} {a b : ℕ} (ha : ∀ n, a ≤ n → f n = 0)
    (hb : ∀ n, b ≤ n → f n = 0) : ∑ n ∈ range a, f n = ∑ n ∈ range b, f n := by
  rcases le_total a b with h | h
  · exact sum_subset (range_mono h) fun n _ hn ↦ ha n (by simpa using hn)
  · exact (sum_subset (range_mono h) fun n _ hn ↦ hb n (by simpa using hn)).symm

/-- `Σ_n q^{c(n)}(−q)_n` modulo `2` below `q^K` (`n < B`), bit-packed. -/
def n77_ii_fifth2 (K B : ℕ) (c : ℕ → ℕ) : ℕ := sum2 B fun n ↦ n77_ii_sh K (c n) (mulPoch2 K n 1)

lemma n77_ii_rep_fifth {K B : ℕ} (hK : 0 < K) (c : ℕ → ℕ) (P : ℤ⟦X⟧)
    (hP : ∀ k, coeff k P = ∑ n ∈ range (k + 1), coeff k (X ^ c n * n25_dposPoch n))
    (hc : ∀ n, n ≤ c n) (hB : ∀ n, B ≤ n → K ≤ c n) :
    Rep2 K (n77_ii_fifth2 K B c) (n77_ii_μ P) := by
  have hrep : Rep2 K (n77_ii_fifth2 K B c)
      (n77_ii_μ (∑ n ∈ range B, X ^ c n * n25_dposPoch n)) := by
    simp only [map_sum, map_mul, map_pow, map_X]
    exact rep2_sum K B _ _ fun n _ ↦ n77_ii_rep_sh (n77_ii_rep_poch hK n)
  refine ⟨hrep.1, fun k hk ↦ ?_⟩
  have hz : coeff k P = coeff k (∑ n ∈ range B, X ^ c n * n25_dposPoch n) := by
    rw [hP, map_sum]
    refine n77_ii_sum_range_eq (fun n hn ↦ ?_) (fun n hn ↦ ?_)
    · exact n77_ii_coeff_Xpow_mul (K := k + 1) _ (by have := hc n; omega) (by omega)
    · exact n77_ii_coeff_Xpow_mul _ (hB n hn) hk
  rw [← hrep.2 k hk, coeff_map, coeff_map, hz]

lemma n77_ii_rep_ψ0 {K B : ℕ} (hK : 0 < K) (hB : K ≤ (B + 2).choose 2) :
    Rep2 K (n77_ii_fifth2 K B fun n ↦ (n + 2).choose 2) (n77_ii_μ n25_dpsi0) :=
  n77_ii_rep_fifth hK _ _ (fun k ↦ by rw [n25_dpsi0, coeff_mk])
    (fun n ↦ (Nat.le_succ n).trans (n25_d_le_choose (n + 1)))
    (fun n hn ↦ hB.trans (Nat.choose_le_choose 2 (by omega)))

lemma n77_ii_rep_ψ1 {K B : ℕ} (hK : 0 < K) (hB : K ≤ (B + 1).choose 2) :
    Rep2 K (n77_ii_fifth2 K B fun n ↦ (n + 1).choose 2) (n77_ii_μ n25_dpsi1) :=
  n77_ii_rep_fifth hK _ _ (fun k ↦ by rw [n25_dpsi1, coeff_mk]) n25_d_le_choose
    (fun n hn ↦ hB.trans (Nat.choose_le_choose 2 (by omega)))

lemma n77_ii_ι_neg (P : ℤ⟦X⟧) : ∀ k : ℤ, k < 0 → (n25_dι P).coeff k = 0 :=
  fun _ hk ↦ n77_ii_ι_coeff_neg P hk

lemma n77_ii_ι_co (P : ℤ⟦X⟧) (K : ℕ) : ∀ k < K, (n25_dι P).coeff (k : ℤ) = ((coeff k P : ℤ) : ℚ) :=
  fun k _ ↦ n77_ii_ι_coeff_nat P k

lemma n77_ii_rep_one {K : ℕ} (hK : 0 < K) : Rep2 K 1 (n77_ii_μ 1) := by
  rw [map_one]; exact rep2_one hK

/-! ### From vectors to lists -/

lemma n77_ii_nprel {n K D : ℕ} (F : Fin n → ℚ⸨X⸩) (T : Fin n → ℤ⟦X⟧) (g : Fin n → ℕ)
    (hneg : ∀ s, ∀ k : ℤ, k < 0 → (F s).coeff k = 0)
    (hco : ∀ s, ∀ k < K, (F s).coeff (k : ℤ) = ((coeff k (T s) : ℤ) : ℚ))
    (hg : ∀ s : Fin n, Rep2 K (g s) (n77_ii_μ (T s)))
    (h : indep2 (relBits K D (List.ofFn g)) = true)
    (P : Fin n → Polynomial ℚ) (hP : ∀ s, (P s).natDegree ≤ D)
    (hrel : ∑ s, Polynomial.aeval (pp : ℚ⸨X⸩) (P s) * F s = 0) : P = 0 := by
  set gs := List.ofFn g
  have hglen : gs.length = n := List.length_ofFn
  have hgget : ∀ s (hs : s < n), gs.getD s 0 = g ⟨s, hs⟩ := fun s hs ↦ by
    rw [List.getD_eq_getElem _ _ (by rw [hglen]; exact hs), List.getElem_ofFn]
  set FL := List.ofFn F
  set fs := List.ofFn fun s ↦ (List.range K).map fun k ↦ coeff k (T s)
  set P' : ℕ → Polynomial ℚ := fun s ↦ if h : s < n then P ⟨s, h⟩ else 0
  have hFL : FL.length = n := List.length_ofFn
  have hfsl : fs.length = n := List.length_ofFn
  have hget : ∀ s (hs : s < n), FL.getD s 0 = F ⟨s, hs⟩ := fun s hs ↦ by
    rw [List.getD_eq_getElem _ _ (by rw [hFL]; exact hs), List.getElem_ofFn]
  have hfget : ∀ s (hs : s < n), ∀ k < K, (fs.getD s []).getD k 0 = coeff k (T ⟨s, hs⟩) := by
    intro s hs k hk
    rw [List.getD_eq_getElem fs [] (by rw [hfsl]; exact hs), List.getElem_ofFn,
      List.getD_eq_getElem _ _ (by simpa using hk), List.getElem_map, List.getElem_range]
  have := no_poly_relation_two (K := K) (D := D) FL fs gs (by rw [hFL, hfsl])
    (by rw [hglen, hfsl])
    (fun f hf ↦ by
      obtain ⟨s, rfl⟩ := List.mem_ofFn.1 hf
      simp)
    (fun s hs k hk ↦ by rw [hget s (by rwa [hFL] at hs)]; exact hneg _ k hk)
    (fun s hs k hk ↦ by
      rw [hget s (by rwa [hFL] at hs), hfget s (by rwa [hFL] at hs) k hk]
      exact hco _ k hk)
    (fun s hs k hk ↦ by
      rw [hfget s (by rwa [hfsl] at hs) k hk, hgget s (by rwa [hfsl] at hs)]
      exact n77_ii_bit (hg ⟨s, by rwa [hfsl] at hs⟩) hk)
    h P' (fun s ↦ by simp only [P']; split_ifs <;> simp [hP])
    (by
      rw [hFL, ← Fin.sum_univ_eq_sum_range (fun s ↦ Polynomial.aeval
        (HahnSeries.single (1 : ℤ) (1 : ℚ)) (P' s) * FL.getD s 0) n]
      convert hrel using 2 with s
      simp only [P', s.2, ↓reduceDIte, hget s s.2]
      rfl)
  funext s
  have h1 := this s (by rw [hFL]; exact s.2)
  simpa [P', s.2] using h1

/-! ### The kernel checks -/

/-- The five members other than d1152 with `Ψ(0), Ψ(2), Ψ(4)`, `1`, modulo `2` below `q^162`. -/
def n77_ii_gA : Fin 9 → ℕ :=
  ![n77_ii_gg2 162 18 0 1, n77_ii_gg2 162 18 0 2, n77_ii_gg2 162 18 1 1, n77_ii_gg2 162 18 1 2,
    n77_ii_gg2 162 18 2 2, n77_ii_psi2 162 18 0, n77_ii_psi2 162 18 1, n77_ii_psi2 162 18 2, 1]

/-- `ψ₀` modulo `2` below `q^119`. -/
def n77_ii_ψ0b : ℕ := n77_ii_fifth2 119 16 fun n ↦ (n + 2).choose 2

/-- `ψ₁` modulo `2` below `q^119`. -/
def n77_ii_ψ1b : ℕ := n77_ii_fifth2 119 16 fun n ↦ (n + 1).choose 2

/-- d1152, `ψ₀², ψ₀ψ₁, ψ₁², ψ₀, ψ₁, 1` modulo `2` below `q^119`. -/
def n77_ii_gB : Fin 7 → ℕ :=
  ![n77_ii_gg2 119 16 0 0, mul2 119 n77_ii_ψ0b n77_ii_ψ0b, mul2 119 n77_ii_ψ0b n77_ii_ψ1b,
    mul2 119 n77_ii_ψ1b n77_ii_ψ1b, n77_ii_ψ0b, n77_ii_ψ1b, 1]

/-- `S₀, S₁, S₂, S₃, 1` modulo `2` below `q^65`. -/
def n77_ii_gC : Fin 5 → ℕ :=
  ![n77_ii_ad2 65 9 0, n77_ii_ad2 65 9 1, n77_ii_ad2 65 9 2, n77_ii_ad2 65 9 3, 1]

lemma n77_ii_chkA : indep2 (relBits 162 17 (List.ofFn n77_ii_gA)) = true := by decide +kernel

lemma n77_ii_chkB : indep2 (relBits 119 16 (List.ofFn n77_ii_gB)) = true := by decide +kernel

lemma n77_ii_chkC : indep2 (relBits 65 12 (List.ofFn n77_ii_gC)) = true := by decide +kernel

end MockTheta.N77
