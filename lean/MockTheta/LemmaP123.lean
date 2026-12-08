module

public import MockTheta.ThetaE
public import Mathlib.Combinatorics.Enumerative.Pentagonal.Basic
import Mathlib.Tactic
import RogersRamanujan.NumberTheory.QTheory.BinomialTheorem
import RogersRamanujan.NumberTheory.QTheory.Pentagonal
import RogersRamanujan.Topology.Algebra.Nonarchimedean.Strong
import RogersRamanujan.NumberTheory.QTheory.StrongNonarchimedean
import Mathlib.RingTheory.MvPowerSeries.LinearTopology
import Mathlib.RingTheory.PowerSeries.PiTopology

/-!
# Lemma P123 (v148): the constant terms of `Θ·E`

`(Q²; Q²)∞·Θ(z)E(z) = (1 − z⁻²)·[Σ_m (−1)^m Q^{m²−m}z^{2m}]·[Σ_l s^{l²}z^l]`, and
`θ_N = CT[Θ(z)E(z)z^N] = τ(N) − τ(N − 2)`.
-/

@[expose] public section

open PowerSeries Finset Filter Topology
open scoped QTheory PowerSeries.DiscreteTopology

namespace MockTheta.ZS

variable {K : Type*} [Field K]

/-! ## Two product identities -/

lemma poch_split {R : Type*} [CommRing R] (a q : R) (n : ℕ) :
    (a; q)_(2 * n) = (a; q ^ 2)_n * (a * q; q ^ 2)_n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [show 2 * (n + 1) = 2 * n + 1 + 1 by ring, qPochhammer_succ', qPochhammer_succ', ih,
      qPochhammer_succ', qPochhammer_succ']
    rw [show 2 * n + 1 = 2 * n + 1 from rfl, pow_succ q (2 * n), pow_mul]
    ring

lemma poch_sq {R : Type*} [CommRing R] (a q : R) (n : ℕ) :
    (a ^ 2; q ^ 2)_n = (a; q)_n * (-a; q)_n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [qPochhammer_succ', qPochhammer_succ', qPochhammer_succ', ih, ← pow_mul,
      mul_comm 2 n, pow_mul]
    ring

lemma tendsto_two_mul : Tendsto (fun n : ℕ ↦ 2 * n) atTop atTop :=
  tendsto_atTop_atTop.mpr fun b ↦ ⟨b, fun a ha ↦ by omega⟩

lemma isTopNil_sq {q : ZR K} (hq : IsTopologicallyNilpotent q) :
    IsTopologicallyNilpotent (q ^ 2) := by
  rw [pow_two]; exact hq.mul_right q

lemma pochInf_split (a : ZR K) {q : ZR K} (hq : IsTopologicallyNilpotent q) :
    (a; q)_∞ = (a; q ^ 2)_∞ * (a * q; q ^ 2)_∞ := by
  have h1 := (tendsto_qPochhammer_qPochhammerInf (a := a) hq).comp tendsto_two_mul
  have h2 := (tendsto_qPochhammer_qPochhammerInf (a := a) (isTopNil_sq hq)).mul
    (tendsto_qPochhammer_qPochhammerInf (a := a * q) (isTopNil_sq hq))
  refine tendsto_nhds_unique h1 ?_
  convert h2 using 1
  funext n
  exact poch_split a q n

lemma pochInf_sq (a : ZR K) {q : ZR K} (hq : IsTopologicallyNilpotent q) :
    (a ^ 2; q ^ 2)_∞ = (a; q)_∞ * (-a; q)_∞ := by
  have h1 := tendsto_qPochhammer_qPochhammerInf (a := a ^ 2) (isTopNil_sq hq)
  have h2 := (tendsto_qPochhammer_qPochhammerInf (a := a) hq).mul
    (tendsto_qPochhammer_qPochhammerInf (a := -a) hq)
  refine tendsto_nhds_unique h1 ?_
  convert h2 using 1
  funext n
  exact poch_sq a q n

/-! ## `Θ·E` as a product of two theta series -/

lemma unit_XZ (m : ℤ) : ((X * z m : ZR K); Q)_∞ * bInv ((X * z m : ZR K); Q)_∞ = 1 :=
  (isUnit_qPochhammerInf (isTopNil_X.mul_right _) isTopNil_Q).mul_bInv_cancel

lemma pochInf_z (m : ℤ) : ((z (2 * m) : ZR K); Q)_∞ = (z (2 * m); Q ^ 2)_∞ *
    ((X * z m : ZR K); Q)_∞ * (-(X * z m : ZR K); Q)_∞ := by
  rw [pochInf_split _ isTopNil_Q, mul_assoc, ← pochInf_sq _ isTopNil_Q]
  congr 2
  rw [mul_pow, z_pow, Q, mul_comm, show ((2 : ℕ) : ℤ) * m = 2 * m by norm_num]

/-- `(Q²; Q²)∞·Θ·E = (1 − z⁻²)·(Q²; Q²)∞(z²; Q²)∞(z⁻²Q²; Q²)∞·(Q)∞(−sz; Q)∞(−s/z; Q)∞`. -/
lemma ΘE_prod : ((Q : ZR K) ^ 2; Q ^ 2)_∞ * (Θ * E) = (1 - z (-2)) *
    (((Q : ZR K) ^ 2; Q ^ 2)_∞ * (z 2; Q ^ 2)_∞ * (z (-2) * Q ^ 2; Q ^ 2)_∞) *
    ((Q; Q)_∞ * (-(X * z 1); Q)_∞ * (-(X * z (-1)); Q)_∞) := by
  have h2 := pochInf_z (K := K) 1
  have hm2 := pochInf_z (K := K) (-1)
  have hs := qPochhammerInf_eq_one_sub_mul_qPochhammerInf (a := (z (-2) : ZR K))
    (isTopNil_sq (isTopNil_Q (K := K)))
  have u1 := unit_XZ (K := K) 1
  have u2 := unit_XZ (K := K) (-1)
  simp only [show (2 : ℤ) * 1 = 2 by norm_num, show (2 : ℤ) * -1 = -2 by norm_num] at h2 hm2
  rw [Θ, E, h2, hm2, hs]
  linear_combination ((Q : ZR K) ^ 2; Q ^ 2)_∞ * (Q; Q)_∞ * (z 2; Q ^ 2)_∞ *
    (-(X * z 1 : ZR K); Q)_∞ * (1 - z (-2)) * (z (-2) * Q ^ 2; Q ^ 2)_∞ *
    (-(X * z (-1) : ZR K); Q)_∞ *
    (((X * z 1 : ZR K); Q)_∞ * bInv ((X * z 1 : ZR K); Q)_∞ * u2 + u1)

/-! ## The two theta series -/

/-- `(−1)^m Q^{m²−m}`, the coefficient of `z^{2m}` in the first theta series. -/
noncomputable def c1 (m : ℤ) : K⟦X⟧ := (m.negOnePow : K⟦X⟧) * X ^ (4 * tri (m - 1))

/-- `s^{l²}`, the coefficient of `z^l` in the second theta series. -/
noncomputable def c2 (l : ℤ) : K⟦X⟧ := X ^ (l.natAbs ^ 2)

lemma tri_sub_one_nat (k : ℕ) : tri ((k : ℤ) - 1) = k.choose 2 := by
  rcases k with _ | k
  · simp [tri]
  · rw [show ((k + 1 : ℕ) : ℤ) - 1 = k by push_cast; ring, tri_nat]

lemma tri_neg_sub_one_nat (k : ℕ) : tri (-(k : ℤ) - 1) = (k + 1).choose 2 := by
  rw [show -(k : ℤ) - 1 = -((k + 1 : ℕ) : ℤ) by push_cast; ring, tri_neg_nat]

/-- `(Q²; Q²)∞(z²; Q²)∞(z⁻²Q²; Q²)∞ = Σ_m (−1)^m Q^{m²−m}z^{2m}`. -/
lemma hasSum_S1 : HasSum (fun m : ℤ ↦ ι (c1 m) * z (2 * m))
    (((Q : ZR K) ^ 2; Q ^ 2)_∞ * (z 2; Q ^ 2)_∞ * (z (-2) * Q ^ 2; Q ^ 2)_∞) := by
  have hab : z 2 * (z (-2) * Q ^ 2) = ((Q : ZR K) ^ 2) := by
    rw [← mul_assoc, ← z_add, show (2 : ℤ) + -2 = 0 by norm_num, z_zero, one_mul]
  convert jacobi_triple_product_hasSum' (isTopNil_sq isTopNil_Q) hab using 1
  funext n
  obtain ⟨k, rfl | rfl⟩ := n.eq_nat_or_neg
  · simp only [c1, abPow_nat, Int.natAbs_natCast, tri_sub_one_nat, map_mul,
      Int.cast_negOnePow_natCast, map_pow, map_neg, map_one, ι_X]
    rw [neg_pow (z 2) k, z_pow, Q, ← pow_mul, ← pow_mul, show (k : ℤ) * 2 = 2 * k by ring]
    ring_nf
  · simp only [c1, abPow_neg_nat, Int.natAbs_neg, Int.natAbs_natCast, tri_neg_sub_one_nat,
      map_mul, Int.negOnePow_neg, Int.cast_negOnePow_natCast, map_pow, map_neg, map_one, ι_X]
    rw [neg_pow (z (-2) * Q ^ 2) k, mul_pow, z_pow, Q, ← pow_mul, ← pow_mul, ← pow_mul,
      show (k : ℤ) * -2 = 2 * -(k : ℤ) by ring, Nat.choose_succ_succ', Nat.choose_one_right]
    ring_nf

/-- `(Q)∞(−sz; Q)∞(−s/z; Q)∞ = Σ_l s^{l²}z^l`. -/
lemma hasSum_S2 : HasSum (fun l : ℤ ↦ ι (c2 l) * z l)
    ((Q; Q)_∞ * (-(X * z 1 : ZR K); Q)_∞ * (-(X * z (-1) : ZR K); Q)_∞) := by
  have hab : (X * z 1) * (X * z (-1)) = (Q : ZR K) := by
    rw [mul_mul_mul_comm, ← z_add, show (1 : ℤ) + -1 = 0 by norm_num, z_zero, mul_one, Q,
      pow_two]
  convert jacobi_triple_product_hasSum isTopNil_Q hab using 1
  funext n
  have hc : ∀ k : ℕ, k + 2 * k.choose 2 = k ^ 2 := fun k ↦ by
    have := choose_two_mul_two k
    zify; nlinarith
  obtain ⟨k, rfl | rfl⟩ := n.eq_nat_or_neg
  · simp only [c2, abPow_nat, Int.natAbs_natCast, map_pow, ι_X]
    rw [mul_pow, z_pow, Q, ← pow_mul, mul_one, ← hc k, pow_add]
    ring
  · simp only [c2, abPow_neg_nat, Int.natAbs_neg, Int.natAbs_natCast, map_pow, ι_X]
    rw [mul_pow, z_pow, Q, ← pow_mul, ← hc k, pow_add, show (k : ℤ) * -1 = -(k : ℤ) by ring]
    ring

/-- `CT[S₁S₂z^M] = Σ_m c₁(m)c₂(−M − 2m)`. -/
lemma hasSum_CT_S1S2 (M : ℤ) : HasSum (fun m : ℤ ↦ c1 m * c2 (-M - 2 * m))
    (CT ((((Q : ZR K) ^ 2; Q ^ 2)_∞ * (z 2; Q ^ 2)_∞ * (z (-2) * Q ^ 2; Q ^ 2)_∞) *
      ((Q; Q)_∞ * (-(X * z 1 : ZR K); Q)_∞ * (-(X * z (-1) : ZR K); Q)_∞) * z M)) := by
  have h := hasSum_CT (((hasSum_S1 (K := K)).mul_of_nonarchimedean hasSum_S2).mul_right (z M))
  refine h.prod_fiberwise fun m ↦ ?_
  have e : ∀ l : ℤ, CT (ι (c1 m) * z (2 * m) * (ι (c2 l) * z l) * z M) =
      if l = -M - 2 * m then c1 (K := K) m * c2 (-M - 2 * m) else 0 := fun l ↦ by
    rw [show ι (c1 m) * z (2 * m) * (ι (c2 l) * z l) * z M =
      ι (c1 m * c2 l) * (z (2 * m + l + M) : ZR K) by rw [map_mul, z_add, z_add]; ring,
      CT_ι_mul_z]
    by_cases hl : l = -M - 2 * m
    · subst hl
      rw [show 2 * m + (-M - 2 * m) + M = 0 by ring]
      simp only [↓reduceIte]
    · have h0 : 2 * m + l + M ≠ 0 := by omega
      simp only [h0, hl, ↓reduceIte]
  simp only [e]
  exact hasSum_ite_eq _ _

/-! ## The pentagonal number theorem -/

/-- `τ(N) = (−1)^{⌊N/3⌋}Q^{N(N+2)/6}` for `N ≢ 2 mod 3`, `τ(N) = 0` otherwise (v148). -/
noncomputable def τ (N : ℤ) : K⟦X⟧ :=
  if N % 3 = 2 then 0 else ((N / 3).negOnePow : K⟦X⟧) * X ^ (N * (N + 2) / 3).toNat

/-- `(Q²; Q²)∞ = (s⁴; s⁴)∞` in `K[[s]]`. -/
noncomputable def P4 : K⟦X⟧ := ((X : K⟦X⟧) ^ 4; X ^ 4)_∞

lemma hasSum_P4 : HasSum (fun k : ℤ ↦ (k.negOnePow : K⟦X⟧) * X ^ (4 * pentagonal k))
    (P4 : K⟦X⟧) := by
  have h := hasSum_qPochhammerInf_self (q := (X : K⟦X⟧) ^ 4)
    ((PowerSeries.DiscreteTopology.isTopologicallyNilpotent_X_pow 4).mpr (by norm_num))
  convert h using 1
  · funext k
    rw [Units.smul_def, zsmul_eq_mul, ← pow_mul]
  · rfl

lemma c1_c2 (M m : ℤ) : (c1 m * c2 (-M - 2 * m) : K⟦X⟧) =
    (m.negOnePow : K⟦X⟧) * X ^ (2 * (m - 1) * m + (M + 2 * m) ^ 2).toNat := by
  rw [c1, c2, mul_assoc, ← pow_add]
  congr 2
  have h1 := tri_two (m - 1)
  have h2 : |-M - 2 * m| ^ 2 = (M + 2 * m) ^ 2 := by
    rw [sq_abs]; ring
  zify
  rw [Int.toNat_of_nonneg (by nlinarith [sq_nonneg (M + 2 * m), sq_nonneg (2 * m - 1)])]
  linear_combination 2 * h1 + h2

/-- `Σ_m (−1)^m Q^{m²−m}s^{(M+2m)²} = τ(M)·(Q²; Q²)∞`. -/
lemma hasSum_c1c2 (M : ℤ) : HasSum (fun m ↦ c1 m * c2 (-M - 2 * m)) (τ M * P4 : K⟦X⟧) := by
  simp_rw [c1_c2]
  obtain ⟨j, r, hr, hM⟩ : ∃ j r : ℤ, (r = 0 ∨ r = 1 ∨ r = 2) ∧ M = 3 * j + r :=
    ⟨M / 3, M % 3, by omega, by omega⟩
  subst hM
  rcases hr with rfl | rfl | rfl
  · -- `M = 3j`: `m = k − j`
    have hτ : (τ (3 * j + 0) : K⟦X⟧) = (j.negOnePow : K⟦X⟧) * X ^ (j * (3 * j + 2)).toNat := by
      have h3 : (3 * j + 0) % 3 ≠ 2 := by omega
      have h4 : (3 * j + 0) / 3 = j := by omega
      have h5 : (3 * j + 0) * (3 * j + 0 + 2) / 3 = j * (3 * j + 2) := by
        rw [show (3 * j + 0) * (3 * j + 0 + 2) = 3 * (j * (3 * j + 2)) by ring]; omega
      simp only [τ, h3, h4, h5, ↓reduceIte]
    rw [hτ, ← (Equiv.subRight j).hasSum_iff]
    convert (hasSum_P4 (K := K)).mul_left ((j.negOnePow : K⟦X⟧) * X ^ (j * (3 * j + 2)).toNat)
      using 1
    funext k
    simp only [Function.comp_apply, Equiv.subRight_apply]
    have hp := two_mul_natCast_pentagonal k
    have hs : ((k - j).negOnePow : K⟦X⟧) = (j.negOnePow : K⟦X⟧) * k.negOnePow := by
      rw [Int.negOnePow_sub, mul_comm]; push_cast; ring
    have he : (2 * (k - j - 1) * (k - j) + (3 * j + 0 + 2 * (k - j)) ^ 2).toNat =
        (j * (3 * j + 2)).toNat + 4 * pentagonal k := by
      have h0 : 0 ≤ j * (3 * j + 2) := by nlinarith [sq_nonneg (3 * j + 1)]
      zify
      have h1 : 0 ≤ 2 * (k - j - 1) * (k - j) + (3 * j + 0 + 2 * (k - j)) ^ 2 := by
        nlinarith [sq_nonneg (3 * k - 1), sq_nonneg (3 * j + 1)]
      rw [Int.toNat_of_nonneg h0, Int.toNat_of_nonneg h1]
      linear_combination -2 * hp
    rw [hs, he, pow_add]
    ring
  · -- `M = 3j + 1`: `m = −k − j`
    have hτ : (τ (3 * j + 1) : K⟦X⟧) =
        (j.negOnePow : K⟦X⟧) * X ^ ((3 * j + 1) * (j + 1)).toNat := by
      have h3 : (3 * j + 1) % 3 ≠ 2 := by omega
      have h4 : (3 * j + 1) / 3 = j := by omega
      have h5 : (3 * j + 1) * (3 * j + 1 + 2) / 3 = (3 * j + 1) * (j + 1) := by
        rw [show (3 * j + 1) * (3 * j + 1 + 2) = 3 * ((3 * j + 1) * (j + 1)) by ring]; omega
      simp only [τ, h3, h4, h5, ↓reduceIte]
    rw [hτ, ← ((Equiv.neg ℤ).trans (Equiv.subRight j)).hasSum_iff]
    convert (hasSum_P4 (K := K)).mul_left
      ((j.negOnePow : K⟦X⟧) * X ^ ((3 * j + 1) * (j + 1)).toNat) using 1
    funext k
    simp only [Function.comp_apply, Equiv.trans_apply, Equiv.neg_apply, Equiv.subRight_apply]
    have hp := two_mul_natCast_pentagonal k
    have hs : ((-k - j).negOnePow : K⟦X⟧) = (j.negOnePow : K⟦X⟧) * k.negOnePow := by
      rw [Int.negOnePow_sub, Int.negOnePow_neg, mul_comm]; push_cast; ring
    have he : (2 * (-k - j - 1) * (-k - j) + (3 * j + 1 + 2 * (-k - j)) ^ 2).toNat =
        ((3 * j + 1) * (j + 1)).toNat + 4 * pentagonal k := by
      have h0 : 0 ≤ (3 * j + 1) * (j + 1) := by nlinarith [sq_nonneg (3 * j + 2)]
      zify
      have h1 : 0 ≤ 2 * (-k - j - 1) * (-k - j) + (3 * j + 1 + 2 * (-k - j)) ^ 2 := by
        nlinarith [sq_nonneg (3 * k - 1), sq_nonneg (3 * j + 2), sq_nonneg (k + j)]
      rw [Int.toNat_of_nonneg h0, Int.toNat_of_nonneg h1]
      linear_combination -2 * hp
    rw [hs, he, pow_add]
    ring
  · -- `M = 3j + 2`: the terms cancel in pairs, `m ↔ −m − 2j − 1`
    have hτ : (τ (3 * j + 2) : K⟦X⟧) = 0 := by
      have h3 : (3 * j + 2) % 3 = 2 := by omega
      simp only [τ, h3, ↓reduceIte]
    rw [hτ, zero_mul]
    have hfs : Summable (fun m : ℤ ↦ (m.negOnePow : K⟦X⟧) *
        X ^ (2 * (m - 1) * m + (3 * j + 2 + 2 * m) ^ 2).toNat) := by
      have := (hasSum_CT_S1S2 (K := K) (3 * j + 2)).summable
      simp_rw [c1_c2] at this
      exact this
    have hgs := (hfs.indicator {m : ℤ | -j ≤ m}).hasSum
    have h2 := hgs.sub ((((Equiv.neg ℤ).trans (Equiv.subRight (2 * j + 1))).hasSum_iff).mpr hgs)
    rw [sub_self] at h2
    convert h2 using 1
    funext m
    simp only [Function.comp_apply, Equiv.trans_apply, Equiv.neg_apply, Equiv.subRight_apply,
      Set.indicator_apply, Set.mem_ofPred_eq]
    by_cases hm : -j ≤ m
    · have h' : ¬ (-j ≤ -m - (2 * j + 1)) := by omega
      simp only [hm, h', ↓reduceIte, sub_zero]
    · have h' : -j ≤ -m - (2 * j + 1) := by omega
      simp only [hm, h', ↓reduceIte, zero_sub]
      have hs : ((-m - (2 * j + 1)).negOnePow : K⟦X⟧) = -(m.negOnePow : K⟦X⟧) := by
        rw [show -m - (2 * j + 1) = -m - 2 * j - 1 by ring, Int.negOnePow_sub,
          Int.negOnePow_sub, Int.negOnePow_neg, Int.negOnePow_one, Int.negOnePow_two_mul]
        push_cast; ring
      have he : 2 * (-m - (2 * j + 1) - 1) * (-m - (2 * j + 1)) +
          (3 * j + 2 + 2 * (-m - (2 * j + 1))) ^ 2 =
          2 * (m - 1) * m + (3 * j + 2 + 2 * m) ^ 2 := by ring
      rw [hs, he]; ring

/-! ## Lemma P123 -/

lemma isTopNil_X4 : IsTopologicallyNilpotent ((X : K⟦X⟧) ^ 4) :=
  (PowerSeries.DiscreteTopology.isTopologicallyNilpotent_X_pow 4).mpr (by norm_num)

lemma ι_P4 : ι (P4 : K⟦X⟧) = ((Q : ZR K) ^ 2; Q ^ 2)_∞ := by
  rw [P4, map_qPochhammerInf (ι (K := K)) PowerSeries.DiscreteTopology.continuous_map _ isTopNil_X4,
    map_pow, ι_X, Q, ← pow_mul]

lemma P4_ne_zero : (P4 : K⟦X⟧) ≠ 0 := by
  have h : IsUnit (((X : K⟦X⟧) ^ 4; X ^ 4)_∞) := isUnit_qPochhammerInf isTopNil_X4 isTopNil_X4
  rw [P4]
  exact h.ne_zero

/-- `θ_N = CT[Θ(z)E(z)z^N]` (v148). -/
noncomputable def θN (N : ℤ) : K⟦X⟧ := CT (Θ * E * z N)

lemma CT_S1S2 (M : ℤ) :
    CT ((((Q : ZR K) ^ 2; Q ^ 2)_∞ * (z 2; Q ^ 2)_∞ * (z (-2) * Q ^ 2; Q ^ 2)_∞) *
      ((Q; Q)_∞ * (-(X * z 1 : ZR K); Q)_∞ * (-(X * z (-1) : ZR K); Q)_∞) * z M) =
      τ M * P4 :=
  (hasSum_CT_S1S2 M).unique (hasSum_c1c2 M)

/-- **Lemma P123 (i)** (v148): `(Q²; Q²)∞·Θ(z)E(z) = (1 − z⁻²)·S₁·S₂` with
`S₁ = Σ_m (−1)^m Q^{m²−m}z^{2m}` and `S₂ = Σ_l s^{l²}z^l`.

Scope: in `K[z, z⁻¹][[s]]` (`K` any field), `Q = s²`, `E = 1/((sz; Q)∞(s/z; Q)∞)`; the two
theta series as `HasSum` in the coefficientwise topology, and the division by `(Q²; Q²)∞`
written as a product.

[formalises: v148 Lemma P123 (i)] -/
theorem lemmaP123_i : ∃ S₁ S₂ : ZR K, HasSum (fun m : ℤ ↦ ι (c1 m) * z (2 * m)) S₁ ∧
    HasSum (fun l : ℤ ↦ ι (c2 l) * z l) S₂ ∧
    ((Q : ZR K) ^ 2; Q ^ 2)_∞ * (Θ * E) = (1 - z (-2)) * S₁ * S₂ :=
  ⟨_, _, hasSum_S1, hasSum_S2, ΘE_prod⟩

lemma τ_neg (M : ℤ) : (τ (-M - 2) : K⟦X⟧) = -τ M := by
  obtain ⟨j, r, hr, rfl⟩ : ∃ j r : ℤ, (r = 0 ∨ r = 1 ∨ r = 2) ∧ M = 3 * j + r :=
    ⟨M / 3, M % 3, by omega, by omega⟩
  rcases hr with rfl | rfl | rfl
  · have a1 : (-(3 * j + 0) - 2) % 3 ≠ 2 := by omega
    have a2 : (-(3 * j + 0) - 2) / 3 = -j - 1 := by omega
    have a3 : (3 * j + 0) % 3 ≠ 2 := by omega
    have a4 : (3 * j + 0) / 3 = j := by omega
    have a5 : (-(3 * j + 0) - 2) * (-(3 * j + 0) - 2 + 2) = (3 * j + 0) * (3 * j + 0 + 2) := by
      ring
    simp only [τ, a1, a3, ↓reduceIte, a2, a4, a5]
    rw [Int.negOnePow_sub, Int.negOnePow_neg, Int.negOnePow_one]
    push_cast; ring
  · have a1 : (-(3 * j + 1) - 2) % 3 ≠ 2 := by omega
    have a2 : (-(3 * j + 1) - 2) / 3 = -j - 1 := by omega
    have a3 : (3 * j + 1) % 3 ≠ 2 := by omega
    have a4 : (3 * j + 1) / 3 = j := by omega
    have a5 : (-(3 * j + 1) - 2) * (-(3 * j + 1) - 2 + 2) = (3 * j + 1) * (3 * j + 1 + 2) := by
      ring
    simp only [τ, a1, a3, ↓reduceIte, a2, a4, a5]
    rw [Int.negOnePow_sub, Int.negOnePow_neg, Int.negOnePow_one]
    push_cast; ring
  · have a1 : (-(3 * j + 2) - 2) % 3 = 2 := by omega
    have a3 : (3 * j + 2) % 3 = 2 := by omega
    simp only [τ, a1, a3, ↓reduceIte, neg_zero]

/-- **Lemma P123 (ii)** (v148): `θ_N = CT[Θ(z)E(z)z^N] = τ(N) − τ(N − 2)` for every integer
`N`, and `θ_{−N} = θ_N`.

Scope: in `K[z, z⁻¹][[s]]` (`K` any field), `Q = s²`, `τ(N) = (−1)^{⌊N/3⌋}s^{N(N+2)/3}` for
`N ≢ 2 mod 3` and `0` otherwise (`τ`). From (i), the Jacobi triple product (twice) and Euler's
pentagonal number theorem of the library, as in the addendum; for `N ≡ 0 mod 3` the terms
cancel in pairs. The listed values `θ₀, …, θ₅` are not stated separately.

[formalises: v148 Lemma P123 (ii)] -/
theorem lemmaP123_ii (N : ℤ) : (θN N : K⟦X⟧) = τ N - τ (N - 2) ∧ θN (-N) = (θN N : K⟦X⟧) := by
  have key : ∀ N : ℤ, (θN N : K⟦X⟧) = τ N - τ (N - 2) := fun N ↦ by
    apply mul_left_cancel₀ (P4_ne_zero (K := K))
    have h : ι (P4 : K⟦X⟧) * (Θ * E * z N) =
        (((Q : ZR K) ^ 2; Q ^ 2)_∞ * (z 2; Q ^ 2)_∞ * (z (-2) * Q ^ 2; Q ^ 2)_∞) *
          ((Q; Q)_∞ * (-(X * z 1 : ZR K); Q)_∞ * (-(X * z (-1) : ZR K); Q)_∞) * z N -
        (((Q : ZR K) ^ 2; Q ^ 2)_∞ * (z 2; Q ^ 2)_∞ * (z (-2) * Q ^ 2; Q ^ 2)_∞) *
          ((Q; Q)_∞ * (-(X * z 1 : ZR K); Q)_∞ * (-(X * z (-1) : ZR K); Q)_∞) * z (N - 2) := by
      have hz : (z (N - 2) : ZR K) = z (-2) * z N := by rw [← z_add]; congr 1; ring
      rw [ι_P4, hz, show ((Q : ZR K) ^ 2; Q ^ 2)_∞ * (Θ * E * z N) =
        ((Q : ZR K) ^ 2; Q ^ 2)_∞ * (Θ * E) * z N by ring, ΘE_prod]
      ring
    rw [θN, ← CT_ι_mul, h, map_sub, CT_S1S2, CT_S1S2]
    ring
  refine ⟨key N, ?_⟩
  have h := τ_neg (K := K) (N - 2)
  rw [show -(N - 2) - 2 = -N by ring] at h
  rw [key, key, τ_neg, h]
  ring

end MockTheta.ZS
