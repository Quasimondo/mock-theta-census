module

public import MockTheta.V92T94
import Mathlib.Tactic

/-!
# v92 Theorem 94 (b): the solution of v85 on the lattice

Setting of `MockTheta/V85T86.lean`: `Q = X⁴` in `K⸨X⸩`, `Q^{1/4} = X` (`pp`), the lattice
points `ζ = εQ^{k/2} = ε·X^{2k}` (`ε = ±1`, `k ∈ ℤ`), and `1/(Q)ₙ = 0` for `n < 0` (`ve_ip`).
-/

open Finset PowerSeries Filter WithZero
open scoped QTheory LaurentSeries

@[expose] public section

namespace MockTheta.V92

open MockTheta.Theorem31 MockTheta.V85

variable {K : Type*} [Field K]

/-- `1/(Q)ₙ`, `0` for `n < 0`. -/
noncomputable def ve_ip (n : ℤ) : K⸨X⸩ := if 0 ≤ n then ((ve_Q; ve_Q)_(n.toNat))⁻¹ else 0

/-- The summand `ζ^{2(a−1)}·Q^{ab}/(Q)_{a+b−1}` on `ℤ²`. -/
noncomputable def ve_Z (ζ : K⸨X⸩) (a b : ℤ) : K⸨X⸩ :=
  ζ ^ (2 * (a - 1)) * ve_Q ^ (a * b) * ve_ip (a + b - 1)

/-- `θ_n(ζ) = ζⁿ Q^{−n(n+2)/4}`, `n ∈ ℤ`. -/
noncomputable def ve_θ (n : ℤ) (ζ : K⸨X⸩) : K⸨X⸩ := ζ ^ n * ((pp : K⸨X⸩) ^ (n * (n + 2)))⁻¹

lemma ve_Q_zpow (x : ℤ) : (ve_Q : K⸨X⸩) ^ x = (pp : K⸨X⸩) ^ (4 * x) := by
  rw [zpow_mul]; norm_cast

/-- `Hi(−ζ)θ_n(ζ) + Hi(ζ)θ_n(−ζ) = 2·Σ_{a∈ℤ} ζ^{2(a−1)}Q^{a(a−1−n)}/(Q)_{2a−2−n}`. -/
lemma ve_hasSum_window {ζ : K⸨X⸩} (hζ : ζ ≠ 0) (n : ℤ) :
    HasSum (fun a : ℤ ↦ 2 * ve_Z ζ a (a - 1 - n))
      (ve_HiE (-ζ) * ve_θ n ζ + ve_HiE ζ * ve_θ n (-ζ)) := by
  have hp := pp_ne_zero (K := K)
  have hG := ((ve_hasSum_Hi (K := K) (-ζ)).mul_right (ve_θ n ζ)).add
    ((ve_hasSum_Hi (K := K) ζ).mul_right (ve_θ n (-ζ)))
  obtain ⟨c, r, hr, hn⟩ : ∃ (c : ℤ) (r : ℕ), r ≤ 1 ∧ n = 2 * c + r := by
    obtain ⟨c, h | h⟩ := Int.even_or_odd' n
    · exact ⟨c, 0, by omega, by simp [h]⟩
    · exact ⟨c, 1, le_rfl, by simp [h]⟩
  have hθ : ve_θ n (-ζ) = (-1) ^ n * ve_θ n ζ := by
    simp only [ve_θ]; rw [neg_eq_neg_one_mul ζ, mul_zpow]; ring
  have hinj1 : Function.Injective fun j : ℕ ↦ 2 * j + r := fun a b h ↦ by simp at h; omega
  rw [← hinj1.hasSum_iff] at hG
  swap
  · intro m hm
    have hodd : (-1 : K⸨X⸩) ^ (m : ℤ) * (-1) ^ n = -1 := by
      rw [← zpow_add₀ (by norm_num), Odd.neg_one_zpow]
      by_contra h
      rw [Int.not_odd_iff_even] at h
      obtain ⟨d, hd⟩ := h
      exact hm ⟨(m - r) / 2, by simp only; omega⟩
    simp only [ve_Hi, coeff_mk, hθ, neg_pow ζ]
    rw [zpow_natCast] at hodd
    have hm2 : (-1 : K⸨X⸩) ^ m * (-1) ^ m = 1 := by rw [← pow_add, ← two_mul, pow_mul]; simp
    linear_combination (pp : K⸨X⸩) ^ (m ^ 2 + 2 * m) / (ve_Q; ve_Q)_m * ζ ^ m * ve_θ n ζ *
      (hm2 + hodd)
  have hinj2 : Function.Injective fun j : ℕ ↦ (j : ℤ) + (c + 1 + r) := fun a b h ↦ by
    simp at h; omega
  rw [← hinj2.hasSum_iff]
  · convert hG using 1
    funext j
    simp only [Function.comp_apply, ve_Hi, coeff_mk, hθ, ve_Z, ve_ip]
    have h0 : (0 : ℤ) ≤ ((j : ℤ) + (c + 1 + r)) + ((j : ℤ) + (c + 1 + r) - 1 - n) - 1 := by
      omega
    simp only [h0, ↓reduceIte]
    have e1 : (((j : ℤ) + (c + 1 + r)) + ((j : ℤ) + (c + 1 + r) - 1 - n) - 1).toNat =
        2 * j + r := by omega
    rw [e1, ve_Q_zpow]
    have hs : (-1 : K⸨X⸩) ^ (2 * j + r) * (-1) ^ n = 1 := by
      rw [← zpow_natCast, ← zpow_add₀ (by norm_num),
        Even.neg_one_zpow ⟨j + c + r, by push_cast; omega⟩]
    have hm2 : (-1 : K⸨X⸩) ^ (2 * j + r) * (-1) ^ (2 * j + r) = 1 := by
      rw [← pow_add, ← two_mul, pow_mul]; simp
    have hz : ζ ^ (2 * ((j : ℤ) + (c + 1 + r) - 1)) = ζ ^ (2 * j + r) * ζ ^ n := by
      rw [← zpow_natCast, ← zpow_add₀ hζ]; congr 1; push_cast; omega
    have hpp : (pp : K⸨X⸩) ^ (4 * (((j : ℤ) + (c + 1 + r)) * ((j : ℤ) + (c + 1 + r) - 1 - n))) =
        pp ^ ((2 * j + r) ^ 2 + 2 * (2 * j + r)) * ((pp : K⸨X⸩) ^ (n * (n + 2)))⁻¹ := by
      rw [← zpow_natCast, ← zpow_neg, ← zpow_add₀ hp]; congr 1; subst hn; push_cast; ring
    rw [hz, hpp]
    simp only [ve_θ, neg_pow ζ]
    linear_combination (-(pp : K⸨X⸩) ^ ((2 * j + r) ^ 2 + 2 * (2 * j + r)) /
      (ve_Q; ve_Q)_(2 * j + r) * ζ ^ (2 * j + r) * (ζ ^ n * ((pp : K⸨X⸩) ^ (n * (n + 2)))⁻¹)) *
      (hm2 + hs)
  · intro a ha
    have : ¬ (0 ≤ a + (a - 1 - n) - 1) := fun h ↦
      ha ⟨(a - (c + 1 + r)).toNat, by simp only; omega⟩
    simp only [ve_Z, ve_ip, this, ↓reduceIte, mul_zero]

/-- `Σ_{b≥a} ζ^{2(a−1)}Q^{ab}/(Q)_{a+b−1}` for `a = N + 1`. -/
noncomputable def ve_T (ζ : K⸨X⸩) (N : ℕ) : K⸨X⸩ :=
  ∑' b : ℤ, if (N : ℤ) + 1 ≤ b then ve_Z ζ (N + 1) b else 0

/-- `Hi(−ζ)Tt(ζ) + Hi(ζ)Tt(−ζ) = −2(Q)∞·Σ_{a≥1} Σ_{b≥a} ζ^{2(a−1)}Q^{ab}/(Q)_{a+b−1}`
(Theorem 94 (a) at `ζ ∈ K⸨X⸩`). -/
lemma ve_hasSum_C (ζ : K⸨X⸩) : HasSum (fun N : ℕ ↦ -(2 * ve_E * ve_T ζ N))
    (ve_HiE (-ζ) * ve_TtE ζ + ve_HiE ζ * ve_TtE (-ζ)) := by
  have e1 := (hasSum_coeff_rescale_mul_pow_iff (f := (ve_Hi : K⸨X⸩⟦X⟧)) (a := ζ)
    (b := -1)).mpr (by rw [neg_one_mul]; exact ve_hasSum_Hi (K := K) (-ζ))
  have e4 := (hasSum_coeff_rescale_mul_pow_iff (f := (ve_Tt : K⸨X⸩⟦X⟧)) (a := ζ)
    (b := -1)).mpr (by rw [neg_one_mul]; exact ve_hasSum_Tt (K := K) (-ζ))
  have h := hasSum_coeff_mul_pow_add (hasSum_coeff_mul_pow_mul e1 (ve_hasSum_Tt ζ))
    (hasSum_coeff_mul_pow_mul (ve_hasSum_Hi ζ) e4)
  have hC2 : (rescale (-1) ve_Hi * ve_Tt + ve_Hi * rescale (-1) ve_Tt : K⸨X⸩⟦X⟧) =
      C 2 * ve_Cd := theorem94_a
  rw [hC2] at h
  have hinj : Function.Injective fun k : ℕ ↦ 2 * k := fun a b h ↦ by simpa using h
  rw [← hinj.hasSum_iff] at h
  · convert h using 1
    funext N
    simp only [Function.comp_apply, coeff_C_mul, ve_Cd, coeff_mk, even_two_mul, ↓reduceIte,
      Nat.mul_div_cancel_left _ two_pos, ve_T]
    have hinjb : Function.Injective fun i : ℕ ↦ (N : ℤ) + 1 + i := fun a b h ↦ by
      simp at h; omega
    rw [← hinjb.tsum_eq]
    · have key : ∀ i : ℕ, (if (N : ℤ) + 1 ≤ (N : ℤ) + 1 + i then
          ve_Z ζ ((N : ℤ) + 1) ((N : ℤ) + 1 + i) else 0) =
          ζ ^ (2 * N) * (ve_Q ^ ((N + 1) * (N + 1 + i)) / (ve_Q; ve_Q)_(2 * N + 1 + i)) := by
        intro i
        have h0 : (0 : ℤ) ≤ (N : ℤ) + 1 + ((N : ℤ) + 1 + i) - 1 := by omega
        have e : ((N : ℤ) + 1 + ((N : ℤ) + 1 + i) - 1).toNat = 2 * N + 1 + i := by omega
        simp only [show (N : ℤ) + 1 ≤ (N : ℤ) + 1 + i by omega, ↓reduceIte, ve_Z, ve_ip, h0, e]
        rw [show (2 * ((N : ℤ) + 1 - 1)) = ((2 * N : ℕ) : ℤ) by push_cast; ring, zpow_natCast,
          show ((N : ℤ) + 1) * ((N : ℤ) + 1 + i) = (((N + 1) * (N + 1 + i) : ℕ) : ℤ) by
            push_cast; ring, zpow_natCast]
        ring
      simp only [key, tsum_mul_left]
      ring
    · intro b hb
      by_contra h
      simp only [Function.mem_support, ne_eq, ite_eq_right_iff, Classical.not_imp] at hb
      exact h ⟨(b - (N + 1)).toNat, by simp only; omega⟩
  · intro n hn
    have : ¬ Even n := fun ⟨k, hk⟩ ↦ hn ⟨k, by simp only; omega⟩
    simp [ve_Cd, this]

lemma ve_two_ne (hK : (2 : K) ≠ 0) : (2 : K⸨X⸩) ≠ 0 := by
  intro h; apply hK; apply HahnSeries.C_injective (Γ := ℤ); rw [map_ofNat, map_zero]; exact h

/-- `Ĝ(ζ)` when `Θr(±ζ) = Σ_{n∈S} w_n θ_n(±ζ)`. -/
lemma ve_Ghat_gen (hK : (2 : K) ≠ 0) (Θr : K⸨X⸩ → K⸨X⸩) {ζ : K⸨X⸩} (hζ : ζ ≠ 0)
    {ι : Type*} (S : Finset ι) (ν : ι → ℤ) (w : K⸨X⸩)
    (h1 : Θr ζ = ∑ n ∈ S, w * ve_θ (ν n) ζ) (h2 : Θr (-ζ) = ∑ n ∈ S, w * ve_θ (ν n) (-ζ)) :
    ve_Ghat Θr ζ = ve_E * ∑' N : ℕ, ve_T ζ N +
      ve_E * ∑ n ∈ S, w * ∑' a : ℤ, ve_Z ζ a (a - 1 - ν n) := by
  have h2' := ve_two_ne hK
  have hW : ∀ n, ∑' a : ℤ, ve_Z ζ a (a - 1 - n) =
      (ve_HiE (-ζ) * ve_θ n ζ + ve_HiE ζ * ve_θ n (-ζ)) / 2 := by
    intro n
    rw [← (ve_hasSum_window hζ n).tsum_eq, tsum_mul_left]
    field_simp
  have hC := (ve_hasSum_C ζ).tsum_eq
  rw [tsum_neg, tsum_mul_left] at hC
  have hs : ∑ n ∈ S, w * ((ve_HiE (-ζ) * ve_θ (ν n) ζ + ve_HiE ζ * ve_θ (ν n) (-ζ)) / 2) =
      (ve_HiE (-ζ) * ∑ n ∈ S, w * ve_θ (ν n) ζ +
        ve_HiE ζ * ∑ n ∈ S, w * ve_θ (ν n) (-ζ)) / 2 := by
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib, Finset.sum_div]
    refine Finset.sum_congr rfl fun n _ ↦ ?_
    ring
  simp only [hW, hs, ve_Ghat, ve_That, h1, h2]
  field_simp
  linear_combination hC

/-! ### The values of `Θr` on the lattice -/

lemma ve_θ_zero (ζ : K⸨X⸩) : ve_θ 0 ζ = 1 := by simp [ve_θ]

/-- `θ_{n+1}(ζ) = c·θ_n(ζ′)`, `c = ζQ^{−3/4}`, `ζ′ = ζQ^{−1/2}`. -/
lemma ve_θ_succ {ζ : K⸨X⸩} (hζ : ζ ≠ 0) (n : ℤ) :
    ve_θ (n + 1) ζ = ve_a3 * ζ * ve_θ n (ve_b * ζ) := by
  have hp := pp_ne_zero (K := K)
  have ha : (ve_a3 : K⸨X⸩) = pp ^ (-3 : ℤ) := by simp [ve_a3, zpow_neg]
  have hb : (ve_b : K⸨X⸩) = pp ^ (-2 : ℤ) := by simp [ve_b, zpow_neg]
  have key : (pp : K⸨X⸩) ^ (-((n + 1) * (n + 1 + 2))) =
      pp ^ (-3 : ℤ) * pp ^ (-2 * n) * ((pp : K⸨X⸩) ^ (n * (n + 2)))⁻¹ := by
    rw [← zpow_neg, ← zpow_add₀ hp, ← zpow_add₀ hp]; congr 1; ring
  simp only [ve_θ, ha, hb, mul_zpow, ← zpow_mul]
  rw [zpow_add_one₀ hζ, ← zpow_neg, key, zpow_neg]
  ring

/-- The lattice point `εQ^{k/2}`. -/
noncomputable def ve_lp (ε : K⸨X⸩) (k : ℤ) : K⸨X⸩ := ε * (pp : K⸨X⸩) ^ (2 * k)

lemma ve_lp_ne {ε : K⸨X⸩} (hε : ε ^ 2 = 1) (k : ℤ) : ve_lp ε k ≠ 0 := by
  have : ε ≠ 0 := by rintro rfl; simp at hε
  exact mul_ne_zero this (zpow_ne_zero _ pp_ne_zero)

lemma ve_b_lp (ε : K⸨X⸩) (k : ℤ) : ve_b * ve_lp ε k = ve_lp ε (k - 1) := by
  have hp := pp_ne_zero (K := K)
  simp only [ve_b, ve_lp, inv_pow]
  rw [show 2 * (k - 1) = 2 * k + -((2 : ℕ) : ℤ) by push_cast; ring, zpow_add₀ hp, zpow_neg,
    zpow_natCast]
  ring

/-- `θ_n(εQ^{k/2})` is symmetric under `n ↦ 2k − 2 − n`. -/
lemma ve_θ_symm {ε : K⸨X⸩} (hε : ε ^ 2 = 1) (k n : ℤ) :
    ve_θ n (ve_lp ε k) = ve_θ (2 * k - 2 - n) (ve_lp ε k) := by
  have hp := pp_ne_zero (K := K)
  have he : ε ≠ 0 := by rintro rfl; simp at hε
  have hε' : ε ^ (2 : ℤ) = 1 := by rw [zpow_ofNat]; exact hε
  simp only [ve_θ, ve_lp, mul_zpow, ← zpow_mul, ← zpow_neg, mul_assoc, ← zpow_add₀ hp]
  rw [show 2 * k - 2 - n = n + 2 * (k - 1 - n) by ring, zpow_add₀ he, zpow_mul, hε', one_zpow,
    mul_one]
  congr 2
  ring

/-- `Θr(εQ^{k/2}) = ½Σ_{n=0}^{2k−2} θ_n` for `k ≥ 1`. -/
lemma ve_Θ_pos {Θr : K⸨X⸩ → K⸨X⸩} {ε : K⸨X⸩} (h2 : (2 : K⸨X⸩) ≠ 0) (hε : ε ^ 2 = 1)
    (hbase : Θr (ve_lp ε 0) = -((2 : K⸨X⸩)⁻¹ * ve_θ (-1) (ve_lp ε 0)))
    (hrel : ∀ k : ℤ, Θr (ve_lp ε k) - ve_a3 * ve_lp ε k * Θr (ve_lp ε (k - 1)) = 1) (j : ℕ) :
    Θr (ve_lp ε (j + 1)) =
      ∑ n ∈ range (2 * j + 1), (2 : K⸨X⸩)⁻¹ * ve_θ (n : ℤ) (ve_lp ε (j + 1)) := by
  have hsucc : ∀ (k n : ℤ), ve_a3 * ve_lp ε k * ve_θ n (ve_lp ε (k - 1)) =
      ve_θ (n + 1) (ve_lp ε k) := fun k n ↦ by
    rw [ve_θ_succ (ve_lp_ne hε k), ve_b_lp]
  induction j with
  | zero =>
    have h := hrel 1
    rw [show (1 : ℤ) - 1 = 0 by norm_num, hbase, mul_neg, ← mul_assoc, mul_comm _ (2⁻¹ : K⸨X⸩),
      mul_assoc, mul_assoc, ← mul_assoc ve_a3, show (0 : ℤ) = 1 - 1 by norm_num, hsucc] at h
    norm_num [ve_θ_zero] at h ⊢
    linear_combination h - inv_mul_cancel₀ h2
  | succ j ih =>
    have h := hrel ((j : ℤ) + 1 + 1)
    rw [show (j : ℤ) + 1 + 1 - 1 = j + 1 by ring, ih, Finset.mul_sum] at h
    have hs : ∑ n ∈ range (2 * j + 1), ve_a3 * ve_lp ε ((j : ℤ) + 1 + 1) *
        ((2 : K⸨X⸩)⁻¹ * ve_θ (n : ℤ) (ve_lp ε ((j : ℤ) + 1))) =
        ∑ n ∈ range (2 * j + 1), (2 : K⸨X⸩)⁻¹ * ve_θ ((n : ℤ) + 1) (ve_lp ε ((j : ℤ) + 1 + 1)) :=
      Finset.sum_congr rfl fun n _ ↦ by
        rw [← hsucc, show (j : ℤ) + 1 + 1 - 1 = j + 1 by ring]; ring
    rw [hs] at h
    have hlast : ve_θ (2 * (j : ℤ) + 2) (ve_lp ε ((j : ℤ) + 1 + 1)) = 1 := by
      rw [ve_θ_symm hε, show 2 * ((j : ℤ) + 1 + 1) - 2 - (2 * (j : ℤ) + 2) = 0 by ring,
        ve_θ_zero]
    rw [show 2 * (j + 1) + 1 = 2 * j + 1 + 1 + 1 by ring, Finset.sum_range_succ,
      Finset.sum_range_succ', show 2 * j + 1 + 1 = 2 * j + 2 by ring]
    push_cast at h ⊢
    rw [hlast, ve_θ_zero]
    linear_combination h - inv_mul_cancel₀ h2

/-- `Θr(εQ^{k/2}) = −½Σ_{n=2k−1}^{−1} θ_n` for `k ≤ 0` (here `k = −j`, `n = −1 − i`). -/
lemma ve_Θ_neg {Θr : K⸨X⸩ → K⸨X⸩} {ε : K⸨X⸩} (h2 : (2 : K⸨X⸩) ≠ 0) (hε : ε ^ 2 = 1)
    (hbase : Θr (ve_lp ε 0) = -((2 : K⸨X⸩)⁻¹ * ve_θ (-1) (ve_lp ε 0)))
    (hrel : ∀ k : ℤ, Θr (ve_lp ε k) - ve_a3 * ve_lp ε k * Θr (ve_lp ε (k - 1)) = 1) (j : ℕ) :
    Θr (ve_lp ε (-j)) =
      ∑ i ∈ range (2 * j + 1), -(2 : K⸨X⸩)⁻¹ * ve_θ (-1 - i) (ve_lp ε (-j)) := by
  have hsucc : ∀ (k n : ℤ), ve_a3 * ve_lp ε k * ve_θ n (ve_lp ε (k - 1)) =
      ve_θ (n + 1) (ve_lp ε k) := fun k n ↦ by
    rw [ve_θ_succ (ve_lp_ne hε k), ve_b_lp]
  induction j with
  | zero => simp [hbase]
  | succ j ih =>
    have hc : ve_a3 * ve_lp ε (-(j : ℤ)) ≠ 0 :=
      mul_ne_zero (pow_ne_zero _ (inv_ne_zero pp_ne_zero)) (ve_lp_ne hε _)
    have h := hrel (-(j : ℤ))
    rw [ih] at h
    have hs : ∑ i ∈ range (2 * j + 1), -(2 : K⸨X⸩)⁻¹ * ve_θ (-1 - i) (ve_lp ε (-j)) =
        ∑ i ∈ range (2 * j + 1), ve_a3 * ve_lp ε (-(j : ℤ)) *
          (-(2 : K⸨X⸩)⁻¹ * ve_θ (-1 - ((i : ℤ) + 1)) (ve_lp ε (-(j : ℤ) - 1))) :=
      Finset.sum_congr rfl fun i _ ↦ by
        rw [mul_left_comm, hsucc, show -1 - ((i : ℤ) + 1) + 1 = -1 - i by ring]
    have h0 : ve_a3 * ve_lp ε (-(j : ℤ)) * ve_θ (-1) (ve_lp ε (-(j : ℤ) - 1)) = 1 := by
      rw [hsucc, show (-1 : ℤ) + 1 = 0 by norm_num, ve_θ_zero]
    have hlast : ve_θ (-1 - (2 * (j : ℤ) + 2)) (ve_lp ε (-(j : ℤ) - 1)) =
        ve_θ (-1) (ve_lp ε (-(j : ℤ) - 1)) := by
      rw [ve_θ_symm hε]; congr 1; ring
    rw [hs, ← Finset.mul_sum] at h
    apply mul_left_cancel₀ hc
    rw [show 2 * (j + 1) + 1 = 2 * j + 1 + 1 + 1 by ring, Finset.sum_range_succ,
      Finset.sum_range_succ', show 2 * j + 1 + 1 = 2 * j + 2 by ring]
    push_cast
    rw [show -((j : ℤ) + 1) = -(j : ℤ) - 1 by ring, hlast]
    linear_combination -h + h0 + ve_a3 * ve_lp ε (-(j : ℤ)) *
      ve_θ (-1) (ve_lp ε (-(j : ℤ) - 1)) * inv_mul_cancel₀ h2

/-! ### The double sums on the lattice -/

/-- The summand `Q^{k(a−1)+ab}/(Q)_{a+b−1}` of (b). -/
noncomputable def ve_Zk (k a b : ℤ) : K⸨X⸩ := ve_Q ^ (k * (a - 1) + a * b) * ve_ip (a + b - 1)

lemma ve_Z_lp {ε : K⸨X⸩} (hε : ε ^ 2 = 1) (k a b : ℤ) :
    ve_Z (ve_lp ε k) a b = ve_Zk k a b := by
  have hp := pp_ne_zero (K := K)
  have hε' : ε ^ (2 : ℤ) = 1 := by rw [zpow_ofNat]; exact hε
  simp only [ve_Z, ve_Zk, ve_lp, mul_zpow, ← zpow_mul]
  rw [zpow_mul, hε', one_zpow, one_mul, ve_Q_zpow, ve_Q_zpow, ← zpow_add₀ hp]
  congr 2; ring

lemma ve_v_zpow (x : ℤ) : Valued.v ((pp : K⸨X⸩) ^ x) = exp (-x) := by
  rw [map_zpow₀, v_pp, ← exp_zsmul]; simp

lemma ve_v_Zk (k a b : ℤ) :
    Valued.v (ve_Zk (K := K) k a b) ≤ exp (-(4 * (k * (a - 1) + a * b))) := by
  rw [ve_Zk, map_mul, ve_Q_zpow, ve_v_zpow]
  refine mul_le_of_le_one_right' ?_
  simp only [ve_ip]
  split_ifs
  · rw [map_inv₀, v_qPoch, inv_one]
  · simp

lemma ve_summable_row (k : ℤ) (N : ℕ) (c : ℤ) :
    Summable (fun i : ℕ ↦ ve_Zk (K := K) k ((N : ℤ) + 1) (c + i)) := by
  refine LaurentSeries.summable_of_valuation_le (-(4 * (k * N + (N + 1) * c))) fun i ↦
    (ve_v_Zk _ _ _).trans (exp_le_exp.mpr ?_)
  have : (0 : ℤ) ≤ N * i := by positivity
  nlinarith

lemma ve_tsum_ge (k : ℤ) (N : ℕ) (c : ℤ) :
    (∑' b : ℤ, if c ≤ b then ve_Zk (K := K) k ((N : ℤ) + 1) b else 0) =
      ∑' i : ℕ, ve_Zk k ((N : ℤ) + 1) (c + i) := by
  have hinj : Function.Injective fun i : ℕ ↦ c + i := fun a b h ↦ by simpa using h
  rw [← hinj.tsum_eq]
  · exact tsum_congr fun i ↦ by simp
  · intro b hb
    simp only [Function.mem_support, ne_eq, ite_eq_right_iff, Classical.not_imp] at hb
    exact ⟨(b - c).toNat, by simp only; omega⟩

/-- The window sums over `a ∈ ℤ` start at `a = 1` when `m ≥ −1`. -/
lemma ve_window_nat (hK : (2 : K) ≠ 0) {ζ : K⸨X⸩} (hζ : ζ ≠ 0) {m : ℤ} (hm : -1 ≤ m) :
    HasSum (fun N : ℕ ↦ ve_Z ζ ((N : ℤ) + 1) (N - m)) (∑' a : ℤ, ve_Z ζ a (a - 1 - m)) := by
  have h2 := ve_two_ne hK
  have hs : Summable (fun a : ℤ ↦ ve_Z ζ a (a - 1 - m)) := by
    have := ((ve_hasSum_window hζ m).mul_left (2⁻¹ : K⸨X⸩)).summable
    simpa [← mul_assoc, inv_mul_cancel₀ h2] using this
  have hinj : Function.Injective fun N : ℕ ↦ (N : ℤ) + 1 := fun a b h ↦ by simpa using h
  have hz : ∀ a ∉ Set.range (fun N : ℕ ↦ (N : ℤ) + 1), ve_Z ζ a (a - 1 - m) = 0 := by
    intro a ha
    have : ¬ (0 ≤ a + (a - 1 - m) - 1) := fun h ↦ ha ⟨(a - 1).toNat, by simp only; omega⟩
    simp only [ve_Z, ve_ip, this, ↓reduceIte, mul_zero]
  convert (hinj.hasSum_iff hz).mpr hs.hasSum using 2 with N
  simp only [Function.comp_apply]; congr 1; ring

/-- The hypotheses on `Θr` at one sign `ε`. -/
lemma ve_setup {Θr : K⸨X⸩ → K⸨X⸩} (h1 : Θr 1 = -(pp / 2)) (hm1 : Θr (-1) = pp / 2)
    (hΘ : ∀ j : ℤ, ∀ ε ∈ ({1, -1} : Set K⸨X⸩), Θr (ε * pp ^ (2 * j)) -
      ve_a3 * (ε * pp ^ (2 * j)) * Θr (ve_b * (ε * pp ^ (2 * j))) = 1)
    {ε : K⸨X⸩} (hε : ε ∈ ({1, -1} : Set K⸨X⸩)) :
    ε ^ 2 = 1 ∧ Θr (ve_lp ε 0) = -((2 : K⸨X⸩)⁻¹ * ve_θ (-1) (ve_lp ε 0)) ∧
      ∀ k : ℤ, Θr (ve_lp ε k) - ve_a3 * ve_lp ε k * Θr (ve_lp ε (k - 1)) = 1 := by
  refine ⟨?_, ?_, fun k ↦ ?_⟩
  · rcases hε with rfl | rfl <;> simp
  · rcases hε with rfl | rfl <;> simp [ve_lp, ve_θ, h1, hm1] <;> ring
  · rw [← ve_b_lp]; exact hΘ k ε hε

lemma ve_summable_T (hK : (2 : K) ≠ 0) (ζ : K⸨X⸩) : Summable (ve_T ζ) := by
  have h2 := ve_two_ne hK
  have hE : (ve_E : K⸨X⸩) ≠ 0 := by
    simpa using (isUnit_qPochhammerInf (ve_tn (K := K)) ve_tn).ne_zero
  have := (ve_hasSum_C ζ).summable.mul_left (-(2 * ve_E : K⸨X⸩)⁻¹)
  convert this using 2 with N
  field_simp

lemma ve_T_lp {ε : K⸨X⸩} (hε : ε ^ 2 = 1) (k : ℤ) (N : ℕ) :
    ve_T (ve_lp ε k) N = ∑' i : ℕ, ve_Zk (K := K) k ((N : ℤ) + 1) ((N : ℤ) + 1 + i) := by
  simp only [ve_T, ve_Z_lp hε]
  exact ve_tsum_ge k N _

/-- (b) at `k = 0` in the form of `Θr`: `Ĝ(ε) = E·Σ'T − ½E·Σ_{a≥1} Q^{a²}/(Q)_{2a−1}`. -/
lemma ve_Ghat_zero (hK : (2 : K) ≠ 0) {Θr : K⸨X⸩ → K⸨X⸩} {ε : K⸨X⸩} (hε : ε ^ 2 = 1)
    (hA : Θr (ve_lp ε 0) = -((2 : K⸨X⸩)⁻¹ * ve_θ (-1) (ve_lp ε 0)))
    (hB : Θr (ve_lp (-ε) 0) = -((2 : K⸨X⸩)⁻¹ * ve_θ (-1) (ve_lp (-ε) 0))) :
    ve_Ghat Θr (ve_lp ε 0) = ve_E * ∑' N : ℕ, ve_T (ve_lp ε 0) N +
      ve_E * (-(2 : K⸨X⸩)⁻¹ * ∑' N : ℕ, ve_Zk 0 ((N : ℤ) + 1) ((N : ℤ) + 1)) := by
  have hζ := ve_lp_ne hε 0
  have hneg : -ve_lp ε 0 = ve_lp (-ε) 0 := by simp [ve_lp]
  have hG := ve_Ghat_gen hK Θr hζ (range 1) (fun _ ↦ (-1 : ℤ)) (-(2 : K⸨X⸩)⁻¹)
    (by simp [hA]) (by rw [hneg, hB]; simp)
  rw [hG, ← (ve_window_nat hK hζ (m := -1) le_rfl).tsum_eq]
  simp only [range_one, sum_singleton, ve_Z_lp hε]
  congr 4 with N

/-- (b) for `k = j + 1 ≥ 1` in the form of `Θr`. -/
lemma ve_Ghat_pos (hK : (2 : K) ≠ 0) {Θr : K⸨X⸩ → K⸨X⸩} {ε : K⸨X⸩} (hε : ε ^ 2 = 1) (j : ℕ)
    (hA : Θr (ve_lp ε (j + 1)) =
      ∑ n ∈ range (2 * j + 1), (2 : K⸨X⸩)⁻¹ * ve_θ (n : ℤ) (ve_lp ε (j + 1)))
    (hB : Θr (ve_lp (-ε) (j + 1)) =
      ∑ n ∈ range (2 * j + 1), (2 : K⸨X⸩)⁻¹ * ve_θ (n : ℤ) (ve_lp (-ε) (j + 1))) :
    ve_Ghat Θr (ve_lp ε (j + 1)) = ve_E * ∑' N : ℕ, ve_T (ve_lp ε (j + 1)) N +
      ve_E * ((2 : K⸨X⸩)⁻¹ * ∑' N : ℕ, ∑ n ∈ range (2 * j + 1),
        ve_Zk ((j : ℤ) + 1) ((N : ℤ) + 1) ((N : ℤ) - n)) := by
  have hζ := ve_lp_ne hε ((j : ℤ) + 1)
  have hneg : -ve_lp ε ((j : ℤ) + 1) = ve_lp (-ε) ((j : ℤ) + 1) := by simp [ve_lp]
  have hG := ve_Ghat_gen hK Θr hζ (range (2 * j + 1)) (fun n : ℕ ↦ (n : ℤ)) (2 : K⸨X⸩)⁻¹
    hA (by rw [hneg, hB])
  have hsum := hasSum_sum (s := range (2 * j + 1)) fun n _ ↦
    ve_window_nat hK hζ (m := (n : ℤ)) (by omega)
  rw [hG, ← Finset.mul_sum, ← hsum.tsum_eq]
  simp only [ve_Z_lp hε]

/-- **Theorem 94 (b)** (v92), `k ≥ 0`: for the rule `Θr(±1) = ∓½Q^{1/4}` and
`Θr(ζ) − ζQ^{−3/4}·Θr(ζQ^{−1/2}) = 1` on the lattice `ζ = ±Q^{j/2}`, `j ∈ ℤ`,

`Ĝ(−Qᵏ) = ½(Q)∞·Σ_{a≥1} [Σ_{b≥a} + Σ_{b≥a+1−2k}] Q^{k(a−1)+ab}/(Q)_{a+b−1}`, `1/(Q)ₙ = 0` for
`n < 0`.

Scope: in `K⸨X⸩`, `Q = X⁴`, `Q^{1/4} = X` (`pp`), `2 ≠ 0` in `K`; `Ĝ` is `ve_Ghat` of
`MockTheta/V85T86.lean` (Theorem 86 (c)) at `ζ = ±Q^{k/2}` (`z = −ζ² = −Qᵏ`); `a ≥ 1` is written
`a + 1` with `a : ℕ`, `b` runs over `ℤ`; the sums are `X`-adic.

[formalises: v92 Theorem 94 (b, k ≥ 0)] -/
theorem theorem94_b_nonneg (hK : (2 : K) ≠ 0) (Θr : K⸨X⸩ → K⸨X⸩) (h1 : Θr 1 = -(pp / 2))
    (hm1 : Θr (-1) = pp / 2)
    (hΘ : ∀ j : ℤ, ∀ ε ∈ ({1, -1} : Set K⸨X⸩), Θr (ε * pp ^ (2 * j)) -
      ve_a3 * (ε * pp ^ (2 * j)) * Θr (ve_b * (ε * pp ^ (2 * j))) = 1)
    {ε : K⸨X⸩} (hε : ε ∈ ({1, -1} : Set K⸨X⸩)) (k : ℕ) :
    ve_Ghat Θr (ε * pp ^ (2 * (k : ℤ))) = ve_E / 2 * ∑' a : ℕ,
      ((∑' b : ℤ, if (a : ℤ) + 1 ≤ b then ve_Zk k ((a : ℤ) + 1) b else 0) +
        ∑' b : ℤ, if (a : ℤ) + 1 + 1 - 2 * k ≤ b then ve_Zk k ((a : ℤ) + 1) b else 0) := by
  have h2 := ve_two_ne hK
  obtain ⟨hε2, hb, hr⟩ := ve_setup h1 hm1 hΘ hε
  have hε' : -ε ∈ ({1, -1} : Set K⸨X⸩) := by rcases hε with rfl | rfl <;> simp
  obtain ⟨hε2', hb', hr'⟩ := ve_setup h1 hm1 hΘ hε'
  change ve_Ghat Θr (ve_lp ε k) = _
  have ht : Summable fun N : ℕ ↦ ∑' i : ℕ, ve_Zk (K := K) k ((N : ℤ) + 1) ((N : ℤ) + 1 + i) :=
    (ve_summable_T hK (ve_lp ε k)).congr fun N ↦ ve_T_lp hε2 k N
  have hT : ∑' N : ℕ, ve_T (ve_lp ε k) N =
      ∑' N : ℕ, ∑' i : ℕ, ve_Zk (K := K) k ((N : ℤ) + 1) ((N : ℤ) + 1 + i) :=
    tsum_congr fun N ↦ ve_T_lp hε2 k N
  simp only [ve_tsum_ge]
  rcases k with _ | j
  · simp only [Nat.cast_zero] at ht hT ⊢
    rw [ve_Ghat_zero hK hε2 hb (by simpa using hb'), hT]
    have hd := (ve_window_nat hK (ve_lp_ne hε2 0) (m := -1) le_rfl).summable
    simp only [ve_Z_lp hε2, sub_neg_eq_add] at hd
    have e : ∀ N : ℕ, ∑' i : ℕ, ve_Zk (K := K) 0 ((N : ℤ) + 1) ((N : ℤ) + 1 + 1 - 2 * 0 + i) =
        ∑' i : ℕ, ve_Zk 0 ((N : ℤ) + 1) ((N : ℤ) + 1 + i) -
          ve_Zk 0 ((N : ℤ) + 1) ((N : ℤ) + 1) := by
      intro N
      have hh := ((hasSum_nat_add_iff' 1).mpr (ve_summable_row (K := K) 0 N ((N : ℤ) + 1)).hasSum)
      have hi : ∀ i : ℕ, (N : ℤ) + 1 + 1 - 2 * 0 + i = (N : ℤ) + 1 + ((i + 1 : ℕ) : ℤ) :=
        fun i ↦ by push_cast; ring
      simp only [hi, hh.tsum_eq, range_one, sum_singleton, Nat.cast_zero, add_zero]
    simp only [e]
    rw [show (fun N : ℕ ↦ ∑' i : ℕ, ve_Zk (K := K) 0 ((N : ℤ) + 1) ((N : ℤ) + 1 + i) +
        (∑' i : ℕ, ve_Zk 0 ((N : ℤ) + 1) ((N : ℤ) + 1 + i) -
          ve_Zk 0 ((N : ℤ) + 1) ((N : ℤ) + 1))) = fun N : ℕ ↦
        2 * ∑' i : ℕ, ve_Zk (K := K) 0 ((N : ℤ) + 1) ((N : ℤ) + 1 + i) -
          ve_Zk 0 ((N : ℤ) + 1) ((N : ℤ) + 1) by funext N; ring]
    rw [(ht.mul_left 2).tsum_sub hd, tsum_mul_left]
    field_simp
    ring
  · push_cast at ht hT ⊢
    rw [ve_Ghat_pos hK hε2 j (ve_Θ_pos h2 hε2 hb hr j) (ve_Θ_pos h2 hε2' hb' hr' j), hT]
    have hD : Summable fun N : ℕ ↦ ∑ n ∈ range (2 * j + 1),
        ve_Zk (K := K) ((j : ℤ) + 1) ((N : ℤ) + 1) ((N : ℤ) - n) := by
      have := (hasSum_sum (s := range (2 * j + 1)) fun n _ ↦
        ve_window_nat hK (ve_lp_ne hε2 ((j : ℤ) + 1)) (m := (n : ℤ)) (by omega)).summable
      simpa only [ve_Z_lp hε2] using this
    have e : ∀ N : ℕ, ∑' i : ℕ, ve_Zk (K := K) ((j : ℤ) + 1) ((N : ℤ) + 1)
        ((N : ℤ) + 1 + 1 - 2 * ((j : ℤ) + 1) + i) =
        ∑' i : ℕ, ve_Zk ((j : ℤ) + 1) ((N : ℤ) + 1) ((N : ℤ) + 1 + i) +
          ∑ n ∈ range (2 * j + 1), ve_Zk ((j : ℤ) + 1) ((N : ℤ) + 1) ((N : ℤ) - n) := by
      intro N
      have hh := ((hasSum_nat_add_iff' (2 * j + 1)).mpr
        (ve_summable_row (K := K) ((j : ℤ) + 1) N
          ((N : ℤ) + 1 + 1 - 2 * ((j : ℤ) + 1))).hasSum).tsum_eq
      have hi : ∀ i : ℕ, (N : ℤ) + 1 + 1 - 2 * ((j : ℤ) + 1) + ((i + (2 * j + 1) : ℕ) : ℤ) =
          (N : ℤ) + 1 + i := fun i ↦ by push_cast; ring
      simp only [hi] at hh
      rw [hh, ← Finset.sum_range_reflect]
      have hr2 : ∑ n ∈ range (2 * j + 1), ve_Zk (K := K) ((j : ℤ) + 1) ((N : ℤ) + 1)
          ((N : ℤ) + 1 + 1 - 2 * ((j : ℤ) + 1) + ((2 * j + 1 - 1 - n : ℕ) : ℤ)) =
          ∑ n ∈ range (2 * j + 1), ve_Zk ((j : ℤ) + 1) ((N : ℤ) + 1) ((N : ℤ) - n) :=
        Finset.sum_congr rfl fun n hn ↦ by
          rw [mem_range] at hn
          congr 1; omega
      rw [hr2]; ring
    simp only [e]
    rw [show (fun N : ℕ ↦ ∑' i : ℕ, ve_Zk (K := K) ((j : ℤ) + 1) ((N : ℤ) + 1) ((N : ℤ) + 1 + i) +
        (∑' i : ℕ, ve_Zk ((j : ℤ) + 1) ((N : ℤ) + 1) ((N : ℤ) + 1 + i) +
          ∑ n ∈ range (2 * j + 1), ve_Zk ((j : ℤ) + 1) ((N : ℤ) + 1) ((N : ℤ) - n))) =
        fun N : ℕ ↦ 2 * ∑' i : ℕ, ve_Zk (K := K) ((j : ℤ) + 1) ((N : ℤ) + 1) ((N : ℤ) + 1 + i) +
          ∑ n ∈ range (2 * j + 1), ve_Zk ((j : ℤ) + 1) ((N : ℤ) + 1) ((N : ℤ) - n) by
        funext N; ring]
    rw [(ht.mul_left 2).tsum_add hD, tsum_mul_left]
    field_simp

lemma ve_summable_window (hK : (2 : K) ≠ 0) {ζ : K⸨X⸩} (hζ : ζ ≠ 0) (m : ℤ) :
    Summable (fun a : ℤ ↦ ve_Z ζ a (a - 1 - m)) := by
  have h2 := ve_two_ne hK
  have := ((ve_hasSum_window hζ m).mul_left (2⁻¹ : K⸨X⸩)).summable
  simpa [← mul_assoc, inv_mul_cancel₀ h2] using this

/-- **Theorem 94 (b)** (v92), `k < 0` (here `k = −(j+1)`): with the rule and the relation of
`theorem94_b_nonneg`,

`Ĝ(−Qᵏ) = (Q)∞·Σ_{a≥1} Σ_{b≥a} Q^{k(a−1)+ab}/(Q)_{a+b−1}
  − ½(Q)∞·Σ_{a∈ℤ} Σ_{b=a}^{a−2k} Q^{k(a−1)+ab}/(Q)_{a+b−1}`, `1/(Q)ₙ = 0` for `n < 0`.

Scope: as `theorem94_b_nonneg`; the finite inner sum is written with `b = a + i`,
`0 ≤ i ≤ −2k = 2j + 2`.

[formalises: v92 Theorem 94 (b, k < 0)] -/
theorem theorem94_b_neg (hK : (2 : K) ≠ 0) (Θr : K⸨X⸩ → K⸨X⸩) (h1 : Θr 1 = -(pp / 2))
    (hm1 : Θr (-1) = pp / 2)
    (hΘ : ∀ j : ℤ, ∀ ε ∈ ({1, -1} : Set K⸨X⸩), Θr (ε * pp ^ (2 * j)) -
      ve_a3 * (ε * pp ^ (2 * j)) * Θr (ve_b * (ε * pp ^ (2 * j))) = 1)
    {ε : K⸨X⸩} (hε : ε ∈ ({1, -1} : Set K⸨X⸩)) (j : ℕ) :
    ve_Ghat Θr (ε * pp ^ (2 * (-((j : ℤ) + 1)))) =
      ve_E * ∑' a : ℕ, (∑' b : ℤ, if (a : ℤ) + 1 ≤ b then
        ve_Zk (-((j : ℤ) + 1)) ((a : ℤ) + 1) b else 0) -
      ve_E / 2 * ∑' a : ℤ, ∑ i ∈ range (2 * j + 3), ve_Zk (-((j : ℤ) + 1)) a (a + i) := by
  have h2 := ve_two_ne hK
  obtain ⟨hε2, hb, hr⟩ := ve_setup h1 hm1 hΘ hε
  have hε' : -ε ∈ ({1, -1} : Set K⸨X⸩) := by rcases hε with rfl | rfl <;> simp
  obtain ⟨hε2', hb', hr'⟩ := ve_setup h1 hm1 hΘ hε'
  change ve_Ghat Θr (ve_lp ε (-((j : ℤ) + 1))) = _
  have hζ := ve_lp_ne hε2 (-((j : ℤ) + 1))
  have hneg : -ve_lp ε (-((j : ℤ) + 1)) = ve_lp (-ε) (-((j : ℤ) + 1)) := by simp [ve_lp]
  have hA := ve_Θ_neg h2 hε2 hb hr (j + 1)
  have hB := ve_Θ_neg h2 hε2' hb' hr' (j + 1)
  push_cast at hA hB
  have hG := ve_Ghat_gen hK Θr hζ (range (2 * (j + 1) + 1)) (fun i : ℕ ↦ -1 - (i : ℤ))
    (-(2 : K⸨X⸩)⁻¹) hA (by rw [hneg, hB])
  have hsum := hasSum_sum (s := range (2 * (j + 1) + 1)) fun i _ ↦
    (ve_summable_window hK hζ (-1 - (i : ℤ))).hasSum
  rw [hG, ← Finset.mul_sum, ← hsum.tsum_eq,
    tsum_congr fun N ↦ ve_T_lp hε2 (-((j : ℤ) + 1)) N]
  simp only [ve_Z_lp hε2, ve_tsum_ge, show 2 * (j + 1) + 1 = 2 * j + 3 by ring]
  have e : ∀ (a : ℤ) (i : ℕ), a - 1 - (-1 - (i : ℤ)) = a + i := fun a i ↦ by ring
  simp only [e]
  ring

/-- **Theorem 94 (b)** (v92): both cases, `k ≥ 0` and `k < 0`.

Scope: as `theorem94_b_nonneg` and `theorem94_b_neg`.

[formalises: v92 Theorem 94 (b)] -/
theorem theorem94_b (hK : (2 : K) ≠ 0) (Θr : K⸨X⸩ → K⸨X⸩) (h1 : Θr 1 = -(pp / 2))
    (hm1 : Θr (-1) = pp / 2)
    (hΘ : ∀ j : ℤ, ∀ ε ∈ ({1, -1} : Set K⸨X⸩), Θr (ε * pp ^ (2 * j)) -
      ve_a3 * (ε * pp ^ (2 * j)) * Θr (ve_b * (ε * pp ^ (2 * j))) = 1)
    {ε : K⸨X⸩} (hε : ε ∈ ({1, -1} : Set K⸨X⸩)) :
    (∀ k : ℕ, ve_Ghat Θr (ε * pp ^ (2 * (k : ℤ))) = ve_E / 2 * ∑' a : ℕ,
      ((∑' b : ℤ, if (a : ℤ) + 1 ≤ b then ve_Zk k ((a : ℤ) + 1) b else 0) +
        ∑' b : ℤ, if (a : ℤ) + 1 + 1 - 2 * k ≤ b then ve_Zk k ((a : ℤ) + 1) b else 0)) ∧
    ∀ j : ℕ, ve_Ghat Θr (ε * pp ^ (2 * (-((j : ℤ) + 1)))) =
      ve_E * ∑' a : ℕ, (∑' b : ℤ, if (a : ℤ) + 1 ≤ b then
        ve_Zk (-((j : ℤ) + 1)) ((a : ℤ) + 1) b else 0) -
      ve_E / 2 * ∑' a : ℤ, ∑ i ∈ range (2 * j + 3), ve_Zk (-((j : ℤ) + 1)) a (a + i) :=
  ⟨theorem94_b_nonneg hK Θr h1 hm1 hΘ hε, theorem94_b_neg hK Θr h1 hm1 hΘ hε⟩

/-- **Theorem 94** (v92): (a), (b) and (c).

Scope: as `theorem94_a`, `theorem94_b` and `theorem94_c`.

[formalises: v92 Theorem 94] -/
theorem theorem94 (hK : (2 : K) ≠ 0) (Θr : K⸨X⸩ → K⸨X⸩) (h1 : Θr 1 = -(pp / 2))
    (hm1 : Θr (-1) = pp / 2)
    (hΘ : ∀ j : ℤ, ∀ ε ∈ ({1, -1} : Set K⸨X⸩), Θr (ε * pp ^ (2 * j)) -
      ve_a3 * (ε * pp ^ (2 * j)) * Θr (ve_b * (ε * pp ^ (2 * j))) = 1) :
    (ve_C2 : K⸨X⸩⟦X⟧) = C 2 * ve_Cd ∧
    (∀ ε ∈ ({1, -1} : Set K⸨X⸩),
      (∀ k : ℕ, ve_Ghat Θr (ε * pp ^ (2 * (k : ℤ))) = ve_E / 2 * ∑' a : ℕ,
        ((∑' b : ℤ, if (a : ℤ) + 1 ≤ b then ve_Zk k ((a : ℤ) + 1) b else 0) +
          ∑' b : ℤ, if (a : ℤ) + 1 + 1 - 2 * k ≤ b then ve_Zk k ((a : ℤ) + 1) b else 0)) ∧
      ∀ j : ℕ, ve_Ghat Θr (ε * pp ^ (2 * (-((j : ℤ) + 1)))) =
        ve_E * ∑' a : ℕ, (∑' b : ℤ, if (a : ℤ) + 1 ≤ b then
          ve_Zk (-((j : ℤ) + 1)) ((a : ℤ) + 1) b else 0) -
        ve_E / 2 * ∑' a : ℤ, ∑ i ∈ range (2 * j + 3), ve_Zk (-((j : ℤ) + 1)) a (a + i)) ∧
    (ve_HiE (-1) * ve_TtE 1 + ve_HiE 1 * ve_TtE (-1) = -((ve_M : K⸨X⸩) + ve_D) ∧
      ve_Ghat Θr 1 = ve_M / 2) :=
  ⟨theorem94_a, fun _ hε ↦ theorem94_b hK Θr h1 hm1 hΘ hε, theorem94_c hK Θr h1 hm1⟩

end MockTheta.V92
