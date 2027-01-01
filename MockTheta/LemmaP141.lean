module

public import MockTheta.Theorem147
import Mathlib.Tactic

/-!
# Lemma P141 (v153): raising the index is the adjoint of a divided difference

(i) `H_κ(z/s) − H_κ(sz) = (z − z⁻¹)·s^{−κ}(1 − Q^κ)·H_{κ−1}(z)`, an identity of Laurent
polynomials in `z` (over any field, `s` a unit, `Q = s²`).

(ii) With `𝐓H_λ = s^{−λ−1}H_{λ+1}`: `CT[Θ·z^N·𝐓f] = ½(s^{−N} − s^N)·CT[Θ·U_{N−1}·f]`.

(iii) `Σ(f) = ½·CT[Θ·E·𝐓f]`.

For (ii) the expansion `z^N + z^{−N} = Σ_κ μ_{N,κ}H_κ/(Q)_κ` (Lemma P135 (ii)) is written in
`K((s))[z, z⁻¹]`, the divided difference is applied to it with (i), and the result is paired with
`Θ·H_λ` by the functional `Lam` (`CT[Θ·H_κH_λ] = 2(Q)_κδ_{κλ}`).
-/

@[expose] public section

open Finset PowerSeries
open scoped QTheory LaurentSeries PowerSeries.DiscreteTopology

namespace MockTheta.V152

open MockTheta.ZS MockTheta.RS

local notation "Cl" => LaurentPolynomial.C
local notation "Tl" => LaurentPolynomial.T

/-! ## The q-Hermite polynomials in `R[z, z⁻¹]` -/

section Gen

variable {R : Type*} [CommRing R]

/-- `H_κ(z) = Σ_i [κ; i]_q z^{κ−2i}` in `R[z, z⁻¹]`. -/
noncomputable def HL (q : R) (κ : ℕ) : LaurentPolynomial R :=
  ∑ i ∈ range (κ + 1), Cl (qChoose q κ i) * Tl ((κ : ℤ) - 2 * i)

/-- `U_n(z) = Σ_{i=0}^{n} z^{n−2i}` in `R[z, z⁻¹]`. -/
noncomputable def UL (n : ℕ) : LaurentPolynomial R := ∑ i ∈ range (n + 1), Tl ((n : ℤ) - 2 * i)

lemma UL_succ (n : ℕ) : (UL (n + 1) : LaurentPolynomial R) = Tl ((n : ℤ) + 1) + Tl (-1) * UL n := by
  rw [UL, sum_range_succ', UL, mul_sum, add_comm]
  congr 1
  · refine sum_congr rfl fun i _ ↦ ?_
    rw [← LaurentPolynomial.T_add]; congr 1; push_cast; ring

lemma UL_mul (n : ℕ) : (Tl 1 - Tl (-1)) * (UL n : LaurentPolynomial R) =
    Tl ((n : ℤ) + 1) - Tl (-((n : ℤ) + 1)) := by
  induction n with
  | zero => simp [UL]
  | succ n ih =>
    rw [UL_succ, mul_add, mul_left_comm, ih, mul_sub, sub_mul]
    simp only [← LaurentPolynomial.T_add]
    rw [show (1 : ℤ) + (n + 1) = ((n + 1 : ℕ) : ℤ) + 1 by push_cast; ring,
      show (-1 : ℤ) + -(n + 1) = -(((n + 1 : ℕ) : ℤ) + 1) by push_cast; ring]
    abel

lemma HL_reflect (q : R) (κ : ℕ) : HL q κ =
    ∑ i ∈ range (κ + 1), Cl (qChoose q κ i) * Tl (2 * (i : ℤ) - κ) := by
  rw [HL, ← sum_range_reflect]
  refine sum_congr rfl fun i hi ↦ ?_
  have := mem_range.1 hi
  rw [show κ + 1 - 1 - i = κ - i by omega, qChoose_symm (by omega)]
  congr 2
  push_cast [show i ≤ κ by omega]
  ring

/-- `H_κ = Σ_{|t| ≤ M} [κ; (κ + t)/2]·z^t` for `κ ≤ M`. -/
lemma HL_win (q : R) (κ M : ℕ) (hM : κ ≤ M) : HL q κ =
    ∑ t ∈ Icc (-(M : ℤ)) M, Cl (gbq q κ t) * Tl t := by
  rw [HL_reflect]
  have e : ∀ i ∈ range (κ + 1), Cl (qChoose q κ i) * Tl (2 * (i : ℤ) - κ) =
      ∑ t ∈ Icc (-(M : ℤ)) M, if t = 2 * (i : ℤ) - κ then Cl (qChoose q κ i) * Tl t else 0 := by
    intro i hi
    have := mem_range.1 hi
    rw [sum_ite_eq']
    simp only [mem_Icc, show -(M : ℤ) ≤ 2 * i - κ ∧ 2 * (i : ℤ) - κ ≤ M by omega, and_self,
      ↓reduceIte]
  rw [sum_congr rfl e, sum_comm]
  refine sum_congr rfl fun t _ ↦ ?_
  rw [gbq]
  split_ifs with hc
  · rw [sum_eq_single (((κ : ℤ) + t) / 2).toNat]
    · exact ite_eq_left_iff.mpr fun h ↦ absurd (by rw [abs_le] at hc; omega) h
    · intro i _ hi
      simp only [show ¬ t = 2 * (i : ℤ) - κ by rw [abs_le] at hc; omega, ↓reduceIte]
    · intro h; exfalso; apply h; rw [mem_range]; rw [abs_le] at hc; omega
  · rw [map_zero, zero_mul]
    refine sum_eq_zero fun i hi ↦ ?_
    have := mem_range.1 hi
    simp only [show ¬ t = 2 * (i : ℤ) - κ by intro h; apply hc; rw [abs_le]; omega, ↓reduceIte]

end Gen

/-! ## Part (i) -/

section One

variable {F : Type*} [Field F] (s : Fˣ)

lemma sb_inv_CT (a : F) (n : ℤ) :
    sb s⁻¹ (Cl a * Tl n) = Cl (a * (s : F) ^ (-n)) * Tl n := by
  rw [sb_CT, inv_zpow', Units.val_zpow_eq_zpow_val]

lemma sb_CT' (a : F) (n : ℤ) : sb s (Cl a * Tl n) = Cl (a * (s : F) ^ n) * Tl n := by
  rw [sb_CT, Units.val_zpow_eq_zpow_val]

/-- `[κ+1; j+1]·(Q^{j+1} − Q^{κ−j}) = (1 − Q^{κ+1})·([κ; j+1] − [κ; j])`. -/
lemma qChoose_diff (q : F) (j m : ℕ) :
    qChoose q (j + m + 1) (j + 1) * (q ^ (j + 1) - q ^ m) =
      (1 - q ^ (j + m + 1)) * (qChoose q (j + m) (j + 1) - qChoose q (j + m) j) := by
  have e1 : qChoose q (j + m + 1) (j + 1) =
      qChoose q (j + m) j + q ^ (j + 1) * qChoose q (j + m) (j + 1) := qChoose_succ_succ
  have e2 : qChoose q (j + m + 1) (j + 1) =
      q ^ (j + m - j) * qChoose q (j + m) j + qChoose q (j + m) (j + 1) := qChoose_succ_succ'
  rw [show j + m - j = m by omega] at e2
  linear_combination (-(q ^ m) - 1) * e1 + (1 + q ^ (j + 1)) * e2

theorem HL_diff (κ : ℕ) :
    sb s⁻¹ (HL ((s : F) ^ 2) (κ + 1)) - sb s (HL ((s : F) ^ 2) (κ + 1)) =
      (Tl 1 - Tl (-1)) * (Cl ((s : F) ^ (-(κ : ℤ) - 1) * (1 - ((s : F) ^ 2) ^ (κ + 1))) *
        HL ((s : F) ^ 2) κ) := by
  set σ : F := (s : F) with hσ
  have hs : σ ≠ 0 := s.ne_zero
  set q : F := σ ^ 2
  set A : F := σ ^ (-(κ : ℤ) - 1) * (1 - q ^ (κ + 1))
  have hL : sb s⁻¹ (HL q (κ + 1)) - sb s (HL q (κ + 1)) = ∑ i ∈ range (κ + 2),
      Cl (qChoose q (κ + 1) i * (σ ^ (-((κ + 1 : ℕ) - 2 * (i : ℤ))) -
        σ ^ ((κ + 1 : ℕ) - 2 * (i : ℤ)))) * Tl ((κ + 1 : ℕ) - 2 * (i : ℤ)) := by
    rw [HL, map_sum, map_sum, ← sum_sub_distrib]
    refine sum_congr rfl fun i _ ↦ ?_
    rw [sb_inv_CT, sb_CT', ← sub_mul, ← map_sub, mul_sub]
  have hR : (Tl 1 - Tl (-1)) * (Cl A * HL q κ) =
      ∑ i ∈ range (κ + 1), Cl (A * qChoose q κ i) * Tl ((κ : ℤ) + 1 - 2 * i) -
      ∑ i ∈ range (κ + 1), Cl (A * qChoose q κ i) * Tl ((κ : ℤ) - 1 - 2 * i) := by
    rw [HL, mul_sum, mul_sum, ← sum_sub_distrib]
    refine sum_congr rfl fun i _ ↦ ?_
    rw [map_mul LaurentPolynomial.C A (qChoose q κ i),
      show (κ : ℤ) + 1 - 2 * i = 1 + (κ - 2 * i) by ring,
      show (κ : ℤ) - 1 - 2 * i = -1 + (κ - 2 * i) by ring, LaurentPolynomial.T_add,
      LaurentPolynomial.T_add]
    ring
  rw [hL, hR, sum_range_succ' _ (κ + 1), sum_range_succ _ κ,
    sum_range_succ' (fun i ↦ Cl (A * qChoose q κ i) * Tl ((κ : ℤ) + 1 - 2 * i)) κ,
    sum_range_succ (fun i ↦ Cl (A * qChoose q κ i) * Tl ((κ : ℤ) - 1 - 2 * i)) κ]
  have t0 : Cl (qChoose q (κ + 1) 0 * (σ ^ (-((κ + 1 : ℕ) - 2 * ((0 : ℕ) : ℤ))) -
      σ ^ ((κ + 1 : ℕ) - 2 * ((0 : ℕ) : ℤ)))) * Tl ((κ + 1 : ℕ) - 2 * ((0 : ℕ) : ℤ)) =
      Cl (A * qChoose q κ 0) * Tl ((κ : ℤ) + 1 - 2 * ((0 : ℕ) : ℤ)) := by
    rw [show ((κ + 1 : ℕ) : ℤ) - 2 * ((0 : ℕ) : ℤ) = (κ : ℤ) + 1 - 2 * ((0 : ℕ) : ℤ) by
      push_cast; ring]
    congr 2
    simp only [qChoose_zero, one_mul, mul_one, A, q]
    rw [show -((κ : ℤ) + 1 - 2 * ((0 : ℕ) : ℤ)) = -(κ : ℤ) - 1 by push_cast; ring,
      show (κ : ℤ) + 1 - 2 * ((0 : ℕ) : ℤ) = (-(κ : ℤ) - 1) + ((2 * (κ + 1) : ℕ) : ℤ) by
        push_cast; ring, zpow_add₀ hs, zpow_natCast]
    ring
  have tl : Cl (qChoose q (κ + 1) (κ + 1) * (σ ^ (-((κ + 1 : ℕ) - 2 * ((κ + 1 : ℕ) : ℤ))) -
      σ ^ ((κ + 1 : ℕ) - 2 * ((κ + 1 : ℕ) : ℤ)))) * Tl ((κ + 1 : ℕ) - 2 * ((κ + 1 : ℕ) : ℤ)) =
      -(Cl (A * qChoose q κ κ) * Tl ((κ : ℤ) - 1 - 2 * κ)) := by
    rw [← neg_mul, ← map_neg, show ((κ + 1 : ℕ) : ℤ) - 2 * ((κ + 1 : ℕ) : ℤ) =
      (κ : ℤ) - 1 - 2 * κ by push_cast; ring]
    congr 2
    simp only [qChoose_self, one_mul, mul_one, A, q]
    rw [show -((κ : ℤ) - 1 - 2 * κ) = (-(κ : ℤ) - 1) + ((2 * (κ + 1) : ℕ) : ℤ) by push_cast; ring,
      show (κ : ℤ) - 1 - 2 * κ = -(κ : ℤ) - 1 by ring, zpow_add₀ hs, zpow_natCast]
    ring
  have tm : ∀ j ∈ range κ, Cl (qChoose q (κ + 1) (j + 1) *
      (σ ^ (-((κ + 1 : ℕ) - 2 * ((j + 1 : ℕ) : ℤ))) - σ ^ ((κ + 1 : ℕ) - 2 * ((j + 1 : ℕ) : ℤ)))) *
      Tl ((κ + 1 : ℕ) - 2 * ((j + 1 : ℕ) : ℤ)) =
      Cl (A * qChoose q κ (j + 1)) * Tl ((κ : ℤ) + 1 - 2 * ((j + 1 : ℕ) : ℤ)) -
        Cl (A * qChoose q κ j) * Tl ((κ : ℤ) - 1 - 2 * j) := by
    intro j hj
    have := mem_range.1 hj
    obtain ⟨m, rfl⟩ : ∃ m, κ = j + m + 1 := ⟨κ - j - 1, by omega⟩
    rw [show ((j + m + 1 : ℕ) : ℤ) - 1 - 2 * j =
        ((j + m + 1 + 1 : ℕ) : ℤ) - 2 * ((j + 1 : ℕ) : ℤ) by push_cast; ring,
      show ((j + m + 1 : ℕ) : ℤ) + 1 - 2 * ((j + 1 : ℕ) : ℤ) =
        ((j + m + 1 + 1 : ℕ) : ℤ) - 2 * ((j + 1 : ℕ) : ℤ) by push_cast; ring, ← sub_mul, ← map_sub]
    congr 2
    have hd := qChoose_diff q j (m + 1)
    rw [show j + (m + 1) + 1 = j + m + 1 + 1 by ring, show j + (m + 1) = j + m + 1 by ring] at hd
    have h1 : σ ^ (-(((j + m + 1 + 1 : ℕ) : ℤ) - 2 * ((j + 1 : ℕ) : ℤ))) =
        σ ^ (-((j + m + 1 : ℕ) : ℤ) - 1) * q ^ (j + 1) := by
      rw [show -(((j + m + 1 + 1 : ℕ) : ℤ) - 2 * ((j + 1 : ℕ) : ℤ)) =
        (-((j + m + 1 : ℕ) : ℤ) - 1) + ((2 * (j + 1) : ℕ) : ℤ) by push_cast; ring,
        zpow_add₀ hs, zpow_natCast, pow_mul]
    have h2 : σ ^ (((j + m + 1 + 1 : ℕ) : ℤ) - 2 * ((j + 1 : ℕ) : ℤ)) =
        σ ^ (-((j + m + 1 : ℕ) : ℤ) - 1) * q ^ (m + 1) := by
      rw [show ((j + m + 1 + 1 : ℕ) : ℤ) - 2 * ((j + 1 : ℕ) : ℤ) =
        (-((j + m + 1 : ℕ) : ℤ) - 1) + ((2 * (m + 1) : ℕ) : ℤ) by push_cast; ring,
        zpow_add₀ hs, zpow_natCast, pow_mul]
    rw [h1, h2]
    simp only [A]
    linear_combination σ ^ (-((j + m + 1 : ℕ) : ℤ) - 1) * hd
  rw [sum_congr rfl tm, sum_sub_distrib, t0, tl]
  abel

end One

/-! ## Parts (ii) and (iii) in `K((s))` -/

section Two

variable {K : Type*} [Field K]

local notation "𝓛" => HahnSeries.ofPowerSeries ℤ K

/-- `H_κ` in `K((s))[z, z⁻¹]`. -/
lemma HL_coeff (κ : ℕ) (i : ℕ) :
    qChoose ((sL : K⸨X⸩) ^ 2) κ i = 𝓛 (qChoose (X ^ 2 : K⟦X⟧) κ i) := by
  rw [map_qChoose, sq_sL]

lemma gbq_sL (κ : ℕ) (t : ℤ) : gbq ((sL : K⸨X⸩) ^ 2) κ t = 𝓛 (gb κ t) := by
  rw [map_gb, Qt, ← sq_sL]

/-- `z^N + z^{−N} = Σ_{κ ≤ N} μ_{N,κ}/(Q)_κ·H_κ` in `K((s))[z, z⁻¹]` (Lemma P135 (ii)). -/
lemma expand_L (h2 : (2 : K) ≠ 0) (N : ℕ) :
    (Tl N + Tl (-N) : LaurentPolynomial K⸨X⸩) =
      ∑ κ ∈ range (N + 1), Cl (𝓛 (μ N κ * Pinv κ)) * HL ((sL : K⸨X⸩) ^ 2) κ := by
  have e : ∀ κ ∈ range (N + 1), Cl (𝓛 (μ N κ * Pinv κ)) * HL ((sL : K⸨X⸩) ^ 2) κ =
      ∑ t ∈ Icc (-(N : ℤ)) N, Cl (𝓛 (gb κ t * (μ N κ * Pinv κ))) * Tl t := by
    intro κ hκ
    rw [HL_win _ κ N (by have := mem_range.1 hκ; omega), mul_sum]
    refine sum_congr rfl fun t _ ↦ ?_
    rw [gbq_sL, ← mul_assoc, ← map_mul, ← map_mul, mul_comm (gb κ t)]
  rw [sum_congr rfl e, sum_comm]
  simp only [← sum_mul, ← map_sum, sum_gb_μ_nat h2 N, map_add, add_mul, sum_add_distrib]
  have h1 : ∀ m : ℤ, -(N : ℤ) ≤ m → m ≤ N → ∑ t ∈ Icc (-(N : ℤ)) N,
      Cl (𝓛 (if t = m then 1 else 0)) * Tl t = (Tl m : LaurentPolynomial K⸨X⸩) := by
    intro m hm1 hm2
    rw [sum_eq_single m]
    · simp
    · intro t _ ht; simp [ht]
    · intro h; exfalso; exact h (mem_Icc.2 ⟨hm1, hm2⟩)
  rw [h1 N (by omega) le_rfl, h1 (-N) le_rfl (by omega)]

lemma sb_T' (c : (K⸨X⸩)ˣ) (n : ℤ) :
    sb c (Tl n : LaurentPolynomial K⸨X⸩) = Cl ((c : K⸨X⸩) ^ n) * Tl n := by
  rw [sb_T, Units.val_zpow_eq_zpow_val]

lemma sb_inv_T (n : ℤ) :
    sb sU⁻¹ (Tl n : LaurentPolynomial K⸨X⸩) = Cl ((sL : K⸨X⸩) ^ (-n)) * Tl n := by
  rw [sb_T', Units.val_inv_eq_inv_val, sU_val, inv_zpow']

/-- The divided difference applied to the expansion: for `N = n + 1`,
`(s^{−N} − s^N)·U_n = Σ_{λ ≤ n} μ_{N,λ+1}/(Q)_{λ+1}·s^{−λ−1}(1 − Q^{λ+1})·H_λ`. -/
lemma expand_U (h2 : (2 : K) ≠ 0) (n : ℕ) :
    Cl ((sL : K⸨X⸩) ^ (-(n : ℤ) - 1) - sL ^ ((n : ℤ) + 1)) * (UL n : LaurentPolynomial K⸨X⸩) =
      ∑ l ∈ range (n + 1), Cl (𝓛 (μ ((n + 1 : ℕ) : ℤ) (l + 1) * Pinv (l + 1)) *
        ((sL : K⸨X⸩) ^ (-(l : ℤ) - 1) * (1 - ((sL : K⸨X⸩) ^ 2) ^ (l + 1)))) *
        HL ((sL : K⸨X⸩) ^ 2) l := by
  set D : LaurentPolynomial K⸨X⸩ →+ LaurentPolynomial K⸨X⸩ :=
    (sb (sU (K := K))⁻¹ : LaurentPolynomial K⸨X⸩ →+* _).toAddMonoidHom -
      (sb (sU (K := K)) : LaurentPolynomial K⸨X⸩ →+* _).toAddMonoidHom with hD
  have hDa : ∀ F, D F = sb sU⁻¹ F - sb sU F := fun F ↦ rfl
  have hDC : ∀ (a : K⸨X⸩) F, D (Cl a * F) = Cl a * D F := fun a F ↦ by
    rw [hDa, hDa, map_mul, map_mul, sb_C, sb_C, mul_sub]
  have hE := congrArg D (expand_L h2 (n + 1))
  rw [map_sum] at hE
  simp only [hDC] at hE
  have hL : D (Tl ((n + 1 : ℕ) : ℤ) + Tl (-((n + 1 : ℕ) : ℤ))) =
      (Tl 1 - Tl (-1)) * (Cl ((sL : K⸨X⸩) ^ (-(n : ℤ) - 1) - sL ^ ((n : ℤ) + 1)) * UL n) := by
    rw [mul_left_comm, UL_mul, hDa, map_add, map_add, sb_inv_T, sb_inv_T, sb_T', sb_T', sU_val]
    push_cast
    rw [neg_neg, show -((n : ℤ) + 1) = -(n : ℤ) - 1 by ring, map_sub]
    ring
  rw [hL, sum_range_succ'] at hE
  have h0 : D (HL ((sL : K⸨X⸩) ^ 2) 0) = 0 := by
    rw [hDa, HL]; simp
  have hk : ∀ l ∈ range (n + 1), Cl (𝓛 (μ ((n + 1 : ℕ) : ℤ) (l + 1) * Pinv (l + 1))) *
      D (HL ((sL : K⸨X⸩) ^ 2) (l + 1)) = (Tl 1 - Tl (-1)) *
      (Cl (𝓛 (μ ((n + 1 : ℕ) : ℤ) (l + 1) * Pinv (l + 1)) *
        ((sL : K⸨X⸩) ^ (-(l : ℤ) - 1) * (1 - ((sL : K⸨X⸩) ^ 2) ^ (l + 1)))) *
        HL ((sL : K⸨X⸩) ^ 2) l) := by
    intro l _
    have hd := HL_diff (sU (K := K)) l
    simp only [sU_val] at hd
    rw [hDa, hd, map_mul LaurentPolynomial.C (𝓛 (μ ((n + 1 : ℕ) : ℤ) (l + 1) * Pinv (l + 1)))]
    ring
  rw [h0, mul_zero, add_zero, sum_congr rfl hk, ← mul_sum] at hE
  have hne : (Tl 1 - Tl (-1) : LaurentPolynomial K⸨X⸩) ≠ 0 := by
    intro h
    have := congrArg (fun p : LaurentPolynomial K⸨X⸩ ↦ p.coeff 1) h
    simp at this
  exact mul_left_cancel₀ hne hE

/-- The pairing with `Θ·H_λ` in `K((s))[z, z⁻¹]`: `z^e ↦ μ_{e,λ}`. -/
noncomputable def PL (l : ℕ) : LaurentPolynomial K⸨X⸩ →ₗ[K⸨X⸩] K⸨X⸩ :=
  Lam fun e ↦ 𝓛 (μ (-e) l)

lemma PL_CT (l : ℕ) (a : K⸨X⸩) (e : ℤ) : PL l (Cl a * Tl e) = a * 𝓛 (μ e l) := by
  rw [PL, Lam_CT, neg_neg]

lemma PL_C_mul (l : ℕ) (a : K⸨X⸩) (F : LaurentPolynomial K⸨X⸩) :
    PL l (Cl a * F) = a * PL l F := Lam_C_mul _ _ _

lemma PL_T (l : ℕ) (e : ℤ) : PL (K := K) l (Tl e) = 𝓛 (μ e l) := by
  simpa using PL_CT (K := K) l 1 e

lemma PL_UL (l n : ℕ) : PL (K := K) l (UL n) = 𝓛 (CT (Θ * (Uz n * H l))) := by
  rw [UL, map_sum, Uz, sum_mul, mul_sum, map_sum, map_sum]
  refine sum_congr rfl fun i _ ↦ ?_
  rw [PL_T, μ, mul_comm (z _)]

lemma PL_HL (l κ : ℕ) : PL l (HL ((sL : K⸨X⸩) ^ 2) κ) = 𝓛 (CT (Θ * (H l * H κ))) := by
  rw [HL, map_sum, CT_Θ_H_H, map_sum]
  refine sum_congr rfl fun i _ ↦ ?_
  rw [PL_CT, HL_coeff, map_mul]

lemma CT_Θ_H_H_ne (l κ : ℕ) (h : l ≠ κ) : CT (Θ (K := K) * (H l * H κ)) = 0 := by
  rcases lt_or_gt_of_ne h with h | h
  · rw [mul_comm (H l)]; exact CT_Θ_H_H_lt κ l h
  · exact CT_Θ_H_H_lt l κ h

/-- `CT[Θ·z^{n+1}·𝐓H_λ] = ½(s^{−n−1} − s^{n+1})·CT[Θ·U_n·H_λ]`, times 2. -/
lemma pair_raise (h2 : (2 : K) ≠ 0) (n l : ℕ) :
    2 * (sL : K⸨X⸩) ^ (-(l : ℤ) - 1) * 𝓛 (μ ((n + 1 : ℕ) : ℤ) (l + 1)) =
      ((sL : K⸨X⸩) ^ (-(n : ℤ) - 1) - sL ^ ((n : ℤ) + 1)) * 𝓛 (CT (Θ * (Uz n * H l))) := by
  have h := congrArg (PL l) (expand_U h2 n)
  rw [map_sum, PL_C_mul, PL_UL] at h
  simp only [PL_C_mul, PL_HL] at h
  rw [h]
  by_cases hl : l < n + 1
  · rw [sum_eq_single l]
    · rw [CT_Θ_H_sq]
      have hP : (Pinv (l + 1) * (1 - X ^ (2 * (l + 1))) * ((X : K⟦X⟧) ^ 2; X ^ 2)_l : K⟦X⟧) =
          1 := by
        rw [Pinv_succ, mul_comm, poch_mul_Pinv]
      have hq : ((sL : K⸨X⸩) ^ 2) ^ (l + 1) = 𝓛 (X ^ (2 * (l + 1))) := by
        rw [sq_sL, ← map_pow, ← pow_mul]
      rw [hq]
      calc 2 * (sL : K⸨X⸩) ^ (-(l : ℤ) - 1) * 𝓛 (μ ((n + 1 : ℕ) : ℤ) (l + 1))
          = 2 * sL ^ (-(l : ℤ) - 1) * 𝓛 (μ ((n + 1 : ℕ) : ℤ) (l + 1)) *
            𝓛 (Pinv (l + 1) * (1 - X ^ (2 * (l + 1))) * ((X : K⟦X⟧) ^ 2; X ^ 2)_l) := by
            rw [hP, map_one, mul_one]
        _ = _ := by simp only [map_mul, map_sub, map_one, map_ofNat]; ring
    · intro b _ hb
      rw [CT_Θ_H_H_ne l b (Ne.symm hb), map_zero, mul_zero]
    · intro h'; exact absurd (mem_range.2 hl) h'
  · rw [μ_small _ _ (by rw [abs_lt]; push_cast; omega), map_zero, mul_zero]
    refine (sum_eq_zero fun b hb ↦ ?_).symm
    have := mem_range.1 hb
    rw [CT_Θ_H_H_ne l b (by omega), map_zero, mul_zero]

/-! ### `𝐓`, the pairing and `Σ` on coefficient vectors -/

/-- `𝐓` on coefficient vectors (`Yᵏ ↔ H_κ`): `𝐓(Σ_λ b_λH_λ) = Σ_λ b_λs^{−λ−1}H_{λ+1}`. -/
noncomputable def Traise (b : Polynomial K⸨X⸩) : Polynomial K⸨X⸩ :=
  b.sum fun l c ↦ Polynomial.monomial (l + 1) (c * (sL : K⸨X⸩) ^ (-(l : ℤ) - 1))

/-- `CT[Θ·g·f]` for `f = Σ_κ b_κH_κ` with coefficients `b_κ` in `K((s))`. -/
noncomputable def pairL (g : ZR K) (b : Polynomial K⸨X⸩) : K⸨X⸩ :=
  b.sum fun κ c ↦ c * 𝓛 (CT (Θ * (g * H κ)))

lemma Traise_add (b b' : Polynomial K⸨X⸩) : Traise (b + b') = Traise b + Traise b' :=
  Polynomial.sum_add_index _ _ _ (fun _ ↦ by simp) fun _ _ _ ↦ by rw [add_mul, map_add]

lemma Traise_monomial (l : ℕ) (c : K⸨X⸩) : Traise (Polynomial.monomial l c) =
    Polynomial.monomial (l + 1) (c * (sL : K⸨X⸩) ^ (-(l : ℤ) - 1)) :=
  Polynomial.sum_monomial_index _ _ (by simp)

lemma pairL_add (g : ZR K) (b b' : Polynomial K⸨X⸩) :
    pairL g (b + b') = pairL g b + pairL g b' :=
  Polynomial.sum_add_index _ _ _ (fun _ ↦ by simp) fun _ _ _ ↦ by rw [add_mul]

lemma pairL_monomial (g : ZR K) (κ : ℕ) (c : K⸨X⸩) :
    pairL g (Polynomial.monomial κ c) = c * 𝓛 (CT (Θ * (g * H κ))) :=
  Polynomial.sum_monomial_index _ _ (by simp)

/-- For coefficients in `K[[s]]` the pairing is `CT[Θ·g·Σ_κ b_κH_κ]`. -/
lemma pairL_map (g : ZR K) (b : Polynomial K⟦X⟧) :
    pairL g (b.map 𝓛) = 𝓛 (CT (Θ * (g * Hsum b))) := by
  induction b using Polynomial.induction_on' with
  | add p p' hp hp' => rw [Polynomial.map_add, pairL_add, hp, hp', Hsum_add, mul_add, mul_add,
      map_add, map_add]
  | monomial κ c =>
    rw [Polynomial.map_monomial, pairL_monomial, Hsum_monomial,
      show (Θ * (g * (ι c * H κ)) : ZR K) = ι c * (Θ * (g * H κ)) by ring, CT_ι_mul,
      map_mul (HahnSeries.ofPowerSeries ℤ K)]

/-- **Lemma P141** (v153). (i) `H_κ(z/s) − H_κ(sz) = (z − z⁻¹)·s^{−κ}(1 − Q^κ)·H_{κ−1}(z)`;
(ii) `CT[Θ·z^N·𝐓f] = ½(s^{−N} − s^N)·CT[Θ·U_{N−1}·f]`; (iii) `Σ(f) = ½·CT[Θ·E·𝐓f]`.

Scope: (i) over any field `F` with `s` a unit, `Q = s²`, in `F[z, z⁻¹]` (`HL`), for `κ ≥ 1`
written as `κ + 1` (for `κ = 0` both sides vanish); `g(z) ↦ g(z/s)`, `g(sz)` are `sb s⁻¹`,
`sb s`. (ii), (iii) in `K((s))`, `K` a field with `2 ≠ 0`: `f = Σ_λ b_λH_λ` with `b_λ` in
`K((s))` (a polynomial `b` in the basis `H_λ`, `Yᵏ ↔ H_κ`), `𝐓` is `Traise`, `CT[Θ·g·f]` is
`pairL g b` (for `b_λ` in `K[[s]]` it is `CT[Θ·g·Σ_λ b_λH_λ]`, `pairL_map`), `Σ(f)` is
`b(1)`. (ii) is stated for `N = n + 1 ≥ 1` with `U_n` as `Uz n`, for `N = 0` (both sides
vanish) and as the evenness in `N` of the left side (the right side is even since
`U_{−N−1} = −U_{N−1}`). The proof is that of the text: the expansion of `z^N + z^{−N}`
(Lemma P135 (ii), `expand_L`), (i) applied to it (`expand_U`), and orthogonality (`pair_raise`).

[formalises: v153 Lemma P141] -/
theorem lemmaP141 (h2 : (2 : K) ≠ 0) :
    (∀ {F : Type*} [Field F] (s : Fˣ) (κ : ℕ),
      sb s⁻¹ (HL ((s : F) ^ 2) (κ + 1)) - sb s (HL ((s : F) ^ 2) (κ + 1)) =
        (Tl 1 - Tl (-1)) * (Cl ((s : F) ^ (-(κ : ℤ) - 1) * (1 - ((s : F) ^ 2) ^ (κ + 1))) *
          HL ((s : F) ^ 2) κ)) ∧
    (∀ (n : ℕ) (b : Polynomial K⸨X⸩), 2 * pairL (z ((n + 1 : ℕ) : ℤ)) (Traise b) =
      ((sL : K⸨X⸩) ^ (-(n : ℤ) - 1) - sL ^ ((n : ℤ) + 1)) * pairL (Uz n) b) ∧
    (∀ b : Polynomial K⸨X⸩, pairL (z 0) (Traise b) = 0) ∧
    (∀ (N : ℤ) (b : Polynomial K⸨X⸩), pairL (z (-N)) b = pairL (z N) b) ∧
    ∀ b : Polynomial K⸨X⸩, 2⁻¹ * pairL E (Traise b) = b.eval 1 := by
  refine ⟨fun s κ ↦ HL_diff s κ, fun n b ↦ ?_, fun b ↦ ?_, fun N b ↦ ?_, fun b ↦ ?_⟩
  · induction b using Polynomial.induction_on' with
    | add p p' hp hp' => rw [Traise_add, pairL_add, pairL_add, mul_add, mul_add, hp, hp']
    | monomial l c =>
      rw [Traise_monomial, pairL_monomial, pairL_monomial, mul_comm (z _), ← μ]
      have := pair_raise h2 n l
      linear_combination c * this
  · induction b using Polynomial.induction_on' with
    | add p p' hp hp' => rw [Traise_add, pairL_add, hp, hp', add_zero]
    | monomial l c =>
      rw [Traise_monomial, pairL_monomial, mul_comm (z _), ← μ,
        μ_small _ _ (by simp), map_zero, mul_zero]
  · induction b using Polynomial.induction_on' with
    | add p p' hp hp' => rw [pairL_add, pairL_add, hp, hp']
    | monomial l c =>
      rw [pairL_monomial, pairL_monomial, mul_comm (z _), ← μ, mul_comm (z _), ← μ, μ_neg]
  · induction b using Polynomial.induction_on' with
    | add p p' hp hp' => rw [Traise_add, pairL_add, mul_add, hp, hp', Polynomial.eval_add]
    | monomial l c =>
      rw [Traise_monomial, pairL_monomial, Polynomial.eval_monomial, one_pow, mul_one,
        CT_Θ_E_H, map_mul, map_pow, show (𝓛 X : K⸨X⸩) = sL from rfl, map_ofNat]
      have h2' : (2 : K⸨X⸩) ≠ 0 := by
        rw [show (2 : K⸨X⸩) = HahnSeries.C (2 : K) from (map_ofNat HahnSeries.C 2).symm]
        exact (map_ne_zero _).2 h2
      have hs : (sL : K⸨X⸩) ^ (-(l : ℤ) - 1) * sL ^ (l + 1) = 1 := by
        rw [← zpow_natCast, ← zpow_add₀ sL_ne_zero]; push_cast; ring_nf; exact zpow_zero _
      rw [show (2 : K⸨X⸩)⁻¹ * (c * sL ^ (-(l : ℤ) - 1) * (2 * sL ^ (l + 1))) =
        c * (2⁻¹ * 2) * (sL ^ (-(l : ℤ) - 1) * sL ^ (l + 1)) by ring, inv_mul_cancel₀ h2', hs]
      ring

end Two

end MockTheta.V152
