module

public import MockTheta.N3M30c
public import MockTheta.BlrRadialCone
public import QSeries.Identities.LaurentLeading
import Mathlib.Tactic

/-!
# v144 Observation M30 (c): the leading terms of the tuple terms

The terms of the rules of `F₁(k, ℓ)` and `F₃(k, ℓ)` grouped by tuple and power of `x`
(`polF ℓ b K' e`, coefficient of `xʲ`) have order at least `−expo/2` in `Q` (Theorem 141 (a) of
v145, `v_coeff_hN_expo`). Here the coefficient at that order: it is `(−1)^{c+j}` if all `c_i ≥ 0`
and `0 ≤ j ≤ c = c_{k−1}`, else `0` (`n5_lead_polF`), from the leading terms of `q`-binomials and
of `(q; q)_c` at `q = 1/Q` (`QSeries.Identities.isLead_qChoose`, `isLead_qPochhammer`) and of the
coefficients of `Π_t (1 − q^{t+1−m}x)` (`n5_lead_prodP`). The lattice values have
`u_{−κ} = λ_κQ^κ + …` with `λ₀ = 0`, `λ_κ = (1 − 2κ)/2` for `κ ≥ 1` (`n5_lead_uK`), from the
constant terms `P₁(0) = 0`, `P₃(0) = ½` of the cone sums (Corollary 58 (b) of v197) and the
three-term relation.
-/

@[expose] public section

open Finset PowerSeries WithZero QSeries.Identities
open scoped QTheory LaurentSeries PowerSeries.DiscreteTopology

namespace MockTheta.N5

open MockTheta.V152 MockTheta.ZS MockTheta.RS

variable {K : Type*} [Field K]

local notation "𝓛" => HahnSeries.ofPowerSeries ℤ K

/-! ## Powers of `s` and `q = 1/Q` -/

lemma n5_lead_sL : IsLead (sL : K⸨X⸩) 1 1 := by
  rw [sL, HahnSeries.ofPowerSeries_X]; exact IsLead.single 1 1

lemma n5_lead_Q : IsLead ((sL : K⸨X⸩) ^ 2) 2 1 := by
  simpa using n5_lead_sL (K := K).pow 2

lemma n5_lead_qi : IsLead (qi : K⸨X⸩) (-2) 1 := by
  have := (n5_lead_Q (K := K)).inv one_ne_zero
  rw [inv_one] at this
  exact this

lemma n5_lead_zpow {f : K⸨X⸩} {n : ℤ} (h : IsLead f n 1) (z : ℤ) : IsLead (f ^ z) (z * n) 1 := by
  rcases z with k | k
  · simpa using h.pow k
  · rw [zpow_negSucc]
    exact ((h.pow (k + 1)).inv (by simp)).congr rfl (by push_cast [Int.negSucc_eq]; ring)
      (by simp)

/-! ## The polynomial `Π_{t<c}(1 − q^{t+1−m}x)` -/

lemma n5_coeff_prodP_zero (m c : ℕ) (j : ℤ) (hj : ¬(0 ≤ j ∧ j ≤ c)) :
    (prodP (K := K) c m).coeff j = 0 := by
  have := v_coeff_prodP (K := K) m c j
  simpa [hj] using this

/-- The coefficient of `xʲ` in `Π_{t<c}(1 − q^{t+1−m}x)` at `q = 1/Q` is
`(−1)ʲ s^{2j(m−c)+j(j−1)} + …` for `0 ≤ j ≤ c`. -/
lemma n5_lead_prodP (m : ℕ) : ∀ (c : ℕ) (j : ℤ), IsLead ((prodP (K := K) c m).coeff j)
    (2 * j * ((m : ℤ) - c) + j * (j - 1)) (if 0 ≤ j ∧ j ≤ c then (-1) ^ j.toNat else 0)
  | c, j => by
    by_cases hj : 0 ≤ j ∧ j ≤ c
    swap
    · rw [n5_coeff_prodP_zero m c j hj, ite_eq_right hj]; exact IsLead.zero _
    induction c generalizing j with
    | zero =>
      obtain rfl : j = 0 := by push_cast at hj; omega
      simpa [prodP] using IsLead.one (K := K)
    | succ c ih =>
      have IH : ∀ j : ℤ, IsLead ((prodP (K := K) c m).coeff j)
          (2 * j * ((m : ℤ) - c) + j * (j - 1)) (if 0 ≤ j ∧ j ≤ c then (-1) ^ j.toNat else 0) := by
        intro j
        by_cases hj' : 0 ≤ j ∧ j ≤ c
        · exact ih j hj'
        · rw [n5_coeff_prodP_zero m c j hj', ite_eq_right hj']; exact IsLead.zero _
      rw [prodP, prod_range_succ, ← prodP, mul_sub, mul_one, ← LaurentPolynomial.single_eq_C_mul_T,
        AddMonoidAlgebra.coeff_sub, Finsupp.coe_sub, Pi.sub_apply,
        AddMonoidAlgebra.coeff_mul_single_apply]
      have h2 := (IH (j + -1)).mul (n5_lead_zpow n5_lead_qi ((c : ℤ) + 1 - m))
      rcases eq_or_lt_of_le hj.1 with h0 | h0
      · subst h0
        refine ((IH 0).sub (h2.congr rfl (by ring) rfl)).congr rfl (by push_cast; ring) ?_
        simp only [le_refl, true_and, Int.toNat_zero, pow_zero]
        simp only [Nat.cast_add, Nat.cast_one]
        simp
        omega
      · have h1 := (IH j).mono_zero (m := 2 * j * ((m : ℤ) - (c + 1 : ℕ)) + j * (j - 1))
          (by push_cast; nlinarith)
        refine (h1.sub (h2.congr rfl (by push_cast; ring) rfl)).congr rfl rfl ?_
        obtain ⟨k, rfl⟩ : ∃ k : ℕ, j = k + 1 := ⟨(j - 1).toNat, by omega⟩
        have hk : ((k : ℤ) + 1 + -1) = k := by ring
        push_cast at hj ⊢
        rw [hk, ite_eq_left ⟨by omega, by omega⟩, ite_eq_left ⟨by omega, by omega⟩,
          show ((k : ℤ) + 1).toNat = k + 1 by omega, Int.toNat_natCast, pow_succ]
        ring

/-! ## The Gaussian binomials and `H_n` -/

/-- `[a + c; a]_q` at `q = 1/Q` is `s^{−2ac} + …` for `c ≥ 0` (and `0` for `c < 0`). -/
lemma n5_lead_gauss (a : ℕ) (c : ℤ) :
    IsLead (gaussQi (K := K) ((a : ℤ) + c) a) (-2 * (a * c)) (if 0 ≤ c then 1 else 0) := by
  unfold gaussQi
  by_cases hc : 0 ≤ c
  · obtain ⟨c', rfl⟩ := Int.eq_ofNat_of_zero_le hc
    rw [ite_eq_left (by omega), ite_eq_left hc, show ((a : ℤ) + c').toNat = a + c' by omega]
    refine (isLead_qChoose n5_lead_qi (by norm_num) (a + c') a).congr rfl ?_ (by simp)
    rw [Nat.add_sub_cancel_left]; push_cast; ring
  · rw [ite_eq_right hc]
    split_ifs with h
    · rw [qChoose_eq_zero_of_lt (by omega)]; exact IsLead.zero _
    · exact IsLead.zero _

/-- The constant factors of `H_n(k, ℓ; b; q)` at `q = 1/Q`. -/
lemma n5_lead_constH (ℓ b K' : ℕ) (e : ℕ → ℕ) : IsLead (constH (K := K) ℓ b K' e)
    (∑ i ∈ range (K' + 1), ((nN e i ^ 2 + (1 - b) * nN e i : ℕ) : ℤ) * (-2) +
      ∑ i ∈ range K', -2 * ((e (i + 1) : ℤ) * cN ℓ b e i))
    (∏ i ∈ range K', if 0 ≤ cN ℓ b e i then 1 else 0) := by
  rw [constH]
  refine (IsLead.prod _ fun i _ ↦ n5_lead_qi.pow _).mul (IsLead.prod _ fun i _ ↦ n5_lead_gauss _ _)
    |>.congr rfl rfl (by simp)

/-- The leading coefficient of a tuple term: `(−1)^{c+j}` if `c_i ≥ 0` for all `i ≤ k − 1` and
`0 ≤ j ≤ c = c_{k−1}`, else `0`. -/
def n5_leadI (ℓ b K' : ℕ) (e : ℕ → ℕ) (j : ℤ) : ℤ :=
  if 0 ≤ cN ℓ b e K' ∧ 0 ≤ j ∧ j ≤ cN ℓ b e K' ∧ ∀ i ∈ range K', 0 ≤ cN ℓ b e i then
    (-1) ^ (cN ℓ b e K' + j).toNat else 0

lemma n5_choose2 (n : ℕ) : 2 * (((n + 1).choose 2 : ℕ) : ℤ) = n * (n + 1) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Nat.choose_succ_succ' (n + 1) 1, Nat.choose_one_right]
    push_cast at ih ⊢; linarith

/-- **The leading term of a tuple term**: the coefficient of `xʲ` of `C(constH)·nPoly c m` is
`n5_leadI·s^{−expo} + …`. -/
lemma n5_lead_polF (ℓ b K' : ℕ) (e : ℕ → ℕ) (j : ℤ) :
    IsLead ((polF (K := K) ℓ b K' e).coeff j) (-expo ℓ b K' e j) (n5_leadI ℓ b K' e j : K) := by
  rw [polF, coeff_C_mul', nPoly]
  split_ifs with hc
  · rw [coeff_C_mul']
    set C := (cN ℓ b e K').toNat with hC
    have hCc : (C : ℤ) = cN ℓ b e K' := Int.toNat_of_nonneg hc
    have hP := (isLead_qPochhammer (n5_lead_qi (K := K)) (by norm_num) C).inv
      (pow_ne_zero _ (neg_ne_zero.2 one_ne_zero))
    have hR := n5_lead_prodP (K := K) (nN e K') C j
    refine ((n5_lead_constH ℓ b K' e).mul (hP.mul hR)).congr rfl ?_ ?_
    · have h2 := n5_choose2 C
      have e1 : ∑ i ∈ range (K' + 1), ((nN e i ^ 2 + (1 - b) * nN e i : ℕ) : ℤ) * (-2) =
          -(2 * ∑ i ∈ range (K' + 1), ((nN e i ^ 2 + (1 - b) * nN e i : ℕ) : ℤ)) := by
        rw [mul_sum, ← sum_neg_distrib]; exact sum_congr rfl fun i _ ↦ by ring
      have e2 : ∑ i ∈ range K', -2 * ((e (i + 1) : ℤ) * cN ℓ b e i) =
          -(2 * ∑ i ∈ range K', (e (i + 1) : ℤ) * cN ℓ b e i) := by
        rw [mul_sum, ← sum_neg_distrib]; exact sum_congr rfl fun i _ ↦ by ring
      rw [e1, e2, expo, ← hCc]
      linear_combination h2
    · rw [prod_boole, n5_leadI, ← hCc]
      by_cases hi : ∀ i ∈ range K', 0 ≤ cN ℓ b e i
      · by_cases hj : 0 ≤ j ∧ j ≤ (C : ℤ)
        · rw [ite_eq_left hi, ite_eq_left hj, ite_eq_left ⟨Int.natCast_nonneg C, hj.1, hj.2, hi⟩,
            show ((C : ℤ) + j).toNat = C + j.toNat by omega, pow_add]
          push_cast
          rw [← inv_pow, inv_neg, inv_one]
          ring
        · rw [ite_eq_right hj, ite_eq_right (show ¬(0 ≤ (C : ℤ) ∧ 0 ≤ j ∧ j ≤ C ∧
            ∀ i ∈ range K', 0 ≤ cN ℓ b e i) from fun h ↦ hj ⟨h.2.1, h.2.2.1⟩)]
          simp
      · rw [ite_eq_right hi, ite_eq_right (show ¬(0 ≤ (C : ℤ) ∧ 0 ≤ j ∧ j ≤ C ∧
            ∀ i ∈ range K', 0 ≤ cN ℓ b e i) from fun h ↦ hi h.2.2.2)]
        simp
  · rw [show ((0 : LaurentPolynomial K⸨X⸩)).coeff j = 0 from rfl, mul_zero, n5_leadI,
      ite_eq_right (fun h ↦ hc h.1)]
    simpa using IsLead.zero (K := K) _

/-! ## The lattice values -/

/-- `2λ_κ`: `0` for `κ = 0`, `1 − 2κ` for `κ ≥ 1`. -/
def n5_lam (κ : ℕ) : ℤ := if κ = 0 then 0 else 1 - 2 * κ

lemma n5_bld_e_zero (c : ℕ) : MockTheta.BlrRadial.bld_e c 0 = 0 := by
  simp [MockTheta.BlrRadial.bld_e, MockTheta.BlrRadial.bld_Gf, MockTheta.BlrRadial.bld_p,
    Polynomial.mul_coeff_zero]

lemma n5_coeff0_uK (h2 : (2 : K) ≠ 0) (κ : ℕ) : PowerSeries.coeff 0 (uK (K := K) κ) = 0 := by
  rcases κ with _ | κ
  · have := (MockTheta.BlrRadial.bld_coeff_Nminus (K := K) h2 0).1
    rw [n5_bld_e_zero] at this
    simp only [uK, map_neg, this]
    simp
  · obtain ⟨g, hg⟩ := dvd_uK (K := K) (κ + 1)
    rw [hg, PowerSeries.coeff_zero_eq_constantCoeff_apply, map_mul, map_pow,
      PowerSeries.constantCoeff_X]
    simp

lemma n5_coeff_uK (h2 : (2 : K) ≠ 0) (κ : ℕ) :
    PowerSeries.coeff (2 * κ) (uK (K := K) κ) = (n5_lam κ : K) / 2 := by
  have key : ∀ κ : ℕ, PowerSeries.coeff (2 * κ) (uK (K := K) κ) = (n5_lam κ : K) / 2 ∧
      PowerSeries.coeff (2 * (κ + 1)) (uK (K := K) (κ + 1)) = (n5_lam (κ + 1) : K) / 2 := by
    intro κ
    induction κ with
    | zero =>
      refine ⟨by simpa [n5_lam] using n5_coeff0_uK h2 0, ?_⟩
      have := (MockTheta.BlrRadial.bld_coeff_Nminus (K := K) h2 0).2
      rw [n5_bld_e_zero] at this
      simp only [uK, map_neg, n5_lam]
      rw [show 2 * (0 + 1) = 0 + 2 by rfl, PowerSeries.coeff_X_pow_mul, this]
      norm_num [neg_div]
    | succ κ ih =>
      refine ⟨ih.2, ?_⟩
      rw [show κ + 1 + 1 = κ + 2 by ring, uK, map_add, PowerSeries.coeff_X_pow_mul',
        PowerSeries.coeff_X_pow_mul', ite_eq_left le_rfl, ite_eq_left (by omega), Nat.sub_self,
        show 2 * (κ + 2) - 2 = 2 * (κ + 1) by omega, ih.2, map_sub, n5_coeff0_uK h2]
      simp only [n5_lam, PowerSeries.coeff_one]
      push_cast
      field_simp
      ring
  exact (key κ).1

/-- A power series `F` with `F = O(Xⁿ)` is `[Xⁿ]F·Xⁿ + …`. -/
lemma n5_isLead_coe (F : K⟦X⟧) (n : ℕ) (hF : ∀ m < n, PowerSeries.coeff m F = 0) :
    IsLead (𝓛 F) n (PowerSeries.coeff n F) := by
  unfold IsLead
  refine v_le_iff_coeff.2 fun m hm ↦ ?_
  rw [HahnSeries.coeff_sub, show (𝓛 F).coeff m = ((F : K⟦X⟧) : K⸨X⸩).coeff m from rfl,
    PowerSeries.coeff_coe]
  split_ifs with h
  · rw [HahnSeries.coeff_single_of_ne (by omega)]; simp
  · rcases eq_or_lt_of_le (show m ≤ n by omega) with rfl | hlt
    · rw [HahnSeries.coeff_single_same, Int.natAbs_natCast, sub_self]
    · rw [hF _ (by omega), HahnSeries.coeff_single_of_ne (by omega), sub_zero]

/-- `u_{−κ} = λ_κQ^κ + …`, `2λ_κ = n5_lam κ`. -/
lemma n5_lead_uK (h2 : (2 : K) ≠ 0) (κ : ℕ) :
    IsLead (𝓛 (uK κ)) (2 * κ : ℕ) ((n5_lam κ : K) / 2) := by
  rw [← n5_coeff_uK h2]
  refine n5_isLead_coe _ _ fun m hm ↦ ?_
  obtain ⟨g, hg⟩ := dvd_uK (K := K) κ
  rw [hg, PowerSeries.coeff_X_pow_mul', ite_eq_right (by omega)]

/-! ## The terms of `F₁` and `F₃` -/

/-- The term of the tuple `e` and `xᵏ` of the rule of `F₁`: `polF·u_{−κ}`. -/
lemma n5_lead_G1 (h2 : (2 : K) ≠ 0) (ℓ K' : ℕ) (e : ℕ → ℕ) (κ : ℕ) :
    IsLead ((polF (K := K) ℓ 0 K' e).coeff κ * 𝓛 (uK κ)) (-expo ℓ 0 K' e κ + 2 * κ)
      ((n5_leadI ℓ 0 K' e κ : K) * ((n5_lam κ : K) / 2)) :=
  ((n5_lead_polF ℓ 0 K' e κ).mul (n5_lead_uK h2 κ)).congr rfl (by push_cast; ring) rfl

/-- The term of the tuple `e` and `xᵏ` of the rule of `F₃`: `−Q^{−κ−1}·polF·u_{−κ−1}`. -/
lemma n5_lead_G3 (h2 : (2 : K) ≠ 0) (ℓ K' : ℕ) (e : ℕ → ℕ) (κ : ℕ) :
    IsLead (-((sL : K⸨X⸩) ^ 2) ^ (-((κ : ℤ) + 1)) * (polF (K := K) ℓ 1 K' e).coeff κ *
      𝓛 (uK (κ + 1))) (-expo ℓ 1 K' e κ)
      (-(n5_leadI ℓ 1 K' e κ : K) * ((n5_lam (κ + 1) : K) / 2)) :=
  ((((n5_lead_zpow n5_lead_Q _).neg).mul (n5_lead_polF ℓ 1 K' e κ)).mul
    (n5_lead_uK h2 (κ + 1))).congr rfl (by push_cast; ring) (by ring)

end MockTheta.N5
