module

public import MockTheta.V92T94b
import Mathlib.Tactic

/-!
# The lattice recursion of v85 for the double sums of Theorem 94 (b) of v92 (formal)

Setting of `MockTheta/V85T86.lean` and `MockTheta/V92T94b.lean`: `K⸨X⸩`, `Q = X⁴`, `Q^{1/4} = X`
(`pp`). We construct a function `Θr` with the rule of v85 on the lattice `ζ = ±Q^{j/2}`
(`n73f_Θr`: `Θr(±1) = ∓½Q^{1/4}` and `Θr(ζ) − ζQ^{−3/4}Θr(ζQ^{−1/2}) = 1`), so that Theorem 94 (b)
applies, and Theorem 86 (c) gives the three-term relation of the double sums
`D_k = Ĝ(−Qᵏ)` (`n73f_Df`): `D_k = 1 − Q^{k−1}D_{k−1} + Q^{k−2}D_{k−2}` for all `k ∈ ℤ`.
-/

@[expose] public section

open Finset PowerSeries Filter WithZero
open scoped QTheory LaurentSeries

noncomputable section

namespace MockTheta.N73

open MockTheta.Theorem31 MockTheta.V85 MockTheta.V92

variable {K : Type*} [Field K]

/-- The values of `Θr` at `εQ^{n/2}`, `n ≥ 0`, by the rule upwards. -/
def n73f_thU (ε : K⸨X⸩) : ℕ → K⸨X⸩
  | 0 => -(ε * pp / 2)
  | n + 1 => 1 + ε * (pp : K⸨X⸩) ^ (2 * ((n : ℤ) + 1) - 3) * n73f_thU ε n

/-- The values of `Θr` at `εQ^{−n/2}`, `n ≥ 0`, by the rule downwards. -/
def n73f_thD (ε : K⸨X⸩) : ℕ → K⸨X⸩
  | 0 => -(ε * pp / 2)
  | n + 1 => (n73f_thD ε n - 1) / (ε * (pp : K⸨X⸩) ^ (2 * (-(n : ℤ)) - 3))

/-- The values of `Θr` at `εQ^{j/2}`, `j ∈ ℤ`. -/
def n73f_th (ε : K⸨X⸩) : ℤ → K⸨X⸩
  | Int.ofNat n => n73f_thU ε n
  | Int.negSucc n => n73f_thD ε (n + 1)

lemma n73f_th_rec {ε : K⸨X⸩} (hε : ε ≠ 0) (j : ℤ) :
    n73f_th ε j = 1 + ε * (pp : K⸨X⸩) ^ (2 * j - 3) * n73f_th ε (j - 1) := by
  have hp := pp_ne_zero (K := K)
  rcases j with (_ | n) | n
  · change n73f_thU ε 0 = 1 + ε * (pp : K⸨X⸩) ^ (2 * ((0 : ℕ) : ℤ) - 3) * n73f_thD ε 1
    simp only [n73f_thD, n73f_thU, Nat.cast_zero, neg_zero, mul_zero]
    have : ε * (pp : K⸨X⸩) ^ ((0 : ℤ) - 3) ≠ 0 := mul_ne_zero hε (zpow_ne_zero _ hp)
    field_simp
    ring
  · change n73f_thU ε (n + 1) = 1 + ε * (pp : K⸨X⸩) ^ (2 * (((n + 1 : ℕ) : ℤ)) - 3) *
      n73f_th ε ((((n + 1 : ℕ) : ℤ)) - 1)
    rw [show (((n + 1 : ℕ) : ℤ)) - 1 = Int.ofNat n by rw [Int.ofNat_eq_natCast]; push_cast; ring]
    simp only [n73f_thU, n73f_th]
    push_cast; ring_nf
  · change n73f_thD ε (n + 1) = 1 + ε * (pp : K⸨X⸩) ^ (2 * Int.negSucc n - 3) *
      n73f_th ε (Int.negSucc n - 1)
    rw [show Int.negSucc n - 1 = Int.negSucc (n + 1) by omega]
    simp only [n73f_th, n73f_thD]
    have e : (2 * (-((n + 1 : ℕ) : ℤ)) - 3) = 2 * Int.negSucc n - 3 := by omega
    rw [e]
    have : ε * (pp : K⸨X⸩) ^ (2 * Int.negSucc n - 3) ≠ 0 := mul_ne_zero hε (zpow_ne_zero _ hp)
    field_simp
    ring

/-- `Θr`: on `ζ = c·X^n` (`c ∈ K`) the value at `ε = c`, `j = n/2`. -/
def n73f_Θr (ζ : K⸨X⸩) : K⸨X⸩ := n73f_th (HahnSeries.C ζ.leadingCoeff) (ζ.order / 2)

lemma n73f_pp_zpow (m : ℤ) : (pp : K⸨X⸩) ^ m = HahnSeries.single m 1 := by
  rcases Int.eq_nat_or_neg m with ⟨a, rfl | rfl⟩
  · rw [zpow_natCast, pp, HahnSeries.single_pow, one_pow, nsmul_eq_mul, mul_one]
  · rw [zpow_neg, zpow_natCast, pp, HahnSeries.single_pow, one_pow, nsmul_eq_mul, mul_one]
    refine inv_eq_of_mul_eq_one_right ?_
    rw [HahnSeries.single_mul_single, one_mul, add_neg_cancel]; rfl

lemma n73f_C_mul_pp (c : K) (m : ℤ) :
    HahnSeries.C c * (pp : K⸨X⸩) ^ m = HahnSeries.single m c := by
  rw [n73f_pp_zpow, HahnSeries.C_apply, HahnSeries.single_mul_single, zero_add, mul_one]

lemma n73f_Θr_lat {c : K} (hc : c ≠ 0) (j : ℤ) :
    n73f_Θr (HahnSeries.C c * (pp : K⸨X⸩) ^ (2 * j)) = n73f_th (HahnSeries.C c) j := by
  rw [n73f_Θr, n73f_C_mul_pp, HahnSeries.leadingCoeff_of_single, HahnSeries.order_single hc]
  congr 1; omega

/-- The lattice `{±Q^{j/2}}`. -/
def n73f_Lam : Set K⸨X⸩ :=
  {ζ | ∃ c : K, (c = 1 ∨ c = -1) ∧ ∃ j : ℤ, ζ = HahnSeries.C c * (pp : K⸨X⸩) ^ (2 * j)}

lemma n73f_Θr_rule {ζ : K⸨X⸩} (hζ : ζ ∈ n73f_Lam) :
    n73f_Θr ζ - ve_a3 * ζ * n73f_Θr (ve_b * ζ) = 1 := by
  obtain ⟨c, hc, j, rfl⟩ := hζ
  have hc0 : c ≠ 0 := by rcases hc with rfl | rfl <;> simp
  have hC : (HahnSeries.C c : K⸨X⸩) ≠ 0 := by
    intro h; exact hc0 (HahnSeries.C_injective (h.trans (map_zero _).symm))
  have hb := ve_b_lp (HahnSeries.C c : K⸨X⸩) j
  simp only [ve_lp] at hb
  rw [hb, n73f_Θr_lat hc0, n73f_Θr_lat hc0, n73f_th_rec hC j]
  have hp := pp_ne_zero (K := K)
  simp only [ve_a3, inv_pow]
  rw [show 2 * j - 3 = 2 * j + -((3 : ℕ) : ℤ) by push_cast; ring, zpow_add₀ hp, zpow_neg,
    zpow_natCast]
  ring

lemma n73f_Θr_one : n73f_Θr (1 : K⸨X⸩) = -(pp / 2) := by
  have h := n73f_Θr_lat (K := K) one_ne_zero 0
  simp only [map_one, mul_zero, zpow_zero, mul_one] at h
  rw [h]
  change n73f_thU 1 0 = _
  simp [n73f_thU]

lemma n73f_Θr_neg_one : n73f_Θr (-1 : K⸨X⸩) = pp / 2 := by
  have h := n73f_Θr_lat (K := K) (neg_ne_zero.2 one_ne_zero) 0
  simp only [map_neg, map_one, mul_zero, zpow_zero, mul_one] at h
  rw [h]
  change n73f_thU (-1) 0 = _
  simp [n73f_thU]
  ring

/-- `Ĝ(−Qᵏ)` as the double sums of Theorem 94 (b) of v92 (`k ≥ 0` and `k < 0`). -/
def n73f_Df (k : ℤ) : K⸨X⸩ :=
  if 0 ≤ k then
    ve_E / 2 * ∑' a : ℕ,
      ((∑' b : ℤ, if (a : ℤ) + 1 ≤ b then ve_Zk k ((a : ℤ) + 1) b else 0) +
        ∑' b : ℤ, if (a : ℤ) + 1 + 1 - 2 * k ≤ b then ve_Zk k ((a : ℤ) + 1) b else 0)
  else
    ve_E * ∑' a : ℕ, (∑' b : ℤ, if (a : ℤ) + 1 ≤ b then ve_Zk k ((a : ℤ) + 1) b else 0) -
      ve_E / 2 * ∑' a : ℤ, ∑ i ∈ range (1 - 2 * k).toNat, ve_Zk k a (a + i)

lemma n73f_rule_hyp (_hK : (2 : K) ≠ 0) : ∀ j : ℤ, ∀ ε ∈ ({1, -1} : Set K⸨X⸩),
    n73f_Θr (ε * pp ^ (2 * j)) - ve_a3 * (ε * pp ^ (2 * j)) *
      n73f_Θr (ve_b * (ε * pp ^ (2 * j))) = 1 := by
  intro j ε hε
  refine n73f_Θr_rule ?_
  rcases hε with rfl | rfl
  · exact ⟨1, Or.inl rfl, j, by simp⟩
  · exact ⟨-1, Or.inr rfl, j, by simp⟩

/-- `Ĝ(−Qᵏ)` with this `Θr` is the double sum `n73f_Df k` (Theorem 94 (b)). -/
lemma n73f_Ghat_eq (hK : (2 : K) ≠ 0) (k : ℤ) :
    ve_Ghat n73f_Θr ((pp : K⸨X⸩) ^ (2 * k)) = n73f_Df k := by
  have h94 := theorem94_b hK n73f_Θr n73f_Θr_one n73f_Θr_neg_one (n73f_rule_hyp hK)
    (ε := 1) (by simp)
  rcases le_or_gt 0 k with hk | hk
  · obtain ⟨n, rfl⟩ := Int.eq_ofNat_of_zero_le hk
    have := h94.1 n
    rw [one_mul] at this
    rw [this, n73f_Df, ite_eq_left hk]
  · obtain ⟨j, hj⟩ : ∃ j : ℕ, k = -((j : ℤ) + 1) := ⟨(-k - 1).toNat, by omega⟩
    have := h94.2 j
    rw [one_mul] at this
    rw [n73f_Df, ite_eq_right (not_le.2 hk), hj, this,
      show ((1 : ℤ) - 2 * -((j : ℤ) + 1)).toNat = 2 * j + 3 by omega]

/-- **The lattice recursion** of v85 for the double sums: `D_k = 1 − Q^{k−1}D_{k−1} +
Q^{k−2}D_{k−2}` for all `k ∈ ℤ` (Theorem 86 (c) of v85 with Theorem 94 (b) of v92). -/
theorem n73f_Df_rec (hK : (2 : K) ≠ 0) (k : ℤ) :
    (n73f_Df k : K⸨X⸩) = 1 - (ve_Q : K⸨X⸩) ^ (k - 1) * n73f_Df (k - 1) +
      (ve_Q : K⸨X⸩) ^ (k - 2) * n73f_Df (k - 2) := by
  have hp := pp_ne_zero (K := K)
  have hΛneg : ∀ ζ ∈ (n73f_Lam : Set K⸨X⸩), -ζ ∈ n73f_Lam := by
    rintro ζ ⟨c, hc, j, rfl⟩
    refine ⟨-c, ?_, j, by simp⟩
    rcases hc with rfl | rfl <;> simp
  have hΛsh : ∀ ζ ∈ (n73f_Lam : Set K⸨X⸩), ve_b * ζ ∈ n73f_Lam := by
    rintro ζ ⟨c, hc, j, rfl⟩
    refine ⟨c, hc, j - 1, ?_⟩
    have := ve_b_lp (HahnSeries.C c : K⸨X⸩) j
    simpa only [ve_lp] using this
  have hmem : (pp : K⸨X⸩) ^ (2 * k) ∈ (n73f_Lam : Set K⸨X⸩) := ⟨1, Or.inl rfl, k, by simp⟩
  have h := theorem86_c hK n73f_Lam hΛneg hΛsh n73f_Θr (fun ζ hζ ↦ n73f_Θr_rule hζ) hmem
  have e1 : ve_b * (pp : K⸨X⸩) ^ (2 * k) = pp ^ (2 * (k - 1)) := by
    have := ve_b_lp (1 : K⸨X⸩) k; simpa only [ve_lp, one_mul] using this
  have e2 : ve_b * (pp : K⸨X⸩) ^ (2 * (k - 1)) = pp ^ (2 * (k - 2)) := by
    have := ve_b_lp (1 : K⸨X⸩) (k - 1)
    simpa only [ve_lp, one_mul, show k - 1 - 1 = k - 2 by ring] using this
  rw [e1, e2, n73f_Ghat_eq hK, n73f_Ghat_eq hK, n73f_Ghat_eq hK] at h
  refine h.trans ?_
  have hQ : (ve_Q : K⸨X⸩) ≠ 0 := pow_ne_zero _ hp
  have esq : ((pp : K⸨X⸩) ^ (2 * k)) ^ 2 = ve_Q ^ k := by
    rw [ve_Q_zpow, ← zpow_natCast, ← zpow_mul]; congr 1; push_cast; ring
  rw [esq, zpow_sub₀ hQ, zpow_sub₀ hQ]
  field_simp
  ring

end MockTheta.N73
