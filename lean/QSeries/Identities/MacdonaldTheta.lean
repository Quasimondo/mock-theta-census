module

public import QSeries.Identities.MacdonaldQP
public import RogersRamanujan.NumberTheory.QTheory.JacobiTripleProduct.Basic
public import QSeries.Identities.Theta
import Mathlib.Tactic

/-!
# Theta functions of a monomial, and their quasi-periodicity

For `r ≥ 1`, `0 ≤ j ≤ r`, `ε ∈ Kˣ` and `v ∈ ℤⁿ` let `a = ε p^j x^v` and `b = ε⁻¹ p^{r−j} x^{−v}`,
so that `ab = p^r`. The Jacobi triple product gives
`(p^r; p^r)∞ (a; p^r)∞ (b; p^r)∞ = Σ_k (−ε)^k p^{r k(k−1)/2 + jk} x^{kv}` (`hasSum_thq`). If
`vᵢ = t r`, this is quasi-periodic in `xᵢ` with quasi-period `N = t vᵢ` (`isQP_thq`).
-/

@[expose] public section

open PowerSeries Finset Filter Topology
open scoped PowerSeries.DiscreteTopology LaurentSeries QTheory

namespace QSeries.Macdonald

variable {n : ℕ} {K : Type*} [CommRing K]

/-- The exponent `r k(k−1)/2 + jk`. -/
def tE (r j : ℕ) (k : ℤ) : ℤ := r * (k * (k - 1) / 2) + j * k

lemma two_mul_half (k : ℤ) : 2 * (k * (k - 1) / 2) = k * (k - 1) :=
  Int.two_mul_ediv_two_of_even (Int.even_mul_pred_self k)

lemma tE_nonneg {r j : ℕ} (hj : j ≤ r) (k : ℤ) : 0 ≤ tE r j k := by
  have h := two_mul_half k
  have hr : (0 : ℤ) ≤ r := by positivity
  have hj0 : (0 : ℤ) ≤ j := by positivity
  have hjr : (j : ℤ) ≤ r := by exact_mod_cast hj
  have : (0 : ℤ) ≤ 2 * tE r j k := by
    rw [tE, mul_add, mul_left_comm, h]
    rcases le_or_gt 0 k with hk | hk
    · have : 0 ≤ k * (k - 1) := by
        rcases (show k = 0 ∨ 1 ≤ k by omega) with h0 | h1
        · simp [h0]
        · exact mul_nonneg hk (by linarith)
      nlinarith [mul_nonneg hr this, mul_nonneg hj0 hk]
    · have : 0 ≤ k * (k + 1) := mul_nonneg_of_nonpos_of_nonpos hk.le (by omega)
      nlinarith [mul_nonneg hr this, mul_nonneg (sub_nonneg.2 hjr) (show 0 ≤ -k by omega)]
  linarith

/-- The coefficient `(−ε)^k p^{r k(k−1)/2 + jk}`. -/
noncomputable def tc (r j : ℕ) (ε : Kˣ) (k : ℤ) : K⟦X⟧ :=
  C (((-ε) ^ k : Kˣ) : K) * X ^ (tE r j k).toNat

/-- `a = ε p^j x^v`. -/
noncomputable def ta (j : ℕ) (ε : Kˣ) (v : Fin n → ℤ) : MS n K :=
  sc (C (ε : K) * X ^ j) * xm v

/-- `b = ε⁻¹ p^{r−j} x^{−v}`. -/
noncomputable def tb (r j : ℕ) (ε : Kˣ) (v : Fin n → ℤ) : MS n K :=
  sc (C ((ε⁻¹ : Kˣ) : K) * X ^ (r - j)) * xm (-v)

/-- `(p^r; p^r)∞ (a; p^r)∞ (b; p^r)∞`. -/
noncomputable def thq (r j : ℕ) (ε : Kˣ) (v : Fin n → ℤ) : MS n K :=
  ((X : MS n K) ^ r; X ^ r)_∞ * (ta j ε v; X ^ r)_∞ * (tb r j ε v; X ^ r)_∞

lemma sc_X : (sc (X : K⟦X⟧) : MS n K) = X := PowerSeries.map_X _

lemma xm_nsmul (v : Fin n → ℤ) (m : ℕ) : (xm v : MS n K) ^ m = xm ((m : ℤ) • v) := by
  induction m with
  | zero => simp [xm_zero]
  | succ m ih => rw [pow_succ, ih, ← xm_add]; congr 1; push_cast; rw [add_smul, one_smul]

lemma half_nat (m : ℕ) : (m : ℤ) * (m - 1) / 2 = m.choose 2 := by
  have h2 := two_mul_half (m : ℤ)
  have hc : ((m + 2 * m.choose 2 : ℕ) : ℤ) = ((m ^ 2 : ℕ) : ℤ) := by
    rw [QSeries.Identities.add_two_mul_choose_two]
  push_cast at hc
  have : (m : ℤ) * (m - 1) = m ^ 2 - m := by ring
  linarith

lemma tE_nat (r j m : ℕ) : (tE r j m).toNat = j * m + r * m.choose 2 := by
  rw [tE, half_nat]
  omega

lemma tE_negSucc {r j : ℕ} (hj : j ≤ r) (m : ℕ) :
    (tE r j (Int.negSucc m)).toNat = (r - j) * (m + 1) + r * (m + 1).choose 2 := by
  have e : (Int.negSucc m) * (Int.negSucc m - 1) = ((m + 1 : ℕ) : ℤ) * ((m + 1 : ℕ) - 1) +
      2 * ((m + 1 : ℕ) : ℤ) := by rw [Int.negSucc_eq]; push_cast; ring
  have h1 := two_mul_half (Int.negSucc m)
  have h2 := two_mul_half ((m + 1 : ℕ) : ℤ)
  rw [half_nat] at h2
  have h3 : Int.negSucc m * (Int.negSucc m - 1) / 2 = ((m + 1).choose 2 : ℤ) + (m + 1) := by
    push_cast at h2 e ⊢; linarith
  rw [tE, h3, Int.negSucc_eq]
  have : (j : ℤ) ≤ r := by exact_mod_cast hj
  zify [hj]
  rw [Int.toNat_of_nonneg (by nlinarith)]
  ring

theorem hasSum_thq [Nontrivial K] {r j : ℕ} (hr : 0 < r) (hj : j ≤ r) (ε : Kˣ) (v : Fin n → ℤ) :
    HasSum (fun k : ℤ ↦ sc (tc r j ε k) * xm (k • v)) (thq r j ε v : MS n K) := by
  have hq : IsTopologicallyNilpotent ((X : MS n K) ^ r) :=
    (PowerSeries.DiscreteTopology.isTopologicallyNilpotent_X_pow r).2 hr.ne'
  have hab : ta j ε v * tb r j ε v = (X : MS n K) ^ r := by
    rw [ta, tb, mul_mul_mul_comm, ← map_mul, ← xm_add, add_neg_cancel, xm_zero, mul_one,
      mul_mul_mul_comm, ← map_mul, Units.mul_inv, map_one, one_mul, ← pow_add,
      Nat.add_sub_cancel' hj, map_pow, sc_X]
  rw [thq]
  convert jacobi_triple_product_hasSum' hq hab using 1
  funext k
  have hs : ∀ (c : K⟦X⟧) (w : Fin n → ℤ) (m : ℕ),
      (sc c * xm w : MS n K) ^ m = sc (c ^ m) * xm ((m : ℤ) • w) := by
    intro c w m; rw [mul_pow, map_pow, xm_nsmul]
  have hX : ((X : MS n K) ^ r) = sc (X ^ r) := by rw [map_pow, sc_X]
  have hu : ∀ m : ℕ, (((-ε) ^ Int.negSucc m : Kˣ) : K) = (-((ε⁻¹ : Kˣ) : K)) ^ (m + 1) := by
    intro m
    rw [zpow_negSucc, ← inv_pow, Units.val_pow_eq_pow_val]
    congr 1
  rcases k with m | m
  · simp only [Int.ofNat_eq_natCast]
    rw [abPow_nat, ta, ← neg_mul, ← map_neg, hs, hX, ← map_pow, mul_right_comm, ← map_mul,
      Int.natAbs_natCast, tc, tE_nat]
    congr 2
    rw [show (-(C (ε : K) * X ^ j) : K⟦X⟧) = C (-(ε : K)) * X ^ j by rw [map_neg, neg_mul],
      mul_pow, ← map_pow, ← pow_mul, ← pow_mul, mul_assoc, ← pow_add,
      zpow_natCast, Units.val_pow_eq_pow_val, Units.val_neg]
  · rw [abPow, tb, ← neg_mul, ← map_neg, hs, hX, ← map_pow, mul_right_comm, ← map_mul, tc,
      tE_negSucc hj]
    have : Int.natAbs (Int.negSucc m) = m + 1 := rfl
    rw [this]
    congr 2
    · rw [show (-(C ((ε⁻¹ : Kˣ) : K) * X ^ (r - j)) : K⟦X⟧) =
          C (-((ε⁻¹ : Kˣ) : K)) * X ^ (r - j) by rw [map_neg, neg_mul],
        mul_pow, ← map_pow, ← pow_mul, ← pow_mul, mul_assoc, ← pow_add, hu]
    · rw [Int.negSucc_eq]; push_cast; rw [smul_neg, neg_smul]


lemma ofP_tc {r j : ℕ} (hj : j ≤ r) (ε : Kˣ) (k : ℤ) :
    ofP (tc r j ε k) = ofP (C (((-ε) ^ k : Kˣ) : K)) * pz (tE r j k) := by
  rw [tc, map_mul, ofP_X_pow, Int.toNat_of_nonneg (tE_nonneg hj k)]

variable [Nontrivial K]

lemma hasSum_ac_thq {r j : ℕ} (hr : 0 < r) (hj : j ≤ r) (ε : Kˣ) (v l : Fin n → ℤ) :
    HasSum (fun k : ℤ ↦ if l = k • v then tc r j ε k else 0) (ac l (thq r j ε v : MS n K)) := by
  convert hasSum_ac_of (hasSum_thq hr hj ε v) l using 1
  funext k
  rw [ac_sc_mul, ac_xm, mul_ite, mul_one, mul_zero]

theorem ac_thq_smul {r j : ℕ} (hr : 0 < r) (hj : j ≤ r) (ε : Kˣ) {v : Fin n → ℤ} (hv : v ≠ 0)
    (k : ℤ) : ac (k • v) (thq r j ε v : MS n K) = tc r j ε k := by
  refine ((hasSum_ac_thq hr hj ε v (k • v)).unique ?_)
  convert hasSum_ite_eq k (tc r j ε k) using 1
  funext k'
  simp only [(smul_left_injective ℤ hv).eq_iff]
  split_ifs with h1 h2 h2 <;> simp_all

theorem ac_thq_of_notMem {r j : ℕ} (hr : 0 < r) (hj : j ≤ r) (ε : Kˣ) {v l : Fin n → ℤ}
    (hl : ∀ k : ℤ, l ≠ k • v) : ac l (thq r j ε v : MS n K) = 0 := by
  refine ((hasSum_ac_thq hr hj ε v l).unique ?_)
  convert hasSum_zero using 1
  funext k
  exact ite_eq_right_iff.2 fun h ↦ (hl k h).elim

/-- The quasi-periodicity of `thq` in `xᵢ` when `vᵢ = t r`. -/
theorem isQP_thq {r j : ℕ} (hr : 0 < r) (hj : j ≤ r) (ε : Kˣ) {v : Fin n → ℤ} (hv : v ≠ 0)
    (i : Fin n) (t : ℤ) (hvi : v i = t * r) :
    IsQP i (t * v i) ((t * v i) • Pi.single i 1 - t • v)
      (ofP (C (((-ε) ^ (-t) : Kˣ) : K)) * pz (-(r * (t * (t - 1) / 2) + j * t)))
      (thq r j ε v : MS n K) := by
  intro l
  rw [show l + (t * v i) • Pi.single i 1 - ((t * v i) • Pi.single i 1 - t • v) = l + t • v by
    abel]
  by_cases h : ∃ k : ℤ, l = k • v
  · obtain ⟨k, rfl⟩ := h
    rw [← add_smul, ac_thq_smul hr hj ε hv, ac_thq_smul hr hj ε hv, ofP_tc hj, ofP_tc hj,
      Pi.smul_apply, smul_eq_mul, hvi]
    have hu : (((-ε) ^ k : Kˣ) : K) = (((-ε) ^ (-t) : Kˣ) : K) * (((-ε) ^ (k + t) : Kˣ) : K) := by
      rw [← Units.val_mul, ← zpow_add]; congr 2; ring
    have he : k * (t * r) + tE r j k = -(r * (t * (t - 1) / 2) + j * t) + tE r j (k + t) := by
      have h1 := two_mul_half k
      have h2 := two_mul_half t
      have h3 := two_mul_half (k + t)
      have : k * t + k * (k - 1) / 2 + t * (t - 1) / 2 = (k + t) * (k + t - 1) / 2 := by
        nlinarith
      rw [tE, tE]
      linear_combination (r : ℤ) * this
    rw [hu, map_mul C, map_mul ofP, show ∀ A B : K⸨X⸩, pz (k * (t * r)) * (A * B * pz (tE r j k)) =
      A * B * pz (k * (t * r) + tE r j k) from fun A B ↦ by rw [pz_add]; ring, he, pz_add]
    ring
  · simp only [not_exists] at h
    rw [ac_thq_of_notMem hr hj ε h, ac_thq_of_notMem hr hj ε fun k hk ↦ h (k - t) (by
      rw [sub_smul, ← hk, add_sub_cancel_right]), map_zero, mul_zero, mul_zero]

end QSeries.Macdonald
