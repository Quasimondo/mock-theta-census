module

public import MockTheta.LemmaP135
import Mathlib.Tactic

/-!
# Lemma P135 (iv) (v151): the order of `Y_κ(r, ρ)`

`ord_s Y_κ(r, ρ) ≥ κ − |r| − 5k − 2` (in the text: `ord_Q ≥ (κ − |r| − 5k − 2)/2`). The proof is
that of the text, with `(Q)_κ` in place of `(Q)_∞` (both are units): since the sum of the weights
`Q^{a_j} − Q^{a′_j}` over the symmetric window is `0`,
`(Q)_κ·Y_κ = Σ_j Q^{a_j}((Q)_κ[κ; m₁] − 1) − Σ_j Q^{a′_j}((Q)_κ[κ; m₂] − 1)`, and
`(Q)_κ[κ; m] = (Q^{m+1}; Q)_{κ−m}(Q^{κ−m+1}; Q)_m ≡ 1 mod Q^{min(m, κ−m)+1}`.
-/

@[expose] public section

open Finset PowerSeries
open scoped QTheory

namespace MockTheta.RS

open MockTheta.ZS

variable {K : Type*} [Field K]

/-- `d ∣ a ⇒ d ∣ (a; q)_n − 1`. -/
lemma dvd_poch_sub_one {R : Type*} [CommRing R] {d a : R} (q : R) (h : d ∣ a) (n : ℕ) :
    d ∣ (a; q)_n - 1 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [qPochhammer_succ', show (a; q)_n * (1 - a * q ^ n) - 1 =
      ((a; q)_n - 1) * (1 - a * q ^ n) - a * q ^ n by ring]
    exact dvd_sub (dvd_mul_of_dvd_left ih _) (dvd_mul_of_dvd_left h _)

lemma poch_ne_zero' (n : ℕ) : ((X : K⟦X⟧) ^ 2; X ^ 2)_n ≠ 0 := fun h ↦ by
  have := poch_mul_Pinv (K := K) n; rw [h, zero_mul] at this; exact zero_ne_one this

/-- `(Q)_κ·[κ; m] = (Q^{m+1}; Q)_{κ−m}·(Q^{κ−m+1}; Q)_m`. -/
lemma poch_mul_qChoose (κ m : ℕ) (hm : m ≤ κ) :
    ((X : K⟦X⟧) ^ 2; X ^ 2)_κ * qChoose (X ^ 2) κ m =
      ((X ^ 2) ^ (m + 1); X ^ 2)_(κ - m) * ((X ^ 2) ^ (κ - m + 1); X ^ 2)_m := by
  set q : K⟦X⟧ := X ^ 2
  have h1 : (q; q)_κ = (q; q)_m * (q ^ (m + 1); q)_(κ - m) := by
    rw [show (q; q)_κ = (q; q)_(m + (κ - m)) by congr 1; omega, qPochhammer_add' m (κ - m),
      ← pow_succ']
  have h2 : (q; q)_κ = (q; q)_(κ - m) * (q ^ (κ - m + 1); q)_m := by
    rw [show (q; q)_κ = (q; q)_((κ - m) + m) by congr 1; omega, qPochhammer_add' (κ - m) m,
      ← pow_succ']
  have h3 := qChoose_mul_qPochhammer_mul_qPochhammer (q := q) hm
  have hne : (q; q)_m * (q; q)_(κ - m) ≠ 0 := mul_ne_zero (poch_ne_zero' m) (poch_ne_zero' _)
  refine mul_left_cancel₀ hne ?_
  calc (q; q)_m * (q; q)_(κ - m) * ((q; q)_κ * qChoose q κ m)
      = (q; q)_κ * (qChoose q κ m * (q; q)_m * (q; q)_(κ - m)) := by ring
    _ = (q; q)_κ * (q; q)_κ := by rw [h3]
    _ = _ := by nth_rewrite 1 [h1]; rw [h2]; ring

/-- `(Q)_κ·[κ; m] ≡ 1 mod Q^{min(m, κ−m)+1}`. -/
lemma dvd_poch_qChoose (κ m : ℕ) (hm : m ≤ κ) :
    (X : K⟦X⟧) ^ (2 * (min m (κ - m) + 1)) ∣
      ((X : K⟦X⟧) ^ 2; X ^ 2)_κ * qChoose (X ^ 2) κ m - 1 := by
  rw [poch_mul_qChoose κ m hm]
  set D : K⟦X⟧ := X ^ (2 * (min m (κ - m) + 1))
  have hu : D ∣ ((X ^ 2) ^ (m + 1); (X : K⟦X⟧) ^ 2)_(κ - m) - 1 :=
    dvd_poch_sub_one _ (by rw [← pow_mul]; exact pow_dvd_pow _ (by omega)) _
  have hv : D ∣ ((X ^ 2) ^ (κ - m + 1); (X : K⟦X⟧) ^ 2)_m - 1 :=
    dvd_poch_sub_one _ (by rw [← pow_mul]; exact pow_dvd_pow _ (by omega)) _
  rw [show ((X ^ 2) ^ (m + 1); (X : K⟦X⟧) ^ 2)_(κ - m) * ((X ^ 2) ^ (κ - m + 1); X ^ 2)_m - 1 =
    (((X ^ 2) ^ (m + 1); X ^ 2)_(κ - m) - 1) * ((X ^ 2) ^ (κ - m + 1); X ^ 2)_m +
      (((X ^ 2) ^ (κ - m + 1); X ^ 2)_m - 1) by ring]
  exact dvd_add (dvd_mul_of_dvd_left hu _) hv

lemma quad_bound1 (k : ℕ) (a : ℤ) (ha : 0 ≤ a) : -(k : ℤ) ≤ (k + 1) * a ^ 2 - (2 * k + 1) * a := by
  rcases eq_or_lt_of_le ha with h | h
  · subst h; simp
  · nlinarith [sq_nonneg (a - 1)]

lemma quad_bound2 (k : ℕ) (a : ℤ) :
    0 ≤ (k + 1) * a ^ 2 - (2 * k + 1) * a + (2 * k + 1) := by
  nlinarith [sq_nonneg (a - 1)]

/-- One term: `Q^{a}((Q)_κ[κ; (κ + t)/2] − 1)` has order at least `κ − |r| − 5k − 2`. -/
lemma dvd_term (k κ : ℕ) (r ρ j : ℤ) (hρ : |ρ| ≤ k)
    (hp : ((κ : ℤ) + (ρ - r - 2 * (k + 1) * j)) % 2 = 0) :
    (X : K⟦X⟧) ^ ((κ : ℤ) - |r| - 5 * k - 2).toNat ∣ X ^ (2 * (aE k ρ j).toNat) *
      (((X : K⟦X⟧) ^ 2; X ^ 2)_κ * gb κ (ρ - r - 2 * (k + 1) * j) - 1) := by
  set t : ℤ := ρ - r - 2 * (k + 1) * j with ht
  have hA : (k + 1) * j ^ 2 - k * |j| ≤ aE k ρ j := by
    have h1 : ρ * j ≤ k * |j| := by
      calc ρ * j ≤ |ρ * j| := le_abs_self _
        _ = |ρ| * |j| := abs_mul _ _
        _ ≤ k * |j| := mul_le_mul_of_nonneg_right hρ (abs_nonneg _)
    rw [aE]; linarith
  have hT : |t| ≤ |r| + k + 2 * (k + 1) * |j| := by
    have := abs_sub (ρ - r) (2 * (k + 1) * j)
    have h2 := abs_sub ρ r
    rw [abs_mul, abs_of_pos (by positivity : (0 : ℤ) < 2 * (k + 1))] at this
    rw [ht]; linarith
  have hj2 : j ^ 2 = |j| ^ 2 := (sq_abs j).symm
  clear_value t
  have ha0 : 0 ≤ aE k ρ j := le_trans (abs_nonneg j) (aE_nonneg k ρ j hρ)
  by_cases hin : |t| ≤ κ
  · obtain ⟨m, hm2⟩ : ∃ m : ℕ, (m : ℤ) = ((κ : ℤ) + t) / 2 :=
      ⟨(((κ : ℤ) + t) / 2).toNat, Int.toNat_of_nonneg (by rw [abs_le] at hin; omega)⟩
    have hmk : m ≤ κ := by rw [abs_le] at hin; omega
    have hgb : gb κ t = qChoose ((X : K⟦X⟧) ^ 2) κ m := by
      simp only [gb, gbq, hp, hin, and_self, ↓reduceIte]
      congr 1; omega
    rw [hgb]
    have hd := mul_dvd_mul (dvd_refl ((X : K⟦X⟧) ^ (2 * (aE k ρ j).toNat)))
      (dvd_poch_qChoose (K := K) κ m hmk)
    rw [← pow_add] at hd
    refine dvd_trans (pow_dvd_pow _ ?_) hd
    have hmin : ((min m (κ - m) : ℕ) : ℤ) = ((κ : ℤ) - |t|) / 2 := by
      have htm : t = 2 * (m : ℤ) - κ := by omega
      rcases le_total m (κ - m) with h | h
      · rw [min_eq_left h]
        have : |t| = κ - 2 * (m : ℤ) := by rw [abs_of_nonpos (by omega)]; omega
        rw [this]; omega
      · rw [min_eq_right h]
        have : |t| = 2 * (m : ℤ) - κ := by rw [abs_of_nonneg (by omega)]; omega
        rw [this]; omega
    have hq1 := quad_bound1 k |j| (abs_nonneg j)
    suffices h : (κ : ℤ) - |r| - 5 * k - 2 ≤
        2 * aE k ρ j + 2 * ((min m (κ - m) + 1 : ℕ) : ℤ) by
      have := Int.toNat_of_nonneg ha0
      generalize min m (κ - m) = M at h ⊢
      omega
    rw [Nat.cast_add, hmin, Nat.cast_one]
    rw [hj2] at hA
    have : 2 * (((κ : ℤ) - |t|) / 2) ≥ (κ : ℤ) - |t| - 1 := by omega
    nlinarith
  · have hgb : gb κ t = (0 : K⟦X⟧) := by
      simp only [gb, gbq, show ¬ (((κ : ℤ) + t) % 2 = 0 ∧ |t| ≤ κ) from fun h ↦ hin h.2,
        ↓reduceIte]
    rw [hgb, mul_zero, zero_sub, mul_neg, mul_one, dvd_neg]
    refine pow_dvd_pow _ ?_
    have hq2 := quad_bound2 k |j|
    rw [hj2] at hA
    have := Int.toNat_of_nonneg ha0
    have : (κ : ℤ) - |r| - 5 * k - 2 ≤ 2 * aE k ρ j := by nlinarith
    omega

/-- **Lemma P135 (iv)** (v151), the bound: `ord Y_κ(r, ρ) ≥ (κ − |r| − 5k − 2)/2` in `Q`.

Scope: in `K[[s]]` (`Q = s²`), `K` any field, every `k`, `κ`, every integer `r` and every
`|ρ| ≤ k` (the text has `1 ≤ ρ ≤ k`); stated as `s^{κ−|r|−5k−2} ∣ Y_κ(r, ρ)` (`toNat` of the
exponent). The proof is that of the text with `(Q)_κ` in place of `(Q)_∞`. The convergence of
`𝒳_{r,ρ}` and the statements about it are in `lemmaP135_iv_whole` (`K157U.lean`).

[formalises: v151 Lemma P135 (iv, the bound)] -/
theorem lemmaP135_iv (k κ : ℕ) (r ρ : ℤ) (hρ : |ρ| ≤ k) :
    (X : K⟦X⟧) ^ ((κ : ℤ) - |r| - 5 * k - 2).toNat ∣ Y k κ r ρ := by
  set n : ℕ := ((κ : ℤ) - |r| - 5 * k - 2).toNat
  by_cases hp : ((κ : ℤ) + (ρ - r)) % 2 = 0
  · have hsum : ∑ j ∈ win (κ + r.natAbs + ρ.natAbs), ((X : K⟦X⟧) ^ (2 * (aE k ρ j).toNat) -
        X ^ (2 * (aE k (-ρ) j).toNat)) = 0 := by
      rw [sum_sub_distrib, sub_eq_zero, ← sum_win_neg]
      refine sum_congr rfl fun j _ ↦ ?_
      congr 3; rw [aE, aE]; ring
    have hY : ((X : K⟦X⟧) ^ 2; X ^ 2)_κ * Y k κ r ρ =
        ∑ j ∈ win (κ + r.natAbs + ρ.natAbs), (X ^ (2 * (aE k ρ j).toNat) *
          (((X : K⟦X⟧) ^ 2; X ^ 2)_κ * gb κ (ρ - r - 2 * (k + 1) * j) - 1) -
          X ^ (2 * (aE k (-ρ) j).toNat) *
          (((X : K⟦X⟧) ^ 2; X ^ 2)_κ * gb κ (-ρ - r - 2 * (k + 1) * j) - 1)) := by
      rw [Y, mul_sum, ← sub_zero (∑ j ∈ _, _), ← hsum, ← sum_sub_distrib]
      exact sum_congr rfl fun j _ ↦ by ring
    have hd : (X : K⟦X⟧) ^ n ∣ ((X : K⟦X⟧) ^ 2; X ^ 2)_κ * Y k κ r ρ := by
      rw [hY]
      refine dvd_sum fun j _ ↦ dvd_sub (dvd_term k κ r ρ j hρ ?_) ?_
      · rw [show ρ - r - 2 * (k + 1) * j = (ρ - r) - 2 * ((k + 1) * j) by ring]
        generalize (k + 1 : ℤ) * j = J; omega
      · refine dvd_term (K := K) k κ r (-ρ) j (by rwa [abs_neg]) ?_
        rw [show -ρ - r - 2 * (k + 1) * j = (ρ - r) - 2 * (ρ + (k + 1) * j) by ring]
        generalize ρ + (k + 1 : ℤ) * j = J; omega
    have hu : Y k κ r ρ = Pinv κ * (((X : K⟦X⟧) ^ 2; X ^ 2)_κ * Y k κ r ρ) := by
      rw [← mul_assoc, mul_comm (Pinv κ), poch_mul_Pinv, one_mul]
    rw [hu]; exact dvd_mul_of_dvd_right hd _
  · have h0 : Y k κ r ρ = (0 : K⟦X⟧) := by
      rw [Y]
      refine sum_eq_zero fun j _ ↦ ?_
      have e1 : ¬ (((κ : ℤ) + (ρ - r - 2 * (k + 1) * j)) % 2 = 0 ∧
          |ρ - r - 2 * (k + 1) * j| ≤ κ) := by
        rw [show ρ - r - 2 * (k + 1) * j = (ρ - r) - 2 * ((k + 1) * j) by ring]
        generalize (k + 1 : ℤ) * j = J; omega
      have e2 : ¬ (((κ : ℤ) + (-ρ - r - 2 * (k + 1) * j)) % 2 = 0 ∧
          |-ρ - r - 2 * (k + 1) * j| ≤ κ) := by
        rw [show -ρ - r - 2 * (k + 1) * j = (ρ - r) - 2 * (ρ + (k + 1) * j) by ring]
        generalize ρ + (k + 1 : ℤ) * j = J; omega
      simp only [gb, gbq, e1, e2, ↓reduceIte, mul_zero, sub_zero]
    rw [h0]; exact dvd_zero _

end MockTheta.RS
