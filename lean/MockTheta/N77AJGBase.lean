module

public import MockTheta.N77AJ7Base
public import QSeries.AppellLerch.KroneckerDissect
public import QSeries.AppellLerch.ALSplitTwoZ
import Mathlib.Tactic

/-!
# Kronecker dissections and the theta remainder `D` in the `J` notation

For `q ∈ ℂ`, `0 < |q| < 1`, `J(N, s, m) = j(s qᵐ; q^N)` (`n77_aj2_J`), `J_N = (q^N; q^N)_∞`:

* `n77_ajg_kron`, `n77_ajg_kron2`: the `3`-dissection of Kronecker's quotient
  `J₁₀³j(q^{a+b}; q¹⁰)/(j(qᵃ; q¹⁰)j(qᵇ; q¹⁰))` and the `2`-dissection of
  `J₁₅³j(q^{a+b}; q¹⁵)/(j(qᵃ; q¹⁵)j(qᵇ; q¹⁵))` (`kronecker_dissect`), and the instances
  `n77_ajg_K2_0`, `n77_ajg_K3_0`, `n77_ajg_K2_1`, `n77_ajg_K3_1` used for the theta identities
  `(II₀)`, `(II₁)`;
* `n77_ajg_Jne`: `J(N, s, m) ≠ 0` for `s = −1`, or `s = 1` and `N ∤ m`;
* `n77_ajg_delta`, `n77_ajg_D`: `Δ(q⁶⁰; −qᵃ, −qᵇ)` and `D(q¹⁵; qᵉˣ, qᵉᶻ)` (`alZDelta`,
  `alSplitTwoCorr`) in the `J` notation.
-/

@[expose] public section

open Complex Finset
open scoped QTheory

noncomputable section

namespace MockTheta.N77

open QSeries.AppellLerch QSeries.Analytic QSeries.Identities

variable {q : ℂ}

/-- The `3`-dissection of Kronecker's quotient of nome `q¹⁰` at `x = qᵃ`, `y = qᵇ`. -/
lemma n77_ajg_kron (hq0 : q ≠ 0) (hq : ‖q‖ < 1) (a b : ℕ) (ha0 : 0 < a) (ha : a < 10)
    (hb : ¬ (10 : ℤ) ∣ b) :
    (q ^ 10; q ^ 10)_∞ ^ 3 * jTheta (q ^ 10) (q ^ (a + b)) /
        (jTheta (q ^ 10) (q ^ a) * jTheta (q ^ 10) (q ^ b)) =
      (q ^ 30; q ^ 30)_∞ ^ 3 * jTheta (q ^ 30) (q ^ (3 * a + b)) /
          (jTheta (q ^ 30) (q ^ (3 * a)) * jTheta (q ^ 30) (q ^ b)) +
        q ^ a * ((q ^ 30; q ^ 30)_∞ ^ 3 * jTheta (q ^ 30) (q ^ (3 * a + b + 10)) /
          (jTheta (q ^ 30) (q ^ (3 * a)) * jTheta (q ^ 30) (q ^ (b + 10)))) +
        q ^ (2 * a) * ((q ^ 30; q ^ 30)_∞ ^ 3 * jTheta (q ^ 30) (q ^ (3 * a + b + 20)) /
          (jTheta (q ^ 30) (q ^ (3 * a)) * jTheta (q ^ 30) (q ^ (b + 20)))) := by
  have hn : ‖q‖ ≠ 0 := norm_ne_zero_iff.mpr hq0
  have hpx : ‖q ^ 10‖ < ‖q ^ a‖ := by
    rw [norm_pow, norm_pow]
    exact pow_lt_pow_right_of_lt_one₀ (norm_pos_iff.mpr hq0) hq ha
  have hx : ‖q ^ a‖ < 1 := by rw [norm_pow]; exact pow_lt_one₀ (norm_nonneg _) hq ha0.ne'
  have hy : ∀ k : ℤ, q ^ b ≠ (q ^ 10) ^ k := by
    intro k h
    have := n77_aj2_nd hq0 hq (N := 10) (s := 1) (k := b) (Or.inr ⟨rfl, by exact_mod_cast hb⟩) k
    rw [one_mul] at this
    exact this h
  have h := kronecker_dissect (pow_ne_zero 10 hq0) hpx hx (pow_ne_zero b hq0) hy (n := 3)
    (by norm_num)
  simp only [sum_range_succ, sum_range_zero, zero_add, mul_one, ← pow_mul, ← pow_add] at h
  rw [h]
  ring_nf

/-- The `2`-dissection of Kronecker's quotient of nome `q¹⁵` at `x = qᵃ`, `y = qᵇ`. -/
lemma n77_ajg_kron2 (hq0 : q ≠ 0) (hq : ‖q‖ < 1) (a b : ℕ) (ha0 : 0 < a) (ha : a < 15)
    (hb : ¬ (15 : ℤ) ∣ b) :
    (q ^ 15; q ^ 15)_∞ ^ 3 * jTheta (q ^ 15) (q ^ (a + b)) /
        (jTheta (q ^ 15) (q ^ a) * jTheta (q ^ 15) (q ^ b)) =
      (q ^ 30; q ^ 30)_∞ ^ 3 * jTheta (q ^ 30) (q ^ (2 * a + b)) /
          (jTheta (q ^ 30) (q ^ (2 * a)) * jTheta (q ^ 30) (q ^ b)) +
        q ^ a * ((q ^ 30; q ^ 30)_∞ ^ 3 * jTheta (q ^ 30) (q ^ (2 * a + b + 15)) /
          (jTheta (q ^ 30) (q ^ (2 * a)) * jTheta (q ^ 30) (q ^ (b + 15)))) := by
  have hpx : ‖q ^ 15‖ < ‖q ^ a‖ := by
    rw [norm_pow, norm_pow]
    exact pow_lt_pow_right_of_lt_one₀ (norm_pos_iff.mpr hq0) hq ha
  have hx : ‖q ^ a‖ < 1 := by rw [norm_pow]; exact pow_lt_one₀ (norm_nonneg _) hq ha0.ne'
  have hy : ∀ k : ℤ, q ^ b ≠ (q ^ 15) ^ k := by
    intro k h
    have := n77_aj2_nd hq0 hq (N := 15) (s := 1) (k := b) (Or.inr ⟨rfl, by exact_mod_cast hb⟩) k
    rw [one_mul] at this
    exact this h
  have h := kronecker_dissect (pow_ne_zero 15 hq0) hpx hx (pow_ne_zero b hq0) hy (n := 2)
    (by norm_num)
  simp only [sum_range_succ, sum_range_zero, zero_add, mul_one, ← pow_mul, ← pow_add] at h
  rw [h]
  ring_nf

/-- `J(N, s, m) ≠ 0` for `s = −1`, or `s = 1` and `N ∤ m`. -/
lemma n77_ajg_Jne (hq0 : q ≠ 0) (hq : ‖q‖ < 1) {N : ℕ} (hN : 0 < N) {s : ℂ} (m : ℤ)
    (hs : s = -1 ∨ (s = 1 ∧ ¬ (N : ℤ) ∣ m)) : n77_aj2_J q N s m ≠ 0 := by
  have hs0 : s ≠ 0 := by rcases hs with rfl | ⟨rfl, -⟩ <;> norm_num
  refine jTheta_ne_zero (pow_ne_zero N hq0) (n77_aj2_norm_pow hq hN)
    (mul_ne_zero hs0 (zpow_ne_zero m hq0)) fun k hk ↦ ?_
  have hr : (0 : ℝ) < ‖q‖ := norm_pos_iff.mpr hq0
  have hr1 : ‖q‖ ≠ 1 := hq.ne
  have hsn : ‖s‖ = 1 := by rcases hs with rfl | ⟨rfl, -⟩ <;> simp
  have hn := congrArg norm hk
  rw [norm_mul, hsn, one_mul, norm_zpow, ← zpow_natCast, ← zpow_mul, norm_zpow] at hn
  have hm : m = N * k := zpow_right_injective₀ hr hr1 hn
  rw [← zpow_natCast, ← zpow_mul, ← hm] at hk
  have : s = 1 := by
    have := zpow_ne_zero m hq0
    field_simp at hk
    linear_combination hk
  rcases hs with rfl | ⟨-, hd⟩
  · norm_num at this
  · exact hd ⟨k, hm⟩

/-- `Δ(q⁶⁰; −qᵃ, −qᵇ)` in the `J` notation. -/
lemma n77_ajg_delta (hq0 : q ≠ 0) (a b : ℤ) :
    alZDelta (q ^ 60) (-1 * q ^ a) (-1 * q ^ b) =
      -((q ^ 60; q ^ 60)_∞ ^ 3 * n77_aj2_J q 60 1 b * n77_aj2_J q 60 (-1) (a + b)) /
        (n77_aj2_J q 60 (-1) 0 * n77_aj2_J q 60 (-1) b * n77_aj2_J q 60 1 a *
          n77_aj2_J q 60 1 (a + b)) := by
  simp only [alZDelta, n77_aj2_J, zpow_add₀ hq0, zpow_zero]
  ring_nf

/-- The theta remainder `D(q¹⁵; qᵉˣ, qᵉᶻ)` in the `J` notation. -/
lemma n77_ajg_D (hq0 : q ≠ 0) (ex : ℤ) (ez : ℕ) :
    alSplitTwoCorr (q ^ 15) (q ^ ex) (q ^ ez) =
      (n77_aj2_J q 60 (-1) (15 + 2 * ez) *
          (alZDelta (q ^ 60) (-1 * q ^ (15 + 2 * ex)) (-1 * q ^ (15 + 2 * (ez : ℤ))) -
            q ^ ex / q ^ 15 *
              alZDelta (q ^ 60) (-1 * q ^ (2 * ex - 15)) (-1 * q ^ (15 + 2 * (ez : ℤ)))) -
        q ^ ez * n77_aj2_J q 60 (-1) (45 + 2 * ez) *
          (alZDelta (q ^ 60) (-1 * q ^ (15 + 2 * ex)) (-1 * q ^ (45 + 2 * (ez : ℤ))) -
            q ^ ex / q ^ 15 *
              alZDelta (q ^ 60) (-1 * q ^ (2 * ex - 15)) (-1 * q ^ (45 + 2 * (ez : ℤ))))) /
        n77_aj2_J q 15 1 ez := by
  have e1 : -q ^ 15 * (q ^ ex) ^ 2 = -1 * q ^ (15 + 2 * ex) := by
    rw [zpow_add₀ hq0, mul_comm (2 : ℤ) ex, zpow_mul]; norm_num
  have e2 : -(q ^ ex) ^ 2 / q ^ 15 = -1 * q ^ (2 * ex - 15) := by
    rw [zpow_sub₀ hq0, mul_comm (2 : ℤ) ex, zpow_mul]; norm_num; ring
  have e3 : -q ^ 15 * (q ^ ez) ^ 2 = -1 * q ^ (15 + 2 * (ez : ℤ)) := by
    rw [show (15 + 2 * (ez : ℤ)) = ((15 + 2 * ez : ℕ) : ℤ) by push_cast; ring, zpow_natCast]
    ring
  have e4 : -(q ^ 15) ^ 3 * (q ^ ez) ^ 2 = -1 * q ^ (45 + 2 * (ez : ℤ)) := by
    rw [show (45 + 2 * (ez : ℤ)) = ((45 + 2 * ez : ℕ) : ℤ) by push_cast; ring, zpow_natCast]
    ring
  have e5 : (q ^ 15) ^ 4 = q ^ 60 := by ring
  rw [alSplitTwoCorr, e1, e2, e3, e4, e5]
  simp only [n77_aj2_J, zpow_natCast]
  ring_nf

/-- `j(qᵐ; q^N) = J(N, 1, m)`. -/
lemma n77_ajg_jJ (N m : ℕ) : jTheta (q ^ N) (q ^ m) = n77_aj2_J q N 1 m := by
  simp [n77_aj2_J]

/-- `j(q; q^N) = J(N, 1, 1)`. -/
lemma n77_ajg_jJ1 (N : ℕ) : jTheta (q ^ N) q = n77_aj2_J q N 1 1 := by
  simp [n77_aj2_J]

/-- `K(q¹⁵; q³, q⁶) = K(q³⁰; q⁶, q⁶) + q³K(q³⁰; q⁶, q²¹)` (for `(II₀)`). -/
theorem n77_ajg_K2_0 (hq0 : q ≠ 0) (hq : ‖q‖ < 1) :
    (q ^ 15; q ^ 15)_∞ ^ 3 * n77_aj2_J q 15 1 9 / (n77_aj2_J q 15 1 3 * n77_aj2_J q 15 1 6) =
      (q ^ 30; q ^ 30)_∞ ^ 3 * n77_aj2_J q 30 1 12 / (n77_aj2_J q 30 1 6 * n77_aj2_J q 30 1 6) +
        q ^ 3 * (q ^ 30; q ^ 30)_∞ ^ 3 * n77_aj2_J q 30 1 27 /
          (n77_aj2_J q 30 1 6 * n77_aj2_J q 30 1 21) := by
  have h := n77_ajg_kron2 hq0 hq 3 6 (by norm_num) (by norm_num) (by norm_num)
  norm_num at h
  simp only [n77_aj2_J, one_mul, zpow_ofNat]
  rw [h]
  ring

/-- The `3`-dissection of `K(q¹⁰; q⁴, q)` (for `(II₀)`). -/
theorem n77_ajg_K3_0 (hq0 : q ≠ 0) (hq : ‖q‖ < 1) :
    (q ^ 10; q ^ 10)_∞ ^ 3 * n77_aj2_J q 10 1 5 / (n77_aj2_J q 10 1 4 * n77_aj2_J q 10 1 1) =
      (q ^ 30; q ^ 30)_∞ ^ 3 * n77_aj2_J q 30 1 13 / (n77_aj2_J q 30 1 12 * n77_aj2_J q 30 1 1) +
        q ^ 4 * (q ^ 30; q ^ 30)_∞ ^ 3 * n77_aj2_J q 30 1 23 /
          (n77_aj2_J q 30 1 12 * n77_aj2_J q 30 1 11) +
        q ^ 8 * (q ^ 30; q ^ 30)_∞ ^ 3 * n77_aj2_J q 30 1 33 /
          (n77_aj2_J q 30 1 12 * n77_aj2_J q 30 1 21) := by
  have h := n77_ajg_kron hq0 hq 4 1 (by norm_num) (by norm_num) (by norm_num)
  norm_num at h
  simp only [n77_aj2_J, one_mul, zpow_ofNat, pow_one]
  rw [h]
  ring

/-- `K(q¹⁵; q⁶, q¹²) = K(q³⁰; q¹², q¹²) + q⁶K(q³⁰; q¹², q²⁷)` (for `(II₁)`). -/
theorem n77_ajg_K2_1 (hq0 : q ≠ 0) (hq : ‖q‖ < 1) :
    (q ^ 15; q ^ 15)_∞ ^ 3 * n77_aj2_J q 15 1 18 / (n77_aj2_J q 15 1 6 * n77_aj2_J q 15 1 12) =
      (q ^ 30; q ^ 30)_∞ ^ 3 * n77_aj2_J q 30 1 24 /
          (n77_aj2_J q 30 1 12 * n77_aj2_J q 30 1 12) +
        q ^ 6 * (q ^ 30; q ^ 30)_∞ ^ 3 * n77_aj2_J q 30 1 39 /
          (n77_aj2_J q 30 1 12 * n77_aj2_J q 30 1 27) := by
  have h := n77_ajg_kron2 hq0 hq 6 12 (by norm_num) (by norm_num) (by norm_num)
  norm_num at h
  simp only [n77_aj2_J, one_mul, zpow_ofNat]
  rw [h]
  ring

/-- The `3`-dissection of `K(q¹⁰; q², q³)` (for `(II₁)`). -/
theorem n77_ajg_K3_1 (hq0 : q ≠ 0) (hq : ‖q‖ < 1) :
    (q ^ 10; q ^ 10)_∞ ^ 3 * n77_aj2_J q 10 1 5 / (n77_aj2_J q 10 1 2 * n77_aj2_J q 10 1 3) =
      (q ^ 30; q ^ 30)_∞ ^ 3 * n77_aj2_J q 30 1 9 / (n77_aj2_J q 30 1 6 * n77_aj2_J q 30 1 3) +
        q ^ 2 * (q ^ 30; q ^ 30)_∞ ^ 3 * n77_aj2_J q 30 1 19 /
          (n77_aj2_J q 30 1 6 * n77_aj2_J q 30 1 13) +
        q ^ 4 * (q ^ 30; q ^ 30)_∞ ^ 3 * n77_aj2_J q 30 1 29 /
          (n77_aj2_J q 30 1 6 * n77_aj2_J q 30 1 23) := by
  have h := n77_ajg_kron hq0 hq 2 3 (by norm_num) (by norm_num) (by norm_num)
  norm_num at h
  simp only [n77_aj2_J, one_mul, zpow_ofNat]
  rw [h]
  ring

end MockTheta.N77
