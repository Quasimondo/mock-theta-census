module

public import QSeries.AppellLerch.KroneckerSum
import Mathlib.Tactic

/-!
# The `n`-dissection of Kronecker's theta quotient

For `p, x, y ∈ ℂ` with `0 < |p| < |x| < 1`, `y ≠ 0`, `y ∉ p^ℤ` and `n ≥ 1`
(`kronecker_dissect`):

`(p; p)∞³ j(xy; p)/(j(x; p) j(y; p)) =
  Σ_{k<n} xᵏ (pⁿ; pⁿ)∞³ j(xⁿypᵏ; pⁿ)/(j(xⁿ; pⁿ) j(ypᵏ; pⁿ))`.

Proof: split Kronecker's series `Σ_{r∈ℤ} xʳ/(1 − ypʳ)` (`hasSum_kronecker`) along the residue
classes `r = ns + k` and apply Kronecker's formula with nome `pⁿ` to each class.
-/

@[expose] public section

namespace QSeries.AppellLerch

noncomputable section

open Finset

/-- The residue class `k` of `ℤ` modulo `n`. -/
lemma kron_mem_range_iff {n : ℕ} (k : ℕ) (hk : k < n) (r : ℤ) :
    r ∈ Set.range (fun s : ℤ ↦ n * s + k) ↔ r % n = k := by
  constructor
  · rintro ⟨s, rfl⟩
    have : ((k : ℤ)) % n = k := Int.emod_eq_of_lt (by omega) (by omega)
    rw [Int.add_emod, Int.mul_emod_right, zero_add, Int.emod_emod_of_dvd _ dvd_rfl, this]
  · intro h
    exact ⟨r / n, by have := Int.mul_ediv_add_emod r n; simp only; omega⟩

/-- **The `n`-dissection of Kronecker's theta quotient.** -/
theorem kronecker_dissect {p x y : ℂ} (hp0 : p ≠ 0) (hpx : ‖p‖ < ‖x‖) (hx : ‖x‖ < 1)
    (hy0 : y ≠ 0) (hy : ∀ k : ℤ, y ≠ p ^ k) {n : ℕ} (hn : 0 < n) :
    qPochhammerInf p p ^ 3 * jTheta p (x * y) / (jTheta p x * jTheta p y) =
      ∑ k ∈ range n, x ^ k * (qPochhammerInf (p ^ n) (p ^ n) ^ 3 *
        jTheta (p ^ n) (x ^ n * (y * p ^ k)) /
          (jTheta (p ^ n) (x ^ n) * jTheta (p ^ n) (y * p ^ k))) := by
  have hx0 : x ≠ 0 := norm_pos_iff.mp ((norm_pos_iff.mpr hp0).trans hpx)
  have H := hasSum_kronecker hp0 hpx hx hy0 hy
  set f : ℤ → ℂ := fun r ↦ x ^ r / (1 - y * p ^ r) with hf
  have hpn0 : p ^ n ≠ 0 := pow_ne_zero n hp0
  have hpxn : ‖p ^ n‖ < ‖x ^ n‖ := by
    rw [norm_pow, norm_pow]; exact pow_lt_pow_left₀ hpx (norm_nonneg _) hn.ne'
  have hxn : ‖x ^ n‖ < 1 := by
    rw [norm_pow]; exact pow_lt_one₀ (norm_nonneg _) hx hn.ne'
  have Hk : ∀ k ∈ range n, HasSum (Set.indicator (Set.range (fun s : ℤ ↦ n * s + k)) f)
      (x ^ k * (qPochhammerInf (p ^ n) (p ^ n) ^ 3 * jTheta (p ^ n) (x ^ n * (y * p ^ k)) /
        (jTheta (p ^ n) (x ^ n) * jTheta (p ^ n) (y * p ^ k)))) := by
    intro k _
    have hyk0 : y * p ^ k ≠ 0 := mul_ne_zero hy0 (pow_ne_zero k hp0)
    have hyk : ∀ t : ℤ, y * p ^ k ≠ (p ^ n) ^ t := by
      intro t h
      refine hy (n * t - k) ?_
      rw [zpow_sub₀ hp0, zpow_mul, zpow_natCast, zpow_natCast, ← h]
      field_simp
    have h1 := (hasSum_kronecker hpn0 hpxn hxn hyk0 hyk).mul_left (x ^ k)
    have hinj : Function.Injective (fun s : ℤ ↦ (n : ℤ) * s + k) := by
      intro a b h
      have : (n : ℤ) * a = n * b := by simpa using h
      exact mul_left_cancel₀ (by exact_mod_cast hn.ne') this
    rw [← hinj.hasSum_iff (fun r hr ↦ Set.indicator_of_notMem hr f)]
    refine h1.congr_fun fun s ↦ ?_
    simp only [Function.comp, Set.indicator_of_mem (Set.mem_range_self s), hf]
    rw [zpow_add₀ hx0, zpow_add₀ hp0, zpow_mul, zpow_mul, zpow_natCast, zpow_natCast,
      zpow_natCast, zpow_natCast]
    ring
  have Hs := hasSum_sum Hk
  have e : (fun r ↦ ∑ k ∈ range n, Set.indicator (Set.range (fun s : ℤ ↦ n * s + k)) f r) = f := by
    funext r
    have hr0 : 0 ≤ r % n := Int.emod_nonneg r (by exact_mod_cast hn.ne')
    have hr1 : r % n < n := Int.emod_lt_of_pos r (by exact_mod_cast hn)
    rw [sum_eq_single (r % n).toNat]
    · rw [Set.indicator_of_mem]
      rw [kron_mem_range_iff _ (by omega)]
      omega
    · intro k hk hne
      rw [Set.indicator_of_notMem]
      rw [kron_mem_range_iff _ (mem_range.mp hk)]
      omega
    · intro h
      exact absurd (mem_range.mpr (by omega)) h
  rw [e] at Hs
  exact H.unique Hs

end

end QSeries.AppellLerch
