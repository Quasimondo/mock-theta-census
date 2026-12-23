module

public import MockTheta.N20Pair
public import MockTheta.N20I2aP
public import MockTheta.N20I2aLev
import Mathlib.Tactic

/-!
# The identities (P), (I3) and (I1) of v59 over `ℂ`

For `0 < |t| < 1`, `p = −t`, `Π = (−t; t²)∞`, `φ(t) = Σ_n t^{n²}`:

* (P) (v60): `A₁ = Π·𝔑(t)`, `A₀ = −t·Π·𝔑(t³)` (`n20_P_A1`, `n20_P_A0`);
* (I3) (Theorem 42 of v60): `𝔱 = Π·p·Σ_k p^{2k²+3k}/((Q; Q)_k(1 − p^{2k+1}))` (`n20_frt_eq`);
* (I1) (Theorem 43 of v60): `N₀[θ_j] = φ·B₁/Π`, `−p·N₁[θ_{j+1}] = φ·B₀/Π`
  (`n20_N0_eq`, `n20_N1_eq`).
-/

@[expose] public section

namespace MockTheta.N20

open Finset QSeries.AppellLerch QSeries.Identities QSeries.Analytic MockTheta.N14 MockTheta.N18

variable {t : ℂ}

/-- (P), first formula (v60): `A₁ = (−t; t²)∞·𝔑(t)`. -/
theorem n20_P_A1 (ht0 : t ≠ 0) (ht : ‖t‖ < 1) :
    n20_A1 t = qPochhammerInf (-t) (t ^ 2) * n20_nu (t ^ 2) t 0 := by
  obtain ⟨p, rfl⟩ : ∃ p, t = -p := ⟨-t, by simp⟩
  have hp : ‖p‖ < 1 := by rwa [norm_neg] at ht
  have hE := qPochhammerInf_neg_mul_odd hp
  have h := n20a_hasSum_A1 hp
  have e1 : n20_A1 (-p) =
      ∑' m : ℕ, (-1) ^ m * p ^ (m + 1).choose 2 / qPochhammer (p ^ 2) (p ^ 2) m := by
    rw [n20_A1]
    refine tsum_congr fun m ↦ ?_
    rw [neg_sq, neg_pow, ← mul_assoc, (n20a_signs m).1]
  have e2 : n20_nu (p ^ 2) (-p) 0 =
      ∑' j : ℕ, p ^ (2 * j ^ 2 + j) / qPochhammer (p ^ 2) (p ^ 2) j := by
    rw [n20_nu]
    refine tsum_congr fun j ↦ ?_
    rw [neg_neg, show ((j : ℤ) ^ 2 + 0 * j) = ((j ^ 2 : ℕ) : ℤ) by push_cast; ring,
      zpow_natCast, ← pow_mul, ← pow_add]
    congr 2
    ring
  rw [neg_neg, neg_sq, e1, e2, h.tsum_eq, ← mul_assoc, mul_comm (qPochhammerInf p (p ^ 2)), hE,
    one_mul]

/-- (P), second formula (v60): `A₀ = −t·(−t; t²)∞·𝔑(t³)`. -/
theorem n20_P_A0 (ht0 : t ≠ 0) (ht : ‖t‖ < 1) :
    n20_A0 t = -t * qPochhammerInf (-t) (t ^ 2) * n20_nu (t ^ 2) t 1 := by
  obtain ⟨p, rfl⟩ : ∃ p, t = -p := ⟨-t, by simp⟩
  have hp : ‖p‖ < 1 := by rwa [norm_neg] at ht
  have hp0 : p ≠ 0 := neg_ne_zero.mp ht0
  have hE := qPochhammerInf_neg_mul_odd hp
  have h := n20a_hasSum_A0 hp0 hp
  have e1 : n20_A0 (-p) =
      ∑' m : ℕ, (-1) ^ m * p ^ m.choose 2 / qPochhammer (p ^ 2) (p ^ 2) m := by
    rw [n20_A0]
    refine tsum_congr fun m ↦ ?_
    rw [neg_sq, neg_pow, ← mul_assoc, (n20a_signs m).2.2.1]
  have e2 : p * n20_nu (p ^ 2) (-p) 1 =
      ∑' j : ℕ, p ^ (2 * j ^ 2 + 3 * j + 1) / qPochhammer (p ^ 2) (p ^ 2) j := by
    rw [n20_nu, ← tsum_mul_left]
    refine tsum_congr fun j ↦ ?_
    rw [neg_neg, show ((j : ℤ) ^ 2 + 1 * j) = ((j ^ 2 + j : ℕ) : ℤ) by push_cast; ring,
      zpow_natCast, ← pow_mul, ← pow_add, ← mul_div_assoc, ← pow_succ']
    congr 2
    ring
  rw [neg_neg, neg_sq, mul_assoc, mul_left_comm, e2, e1, h.tsum_eq, ← mul_assoc,
    mul_comm (qPochhammerInf p (p ^ 2)), hE, one_mul]

/-- (I3) over `ℂ` (Theorem 42 of v60): `𝔱 = (p; p²)∞·p·Σ_k p^{2k²+3k}/((Q; Q)_k(1 − p^{2k+1}))`,
`p = −t`. -/
theorem n20_frt_eq (ht0 : t ≠ 0) (ht : ‖t‖ < 1) :
    n20_frt t = -t * qPochhammerInf (-t) (t ^ 2) * n20_D t := by
  obtain ⟨p, rfl⟩ : ∃ p, t = -p := ⟨-t, by simp⟩
  have hp : ‖p‖ < 1 := by rwa [norm_neg] at ht
  have hp0 : p ≠ 0 := neg_ne_zero.mp ht0
  have hE := qPochhammerInf_neg_mul_odd hp
  have h := n20a_hasSum_frt hp
  have e1 : n20_frt (-p) = ∑' M : ℕ, -(-1) ^ M * PropN.wT p M * p ^ (M + 1).choose 2 /
      qPochhammer (p ^ 2) (p ^ 2) M := by
    rw [n20_frt, ← tsum_neg]
    refine tsum_congr fun M ↦ ?_
    rw [neg_sq, mul_sum, PropN.wT, ← neg_div, mul_sum, sum_mul, ← sum_neg_distrib]
    congr 1
    refine sum_congr rfl fun n hn ↦ ?_
    rw [n20a_frt_term hp0 (mem_range.mp hn)]
    ring
  have e2 : p * n20_D (-p) = ∑' k : ℕ, p ^ (2 * k ^ 2 + 3 * k + 1) /
      (qPochhammer (p ^ 2) (p ^ 2) k * (1 - p ^ (2 * k + 1))) := by
    rw [n20_D, ← tsum_mul_left]
    refine tsum_congr fun k ↦ ?_
    rw [neg_sq, neg_neg, ← mul_div_assoc, ← pow_succ']
  rw [neg_neg, neg_sq, mul_assoc, mul_left_comm, e2, e1, h.tsum_eq, ← mul_assoc,
    mul_comm (qPochhammerInf p (p ^ 2)), hE, one_mul]

/-- (I1) over `ℂ`, first identity (Theorem 43 of v60): `N₀[θ_j]·Π = φ(t)·B₁`. -/
theorem n20_N0_eq (ht0 : t ≠ 0) (ht : ‖t‖ < 1) :
    n20_N0 t * qPochhammerInf (-t) (t ^ 2) = n14_phi t * n20_B1 t :=
  (n20a_I1 ht0 ht).1

/-- (I1) over `ℂ`, second identity (Theorem 43 of v60): `−p·N₁[θ_{j+1}]·Π = φ(t)·B₀`. -/
theorem n20_N1_eq (ht0 : t ≠ 0) (ht : ‖t‖ < 1) :
    t * n20_N1 t * qPochhammerInf (-t) (t ^ 2) = n14_phi t * n20_B0 t :=
  (n20a_I1 ht0 ht).2

end MockTheta.N20
