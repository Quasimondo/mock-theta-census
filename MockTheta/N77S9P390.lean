module

public import MockTheta.N77S9P390E0
public import MockTheta.N77S9P390E1
public import MockTheta.N77S9P390E2
public import MockTheta.N77S9P390E3
public import MockTheta.N77S9P390E4
public import MockTheta.N77S9P390E5
public import MockTheta.N77S9P390E6
public import MockTheta.N77S9P390E7
public import MockTheta.N77S9P390E8
public import MockTheta.N77S9P390E9
public import MockTheta.N77S9P390E10
public import MockTheta.N77S9P390E11
public import MockTheta.N77S9P390E12
public import MockTheta.N77S9P390A
public import MockTheta.N74DC14
import Mathlib.Tactic

/-!
# v281 Lemma P390

`Λ(a, b; ε) ≤ Cl₂ cos ε − 0.02` for `6° ≤ ε < 90°`, `a ≥ a₁(ε) = π/(2cos ε)`, `b ≥ 0`:
on `[6°, 1.05]` by the thirteen band certificates `MockTheta.N77S9P390E0`–`E12`
(`1.01·cos ε − 0.02`), on `[1.04, π/2)` analytically (`MockTheta.N77S9P390A`), and
`1.01 ≤ Cl₂(π/3)` (`n74_d_Cl2_gt`).
-/

@[expose] public section

open scoped Real

noncomputable section

namespace MockTheta.N77

open MockTheta.N74 MockTheta.V189

/-- `Λ(a, b; ε) ≤ 1.01·cos ε − 0.02` for `π/30 ≤ ε < π/2`, `a ≥ π/(2cos ε)`, `b ≥ 0`. -/
theorem n77_s9_P390_101 {ε : ℝ} (he1 : π / 30 ≤ ε) (he2 : ε < π / 2) {a b : ℝ}
    (ha : π / (2 * Real.cos ε) ≤ a) (hb : 0 ≤ b) :
    n77_s9_Lam a b ε ≤ 1.01 * Real.cos ε - 0.02 := by
  have hpi := Real.pi_gt_d4
  have hlo : (1047 : ℝ) / 10000 ≤ ε := by linarith
  by_cases h0 : ε ≤ (1222 : ℝ) / 10000
  · exact n77_s9_b0_P390 (by linarith) h0 ha hb
  rw [not_le] at h0
  by_cases h1 : ε ≤ (1484 : ℝ) / 10000
  · exact n77_s9_b1_P390 (by linarith) h1 ha hb
  rw [not_le] at h1
  by_cases h2 : ε ≤ (1920 : ℝ) / 10000
  · exact n77_s9_b2_P390 (by linarith) h2 ha hb
  rw [not_le] at h2
  by_cases h3 : ε ≤ (2620 : ℝ) / 10000
  · exact n77_s9_b3_P390 (by linarith) h3 ha hb
  rw [not_le] at h3
  by_cases h4 : ε ≤ (3665 : ℝ) / 10000
  · exact n77_s9_b4_P390 (by linarith) h4 ha hb
  rw [not_le] at h4
  by_cases h5 : ε ≤ (4451 : ℝ) / 10000
  · exact n77_s9_b5_P390 (by linarith) h5 ha hb
  rw [not_le] at h5
  by_cases h6 : ε ≤ (5236 : ℝ) / 10000
  · exact n77_s9_b6_P390 (by linarith) h6 ha hb
  rw [not_le] at h6
  by_cases h7 : ε ≤ (6109 : ℝ) / 10000
  · exact n77_s9_b7_P390 (by linarith) h7 ha hb
  rw [not_le] at h7
  by_cases h8 : ε ≤ (6981 : ℝ) / 10000
  · exact n77_s9_b8_P390 (by linarith) h8 ha hb
  rw [not_le] at h8
  by_cases h9 : ε ≤ (7854 : ℝ) / 10000
  · exact n77_s9_b9_P390 (by linarith) h9 ha hb
  rw [not_le] at h9
  by_cases h10 : ε ≤ (8727 : ℝ) / 10000
  · exact n77_s9_b10_P390 (by linarith) h10 ha hb
  rw [not_le] at h10
  by_cases h11 : ε ≤ (9614 : ℝ) / 10000
  · exact n77_s9_b11_P390 (by linarith) h11 ha hb
  rw [not_le] at h11
  by_cases h12 : ε ≤ (10500 : ℝ) / 10000
  · exact n77_s9_b12_P390 (by linarith) h12 ha hb
  rw [not_le] at h12
  exact n77_s9_P390_high (by linarith) he2 ha hb

/-- **Lemma P390.** For `6° ≤ ε < 90°`, `a ≥ a₁(ε) = π/(2cos ε)` and `b ≥ 0`,
`Λ(a, b; ε) = −(sin ε/2)(a² − ab + b²/2) + g₂(a; ε) + g₁(b; ε) ≤ Cl₂ cos ε − 0.02`,
with `Cl₂ = Cl₂(π/3)` and `g₁`, `g₂` at `t̂ = sin ε − i cos ε` (`n77_s9_Lam`).
[formalises: v281 Lemma P390] -/
theorem n77_s9_P390 {ε : ℝ} (he1 : π / 30 ≤ ε) (he2 : ε < π / 2) {a b : ℝ}
    (ha : π / (2 * Real.cos ε) ≤ a) (hb : 0 ≤ b) :
    n77_s9_Lam a b ε ≤ Cl2 (π / 3) * Real.cos ε - 0.02 := by
  have h := n77_s9_P390_101 he1 he2 ha hb
  have hc : 0 ≤ Real.cos ε := Real.cos_nonneg_of_mem_Icc ⟨by linarith [Real.pi_pos], he2.le⟩
  have := mul_le_mul_of_nonneg_right n74_d_Cl2_gt hc
  linarith

end MockTheta.N77
