module

public import MockTheta.N23Defs
import Mathlib.Tactic

/-!
# Lemma P64 (v90) over `ℂ`: `R_μ` as a bilateral series

Notation of `MockTheta.N20T90` and `MockTheta.N23Defs`: a base `Q`, `0 < |Q| < 1`,
`θ₁(x) = j(−x; Q)` (`n20_theta`), `R_μ = K(z; μ, −1)/J` (`n20_R`), `J = (Q; Q)∞`, and the
bilateral series `Ψ(μ, w) = Σ_{m∈ℤ} (μ; Q)_m·Q^{m(m+1)/2}·wᵐ` (`n23_Psi`),
`(μ; Q)_m = (μ; Q)∞/(μQᵐ; Q)∞`.

Results:

* `n23_P64_phiHat`: v89 §1 Remark 1, `φ̂₋₁(ξ) = −J/(ξ/Q; Q)∞` (the partial fractions of
  `1/(w; Q)∞`);
* `n23_P64_summable_norm_Psi`, `n23_P64_hasSum_Psi`: the series `Ψ(μ, w)` converges absolutely
  for `w ≠ 0`, `μ ∉ Q^ℤ`;
* `n23_P64_R_eq`: `R_μ(z) = −μ·Ψ(μ, μz)/(θ₁(μz)·(μ; Q)∞)` for every `z ≠ 0`;
* `n23_lemmaP64`: Lemma P64 of v90, the two together.
-/

@[expose] public section

namespace MockTheta.N23

open QSeries.AppellLerch QSeries.Identities QSeries.Analytic MockTheta.N20

variable {Q μ : ℂ}

/-- The terms `(μ; Q)_m·Q^{m(m+1)/2}·wᵐ` of `Ψ(μ, w)`. -/
noncomputable def n23_P64_psiTerm (Q μ w : ℂ) (m : ℤ) : ℂ :=
  qPochhammerInf μ Q / qPochhammerInf (μ * Q ^ m) Q * Q ^ zTri m * w ^ m

/-- `Ψ` is the sum of its terms. -/
theorem n23_P64_Psi_eq (Q μ w : ℂ) : n23_Psi Q μ w = ∑' m : ℤ, n23_P64_psiTerm Q μ w m := rfl

/-- The points `μQᵐ·Qʲ` of the spiral are not `1`. -/
theorem n23_P64_spiral_ne (hQ0 : Q ≠ 0) (hμ : ∀ k : ℤ, μ ≠ Q ^ k) (m : ℤ) (j : ℕ) :
    μ * Q ^ m * Q ^ j ≠ 1 := fun h ↦ hμ (-(m + j)) (by
  have e : μ * Q ^ m * Q ^ j = μ * Q ^ (m + j) := by
    rw [zpow_add₀ hQ0, zpow_natCast]; ring
  rw [e] at h
  rw [zpow_neg, eq_inv_of_mul_eq_one_left h])

/-- `(μQᵐ; Q)∞ ≠ 0` for `μ ∉ Q^ℤ`. -/
theorem n23_P64_pinf_ne (hQ0 : Q ≠ 0) (hQ : ‖Q‖ < 1) (hμ : ∀ k : ℤ, μ ≠ Q ^ k) (m : ℤ) :
    qPochhammerInf (μ * Q ^ m) Q ≠ 0 :=
  qPochhammerInf_ne_zero _ hQ (n23_P64_spiral_ne hQ0 hμ m)

/-- `(μ; Q)∞ ≠ 0` for `μ ∉ Q^ℤ`. -/
theorem n23_P64_pinf_ne_zero (hQ0 : Q ≠ 0) (hQ : ‖Q‖ < 1) (hμ : ∀ k : ℤ, μ ≠ Q ^ k) :
    qPochhammerInf μ Q ≠ 0 := by
  simpa using n23_P64_pinf_ne hQ0 hQ hμ 0

/-- v89 §1 Remark 1: `φ̂₋₁(ξ) = −J/(ξ/Q; Q)∞` for `ξ ∉ Q^{1−ℕ₀}`. -/
theorem n23_P64_phiHat (hQ0 : Q ≠ 0) (hQ : ‖Q‖ < 1) {ξ : ℂ} (hξ : ∀ j : ℕ, ξ / Q * Q ^ j ≠ 1) :
    n20_phiHat Q (-1) ξ = -(qPochhammerInf Q Q / qPochhammerInf (ξ / Q) Q) := by
  rw [n20c_phiHat_eq hQ0, n20_T, neg_neg, one_mul]
  congr 1
  exact (hasSum_inv_qPochhammerInf_pf hQ0 hQ hξ).tsum_eq

/-- Remark 1 on the spiral: `φ̂₋₁(μQ^{m+1}) = −J/(μQᵐ; Q)∞`. -/
theorem n23_P64_phiHat_spiral (hQ0 : Q ≠ 0) (hQ : ‖Q‖ < 1) (hμ : ∀ k : ℤ, μ ≠ Q ^ k) (m : ℤ) :
    n20_phiHat Q (-1) (μ * Q ^ (m + 1)) =
      -(qPochhammerInf Q Q / qPochhammerInf (μ * Q ^ m) Q) := by
  have e : μ * Q ^ (m + 1) / Q = μ * Q ^ m := by
    rw [zpow_add_one₀ hQ0]; field_simp
  have h := n23_P64_phiHat hQ0 hQ (ξ := μ * Q ^ (m + 1))
    (by rw [e]; exact n23_P64_spiral_ne hQ0 hμ m)
  rwa [e] at h

/-- `1/(μQᵐ; Q)∞` is bounded on the spiral. -/
theorem n23_P64_exists_norm_inv_le (hQ0 : Q ≠ 0) (hQ : ‖Q‖ < 1) (hμ0 : μ ≠ 0)
    (hμ : ∀ k : ℤ, μ ≠ Q ^ k) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ m : ℤ, ‖(qPochhammerInf (μ * Q ^ m) Q)⁻¹‖ ≤ M := by
  obtain ⟨M, hM0, hM⟩ := n20c_exists_norm_phiHat_le hQ0 hQ hμ0 hμ 1
  have hJ : 0 < ‖qPochhammerInf Q Q‖ := norm_pos_iff.mpr (qPochhammerInf_self_ne_zero hQ)
  refine ⟨M / ‖qPochhammerInf Q Q‖, div_nonneg hM0 hJ.le, fun m ↦ ?_⟩
  have h := hM (-1) (by simp) (m + 1)
  rw [n23_P64_phiHat_spiral hQ0 hQ hμ, norm_neg, norm_div] at h
  rw [le_div_iff₀ hJ, norm_inv]
  calc ‖qPochhammerInf (μ * Q ^ m) Q‖⁻¹ * ‖qPochhammerInf Q Q‖
      = ‖qPochhammerInf Q Q‖ / ‖qPochhammerInf (μ * Q ^ m) Q‖ := by ring
    _ ≤ M := h

/-- The series `Ψ(μ, w)` converges absolutely for `w ≠ 0`, `μ ∉ Q^ℤ`. -/
theorem n23_P64_summable_norm_Psi (hQ0 : Q ≠ 0) (hQ : ‖Q‖ < 1) (hμ0 : μ ≠ 0)
    (hμ : ∀ k : ℤ, μ ≠ Q ^ k) {w : ℂ} (hw : w ≠ 0) :
    Summable fun m : ℤ ↦ ‖n23_P64_psiTerm Q μ w m‖ := by
  obtain ⟨M, hM0, hM⟩ := n23_P64_exists_norm_inv_le hQ0 hQ hμ0 hμ
  have h := n20_summable_tri hQ0 hQ (inv_ne_zero hw)
  refine (h.mul_left (‖qPochhammerInf μ Q‖ * M)).of_nonneg_of_le (fun _ ↦ norm_nonneg _)
    fun m ↦ ?_
  have e : ‖w⁻¹‖ ^ (-m) = ‖w‖ ^ m := by rw [norm_inv, inv_zpow, zpow_neg, inv_inv]
  rw [n23_P64_psiTerm, norm_mul, norm_mul, norm_zpow, norm_zpow, div_eq_mul_inv, norm_mul, e,
    mul_assoc, mul_assoc, mul_assoc]
  gcongr
  exact hM m

/-- `Σ_m (μ; Q)_m·Q^{m(m+1)/2}·wᵐ = Ψ(μ, w)`. -/
theorem n23_P64_hasSum_Psi (hQ0 : Q ≠ 0) (hQ : ‖Q‖ < 1) (hμ0 : μ ≠ 0)
    (hμ : ∀ k : ℤ, μ ≠ Q ^ k) {w : ℂ} (hw : w ≠ 0) :
    HasSum (n23_P64_psiTerm Q μ w) (n23_Psi Q μ w) :=
  (n23_P64_summable_norm_Psi hQ0 hQ hμ0 hμ hw).of_norm.hasSum

/-- The numerator of `K` at `E = −1`: `N(−1, z) = −J·μz·Ψ(μ, μz)/(μ; Q)∞`. -/
theorem n23_P64_KNum (hQ0 : Q ≠ 0) (hQ : ‖Q‖ < 1) (hμ0 : μ ≠ 0) (hμ : ∀ k : ℤ, μ ≠ Q ^ k)
    {z : ℂ} (hz : z ≠ 0) :
    n20c_KNum Q (-1) μ z =
      -(qPochhammerInf Q Q * (μ * z) / qPochhammerInf μ Q) * n23_Psi Q μ (μ * z) := by
  have hP := n23_P64_pinf_ne_zero hQ0 hQ hμ
  have hy : μ * z ≠ 0 := mul_ne_zero hμ0 hz
  have hre := ((Equiv.neg ℤ).trans (Equiv.subRight 1)).tsum_eq fun m ↦
    -(qPochhammerInf Q Q * (μ * z) / qPochhammerInf μ Q) * n23_P64_psiTerm Q μ (μ * z) m
  rw [n20c_KNum, n23_P64_Psi_eq, ← tsum_mul_left, ← hre]
  refine tsum_congr fun n ↦ ?_
  simp only [Equiv.trans_apply, Equiv.neg_apply, Equiv.subRight_apply, n23_P64_psiTerm]
  have hA := n23_P64_pinf_ne hQ0 hQ hμ (-n - 1)
  rw [zTri_neg_sub_one, show μ * Q ^ (-n) = μ * Q ^ (-n - 1 + 1) by rw [sub_add_cancel],
    n23_P64_phiHat_spiral hQ0 hQ hμ, zpow_sub_one₀ hy]
  field_simp

/-- `R_μ(z) = −μ·Ψ(μ, μz)/(θ₁(μz)·(μ; Q)∞)` for every `z ≠ 0`; where `θ₁(μz) = 0` both sides
are `0` in Lean. -/
theorem n23_P64_R_eq (hQ0 : Q ≠ 0) (hQ : ‖Q‖ < 1) (hμ0 : μ ≠ 0) (hμ : ∀ k : ℤ, μ ≠ Q ^ k)
    {z : ℂ} (hz : z ≠ 0) :
    n20_R Q μ z =
      -μ * n23_Psi Q μ (μ * z) / (n20_theta Q (μ * z) * qPochhammerInf μ Q) := by
  have hP := n23_P64_pinf_ne_zero hQ0 hQ hμ
  have hJ := qPochhammerInf_self_ne_zero hQ
  rw [n20_R, n20c_K_eq_div hQ0 hQ (-1) hμ0 hz, n23_P64_KNum hQ0 hQ hμ0 hμ hz]
  rcases eq_or_ne (n20_theta Q (μ * z)) 0 with h0 | h0
  · rw [h0]; simp
  · field_simp

/-- **Lemma P64 of v90** over `ℂ`: `R_μ(z) = −μ·Ψ(μ, μz)/(θ₁(μz)·(μ; Q)∞)`, and the bilateral
series `Ψ(μ, w) = Σ_{m∈ℤ} (μ; Q)_m·Q^{m(m+1)/2}·wᵐ` converges absolutely for every `w ≠ 0`.

Scope: `0 < |Q| < 1`, `μ ≠ 0`, `μ ∉ Q^ℤ` (the hypotheses of the notation block of v90).
`R_μ = n20_R Q μ` is the function of v89 (`K(z; μ, −1)/J` with the `q`-Borel sum `n20_K`),
`θ₁ = n20_theta Q`, `Ψ = n23_Psi Q`; the terms of `Ψ` are `n23_P64_psiTerm`
(`n23_P64_Psi_eq`), with `(μ; Q)_m = (μ; Q)∞/(μQᵐ; Q)∞`. The identity is stated for every
`z ≠ 0`: on the spiral `θ₁(μz) = 0` both sides are `0` in Lean (division by `0`), off the spiral
it is the identity of the text. The proof is the one of the text, with v89 §1 Remark 1
(`n23_P64_phiHat`) from the partial fractions of `1/(w; Q)∞`.
[formalises: v90 Lemma P64] -/
theorem n23_lemmaP64 (hQ0 : Q ≠ 0) (hQ : ‖Q‖ < 1) (hμ0 : μ ≠ 0) (hμ : ∀ k : ℤ, μ ≠ Q ^ k) :
    (∀ z : ℂ, z ≠ 0 → n20_R Q μ z =
      -μ * n23_Psi Q μ (μ * z) / (n20_theta Q (μ * z) * qPochhammerInf μ Q)) ∧
    ∀ w : ℂ, w ≠ 0 → Summable fun m : ℤ ↦
      ‖qPochhammerInf μ Q / qPochhammerInf (μ * Q ^ m) Q * Q ^ zTri m * w ^ m‖ :=
  ⟨fun _ hz ↦ n23_P64_R_eq hQ0 hQ hμ0 hμ hz,
    fun _ hw ↦ n23_P64_summable_norm_Psi hQ0 hQ hμ0 hμ hw⟩

end MockTheta.N23
