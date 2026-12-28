module

public import MockTheta.N77AJ1AGRed
public import QSeries.Analytic.ChiMaster
import Mathlib.Tactic

/-!
# Watson's relations `χ₀ = 2F₀ − φ₀(−q)`, `χ₁ = 2F₁ + φ₁(−q)/q`

`n77_ajl_WatsonChi`: the hypothesis `n77_aj1_WatsonChi` of `MockTheta.N77AJAAG` holds at every
`0 < ‖q‖ < 1`, for the defining series `n77_ac1_chi0`, `n77_ac1_chi1`, `n77_ac2_F0`,
`n77_ac2_F1`, `n77_ac2_phi0`, `n77_ac2_phi1`.

The proof is the master identity `QSeries.Analytic.hasSum_chiMaster` at `s = 0, 1`, an analytic
version of `chi_master_identity` (formal power series) in
`LostNotebook/MockTheta/FifthOrder/Slips.lean` of the Ramanujan Lost Notebook Lean 4 project
(github.com/sneed-and-feed/ramanujan-lost-notebook-lean, Apache License 2.0), which proves
`LN_p131_mt5_01` (`φ₀(−q) + χ₀(q) = 2F₀(q)`) and `LN_p025_mt5_01` (`qχ₁ − φ₁(−q) = 2qF₁`).
-/

@[expose] public section

open Finset Filter Topology
open scoped QTheory

noncomputable section

namespace MockTheta.N77

open QSeries.Analytic

lemma n77_ajl_neg_one_pow_mul_self (n : ℕ) : (-1 : ℂ) ^ (n * n) = (-1) ^ n := by
  rcases Nat.even_or_odd n with h | h
  · rw [h.neg_one_pow, (h.mul_right n).neg_one_pow]
  · rw [h.neg_one_pow, (h.mul h).neg_one_pow]

/-- **Watson's relations** for the defining series of `χ₀`, `χ₁`: for `0 < ‖q‖ < 1`,
`χ₀(q) = 2F₀(q) − φ₀(−q)` and `χ₁(q) = 2F₁(q) + φ₁(−q)/q`. The proof follows
`chi_master_identity` of the Ramanujan Lost Notebook Lean 4 project
(github.com/sneed-and-feed/ramanujan-lost-notebook-lean, Apache 2.0), redone analytically in
`QSeries.Analytic.hasSum_chiMaster`. -/
theorem n77_ajl_WatsonChi : ∀ q : ℂ, q ≠ 0 → ‖q‖ < 1 → n77_aj1_WatsonChi q := by
  intro q hq0 hq
  have hphi : ∀ n : ℕ, -(-q) = q ∧ (-q) ^ 2 = q ^ 2 := fun _ ↦ ⟨neg_neg q, neg_sq q⟩
  have hpow : ∀ n : ℕ, (-q) ^ (n ^ 2) = (-1) ^ n * q ^ (n * n) := fun n ↦ by
    rw [neg_pow, sq, n77_ajl_neg_one_pow_mul_self]
  constructor
  · have h := (hasSum_chiMaster hq 0).tsum_eq
    have hF : ∑' n, q ^ (2 * n * n + 2 * 0 * n) / qPochhammer q (q ^ 2) (n + 0) =
        n77_ac2_F0 q := by
      unfold n77_ac2_F0
      refine tsum_congr fun n ↦ ?_
      rw [show 2 * n * n + 2 * 0 * n = 2 * n ^ 2 by ring, Nat.add_zero]
    have hX : ∑' n, q ^ n / (qPochhammer q (q ^ 2) (n + 0) * qPochhammer (-q) q n) =
        n77_ac1_chi0 q := by
      unfold n77_ac1_chi0
      refine tsum_congr fun n ↦ ?_
      rw [Nat.add_zero, qPochhammer_pow_succ_eq hq]
    have hP : ∑' m, (-1) ^ m * q ^ (m * m + 2 * 0 * m) * qPochhammer q (q ^ 2) m =
        n77_ac2_phi0 (-q) := by
      unfold n77_ac2_phi0
      refine tsum_congr fun n ↦ ?_
      rw [(hphi n).1, (hphi n).2, hpow, show n * n + 2 * 0 * n = n * n by ring]
    rw [hF, hX, hP] at h
    linear_combination h
  · have h := (hasSum_chiMaster hq 1).tsum_eq
    have hF : ∑' n, q ^ (2 * n * n + 2 * 1 * n) / qPochhammer q (q ^ 2) (n + 1) =
        n77_ac2_F1 q := by
      unfold n77_ac2_F1
      refine tsum_congr fun n ↦ ?_
      rw [show 2 * n * n + 2 * 1 * n = 2 * n ^ 2 + 2 * n by ring]
    have hX : ∑' n, q ^ n / (qPochhammer q (q ^ 2) (n + 1) * qPochhammer (-q) q n) =
        n77_ac1_chi1 q := by
      unfold n77_ac1_chi1
      refine tsum_congr fun n ↦ ?_
      rw [qPochhammer_pow_succ_succ_eq hq]
    have hP : n77_ac2_phi1 (-q) =
        -q * ∑' m, (-1) ^ m * q ^ (m * m + 2 * 1 * m) * qPochhammer q (q ^ 2) m := by
      unfold n77_ac2_phi1
      rw [← tsum_mul_left]
      refine tsum_congr fun n ↦ ?_
      rw [(hphi n).1, (hphi n).2, hpow, show (n + 1) * (n + 1) = n * n + 2 * 1 * n + 1 by ring,
        pow_succ, pow_succ]
      ring
    rw [hF, hX] at h
    rw [hP, h]
    field_simp
    ring

end MockTheta.N77
