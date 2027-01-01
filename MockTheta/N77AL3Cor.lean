module

public import MockTheta.N77AL3P421
public import MockTheta.N77U4T324
public import QSeries.Analytic.RogersRamanujanProd
import Mathlib.Tactic

/-!
# Corollary 163 of v294 = Theorem 342 of v292 (the identity (★) of v55), by the Bailey route

Notation of v292 §0 and v294 §0: `G(Q) = Σ Q^{k²}/(Q; Q)ₖ`, `H(Q) = Σ Q^{k²+k}/(Q; Q)ₖ`
(`n77_al3_G`, `n77_al3_H`), `A`, `B` the false theta functions (`N73.n73a_falseA`, `n73a_falseB`),
`L(q) = Σ q^{2k²+2k}/((q²; q²)ₖ(1 − q^{2k+1}))` (`n77_al3_L`).

* `n77_al3_cor163`: **Corollary 163** `L(q) = ½[H(q²)A(q) + G(q²)B(q)]` for `|q| < 1`, from
  Theorem 345 (i), Lemma P421 and `θ_G = (Q; Q)_∞G`, `θ_H = (Q; Q)_∞H` (Jacobi's triple product and
  the Rogers–Ramanujan identities, `N77.n77_u4_AG`, `n77_u4_AH`, `rr_first_prod`, `rr_second_prod`);
  `q = 0` directly;
* `n77_al3_theorem342`: the same with all series written out, Theorem 342 of v292.
-/

@[expose] public section

open Finset QSeries.Analytic MockTheta.N26 MockTheta.N73
open scoped QTheory

noncomputable section

namespace MockTheta.N77

/-- `G(Q) = Σ_{k≥0} Q^{k²}/(Q; Q)ₖ`. -/
def n77_al3_G (Q : ℂ) : ℂ := ∑' k : ℕ, Q ^ (k ^ 2) / (Q; Q)_k

/-- `H(Q) = Σ_{k≥0} Q^{k²+k}/(Q; Q)ₖ`. -/
def n77_al3_H (Q : ℂ) : ℂ := ∑' k : ℕ, Q ^ (k ^ 2 + k) / (Q; Q)_k

lemma n77_al3_thetaG_eq {Q : ℂ} (hQ0 : Q ≠ 0) (hQ : ‖Q‖ < 1) :
    n77_al3_thetaG Q = (Q; Q)_∞ * n77_al3_G Q := by
  rw [n77_al3_thetaG, n77_u4_AG Q hQ0 hQ, n77_u1_G, n77_al3_G]
  congr 1
  exact (eq_inv_of_mul_eq_one_right (rr_first_prod hQ)).symm

lemma n77_al3_thetaH_eq {Q : ℂ} (hQ0 : Q ≠ 0) (hQ : ‖Q‖ < 1) :
    n77_al3_thetaH Q = (Q; Q)_∞ * n77_al3_H Q := by
  rw [n77_al3_thetaH, n77_u4_AH Q hQ0 hQ, n77_u1_H, n77_al3_H]
  congr 1
  exact (eq_inv_of_mul_eq_one_right (rr_second_prod hQ)).symm

lemma n77_al3_L_zero : n77_al3_L 0 = 1 := by
  rw [n77_al3_L, tsum_eq_single 0]
  · simp
  · intro k hk
    simp [hk]

lemma n77_al3_G_zero : n77_al3_G 0 = 1 := by
  rw [n77_al3_G, tsum_eq_single 0]
  · simp
  · intro k hk
    simp [hk]

lemma n77_al3_H_zero : n77_al3_H 0 = 1 := by
  rw [n77_al3_H, tsum_eq_single 0]
  · simp
  · intro k hk
    simp [hk]

lemma n77_al3_A_zero : n73a_falseA 0 = 1 := by
  rw [n73a_falseA, tsum_eq_single 1]
  · have : n26_p4_chiA 1 = 1 := by decide
    simp [this]
  · intro n hn
    by_cases h : (n ^ 2 - 1) / 120 = 0
    · have h1 : n ^ 2 < 121 := by omega
      have h2 : n < 11 := by
        by_contra hc
        rw [not_lt] at hc
        have := Nat.mul_le_mul hc hc
        nlinarith
      have : n26_p4_chiA (n : ℤ) = 0 := by
        interval_cases n <;> first | decide | exact absurd rfl hn
      simp [this]
    · simp [zero_pow h]

lemma n77_al3_B_zero : n73a_falseB 0 = 1 := by
  rw [n73a_falseB, tsum_eq_single 7]
  · have : n26_p4_chiB 7 = 1 := by decide
    simp [this]
  · intro n hn
    by_cases h : (n ^ 2 - 49) / 120 = 0
    · have h1 : n ^ 2 < 169 := by omega
      have h2 : n < 13 := by
        by_contra hc
        rw [not_lt] at hc
        have := Nat.mul_le_mul hc hc
        nlinarith
      have : n26_p4_chiB (n : ℤ) = 0 := by
        interval_cases n <;> first | decide | exact absurd rfl hn
      simp [this]
    · simp [zero_pow h]

/-- **Corollary 163** (v294): for `|q| < 1`,
`Σ_{k≥0} q^{2k²+2k}/((q²; q²)ₖ(1 − q^{2k+1})) = ½[H(q²)A(q) + G(q²)B(q)]`.

Scope: `q ∈ ℂ`, `|q| < 1`; `G`, `H` by their series, `A`, `B` the false theta series of v292 §0;
proved from Theorem 345 (i) and Lemma P421 with Jacobi's triple product and the
Rogers–Ramanujan identities for `θ_G`, `θ_H` (all formalised), and directly at `q = 0`.
[formalises: v294 Corollary 163] -/
theorem n77_al3_cor163 {q : ℂ} (hq : ‖q‖ < 1) :
    n77_al3_L q =
      1 / 2 * (n77_al3_H (q ^ 2) * n73a_falseA q + n77_al3_G (q ^ 2) * n73a_falseB q) := by
  rcases eq_or_ne q 0 with rfl | hq0
  · rw [n77_al3_L_zero, show (0 : ℂ) ^ 2 = 0 by norm_num, n77_al3_G_zero, n77_al3_H_zero,
      n77_al3_A_zero, n77_al3_B_zero]
    norm_num
  have hQ0 : q ^ 2 ≠ 0 := pow_ne_zero 2 hq0
  have hQ := n77_al3_sq_lt hq
  have hP : (q ^ 2; q ^ 2)_∞ ≠ 0 := qPochhammerInf_self_ne_zero hQ
  have h1 := n77_al3_theorem345_i hq
  rw [n77_al3_lemmaP421 hq, n77_al3_thetaG_eq hQ0 hQ, n77_al3_thetaH_eq hQ0 hQ] at h1
  apply mul_left_cancel₀ hP
  rw [h1]
  ring

/-- **Theorem 342** (v292), the identity (★) of v55: for `|q| < 1`,
`Σ_{k≥0} q^{2k²+2k}/((q²; q²)ₖ(1 − q^{2k+1})) = ½[H(q²)A(q) + G(q²)B(q)]`, with
`G(Q) = Σ Q^{k²}/(Q; Q)ₖ`, `H(Q) = Σ Q^{k²+k}/(Q; Q)ₖ` and the false theta functions `A`, `B`.

Scope: `q ∈ ℂ`, every `|q| < 1`, all series written out; proved via the v294 route (Corollary 163:
the Bailey pair of Lemma P420, the weak Bailey lemma, the lattice change and the finite check of
Lemma P421), not via the state integrals and the valence formula of v292; no hypotheses.
[formalises: v292 Theorem 342] -/
theorem n77_al3_theorem342 {q : ℂ} (hq : ‖q‖ < 1) :
    ∑' k : ℕ, q ^ (2 * k ^ 2 + 2 * k) / ((q ^ 2; q ^ 2)_k * (1 - q ^ (2 * k + 1))) =
      1 / 2 * ((∑' k : ℕ, (q ^ 2) ^ (k ^ 2 + k) / (q ^ 2; q ^ 2)_k) * n73a_falseA q +
        (∑' k : ℕ, (q ^ 2) ^ (k ^ 2) / (q ^ 2; q ^ 2)_k) * n73a_falseB q) :=
  n77_al3_cor163 hq

end MockTheta.N77
