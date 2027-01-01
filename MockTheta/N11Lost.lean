module

public import MockTheta.N12Watson
public import QSeries.Modular.RogersRamanujanVector
import Mathlib.Tactic

/-!
# The two Lost Notebook relations for `ψ₀`, `ψ₁`

For `|q| < 1`, with the series of `MockTheta/N6C101.lean` and Ramanujan's
`ψ(Q) = (Q²; Q²)_∞/(Q; Q²)_∞` (`QSeries.Modular.ramPsi`; `2q^{1/4}ψ(q²) = θ₂(q)`,
`QSeries.Modular.th2_eq`):

* `n11_psi0_odd`: `ψ₀(q) − ψ₀(−q) = 2qψ(q²)H(q⁴)`;
* `n11_psi1_even`: `ψ₁(q) + ψ₁(−q) = 2ψ(q²)G(q⁴)`;
* `n11_lost0`: `ψ₀(q) − F₀(q²) + 1 = qψ(q²)H(q⁴)`;
* `n11_lost1`: `ψ₁(q) − qF₁(q²) = ψ(q²)G(q⁴)`

(the Lost Notebook relations quoted in `docs/addendum-v30.md` §1). They are the even part in `u`
of `Ψ(Q, u) = Σ_k (−1)^k Q^{k(k−1)/2} u^k (Q²; Q²)_∞/((Q; Q)_k (Q^{k+1}; Q²)_∞)`
(`N12.n12_hasSum_PsiS`), whose odd part gives Watson's relations in `MockTheta/N12Watson.lean`:
the terms `k = 2l` are `ψ(Q) Q^{l(2l−1)} u^{2l}/(Q²; Q²)_l`.
-/

@[expose] public section

open Complex Finset Filter Topology
open scoped QTheory Real

noncomputable section

namespace MockTheta.N11

open N6 N12 QSeries.Analytic QSeries.Modular QSeries.Identities

variable {q : ℂ}

lemma n11_choose_even (l : ℕ) : (2 * l).choose 2 + l = 2 * l ^ 2 := by
  have := n12_two_mul_choose (2 * l)
  have e : (2 * l) ^ 2 = 4 * l ^ 2 := by ring
  omega

lemma n11_poch_odd_ne_zero {Q : ℂ} (hQ : ‖Q‖ < 1) : (Q; Q ^ 2)_∞ ≠ 0 :=
  qPochhammerInf_ne_zero Q (norm_sq_lt_one hQ) fun i h ↦ by
    have h1 : ‖Q * (Q ^ 2) ^ i‖ < 1 := by
      rw [← pow_mul, ← pow_succ', norm_pow]
      exact pow_lt_one₀ (norm_nonneg Q) hQ (by omega)
    rw [h, norm_one] at h1
    exact lt_irrefl _ h1

/-- The even part of `Ψ(Q, ·)`:
`Ψ(Q, u) + Ψ(Q, −u) = 2ψ(Q) Σ_l Q^{l(2l−1)} u^{2l}/(Q²; Q²)_l`. -/
lemma n11_hasSum_PsiS_even {Q : ℂ} (hQ : ‖Q‖ < 1) (u : ℂ) :
    HasSum (fun l : ℕ ↦ 2 * ramPsi Q * (Q ^ (2 * l).choose 2 * u ^ (2 * l) / (Q ^ 2; Q ^ 2)_l))
      (n12_PsiS Q u + n12_PsiS Q (-u)) := by
  have hQ2 := norm_sq_lt_one hQ
  set g : ℕ → ℂ := fun k ↦ eulerCoeff Q k * (u ^ k + (-u) ^ k) *
    ((Q ^ 2; Q ^ 2)_∞ / (Q * Q ^ k; Q ^ 2)_∞) with hg
  have h : HasSum g (n12_PsiS Q u + n12_PsiS Q (-u)) :=
    ((n12_hasSum_PsiS hQ u).add (n12_hasSum_PsiS hQ (-u))).congr_fun fun k ↦ by
      rw [hg]; ring
  have ho : HasSum (fun l : ℕ ↦ g (2 * l + 1)) 0 :=
    hasSum_zero.congr_fun fun l ↦ by
      rw [hg]
      simp only [(odd_two_mul_add_one l).neg_pow, add_neg_cancel, mul_zero, zero_mul]
  have he : Summable fun l : ℕ ↦ g (2 * l) :=
    h.summable.comp_injective (mul_right_injective₀ two_ne_zero)
  have e := h.unique (he.hasSum.even_add_odd ho)
  rw [add_zero] at e
  rw [e]
  refine he.hasSum.congr_fun fun l ↦ ?_
  have hP := qPochhammer_self_ne_zero hQ (2 * l)
  have e1 := qPochhammer_two_mul Q Q l
  rw [← pow_two] at e1
  rw [e1] at hP
  have hO := n11_poch_odd_ne_zero hQ
  have e2 := qPochhammerInf_eq_qPochhammer_mul Q hQ2 l
  rw [e2] at hO
  have hP1 : (Q; Q ^ 2)_l ≠ 0 := left_ne_zero_of_mul hP
  have hP2 : (Q ^ 2; Q ^ 2)_l ≠ 0 := right_ne_zero_of_mul hP
  have hX : (Q * (Q ^ 2) ^ l; Q ^ 2)_∞ ≠ 0 := right_ne_zero_of_mul hO
  rw [hg]
  simp only
  rw [(even_two_mul l).neg_pow, eulerCoeff, (even_two_mul l).neg_one_pow, e1, ramPsi, e2,
    show Q * Q ^ (2 * l) = Q * (Q ^ 2) ^ l by rw [pow_mul]]
  field_simp
  ring

/-- **The even part of `ψ₁`**: `ψ₁(q) + ψ₁(−q) = 2ψ(q²)G(q⁴)` for `|q| < 1`. -/
theorem n11_psi1_even (hq : ‖q‖ < 1) :
    n6_c101_psi1 q + n6_c101_psi1 (-q) = 2 * ramPsi (q ^ 2) * n6_c101_G (q ^ 4) := by
  have hq' : ‖-q‖ < 1 := by rwa [norm_neg]
  have h := (n11_hasSum_PsiS_even (norm_sq_lt_one hq) q).tsum_eq
  rw [n12_psi1_eq hq, n12_psi1_eq hq', neg_sq, neg_neg, add_comm, ← h, tsum_mul_left,
    n6_c101_G]
  congr 1
  refine tsum_congr fun l ↦ ?_
  have e := n11_choose_even l
  rw [← pow_mul, ← pow_mul, ← pow_mul, ← pow_add,
    show 2 * (2 * l).choose 2 + 2 * l = 4 * l ^ 2 by linarith]

/-- **The odd part of `ψ₀`**: `ψ₀(q) − ψ₀(−q) = 2qψ(q²)H(q⁴)` for `|q| < 1`. -/
theorem n11_psi0_odd (hq : ‖q‖ < 1) :
    n6_c101_psi0 q - n6_c101_psi0 (-q) = 2 * q * ramPsi (q ^ 2) * n6_c101_H (q ^ 4) := by
  have hq' : ‖-q‖ < 1 := by rwa [norm_neg]
  have h := (n11_hasSum_PsiS_even (norm_sq_lt_one hq) (q ^ 3)).tsum_eq
  rw [n12_psi0_eq hq, n12_psi0_eq hq', neg_sq, (by decide : Odd 3).neg_pow, neg_neg,
    show q * n12_PsiS (q ^ 2) (-q ^ 3) - -q * n12_PsiS (q ^ 2) (q ^ 3) =
      q * (n12_PsiS (q ^ 2) (q ^ 3) + n12_PsiS (q ^ 2) (-q ^ 3)) by ring, ← h, tsum_mul_left,
    n6_c101_H]
  rw [show 2 * q * ramPsi (q ^ 2) * ∑' n : ℕ, (q ^ 4) ^ (n ^ 2 + n) / (q ^ 4; q ^ 4)_n =
    q * (2 * ramPsi (q ^ 2) * ∑' n : ℕ, (q ^ 4) ^ (n ^ 2 + n) / (q ^ 4; q ^ 4)_n) by ring]
  congr 2
  refine tsum_congr fun l ↦ ?_
  have e := n11_choose_even l
  rw [← pow_mul, ← pow_mul, ← pow_mul, ← pow_mul, ← pow_add,
    show 2 * (2 * l).choose 2 + 3 * (2 * l) = 4 * (l ^ 2 + l) by linarith]

/-- **The Lost Notebook relation** `ψ₀(q) − F₀(q²) + 1 = qψ(q²)H(q⁴)` for `|q| < 1`
(`docs/addendum-v30.md` §1), `ψ(Q) = (Q²; Q²)_∞/(Q; Q²)_∞`. -/
theorem n11_lost0 (hq : ‖q‖ < 1) :
    n6_c101_psi0 q - n6_c101_F0 (q ^ 2) + 1 = q * ramPsi (q ^ 2) * n6_c101_H (q ^ 4) := by
  linear_combination (n12_psi0_even hq) / 2 + (n11_psi0_odd hq) / 2

/-- **The Lost Notebook relation** `ψ₁(q) − qF₁(q²) = ψ(q²)G(q⁴)` for `|q| < 1`
(`docs/addendum-v30.md` §1). -/
theorem n11_lost1 (hq : ‖q‖ < 1) :
    n6_c101_psi1 q - q * n6_c101_F1 (q ^ 2) = ramPsi (q ^ 2) * n6_c101_G (q ^ 4) := by
  linear_combination (n12_psi1_odd hq) / 2 + (n11_psi1_even hq) / 2

end MockTheta.N11
