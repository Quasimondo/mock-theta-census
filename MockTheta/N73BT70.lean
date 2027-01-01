module

public import MockTheta.N61S
public import MockTheta.N73BP44
public import QSeries.Modular.Weber
import Mathlib.Tactic

/-!
# v75 Theorem 70: the other halves satisfy the law of the pair (given the analytic Lemma P43)

Notation of v39, v75 above the axis (`MockTheta.N61S`): `Im τ > 0`, `r = e^{πiτ}`, a prime means
"at `−1/τ`", `w = (u, v)` (`n58_gp_w r`), the law `w = N + M·w′` (`n58_gp_law`),
`D₊ = r^{−1/12}(r²;r²)∞·(A₁, −A₂/r)` (`n61_Dp`) with `D₊ = M·D₊′` (`n61_s_ii`),
`𝔣(τ) = r^{−1/24}(−r; r²)∞` (`weberF`), the other halves `w̌ = (ǔ, v̌)` (`n73b_uc`, `n73b_vc`) and
the bilateral vector `𝔟 = w − w̌` (`n73b_t70_b`).
-/

@[expose] public section

open Complex Matrix
open scoped Real

noncomputable section

namespace MockTheta.N73

open MockTheta.Z9 MockTheta.N54 MockTheta.N58 MockTheta.N61 QSeries.Modular

/-- `w̌ = (ǔ, v̌)` at `r = e^{πiτ}`. -/
def n73b_t70_wc (τ : ℂ) : Fin 2 → ℂ := ![n73b_uc (n54_d_r τ), n73b_vc (n54_d_r τ)]

/-- `𝔟 = (𝒰(−1), 𝒰(−r²)) = w − w̌`: each bilateral sum is the sum of its half `n ≥ 0` (`u`, `v`)
and its half `n < 0` (`−ǔ`, `−v̌`). -/
def n73b_t70_b (τ : ℂ) : Fin 2 → ℂ := n58_gp_w (n54_d_r τ) - n73b_t70_wc τ

/-- `𝔣^{−2}·D₊` satisfies the homogeneous law: `𝔣^{−2}D₊ = M·(𝔣^{−2}D₊)′`. -/
lemma n73b_t70_hom {τ : ℂ} (hτ : 0 < τ.im) :
    n54_d_M τ *ᵥ (weberF (-1 / τ) ^ (-2 : ℤ) • n61_Dp (-1 / τ)) =
      weberF τ ^ (-2 : ℤ) • n61_Dp τ := by
  rw [Matrix.mulVec_smul, (n61_s_ii hτ).1, weberF_neg_inv hτ]

/-- **Theorem 70** of v75, given the analytic form of Lemma P43. For `Im τ > 0`:
`𝔟(τ) = M(τ)·𝔟(−1/τ)`, and `w̌(r) = N(τ) + M(τ)·w̌(r̃)`.

Scope: `𝔟 = (𝒰(−1), 𝒰(−r²))` is written as `w − w̌` (`n73b_t70_b`), the sum of the two halves
of the bilateral sums. The input is Lemma P43 in the analytic form `𝔟 = 𝔣^{−2}·D₊` on
`Im τ > 0` (hypothesis `hP43`); Lemma P43 is formalised only as an identity of formal Laurent
series (`V75.lemmaP43`), and its evaluation at `r = e^{πiτ}` is not formalised. The other input,
`D₊ = M·D₊′` (Proposition S (ii) of v39), is `n61_s_ii`, and `𝔣(−1/τ) = 𝔣(τ)` is
`QSeries.Modular.weberF_neg_inv`. The Corollary (the scalar form) is not formalised here.
[formalises: v75 Theorem 70 (given the analytic form of Lemma P43)] -/
theorem n73b_theorem70
    (hP43 : ∀ τ : ℂ, 0 < τ.im → n73b_t70_b τ = weberF τ ^ (-2 : ℤ) • n61_Dp τ) :
    ∀ τ : ℂ, 0 < τ.im →
      n73b_t70_b τ = n54_d_M τ *ᵥ n73b_t70_b (-1 / τ) ∧
        n73b_t70_wc τ = n58_gp_N τ + n54_d_M τ *ᵥ n73b_t70_wc (-1 / τ) := by
  intro τ hτ
  have hτ' := z9_im_neg_inv hτ
  have hb : n73b_t70_b τ = n54_d_M τ *ᵥ n73b_t70_b (-1 / τ) := by
    rw [hP43 τ hτ, hP43 _ hτ', n73b_t70_hom hτ]
  refine ⟨hb, ?_⟩
  have hl := n58_gp_law hτ
  have e1 : n73b_t70_wc τ = n58_gp_w (n54_d_r τ) - n73b_t70_b τ := by
    rw [n73b_t70_b]; abel
  have e2 : n73b_t70_wc (-1 / τ) = n58_gp_w (n54_d_r (-1 / τ)) - n73b_t70_b (-1 / τ) := by
    rw [n73b_t70_b]; abel
  rw [e1, e2, Matrix.mulVec_sub, hb, hl]
  abel

end MockTheta.N73
