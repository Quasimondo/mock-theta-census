module

public import MockTheta.N75LConeF4
import Mathlib.Tactic

/-!
# v204 Corollary 67 with BLR Proposition 3.2 proved (`F₄`: given the pair of Lemma 3.1)

`n75_l_F2` (BLR Proposition 3.2 for `F₂`, from Lemma 3.1 (3.3)–(3.4) and Bailey's lemma (2.5))
and `n75_l_F4` (for `F₄`, from Bailey's lemma (2.3), given the Bailey pair relative to `1` of
Lemma 3.1 (3.1)–(3.2), `n75_l_pair1`) replace the hypothesis `n75_c1_prop32` of
`n75_c1_cor67_pos`: the positive half of Corollary 67 (a) holds outright, and Corollary 67 holds
given the Bailey pair relative to `1` of Lemma 3.1 of the paper (a finite identity).
-/

@[expose] public section

open Complex Filter Topology Finset
open scoped Real

noncomputable section

namespace MockTheta.N75

open MockTheta.ZwegersS MockTheta.V209 MockTheta.N64

/-- Lemma 3.1 (3.1)–(3.2) of Bringmann–Lovejoy–Rolen for `0 < |q| < 1`:
`(α_n, H_n(k, ℓ; 1; q)χ_{n≠0})` is a Bailey pair relative to `1` (`n75_l_pair1`). -/
def n75_l_lemma31one (k ℓ : ℕ) : Prop := ∀ q : ℂ, q ≠ 0 → ‖q‖ < 1 → n75_l_pair1 k ℓ q

lemma n75_l_q2_ne (τ : ℂ) : cexp (2 * π * I * τ) ^ 2 ≠ 0 := pow_ne_zero _ (Complex.exp_ne_zero _)

/-- **Corollary 67** (v204), the positive half of (a): for `1 ≤ ℓ ≤ k`, `β = 2k + 1 − 2ℓ`,
`Im τ > 0`, `q = e(τ)`, the positive half of `u_{(2k,β)}` is `2q^{Q(a)}F₂(k, ℓ; q²)`.

Scope: the positive half is the series `n75_c1_posHalf` of the terms with `Q(r) > 0` of the
`K₀`-series of Lemma P225 (ii); `F₂` is the limit of the averaged partial sums `n75_c1_F2avg`.
Proposition 3.2 of the paper for `F₂` is proved (`n75_l_F2`). Not formalised: that the Maass
form of the paper is `e(B(a, b))·u` (literature); the negative half is `N64.n64_corollary67`.
[formalises: v204 Corollary 67 (positive half of a)] -/
theorem n75_l_cor67a_pos (k ℓ : ℕ) (hℓ1 : 1 ≤ ℓ) (hℓ : ℓ ≤ k) (τ : ℂ) (hτ : 0 < τ.im) :
    Tendsto (fun M ↦ 2 * cexp (2 * π * I * n64_Qa k (2 * k) (n75_c1_beta k ℓ) * τ) *
        n75_c1_F2avg k ℓ (cexp (2 * π * I * τ) ^ 2) M) atTop
      (𝓝 (n75_c1_posHalf k (2 * k) (n75_c1_beta k ℓ) τ)) := by
  have hβ : Odd (n75_c1_beta k ℓ) := ⟨k - ℓ, by rw [n75_c1_beta]; ring⟩
  have h2 := n75_l_F2 k ℓ hℓ1 hℓ (n75_l_q2_ne τ) (n75_c1_norm_q2 hτ)
  rw [n75_c1_posHalf, n64_pos_half (k := k) (even_two_mul _) hβ (by positivity) (by linarith)]
  convert h2.const_mul (2 * cexp (2 * π * I * n64_Qa k (2 * k) (n75_c1_beta k ℓ) * τ)) using 2
  ring

/-- **Corollary 67** (v204), the positive halves, given the Bailey pair relative to `1` of
Lemma 3.1 of the paper: the positive half of `u_{(2k,β)}` is `2q^{Q(a)}F₂(k, ℓ; q²)` and that of
`u_{(0,β)}` is `−q^{Q(a)}F₄(k, ℓ; q²)`.

Scope: as in `n75_c1_cor67_pos`; Proposition 3.2 of the paper is proved (`n75_l_F2`,
`n75_l_F4`), its `F₄` half from the hypothesis `n75_l_lemma31one k ℓ` (Lemma 3.1 (3.1)–(3.2) of
the paper, the Bailey pair relative to `1`, a finite identity; literature, not formalised).
[formalises: v204 Corollary 67 (positive halves, given the pair relative to 1 of BLR Lemma 3.1)] -/
theorem n75_l_cor67_pos (k ℓ : ℕ) (hℓ1 : 1 ≤ ℓ) (hℓ : ℓ ≤ k) (h31 : n75_l_lemma31one k ℓ)
    (τ : ℂ) (hτ : 0 < τ.im) :
    Tendsto (fun M ↦ 2 * cexp (2 * π * I * n64_Qa k (2 * k) (n75_c1_beta k ℓ) * τ) *
        n75_c1_F2avg k ℓ (cexp (2 * π * I * τ) ^ 2) M) atTop
      (𝓝 (n75_c1_posHalf k (2 * k) (n75_c1_beta k ℓ) τ)) ∧
    Tendsto (fun M ↦ -cexp (2 * π * I * n64_Qa k 0 (n75_c1_beta k ℓ) * τ) *
        n75_c1_F4part k ℓ (cexp (2 * π * I * τ) ^ 2) M) atTop
      (𝓝 (n75_c1_posHalf k 0 (n75_c1_beta k ℓ) τ)) := by
  have hβ : Odd (n75_c1_beta k ℓ) := ⟨k - ℓ, by rw [n75_c1_beta]; ring⟩
  refine ⟨n75_l_cor67a_pos k ℓ hℓ1 hℓ τ hτ, ?_⟩
  have h4' := n75_l_F4 k ℓ hℓ1 hℓ (n75_l_q2_ne τ) (n75_c1_norm_q2 hτ)
    (h31 _ (n75_l_q2_ne τ) (n75_c1_norm_q2 hτ))
  rw [n75_c1_posHalf, n64_pos_half (k := k) ⟨0, by norm_num⟩ hβ le_rfl (by positivity)]
  convert h4'.const_mul (-cexp (2 * π * I * n64_Qa k 0 (n75_c1_beta k ℓ) * τ)) using 2
  ring

/-- **Corollary 67** (v204), given the Bailey pair relative to `1` of Lemma 3.1 of the paper: the
negative halves (`N64.n64_corollary67`) and the positive halves (`n75_l_cor67_pos`).

Scope: as in `N64.n64_corollary67` and `n75_l_cor67_pos`; Proposition 3.2 of the paper is proved,
its `F₄` half from the hypothesis `n75_l_lemma31one k ℓ` (Lemma 3.1 (3.1)–(3.2) of the paper).
[formalises: v204 Corollary 67 (given the pair relative to 1 of BLR Lemma 3.1)] -/
theorem n75_l_cor67 :
    type_of% MockTheta.N64.n64_corollary67 ∧ type_of% (@n75_l_cor67_pos) :=
  ⟨MockTheta.N64.n64_corollary67, @n75_l_cor67_pos⟩

end MockTheta.N75
