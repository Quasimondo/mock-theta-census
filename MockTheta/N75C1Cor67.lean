module

public import MockTheta.N64ALemmaP225
public import MockTheta.N6V251T278
public import MockTheta.N64BCor67
import Mathlib.Tactic

/-!
# v204 Corollary 67: the positive halves, given Proposition 3.2 of Bringmann–Lovejoy–Rolen

`F₂(k, ℓ; q) = Σ_{n≥0} (−1)ⁿ(q²; q²)_n H_n(k, ℓ; 0; q)` (the average of the even and the odd
partial sums) and `F₄(k, ℓ; q) = 2Σ_{n≥1} (q²; q²)_{n−1}(−q)ⁿ H_n(k, ℓ; 1; q)`, with `H_n` of
v101 §1 (`N6.n6_t278_H`). Proposition 3.2 of the paper (arXiv:1603.01783, literature) says
`2F₂(k, ℓ; q) = 𝒩⁺_{(2k,β)}(q)` and `F₄(k, ℓ; q) = −𝒩⁺_{(0,β)}(q)`, `β = 2k + 1 − 2ℓ`
(`n75_c1_prop32`, a hypothesis here). With Lemma P225 (ii) (the positive half of `u_{α,β}` is
`q^{Q(a)}𝒩⁺_{(α,β)}(q²)`, `N64.n64_pos_half`) this gives the positive halves of Corollary 67 (a),
(b): `2q^{Q(a)}F₂(k, ℓ; q²)` and `−q^{Q(a)}F₄(k, ℓ; q²)`.
-/

@[expose] public section

open Complex Filter Topology Finset
open scoped Real

noncomputable section

namespace MockTheta.N75

open MockTheta.ZwegersS MockTheta.V209 MockTheta.N64

/-- The partial sum `Σ_{n<M} (−1)ⁿ(q²; q²)_n H_n(k, ℓ; 0; q)` of `F₂(k, ℓ; q)`. -/
def n75_c1_F2part (k ℓ : ℕ) (q : ℂ) (M : ℕ) : ℂ :=
  ∑ n ∈ range M, (-1) ^ n * qPochhammer (q ^ 2) (q ^ 2) n * N6.n6_t278_H q k ℓ 0 n

/-- The average of the partial sums with `2M` and `2M + 1` terms of `F₂(k, ℓ; q)`. -/
def n75_c1_F2avg (k ℓ : ℕ) (q : ℂ) (M : ℕ) : ℂ :=
  (n75_c1_F2part k ℓ q (2 * M) + n75_c1_F2part k ℓ q (2 * M + 1)) / 2

/-- The partial sum `2Σ_{n=1}^{M} (q²; q²)_{n−1}(−q)ⁿ H_n(k, ℓ; 1; q)` of `F₄(k, ℓ; q)`. -/
def n75_c1_F4part (k ℓ : ℕ) (q : ℂ) (M : ℕ) : ℂ :=
  2 * ∑ r ∈ range M, qPochhammer (q ^ 2) (q ^ 2) r * (-q) ^ (r + 1) * N6.n6_t278_H q k ℓ 1 (r + 1)

/-- `β = 2k + 1 − 2ℓ`. -/
def n75_c1_beta (k ℓ : ℕ) : ℤ := 2 * k + 1 - 2 * ℓ

/-- Proposition 3.2 of Bringmann–Lovejoy–Rolen for `(k, ℓ)`, for `|q| < 1`:
`F₂(k, ℓ; q) = 𝒩⁺_{(2k,β)}(q)/2` (the averaged partial sums converge to it) and
`F₄(k, ℓ; q) = −𝒩⁺_{(0,β)}(q)`. -/
def n75_c1_prop32 (k ℓ : ℕ) : Prop :=
  ∀ q : ℂ, ‖q‖ < 1 →
    Tendsto (n75_c1_F2avg k ℓ q) atTop (𝓝 (n64_Nplus k (2 * k) (n75_c1_beta k ℓ) q / 2)) ∧
    Tendsto (n75_c1_F4part k ℓ q) atTop (𝓝 (-n64_Nplus k 0 (n75_c1_beta k ℓ) q))

/-- The positive half of `u_{α,β}`: `Σ_{Q(r)>0} w(r)(−1)^{n+ν}q^{Q(r)}`, `q^x = e(xτ)`. -/
def n75_c1_posHalf (k : ℕ) (α β : ℤ) (τ : ℂ) : ℂ :=
  ∑' n : ℤ × ℤ, (if 0 < QQ k (pt (ev k α β) n) then
    ((rhoA k (pt (ev k α β) n) + rhoP k (pt (ev k α β) n) : ℝ) : ℂ) * (-1) ^ (n.1 + n.2) *
      cexp (2 * π * I * QQ k (pt (ev k α β) n) * τ) else 0)

lemma n75_c1_norm_q2 {τ : ℂ} (hτ : 0 < τ.im) : ‖cexp (2 * π * I * τ) ^ 2‖ < 1 := by
  rw [norm_pow, Complex.norm_exp]
  have h : (2 * π * I * τ).re = -(2 * π * τ.im) := by simp
  rw [h]
  exact pow_lt_one₀ (Real.exp_pos _).le (Real.exp_lt_one_iff.2 (by nlinarith [Real.pi_pos]))
    two_ne_zero

/-- **Corollary 67** (v204), the positive halves, given Proposition 3.2 of the paper: for
`1 ≤ ℓ ≤ k`, `β = 2k + 1 − 2ℓ`, `Im τ > 0`, `q = e(τ)`, the positive half of `u_{(2k,β)}` is
`2q^{Q(a)}F₂(k, ℓ; q²)` and that of `u_{(0,β)}` is `−q^{Q(a)}F₄(k, ℓ; q²)`.

Scope: the positive half is the series `n75_c1_posHalf` of the terms with `Q(r) > 0` of the
`K₀`-series of Lemma P225 (ii); `F₂`, `F₄` are the limits of the averaged partial sums
`n75_c1_F2avg`, respectively of the partial sums `n75_c1_F4part`; Proposition 3.2 of the paper is
the hypothesis `n75_c1_prop32 k ℓ`. Not formalised: Proposition 3.2 itself and that the Maass
forms of the paper are `e(B(a, b))·u` (literature); the negative halves are
`N64.n64_corollary67`.
[formalises: v204 Corollary 67 (positive halves, given Proposition 3.2 of the paper)] -/
theorem n75_c1_cor67_pos (k ℓ : ℕ) (_hℓ1 : 1 ≤ ℓ) (_hℓ : ℓ ≤ k) (h32 : n75_c1_prop32 k ℓ)
    (τ : ℂ) (hτ : 0 < τ.im) :
    Tendsto (fun M ↦ 2 * cexp (2 * π * I * n64_Qa k (2 * k) (n75_c1_beta k ℓ) * τ) *
        n75_c1_F2avg k ℓ (cexp (2 * π * I * τ) ^ 2) M) atTop
      (𝓝 (n75_c1_posHalf k (2 * k) (n75_c1_beta k ℓ) τ)) ∧
    Tendsto (fun M ↦ -cexp (2 * π * I * n64_Qa k 0 (n75_c1_beta k ℓ) * τ) *
        n75_c1_F4part k ℓ (cexp (2 * π * I * τ) ^ 2) M) atTop
      (𝓝 (n75_c1_posHalf k 0 (n75_c1_beta k ℓ) τ)) := by
  have hβ : Odd (n75_c1_beta k ℓ) := ⟨k - ℓ, by rw [n75_c1_beta]; ring⟩
  obtain ⟨h2, h4⟩ := h32 _ (n75_c1_norm_q2 hτ)
  constructor
  · rw [n75_c1_posHalf, n64_pos_half (k := k) (even_two_mul _) hβ (by positivity) (by linarith)]
    convert h2.const_mul (2 * cexp (2 * π * I * n64_Qa k (2 * k) (n75_c1_beta k ℓ) * τ))
      using 2
    ring
  · rw [n75_c1_posHalf, n64_pos_half (k := k) ⟨0, by norm_num⟩ hβ le_rfl (by positivity)]
    convert h4.const_mul (-cexp (2 * π * I * n64_Qa k 0 (n75_c1_beta k ℓ) * τ)) using 2
    ring

/-- **Corollary 67** (v204), given Proposition 3.2 of the paper: the negative halves
(`N64.n64_corollary67`, including `Φ_{a,b} = e(B(a, b))·u_{α,β}`) and the positive halves
(`n75_c1_cor67_pos`).

Scope: as in `N64.n64_corollary67` and `n75_c1_cor67_pos`; Proposition 3.2 of the paper
(literature) is the hypothesis `n75_c1_prop32 k ℓ` of the second part.
[formalises: v204 Corollary 67 (given Proposition 3.2 of the paper)] -/
theorem n75_c1_cor67 :
    type_of% MockTheta.N64.n64_corollary67 ∧ type_of% (@n75_c1_cor67_pos) :=
  ⟨MockTheta.N64.n64_corollary67, @n75_c1_cor67_pos⟩

end MockTheta.N75
