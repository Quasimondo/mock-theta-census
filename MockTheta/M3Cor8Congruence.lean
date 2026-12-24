module

public import MockTheta.M2Cor8Modular
public import QSeries.Modular.ThetaCongruence
import Mathlib.Tactic

/-!
# v104 Corollary 8: `𝒜*`, `ℬ*` are modular functions on a congruence subgroup

`MockTheta.M2.corollary8_modular` shows that each of the eight functions `F = q^c Y`
(`Y = 𝒜*, ℬ*` for `F₁, F₃`, `ℓ = 1, 2`) is holomorphic on `ℍ`, has moderate growth at every cusp,
and is invariant under a subgroup of finite index of `Γ(N₀)`. Here the subgroup is shown to
contain a principal congruence subgroup:

* `m3_G_invariant`: `G(γτ) = G(τ)` for `γ ∈ Γ(m3_N)`, `m3_N = 128·210²·(30·70·3·3)`, for the
  theta quotient `G = (W₁(30τ)V₁(70τ) − W₂(30τ)V₂(70τ))/η(τ)²` of `M2Cor8Modular.lean`.
  With `η(τ) = −iΘ_{(−2/3, 0)}(3τ)` (`QSeries.Modular.eta_eq_thetaChar`) the factors are theta
  functions with characteristics in `(1/210)ℤ²` at the scalings `30, 70, 3, 3`, and
  `QSeries.Modular.exists_scaledLaw_cancel` (the multipliers through Gauss sums and their
  quadratic twists, `ThetaGauss.lean`, `ThetaCongruence.lean`) gives `ζ₃₀ζ₇₀ = ζ₃²`;
* `corollary8_congruence`: each `F` is invariant under `Γ(m3_N)`;
* `corollary8_whole`: the table, the products and the modularity, together.
-/

@[expose] public section

open Complex Finset Filter WithZero
open QSeries.Modular QSeries.Analytic
open UpperHalfPlane hiding I
open scoped Real MatrixGroups QTheory LaurentSeries

noncomputable section

namespace MockTheta.M3

open Theorem31 PropN V107 V104 M2

/-- The level `128·210²·(30·70·3·3)`. -/
def m3_N : ℕ := 128 * 210 ^ 2 * (2 * 15 * (2 * 35) * 3 * 3)

/-- The theta function of `η` at `3τ`: `Θ_{(−140/210, 0/210)}`. -/
def m3_Θη (w : ℂ) : ℂ := thetaChar ((-140 : ℤ) / ((210 : ℕ) : ℂ)) ((0 : ℤ) / ((210 : ℕ) : ℂ)) w

lemma m3_eta_sq {τ : ℂ} (hτ : 0 < τ.im) :
    ModularForm.eta τ ^ 2 = -(m3_Θη ((3 : ℕ) * τ) ^ 2) := by
  rw [eta_eq_thetaChar hτ, m3_Θη]
  have h1 : ((-140 : ℤ) : ℂ) / ((210 : ℕ) : ℂ) = -2 / 3 := by push_cast; norm_num
  have h2 : ((0 : ℤ) : ℂ) / ((210 : ℕ) : ℂ) = 0 := by simp
  rw [h1, h2, mul_pow, neg_sq, I_sq]
  push_cast
  ring

/-- The law of `W_{A,B,C}(2A·)` from the law of the theta functions at `2A`. -/
lemma m3_W_law {A m : ℕ} (hA : 0 < A) (hm : 105 = A * m) {γ : SL(2, ℤ)} {ζ : ℂ}
    (h : ScaledLaw 210 (2 * A) γ ζ) (B C : ℤ) (τ : ℍ) :
    m2_W A B C ((2 * A : ℕ) * ((γ • τ : ℍ) : ℂ)) =
      ζ * dnm γ τ ^ (1 / 2 : ℂ) * m2_W A B C ((2 * A : ℕ) * (τ : ℂ)) := by
  rw [m2_W_char hA hm, m2_W_char hA hm, h, h]
  ring

/-- **`G` is invariant under `Γ(m3_N)`**. -/
theorem m3_G_invariant (a₁ r₁ s₁ a₂ r₂ s₂ : ℤ) {γ : SL(2, ℤ)}
    (hγ : γ ∈ CongruenceSubgroup.Gamma m3_N) (τ : ℍ) :
    m2_G a₁ r₁ s₁ a₂ r₂ s₂ ((γ • τ : ℍ) : ℂ) = m2_G a₁ r₁ s₁ a₂ r₂ s₂ τ := by
  obtain ⟨ζ₁, ζ₂, ζ₃, ζ₄, hζ, l₁, l₂, l₃, l₄⟩ := exists_scaledLaw_cancel (L := 210)
    (M₁ := 2 * 15) (M₂ := 2 * 35) (M₃ := 3) (M₄ := 3) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) hγ
  have hS0 := sqrt_dnm_sq γ τ
  have hd := dnm_ne_zero γ τ
  set S := dnm γ τ ^ (1 / 2 : ℂ)
  have hS : S ≠ 0 := fun h0 ↦ by rw [h0, zero_pow two_ne_zero] at hS0; exact hd hS0.symm
  have hηγ := m3_eta_sq (γ • τ).im_pos
  have hητ := m3_eta_sq τ.im_pos
  have hΘ : m3_Θη ((3 : ℕ) * (τ : ℂ)) ≠ 0 := by
    intro h0
    rw [h0] at hητ
    exact ModularForm.eta_ne_zero τ.im_pos (pow_eq_zero_iff two_ne_zero |>.1 (by simpa using hητ))
  have e₃ : m3_Θη ((3 : ℕ) * ((γ • τ : ℍ) : ℂ)) = ζ₃ * S * m3_Θη ((3 : ℕ) * (τ : ℂ)) :=
    l₃ (-140) 0 τ
  have e₄ : m3_Θη ((3 : ℕ) * ((γ • τ : ℍ) : ℂ)) = ζ₄ * S * m3_Θη ((3 : ℕ) * (τ : ℂ)) :=
    l₄ (-140) 0 τ
  have h34 : ζ₃ = ζ₄ := by
    have := e₃.symm.trans e₄
    exact mul_right_cancel₀ hS (mul_right_cancel₀ hΘ this)
  rw [← h34] at hζ
  have hηγ0 := ModularForm.eta_ne_zero (γ • τ).im_pos
  have hητ0 := ModularForm.eta_ne_zero τ.im_pos
  unfold m2_G
  rw [m3_W_law (A := 15) (m := 7) (by norm_num) (by norm_num) l₁,
    m3_W_law (A := 15) (m := 7) (by norm_num) (by norm_num) l₁,
    m3_W_law (A := 35) (m := 3) (by norm_num) (by norm_num) l₂,
    m3_W_law (A := 35) (m := 3) (by norm_num) (by norm_num) l₂,
    div_eq_div_iff (pow_ne_zero 2 hηγ0) (pow_ne_zero 2 hητ0), hηγ, hητ, e₃]
  linear_combination (-(S ^ 2 * m3_Θη ((3 : ℕ) * (τ : ℂ)) ^ 2) *
    (m2_W 15 (5 - 3 * a₁) (5 + 3 * a₁) ((2 * 15 : ℕ) * (τ : ℂ)) *
      m2_W 35 (7 * r₁ - 5 * s₁) (7 * r₁ + 5 * s₁) ((2 * 35 : ℕ) * (τ : ℂ)) -
    m2_W 15 (5 - 3 * a₂) (5 + 3 * a₂) ((2 * 15 : ℕ) * (τ : ℂ)) *
      m2_W 35 (7 * r₂ - 5 * s₂) (7 * r₂ + 5 * s₂) ((2 * 35 : ℕ) * (τ : ℂ)))) * hζ

/-! ## Corollary 8 at congruence level -/

/-- The statement for one series: `m2_Cor8` (absolute convergence, holomorphy, moderate growth
at the cusps, invariance under a subgroup of finite index) and invariance of
`F(τ) = q^c Σ_k [X^k]Y qᵏ` under the congruence subgroup `Γ(m3_N)`. -/
def m3_Cor8 (Y : ℂ⸨X⸩) (c : ℚ) : Prop :=
  m2_Cor8 Y c ∧ ∀ γ ∈ CongruenceSubgroup.Gamma m3_N, ∀ τ : ℍ,
    cexp (2 * π * I * (c : ℂ) * ((γ • τ : ℍ) : ℂ)) *
        ∑' k : ℤ, Y.coeff k * qOf ((γ • τ : ℍ) : ℂ) ^ k =
      cexp (2 * π * I * (c : ℂ) * τ) * ∑' k : ℤ, Y.coeff k * qOf (τ : ℂ) ^ k

/-- One series: from the product form of Corollary 8 to the modular function on `Γ(m3_N)`. -/
theorem m3_entry {Y : ℂ⸨X⸩} {k₁ a₁ r₁ s₁ k₂ a₂ r₂ s₂ : ℤ} {c : ℚ} (hk₁ : -1 ≤ k₁)
    (hk₂ : -1 ≤ k₂) (ha₁ : 1 ≤ a₁ ∧ a₁ ≤ 4) (hr₁ : 1 ≤ r₁ ∧ r₁ ≤ 4) (hs₁ : 1 ≤ s₁ ∧ s₁ ≤ 4)
    (ha₂ : 1 ≤ a₂ ∧ a₂ ≤ 4) (hr₂ : 1 ≤ r₂ ∧ r₂ ≤ 4) (hs₂ : 1 ≤ s₂ ∧ s₂ ≤ 4)
    (h : ((pp : ℂ⸨X⸩); pp)_∞ ^ 2 * Y =
      pp ^ k₁ * Tser a₁ * NRS r₁ s₁ - pp ^ k₂ * Tser a₂ * NRS r₂ s₂)
    (hE₁ : (c : ℂ) + k₁ - ((5 - 3 * a₁ : ℤ) : ℂ) ^ 2 / 60 -
      ((7 * r₁ - 5 * s₁ : ℤ) : ℂ) ^ 2 / 140 + 1 / 12 = 0)
    (hE₂ : (c : ℂ) + k₂ - ((5 - 3 * a₂ : ℤ) : ℂ) ^ 2 / 60 -
      ((7 * r₂ - 5 * s₂ : ℤ) : ℂ) ^ 2 / 140 + 1 / 12 = 0) : m3_Cor8 Y c := by
  have hF : ∀ σ : ℍ, cexp (2 * π * I * (c : ℂ) * σ) * ∑' k : ℤ, Y.coeff k * qOf (σ : ℂ) ^ k =
      m2_G a₁ r₁ s₁ a₂ r₂ s₂ σ := fun σ ↦ by
    have hl := m2_link hk₁ hk₂ ha₁ hr₁ hs₁ ha₂ hr₂ hs₂ h (qOf_ne_zero σ) (norm_qOf_lt_one σ.im_pos)
    rw [hl.1.tsum_eq, m2_G_eq hE₁ hE₂ σ.im_pos]
  refine ⟨m2_entry hk₁ hk₂ ha₁ hr₁ hs₁ ha₂ hr₂ hs₂ h hE₁ hE₂, fun γ hγ τ ↦ ?_⟩
  rw [hF, hF, m3_G_invariant _ _ _ _ _ _ hγ]

/-- **Corollary 8** (v104), at congruence level: for each of the eight series `Y = 𝒜*, ℬ*`
(`F₁`, `F₃`, `ℓ = 1, 2`), `F(τ) = q^c Y(q)` (`c` as in `corollary8_modular`) is holomorphic on
`ℍ`, has moderate growth at every cusp, and is invariant under `Γ(m3_N)`,
`m3_N = 128·210²·(30·70·3·3)`. -/
theorem corollary8_congruence :
    m3_Cor8 (V104.R1 (aSeq (pp : ℂ⸨X⸩)) 0) (-4 / 105) ∧
    m3_Cor8 (V104.R1 (bSeq (pp : ℂ⸨X⸩)) 0) (16 / 21) ∧
    m3_Cor8 (V104.R1 (aSeq (pp : ℂ⸨X⸩)) 1) (-5 / 21) ∧
    m3_Cor8 (V104.R1 (bSeq (pp : ℂ⸨X⸩)) 1) (59 / 105) ∧
    m3_Cor8 (V104.R3 (aSeq (pp : ℂ⸨X⸩)) 0) (41 / 105) ∧
    m3_Cor8 (V104.R3 (bSeq (pp : ℂ⸨X⸩)) 0) (25 / 21) ∧
    m3_Cor8 (V104.R3 (aSeq (pp : ℂ⸨X⸩)) 1) (4 / 21) ∧
    m3_Cor8 (V104.R3 (bSeq (pp : ℂ⸨X⸩)) 1) (104 / 105) := by
  obtain ⟨c1, c2, c3, c4, c5, c6, c7, c8⟩ := corollary8_products (K := ℂ)
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · refine m3_entry (k₁ := 0) (a₁ := 2) (r₁ := 1) (s₁ := 1) (k₂ := 4)
      (a₂ := 3) (r₂ := 4) (s₂ := 1) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) ?_
      (by push_cast; norm_num) (by push_cast; norm_num)
    rw [c1]; simp only [zpow_ofNat]; ring
  · refine m3_entry (k₁ := 1) (a₁ := 2) (r₁ := 3) (s₁ := 1) (k₂ := 0)
      (a₂ := 3) (r₂ := 2) (s₂ := 1) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) ?_
      (by push_cast; norm_num) (by push_cast; norm_num)
    rw [c2]; simp only [zpow_ofNat]; ring
  · refine m3_entry (k₁ := 4) (a₁ := 1) (r₁ := 4) (s₁ := 1) (k₂ := 1)
      (a₂ := 4) (r₂ := 1) (s₂ := 1) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) ?_
      (by push_cast; norm_num) (by push_cast; norm_num)
    rw [c3]; simp only [zpow_ofNat]; ring
  · refine m3_entry (k₁ := 0) (a₁ := 1) (r₁ := 2) (s₁ := 1) (k₂ := 2)
      (a₂ := 4) (r₂ := 3) (s₂ := 1) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) ?_
      (by push_cast; norm_num) (by push_cast; norm_num)
    rw [c4]; simp only [zpow_ofNat]; ring
  · refine m3_entry (k₁ := 1) (a₁ := 3) (r₁ := 1) (s₁ := 4) (k₂ := 0)
      (a₂ := 2) (r₂ := 1) (s₂ := 3) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) ?_
      (by push_cast; norm_num) (by push_cast; norm_num)
    rw [c5]; simp only [zpow_ofNat]; ring
  · refine m3_entry (k₁ := -1) (a₁ := 3) (r₁ := 2) (s₁ := 3) (k₂ := -1)
      (a₂ := 2) (r₂ := 2) (s₂ := 4) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) ?_
      (by push_cast; norm_num) (by push_cast; norm_num)
    rw [c6]; simp only [zpow_neg_one]; ring
  · refine m3_entry (k₁ := 1) (a₁ := 4) (r₁ := 1) (s₁ := 3) (k₂ := 1)
      (a₂ := 1) (r₂ := 1) (s₂ := 4) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) ?_
      (by push_cast; norm_num) (by push_cast; norm_num)
    rw [c7]; simp only [zpow_ofNat]; ring
  · refine m3_entry (k₁ := 0) (a₁ := 4) (r₁ := 2) (s₁ := 4) (k₂ := -1)
      (a₂ := 1) (r₂ := 2) (s₂ := 3) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) ?_
      (by push_cast; norm_num) (by push_cast; norm_num)
    rw [c8]; simp only [zpow_neg_one, zpow_ofNat]; ring

variable {K : Type*} [Field K]

/-- **Corollary 8** (v104), whole: (i) the table: `(Q)∞𝒜*`, `(Q)∞ℬ*` in terms of Rogers' series
`z_{ij}` and the characters `N(r, s)` (over any field `K`); (ii) the products: `(Q)∞²𝒜*`,
`(Q)∞²ℬ*` are differences of two products `T_a·N(r, s)` of theta series (over `K`); (iii) "so
`𝒜*`, `ℬ*` are modular functions": for each of the eight series, `F(τ) = q^c Y(q)` converges
absolutely, is holomorphic on `ℍ`, has moderate growth at every cusp and is invariant under the
congruence subgroup `Γ(m3_N)`, `m3_N = 128·210²·(30·70·3·3)` (`m3_Cor8`).

Scope: (i), (ii) as `corollary8`, `corollary8_products` (formal Laurent series in `Q = X`);
(iii) for `Y ∈ ℂ⸨X⸩` and the analytic function `Σ_{k∈ℤ} [X^k]Y qᵏ`, `q = e^{2πiτ}`, with
`c ∈ {−4/105, 16/21, −5/21, 59/105, 41/105, 25/21, 4/21, 104/105}`. "Modular function" is
read as: holomorphic on `ℍ`, invariant under a principal congruence subgroup, at most
exponential growth in `Im τ` at every cusp (so meromorphic at the cusps); the level `m3_N`
is not optimised. The congruence level uses the theta multiplier through quadratic Gauss sums
(`QSeries.Modular.thetaChar_scaled_gauss`) and their quadratic twists, not the full Jacobi-symbol
formula; the theta identities (M14) are not part of the corollary.

[formalises: v104 Corollary 8] -/
theorem corollary8_whole :
    (((pp : K⸨X⸩); pp)_∞ * V104.R1 (aSeq pp) 0 = zR 0 0 * NRS 1 1 - pp ^ 4 * zR 0 1 * NRS 4 1 ∧
    ((pp : K⸨X⸩); pp)_∞ * V104.R1 (bSeq pp) 0 = pp * zR 0 0 * NRS 3 1 - zR 0 1 * NRS 2 1 ∧
    ((pp : K⸨X⸩); pp)_∞ * V104.R1 (aSeq pp) 1 = pp ^ 4 * zR 1 0 * NRS 4 1 - pp * zR 1 1 * NRS 1 1 ∧
    ((pp : K⸨X⸩); pp)_∞ * V104.R1 (bSeq pp) 1 = zR 1 0 * NRS 2 1 - pp ^ 2 * zR 1 1 * NRS 3 1 ∧
    ((pp : K⸨X⸩); pp)_∞ * V104.R3 (aSeq pp) 0 = -(zR 0 0 * NRS 1 3) + pp * zR 0 1 * NRS 1 4 ∧
    ((pp : K⸨X⸩); pp)_∞ * V104.R3 (bSeq pp) 0 =
      (pp : K⸨X⸩)⁻¹ * (-(zR 0 0 * NRS 2 4) + zR 0 1 * NRS 2 3) ∧
    ((pp : K⸨X⸩); pp)_∞ * V104.R3 (aSeq pp) 1 = pp * zR 1 1 * NRS 1 3 - pp * zR 1 0 * NRS 1 4 ∧
    ((pp : K⸨X⸩); pp)_∞ * V104.R3 (bSeq pp) 1 =
      zR 1 1 * NRS 2 4 - (pp : K⸨X⸩)⁻¹ * zR 1 0 * NRS 2 3) ∧
    (((pp : K⸨X⸩); pp)_∞ ^ 2 * V104.R1 (aSeq pp) 0 = Tser 2 * NRS 1 1 - pp ^ 4 * Tser 3 * NRS 4 1 ∧
    ((pp : K⸨X⸩); pp)_∞ ^ 2 * V104.R1 (bSeq pp) 0 = pp * Tser 2 * NRS 3 1 - Tser 3 * NRS 2 1 ∧
    ((pp : K⸨X⸩); pp)_∞ ^ 2 * V104.R1 (aSeq pp) 1 =
      pp ^ 4 * Tser 1 * NRS 4 1 - pp * Tser 4 * NRS 1 1 ∧
    ((pp : K⸨X⸩); pp)_∞ ^ 2 * V104.R1 (bSeq pp) 1 = Tser 1 * NRS 2 1 - pp ^ 2 * Tser 4 * NRS 3 1 ∧
    ((pp : K⸨X⸩); pp)_∞ ^ 2 * V104.R3 (aSeq pp) 0 = -(Tser 2 * NRS 1 3) + pp * Tser 3 * NRS 1 4 ∧
    ((pp : K⸨X⸩); pp)_∞ ^ 2 * V104.R3 (bSeq pp) 0 =
      (pp : K⸨X⸩)⁻¹ * (-(Tser 2 * NRS 2 4) + Tser 3 * NRS 2 3) ∧
    ((pp : K⸨X⸩); pp)_∞ ^ 2 * V104.R3 (aSeq pp) 1 = pp * Tser 4 * NRS 1 3 - pp * Tser 1 * NRS 1 4 ∧
    ((pp : K⸨X⸩); pp)_∞ ^ 2 * V104.R3 (bSeq pp) 1 =
      Tser 4 * NRS 2 4 - (pp : K⸨X⸩)⁻¹ * Tser 1 * NRS 2 3) ∧
    (m3_Cor8 (V104.R1 (aSeq (pp : ℂ⸨X⸩)) 0) (-4 / 105) ∧
    m3_Cor8 (V104.R1 (bSeq (pp : ℂ⸨X⸩)) 0) (16 / 21) ∧
    m3_Cor8 (V104.R1 (aSeq (pp : ℂ⸨X⸩)) 1) (-5 / 21) ∧
    m3_Cor8 (V104.R1 (bSeq (pp : ℂ⸨X⸩)) 1) (59 / 105) ∧
    m3_Cor8 (V104.R3 (aSeq (pp : ℂ⸨X⸩)) 0) (41 / 105) ∧
    m3_Cor8 (V104.R3 (bSeq (pp : ℂ⸨X⸩)) 0) (25 / 21) ∧
    m3_Cor8 (V104.R3 (aSeq (pp : ℂ⸨X⸩)) 1) (4 / 21) ∧
    m3_Cor8 (V104.R3 (bSeq (pp : ℂ⸨X⸩)) 1) (104 / 105)) :=
  ⟨corollary8, corollary8_products, corollary8_congruence⟩

end MockTheta.M3

