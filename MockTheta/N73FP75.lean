module

public import MockTheta.N73FP73
public import QSeries.Analytic.MaassLValues
import Mathlib.Tactic

/-!
# v97 Lemma P75 and v98 Lemma P77: the expansion of the period function at `0`

Setting of Lemma P71 with `s = ½` (`n73f_Setting`): a vector `U` of Maass forms with
`U(−1/z) = W·U(z)`, `W² = 1`, holomorphic halves `F` (`N65.n65fF`), and `Ψ` a holomorphic
function on `ℂ ∖ (−∞, 0]` equal to `F(z) − z⁻¹W F(−1/z)` off the real axis (Lemma P71).
`L*_ε(ρ) = ∫₀^∞ U_ε(y) y^{ρ−1} dy` with `U₀(y) = Σ_m A_{k,m} K₀(2π|m + κ_k|y)` and
`U₁(y) = y Σ_m (m + κ_k) A_{k,m} K₀(2π|m + κ_k|y)` (`n73fLstar0`, `n73fLstar1`).
The analysis is `QSeries.Analytic.maass_period_expansion` (moving the line of the Mellin–Barnes
integral of `Ψ` to the left past the poles of the Gamma factors) and
`QSeries.Analytic.MaassLValues`.

* `n73f_lemmaP75`: `Ψ(z) = 2L*₁(0) + O(|z|^c)` and `Ψ(z) = O(|z|^{−C})` on `|arg z| ≤ π − δ`;
* `n73f_lemmaP77_i`, `n73f_lemmaP77_ii`, `n73f_lemmaP77`: the complete expansion
  `Ψ(z) = Σ_{k<K} C_k z^k + O(|z|^K)` and `C_k = ½((2πi)^k/k!)L_{k+1}(−k) = ((2πi)^k/k!)D⁺(−k)`.
-/

@[expose] public section

open Complex Set Filter Topology QSeries.Analytic MockTheta.N65
open scoped Real

noncomputable section

namespace MockTheta.N73

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {κ : ι → ℝ} {A : ι → ℤ → ℂ}
  {W : Matrix ι ι ℂ} {U : ι → ℂ → ℂ}

/-- The K-Bessel coefficient data of the setting. -/
def n73fD (hS : n73f_Setting κ A W U) : ι → MaassCoeffs ℤ := fun k ↦
  n65fCoeffs (κ k) (A k) (hS.hA0 k) (hS.hgrowth.choose_spec.choose_spec k)

variable (κ A) in
/-- `L*₀(ρ) = ∫₀^∞ y^{ρ−1} Σ_m A_{k,m} K₀(2π|m + κ_k|y) dy`. -/
def n73fLstar0 (k : ι) (ρ : ℂ) : ℂ :=
  mellin (fun y : ℝ ↦ ∑' m : ℤ, A k m * besselK 0 (((2 * π * |(m : ℝ) + κ k| : ℝ) : ℂ) * y)) ρ

variable (κ A) in
/-- `L*₁(ρ) = ∫₀^∞ y^{ρ−1} · y Σ_m (m + κ_k) A_{k,m} K₀(2π|m + κ_k|y) dy`. -/
def n73fLstar1 (k : ι) (ρ : ℂ) : ℂ :=
  mellin (fun y : ℝ ↦ (y : ℂ) * ∑' m : ℤ, (((m : ℝ) + κ k : ℝ) : ℂ) * A k m *
    besselK 0 (((2 * π * |(m : ℝ) + κ k| : ℝ) : ℂ) * y)) ρ

lemma n73f_L0_eq (hS : n73f_Setting κ A W U) (k : ι) :
    maassL0 (n73fD hS) (1 / 2) k = n73fLstar0 κ A k := by
  funext ρ
  simp [maassL0, maassPhi0, MaassCoeffs.besselSum, n73fD, n65fCoeffs, n73fLstar0]

lemma n73f_L1_eq (hS : n73f_Setting κ A W U) (k : ι) :
    maassL1 (n73fD hS) (1 / 2) k = n73fLstar1 κ A k := by
  funext ρ
  simp [maassL1, maassPhi1, MaassCoeffs.besselSum, n73fD, n65fCoeffs, n73fLstar1]

/-- The functional equations of `φ₀`, `φ₁` (from the proof of Lemma P71). -/
theorem n73f_FE (hS : n73f_Setting κ A W U) : MaassFE (n73fD hS) (1 / 2) W := by
  have hexp := hS.hexp
  have hmod := hS.hmod
  have hsmooth := hS.hsmooth
  set s : ℂ := 1 / 2
  set D := n73fD hS
  set ν := s - 1 / 2
  -- the expansion in terms of `D`
  have hser : ∀ k (x y : ℝ), 0 < y → U k (x + y * I) = (Real.sqrt y : ℂ) * ∑' m : ℤ,
      (D k).c m * besselK ν ((((2 * π * |(D k).lam m|) : ℝ) : ℂ) * y) *
        cexp (2 * π * I * (D k).lam m * x) := by
    intro k x y hy
    rw [hexp k x y hy]
    congr 1
    refine tsum_congr fun m ↦ ?_
    simp only [D, n73fD, n65fCoeffs, ν]
    push_cast
    ring_nf
  have hT : (2 * π * I : ℂ) ≠ 0 := by simp [Real.pi_ne_zero, I_ne_zero]
  -- `x`-derivatives on horizontal lines
  have hD : ∀ k (t : ℝ), 0 < t → HasDerivAt (fun x : ℝ ↦ U k (x + t * I))
      ((Real.sqrt t : ℂ) * (2 * π * I * (D k).besselSum (fun m ↦ (((D k).lam m : ℝ) : ℂ)) ν t))
      0 := by
    intro k t ht
    have := (n65f_hasDerivAt_series (D k) ν ht).const_mul (Real.sqrt t : ℂ)
    refine this.congr_of_eventuallyEq (Eventually.of_forall fun x ↦ ?_)
    exact hser k x t ht
  -- the functional equations
  show MaassFE D s W
  refine ⟨fun k y hy ↦ ?_, fun k y hy ↦ ?_⟩
  · have hy' : 0 < y⁻¹ := inv_pos.2 hy
    have e1 := hser k 0 y⁻¹ hy'
    have e2 := hmod k ((0 : ℝ) + (y : ℂ) * I) (by simp [hy])
    rw [n65f_neg_one_div_I y hy, e1] at e2
    simp_rw [hser _ 0 y hy] at e2
    simp only [ofReal_zero, mul_zero, Complex.exp_zero, mul_one] at e2
    have h0 : ∀ j (t : ℝ), maassPhi0 D ν j t = ∑' m : ℤ,
        (D j).c m * besselK ν ((((2 * π * |(D j).lam m|) : ℝ) : ℂ) * t) := by
      intro j t; simp [maassPhi0, MaassCoeffs.besselSum]
    rw [← h0] at e2
    simp_rw [← h0] at e2
    set R := (Real.sqrt y : ℂ)
    have hR : R ≠ 0 := ofReal_ne_zero.2 (Real.sqrt_pos.2 hy).ne'
    have hR2 : R * R = y := by simp only [R]; exact_mod_cast Real.mul_self_sqrt hy.le
    have hRinv : (Real.sqrt y⁻¹ : ℂ) = R⁻¹ := by simp only [R]; rw [Real.sqrt_inv]; push_cast; rfl
    rw [hRinv] at e2
    have hcast : ((y⁻¹ : ℝ) : ℂ) = (y : ℂ)⁻¹ := by push_cast; rfl
    rw [hcast] at e2
    calc maassPhi0 D ν k (y : ℂ)⁻¹ = R * (R⁻¹ * maassPhi0 D ν k (y : ℂ)⁻¹) := by field_simp
      _ = R * ∑ j, W k j * (R * maassPhi0 D ν j y) := by rw [e2]
      _ = 1 * y * ∑ j, W k j * maassPhi0 D ν j y := by
          rw [← hR2, Finset.mul_sum, Finset.mul_sum]
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          ring
  · have hy' : 0 < y⁻¹ := inv_pos.2 hy
    set S : ι → ℝ → ℂ := fun j t ↦ (D j).besselSum (fun m ↦ (((D j).lam m : ℝ) : ℂ)) ν t
    set T : ℂ := 2 * π * I
    set p : ℂ := ((0 : ℝ) : ℂ) + ((y⁻¹ : ℝ) : ℂ) * I
    have hp : 0 < p.im := by simp [p, hy]
    have hU := ((hsmooth k p hp).differentiableAt
      ((isOpen_lt continuous_const Complex.continuous_im).mem_nhds hp)).hasFDerivAt
    set L := fderiv ℝ (U k) p
    have hline : HasDerivAt (fun x : ℝ ↦ (x : ℂ) + ((y⁻¹ : ℝ) : ℂ) * I) 1 0 := by
      simpa using (hasDerivAt_id (0 : ℝ)).ofReal_comp.add_const (((y⁻¹ : ℝ) : ℂ) * I)
    have hL1 : L 1 = (Real.sqrt y⁻¹ : ℂ) * (T * S k y⁻¹) :=
      (hU.comp_hasDerivAt (0 : ℝ) hline).unique (hD k y⁻¹ hy')
    have hy0 : (y : ℂ) ≠ 0 := ofReal_ne_zero.2 hy.ne'
    have hγ : HasDerivAt (fun x : ℝ ↦ -1 / ((x : ℂ) + (y : ℂ) * I))
        (((-(y ^ 2)⁻¹ : ℝ)) : ℂ) 0 := by
      have hw : ((0 : ℝ) : ℂ) + (y : ℂ) * I ≠ 0 := by simp [hy0, I_ne_zero]
      have := (((hasDerivAt_id (0 : ℝ)).ofReal_comp.add_const ((y : ℂ) * I)).inv hw).neg
      convert this using 1
      · funext x; simp [div_eq_mul_inv]
      · simp only [id_eq, ofReal_zero, zero_add]
        push_cast
        field_simp
        linear_combination (-1 : ℂ) * I_sq
    have hγ0 : (fun x : ℝ ↦ -1 / ((x : ℂ) + (y : ℂ) * I)) 0 = p := n65f_neg_one_div_I y hy
    rw [← hγ0] at hU
    have h2 := hU.comp_hasDerivAt (0 : ℝ) hγ
    have h3 : HasDerivAt (fun x : ℝ ↦ ∑ j, W k j * U j (x + y * I))
        (∑ j, W k j * ((Real.sqrt y : ℂ) * (T * S j y))) 0 :=
      HasDerivAt.fun_sum fun j _ ↦ (hD j y hy).const_mul _
    have hfun : (U k ∘ fun x : ℝ ↦ -1 / ((x : ℂ) + (y : ℂ) * I)) =
        fun x : ℝ ↦ ∑ j, W k j * U j (x + y * I) := by
      funext x; exact hmod k _ (by simp [hy])
    rw [hfun] at h2
    have e := h2.unique h3
    have hr : (((-(y ^ 2)⁻¹ : ℝ)) : ℂ) = (-(y ^ 2)⁻¹ : ℝ) • (1 : ℂ) := by simp
    rw [hr, map_smul, hL1, Complex.real_smul] at e
    set R := (Real.sqrt y : ℂ)
    have hR : R ≠ 0 := ofReal_ne_zero.2 (Real.sqrt_pos.2 hy).ne'
    have hR2 : R * R = y := by simp only [R]; exact_mod_cast Real.mul_self_sqrt hy.le
    have hRinv : (Real.sqrt y⁻¹ : ℂ) = R⁻¹ := by simp only [R]; rw [Real.sqrt_inv]; push_cast; rfl
    rw [hRinv] at e
    have hsum : ∑ j, W k j * (R * (T * S j y)) = R * T * ∑ j, W k j * S j y := by
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun j _ ↦ by ring
    rw [hsum] at e
    have hT0 : T ≠ 0 := hT
    have key : S k y⁻¹ = -(y : ℂ) ^ 3 * ∑ j, W k j * S j y := by
      have hc : (((-(y ^ 2)⁻¹ : ℝ)) : ℂ) * (R⁻¹ * T) ≠ 0 := by
        refine mul_ne_zero ?_ (mul_ne_zero (inv_ne_zero hR) hT0)
        exact ofReal_ne_zero.2 (neg_ne_zero.2 (inv_ne_zero (pow_ne_zero 2 hy.ne')))
      apply mul_left_cancel₀ hc
      calc (((-(y ^ 2)⁻¹ : ℝ)) : ℂ) * (R⁻¹ * T) * S k y⁻¹ = R * T * ∑ j, W k j * S j y := by
            rw [← e]; ring
        _ = _ := by
            push_cast
            rw [← hR2]
            field_simp
    have h1 : ∀ j (t : ℝ), maassPhi1 D ν j t = t * S j t := fun j t ↦ rfl
    have hcast : ((y⁻¹ : ℝ) : ℂ) = (y : ℂ)⁻¹ := by push_cast; rfl
    rw [← hcast, h1, key, hcast]
    have h1' : ∀ j (t : ℝ), maassPhi1 D (s - 1 / 2) j t = t * S j t := fun j t ↦ rfl
    simp_rw [h1']
    rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    field_simp

/-- Above the axis, a function `Φ` as in Lemma P71 is `Ψ⁺` of the coefficient data. -/
theorem n73f_Phi_plus (hS : n73f_Setting κ A W U) {Φ : ι → ℂ → ℂ}
    (he : ∀ k z, z.im ≠ 0 →
      Φ k z = n65fF κ A (1 / 2) k z - z⁻¹ * ∑ j, W k j * n65fF κ A (1 / 2) j (-1 / z)) :
    ∀ k z, 0 < z.im → Φ k z = maassPsiPlus (n73fD hS) (1 / 2) W k z := by
  intro k z hz
  have hp : ∀ j w, 0 < w.im → n65fF κ A (1 / 2) j w = maassFPlus (n73fD hS) (1 / 2) j w := by
    intro j w hw; simp only [n65fF, if_pos hw]; rfl
  rw [he k z hz.ne', maassPsiPlus, n73f_half_pow, hp k z hz]
  simp only [hp _ _ (neg_one_div_im_pos hz)]

variable (κ A) in
/-- The coefficients `C_{2m} = (2(−1)^m Γ(m+½)/(√π m!))·L*₁(−2m)` and
`C_{2m+1} = (2i(−1)^m Γ(m+3/2)/(π^{3/2} m!))·L*₀(−2m−1)`. -/
def n73fC (k : ι) (j : ℕ) : ℂ :=
  if j % 2 = 0 then
    2 * (-1) ^ (j / 2) * Gamma ((j / 2 : ℕ) + 1 / 2) / (((√π : ℝ) : ℂ) * (j / 2).factorial) *
      n73fLstar1 κ A k (-(j : ℂ))
  else
    2 * I * (-1) ^ (j / 2) * Gamma ((j / 2 : ℕ) + 3 / 2) /
      (((π * √π : ℝ) : ℂ) * (j / 2).factorial) * n73fLstar0 κ A k (-(j : ℂ))

variable (κ A) in
/-- `L_ε(ρ) = L*_ε(ρ)/γ(ρ + ε)`, `γ(ρ) = Γ_ℝ(ρ)²/4 = π^{−ρ}Γ(ρ/2)²/4` (`ε` = parity of the
index): the Dirichlet series `Σ_{n>0} A_{k,n} n^{−ρ} + (−1)^ε Σ_{n<0} A_{k,n} |n|^{−ρ}`,
continued to `ℂ`. -/
def n73fL (k : ι) (ε : ℕ) (ρ : ℂ) : ℂ :=
  if ε % 2 = 0 then 4 * n73fLstar0 κ A k ρ * ((Gammaℝ ρ)⁻¹) ^ 2
  else 4 * n73fLstar1 κ A k ρ * ((Gammaℝ (ρ + 1))⁻¹) ^ 2

variable (κ A) in
/-- `D⁺ = ½(L_0 + L_1)`. -/
def n73fDPlus (k : ι) (ρ : ℂ) : ℂ := (n73fL κ A k 0 ρ + n73fL κ A k 1 ρ) / 2

lemma n73f_C_eq (hS : n73f_Setting κ A W U) (k : ι) (j : ℕ) :
    n73fC κ A k j = maassRes (n73fD hS) k j := by
  rw [maassRes, n73f_L0_eq hS, n73f_L1_eq hS]; rfl

lemma n73f_L_eq (hS : n73f_Setting κ A W U) (k : ι) (ε : ℕ) :
    n73fL κ A k ε = maassLD (n73fD hS) k ε := by
  funext ρ; rw [maassLD, n73f_L0_eq hS, n73f_L1_eq hS]; rfl

/-- **v97 Lemma P75.** In the setting of Lemma P71 with `s = ½`, let `Ψ = Φ` be holomorphic on
`ℂ ∖ (−∞, 0]` with `Ψ(z) = F(z) − z⁻¹ W F(−1/z)` for `Im z ≠ 0`. For every `δ > 0`:
`Ψ(z) = 2L*₁(0) + O(|z|^c)` as `z → 0`, `|arg z| ≤ π − δ`, for every `0 < c < 1`; and
`Ψ(z) = O(|z|^{−C})` on `|arg z| ≤ π − δ` for every `0 < C < 1`.

Scope: setting `n73f_Setting` (hypotheses of `n65f_lemmaP71` at `s = ½`); "as `z → 0`" is the
bound for `0 < |z| ≤ 1`; `L*₁ = n73fLstar1`.
[formalises: v97 Lemma P75] -/
theorem n73f_lemmaP75 (hS : n73f_Setting κ A W U) {Φ : ι → ℂ → ℂ}
    (hd : ∀ k, DifferentiableOn ℂ (Φ k) slitPlane)
    (he : ∀ k z, z.im ≠ 0 →
      Φ k z = n65fF κ A (1 / 2) k z - z⁻¹ * ∑ j, W k j * n65fF κ A (1 / 2) j (-1 / z))
    {δ : ℝ} (hδ : 0 < δ) :
    (∀ c : ℝ, 0 < c → c < 1 → ∃ M : ℝ, ∀ k z, z ≠ 0 → |arg z| ≤ π - δ → ‖z‖ ≤ 1 →
      ‖Φ k z - 2 * n73fLstar1 κ A k 0‖ ≤ M * ‖z‖ ^ c) ∧
    ∀ C : ℝ, 0 < C → C < 1 →
      ∃ M : ℝ, ∀ k z, z ≠ 0 → |arg z| ≤ π - δ → ‖Φ k z‖ ≤ M * ‖z‖ ^ (-C) := by
  refine ⟨fun c _ hc1 ↦ ?_, fun C hC0 hC1 ↦
    maass_period_bound_sector (n73f_FE hS) hS.hW hd (n73f_Phi_plus hS he) hδ hC0 hC1⟩
  simp_rw [← n73f_L1_eq hS]
  exact maass_period_at_zero (n73f_FE hS) hS.hW hd (n73f_Phi_plus hS he) hδ hc1.le

/-- **v98 Lemma P77 (i).** In the setting of Lemma P71 with `s = ½` (`Ψ = Φ` as in
`n73f_lemmaP75`), for every `K ≥ 0` and `δ > 0`: `Ψ(z) = Σ_{k<K} C_k z^k + O(|z|^K)` as `z → 0`,
`|arg z| ≤ π − δ`, with `C_k = n73fC` (the formulas of (i)).

Scope: as in `n73f_lemmaP75`.
[formalises: v98 Lemma P77 (i)] -/
theorem n73f_lemmaP77_i (hS : n73f_Setting κ A W U) {Φ : ι → ℂ → ℂ}
    (hd : ∀ k, DifferentiableOn ℂ (Φ k) slitPlane)
    (he : ∀ k z, z.im ≠ 0 →
      Φ k z = n65fF κ A (1 / 2) k z - z⁻¹ * ∑ j, W k j * n65fF κ A (1 / 2) j (-1 / z))
    {δ : ℝ} (hδ : 0 < δ) (K : ℕ) :
    ∃ M : ℝ, ∀ k z, z ≠ 0 → |arg z| ≤ π - δ → ‖z‖ ≤ 1 →
      ‖Φ k z - ∑ j ∈ Finset.range K, n73fC κ A k j * z ^ j‖ ≤ M * ‖z‖ ^ K := by
  simp_rw [n73f_C_eq hS]
  exact maass_period_expansion (n73f_FE hS) hS.hW hd (n73f_Phi_plus hS he) hδ K

/-- **v98 Lemma P77 (ii).** `L_ε(−k) = 0` for `k ≡ ε mod 2`, and
`C_k = ½((2πi)^k/k!)·L_{k+1}(−k) = ((2πi)^k/k!)·D⁺(−k)`; here `L_ε = n73fL` is the Dirichlet
series `Σ_m A_{k,m}|m + κ_k|^{−ρ}`, resp. `Σ_m A_{k,m}(m + κ_k)|m + κ_k|^{−ρ−1}`, for large
`Re ρ` (third clause), continued as `L*_ε/γ(· + ε)`.

Scope: setting `n73f_Setting`; the continuation of `L_ε` is by definition `4L*_ε/Γ_ℝ(· + ε)²`.
[formalises: v98 Lemma P77 (ii)] -/
theorem n73f_lemmaP77_ii (hS : n73f_Setting κ A W U) :
    (∀ k (j : ℕ), n73fL κ A k j (-(j : ℂ)) = 0) ∧
    (∀ k (j : ℕ), n73fC κ A k j =
        1 / 2 * ((2 * π * I) ^ j / j.factorial) * n73fL κ A k (j + 1) (-(j : ℂ)) ∧
      n73fC κ A k j = (2 * π * I) ^ j / j.factorial * n73fDPlus κ A k (-(j : ℂ))) ∧
    ∃ σ₀ : ℝ, ∀ k ρ, σ₀ ≤ ρ.re →
      HasSum (fun m : ℤ ↦ A k m * ((|(m : ℝ) + κ k| : ℝ) : ℂ) ^ (-ρ)) (n73fL κ A k 0 ρ) ∧
      HasSum (fun m : ℤ ↦ A k m * (((m : ℝ) + κ k : ℝ) : ℂ) *
        ((|(m : ℝ) + κ k| : ℝ) : ℂ) ^ (-(ρ + 1))) (n73fL κ A k 1 ρ) := by
  refine ⟨fun k j ↦ by rw [n73f_L_eq hS]; exact maassLD_neg_self _ k j, fun k j ↦ ?_, ?_⟩
  · have hD : n73fDPlus κ A k = maassDPlus (n73fD hS) k := by
      funext ρ; simp only [n73fDPlus, maassDPlus, n73f_L_eq hS]
    rw [n73f_C_eq hS, n73f_L_eq hS, hD]
    exact ⟨maassRes_eq_maassLD _ k j, maassRes_eq_maassDPlus _ k j⟩
  · refine ⟨∑ k, (n73fD hS k).M + 1, fun k ρ hρ ↦ ?_⟩
    have hM : (n73fD hS k).M ≤ ∑ k, (n73fD hS k).M :=
      Finset.single_le_sum (f := fun k ↦ (n73fD hS k).M) (fun j _ ↦ (n73fD hS j).hM)
        (Finset.mem_univ k)
    have h0 : 0 ≤ ∑ k, (n73fD hS k).M := Finset.sum_nonneg fun j _ ↦ (n73fD hS j).hM
    rw [n73f_L_eq hS, n73f_L_eq hS]
    exact ⟨hasSum_maassLD_zero (n73fD hS) k (by linarith) (by linarith),
      hasSum_maassLD_one (n73fD hS) k (by linarith) (by linarith)⟩

/-- **v98 Lemma P77 (i) and (ii).** The complete expansion of `Ψ` at `0` and the values of its
coefficients.

Scope: as in `n73f_lemmaP77_i` and `n73f_lemmaP77_ii`. Part (iii) (the values `D⁺(−k)` through
the functional equation) is not formalised here.
[formalises: v98 Lemma P77 (i and ii)] -/
theorem n73f_lemmaP77 (hS : n73f_Setting κ A W U) {Φ : ι → ℂ → ℂ}
    (hd : ∀ k, DifferentiableOn ℂ (Φ k) slitPlane)
    (he : ∀ k z, z.im ≠ 0 →
      Φ k z = n65fF κ A (1 / 2) k z - z⁻¹ * ∑ j, W k j * n65fF κ A (1 / 2) j (-1 / z))
    {δ : ℝ} (hδ : 0 < δ) :
    (∀ K : ℕ, ∃ M : ℝ, ∀ k z, z ≠ 0 → |arg z| ≤ π - δ → ‖z‖ ≤ 1 →
      ‖Φ k z - ∑ j ∈ Finset.range K, n73fC κ A k j * z ^ j‖ ≤ M * ‖z‖ ^ K) ∧
    type_of% (n73f_lemmaP77_ii hS) :=
  ⟨n73f_lemmaP77_i hS hd he hδ, n73f_lemmaP77_ii hS⟩

end MockTheta.N73
