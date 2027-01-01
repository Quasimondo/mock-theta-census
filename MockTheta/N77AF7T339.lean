module

public import MockTheta.N77AF7K
public import MockTheta.N77AF6T339
import Mathlib.Tactic

/-!
# v290 Theorem 339 (1), (2), Corollary 159 and the Stokes jump without hypotheses

* `n77_af7_GevK`: Theorem 339 (2), first half: `K₊ = I₊ − iI₋` has uniform Gevrey-1 bounds for
  `S₊` on `𝒮(φ₁, φ₂; 1/2)` for `ψ* − π/2 < φ₁`, `φ₂ < π`, `ψ* = arctan(V/π²)`
  (`n77_af7_pieceBC` on `[−b, b]`, `b = max(−φ₁, 0.2°)`, glued to `n77_af7_pieceA`).
* `n77_af7_T339_two`: Theorem 339 (2) (Nevanlinna–Sokal, `n77_af3_sokal`).
* `n77_af7_wedge`: the wedge bounds `n77_af6_Wedge` of `I₊ = K₊ + iK₋` on `𝒮(δ, 0.2°; 1/2)`,
  from `n77_af7_pieceBC` and `|K₋/e^{iV/(2τ)}| ≤ Ce^{−V sin δ/|τ|}`; hence Theorem 339 (1).
* `n77_af7_C159`, `n77_af7_stokes`: Corollary 159 and the jump of Theorem 339 (3).
-/

@[expose] public section

open Complex Set Metric QSeries.Borel
open scoped Real ComplexConjugate

noncomputable section

namespace MockTheta.N77

open MockTheta.V210 MockTheta.N76 MockTheta.V189

lemma n77_af7_deg02 : Vcl * Real.sin (n77_af3_deg 0.2) < π ^ 2 * Real.cos (n77_af3_deg 0.2) := by
  have hpi := Real.pi_gt_three
  have hp2 := Real.pi_lt_d2
  have hV := V210.Vcl_le
  have h0 : 0 ≤ n77_af3_deg 0.2 := by unfold n77_af3_deg; positivity
  have h1 := Real.sin_le h0
  have h2 := Real.one_sub_sq_div_two_le_cos (x := n77_af3_deg 0.2)
  have h3 : n77_af3_deg 0.2 ≤ 1 / 100 := by unfold n77_af3_deg; linarith
  have h4 : 0 ≤ Real.sin (n77_af3_deg 0.2) :=
    Real.sin_nonneg_of_nonneg_of_le_pi h0 (by linarith)
  have hV1 := V210.Vcl_ge
  have hc : 99 / 100 ≤ Real.cos (n77_af3_deg 0.2) := by nlinarith
  have hs : Vcl * Real.sin (n77_af3_deg 0.2) ≤ 1.025 * (1 / 100) := by
    have : Real.sin (n77_af3_deg 0.2) ≤ 1 / 100 := by linarith
    exact mul_le_mul hV this h4 (by norm_num)
  have hp : 9 < π ^ 2 := by nlinarith
  nlinarith

lemma n77_af7_arctan_pos : 0 < Real.arctan (Vcl / π ^ 2) :=
  Real.arctan_pos.2 (div_pos (lt_of_lt_of_le one_pos V210.Vcl_ge) (by positivity))

/-- `ψ* − π/2 < φ₁ ≤ 0` gives `V sin(−φ₁) < π² cos(−φ₁)`. -/
lemma n77_af7_arctan_ok {φ₁ : ℝ} (h : Real.arctan (Vcl / π ^ 2) - π / 2 < φ₁) (h0 : φ₁ ≤ 0) :
    Vcl * Real.sin (-φ₁) < π ^ 2 * Real.cos (-φ₁) := by
  have hpi := Real.pi_pos
  have hV := V210.Vcl_ge
  set x := φ₁ + π / 2 with hx
  have hs : Real.sin (-φ₁) = Real.cos x := by
    rw [hx, Real.cos_add_pi_div_two, Real.sin_neg]
  have hc : Real.cos (-φ₁) = Real.sin x := by
    rw [hx, Real.sin_add_pi_div_two, Real.cos_neg]
  rw [hs, hc]
  rcases eq_or_lt_of_le h0 with h0 | h0
  · rw [hx, h0, zero_add, Real.cos_pi_div_two, Real.sin_pi_div_two, mul_zero, mul_one]
    positivity
  have hx1 : x < π / 2 := by linarith
  have hx0 : Real.arctan (Vcl / π ^ 2) < x := by linarith
  have ht := Real.tan_lt_tan_of_lt_of_lt_pi_div_two (Real.neg_pi_div_two_lt_arctan _) hx1 hx0
  rw [Real.tan_arctan, Real.tan_eq_sin_div_cos] at ht
  have hcx : 0 < Real.cos x := Real.cos_pos_of_mem_Ioo ⟨by
    linarith [Real.neg_pi_div_two_lt_arctan (Vcl / π ^ 2)], hx1⟩
  rw [div_lt_div_iff₀ (by positivity) hcx] at ht
  linarith

/-- **Theorem 339 (2)**, first half: uniform Gevrey-1 bounds of `K₊ = I₊ − iI₋` for `S₊`. -/
theorem n77_af7_GevK {φ₁ φ₂ : ℝ} (h1 : Real.arctan (Vcl / π ^ 2) - π / 2 < φ₁) (h2 : φ₂ < π) :
    n77_af3_Gev φ₁ φ₂ n77_af7_FK V190.bP := by
  have hpi := Real.pi_pos
  have ha := n77_af7_arctan_pos
  have hd0 : 0 < n77_af3_deg 0.2 := by unfold n77_af3_deg; positivity
  have hd1 : n77_af3_deg 0.2 < π / 2 := by unfold n77_af3_deg; linarith
  set b := max (-φ₁) (n77_af3_deg 0.2) with hb
  have hbd : n77_af3_deg 0.2 ≤ b := le_max_right _ _
  have hBC : n77_af3_Gev (-b) b n77_af7_FK V190.bP := by
    rcases le_total (-φ₁) (n77_af3_deg 0.2) with h | h
    · rw [hb, max_eq_right h]
      exact n77_af7_pieceBC hd0.le hd1 n77_af7_deg02
    · rw [hb, max_eq_left h]
      exact n77_af7_pieceBC (by linarith) (by linarith)
        (n77_af7_arctan_ok h1 (by linarith))
  have hA := n77_af7_pieceA (le_max_right φ₂ (n77_af3_deg 0.2)) (max_lt h2 (by linarith))
  have hmax : -φ₁ ≤ b := le_max_left _ _
  exact n77_af7_Gev_sub (n77_af5_glue hBC hA hbd) (by linarith) (le_max_left _ _)

/-- **Theorem 339 (2)** of v290: (a) for `ψ* − π/2 < φ₁`, `φ₂ < π` (`ψ* = arctan(V/π²)`),
`K₊ = I₊ − iI₋` satisfies uniform Gevrey-1 bounds
`|K₊/((2/√3)^{1/2}e^{iV/(2τ)}) − Σ_{j<J}β_jτ^j| ≤ C·A^J·J!·|τ|^J` on `𝒮(φ₁, φ₂; 1/2)`;
(b) for every `ψ ∈ (ψ*, π/2)` the Borel transform `Σ β_jξ^j/j!` continues to a holomorphic `B` on
a strip around `e^{iψ}ℝ_{≥0}`, of exponential type `2`, and `K₊ = 𝔖₊^{B,ψ}` on `D(ψ, 1/2)`.

Scope: `K₊` on the cut plane is `I₊ − iI₋` (`= n76_Kp` for `Re τ > 0`, Lemma P412 (3));
`β_j = V190.bP j`, `𝔖₊^{B,ψ}(τ) = (2/√3)^{1/2}e^{iV/(2τ)}·borelSum ψ B τ` (`n77_af3_T339two`);
the bound of `J₋₁(τ) = conj K₊(τ̄)` near the real axis is obtained from Lemma P412 (4) at `τ` and
`τ̄` (a contraction) instead of the series bound of `G(±i; q)`; nothing is left out.

[formalises: v290 Theorem 339 (2)] -/
theorem n77_af7_T339_two :
    (∀ φ₁ φ₂ : ℝ, Real.arctan (Vcl / π ^ 2) - π / 2 < φ₁ → φ₂ < π →
      n77_af3_Gev φ₁ φ₂ n77_af7_FK V190.bP) ∧
    ∀ ψ : ℝ, Real.arctan (Vcl / π ^ 2) < ψ → ψ < π / 2 →
      ∃ A σ : ℝ, 0 < σ ∧ ∃ B : ℂ → ℂ,
        DifferentiableOn ℂ B {ξ : ℂ | cexp (-(ψ * I)) * ξ ∈ borelStrip σ⁻¹} ∧
        (∀ ξ ∈ ball (0 : ℂ) σ⁻¹, HasSum (fun k ↦ V190.bP k * ξ ^ k / (k.factorial : ℂ)) (B ξ)) ∧
        (∀ σ' > σ, ∀ ξ : ℂ, cexp (-(ψ * I)) * ξ ∈ borelStrip σ'⁻¹ →
          ‖B ξ‖ ≤ sokalConst A σ σ' (1 / 2) * Real.exp (2 * ‖ξ‖)) ∧
        n77_af3_T339two ψ B ∧
        (∀ τ : ℂ, 0 < τ.re → n77_af2_Ip τ - I * n77_af2_Im τ = n76_Kp τ) := by
  refine ⟨fun φ₁ φ₂ h1 h2 ↦ n77_af7_GevK h1 h2, fun ψ hψ0 hψ1 ↦ ?_⟩
  have hpi := Real.pi_pos
  have ha := n77_af7_arctan_pos
  have hΘ : ∀ θ ∈ ({ψ} : Set ℝ), 0 < θ ∧ θ < π ∧ ψ - π / 2 ≤ θ - π / 2 ∧
      θ + π / 2 ≤ ψ + π / 2 := by
    intro θ hθ
    rw [mem_singleton_iff] at hθ
    subst hθ
    exact ⟨by linarith, by linarith, le_rfl, le_rfl⟩
  obtain ⟨A, σ, hσ, B, hBd, hBs, hBb, hBe⟩ := n77_af3_sokal n77_af7_FK_diff
    (n77_af7_GevK (φ₁ := ψ - π / 2) (φ₂ := ψ + π / 2) (by linarith) (by linarith))
    (mem_singleton ψ) hΘ
  refine ⟨A, σ, hσ, B, hBd.mono fun ξ hξ ↦ ⟨ψ, mem_singleton ψ, hξ⟩, hBs,
    fun σ' hσ' ξ hξ ↦ (hBb σ' hσ' ψ (mem_singleton ψ) ξ hξ).trans_eq (by congr 2; ring),
    fun τ hτ ↦ ?_, fun τ hre ↦ ((n77_af2_P412_three).2.2.2.2 τ hre).2.2⟩
  have h := hBe ψ (mem_singleton ψ) τ hτ
  rw [← h, n77_af7_FK]
  field_simp [n77_af3_c_ne, Complex.exp_ne_zero]

/-- The wedge bounds: `I₊/((2/√3)^{1/2}e^{iV/(2τ)})` has uniform Gevrey-1 bounds with the
coefficients `β_j` on `𝒮(δ, 0.2°; 1/2)` for every `δ ∈ (0, 0.2°)`. -/
theorem n77_af7_wedge : n77_af6_Wedge := by
  intro δ hδ hδ2
  have hpi := Real.pi_pos
  have hd1 : n77_af3_deg 0.2 < π / 2 := by unfold n77_af3_deg; linarith
  have hBC := n77_af7_Gev_sub (n77_af7_pieceBC (b := n77_af3_deg 0.2) (by linarith) hd1
    n77_af7_deg02) (show -n77_af3_deg 0.2 ≤ δ by linarith) le_rfl
  obtain ⟨C, k, hk, hC⟩ := n77_af7_small hδ hδ2.le (by linarith)
  have h := n77_af7_Gev_add hBC (G := fun τ ↦ I * n77_af3_Fm τ * cexp (-(I * Vcl) / τ)) hk hC
  have e : (fun τ ↦ n77_af7_FK τ + I * n77_af3_Fm τ * cexp (-(I * Vcl) / τ)) = n77_af3_Fp := by
    funext τ; rw [n77_af7_FK_eq]
  rwa [e] at h

/-- The Gevrey-1 bounds of `I₊` on every `𝒮(δ, 235.5°; 1/2)`, `δ > 0`. -/
theorem n77_af7_GevIp : n77_af3_GevIp := n77_af6_GevIp_of_wedge n77_af7_wedge

/-- **Theorem 339 (1)** of v290: for every `ψ ∈ (π/2, 145.5°)` the Borel transform `Σ β_jξ^j/j!`
continues to a holomorphic `B` on a strip around `e^{iψ}ℝ_{≥0}`, of exponential type `2`, and
`I₊ = 𝔖₊^{B,ψ}` on `D(ψ, 1/2)`; there `I₊ = K₊ + iK₋` when `Re τ > 0`.

Scope: as in `n77_af3_T339_one`, whose hypothesis is now proved: Lemma P413 with Lemma P414 (2)
on `[0.2°, 235.5°]` (`n77_af6_GevIp_02`) and, on the wedge `(0°, 0.2°]`, `I₊ = K₊ + iK₋` with
the Gevrey bounds of `K₊` from Theorem 339 (2) (pieces B, C, `n77_af7_pieceBC`) and
`|K₋/e^{iV/(2τ)}| ≤ Ce^{−V sin δ/|τ|}`, instead of the text's Lemma P414 (3) with
`θ = φ/2`. Supersedes `n77_af6_T339_one` and `n77_af3_T339_one`.

[formalises: v290 Theorem 339 (1)] -/
theorem n77_af7_T339_one {ψ : ℝ} (hψ0 : π / 2 < ψ) (hψ1 : ψ < n77_af3_deg 145.5) :
    type_of% (n77_af3_T339_one n77_af7_GevIp hψ0 hψ1) :=
  n77_af3_T339_one n77_af7_GevIp hψ0 hψ1

lemma n77_af7_psi_star : n77_af3_deg 2 < Real.arctan (Vcl / π ^ 2) := by
  have hpi := Real.pi_gt_three
  have hp2 := Real.pi_lt_d2
  have hV := V210.Vcl_ge
  set d := n77_af3_deg 2 with hd
  have h0 : 0 < d := by rw [hd]; unfold n77_af3_deg; positivity
  have h1 : d < 1 / 25 := by rw [hd]; unfold n77_af3_deg; linarith
  have hs := Real.sin_le h0.le
  have hc := Real.one_sub_sq_div_two_le_cos (x := d)
  have hc0 : 0 < Real.cos d := by nlinarith
  have ht : Real.tan d < Vcl / π ^ 2 := by
    rw [Real.tan_eq_sin_div_cos, div_lt_div_iff₀ hc0 (by positivity)]
    nlinarith
  have := Real.arctan_strictMono ht
  rwa [Real.arctan_tan (by linarith) (by linarith)] at this

/-- **Corollary 159** of v290: for `ψ ∈ (ψ*, π/2)`, `ψ* = arctan(V/π²)`, there is `B₊` with
`K₊ = 𝔖₊^{B₊,ψ}` on `D(ψ, 1/2)` (Theorem 339 (2)), and for every such `B₊` the conclusions of
`n77_af3_C159` hold: the exact dual-factor law `G(i) = e₁𝔖₊ − o₂𝔖₋`, `G(−i) = −o₁𝔖₊ + e₂𝔖₋`,
`𝒪(−q) = ½(1 + i)𝒪(−p)𝔖₊ + ½(1 − i)A₃(p)𝔖₋`, `(J₁, J₋₁)ᵀ = WWᵀ(𝔖₊, 𝔖₋)ᵀ` on
`D(ψ, 1/2) ∩ {Re τ > 0}`, and the reflected formulas on `D(−ψ, 1/2) ∩ {Re τ > 0}`.

Scope: as in `n77_af3_C159` (the lower sums with the reflected Borel functions); no hypotheses.
Supersedes `n77_af6_C159`, `n77_af5_C159`, `n77_af3_C159`.

[formalises: v290 Corollary 159] -/
theorem n77_af7_C159 {ψ : ℝ} (hψ0 : Real.arctan (Vcl / π ^ 2) < ψ) (hψ1 : ψ < π / 2) :
    ∃ Bp : ℂ → ℂ, n77_af3_T339two ψ Bp ∧
      (∃ r : ℝ, 0 < r ∧ ∀ ξ ∈ ball (0 : ℂ) r,
        HasSum (fun k ↦ V190.bP k * ξ ^ k / (k.factorial : ℂ)) (Bp ξ)) ∧
      ∀ h2 : n77_af3_T339two ψ Bp,
        type_of% (n77_af3_C159 n77_af6_T338one (lt_trans n77_af7_psi_star hψ0) hψ1 h2) := by
  obtain ⟨A, σ, hσ, B, -, hBs, -, hT, -⟩ := n77_af7_T339_two.2 ψ hψ0 hψ1
  exact ⟨B, hT, ⟨σ⁻¹, inv_pos.2 hσ, hBs⟩, fun h2 ↦
    n77_af3_C159 n77_af6_T338one (lt_trans n77_af7_psi_star hψ0) hψ1 h2⟩

/-- **The Stokes jump of Theorem 339 (3)** of v290: for `ψ₋ ∈ (ψ*, π/2)` and
`ψ₊ ∈ (π/2, 145.5°)` there are Borel functions `B₋`, `B₊` with `K₊ = 𝔖₊^{B₋,ψ₋}` on
`D(ψ₋, 1/2)` and `I₊ = 𝔖₊^{B₊,ψ₊}` on `D(ψ₊, 1/2)` (Theorem 339 (2), (1)), and for them
`𝔖₊^{B₊,ψ₊} − 𝔖₊^{B₋,ψ₋} = iK₋ = i𝔖₋^{B,π/2}` on `D(ψ₋, 1/2) ∩ D(ψ₊, 1/2) ∩ D(π/2, 1/2)`
(`n77_af3_stokes`).

Scope: as in `n77_af3_stokes`; no hypotheses; the bound `R_conv(B₊) ≤ V` and the conjugate jump
across `−π/2` are not part of this statement. Supersedes `n77_af6_stokes`.

[formalises: v290 Theorem 339 (3 jump)] -/
theorem n77_af7_stokes {ψm ψp : ℝ} (hm0 : Real.arctan (Vcl / π ^ 2) < ψm) (hm1 : ψm < π / 2)
    (hp0 : π / 2 < ψp) (hp1 : ψp < n77_af3_deg 145.5) :
    ∃ Bm Bp : ℂ → ℂ, ∃ (h2 : n77_af3_T339two ψm Bm)
      (h3 : ∀ τ : ℂ, cexp (-(ψp * I)) * τ ∈ borelDisc (1 / 2) →
        n77_af2_Ip τ = n77_af3_c * cexp (I * Vcl / (2 * τ)) * borelSum ψp Bp τ),
      type_of% (n77_af3_stokes n77_af6_T338one h2 h3) := by
  obtain ⟨-, -, -, Bm, -, -, -, h2, -⟩ := n77_af7_T339_two.2 ψm hm0 hm1
  obtain ⟨-, -, -, Bp, -, -, -, h3⟩ := n77_af7_T339_one hp0 hp1
  exact ⟨Bm, Bp, h2, fun τ hτ ↦ (h3 τ hτ).1,
    n77_af3_stokes n77_af6_T338one h2 (fun τ hτ ↦ (h3 τ hτ).1)⟩

end MockTheta.N77
