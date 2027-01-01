module

public import MockTheta.N77AF3Sokal
import Mathlib.Tactic

/-!
# v290 Corollary 159 and the Stokes jump of Theorem 339 (3), given Theorem 338 (1), 339 (1), (2)

Setting of `MockTheta.N77AF3Sokal`. `K₊` is continued to the cut plane by `I₊ − iI₋`
(Lemma P412 (3)). Theorem 339 (2) of v290 (`K₊ = 𝔖₊^{B,ψ}` on `D(ψ, 1/2)` for
`ψ ∈ (arctan(V/π²), π/2)`) is taken as a hypothesis (`n77_af3_T339two`); Theorem 338 (2), (3)
come from `n77_af3_T338` given Theorem 338 (1).

* `n77_af3_C159`: Corollary 159 (1), (2): the exact dual-factor law
  `G(i) = e₁𝔖₊ − o₂𝔖₋`, `G(−i) = −o₁𝔖₊ + e₂𝔖₋`, `𝒪(−q) = ½(1 + i)𝒪(−p)𝔖₊ + ½(1 − i)A₃(p)𝔖₋`,
  `(J₁, J₋₁)ᵀ = WWᵀ(𝔖₊, 𝔖₋)ᵀ` on `D(ψ, 1/2) ∩ {Re τ > 0}`, and in the lower half plane
  `J₁ = 𝔖₊^{B,−ψ}`, `J₋₁ = 𝔖₋^{B,−ψ}`, `𝒪(−q) = ½(1 + i)A₃(p)𝔖₊ + ½(1 − i)𝒪(−p)𝔖₋`
  (`B^*(ξ) = conj B(ξ̄)`); algebra with `e₁e₂ − o₁o₂ = 1` (v41 Theorem 31) and Lemma P412 (4);
* `n77_af3_stokes`: the jump `𝔖₊^{B,ψ₊} − 𝔖₊^{B,ψ₋} = iK₋ = i𝔖₋^{B,π/2}` of Theorem 339 (3).
-/

@[expose] public section

open Complex Set Filter Metric QSeries.Borel
open scoped Real ComplexConjugate

noncomputable section

namespace MockTheta.N77

open MockTheta.V210 MockTheta.N76 MockTheta.V189

/-- The conclusion of Theorem 339 (2) of v290 in the direction `ψ` with the Borel function `B`:
`K₊ = I₊ − iI₋ = 𝔖₊^{B,ψ}` on `D(ψ, 1/2)`. -/
def n77_af3_T339two (ψ : ℝ) (B : ℂ → ℂ) : Prop :=
  ∀ τ : ℂ, cexp (-(ψ * I)) * τ ∈ borelDisc (1 / 2) →
    n77_af2_Ip τ - I * n77_af2_Im τ = n77_af3_c * cexp (I * Vcl / (2 * τ)) * borelSum ψ B τ

lemma n77_af3_conj_disc {ψ : ℝ} {τ : ℂ} (h : cexp (-(((-ψ : ℝ) : ℂ) * I)) * τ ∈ borelDisc (1 / 2)) :
    cexp (-(ψ * I)) * conj τ ∈ borelDisc (1 / 2) := by
  have := (conj_mem_rot_borelDisc (θ := -ψ) (R := 1 / 2) (z := τ)).2 h
  simpa using this

lemma n77_af3_conj_exp (τ : ℂ) :
    conj (cexp (I * Vcl / (2 * conj τ))) = cexp (-(I * Vcl) / (2 * τ)) := by
  rw [← Complex.exp_conj]
  congr 1
  simp [map_div₀, Complex.conj_ofReal, map_ofNat]
  try ring

/-- **Corollary 159** of v290, given Theorem 338 (1) and Theorem 339 (2). Let
`2° < ψ < π/2` (the text: `arctan(V/π²) < ψ < π/2`) and `B₊` a Borel function with `K₊ = 𝔖₊^{B₊,ψ}`
on `D(ψ, 1/2)` (Theorem 339 (2)). Then there is `B₋ = Σ conj(β_j)ξ^j/j!` near `0` (Theorem 338)
with, writing `𝔖₊ = (2/√3)^{1/2}e^{iV/(2τ)}𝒮_ψB₊`, `𝔖₋ = (2/√3)^{1/2}e^{−iV/(2τ)}𝒮_ψB₋`:
(1) on `D(ψ, 1/2)`, `Re τ > 0`: `G(i; q) = e₁𝔖₊ − o₂𝔖₋`, `G(−i; q) = −o₁𝔖₊ + e₂𝔖₋`,
`𝒪(−q) = ½(1 + i)𝒪(−p)𝔖₊ + ½(1 − i)A₃(p)𝔖₋` and `(J₁, J₋₁)ᵀ = WWᵀ(𝔖₊, 𝔖₋)ᵀ`,
`W = ((e₁, −o₁), (−o₂, e₂))`; (2) on `D(−ψ, 1/2)`, `Re τ > 0`, with `B^*(ξ) = conj B(ξ̄)`:
`J₁ = (2/√3)^{1/2}e^{iV/(2τ)}𝒮_{−ψ}B₋^*`, `J₋₁ = (2/√3)^{1/2}e^{−iV/(2τ)}𝒮_{−ψ}B₊^*` and
`𝒪(−q) = ½(1 + i)A₃(p)𝔖₊^{−ψ} + ½(1 − i)𝒪(−p)𝔖₋^{−ψ}`.

Scope: `G(c; q) = gc c τ`, `𝒪(−q) = gc 1 (τ − πi)`, `𝒪(−p) = e₁ + io₁`, `A₃(p) = e₂ − io₂`,
`J₁ = n77_af1_J1`, `J₋₁ = n77_af1_Jm1`; the lower sums are written with the reflected Borel
functions `B^*` (the text's `𝔖^{B,−ψ}` with the continuation of the Borel transform to the
reflected strips); `ψ > 2°` replaces `ψ > arctan(V/π²) ≈ 5.87°` (only `ψ ∈ (2°, 178°)` is
needed once Theorem 339 (2) is granted); Theorems 338 (1) and 339 (2) are hypotheses.

[formalises: v290 Corollary 159 (given Theorem 338 part 1 and Theorem 339 part 2)] -/
theorem n77_af3_C159 (h1 : n77_af3_T338one) {ψ : ℝ} (hψ0 : n77_af3_deg 2 < ψ)
    (hψ1 : ψ < π / 2) {Bp : ℂ → ℂ} (h2 : n77_af3_T339two ψ Bp) :
    ∃ r : ℝ, 0 < r ∧ ∃ Bm : ℂ → ℂ,
      (∀ ξ ∈ ball (0 : ℂ) r,
        HasSum (fun k ↦ conj (V190.bP k) * ξ ^ k / (k.factorial : ℂ)) (Bm ξ)) ∧
      (∀ τ : ℂ, cexp (-(ψ * I)) * τ ∈ borelDisc (1 / 2) → 0 < τ.re →
        let Sp := n77_af3_c * cexp (I * Vcl / (2 * τ)) * borelSum ψ Bp τ
        let Sm := n77_af3_c * cexp (-(I * Vcl) / (2 * τ)) * borelSum ψ Bm τ
        gc I τ = n76_e1 τ * Sp - n76_o2 τ * Sm ∧
        gc (-I) τ = -n76_o1 τ * Sp + n76_e2 τ * Sm ∧
        gc 1 (τ - π * I) = (1 + I) / 2 * (n76_e1 τ + I * n76_o1 τ) * Sp +
          (1 - I) / 2 * (n76_e2 τ - I * n76_o2 τ) * Sm ∧
        n77_af1_J1 τ = (n76_e1 τ ^ 2 + n76_o1 τ ^ 2) * Sp -
          (n76_e1 τ * n76_o2 τ + n76_o1 τ * n76_e2 τ) * Sm ∧
        n77_af1_Jm1 τ = -(n76_o2 τ * n76_e1 τ + n76_e2 τ * n76_o1 τ) * Sp +
          (n76_o2 τ ^ 2 + n76_e2 τ ^ 2) * Sm) ∧
      (∀ τ : ℂ, cexp (-(((-ψ : ℝ) : ℂ) * I)) * τ ∈ borelDisc (1 / 2) → 0 < τ.re →
        let Sp := n77_af3_c * cexp (I * Vcl / (2 * τ)) * borelSum (-ψ) (borelConj Bm) τ
        let Sm := n77_af3_c * cexp (-(I * Vcl) / (2 * τ)) * borelSum (-ψ) (borelConj Bp) τ
        n77_af1_J1 τ = Sp ∧ n77_af1_Jm1 τ = Sm ∧
        gc 1 (τ - π * I) = (1 + I) / 2 * (n76_e2 τ - I * n76_o2 τ) * Sp +
          (1 - I) / 2 * (n76_e1 τ + I * n76_o1 τ) * Sm) := by
  have hpi := Real.pi_pos
  obtain ⟨A, σ, hσ, Bm, -, hBs, -, hBe, -, -, -, hJe⟩ := n77_af3_T338 h1
  have hψΘ : ψ ∈ Ioo (n77_af3_deg 2) (n77_af3_deg 178) := by
    refine ⟨hψ0, ?_⟩; simp only [n77_af3_deg]; linarith
  have hψΘ' : -ψ ∈ Ioo (n77_af3_deg (-178)) (n77_af3_deg (-2)) := by
    simp only [n77_af3_deg] at hψ0 ⊢; constructor <;> linarith
  refine ⟨σ⁻¹, inv_pos.2 hσ, Bm, hBs, fun τ hτ hre ↦ ?_, fun τ hτ hre ↦ ?_⟩
  · obtain ⟨hIp, hIm, hK⟩ := (n77_af2_P412_three).2.2.2.2 τ hre
    have hKp : n76_Kp τ = n77_af3_c * cexp (I * Vcl / (2 * τ)) * borelSum ψ Bp τ := by
      rw [← hK]; exact h2 τ hτ
    have hKm : n76_Km τ = n77_af3_c * cexp (-(I * Vcl) / (2 * τ)) * borelSum ψ Bm τ := by
      rw [← hIm]; exact (hBe ψ hψΘ τ hτ).1
    obtain ⟨-, g1, g2, g3⟩ := n76_C92a_exact hre
    rw [hKp, hKm] at g1 g2 g3
    refine ⟨g1, g2, g3, ?_, ?_⟩
    · rw [n77_af1_J1, g1, g2]; ring
    · rw [n77_af1_Jm1, g1, g2]; ring
  · have hc := n77_af3_conj_disc hτ
    have hre' : 0 < (conj τ).re := by simpa using hre
    obtain ⟨j1, j2, -, -⟩ := n77_af1_P412_four hre
    have hJ1 := (hJe (-ψ) hψΘ' τ (by simpa using hτ)).1
    have hJm1 : n77_af1_Jm1 τ = n77_af3_c * cexp (-(I * Vcl) / (2 * τ)) *
        borelSum (-ψ) (borelConj Bp) τ := by
      obtain ⟨-, -, hK⟩ := (n77_af2_P412_three).2.2.2.2 (conj τ) hre'
      rw [j2, ← hK, h2 (conj τ) hc, map_mul, map_mul, n77_af3_conj_exp, borelSum_conj]
      simp [n77_af3_c, Complex.conj_ofReal]
    have hJ1' : n77_af1_J1 τ = n77_af3_c * cexp (I * Vcl / (2 * τ)) *
        borelSum (-ψ) (borelConj Bm) τ := by
      rw [← n77_af3_J1_eq hre]; exact hJ1
    refine ⟨hJ1', hJm1, ?_⟩
    obtain ⟨g1, g2⟩ := n77_af1_G_of_J hre
    rw [gc_sub_pi_I hre, g1, g2, ← hJ1', ← hJm1]
    ring_nf
    rw [I_sq]
    ring

/-- **The Stokes jump of Theorem 339 (3)** of v290, given Theorem 338 (1), Theorem 339 (1) and
(2): for `ψ₋ ∈ (2°, π/2)` with `K₊ = 𝔖₊^{B₋,ψ₋}` on `D(ψ₋, 1/2)` (Theorem 339 (2)), `ψ₊` with
`I₊ = 𝔖₊^{B₊,ψ₊}` on `D(ψ₊, 1/2)` (Theorem 339 (1)), and `τ ∈ D(ψ₋, 1/2) ∩ D(ψ₊, 1/2)`:
`𝔖₊^{B₊,ψ₊}(τ) − 𝔖₊^{B₋,ψ₋}(τ) = iI₋(τ) = i𝔖₋^{B,π/2}(τ)` with the `B` of Theorem 338 (2);
`I₋ = K₋` when `Re τ > 0`.

Scope: as in `n77_af3_C159`; the conjugate jump across `−π/2` is `n77_af3_T338` (3) with the
reflected functions; the bound `R_conv(B₊) ≤ V` of (3) is not formalised here.

[formalises: v290 Theorem 339 (3 jump, given Theorem 338 part 1 and Theorem 339 parts 1, 2)] -/
theorem n77_af3_stokes (h1 : n77_af3_T338one) {ψm ψp : ℝ} {Bm Bp : ℂ → ℂ}
    (h2 : n77_af3_T339two ψm Bm)
    (h3 : ∀ τ : ℂ, cexp (-(ψp * I)) * τ ∈ borelDisc (1 / 2) →
      n77_af2_Ip τ = n77_af3_c * cexp (I * Vcl / (2 * τ)) * borelSum ψp Bp τ) :
    ∃ B : ℂ → ℂ, ∃ r : ℝ, 0 < r ∧
      (∀ ξ ∈ ball (0 : ℂ) r,
        HasSum (fun k ↦ conj (V190.bP k) * ξ ^ k / (k.factorial : ℂ)) (B ξ)) ∧
      ∀ τ : ℂ, cexp (-(ψm * I)) * τ ∈ borelDisc (1 / 2) →
        cexp (-(ψp * I)) * τ ∈ borelDisc (1 / 2) →
        cexp (-(((π / 2 : ℝ) : ℂ) * I)) * τ ∈ borelDisc (1 / 2) →
        n77_af3_c * cexp (I * Vcl / (2 * τ)) * borelSum ψp Bp τ -
            n77_af3_c * cexp (I * Vcl / (2 * τ)) * borelSum ψm Bm τ = I * n77_af2_Im τ ∧
        I * n77_af2_Im τ =
          I * (n77_af3_c * cexp (-(I * Vcl) / (2 * τ)) * borelSum (π / 2) B τ) ∧
        (0 < τ.re → n77_af2_Im τ = n76_Km τ) := by
  have hpi := Real.pi_pos
  obtain ⟨A, σ, hσ, B, -, hBs, -, hBe, -, -, -, -⟩ := n77_af3_T338 h1
  have hΘ : π / 2 ∈ Ioo (n77_af3_deg 2) (n77_af3_deg 178) := by
    simp only [n77_af3_deg, mem_Ioo]; constructor <;> linarith
  refine ⟨B, σ⁻¹, inv_pos.2 hσ, hBs, fun τ hm hp hh ↦ ⟨?_, ?_, fun hre ↦ ?_⟩⟩
  · rw [← h3 τ hp, ← h2 τ hm]; ring
  · rw [(hBe (π / 2) hΘ τ hh).1]
  · exact ((n77_af2_P412_three).2.2.2.2 τ hre).2.1

end MockTheta.N77
