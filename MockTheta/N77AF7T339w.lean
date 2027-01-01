module

public import MockTheta.N77AF7Rconv
import Mathlib.Tactic

/-!
# v290 Theorem 339 (3) and Theorem 339 (whole)

* `n77_af7_stokes_conj`: the conjugate jump across `arg ξ = −π/2`:
  `𝔖₋^{B₊^*,−ψ₊} − 𝔖₋^{B₋^*,−ψ₋} = −iJ₁ = −i𝔖₊^{B^*,−π/2}` (reflected Borel functions
  `B^*(ξ) = conj B(ξ̄)`), by complex conjugation of the jump across `π/2`.
* `n77_af7_T339_three`: Theorem 339 (3): the two jumps and `R_conv(B₊) ≤ V` (`n77_af7_Rconv`).
* `n77_af7_T339`: Theorem 339, all parts.
-/

@[expose] public section

open Complex Set Metric QSeries.Borel
open scoped Real ComplexConjugate

noncomputable section

namespace MockTheta.N77

open MockTheta.V210 MockTheta.N76 MockTheta.V189

/-- The conjugate Stokes jump across `arg ξ = −π/2`. -/
theorem n77_af7_stokes_conj {ψm ψp : ℝ} (hm0 : Real.arctan (Vcl / π ^ 2) < ψm)
    (hm1 : ψm < π / 2) (hp0 : π / 2 < ψp) (hp1 : ψp < n77_af3_deg 145.5) :
    ∃ Bm Bp B : ℂ → ℂ, n77_af3_T339two ψm Bm ∧
      (∀ τ : ℂ, cexp (-(ψp * I)) * τ ∈ borelDisc (1 / 2) →
        n77_af2_Ip τ = n77_af3_c * cexp (I * Vcl / (2 * τ)) * borelSum ψp Bp τ) ∧
      (∃ r : ℝ, 0 < r ∧ ∀ ξ ∈ ball (0 : ℂ) r,
        HasSum (fun k ↦ conj (V190.bP k) * ξ ^ k / (k.factorial : ℂ)) (B ξ)) ∧
      ∀ τ : ℂ, cexp (-(((-ψm : ℝ) : ℂ) * I)) * τ ∈ borelDisc (1 / 2) →
        cexp (-(((-ψp : ℝ) : ℂ) * I)) * τ ∈ borelDisc (1 / 2) →
        cexp (-(((-(π / 2) : ℝ) : ℂ) * I)) * τ ∈ borelDisc (1 / 2) →
        n77_af3_c * cexp (-(I * Vcl) / (2 * τ)) * borelSum (-ψp) (borelConj Bp) τ -
            n77_af3_c * cexp (-(I * Vcl) / (2 * τ)) * borelSum (-ψm) (borelConj Bm) τ =
          -I * n77_af3_J1 τ ∧
        -I * n77_af3_J1 τ =
          -I * (n77_af3_c * cexp (I * Vcl / (2 * τ)) * borelSum (-(π / 2)) (borelConj B) τ) := by
  have hpi := Real.pi_pos
  obtain ⟨-, -, -, Bm, -, -, -, h2, -⟩ := n77_af7_T339_two.2 ψm hm0 hm1
  obtain ⟨-, -, -, Bp, -, -, -, h3⟩ := n77_af7_T339_one hp0 hp1
  obtain ⟨-, σ, hσ, B, -, hBs, -, -, -, -, -, hJe⟩ := n77_af3_T338 n77_af6_T338one
  refine ⟨Bm, Bp, B, h2, fun τ hτ ↦ (h3 τ hτ).1, ⟨σ⁻¹, inv_pos.2 hσ, hBs⟩,
    fun τ hm hp hh ↦ ⟨?_, ?_⟩⟩
  · have hm' := (conj_mem_rot_borelDisc (θ := ψm) (R := 1 / 2) (z := conj τ)).1
      (by simpa using hm)
    have hp' := (conj_mem_rot_borelDisc (θ := ψp) (R := 1 / 2) (z := conj τ)).1
      (by simpa using hp)
    have e1 := (h3 (conj τ) hp').1
    have e2 := h2 (conj τ) hm'
    have hup : n77_af3_c * cexp (I * Vcl / (2 * conj τ)) *
        (borelSum ψp Bp (conj τ) - borelSum ψm Bm (conj τ)) = I * n77_af2_Im (conj τ) := by
      have : I * n77_af2_Im (conj τ) =
          n77_af2_Ip (conj τ) - (n77_af2_Ip (conj τ) - I * n77_af2_Im (conj τ)) := by ring
      rw [this, e2, e1]; ring
    have hc := congrArg conj hup
    rw [map_mul, map_mul, map_sub, map_mul, n77_af3_conj_exp, Complex.conj_I,
      ← borelSum_conj, ← borelSum_conj] at hc
    have hcc : conj n77_af3_c = n77_af3_c := by simp [n77_af3_c, Complex.conj_ofReal]
    rw [hcc] at hc
    rw [n77_af3_J1, ← mul_sub, hc]
  · have hr : -(π / 2) ∈ Ioo (n77_af3_deg (-178)) (n77_af3_deg (-2)) := by
      simp only [n77_af3_deg, mem_Ioo]; constructor <;> linarith
    rw [(hJe _ hr τ hh).1]

/-- **Theorem 339 (3)** of v290: for `ψ₋ ∈ (ψ*, π/2)`, `ψ₊ ∈ (π/2, 145.5°)`
(`ψ* = arctan(V/π²)`) there are Borel functions with `K₊ = 𝔖₊^{B₋,ψ₋}`, `I₊ = 𝔖₊^{B₊,ψ₊}` and
(a) `𝔖₊^{B₊,ψ₊} − 𝔖₊^{B₋,ψ₋} = iK₋ = i𝔖₋^{B,π/2}` on `D(ψ₋, 1/2) ∩ D(ψ₊, 1/2) ∩ D(π/2, 1/2)`
(`n77_af7_stokes`); (b) the conjugate jump across `−π/2`, `𝔖₋^{B₊^*,−ψ₊} − 𝔖₋^{B₋^*,−ψ₋} =
−iJ₁ = −i𝔖₊^{B^*,−π/2}` (`n77_af7_stokes_conj`); (c) `R_conv(B₊) ≤ V`: `Σ β_jξ^j/j!` does not
converge on any disc of radius `R > V` (`n77_af7_Rconv`).

Scope: Borel sums as in `n77_af3_T339two`, `B^* = borelConj B`, `J₁ = n77_af3_J1` (`conj I₋(τ̄)`);
the text's "`B₊` is not analytically continuable across `iℝ_{>0}`" is formalised as (c), the
statement its proof gives; the jumps hold on the intersections of the three discs (for `τ = iy`,
`0 < y < ½min(sin ψ₋, sin ψ₊)`, these are all satisfied).

[formalises: v290 Theorem 339 (3)] -/
theorem n77_af7_T339_three :
    (∀ (ψm ψp : ℝ) (hm0 : Real.arctan (Vcl / π ^ 2) < ψm) (hm1 : ψm < π / 2)
      (hp0 : π / 2 < ψp) (hp1 : ψp < n77_af3_deg 145.5),
      type_of% (n77_af7_stokes hm0 hm1 hp0 hp1) ∧
        type_of% (n77_af7_stokes_conj hm0 hm1 hp0 hp1)) ∧
    ∀ R : ℝ, Vcl < R →
      ¬ ∀ ξ : ℂ, ‖ξ‖ < R → Summable (fun k ↦ V190.bP k * ξ ^ k / (k.factorial : ℂ)) :=
  ⟨fun _ _ hm0 hm1 hp0 hp1 ↦ ⟨n77_af7_stokes hm0 hm1 hp0 hp1,
    n77_af7_stokes_conj hm0 hm1 hp0 hp1⟩, fun _ hR ↦ n77_af7_Rconv hR⟩

/-- **Theorem 339** of v290, all parts: (1) `n77_af7_T339_one` (`I₊ = 𝔖₊^{B,ψ}` for
`ψ ∈ (π/2, 145.5°)`), (2) `n77_af7_T339_two` (Gevrey bounds of `K₊` on `𝒮(φ₁, φ₂; 1/2)`,
`ψ* − π/2 < φ₁`, `φ₂ < π`, and `K₊ = 𝔖₊^{B,ψ}` for `ψ ∈ (ψ*, π/2)`), (3) `n77_af7_T339_three`
(the Stokes jumps `+i` across `π/2` and `−i` across `−π/2`, and `R_conv(B₊) ≤ V`).

Scope: see the three parts; no hypotheses.

[formalises: v290 Theorem 339] -/
theorem n77_af7_T339 :
    (∀ (ψ : ℝ) (hψ0 : π / 2 < ψ) (hψ1 : ψ < n77_af3_deg 145.5),
      type_of% (n77_af7_T339_one hψ0 hψ1)) ∧
    type_of% n77_af7_T339_two ∧ type_of% n77_af7_T339_three :=
  ⟨fun _ hψ0 hψ1 ↦ n77_af7_T339_one hψ0 hψ1, n77_af7_T339_two, n77_af7_T339_three⟩

end MockTheta.N77
