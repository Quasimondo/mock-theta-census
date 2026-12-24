module

public import MockTheta.N75DT180
public import MockTheta.N75HT188n
import Mathlib.Tactic

/-!
# v177 Theorem 180 with the text's upper bound `C/√t`

The window argument `n75_d_main180` of `N75DT180` together with the Gaussian sum over the blocks
`n75_h_Eb_upper` of `N75HT188` (the same `β_n` and `E_β`), concluded by `n75_h_conclude`.
-/

@[expose] public section

open Complex Set Filter Topology
open scoped Real

noncomputable section

namespace MockTheta.N75

open QSeries.Analytic MockTheta.N57 MockTheta.N60

/-- **Theorem 180** of v177: let `F₂ = (−q)_n`, `s₂ = +1`, `log²2·(a + c − 2b)/(2(ac − b²)) <
π²/(2a + 1)`, `β_n = q^{E₂(n)}(−q)_n` and `E_β = Σ_k β_{Nk}`. Then
`c₁·e^{k_c(v_c)/(N²t)} ≤ |E_β| ≤ (C/√t)·e^{k_c(v_c)/(N²t)}`, `f/E_β → Ω⁻(ζ)`, and where
`Ω⁻(ζ) ≠ 0`, `t·log|f| → k_c(v_c)/N²`, i.e. `N²t·log|f|/(4π²) → k_c(v_c)/(4π²)`.

Scope: `ζ` a primitive root of unity of odd order `N`, `q = ζe^{−t}`, integers `a ≥ 1`, `b, c, d,
e` with `a + d`, `c + e` even and `ac − b² > 0`; `f = Σ_n β_n I_n` (`n75_d_f180`, summed over `m`
first) with `I_n` of Theorem 178; `E_β = n75_d_Eb`; `v_c > 0` with `c·v_c = log(1 + e^{−v_c})`,
`k_c = n75_d_k c`; `Ω⁻(ζ) = n75_d_Omega` (sums over `ZMod N`, `x = e^{−v_c/N}`, `y_c = e^{−v_c}`).
The bounds for `|E_β|` hold for small `t`. The exponent `κ(ζ)` is the limit of
`N²t·log|f|/(4π²)` (last clause); the remark "for `N = 1` this is Theorem 176" is a consistency
remark and not restated.
[formalises: v177 Theorem 180] -/
theorem n75_t_thm180 {N : ℕ} [NeZero N] (hN : Odd N) {ζ : ℂ} (hζ : IsPrimitiveRoot ζ N)
    {a b c d e : ℤ} (ha : 1 ≤ a) (had : Even (a + d)) (hce : Even (c + e))
    (hD : 0 < a * c - b ^ 2) {vc : ℝ} (hvc0 : 0 < vc)
    (hvc : c * vc = Real.log (1 + Real.exp (-vc)))
    (hyp : Real.log 2 ^ 2 * (a + c - 2 * b) / (2 * (a * c - b ^ 2)) < π ^ 2 / (2 * a + 1)) :
    (∀ t : ℝ, 0 < t → (N : ℝ) ^ 2 * t ≤ 1 →
      Summable (fun n ↦ n75_d_beta180 ζ c e t n * n75_d_I178 ζ a b d t n) ∧
      Summable (fun k ↦ n75_d_beta180 ζ c e t (N * k))) ∧
    (∃ c₁ C : ℝ, 0 < c₁ ∧ 0 < C ∧ ∀ᶠ t in 𝓝[>] (0 : ℝ),
      c₁ * Real.exp (n75_d_k c vc / (N ^ 2 * t)) ≤ ‖n75_d_Eb N ζ c e t‖ ∧
      ‖n75_d_Eb N ζ c e t‖ ≤ C / Real.sqrt t * Real.exp (n75_d_k c vc / (N ^ 2 * t))) ∧
    Tendsto (fun t ↦ n75_d_f180 ζ a b c d e t / n75_d_Eb N ζ c e t) (𝓝[>] 0)
      (𝓝 (n75_d_Omega N ζ a b c d e vc)) ∧
    (n75_d_Omega N ζ a b c d e vc ≠ 0 →
      Tendsto (fun t ↦ t * Real.log ‖n75_d_f180 ζ a b c d e t‖) (𝓝[>] 0)
        (𝓝 (n75_d_k c vc / N ^ 2)) ∧
      Tendsto (fun t ↦ (N : ℝ) ^ 2 * t * Real.log ‖n75_d_f180 ζ a b c d e t‖ / (4 * π ^ 2))
        (𝓝[>] 0) (𝓝 (n75_d_k c vc / (4 * π ^ 2)))) := by
  have hvc' : c * vc = n60c_h vc := hvc
  have hc : 0 < c := by
    by_contra h
    push Not at h
    nlinarith [sq_nonneg b]
  have hNr : (0 : ℝ) < N := by exact_mod_cast hN.pos
  obtain ⟨c₂, hc₂, hmain⟩ := n75_d_main180 hN hζ ha had hce hD hvc0 hvc' hyp
  obtain ⟨Cu, hCu, hup⟩ := n75_h_Eb_upper hN hζ hc hce hvc0 hvc'
  obtain ⟨hB, hlim, hlog⟩ := n75_h_conclude hNr hc₂ hCu hmain fun t ht ht1 ↦ (hup t ht ht1).2
  refine ⟨(n75_d_thm180 hN hζ ha had hce hD hvc0 hvc hyp).1, hB, hlim, fun hΩ ↦ ⟨?_, ?_⟩⟩
  · have h := (hlog hΩ).div_const ((N : ℝ) ^ 2)
    refine h.congr fun t ↦ ?_
    field_simp
  · exact (hlog hΩ).div_const _

end MockTheta.N75
