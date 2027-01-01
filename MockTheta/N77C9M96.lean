module

public import MockTheta.N77C9A0
import Mathlib.Tactic

/-!
# v231 Observation M96, whole

(a) is `n76_m96_a` (exact zeros of `A(h/m; 1)` for every odd `m`, `|A| ≥ 0.852` elsewhere);
(b) is `n77_b9_obsM96b` (the expansion `F/𝔏 − 1 = c₁(α)t + O(t²)` for `|α| < a₀`, `c₁(0) = 11/60`,
and the values of `c₁` at `α = 0.05, 0.09, 0.1`), where the range now contains `α = 0.1`
unconditionally because `1/10 < a₀` (`n77_c9_a0_bounds`).
-/

@[expose] public section

open Complex Finset Set Filter Topology
open scoped Real

noncomputable section

namespace MockTheta.N77

open MockTheta.V231 MockTheta.V189 MockTheta.V190 MockTheta.Z8 MockTheta.Z2 MockTheta.Z10

/-- **v231 Observation M96**. (a) For odd `m`, `gcd(h, m) = 1`, `ζ = e^{2πih/m}`, `y^m = 1/φ`:
`A(h/m; 1) = 0` iff `5 ∣ m` and `h ≡ ±2 (mod 5)`, `|A| ≥ 0.852` otherwise, `0.852 < |A| < 0.853`
at `m = 3`. (b) At `m = 1`: `F/𝔏 − 1 = c₁(α)t + O(t²)` for every `|α| ≤ 1/10` (inside the range
`|α| < a₀`, `0.1073658418 < a₀ < 0.1073658419`), with `c₁ = 11/60` at `α = 0` (where `F = ψ₁`)
and `|c₁| = 0.18345…, 0.18376…, 0.18387…` at `α = 0.05, 0.09, 0.1`.

Scope: as in `n76_m96_a` (exact zeros for every odd `m` in place of the numerical `|A| < 10⁻²²`
for `m ≤ 35`) and `n77_b9_obsM96b` (`𝔏` the leading term of Theorem 241 (a) at `m = 1`, `c₁`
in closed form, its values certified to `10⁻⁷`); the printed values in (b) are `|c₁|` and
`11/60 = 0.1833` at `α = 0`, as in the text corrected on 24 Dec 2026.
[formalises: v231 Observation M96] -/
theorem n77_c9_obsM96 :
    (∀ {m h : ℕ} {ζ : ℂ}, Odd m → h.Coprime m →
      ζ = Complex.exp (2 * Real.pi * Complex.I * (h / m)) → ∀ {y : ℝ}, 0 < y → y ^ m = zf_wφ →
      (zf_Wc m ζ 1 y 0 = 0 ↔ m % 5 = 0 ∧ (h % 5 = 2 ∨ h % 5 = 3)) ∧
      (¬ (m % 5 = 0 ∧ (h % 5 = 2 ∨ h % 5 = 3)) → 0.852 ≤ ‖zf_Wc m ζ 1 y 0‖) ∧
      (m = 3 → 0.852 < ‖zf_Wc m ζ 1 y 0‖ ∧ ‖zf_Wc m ζ 1 y 0‖ < 0.853)) ∧
    (1073658418 / 10000000000 < z10_a0 ∧ z10_a0 < 1073658419 / 10000000000) ∧
    (∃ C t₀ : ℝ, 0 < t₀ ∧ ∀ t : ℝ, 0 < t → t ≤ t₀ →
      ‖N6.n6_c101_psi1 (Real.exp (-t) : ℂ) / (n77_rr_L t : ℂ) - 1 - 11 / 60 * t‖ ≤
        C * t ^ 2) ∧
    (∀ α : ℝ, |α| ≤ 1 / 10 → ∀ w : ℂ, w ^ 2 + w = cexp (-(2 * π * I * α)) → ‖w‖ < 1 →
      ∃ C t₀ : ℝ, 0 < t₀ ∧ ∀ t : ℝ, 0 < t → t ≤ t₀ →
        ‖Fz (cexp (2 * π * I * α)) (cexp (-(t : ℂ))) /
            ((2 * π / ((1 : ℕ) ^ 2 * (t : ℂ) * ((1 + 2 * w) / (1 + w)))) ^ (1 / 2 : ℂ) *
              cexp (z10_V α (z10_Xs w) / ((1 : ℕ) ^ 2 * t)) *
              (zf_g 1 1 (cexp (-z10_Xs w / (1 : ℕ))) *
                zf_Wc 1 1 (cexp (2 * π * I * α)) (cexp (-z10_Xs w / (1 : ℕ))) 0)) -
          1 - n77_b9_c1f w * t‖ ≤ C * t ^ 2) ∧
    (∀ w : ℂ, w ^ 2 + w = 1 → n77_b9_c1f w = 11 / 60) ∧
    (∀ w : ℂ, w ^ 2 + w = cexp (-(2 * π * I * (0.05 : ℝ))) → ‖w‖ < 1 →
      0.18345 < ‖n77_b9_c1f w‖ ∧ ‖n77_b9_c1f w‖ < 0.18346) ∧
    (∀ w : ℂ, w ^ 2 + w = cexp (-(2 * π * I * (0.09 : ℝ))) → ‖w‖ < 1 →
      0.18376 < ‖n77_b9_c1f w‖ ∧ ‖n77_b9_c1f w‖ < 0.18377) ∧
    (∀ w : ℂ, w ^ 2 + w = cexp (-(2 * π * I * (0.1 : ℝ))) → ‖w‖ < 1 →
      0.18387 < ‖n77_b9_c1f w‖ ∧ ‖n77_b9_c1f w‖ < 0.18388) := by
  obtain ⟨hb0, hb1, hb2, hb3, hb4, hb5⟩ := n77_b9_obsM96b
  obtain ⟨a1, a2, a3⟩ := n77_c9_a0_bounds
  refine ⟨fun hodd hcop hζ _ hy0 hy ↦ N76.n76_m96_a hodd hcop hζ hy0 hy, ⟨a1, a2⟩, ?_,
    fun α hα ↦ hb1 α (by linarith), hb2, fun w hw hw1 ↦ (hb3 w hw hw1).2,
    fun w hw hw1 ↦ (hb4 w hw hw1).2, fun w hw hw1 ↦ (hb5 w hw hw1).2⟩
  obtain ⟨C, t₀, ht₀, h⟩ := hb0
  exact ⟨C, t₀, ht₀, fun t ht htt ↦ (h t ht htt).2⟩

end MockTheta.N77
