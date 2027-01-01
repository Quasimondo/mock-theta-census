module

public import MockTheta.N77AD2BFR46
public import MockTheta.N77AD1Thm335c
import Mathlib.Tactic

/-!
# v288 Theorem 335 without hypotheses

BFR Theorem 4.2 `(4.6)` is now proved (`n77_ad2_bfr46`), so the hypotheses `n77_ad1_BFR46` of
`n77_ad1_thm335_one`, `n77_ad1_thm335_two`, `n77_ad1_thm335` are dropped. These theorems
supersede those three (part (3), `n77_ad1_thm335_three`, needed no hypothesis).
-/

@[expose] public section

open Finset Filter Topology
open scoped QTheory

noncomputable section

namespace MockTheta.N77

open QSeries.Analytic

/-- BFR (4.6) at the four points `±ω, ±ω²`. -/
lemma n77_ad2_bfr46_omega {q ω : ℂ} (hq0 : q ≠ 0) (hq : ‖q‖ < 1) (hω : ω ^ 2 + ω + 1 = 0) :
    n77_ad1_BFR46 ω q ∧ n77_ad1_BFR46 (ω ^ 2) q ∧ n77_ad1_BFR46 (-ω) q ∧
      n77_ad1_BFR46 (-ω ^ 2) q := by
  obtain ⟨hω0, -, -, -⟩ := n77_ad1_omega_facts hω
  obtain ⟨-, -, -, hpos, hpos2, hneg, hneg2⟩ := n77_ad1_omega_sq_facts hq0 hq hω
  exact ⟨n77_ad2_bfr46 hq0 hq hω0 hpos, n77_ad2_bfr46 hq0 hq (pow_ne_zero 2 hω0) hpos2,
    n77_ad2_bfr46 hq0 hq (neg_ne_zero.mpr hω0) hneg,
    n77_ad2_bfr46 hq0 hq (neg_ne_zero.mpr (pow_ne_zero 2 hω0)) hneg2⟩

/-- **v288 Theorem 335 (1)**: for `0 < |q| < 1`, `x ≠ 0`, `x ∉ q^ℤ`,
`H(x; 1/q) = (1 − x⁻¹) + (1 − x⁻²)ψ₃(x; q) + P·(x − x(1 + x)ψ₄(x; q))`,
with `P = (−q; q)_∞/((xq; q)_∞(q/x; q)_∞)`.
Scope: as in the text; BFR Theorem 4.2 `(4.6)` is proved (`n77_ad2_bfr46`).
[formalises: v288 Theorem 335 (1)] -/
theorem n77_ad2_thm335_one {x q : ℂ} (hq0 : q ≠ 0) (hq : ‖q‖ < 1) (hx0 : x ≠ 0)
    (hx : ∀ k : ℤ, x ≠ q ^ k) :
    n77_ad1_H x q⁻¹ = (1 - x⁻¹) + (1 - x⁻¹ ^ 2) * n77_ad1_psi3 x q +
      n77_ad1_Pr x q * (x - x * (1 + x) * n77_ad1_psi4 x q) :=
  n77_ad1_thm335_one hq0 hq hx0 hx (n77_ad2_bfr46 hq0 hq hx0 hx)

/-- **v288 Theorem 335 (2)**: for `0 < |q| < 1` and `ω² + ω + 1 = 0`:
`𝒞₁(1/q) = H(−ω; 1/q) = Σ qⁿ(−q; q)_n²/(−q³; q³)_n
 = 1/2 + (3/2)F(q) + (1/2)(−q; q)_∞²/(−q³; q³)_∞·(3Ψ₄(q) − 2)`,
`𝒞₂(1/q) = H(ω; 1/q) = Σ qⁿ(q²; q²)_n/(q³; q³)_n
 = 3/2 − (3/2)F(q) − (1/2)(q²; q²)_∞/(q³; q³)_∞·(2 − Ψ₃(q))`;
the companions satisfy `𝒞ⱼ⁽²⁾ = 𝒞ⱼ` inside and the stated shifts outside.
Scope: the text's real parts on `(0, 1)` and analytic continuation are replaced by averaging over
`x ↔ x⁻¹`, valid for all `0 < |q| < 1`; `Ψ₃, Ψ₄` are taken in their pentagonal forms (the
notation's equality with the character forms over `m` prime to `6` is not formalised here).
[formalises: v288 Theorem 335 (2)] -/
theorem n77_ad2_thm335_two {q ω : ℂ} (hq0 : q ≠ 0) (hq : ‖q‖ < 1) (hω : ω ^ 2 + ω + 1 = 0) :
    (HasSum (fun n : ℕ ↦ q ^ n * (-q; q)_n ^ 2 / (-q ^ 3; q ^ 3)_n) (n77_ad1_H (-ω) q⁻¹) ∧
      n77_ad1_H (-ω) q⁻¹ = 1 / 2 + 3 / 2 * n77_ad1_F q +
        1 / 2 * ((-q; q)_∞ ^ 2 / (-q ^ 3; q ^ 3)_∞) * (3 * n77_ad1_Psi4 q - 2)) ∧
    (HasSum (fun n : ℕ ↦ q ^ n * (q ^ 2; q ^ 2)_n / (q ^ 3; q ^ 3)_n) (n77_ad1_H ω q⁻¹) ∧
      n77_ad1_H ω q⁻¹ = 3 / 2 - 3 / 2 * n77_ad1_F q -
        1 / 2 * ((q ^ 2; q ^ 2)_∞ / (q ^ 3; q ^ 3)_∞) * (2 - n77_ad1_Psi3 q)) ∧
    n77_ad1_H (-ω) q = n77_ad1_C1 q ∧ n77_ad1_H ω q = n77_ad1_C2 q ∧
    n77_ad1_C1two q = n77_ad1_C1 q ∧ n77_ad1_C2two q = n77_ad1_C2 q ∧
    n77_ad1_C1two q⁻¹ = n77_ad1_H (-ω) q⁻¹ + (-q; q)_∞ ^ 2 / (-q ^ 3; q ^ 3)_∞ ∧
    n77_ad1_C2two q⁻¹ = n77_ad1_H ω q⁻¹ + (q ^ 2; q ^ 2)_∞ / (q ^ 3; q ^ 3)_∞ := by
  obtain ⟨h1, h2, h3, h4⟩ := n77_ad2_bfr46_omega hq0 hq hω
  exact n77_ad1_thm335_two hq0 hq hω h1 h2 h3 h4

/-- **v288 Theorem 335** (whole): parts (1), (2) (`n77_ad2_thm335_one`, `n77_ad2_thm335_two`)
and (3) (`n77_ad1_thm335_three`), without hypotheses.
Scope: `0 < |q| < 1`; in (2) the averaging over `x ↔ x⁻¹` replaces real parts, and
`Ψ₃, Ψ₄` are in their pentagonal forms.
[formalises: v288 Theorem 335] -/
theorem n77_ad2_thm335 {q : ℂ} (hq0 : q ≠ 0) (hq : ‖q‖ < 1) :
    (∀ x : ℂ, x ≠ 0 → (∀ k : ℤ, x ≠ q ^ k) →
      n77_ad1_H x q⁻¹ = (1 - x⁻¹) + (1 - x⁻¹ ^ 2) * n77_ad1_psi3 x q +
        n77_ad1_Pr x q * (x - x * (1 + x) * n77_ad1_psi4 x q)) ∧
    (∀ ω : ℂ, ω ^ 2 + ω + 1 = 0 →
      n77_ad1_H (-ω) q⁻¹ = 1 / 2 + 3 / 2 * n77_ad1_F q +
          1 / 2 * ((-q; q)_∞ ^ 2 / (-q ^ 3; q ^ 3)_∞) * (3 * n77_ad1_Psi4 q - 2) ∧
        n77_ad1_H ω q⁻¹ = 3 / 2 - 3 / 2 * n77_ad1_F q -
          1 / 2 * ((q ^ 2; q ^ 2)_∞ / (q ^ 3; q ^ 3)_∞) * (2 - n77_ad1_Psi3 q) ∧
        n77_ad1_C1two q⁻¹ = n77_ad1_H (-ω) q⁻¹ + (-q; q)_∞ ^ 2 / (-q ^ 3; q ^ 3)_∞ ∧
        n77_ad1_C2two q⁻¹ = n77_ad1_H ω q⁻¹ + (q ^ 2; q ^ 2)_∞ / (q ^ 3; q ^ 3)_∞) ∧
    (3 * n77_ad1_theta4 (q ^ 9) - n77_ad1_theta4 q) / 2 =
      (q ^ 2; q ^ 2)_∞ * (-q; q ^ 3)_∞ * (-q ^ 2; q ^ 3)_∞ := by
  refine ⟨fun x hx0 hx ↦ n77_ad2_thm335_one hq0 hq hx0 hx, fun ω hω ↦ ?_, ?_⟩
  · obtain ⟨⟨-, a⟩, ⟨-, b⟩, -, -, -, -, c, d⟩ := n77_ad2_thm335_two hq0 hq hω
    exact ⟨a, b, c, d⟩
  · obtain ⟨e1, e2, e3⟩ := n77_ad1_thm335_three hq0 hq
    rw [e1, e2, e3]

end MockTheta.N77
