module

public import MockTheta.N34PhiC
import Mathlib.Tactic

/-!
# v16 Lemma Φ, whole

`n34_lemmaPhi_ii`: Lemma Φ (ii) for every `b` with `Re b > 0` (analyticity, the two functional
equations, the inversion relation with `Φ_b(0)² = e^{−t/24 + π²/(6t)}`, `t = −2πib²`, and the
meromorphic continuation in `z`); `n34_lemmaPhi`: (i) and (ii) together.
-/

@[expose] public section

open Complex Set Filter Topology
open scoped Real

noncomputable section

namespace MockTheta.N34

open QSeries.Analytic MockTheta.Z9

/-- The inversion relation in the form of v16: `Φ_b(z)Φ_b(−z) = Φ_b(0)²e^{πiz²}` and
`Φ_b(0)² = e^{−t/24 + π²/(6t)}`, `t = −2πib²`. -/
theorem n34_inversion_t {b z : ℂ} {ε : ℝ} (hb : 0 < b.re) (hε : 0 < ε) (hεb : ε < π * b.re)
    (hεb' : ε < π * (b⁻¹).re) (hz : 2 * |z.im| < b.re + (b⁻¹).re) :
    cexp (n34_fad b z ε) * cexp (n34_fad b (-z) ε) =
        cexp (n34_fad b 0 ε) ^ 2 * cexp (π * I * z ^ 2) ∧
      cexp (n34_fad b 0 ε) ^ 2 =
        cexp (-(-2 * π * I * b ^ 2) / 24 + π ^ 2 / (6 * (-2 * π * I * b ^ 2))) := by
  have hb0 : b ^ 2 ≠ 0 := pow_ne_zero 2 (by rintro rfl; simp at hb)
  have h0 := n34_inversion (z := 0) hb hε hεb hεb'
    (by rw [zero_im, abs_zero, mul_zero]; linarith [n34_inv_re_pos hb])
  rw [neg_zero, ← sq, show (π : ℂ) * I * 0 ^ 2 = 0 by ring, Complex.exp_zero, mul_one] at h0
  refine ⟨?_, ?_⟩
  · rw [h0]; exact n34_inversion hb hε hεb hεb' hz
  · rw [h0]; exact n34_exp_t hb0

/-- **Lemma Φ (ii)** of v16: for a fixed height `ε > 0` of the line `ℝ + i0`,

* Faddeev's integral `n34_fad b z ε` is holomorphic in `(b, z)` on
  `ε < π·min(Re b, Re(1/b))`, `|Im z| < Re(b + 1/b)/2` (in particular analytic in `b`);
* for every `b` with `Re b > 0` (`ε` admissible for `b`) the functional equations
  `Φ_b(z − ib^{±1}/2) = (1 + e^{2πb^{±1}z})·Φ_b(z + ib^{±1}/2)` hold, `Φ_b = e^{n34_fad b · ε}`;
* the inversion relation `Φ_b(z)Φ_b(−z) = Φ_b(0)²e^{πiz²}` with
  `Φ_b(0)² = e^{−t/24 + π²/(6t)}`, `t = −2πib²`, holds;
* `Φ_b` continues to a meromorphic function of `z` on `ℂ`.

Scope: all `b` with `Re b > 0` (also `Re b² ≤ 0` and real `b`), every admissible height `ε`
(`0 < ε < π·min(Re b, Re(1/b))`, the contour `ℝ + i0`); the functional equations are stated
where both sides are given by the integral (`|Im z| < Re(1/b)/2`, resp. `|Im z| < Re b/2`), the
inversion relation on the strip `|Im z| < Re(b + 1/b)/2`. The meromorphic continuation is an
explicit function `n34_Phic b` (built from the functional equation in the direction `ib`),
`MeromorphicOn` on `ℂ` and equal to `e^{n34_fad b z ε}` on the strip.
[formalises: v16 Lemma Φ (ii)] -/
theorem n34_lemmaPhi_ii {ε : ℝ} (hε : 0 < ε) :
    DifferentiableOn ℂ (fun p : ℂ × ℂ ↦ n34_fad p.1 p.2 ε) (n34_dom ε) ∧
    ∀ b : ℂ, 0 < b.re → ε < π * b.re → ε < π * (b⁻¹).re →
      (∀ z : ℂ, 2 * |z.im| < (b⁻¹).re → cexp (n34_fad b (z - I * b / 2) ε) =
        (1 + cexp (2 * π * b * z)) * cexp (n34_fad b (z + I * b / 2) ε)) ∧
      (∀ z : ℂ, 2 * |z.im| < b.re → cexp (n34_fad b (z - I * b⁻¹ / 2) ε) =
        (1 + cexp (2 * π * b⁻¹ * z)) * cexp (n34_fad b (z + I * b⁻¹ / 2) ε)) ∧
      (∀ z : ℂ, 2 * |z.im| < b.re + (b⁻¹).re →
        cexp (n34_fad b z ε) * cexp (n34_fad b (-z) ε) =
          cexp (n34_fad b 0 ε) ^ 2 * cexp (π * I * z ^ 2)) ∧
      cexp (n34_fad b 0 ε) ^ 2 =
        cexp (-(-2 * π * I * b ^ 2) / 24 + π ^ 2 / (6 * (-2 * π * I * b ^ 2))) ∧
      ∃ Φ : ℂ → ℂ, MeromorphicOn Φ univ ∧
        ∀ z : ℂ, 2 * |z.im| < b.re + (b⁻¹).re → Φ z = cexp (n34_fad b z ε) := by
  refine ⟨n34_differentiableOn_fad hε, fun b hb hεb hεb' ↦ ⟨fun z hz ↦ ?_, fun z hz ↦ ?_,
    fun z hz ↦ (n34_inversion_t hb hε hεb hεb' hz).1,
    (n34_inversion_t (z := 0) hb hε hεb hεb'
      (by rw [zero_im, abs_zero, mul_zero]; linarith [n34_inv_re_pos hb])).2,
    n34_Phic b, n34_Phic_meromorphic hb, fun z hz ↦ ?_⟩⟩
  · exact n34_fad_shift hε hεb hεb' hz
  · exact n34_fad_shift_inv hε hεb hεb' hz
  · obtain ⟨h0, h1, h2⟩ := n34_eps_valid hb
    rw [n34_Phic_strip hb hz, n34_Phi, n34_fad_height h0 hε h1 h2 hεb hεb' hz]

/-- **Lemma Φ** of v16, (i) and (ii): Faddeev's integral `Φ_b(z) = e^{n34_fad b z ε}`
(`Re b > 0`, the line `ℝ + i0` at height `0 < ε < π·min(Re b, Re(1/b))`,
`|Im z| < Re(b + 1/b)/2`) is the product formula of v12 for `Im b² > 0` and `Φ_{1/b}` for
`Im b² < 0`; it is analytic in `b`, satisfies both functional equations and the inversion
relation with `Φ_b(0)² = e^{−t/24 + π²/(6t)}` for all `Re b > 0`, and continues meromorphically
in `z`.

Scope: as in `n34_lemmaPhi_i` and `n34_lemmaPhi_ii` (the contour `ℝ + i0` is any line
`Im ξ = ε` below the first zeros of the denominator; products stated as `e^{Φ}·D = N`; the
functional equations where both sides are integrals; the continuation as an explicit
`MeromorphicOn` function equal to `e^{Φ}` on the strip).
[formalises: v16 Lemma Φ] -/
theorem n34_lemmaPhi {ε : ℝ} (hε : 0 < ε) :
    (∀ b z : ℂ, 0 < b.re → ε < π * b.re → ε < π * (b⁻¹).re →
      2 * |z.im| < b.re + (b⁻¹).re →
      (0 < (b ^ 2).im → cexp (n34_fad b z ε) * z9_D (b ^ 2) z = z9_N (b ^ 2) z ∧
        (z9_D (b ^ 2) z ≠ 0 → cexp (n34_fad b z ε) = z9_Phi (b ^ 2) z)) ∧
      ((b ^ 2).im < 0 → cexp (n34_fad b z ε) * z9_D (b ^ 2)⁻¹ z = z9_N (b ^ 2)⁻¹ z ∧
        (z9_D (b ^ 2)⁻¹ z ≠ 0 → cexp (n34_fad b z ε) = z9_Phi (b ^ 2)⁻¹ z))) ∧
    DifferentiableOn ℂ (fun p : ℂ × ℂ ↦ n34_fad p.1 p.2 ε) (n34_dom ε) ∧
    ∀ b : ℂ, 0 < b.re → ε < π * b.re → ε < π * (b⁻¹).re →
      (∀ z : ℂ, 2 * |z.im| < (b⁻¹).re → cexp (n34_fad b (z - I * b / 2) ε) =
        (1 + cexp (2 * π * b * z)) * cexp (n34_fad b (z + I * b / 2) ε)) ∧
      (∀ z : ℂ, 2 * |z.im| < b.re → cexp (n34_fad b (z - I * b⁻¹ / 2) ε) =
        (1 + cexp (2 * π * b⁻¹ * z)) * cexp (n34_fad b (z + I * b⁻¹ / 2) ε)) ∧
      (∀ z : ℂ, 2 * |z.im| < b.re + (b⁻¹).re →
        cexp (n34_fad b z ε) * cexp (n34_fad b (-z) ε) =
          cexp (n34_fad b 0 ε) ^ 2 * cexp (π * I * z ^ 2)) ∧
      cexp (n34_fad b 0 ε) ^ 2 =
        cexp (-(-2 * π * I * b ^ 2) / 24 + π ^ 2 / (6 * (-2 * π * I * b ^ 2))) ∧
      ∃ Φ : ℂ → ℂ, MeromorphicOn Φ univ ∧
        ∀ z : ℂ, 2 * |z.im| < b.re + (b⁻¹).re → Φ z = cexp (n34_fad b z ε) :=
  ⟨fun _ _ hb h1 h2 hz ↦ n34_lemmaPhi_i hb hε h1 h2 hz, n34_lemmaPhi_ii hε⟩

end MockTheta.N34
