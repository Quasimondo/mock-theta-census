module

public import MockTheta.N77V1P398
import Mathlib.Tactic

/-!
# v283 Corollary 152 (1): the fifth-order transformation laws from the kernel integrals

* `n77_v1_c152_one`: the four laws of `f₁`, `ψ₁`, `f₀`, `ψ₀` with the Mordell integrals
  `M₁ = (60t/π)^{1/2}L(2/5, 10t)`, `M₀ = (60t/π)^{1/2}L(1/5, 10t)` (Zwegers 2002,
  Propositions 4.10, 4.13), and the laws (Q2) of `χ₀`, `χ₁` with `√(135t/π)L(1/5, 10t)`,
  `√(135t/π)L(2/5, 10t)`: v24 Theorem 16 for the kernel integrals (`N21.n21_thm16`), the laws of
  `χ₀`, `χ₁` with the kernel integrals (`n77_v1_chi_law`, from (R1)–(R4)), and Theorem 326 on
  `Re t > 0` (the kernel integrals are the Mordell integrals, `N21.n21_Mk_eq`).
-/

@[expose] public section

open Complex MockTheta.Z9 QSeries.Modular QSeries.Analytic MockTheta.N6 MockTheta.N16
  MockTheta.N21
open scoped QTheory Real

noncomputable section

namespace MockTheta.N77

variable {x : ℂ}

/-- `(3/2)(60t/π)^{1/2} = (135t/π)^{1/2}`. -/
lemma n77_v1_root135 (hx : 0 < x.im) :
    3 / 2 * (60 * n16_t x / π) ^ (1 / 2 : ℂ) = (135 * n16_t x / π) ^ (1 / 2 : ℂ) := by
  have ht := n16_t_ne hx
  have hpi : (π : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
  rw [show 135 * n16_t x / π = ((9 / 4 : ℝ) : ℂ) * (60 * n16_t x / π) by push_cast; ring,
    n16_sqrt_real_mul (by norm_num) (div_ne_zero (mul_ne_zero (by norm_num) ht) hpi)]
  rw [show (9 / 4 : ℝ) = (3 / 2) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  push_cast; ring

/-- **v283 Corollary 152 (1)**. For `Im x > 0`, `q = e(x)`, `t = −2πix`, `p = e(−1/(2x))`,
`c_± = (π(5 ± √5)/(10t))^{1/2}`, `M₁ = (60t/π)^{1/2}L(2/5, 10t)`,
`M₀ = (60t/π)^{1/2}L(1/5, 10t)`: the four laws of v24 Theorem 16 for `f₁`, `ψ₁`, `f₀`, `ψ₀`
with `M₁`, `M₀`, and
`q^{−1/60}(χ₀(q²) − 2) = −c₋p^{−1/120}(χ₀(p) − 2) − c₊p^{71/120}χ₁(p) − √(135t/π)L(1/5, 10t)`,
`q^{71/60}χ₁(q²) = −c₊p^{−1/120}(χ₀(p) − 2) + c₋p^{71/120}χ₁(p) − √(135t/π)L(2/5, 10t)`.

Scope: `M` is `N16.n16_M`, `L` is `N16.n16_L`, `c₊`, `c₋` are `N16.n16_cP`, `N16.n16_cM`,
`q^α = qOf (αx)`, `p^α = qOf (α(−1/x)/2)`. Route of the text: v24 Theorem 16 for the kernel
integrals (`N21.n21_thm16`), the subtracted laws (`n77_v1_chi_law`, (R1)–(R4)) and Theorem 326 on
`Re t > 0`, which is used in the form `N21.n21_Mk_eq` (v24 Theorem 17, `N21.n21_thm17`); the
proof of Theorem 326 without the transformation laws (Lemmas P395–P397) is not used here.
[formalises: v283 Corollary 152 (1)] -/
theorem n77_v1_c152_one (hx : 0 < x.im) :
    (qOf (11 * x / 60) * n6_c101_f1 (qOf x) = n16_M x 0 +
      2 * n16_cP x * (qOf (-(-1 / x) / 240) * (n6_c101_F0 (qOf (-1 / x / 2)) - 1)) -
      2 * n16_cM x * (qOf (71 * (-1 / x) / 240) * n6_c101_F1 (qOf (-1 / x / 2))) ∧
    2 * (qOf (11 * x / 60) * n6_c101_psi1 (qOf x)) = -n16_M x 0 +
      2 * n16_cP x * (qOf (-(-1 / x) / 240) * n6_c101_phi0 (-qOf (-1 / x / 2))) +
      2 * n16_cM x * (qOf (-49 * (-1 / x) / 240) * n6_c101_phi1 (-qOf (-1 / x / 2))) ∧
    qOf (-x / 60) * n6_c101_f0 (qOf x) = n16_M x 1 +
      2 * n16_cM x * (qOf (-(-1 / x) / 240) * (n6_c101_F0 (qOf (-1 / x / 2)) - 1)) +
      2 * n16_cP x * (qOf (71 * (-1 / x) / 240) * n6_c101_F1 (qOf (-1 / x / 2))) ∧
    2 * (qOf (-x / 60) * n6_c101_psi0 (qOf x)) = -n16_M x 1 +
      2 * n16_cM x * (qOf (-(-1 / x) / 240) * n6_c101_phi0 (-qOf (-1 / x / 2))) -
      2 * n16_cP x * (qOf (-49 * (-1 / x) / 240) * n6_c101_phi1 (-qOf (-1 / x / 2)))) ∧
    qOf (-x / 60) * (n6_c101_chi0 (qOf (2 * x)) - 2) =
      -n16_cM x * (qOf (-(-1 / x) / 240) * (n6_c101_chi0 (qOf (-1 / x / 2)) - 2)) -
      n16_cP x * (qOf (71 * (-1 / x) / 240) * n6_c101_chi1 (qOf (-1 / x / 2))) -
      (135 * n16_t x / π) ^ (1 / 2 : ℂ) * n16_L (1 / 5) (10 * n16_t x) ∧
    qOf (71 * x / 60) * n6_c101_chi1 (qOf (2 * x)) =
      -n16_cP x * (qOf (-(-1 / x) / 240) * (n6_c101_chi0 (qOf (-1 / x / 2)) - 2)) +
      n16_cM x * (qOf (71 * (-1 / x) / 240) * n6_c101_chi1 (qOf (-1 / x / 2))) -
      (135 * n16_t x / π) ^ (1 / 2 : ℂ) * n16_L (2 / 5) (10 * n16_t x) := by
  obtain ⟨hδ, hδ'⟩ := n21_delta_spec hx
  have h16 := n21_thm16 hx hδ hδ'
  have hM : n21_M x (n21_delta x) = n16_M x := n21_Mk_eq hx
  rw [hM] at h16
  obtain ⟨c0, c1⟩ := n77_v1_chi_law hx
  rw [n21_Mk_eq hx] at c0 c1
  have hr := n77_v1_root135 hx
  have m0 : n16_M x 0 = (60 * n16_t x / π) ^ (1 / 2 : ℂ) * n16_L (2 / 5) (10 * n16_t x) := rfl
  have m1 : n16_M x 1 = (60 * n16_t x / π) ^ (1 / 2 : ℂ) * n16_L (1 / 5) (10 * n16_t x) := rfl
  refine ⟨h16, ?_, ?_⟩
  · rw [c0, m1, ← hr]; ring
  · rw [c1, m0, ← hr]; ring

end MockTheta.N77
