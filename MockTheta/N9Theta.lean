module

public import MockTheta.N6C101
public import QSeries.Analytic.ThetaOddRoot
import Mathlib.Tactic

/-!
# v236 Corollary 101: the bound for `θ₄` near a root of unity of odd order

For `m` odd and `ζ = e^{2πih/m}`: `|θ₄(ζe^{−t})| ≤ C t^{−1/2} e^{−π²/(4m²t)}` for small `t > 0`
(`n9_th4_bound`), the hypothesis `hθ` of `N6.n6_c101_a` and `N6.n6_c101_b`. The proof is the
generic `QSeries.Analytic.norm_theta4_odd_root_le` (residue classes modulo `m` and Poisson
summation; the constant term vanishes since `(−1)^{k+m}ζ^{(k+m)²} = −(−1)^kζ^{k²}`).
-/

@[expose] public section

open Complex Filter Topology
open scoped Real

noncomputable section

namespace MockTheta.N9

open N6 QSeries.Analytic

/-- `θ₄(q) = Σ_{k∈ℤ} (−1)^k q^{k²}` for `|q| < 1`. -/
lemma n9_th4_eq_tsum_int {q : ℂ} (hq : ‖q‖ < 1) :
    n6_c101_theta4 q = ∑' k : ℤ, (-1 : ℂ) ^ k.natAbs * q ^ (k.natAbs ^ 2) := by
  rw [n6_c101_theta4]
  exact theta4_nat_eq_tsum_int hq

/-- **The `θ₄` bound of Corollary 101** (v236): for `m` odd and `ζ = e^{2πih/m}`,
`|θ₄(ζe^{−t})| ≤ C t^{−1/2} e^{−π²/(4m²t)}` for `0 < t < 1`. This is the hypothesis `hθ` of
`N6.n6_c101_a`, `N6.n6_c101_b` (coprimality of `h` and `m` is not used). -/
theorem n9_th4_bound {m h : ℕ} (hm : Odd m) (_ : h.Coprime m) {ζ : ℂ}
    (hζ : ζ = cexp (2 * π * I * (h / m))) :
    ∃ C t₀ : ℝ, 0 < t₀ ∧ ∀ t : ℝ, 0 < t → t < t₀ →
      ‖n6_c101_theta4 (ζ * (Real.exp (-t) : ℂ))‖ ≤
        C * t ^ (-(1 / 2 : ℝ)) * Real.exp (-(π ^ 2 / (4 * m ^ 2 * t))) := by
  obtain ⟨C, hC⟩ := norm_theta4_odd_root_le hm h
  refine ⟨C, 1, one_pos, fun t ht ht1 ↦ ?_⟩
  have hq : ‖ζ * (Real.exp (-t) : ℂ)‖ < 1 := by
    rw [hζ, norm_mul, Complex.norm_exp, Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le]
    have : (2 * π * I * ((h : ℂ) / m)).re = 0 := by
      rw [show 2 * (π : ℂ) * I * ((h : ℂ) / m) = ((2 * π * (h / m) : ℝ) : ℂ) * I by
        push_cast; ring]
      simp
    rw [this, Real.exp_zero, one_mul]
    exact Real.exp_lt_one_iff.2 (by linarith)
  rw [n9_th4_eq_tsum_int hq, hζ]
  exact hC t ht ht1.le

end MockTheta.N9
