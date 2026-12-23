module

public import MockTheta.R163
public import QSeries.Identities.ThetaPartialFractions
import Mathlib.Tactic

/-!
# Theorem 155 (v163), with the value of `C₀`

`C₀ = 1 + 2Σ_{n≥1} (−1)ⁿ q^{n(n+1)/2}/(1 + qⁿ) = (1 + θ₄(q)²)/2`, from the partial fraction
expansion of `1/j(z; q)` at `z = −1` (`QSeries.Identities.hasSum_theta4_sq_lambert`), and the
whole theorem from `MockTheta.RK.theorem155`.
-/

@[expose] public section

open Filter Topology WithZero Finset
open scoped QTheory LaurentSeries

namespace MockTheta.K2T155

open MockTheta.Theorem31 MockTheta.PropN MockTheta.RK QSeries.Identities

variable {K : Type*} [Field K]

/-- `θ₄(q) = Σ_{n∈ℤ} (−1)ⁿ q^{n²} = (q; q)∞/(−q; q)∞` in `K((q))`. -/
theorem k2_theta4 : HasSum (fun n : ℤ ↦ (-1 : K⸨X⸩) ^ n * (pp : K⸨X⸩) ^ (n ^ 2))
    ((pp; pp)_∞ / (-pp; pp)_∞) :=
  hasSum_theta4 pp_ne_zero v_pp_lt_one

/-- **Theorem 155 (v163), the value of `C₀`**: `C₀ = (1 + θ₄(q)²)/2`, `θ₄ = (q; q)∞/(−q; q)∞`.

Scope: in `K((q))`, `K` a field with `2 ≠ 0`; `C₀ = rk_Ce 0`. -/
theorem k2_C0 (h2 : (2 : K) ≠ 0) :
    rk_Ce (K := K) 0 = (1 + ((pp; pp)_∞ / (-pp; pp)_∞) ^ 2) / 2 := by
  have h := hasSum_theta4_sq_lambert h2 (pp_ne_zero (K := K)) v_pp_lt_one
  have h2' : (2 : K⸨X⸩) ≠ 0 := by
    rw [← map_ofNat (HahnSeries.C (Γ := ℤ) (R := K)) 2]
    exact (map_ne_zero_iff _ HahnSeries.C_injective).2 h2
  have e : ∀ n : ℕ, (n + 1) * (n + 2 + 2 * 0) / 2 = (n + 2).choose 2 := fun n ↦ by
    rw [Nat.choose_two_right, mul_zero, add_zero, mul_comm]; rfl
  rw [rk_Ce]
  simp_rw [e]
  rw [h.tsum_eq]
  have h4 : (4 : K⸨X⸩) ≠ 0 := by
    rw [show (4 : K⸨X⸩) = 2 * 2 by norm_num]; exact mul_ne_zero h2' h2'
  field_simp
  ring

/-- **Theorem 155** (v163), whole: `𝔉_A(1, e) = C_e·π + Σ_{n≥1} q^{n(n+1+e)/2}·ρ̃_n/(−q)_n` with
`C_e = 1 + 2·Σ_{n≥1} (−1)ⁿ q^{n(n+1+e)/2}/(1 + qⁿ)` and the polynomials `ρ̃_n`, and
`C₀ = (1 + θ₄(q)²)/2` with `θ₄(q) = Σ (−1)ⁿ q^{n²} = (q; q)∞/(−q; q)∞`.

Scope: as `MockTheta.RK.theorem155` (in `K((q))`, `e = 2e'`, `e' ∈ ℕ`, `𝔉_A(1, e) =
rk_F 1 (-1) 2 (-1) 1 1 e`, `π = rk_π`, `C_e = rk_Ce e'`, `ρ̃_n = rk_ρ n`), with `2 ≠ 0` in `K` for
`C₀`; the value of `C₀` from the partial fraction expansion of `1/j(z; q)` at `z = −1`
(`QSeries.Identities.hasSum_inv_theta`, proved, not cited). The census names are not formalised.

[formalises: v163 Theorem 155] -/
theorem theorem155_whole (h2 : (2 : K) ≠ 0) :
    (∀ e' : ℕ, rk_F 1 (-1) 2 (-1) 1 1 (2 * (e' : ℤ)) = rk_Ce e' * rk_π +
      ∑' n : ℕ, (pp : K⸨X⸩) ^ ((n + 1) * (n + 2 + 2 * e') / 2) * rk_ρ (n + 1) / rk_p (n + 1)) ∧
    rk_Ce (K := K) 0 = (1 + ((pp; pp)_∞ / (-pp; pp)_∞) ^ 2) / 2 ∧
    HasSum (fun n : ℤ ↦ (-1 : K⸨X⸩) ^ n * (pp : K⸨X⸩) ^ (n ^ 2)) ((pp; pp)_∞ / (-pp; pp)_∞) :=
  ⟨theorem155, k2_C0 h2, k2_theta4⟩

end MockTheta.K2T155
