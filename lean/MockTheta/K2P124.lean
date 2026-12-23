module

public import MockTheta.Kronecker
public import MockTheta.MomentsK1
import Mathlib.Tactic

/-!
# Lemma P124 (v148), whole

(i) `γ₁ = 1`, `γ₂ = 2`, `γ_{n+2} = Qⁿγ_n + 2` (`lemmaP124_i`), and the equivalent form
`L(x) = x²L(Qx) + x(1 + x)/(1 − x)` for `L(x) = Σ γ_n xⁿ` as a power series in `x` over `K[[s]]`;
(ii) `L(sz) − L(s/z) = s(Q)∞Θ(z)E(z)²/(z⁻¹ − z)`, multiplied out, is `lemmaP216` (v201).
-/

@[expose] public section

open PowerSeries Finset
open scoped QTheory PowerSeries.DiscreteTopology LaurentSeries

namespace MockTheta.K2P124

open MockTheta.ZS

variable {K : Type*} [Field K]

/-- `L(x) = Σ_n γ_n xⁿ` as a power series in `x` with coefficients in `K[[s]]`. -/
noncomputable def k2_L : PowerSeries (K⟦X⟧) := PowerSeries.mk fun n ↦ γ n

/-- `L(x) = x²L(Qx) + x(1 + x)/(1 − x)`, with `1/(1 − x) = Σ xᵏ`. -/
theorem k2_L_fe : (k2_L : PowerSeries (K⟦X⟧)) =
    X ^ 2 * rescale ((X : K⟦X⟧) ^ 2) k2_L + X * (1 + X) * PowerSeries.mk 1 := by
  obtain ⟨g1, g2, gr⟩ := lemmaP124_i (K := K)
  refine PowerSeries.ext fun n ↦ ?_
  rcases n with _ | _ | n
  · simp [k2_L, γ]
  · simp [k2_L, g1, mul_add, add_mul, coeff_succ_X_mul, coeff_X_pow_mul', mul_assoc]
  · rw [k2_L, coeff_mk, gr, map_add, show n + 1 + 1 = n + 2 by ring,
      coeff_X_pow_mul, coeff_rescale, coeff_mk, mul_add, add_mul, mul_one, map_add,
      show n + 2 = (n + 1) + 1 by ring, mul_assoc, coeff_succ_X_mul, coeff_succ_X_mul,
      coeff_succ_X_mul, coeff_mk, coeff_mk, ← pow_mul]
    simp only [Pi.one_apply]
    norm_num

theorem k2_L_fe' : (1 - X) * ((k2_L : PowerSeries (K⟦X⟧)) - X ^ 2 * rescale ((X : K⟦X⟧) ^ 2) k2_L)
    = X * (1 + X) := by
  have h : (1 - X : PowerSeries (K⟦X⟧)) * PowerSeries.mk 1 = 1 := by
    ext n; rcases n with _ | n <;> simp [sub_mul, coeff_succ_X_mul]
  have e : (k2_L : PowerSeries (K⟦X⟧)) - X ^ 2 * rescale ((X : K⟦X⟧) ^ 2) k2_L =
      X * (1 + X) * PowerSeries.mk 1 := by
    rw [sub_eq_iff_eq_add, add_comm]; exact k2_L_fe
  rw [e]
  linear_combination (X * (1 + X)) * h

/-- **Lemma P124** (v148), whole: (i) `γ₁ = 1`, `γ₂ = 2`, `γ_{n+2} = Qⁿγ_n + 2`, equivalently
`L(x) = x²L(Qx) + x(1 + x)/(1 − x)`; (ii) `L(sz) − L(s/z) = s(Q)∞Θ(z)E(z)²/(z⁻¹ − z)`.

Scope: (i) in `K[[s]]`, `Q = s²`, `K` any field, the recurrence for every `n ≥ 0` (`γ₀ = 0`), and
`L` as a formal power series in `x` over `K[[s]]` (`k2_L`), `1/(1 − x)` as `Σ xᵏ`, also in the
form `(1 − x)(L(x) − x²L(Qx)) = x(1 + x)`. (ii) in `K[z, z⁻¹][[s]]`, `K` a field with `2 ≠ 0`,
multiplied by `z⁻¹ − z` (not a unit there): `s(Q)∞·Θ·E·E = (z⁻¹ − z)(L(sz) − L(s/z))`
(`lemmaP216` of v201, proved formally without Kronecker's formula); with `x = sz`,
`x(Q)∞²(x²; Q)∞(Q/x²; Q)∞/((x; Q)∞(Q/x; Q)∞)² = s(Q)∞Θ(z)E(z)²/(z⁻¹ − z)` since
`E = 1/((sz; Q)∞(s/z; Q)∞)` and `Θ = (Q)∞(z²; Q)∞(z⁻²; Q)∞`, so this is the general form for `x`
in the annulus written in the coordinate `z = x/s`.

[formalises: v148 Lemma P124 (i, and ii at x = sz times z⁻¹ − z)] -/
theorem lemmaP124 (h2 : (2 : K) ≠ 0) :
    ((γ 1 : K⟦X⟧) = 1 ∧ (γ 2 : K⟦X⟧) = 2 ∧ ∀ n, (γ (n + 2) : K⟦X⟧) = X ^ (2 * n) * γ n + 2) ∧
    (k2_L : PowerSeries (K⟦X⟧)) =
      X ^ 2 * rescale ((X : K⟦X⟧) ^ 2) k2_L + X * (1 + X) * PowerSeries.mk 1 ∧
    (1 - X) * ((k2_L : PowerSeries (K⟦X⟧)) - X ^ 2 * rescale ((X : K⟦X⟧) ^ 2) k2_L) =
      X * (1 + X) ∧
    ι (X * PQ) * (Θ * E * E) = (z (-1) - z 1) * (Lsz - Lszi : ZR K) :=
  ⟨lemmaP124_i, k2_L_fe, k2_L_fe', lemmaP216 h2⟩

end MockTheta.K2P124
