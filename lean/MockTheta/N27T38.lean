module

public import MockTheta.N27AEuler
public import MockTheta.N27CP10
public import MockTheta.N27BRed
import Mathlib.Tactic

/-!
# Theorem 37 (v55) and Theorem 38 (v56): the kernel integrals below the axis in closed form

For `Im x < 0`, `b = √x`, `Q = e^{−2πix}`, `P = e^{πi/x}` (notation of `MockTheta.N27Defs`):

* `n27_theorem38`: `J(a₁/b; w̃) = b·{N_Q(1/z₁)·[r̂₀·μ(a) + C_{w̃}(a₁)·μ(a₁ − ½) + E_{w̃}(a₁)] +
  r̂₀·𝒬₀^{c₀}(a) + C_{w̃}(a₁)·𝒬₁(a₁)}`, `w̃ = e^{2πic₀/x}`, `a = a₁ + c₀`, for the integral along
  `b·(L* + iη)`;
* `n27_theorem37`: the case `c₀ = 0`, `η = 0`, and
  `I(a/b) = b·{N_Q(1/z)·[C″(a)·μ(a − ½) + E″(a)] + C″(a)·𝒬₁(a)}`.

The proof is the text's: Euler's series under the integral (Lemma P9, `MockTheta.N27AEuler`),
partial fractions and the Mordell integral on the slanted line (Lemma P10,
`MockTheta.N27CP10`), and the rules (M1), (M2) (`MockTheta.N27BRed`).
-/

@[expose] public section

open Complex
open scoped Real QTheory

noncomputable section

namespace MockTheta.N27

/-- **Theorem 38** (v56): let `Im x < 0`, `c₀ ∈ ℂ`, `w̃ = e^{2πic₀/x}` with `w̃·P^{2k+1} ≠ 1` for
all `k ≥ 0`, and `κ̂ = Im(c₀ + x/2)/Im x`. For every `a₁ ∈ ℂ` (the text's `a` is `a₁ + c₀`) and
every `η` with `max(κ̂ − 1, −½) < η < min(κ̂, ½)`,
`J(a₁/b; w̃) = b·{N_Q(1/z₁)·[r̂₀·μ(a) + C_{w̃}(a₁)·μ(a₁ − ½) + E_{w̃}(a₁)] + r̂₀·𝒬₀^{c₀}(a) +
C_{w̃}(a₁)·𝒬₁(a₁)}`, `r̂₀ = e^{πic₀²/x+2πia₁c₀/x}/(Pw̃; P²)_∞`.

Scope: the statement of the text for the integral along `b·(L* + iη)` (`n27_J`; below the axis
`Φ_b` is given by its product at the modulus `1/x`). The braces are `n27_T38 x c₀ a₁`. The
conditions on `η` are written as `−½ < η < ½` and `−½ < η − Im c₀/Im x < ½`, which is
`κ̂ − 1 < η < κ̂`; such an `η` exists exactly for `−½ < κ̂ < 3/2`. The identification of this
integral with the continuation from the upper half-plane (Lemma P58 of v88) is not formalised.
[formalises: v56 Theorem 38] -/
theorem n27_theorem38 {x : ℂ} (hx : x.im < 0) (a₁ c₀ : ℂ) {η : ℝ}
    (hη : -(1 / 2) < η) (hη2 : η < 1 / 2)
    (hc : -(1 / 2) < η - c₀.im / x.im) (hc2 : η - c₀.im / x.im < 1 / 2)
    (hω : ∀ k : ℕ, cexp (2 * π * I * c₀ / x) * n27_P x ^ (2 * k + 1) ≠ 1) :
    n27_J x (cexp (2 * π * I * c₀ / x)) η (a₁ / n27_b x) = n27_b x * n27_T38 x c₀ a₁ := by
  rw [(n27_J_eq_tsum_Kint hx a₁ c₀ hη hη2 hc hc2).2, ← (n27_hasSum_c_mul_K hx a₁ c₀ hω).tsum_eq]
  congr 1
  exact tsum_congr fun j ↦ by rw [(n27_Kint_eq hx _ c₀ hη hη2 hc hc2 hω).2]

/-- The formula for `I` of Theorem 37 (v55), on every line `b·(L* + iη)`, `−½ < η < ½`:
`I(a/b) = b·{N_Q(1/z)·[C″(a)·μ(a − ½) + E″(a)] + C″(a)·𝒬₁(a)}`. -/
theorem n27_I_eq_T37I {x : ℂ} (hx : x.im < 0) (a : ℂ) {η : ℝ}
    (hη : -(1 / 2) < η) (hη2 : η < 1 / 2) :
    n27_I x η (a / n27_b x) = n27_b x * n27_T37I x a := by
  rw [(n27_I_eq_tsum_K2int hx a hη hη2).2, ← (n27_hasSum_c_mul_K2 hx a).tsum_eq]
  congr 1
  exact tsum_congr fun j ↦ by rw [(n27_K2int_eq hx _ hη hη2).2]

/-- `P^n ≠ 1` for `n ≥ 1`. -/
lemma n27_P_pow_ne_one {x : ℂ} (hx : x.im < 0) (k : ℕ) : n27_P x ^ (2 * k + 1) ≠ 1 := fun h ↦ by
  have h1 := congrArg norm h
  rw [norm_pow, norm_one] at h1
  have h2 : ‖n27_P x‖ ^ (2 * k + 1) < 1 :=
    pow_lt_one₀ (norm_nonneg _) (n27_red_norm_P_lt_one hx) (by omega)
  linarith

/-- The formula for `J` at `w̃ = 1` (`c₀ = 0`) on the line `b·L*`. -/
theorem n27_J_one_eq {x : ℂ} (hx : x.im < 0) (a : ℂ) :
    n27_J x 1 0 (a / n27_b x) = n27_b x * n27_T38 x 0 a := by
  have h := n27_theorem38 hx a 0 (η := 0) (by norm_num) (by norm_num) (by simp) (by simp)
    (by simpa using n27_P_pow_ne_one hx)
  simpa using h

/-- **Theorem 37** (v55): for `Im x < 0` and all `a ∈ ℂ`, with `z = e^{2πia}`,
`J(a/b) = b·{N_Q(1/z)·[r₀·μ(a) + C(a)·μ(a − ½) + E(a)] + r₀·𝒬₀(a) + C(a)·𝒬₁(a)}` and
`I(a/b) = b·{N_Q(1/z)·[C″(a)·μ(a − ½) + E″(a)] + C″(a)·𝒬₁(a)}`, `r₀ = 1/(P; P²)_∞`.

Scope: the statement of the text for the integrals along `b·L*` (`n27_J x 1 0`, `n27_I x 0`;
below the axis `Φ_b` is given by its product at the modulus `1/x`). `C = C[ρ]`, `E = E[ρ]`,
`C″ = C[ρ″]`, `E″ = E[ρ″]` are `n27_Cof`, `n27_Eof` with `n27_rho x 1`, `n27_rho2 x`; the
explicit forms of `C`, `C″` in the notation block of v55 §3 are `n27_Cof_rho_one_eq`,
`n27_Cof_rho2_eq`. The identification of these integrals with the continuations from the upper
half-plane (Lemma P58 of v88) is not formalised.
[formalises: v55 Theorem 37] -/
theorem n27_theorem37 {x : ℂ} (hx : x.im < 0) (a : ℂ) :
    n27_J x 1 0 (a / n27_b x) = n27_b x *
      (n27_NQ x (cexp (-(2 * π * I * a))) *
          (1 / (n27_P x; n27_P x ^ 2)_∞ * n27_mu x a +
            n27_Cof x (n27_rho x 1) a * n27_mu x (a - 1 / 2) + n27_Eof x (n27_rho x 1) a) +
        1 / (n27_P x; n27_P x ^ 2)_∞ * n27_Q0 x 0 a +
        n27_Cof x (n27_rho x 1) a * n27_Q1 x a) ∧
    n27_I x 0 (a / n27_b x) = n27_b x *
      (n27_NQ x (cexp (-(2 * π * I * a))) *
          (n27_Cof x (n27_rho2 x) a * n27_mu x (a - 1 / 2) + n27_Eof x (n27_rho2 x) a) +
        n27_Cof x (n27_rho2 x) a * n27_Q1 x a) := by
  refine ⟨?_, n27_I_eq_T37I hx a (by norm_num) (by norm_num)⟩
  rw [n27_J_one_eq hx a, n27_T38, n27_rhat]
  simp

end MockTheta.N27
