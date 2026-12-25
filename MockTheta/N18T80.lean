module

public import MockTheta.N18T47
public import MockTheta.N14AppellLerch
public import QSeries.AppellLerch.JacobiQuartic
import Mathlib.Tactic

/-!
# Theorem 80 (v82): the constant `ε(ν)` of the pair

Notation of v82 for the pair, `0 < |t| < 1`: `B = t²`, `Π = b = (−t; t²)∞`, `J = (t²; t²)∞`,
`a = (t; t²)∞`, `W = s₀ + Π·𝔪(−t)`, `Δ = S[θ]/(Π·J)`,
`ε(ν) = [m(1, t², ν) − 𝔪(t²)]/Π² + ⅛Π⁶J`, and (v67)
`s^h = φ(t)·[(t; t²)∞⁸ − 16t·(−t²; t²)∞⁸]/(−t; t²)∞⁴`.

* `n18_W_sub_Delta`: `W − Δ = 2𝔪(t²)/Π² − ¼Π⁶J` (Theorem 47 of v64);
* `n18_eps_eq`: `ε(ν) = ⅛Π⁶J − c_B·T_B(−ν)²/Π²` (Theorem 74 (b) of v77);
* `n18_eps_neg_one`, `n18_eps_self`, `n18_eps_neg`: `ε(−1) = ⅛Π⁶J = −ε(t)`,
  `ε(−t) = −(J/(8b²))(2a⁸ − b⁸) = −s^h/8`;
* `n18_sh_eq`: `s^h = J(2a⁸ − b⁸)/b²` (Jacobi's quartic identity);
* `n18_pair_eq`: `𝐪₀/Π + m(1, t², ν)·V₊/Π² = G + ε(ν)·V₊`, given the identity (I2) for `𝐪₀`;
* `n18_theorem80_eps`: these together.

The sums `g_ν` of Theorem 79 and the vectors `𝐪₀`, `V_±` are not defined here.
-/

@[expose] public section

namespace MockTheta.N18

open QSeries.AppellLerch QSeries.Identities QSeries.Analytic MockTheta.N14

variable {t : ℂ}

/-- `W = s₀ + Π·𝔪(−t)` (v64, v82), in the variable `t` (`s₀` in the base `p = −t`). -/
noncomputable def n18_W (t : ℂ) : ℂ :=
  n18_s0 (-t) + qPochhammerInf (-t) (t ^ 2) * n14_frakm (-t)

/-- `ε(ν) = [m(1, t², ν) − 𝔪(t²)]/Π² + ⅛Π⁶J` (v82, Theorem 80). -/
noncomputable def n18_eps (t ν : ℂ) : ℂ :=
  (n14_m 1 (t ^ 2) ν - n14_frakm (t ^ 2)) / qPochhammerInf (-t) (t ^ 2) ^ 2 +
    qPochhammerInf (-t) (t ^ 2) ^ 6 * qPochhammerInf (t ^ 2) (t ^ 2) / 8

/-- `s^h(t) = φ(t)·[(t; t²)∞⁸ − 16t·(−t²; t²)∞⁸]/(−t; t²)∞⁴` (v67). -/
noncomputable def n18_sh (t : ℂ) : ℂ :=
  n14_phi t * (qPochhammerInf t (t ^ 2) ^ 8 - 16 * t * qPochhammerInf (-t ^ 2) (t ^ 2) ^ 8) /
    qPochhammerInf (-t) (t ^ 2) ^ 4

/-- `Π = (−t; t²)∞ ≠ 0`. -/
theorem n18_Pi_ne_zero (ht : ‖t‖ < 1) : qPochhammerInf (-t) (t ^ 2) ≠ 0 := fun h ↦ by
  have hq := n18_norm_sq_lt ht
  have h1 := qPochhammerInf_mul_neg hq t
  have h2 := qPochhammerInf_neg_mul_odd hq
  rw [← h1, h, mul_zero, mul_zero] at h2
  exact zero_ne_one h2

/-- `W − Δ = 2𝔪(t²)/Π² − ¼Π⁶J` (v82, from Theorem 47 of v64). -/
theorem n18_W_sub_Delta (ht0 : t ≠ 0) (ht : ‖t‖ < 1) :
    n18_W t - n18_Delta (-t) = 2 * n14_frakm (t ^ 2) / qPochhammerInf (-t) (t ^ 2) ^ 2 -
      qPochhammerInf (-t) (t ^ 2) ^ 6 * qPochhammerInf (t ^ 2) (t ^ 2) / 4 := by
  have h := n18_theorem47.2 t ht0 ht
  rw [n18_W]
  linear_combination h

/-- `ε(ν) = ⅛Π⁶J − c_B·T_B(−ν)²/Π²`, `c_B = J³/(4ψ(B)²)`, for `ν ∉ B^ℤ`. -/
theorem n18_eps_eq (ht0 : t ≠ 0) (ht : ‖t‖ < 1) {ν : ℂ} (hν0 : ν ≠ 0)
    (hν : ∀ k : ℤ, ν ≠ (t ^ 2) ^ k) :
    n18_eps t ν = qPochhammerInf (-t) (t ^ 2) ^ 6 * qPochhammerInf (t ^ 2) (t ^ 2) / 8 -
      qPochhammerInf (t ^ 2) (t ^ 2) ^ 3 / (4 * n14_psi (t ^ 2) ^ 2) *
        n14_T (t ^ 2) (-ν) ^ 2 / qPochhammerInf (-t) (t ^ 2) ^ 2 := by
  have h := (n14_theorem74_b (n18_sq_ne_zero ht0) (n18_norm_sq_lt ht)).2 (-ν)
    (neg_ne_zero.mpr hν0) fun k h ↦ hν k (neg_injective h)
  rw [neg_neg] at h
  rw [n18_eps, h]
  change (appellLerch 1 (t ^ 2) (-1) - _ - appellLerch 1 (t ^ 2) (-1)) / _ + _ = _
  ring

/-- `ε(−1) = ⅛Π⁶J`. -/
theorem n18_eps_neg_one (t : ℂ) :
    n18_eps t (-1) = qPochhammerInf (-t) (t ^ 2) ^ 6 * qPochhammerInf (t ^ 2) (t ^ 2) / 8 := by
  rw [n18_eps]
  change (appellLerch 1 (t ^ 2) (-1) - appellLerch 1 (t ^ 2) (-1)) / _ + _ = _
  rw [sub_self, zero_div, zero_add]

/-- `φ(t) = Π²J`. -/
theorem n18_phi_eq_prod (ht0 : t ≠ 0) (ht : ‖t‖ < 1) :
    n14_phi t = qPochhammerInf (-t) (t ^ 2) ^ 2 * qPochhammerInf (t ^ 2) (t ^ 2) := by
  rw [n14_phi_eq ht0 ht]
  exact jTheta_sq_neg ht0

/-- `φ(−t) = a²J`. -/
theorem n18_phi_neg_eq_prod (ht0 : t ≠ 0) (ht : ‖t‖ < 1) :
    n14_phi (-t) = qPochhammerInf t (t ^ 2) ^ 2 * qPochhammerInf (t ^ 2) (t ^ 2) := by
  rw [n14_phi_eq (neg_ne_zero.mpr ht0) (by rwa [norm_neg]), neg_neg, neg_sq]
  exact jTheta_sq_self ht0

/-- `ε(t) = −⅛Π⁶J`. -/
theorem n18_eps_self (ht0 : t ≠ 0) (ht : ‖t‖ < 1) :
    n18_eps t t = -(qPochhammerInf (-t) (t ^ 2) ^ 6 * qPochhammerInf (t ^ 2) (t ^ 2) / 8) := by
  have hJ := qPochhammerInf_self_ne_zero (n18_norm_sq_lt ht)
  have hPi := n18_Pi_ne_zero ht
  have h := n14_lemmaP22.2 t ht0 ht
  rw [n18_eps, h, n18_phi_eq_prod ht0 ht]
  field_simp
  ring

/-- `ε(−t) = −(J/(8b²))·(2a⁸ − b⁸)`. -/
theorem n18_eps_neg (ht0 : t ≠ 0) (ht : ‖t‖ < 1) :
    n18_eps t (-t) = -(qPochhammerInf (t ^ 2) (t ^ 2) / (8 * qPochhammerInf (-t) (t ^ 2) ^ 2)) *
      (2 * qPochhammerInf t (t ^ 2) ^ 8 - qPochhammerInf (-t) (t ^ 2) ^ 8) := by
  have hJ := qPochhammerInf_self_ne_zero (n18_norm_sq_lt ht)
  have hPi := n18_Pi_ne_zero ht
  have h := n14_lemmaP22.2 (-t) (neg_ne_zero.mpr ht0) (by rwa [norm_neg])
  rw [neg_sq] at h
  rw [n18_eps, h, n18_phi_neg_eq_prod ht0 ht]
  field_simp
  ring

/-- `s^h = J·(2a⁸ − b⁸)/b²` (v82), by Jacobi's `b⁸ − a⁸ = 16t·(−t²; t²)∞⁸`. -/
theorem n18_sh_eq (ht0 : t ≠ 0) (ht : ‖t‖ < 1) :
    n18_sh t = qPochhammerInf (t ^ 2) (t ^ 2) *
      (2 * qPochhammerInf t (t ^ 2) ^ 8 - qPochhammerInf (-t) (t ^ 2) ^ 8) /
        qPochhammerInf (-t) (t ^ 2) ^ 2 := by
  have hPi := n18_Pi_ne_zero ht
  have h := qPochhammerInf_quartic ht0 ht
  rw [n18_sh, n18_phi_eq_prod ht0 ht, ← h]
  field_simp
  ring

/-- **The pair** (v82, proof of Theorem 80): if `𝐪₀ = ½[S[θ]/J]·V₊ + ½𝔱·Π·V₋` (the identity
(I2) of v61), then `𝐪₀/Π + m(1, t², ν)·V₊/Π² = G + ε(ν)·V₊` with `G = ½𝔱V₋ + ½WV₊`. -/
theorem n18_pair_eq (ht0 : t ≠ 0) (ht : ‖t‖ < 1) (ν frt : ℂ) (Vp Vm q0 : ℂ × ℂ)
    (hI2 : q0 = (1 / 2 * (n18_Stheta (-t) / qPochhammerInf (t ^ 2) (t ^ 2))) • Vp +
      (1 / 2 * frt * qPochhammerInf (-t) (t ^ 2)) • Vm) :
    (1 / qPochhammerInf (-t) (t ^ 2)) • q0 +
        (n14_m 1 (t ^ 2) ν / qPochhammerInf (-t) (t ^ 2) ^ 2) • Vp =
      ((1 / 2 * frt) • Vm + (1 / 2 * n18_W t) • Vp) + n18_eps t ν • Vp := by
  have hJ := qPochhammerInf_self_ne_zero (n18_norm_sq_lt ht)
  have hPi := n18_Pi_ne_zero ht
  have hW := n18_W_sub_Delta ht0 ht
  have hD : n18_Delta (-t) = n18_Stheta (-t) /
      (qPochhammerInf (-t) (t ^ 2) * qPochhammerInf (t ^ 2) (t ^ 2)) := by
    rw [n18_Delta, neg_sq]
  have hε : n18_eps t ν = n14_m 1 (t ^ 2) ν / qPochhammerInf (-t) (t ^ 2) ^ 2 -
      1 / 2 * n18_W t + 1 / 2 * (n18_Stheta (-t) /
        (qPochhammerInf (-t) (t ^ 2) * qPochhammerInf (t ^ 2) (t ^ 2))) := by
    rw [← hD, n18_eps]
    linear_combination hW / 2
  have h1 : (1 / qPochhammerInf (-t) (t ^ 2)) * (1 / 2 * frt * qPochhammerInf (-t) (t ^ 2)) =
      1 / 2 * frt := by field_simp
  have h2 : (1 / qPochhammerInf (-t) (t ^ 2)) *
      (1 / 2 * (n18_Stheta (-t) / qPochhammerInf (t ^ 2) (t ^ 2))) =
      1 / 2 * (n18_Stheta (-t) /
        (qPochhammerInf (-t) (t ^ 2) * qPochhammerInf (t ^ 2) (t ^ 2))) := by field_simp
  rw [hI2, hε, smul_add, smul_smul, smul_smul, h1, h2]
  module

/-- **Theorem 80** (v82), the constant `ε(ν)` of the pair: `W − Δ = 2𝔪(t²)/Π² − ¼Π⁶J`;
`ε(ν) = [m(1, t², ν) − 𝔪(t²)]/Π² + ⅛Π⁶J = ⅛Π⁶J − c_B·T_B(−ν)²/Π²`;
`ε(−1) = ⅛Π⁶J = −ε(t)` and `ε(−t) = −s^h(t)/8`; and
`𝐪₀/Π + m(1, t², ν)·V₊/Π² = G + ε(ν)·V₊` for `G = ½𝔱V₋ + ½WV₊`, given (I2).

Scope: `t ∈ ℂ`, `0 < |t| < 1` (the text's `R`), `B = t²`, `Π = (−t; t²)∞`, `J = (t²; t²)∞`;
`ε` is `n18_eps` (the first form is its definition), `W = s₀ + Π·𝔪(−t)` is `n18_W`, `Δ` is
`n18_Delta (-t)`, `c_B = J³/(4ψ(B)²)` with `n14_psi`, `T_B` is `n14_T`, and `s^h` is `n18_sh`
(the product formula of v67). The sums `g_ν` of Theorem 79 and the vectors `𝐪₀`, `V_±` of
v59–v61 are not formalised: in the last clause `𝐪₀`, `V_±` are arbitrary elements of `ℂ²` and
`𝔱` an arbitrary number with (I2) as a hypothesis, and the left side stands for
`(g_ν(−1), g_ν(−1/t²))` (Theorem 79 (a), not proved here). So this is the part of Theorem 80
that follows from Theorem 47 of v64, Theorem 74 (b) of v77 and Lemma P22 of v65.
[formalises: v82 Theorem 80 (the constant ε and its values, given Theorem 79 and I2)] -/
theorem n18_theorem80_eps (ht0 : t ≠ 0) (ht : ‖t‖ < 1) :
    n18_W t - n18_Delta (-t) = 2 * n14_frakm (t ^ 2) / qPochhammerInf (-t) (t ^ 2) ^ 2 -
      qPochhammerInf (-t) (t ^ 2) ^ 6 * qPochhammerInf (t ^ 2) (t ^ 2) / 4 ∧
    (∀ ν : ℂ, ν ≠ 0 → (∀ k : ℤ, ν ≠ (t ^ 2) ^ k) →
      n18_eps t ν = qPochhammerInf (-t) (t ^ 2) ^ 6 * qPochhammerInf (t ^ 2) (t ^ 2) / 8 -
        qPochhammerInf (t ^ 2) (t ^ 2) ^ 3 / (4 * n14_psi (t ^ 2) ^ 2) *
          n14_T (t ^ 2) (-ν) ^ 2 / qPochhammerInf (-t) (t ^ 2) ^ 2) ∧
    (n18_eps t (-1) = qPochhammerInf (-t) (t ^ 2) ^ 6 * qPochhammerInf (t ^ 2) (t ^ 2) / 8 ∧
      n18_eps t t = -(qPochhammerInf (-t) (t ^ 2) ^ 6 * qPochhammerInf (t ^ 2) (t ^ 2) / 8) ∧
      n18_eps t (-t) = -(n18_sh t / 8)) ∧
    ∀ (ν frt : ℂ) (Vp Vm q0 : ℂ × ℂ),
      q0 = (1 / 2 * (n18_Stheta (-t) / qPochhammerInf (t ^ 2) (t ^ 2))) • Vp +
        (1 / 2 * frt * qPochhammerInf (-t) (t ^ 2)) • Vm →
      (1 / qPochhammerInf (-t) (t ^ 2)) • q0 +
          (n14_m 1 (t ^ 2) ν / qPochhammerInf (-t) (t ^ 2) ^ 2) • Vp =
        ((1 / 2 * frt) • Vm + (1 / 2 * n18_W t) • Vp) + n18_eps t ν • Vp := by
  refine ⟨n18_W_sub_Delta ht0 ht, fun ν hν0 hν ↦ n18_eps_eq ht0 ht hν0 hν,
    ⟨n18_eps_neg_one t, n18_eps_self ht0 ht, ?_⟩,
    fun ν frt Vp Vm q0 h ↦ n18_pair_eq ht0 ht ν frt Vp Vm q0 h⟩
  have hPi := n18_Pi_ne_zero ht
  rw [n18_eps_neg ht0 ht, n18_sh_eq ht0 ht]
  field_simp

end MockTheta.N18
