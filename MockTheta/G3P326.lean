module

public import MockTheta.G3Unify
import Mathlib.Tactic

/-!
# The g₃ paper: two-variable reversal and telescoping for Schneider's cyclic sum
(v242 Lemma P326 (b), identities (1.1))

For a primitive `m`-th root of unity `q₀` and `x₁, x₂`,
`T_m(x₁, x₂) = Σ_{r=0}^{m−1} q₀^r (x₁; q₀)_r (q₀x₂; q₀)_r`, `Δ_m(x₁, x₂) = (1 − x₁^m)(1 − x₂^m)`;
for `X₀, Y`,

`S_fwd(Y) = Σ_{j=0}^{m−1} q₀^{j(j+1)} Y^{2j+1} / ((X₀Y; q₀)_{j+1} (q₀Y/X₀; q₀)_{j+1})`,
`S_tail(Y) = X₀^{−2} Y Σ_{j=1}^m (q₀Y/X₀; q₀)_{j−1} (X₀Y; q₀)_j q₀^j`.

`lemmaP326_b_11` proves the two identities (1.1):
`S_fwd(Y) = Y^{−1} T_m(X₀Y^{−1}, X₀^{−1}Y^{−1}) / Δ_m(X₀Y^{−1}, X₀^{−1}Y^{−1})` and
`S_tail(Y) = (1 − Δ_m(X₀Y, X₀^{−1}Y))/X₀ − Y T_m(X₀Y, X₀^{−1}Y)`.
Part (a) (the Fermat-curve product identity, proved in the addendum by Liouville's theorem on the
Fermat curve) is formalised in `G3Fermat.lean` by an algebraic argument; the derivative identity
(1.2) of part (b) is not formalised here.
-/

@[expose] public section

open Finset
open scoped QTheory

namespace MockTheta.G3

variable {K : Type*} [Field K]

/-- `T_m(x₁, x₂) = Σ_{r=0}^{m−1} q₀^r (x₁; q₀)_r (q₀x₂; q₀)_r`. -/
def g3_T2 (m : ℕ) (q₀ x₁ x₂ : K) : K := ∑ r ∈ range m, q₀ ^ r * (x₁; q₀)_r * (q₀ * x₂; q₀)_r

/-- `Δ_m(x₁, x₂) = (1 − x₁^m)(1 − x₂^m)`. -/
def g3_Δ2 (m : ℕ) (x₁ x₂ : K) : K := (1 - x₁ ^ m) * (1 - x₂ ^ m)

/-- `S_fwd(Y) = Σ_{j=0}^{m−1} q₀^{j(j+1)} Y^{2j+1} / ((X₀Y; q₀)_{j+1} (q₀Y/X₀; q₀)_{j+1})`. -/
def g3_Sfwd (m : ℕ) (q₀ X₀ Y : K) : K :=
  ∑ j ∈ range m, q₀ ^ (j * (j + 1)) * Y ^ (2 * j + 1) /
    ((X₀ * Y; q₀)_(j + 1) * (q₀ * Y / X₀; q₀)_(j + 1))

/-- `S_tail(Y) = X₀^{−2} Y Σ_{j=1}^m (q₀Y/X₀; q₀)_{j−1} (X₀Y; q₀)_j q₀^j`, over `j = i + 1`. -/
def g3_Stail (m : ℕ) (q₀ X₀ Y : K) : K :=
  X₀⁻¹ ^ 2 * Y * ∑ i ∈ range m, (q₀ * Y / X₀; q₀)_i * (X₀ * Y; q₀)_(i + 1) * q₀ ^ (i + 1)

variable {m : ℕ} {q : K}

lemma g3_Δ2_eq (hm : 0 < m) (hq : IsPrimitiveRoot q m) (x₁ x₂ : K) :
    (x₁; q)_m * (q * x₂; q)_m = g3_Δ2 m x₁ x₂ := by
  rw [g3_poch_root hm hq, g3_poch_root hm hq, mul_pow, hq.pow_eq_one, one_mul, g3_Δ2]

/-- The reversed terms of `S_fwd`: for `(j + 1) + r = m`,
`q^{j(j+1)} (x₁x₂)^j / ((x₁; q)_{j+1} (qx₂; q)_{j+1})
= q^r (x₂^{−1}; q)_r (q/x₁; q)_r (x₁x₂)^{m−1} / Δ_m(x₁, x₂)`. -/
lemma g3_fwd_term2 (hm : 0 < m) (hq : IsPrimitiveRoot q m) {x₁ x₂ : K} (h₁ : x₁ ≠ 0)
    (h₂ : x₂ ≠ 0) (hΔ : g3_Δ2 m x₁ x₂ ≠ 0) {j r : ℕ} (hjr : (j + 1) + r = m) :
    q ^ (j * (j + 1)) * (x₁ * x₂) ^ j / ((x₁; q)_(j + 1) * (q * x₂; q)_(j + 1)) =
      q ^ r * (x₂⁻¹; q)_r * (q / x₁; q)_r * (x₁ * x₂) ^ (m - 1) / g3_Δ2 m x₁ x₂ := by
  have hq0 : q ≠ 0 := hq.ne_zero hm.ne'
  have hr := g3_rev hq0 hq.pow_eq_one h₁ h₂ hjr
  rw [g3_Δ2_eq hm hq] at hr
  have hP : (x₁; q)_(j + 1) * (q * x₂; q)_(j + 1) ≠ 0 := by
    intro h0; apply hΔ; rw [hr]
    linear_combination ((x₁ * x₂) ^ r * q⁻¹ ^ (r ^ 2) * (q / x₁; q)_r * (x₂⁻¹; q)_r) * h0
  -- `q^{j(j+1)} q^{−r²} = q^r`
  have he : q ^ (j * (j + 1)) * q⁻¹ ^ (r ^ 2) = q ^ r := by
    have e : j * (j + 1) + m * (2 * r + 1) = m * m + r * r + r := by
      subst hjr; ring
    have h1 : q ^ (j * (j + 1)) = q ^ (r * r + r) :=
      calc q ^ (j * (j + 1)) = q ^ (j * (j + 1)) * (q ^ m) ^ (2 * r + 1) := by
            rw [hq.pow_eq_one, one_pow, mul_one]
        _ = q ^ (m * m + r * r + r) := by rw [← pow_mul, ← pow_add, e]
        _ = q ^ (r * r + r) := by
            rw [add_assoc, pow_add, pow_mul, hq.pow_eq_one, one_pow, one_mul]
    rw [h1, sq, pow_add, inv_pow, mul_comm (q ^ (r * r)), mul_assoc, mul_inv_cancel₀
      (pow_ne_zero _ hq0), mul_one]
  have hm1 : m - 1 = j + r := by omega
  rw [div_eq_div_iff hP hΔ, hr, hm1, pow_add, ← he]
  ring

/-- **v242 Lemma P326 (b)**, the identities (1.1): for a primitive `m`-th root of unity `q₀` and
nonzero `X₀, Y` with `Δ_m(X₀Y, X₀^{−1}Y) ≠ 0`,
`S_fwd(Y) = Y^{−1} T_m(X₀Y^{−1}, X₀^{−1}Y^{−1}) / Δ_m(X₀Y^{−1}, X₀^{−1}Y^{−1})`, and for all
nonzero `X₀, Y`, `S_tail(Y) = (1 − Δ_m(X₀Y, X₀^{−1}Y))/X₀ − Y T_m(X₀Y, X₀^{−1}Y)`.

Scope: `q₀, X₀, Y` in a field `K`, `m ≥ 1`; "identically in `Y`" is read pointwise at every `Y`
where `S_fwd` is defined (`Δ_m(X₀Y, X₀^{−1}Y) ≠ 0`); the identities hold for every `X₀ ≠ 0`, the
addendum's `X₀^m = e^{±iπ/3}` is not needed. Not formalised: the derivative identity (1.2) of
part (b) (and part (a)).

[formalises: v242 Lemma P326 (b, identities (1.1))] -/
theorem lemmaP326_b_11 (hm : 0 < m) (hq : IsPrimitiveRoot q m) {X₀ Y : K} (hX : X₀ ≠ 0)
    (hY : Y ≠ 0) :
    (g3_Δ2 m (X₀ * Y) (X₀⁻¹ * Y) ≠ 0 →
      g3_Sfwd m q X₀ Y = Y⁻¹ * g3_T2 m q (X₀ * Y⁻¹) (X₀⁻¹ * Y⁻¹) /
        g3_Δ2 m (X₀ * Y⁻¹) (X₀⁻¹ * Y⁻¹)) ∧
    g3_Stail m q X₀ Y = (1 - g3_Δ2 m (X₀ * Y) (X₀⁻¹ * Y)) / X₀ -
      Y * g3_T2 m q (X₀ * Y) (X₀⁻¹ * Y) := by
  have h₁ : X₀ * Y ≠ 0 := mul_ne_zero hX hY
  have h₂ : X₀⁻¹ * Y ≠ 0 := mul_ne_zero (inv_ne_zero hX) hY
  have ex : q * Y / X₀ = q * (X₀⁻¹ * Y) := by ring
  constructor
  · intro hΔ
    have hprod : X₀ * Y * (X₀⁻¹ * Y) = Y ^ 2 := by field_simp
    have hsum : g3_Sfwd m q X₀ Y = Y * ((Y ^ 2) ^ (m - 1) *
        g3_T2 m q (X₀ * Y⁻¹) (X₀⁻¹ * Y⁻¹) / g3_Δ2 m (X₀ * Y) (X₀⁻¹ * Y)) := by
      simp only [g3_Sfwd, g3_T2, mul_sum, sum_div, ex]
      conv_rhs => rw [← sum_range_reflect]
      refine sum_congr rfl fun j hj ↦ ?_
      have hj := mem_range.1 hj
      have t := g3_fwd_term2 hm hq h₁ h₂ hΔ (j := j) (r := m - 1 - j) (by omega)
      have e1 : (X₀⁻¹ * Y)⁻¹ = X₀ * Y⁻¹ := by field_simp
      have e2 : q / (X₀ * Y) = q * (X₀⁻¹ * Y⁻¹) := by field_simp
      rw [hprod, e1, e2] at t
      rw [show Y ^ (2 * j + 1) = Y * (Y ^ 2) ^ j by ring, mul_left_comm, mul_div_assoc, t]
      ring
    rw [hsum]
    have hΔ' : g3_Δ2 m (X₀ * Y⁻¹) (X₀⁻¹ * Y⁻¹) ≠ 0 := by
      intro h; apply hΔ
      have e : g3_Δ2 m (X₀ * Y) (X₀⁻¹ * Y) =
          (Y ^ 2) ^ m * g3_Δ2 m (X₀ * Y⁻¹) (X₀⁻¹ * Y⁻¹) := by
        simp only [g3_Δ2, mul_pow, inv_pow]; field_simp; ring
      rw [e, h, mul_zero]
    have e : g3_Δ2 m (X₀ * Y) (X₀⁻¹ * Y) = (Y ^ 2) ^ m * g3_Δ2 m (X₀ * Y⁻¹) (X₀⁻¹ * Y⁻¹) := by
      simp only [g3_Δ2, mul_pow, inv_pow]; field_simp; ring
    obtain ⟨n, rfl⟩ : ∃ n, m = n + 1 := ⟨m - 1, by omega⟩
    rw [e, Nat.add_sub_cancel]
    field_simp
    ring
  · have h := g3_tele2 q (X₀ * Y) (X₀⁻¹ * Y) m
    rw [mul_comm ((q * (X₀⁻¹ * Y); q)_m), g3_Δ2_eq hm hq] at h
    rw [g3_Stail, g3_T2]
    simp only [ex]
    have e : X₀⁻¹ ^ 2 * Y = X₀⁻¹ * (X₀⁻¹ * Y) := by ring
    rw [e, mul_assoc, h]
    field_simp

end MockTheta.G3
