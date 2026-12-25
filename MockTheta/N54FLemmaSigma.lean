module

public import MockTheta.N54FProp1
import Mathlib.Tactic

/-!
# Lemma Σ of v33: the move `Σ_m = S·T^{2m}·S`

* `n54_f_Bf`: the dual frame as a function of `(1/x, a/x)`;
* `n54_f_Jt_pow`: `𝐉̃(a₂; x₂) = E^{|m|}·𝐉̃(a₁; x₁)` if `1/x₂ = 1/x₁ − 2m`, `a₂/x₂ = a₁/x₁`
  (`Im x₁ > 0`);
* `n54_f_lemmaSigma`: **Lemma Σ** of v33.
-/

@[expose] public section

open Complex
open scoped QTheory Real ComplexConjugate

noncomputable section

namespace MockTheta.N54

open MockTheta.Z9 MockTheta.N21 MockTheta.N27 MockTheta.N33

/-- The dual frame in its own variables `u = 1/x`, `v = a/x`. -/
def n54_f_Bf (u v : ℂ) : Matrix (Fin 3) (Fin 3) ℂ := n27_d_Jt (1 / u) (v / u)

lemma n54_f_Bf_eq {x : ℂ} (hx : x ≠ 0) (a : ℂ) : n54_f_Bf (1 / x) (a / x) = n27_d_Jt x a := by
  unfold n54_f_Bf
  congr 1
  · simp
  · field_simp

lemma n54_f_Bf_step {u : ℂ} (hu : u.im ≠ 0) (v : ℂ) :
    n54_f_Bf (u + 2) v = n54_f_E * n54_f_Bf u v := by
  have hu0 : u ≠ 0 := fun h ↦ hu (by simp [h])
  have hu2 : u + 2 ≠ 0 := fun h ↦ hu (by
    have := congrArg Complex.im h; simpa using this)
  unfold n54_f_Bf
  refine n54_f_Jt_E (by simp) ?_
  field_simp

lemma n54_f_E_sq : n54_f_E * n54_f_E = 1 := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [n54_f_E, Matrix.mul_apply, Fin.sum_univ_three]

lemma n54_f_Bf_nat {u : ℂ} (hu : u.im ≠ 0) (v : ℂ) (m : ℕ) :
    n54_f_Bf (u + 2 * m) v = n54_f_E ^ m * n54_f_Bf u v := by
  induction m with
  | zero => simp
  | succ k ih =>
    have hk : (u + 2 * k).im ≠ 0 := by simpa using hu
    rw [show u + 2 * ((k + 1 : ℕ) : ℂ) = u + 2 * k + 2 by push_cast; ring, n54_f_Bf_step hk, ih,
      pow_succ', mul_assoc]

lemma n54_f_Bf_int {u : ℂ} (hu : u.im ≠ 0) (v : ℂ) (m : ℤ) :
    n54_f_Bf (u - 2 * m) v = n54_f_E ^ m.natAbs * n54_f_Bf u v := by
  obtain ⟨k, rfl | rfl⟩ := Int.eq_nat_or_neg m
  · -- `m ≥ 0`: go down, `Bf u = E^k Bf (u − 2k)`
    have hk : (u - 2 * k).im ≠ 0 := by simpa using hu
    have e := n54_f_Bf_nat hk v k
    rw [sub_add_cancel] at e
    rw [Int.natAbs_natCast, Int.cast_natCast, e, ← mul_assoc, ← pow_add, ← two_mul, pow_mul,
      sq, n54_f_E_sq, one_pow, one_mul]
  · rw [Int.natAbs_neg, Int.natAbs_natCast, Int.cast_neg, Int.cast_natCast,
      show u - 2 * -(k : ℂ) = u + 2 * k by ring, n54_f_Bf_nat hu]

/-- `𝐉̃` under `T^{2m}` in the dual variable: if `1/x₂ = 1/x₁ − 2m` and `a₂/x₂ = a₁/x₁`
(`Im x₁ > 0`, `x₂ ≠ 0`), then `𝐉̃(a₂; x₂) = E^{|m|}·𝐉̃(a₁; x₁)` (`E² = 1`). -/
lemma n54_f_Jt_pow {x₁ x₂ a₁ a₂ : ℂ} (hx : 0 < x₁.im) (hx2 : x₂ ≠ 0) (m : ℤ)
    (h1 : 1 / x₂ = 1 / x₁ - 2 * m) (h2 : a₂ / x₂ = a₁ / x₁) :
    n27_d_Jt x₂ a₂ = n54_f_E ^ m.natAbs * n27_d_Jt x₁ a₁ := by
  have hx0 : x₁ ≠ 0 := fun h ↦ by rw [h] at hx; simp at hx
  have hu : (1 / x₁).im ≠ 0 := by
    rw [one_div, Complex.inv_im]
    exact div_ne_zero (neg_ne_zero.2 hx.ne') (Complex.normSq_pos.2 hx0).ne'
  rw [← n54_f_Bf_eq hx2, ← n54_f_Bf_eq hx0, h1, h2, n54_f_Bf_int hu]

/-- **Lemma Σ** of v33. Let `Σ_m = S·T^{2m}·S`, `P = (α, ξ)` and
`P′ = Σ_m·P = (α/(2mξ − 1), −ξ/(2mξ − 1))`. For `Im ξ > 0`:
`𝐉(P′) = Δ(P′)⁻¹·E^m·Δ(P)·𝐉(P)·𝐒(P)⁻¹·𝐒ᶜ(P′)`.

Scope: `E^m` is written `E^{|m|}` (the same matrix, as `E² = 1`); `m ∈ ℤ` arbitrary.
[formalises: v33 Lemma Σ] -/
theorem n54_f_lemmaSigma {ξ : ℂ} (hξ : 0 < ξ.im) (α : ℂ) (m : ℤ) :
    n27_d_Jq (-ξ / (2 * m * ξ - 1)) (α / (2 * m * ξ - 1)) =
      (n27_d_Del (-ξ / (2 * m * ξ - 1)) (α / (2 * m * ξ - 1)))⁻¹ * n54_f_E ^ m.natAbs *
        n27_d_Del ξ α * n27_d_Jq ξ α * (n33_S ξ α)⁻¹ *
          n54_f_Sc (-ξ / (2 * m * ξ - 1)) (α / (2 * m * ξ - 1)) := by
  have hξ0 : ξ ≠ 0 := fun h ↦ by rw [h] at hξ; simp at hξ
  have hd : 2 * m * ξ - 1 ≠ 0 := fun h ↦ by
    have := congrArg Complex.im h
    simp at this
    rcases this with h' | h'
    · rw [h', Int.cast_zero, mul_zero, zero_mul, zero_sub] at h
      exact one_ne_zero (neg_eq_zero.1 h)
    · exact hξ.ne' h'
  set ξ' := -ξ / (2 * m * ξ - 1) with hξ'
  set α' := α / (2 * m * ξ - 1) with hα'
  have hξ'0 : ξ' ≠ 0 := div_ne_zero (neg_ne_zero.2 hξ0) hd
  have him : 0 < ξ'.im := by
    have : ξ'.im = ξ.im / Complex.normSq (2 * m * ξ - 1) := by
      rw [hξ', Complex.div_im]; simp [Complex.normSq_apply]; ring
    rw [this]; exact div_pos hξ (Complex.normSq_pos.2 hd)
  -- the dual frames
  have hJ : n27_d_Jt ξ' (-α') = n54_f_E ^ m.natAbs * n27_d_Jt ξ α := by
    refine n54_f_Jt_pow hξ hξ'0 m ?_ ?_
    · rw [hξ']; field_simp; ring
    · rw [hξ', hα']; field_simp
  have h1 := n54_f_prop1 him α'
  have h2 := n54_f_thm20 hξ α
  rw [hJ] at h1
  have hS := n54_f_S_unit (n33_upper_slit hξ) α
  have hD : IsUnit (n27_d_Del ξ' α') := by
    rw [Matrix.isUnit_iff_isUnit_det]
    simp [n27_d_Del, Matrix.det_fin_three, n54_f_del_ne him]
  have h2' : n27_d_Jt ξ α = n27_d_Del ξ α * n27_d_Jq ξ α * (n33_S ξ α)⁻¹ := by
    rw [← h2, mul_assoc, Matrix.mul_nonsing_inv _ ((Matrix.isUnit_iff_isUnit_det _).1 hS),
      mul_one]
  rw [h2'] at h1
  rw [← Matrix.nonsing_inv_mul_cancel_left _ (n27_d_Jq ξ' α')
    ((Matrix.isUnit_iff_isUnit_det _).1 hD), ← h1]
  simp only [mul_assoc]

end MockTheta.N54
