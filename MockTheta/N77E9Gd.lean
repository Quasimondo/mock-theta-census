module

public import MockTheta.N77E9Gc
import Mathlib.Tactic

/-!
# The constant of the mirror growth: `C′ = (π/(5m))^{1/2} φ^{−1/m} |T′_m(1; ζ)|`

For odd `m`, `5 ∣ m`, `h ≡ ±2 (mod 5)`, `ζ = e(h/m)`, `w = 1/φ`, `y = φ^{−1/m}`, at `z = 1`:

* `W₋₁ = y²ζ W₁` (Lemma P308 (b) of v234 with `W₀ = A(h/m; 1) = 0`);
* `A(h/m; z)` at `z = ζ` is `W₁`, and `A(h/m; ζ)` formed with `ζ⁻¹` is `conj W₋₁`;
* `S_m(ζ⁻¹; ζ) = 1 + w = φ` (first row of Theorem 245 (b) at `z = ζ`, where `T_m(ζ⁻¹; ζ) = 0`
  by Theorem 258 (a) of v241 and `W₁ ≠ 0`);
* Theorem 245 (d) at `z = ζ` then gives `|W₁|² = m√5 w/(y³(1 + y))` (`n77_e9_W1_sq`),

and with `√5 A′(1) = −yζ W₁ T′_m(1; ζ)` (`n77_e9_dA_one`) and `|𝔤|² = y(1 + y)/2`:
`|y (2πm²/β)^{1/2} (𝔤(y)/m²) A′(1)| = (π/(5m))^{1/2} φ^{−1/m} |T′_m(1; ζ)|` (`n77_e9_const`).
-/

@[expose] public section

open Complex Finset Filter Topology
open scoped Real ComplexConjugate

noncomputable section

namespace MockTheta.N77

open MockTheta.V231 MockTheta.Z8 MockTheta.Z2 MockTheta.T4 MockTheta.N6 MockTheta.N9

/-- `|W₁|² = m√5 w/(y³(1 + y))` at `z = 1`, `W₁ = A(h/m; ζ)`, for `5 ∣ m`, `h ≡ ±2 (mod 5)`. -/
lemma n77_e9_W1_sq {m h : ℕ} {ζ : ℂ} (hodd : Odd m) (hcop : h.Coprime m)
    (hζd : ζ = cexp (2 * π * I * (h / m))) (h5 : m % 5 = 0) (hh : h % 5 = 2 ∨ h % 5 = 3)
    {y : ℝ} (hy0 : 0 < y) (hy : y ^ m = zf_wφ) :
    ‖zf_Wc m ζ 1 y 1‖ ^ 2 = m * (√5 * zf_wφ) / (y ^ 3 * (1 + y)) := by
  have hζ := t4_prim hodd hcop hζd
  have hm := hodd.pos
  have hζ0 : ζ ≠ 0 := hζ.ne_zero hm.ne'
  have hn : ‖ζ‖ = 1 := hζ.norm'_eq_one hm.ne'
  have hyc : (y : ℂ) ^ m = zf_wφ := by exact_mod_cast hy
  have hy0' : (y : ℂ) ≠ 0 := by exact_mod_cast hy0.ne'
  have h1y : (1 : ℂ) + y ≠ 0 := by
    have : (0 : ℝ) < 1 + y := by linarith
    exact_mod_cast this.ne'
  have hw0 := zf_wφ_pos
  have h1w : (1 : ℂ) + zf_wφ ≠ 0 := by
    have : (0 : ℝ) < 1 + zf_wφ := by linarith
    exact_mod_cast this.ne'
  have hW0 : zf_Wc m ζ 1 y 0 = 0 := (zf_cor99_c1 hodd hcop hζd hy0 hy).2 ⟨h5, hh⟩
  have hW1 : zf_Wc m ζ 1 y 1 ≠ 0 := fun e1 ↦ by
    have := ((zf_cor99_c2 hodd hcop hζd hy).1 e1).2; omega
  -- `W₋₁ = y² ζ W₁`
  have hrec := zf_W_rec hζ hodd (zf_wφ_eq m) one_ne_zero hyc (-1)
  rw [show (-1 : ℤ) + 1 = 0 by norm_num, show (-1 : ℤ) + 2 = 1 by norm_num, hW0, zpow_zero,
    zpow_one, mul_zero, zero_add, one_mul] at hrec
  -- `A(ζ) = W₁` and `Ã(ζ) = conj W₋₁`
  have hV : zf_Wc m ζ ζ y 0 = zf_Wc m ζ 1 y 1 := by
    simp only [zf_Wc, zero_mul, zpow_zero, mul_one, one_mul, zpow_natCast]
    exact sum_congr rfl fun r _ ↦ by rw [t4_cc_z]; ring
  have hconj : zf_Wc m ζ⁻¹ ζ y 0 = conj (zf_Wc m ζ 1 y (-1)) := by
    simp only [zf_Wc, zero_mul, zpow_zero, mul_one, map_sum, map_mul, zf_cc_conj,
      Complex.conj_ofReal, map_one, map_zpow₀, ← Complex.inv_eq_conj hn]
    refine sum_congr rfl fun r _ ↦ ?_
    rw [t4_cc_z, neg_one_mul, zpow_neg, zpow_natCast, inv_pow, inv_inv]
    ring
  -- `S_m(ζ⁻¹; ζ) = 1 + w`
  have hwζ : (zf_wφ : ℂ) ^ 2 + zf_wφ = (ζ ^ m)⁻¹ := by
    rw [hζ.pow_eq_one]; simpa using zf_wφ_eq m
  have hT := ((n6_t258_a.{0}).2 hodd (Nat.dvd_of_mod_eq_zero h5) hcop hζd).2.2.2.1
  have H := theorem245 hζ hodd hwζ hζ0 hyc
  have hb := H.2.1.2.2.2.1
  rw [zf_V0, hT, zero_mul, add_zero, hV] at hb
  have hS : zf_S ζ ζ⁻¹ m = 1 + zf_wφ := mul_right_cancel₀ hW1 hb
  have hd := H.2.2.2.1
  rw [hV, hconj, hrec, hS] at hd
  -- solve
  have hc : conj ((y : ℂ) ^ 2 * ζ * zf_Wc m ζ 1 y 1) =
      (y : ℂ) ^ 2 * ζ⁻¹ * conj (zf_Wc m ζ 1 y 1) := by
    rw [map_mul, map_mul, map_pow, Complex.conj_ofReal, ← Complex.inv_eq_conj hn]
  rw [hc] at hd
  have hns : zf_Wc m ζ 1 y 1 * conj (zf_Wc m ζ 1 y 1) =
      ((‖zf_Wc m ζ 1 y 1‖ ^ 2 : ℝ) : ℂ) := by
    rw [Complex.mul_conj, Complex.normSq_eq_norm_sq]
  have h5' : (zf_wφ : ℂ) + (1 + zf_wφ) = √5 := by rw [zf_wφ]; push_cast; ring
  have hw2 : (zf_wφ : ℂ) * (1 + zf_wφ) = 1 := by
    have := zf_wφ_eq m
    simp only [one_pow, inv_one] at this
    linear_combination this
  rw [h5'] at hd
  have hN : zf_Wc m ζ 1 y 1 * conj (zf_Wc m ζ 1 y 1) =
      (zf_Wc m ζ 1 y 1 * ((y : ℂ) ^ 2 * ζ⁻¹ * conj (zf_Wc m ζ 1 y 1))) * (ζ / (y : ℂ) ^ 2) := by
    field_simp
  rw [hd] at hN
  have key : ((‖zf_Wc m ζ 1 y 1‖ ^ 2 : ℝ) : ℂ) =
      ((m * (√5 * zf_wφ) / (y ^ 3 * (1 + y)) : ℝ) : ℂ) := by
    rw [← hns, hN]
    push_cast
    field_simp
    linear_combination (-(m : ℂ)) * hw2
  exact_mod_cast key

/-- **The constant.** `|y (2πm²/β)^{1/2} (𝔤(y)/m²) A′(1)| = (π/(5m))^{1/2} |T′_m(1; ζ)|/φ^{1/m}`,
`β = √5/φ`, for `5 ∣ m`, `h ≡ ±2 (mod 5)` and any branch `y(z)` near `1` with `y(1) = y`. -/
theorem n77_e9_const {m h : ℕ} {ζ : ℂ} (hodd : Odd m) (hcop : h.Coprime m)
    (hζd : ζ = cexp (2 * π * I * (h / m))) (h5 : m % 5 = 0) (hh : h % 5 = 2 ∨ h % 5 = 3)
    {y : ℝ} (hy0 : 0 < y) (hy : y ^ m = zf_wφ) {Y : ℂ → ℂ} (hYd : DifferentiableAt ℂ Y 1)
    (hY1 : Y 1 = y) (hYw : ∀ᶠ z in 𝓝 1, (Y z ^ m) ^ 2 + Y z ^ m = (z ^ m)⁻¹) :
    ‖(y : ℂ) * ((√(2 * π * m ^ 2 / (√5 / t4_φ)) : ℝ) : ℂ) * (zf_g m ζ y / m ^ 2) *
        deriv (fun z ↦ zf_Wc m ζ z (Y z) 0) 1‖ =
      √(π / (5 * m)) * ‖deriv (fun x ↦ zf_T ζ x m) 1‖ / t4_φ ^ ((m : ℝ)⁻¹) := by
  have hζ := t4_prim hodd hcop hζd
  have hm := hodd.pos
  have hmr : (0 : ℝ) < m := by exact_mod_cast hm
  have hn : ‖ζ‖ = 1 := hζ.norm'_eq_one hm.ne'
  have hs5 := t4_sqrt5_ne
  have hdA : deriv (fun z ↦ zf_Wc m ζ z (Y z) 0) 1 =
      -((y : ℂ) * ζ * zf_Wc m ζ 1 y 1 * deriv (fun x ↦ zf_T ζ x m) 1) / √5 := by
    rw [eq_div_iff hs5, mul_comm]
    exact n77_e9_dA_one hodd hcop hζd h5 hh hy0 hy hYd hY1 hYw
  rw [hdA]
  set T' := deriv (fun x ↦ zf_T ζ x m) 1
  have hφ := t4_φ_pos
  have hw : zf_wφ = t4_φ⁻¹ := by exact_mod_cast t4_wφ_eq
  have hwpos := zf_wφ_pos
  have hs5r : (√5 : ℝ) ^ 2 = 5 := Real.sq_sqrt (by norm_num)
  have hs5p : (0 : ℝ) < √5 := by positivity
  have hG := zf_g_norm hζ hodd hy0 hy
  have hW := n77_e9_W1_sq hodd hcop hζd h5 hh hy0 hy
  have hyφ : t4_φ ^ ((m : ℝ)⁻¹) = y⁻¹ := by
    have : t4_φ = y⁻¹ ^ m := by rw [inv_pow, hy, hw, inv_inv]
    rw [this, Real.pow_rpow_inv_natCast (by positivity) hm.ne']
  rw [hyφ, div_inv_eq_mul]
  simp only [norm_mul, norm_div, norm_neg, Complex.norm_real, Real.norm_eq_abs, norm_pow,
    Complex.norm_natCast, hn, abs_of_pos hy0, abs_of_pos hs5p, mul_one]
  rw [abs_of_nonneg (Real.sqrt_nonneg _)]
  rw [← sq_eq_sq₀ (by positivity) (by positivity)]
  simp only [mul_pow, div_pow]
  rw [Real.sq_sqrt (show (0 : ℝ) ≤ 2 * π * m ^ 2 / (√5 / t4_φ) by positivity),
    Real.sq_sqrt (show (0 : ℝ) ≤ π / (5 * m) by positivity), hG, hW,
    div_eq_mul_inv √5 t4_φ, ← hw]
  have hw2 : zf_wφ * (1 + zf_wφ) = 1 := by
    have := zf_wφ_eq m
    simp only [one_pow, inv_one] at this
    have h' : ((zf_wφ * (1 + zf_wφ) : ℝ) : ℂ) = ((1 : ℝ) : ℂ) := by
      push_cast; linear_combination this
    exact_mod_cast h'
  field_simp
  linear_combination (-‖T'‖ ^ 2) * hs5r
end MockTheta.N77
