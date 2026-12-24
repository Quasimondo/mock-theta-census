module

public import MockTheta.N73DCor
public import MockTheta.N62SHalf
import Mathlib.Tactic

/-!
# The constant of `ν_{−q}`: `ν_{−q}(a) = c_a` (v83, v84, v88)

`n73d_nu_eq` writes `ν_{−q}(a) = n39_nu x a 0` as `C(x)·c_a` with
`C(x) = Φ_b(s₀)/(b·e^{2πix/8}·P₀)`, `s₀ = ib/2`, `c_a = n27_ca x a`. Here `C(x) = 1` on the cut
plane (`n73d_nuC_one`), as v88 says: by the inversion relation `Φ_b(s₀) = K₀e^{πis₀²}/Φ_b(−s₀)`
and the residue constant `P·b·(1/Φ_b)(−ib/2) = e^{t/8}/2` of v17 Proposition 2
(`n62_s_iPhi_half`), both sides are the same exponential. So `ν_{−q}(a) = c_a`
(`n73d_nu_eq_ca`).
-/

@[expose] public section

open Complex Set
open scoped Real

noncomputable section

namespace MockTheta.N73

open MockTheta.Z9 MockTheta.N27 MockTheta.N33 MockTheta.N34 MockTheta.N39 MockTheta.N62
  QSeries.Modular

variable {x : ℂ}

/-- `Φ_b(ib/2) = b·e^{2πix/8}·P₀` on the cut plane. -/
theorem n73d_nuC_one (hx : x ∈ slitPlane) :
    n39_Phi x (n34_l_s x 0 0) / (z9_b x * cexp (2 * π * I * x / 8) * n27_P0 x) = 1 := by
  have hb := n33_b_ne hx
  have hb2 := n33_b_sq hx
  have hx0 : x ≠ 0 := slitPlane_ne_zero hx
  have hs : ((√2 : ℝ) : ℂ) ≠ 0 := by
    exact_mod_cast (Real.sqrt_pos.2 (by norm_num : (0 : ℝ) < 2)).ne'
  have hs2 : ((√2 : ℝ) : ℂ) * ((√2 : ℝ) : ℂ) = 2 := by
    rw [← ofReal_mul, Real.mul_self_sqrt (by norm_num)]; norm_num
  have hP0 : n27_P0 x ≠ 0 := by
    unfold n27_P0 n27_Qp n27_Pp
    rw [n73e_n27_b hx]
    exact mul_ne_zero (mul_ne_zero (div_ne_zero (inv_ne_zero hs) hb) (Complex.exp_ne_zero _))
      (Complex.exp_ne_zero _)
  have hP : n33_P x ≠ 0 := by
    unfold n33_P
    exact div_ne_zero (mul_ne_zero (Complex.exp_ne_zero _) (Complex.exp_ne_zero _))
      (mul_ne_zero hs hb)
  rw [div_eq_one_iff_eq (mul_ne_zero (mul_ne_zero hb (Complex.exp_ne_zero _)) hP0)]
  have h := n62_s_iPhi_half hx
  have es : n34_l_s x 0 0 = I * z9_b x / 2 := by
    unfold n34_l_s; push_cast; ring
  apply mul_left_cancel₀ (mul_ne_zero hP hb)
  rw [n39_Phi, es, show n33_P x * z9_b x * (n39_K0 x * cexp (π * I * (I * z9_b x / 2) ^ 2) *
      n34_e_iPhi x (-(I * z9_b x / 2))) = n39_K0 x * cexp (π * I * (I * z9_b x / 2) ^ 2) *
      (n33_P x * z9_b x * n34_e_iPhi x (-(I * z9_b x / 2))) by ring, h]
  have e1 : (I * z9_b x / 2) ^ 2 = -(x / 4) := by
    rw [mul_div_assoc, mul_pow, I_sq, div_pow, hb2]; ring
  rw [e1]
  unfold n39_K0 n33_P n27_P0 n27_Qp n27_Pp n62_s_t qOf
  rw [n73e_n27_b hx]
  have key : n33_P x * z9_b x * (z9_b x * cexp (2 * π * I * x / 8) * n27_P0 x) =
      cexp (2 * π * I * (-x / 6)) * cexp (2 * π * I * (1 / (48 * x))) *
        cexp (2 * π * I * x / 8) * cexp (-(2 * π * I * (1 / 6) * x)) *
        cexp (π * I * (1 / 24) / x) / 2 := by
    unfold n33_P n27_P0 n27_Qp n27_Pp qOf
    rw [n73e_n27_b hx, ← hs2]
    field_simp
  unfold n33_P n27_P0 n27_Qp n27_Pp qOf at key
  rw [n73e_n27_b hx] at key
  rw [key, ← Complex.exp_add, ← Complex.exp_add, ← Complex.exp_add, ← Complex.exp_add,
    ← Complex.exp_add, mul_div_assoc', ← Complex.exp_add]
  congr 2
  field_simp
  ring

/-- **`ν_{−q}(a) = c_a`**: the factor between them is `1` (v88). -/
theorem n73d_nu_eq_ca (hx : x ∈ slitPlane) (a : ℂ) : n39_nu x a 0 = n27_ca x a := by
  rw [n73d_nu_eq hx, n73d_nuC_one hx, one_mul]

end MockTheta.N73
