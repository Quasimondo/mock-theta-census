module

public import MockTheta.N69EThm201
public import MockTheta.N44C83
import Mathlib.Tactic

/-!
# v224 Corollary 90: the second term of `c(n)`, `−2p(n)` and `−V₃(n)`

Theorem 201 of v192 with `J = 2` (`N60.n60_theorem201`, proved in Lean) gives
`c(n) = (−1)ⁿ√π·Re[(1 + i)(2/√3)^{1/2}(b₀𝔅^{½}_0 + b₁𝔅^{½}_1)(A₁, n)] + O(n^{−3/2}e^{√(Vn)})`.
Here:

* `b₁ = β₁ = −(17√3/216)i` (`n75_b2_bP1`): `b_j = β_j = 2^j a_j(½, ¼; e^{−2πi/3})` by Theorem 226 /
  Corollary 75 of v213 (`V213.corollary75`), and `a₁` of the recipe (S) is computed from its six
  terms (`n75_b2_aS_one_eval`): with `y = e^{−2πi/3}`, `D = ½ + y` (`D² = −3/4`), `a₁ = (17/216)D`;
* `𝔅^{½}_1(A, n) = n^{−3/2}(w sinh 2w − ½cosh 2w)/√π`, `w = (An)^{1/2}` (`n75_b2_B1`, from the
  recursion of the Bessel series, `N65.n65d_S_rec`);
* with `z = 2w = (1 + i)√(Vn)` and `β₁w/n = κ(1 − i)/√n`, `κ = 17√(3V)/432`, the sum is
  `(1 + i)s/√n·[e^{z}/2·(1 + κ(1 − i)/√n) + e^{−z}/2·(1 − κ(1 − i)/√n) − β₁cosh z/(2n)]`; the real
  part of the first term is the main term, the rest is `O(n^{−3/2}e^{√(Vn)})`.

For `−2p(n) = 2V₄(n)` and `−V₃(n)`, (L1), `T = v₁(−q) + 2P` and the bound
`V₁(n) = O(e^{(√V/2)√n})` of Folsom, Males, Rolen and Storzer (literature) enter as hypotheses.
-/

@[expose] public section

open Complex PowerSeries MockTheta.V213 MockTheta.V190
open scoped Real

noncomputable section

namespace MockTheta.N75

open MockTheta.V210 MockTheta.N60 MockTheta.N65

/-! ### `b₁ = −(17√3/216)i` -/

lemma n75_b2_lapIdx_one :
    lapIdx 1 = {(0, 0, 1), (1, 0, 0), (0, 1, 2), (1, 1, 1), (0, 2, 3), (1, 2, 2)} := by decide

lemma n75_b2_chi_lo (y : ℂ) (m : ℕ) (hm : m < 3) : coeff m (chiS y) = 0 := by
  simp [chiS, hm]

lemma n75_b2_chi_mul_lo (y : ℂ) (f : ℂ⟦X⟧) (m : ℕ) (hm : m < 3) : coeff m (chiS y * f) = 0 := by
  rw [coeff_mul]
  refine Finset.sum_eq_zero fun x hx ↦ ?_
  have := Finset.HasAntidiagonal.mem_antidiagonal.1 hx
  rw [n75_b2_chi_lo y x.1 (by omega), zero_mul]

lemma n75_b2_chi2_lo (y : ℂ) (f : ℂ⟦X⟧) (m : ℕ) (hm : m < 6) :
    coeff m (chiS y ^ 2 * f) = 0 := by
  rw [pow_two, mul_assoc, coeff_mul]
  refine Finset.sum_eq_zero fun x hx ↦ ?_
  have := Finset.HasAntidiagonal.mem_antidiagonal.1 hx
  rcases lt_or_ge x.1 3 with h | h
  · rw [n75_b2_chi_lo y x.1 h, zero_mul]
  · rw [n75_b2_chi_mul_lo y f x.2 (by omega), mul_zero]

/-- The four nonzero terms of `a₁(A, B; y)` in the recipe (S). -/
lemma n75_b2_aS_one (A B y : ℂ) : V213.aS A B y 1 =
    coeff 2 (ampS B y 0) / (A + y) + coeff 0 (ampS B y 1) +
      coeff 4 (chiS y * ampS B y 0) * 3 / (A + y) ^ 2 +
      coeff 6 (chiS y ^ 2 * ampS B y 0) / 2 * 15 / (A + y) ^ 3 := by
  rw [V213.aS, fgauss, n75_b2_lapIdx_one]
  simp [Finset.sum_insert, n75_b2_chi_mul_lo, n75_b2_chi2_lo]
  ring

lemma n75_b2_amp0_0 (B y : ℂ) : coeff 0 (ampS B y 0) = 1 := by
  simp [ampS, eRecA_zero, expS, eRec_zero]

lemma n75_b2_amp0_1 (B y : ℂ) : coeff 1 (ampS B y 0) = B + y / 2 := by
  simp [ampS, eRecA_zero, expS, a0S, eRec_succ, eRec_zero, pN_zero]

lemma n75_b2_amp0_2 (B y : ℂ) :
    coeff 2 (ampS B y 0) = (y + y ^ 2) / 4 + (B + y / 2) ^ 2 / 2 := by
  simp [ampS, eRecA_zero, expS, a0S, eRec_succ, eRec_zero, pN_zero, pN_one,
    Finset.sum_range_succ]
  ring

lemma n75_b2_amp1_0 (B y : ℂ) : coeff 0 (ampS B y 1) = -1 / 24 - y / 12 := by
  simp [ampS, eRecA_succ, eRecA_zero, expS, qS, PS, eRec_zero, pN_zero, bc_one]; ring

lemma n75_b2_chi_3 (y : ℂ) : coeff 3 (chiS y) = -(y + y ^ 2) / 6 := by
  simp [chiS, pN_one, Nat.factorial]

lemma n75_b2_chi_4 (y : ℂ) : coeff 4 (chiS y) = -(y + 3 * y ^ 2 + 2 * y ^ 3) / 24 := by
  simp [chiS, pN, Finset.sum_range_succ, dN, DN, Nat.factorial]; ring

lemma n75_b2_chi_mul_3 (y : ℂ) (f : ℂ⟦X⟧) :
    coeff 3 (chiS y * f) = coeff 3 (chiS y) * coeff 0 f := by
  rw [coeff_mul]
  simp [Finset.Nat.sum_antidiagonal_succ, n75_b2_chi_lo]

lemma n75_b2_chi_mul_4 (y : ℂ) (f : ℂ⟦X⟧) :
    coeff 4 (chiS y * f) = coeff 3 (chiS y) * coeff 1 f + coeff 4 (chiS y) * coeff 0 f := by
  rw [coeff_mul]
  simp [Finset.Nat.sum_antidiagonal_succ, n75_b2_chi_lo]

lemma n75_b2_chi2_6 (y : ℂ) (f : ℂ⟦X⟧) :
    coeff 6 (chiS y ^ 2 * f) = coeff 3 (chiS y) ^ 2 * coeff 0 f := by
  rw [pow_two, mul_assoc, coeff_mul]
  simp [Finset.Nat.sum_antidiagonal_succ, n75_b2_chi_lo, n75_b2_chi_mul_lo, n75_b2_chi_mul_3]
  ring

/-- `a₁(A, B; y)` of the recipe (S) in closed form. -/
lemma n75_b2_aS_one_eval (A B y : ℂ) : V213.aS A B y 1 =
    ((y + y ^ 2) / 4 + (B + y / 2) ^ 2 / 2) / (A + y) + (-1 / 24 - y / 12) +
      (-(y + y ^ 2) / 6 * (B + y / 2) + -(y + 3 * y ^ 2 + 2 * y ^ 3) / 24) * 3 / (A + y) ^ 2 +
      (-(y + y ^ 2) / 6) ^ 2 / 2 * 15 / (A + y) ^ 3 := by
  rw [n75_b2_aS_one, n75_b2_chi_mul_4, n75_b2_chi2_6, n75_b2_amp0_0, n75_b2_amp0_1,
    n75_b2_amp0_2, n75_b2_amp1_0, n75_b2_chi_3, n75_b2_chi_4]
  ring

/-- At a root of `y² + y + 1`: `a₁(½, ¼; y) = (17/216)(½ + y)`. -/
lemma n75_b2_aS_one_root {y : ℂ} (hy : y ^ 2 + y + 1 = 0) (hD : 1 / 2 + y ≠ 0) :
    V213.aS (1 / 2) (1 / 4) y 1 = 17 / 216 * (1 / 2 + y) := by
  rw [n75_b2_aS_one_eval]
  obtain ⟨D, rfl⟩ : ∃ D, y = D - 1 / 2 := ⟨y + 1 / 2, by ring⟩
  have e : (1 : ℂ) / 2 + (D - 1 / 2) = D := by ring
  rw [e] at hD ⊢
  have hD2 : D ^ 2 = -3 / 4 := by linear_combination hy
  field_simp
  linear_combination (19906560 - 90243072 * D ^ 2) * hD2

lemma n75_b2_y_eq : cexp (-(2 * π / 3 * I)) = -1 / 2 - ((√3 / 2 : ℝ) : ℂ) * I := by
  rw [show -(2 * (π : ℂ) / 3 * I) = ((-(2 * π / 3) : ℝ) : ℂ) * I by push_cast; ring,
    Complex.exp_mul_I, ← ofReal_cos, ← ofReal_sin, Real.cos_neg, Real.sin_neg]
  have h1 : Real.cos (2 * π / 3) = -1 / 2 := by
    rw [show 2 * π / 3 = π - π / 3 by ring, Real.cos_pi_sub, Real.cos_pi_div_three]
    norm_num
  have h2 : Real.sin (2 * π / 3) = √3 / 2 := by
    rw [show 2 * π / 3 = π - π / 3 by ring, Real.sin_pi_sub, Real.sin_pi_div_three]
  rw [h1, h2]; push_cast; ring

/-- `b₁ = β₁ = −(17√3/216)i` (v45; through Theorem 226 of v213). -/
theorem n75_b2_bP1 : bP 1 = -(((17 * √3 / 216 : ℝ) : ℂ) * I) := by
  have h3 : ((√3 : ℝ) : ℂ) ^ 2 = 3 := by
    rw [← ofReal_pow, Real.sq_sqrt (by norm_num)]; push_cast; ring
  have hy : (-1 / 2 - ((√3 / 2 : ℝ) : ℂ) * I) ^ 2 + (-1 / 2 - ((√3 / 2 : ℝ) : ℂ) * I) + 1 = 0 := by
    push_cast; ring_nf; rw [I_sq, h3]; ring
  have hD : (1 / 2 + (-1 / 2 - ((√3 / 2 : ℝ) : ℂ) * I)) = -(((√3 / 2 : ℝ) : ℂ) * I) := by ring
  have hD0 : (1 / 2 + (-1 / 2 - ((√3 / 2 : ℝ) : ℂ) * I)) ≠ 0 := by
    rw [hD, neg_ne_zero]
    exact mul_ne_zero (by exact_mod_cast (by positivity : (0 : ℝ) < √3 / 2).ne') I_ne_zero
  rw [(corollary75 1).2, n75_b2_y_eq, n75_b2_aS_one_root hy hD0, hD]
  push_cast; ring

/-! ### `𝔅^{½}_1` in closed form -/

lemma n75_b2_npow32 {n : ℝ} (hn : 0 < n) :
    (n : ℂ) ^ (-((1 : ℕ) + 1 / 2 : ℂ)) = (((n * √n)⁻¹ : ℝ) : ℂ) := by
  rw [show (-((1 : ℕ) + 1 / 2 : ℂ)) = ((-(3 / 2) : ℝ) : ℂ) by push_cast; ring,
    ← Complex.ofReal_cpow hn.le, Real.rpow_neg hn.le,
    show (3 / 2 : ℝ) = 1 + 1 / 2 by norm_num, Real.rpow_add hn, Real.rpow_one,
    ← Real.sqrt_eq_rpow]

/-- `𝔅^{½}_1(A, n) = n^{−3/2}(w sinh 2w − ½cosh 2w)/√π`, `w = (An)^{1/2}`. -/
theorem n75_b2_B1 (A : ℂ) {n : ℝ} (hn : 0 < n) : n60d_B A n 1 =
    (((n * √n)⁻¹ : ℝ) : ℂ) * ((A * n) ^ (1 / 2 : ℂ) * Complex.sinh (2 * (A * n) ^ (1 / 2 : ℂ)) -
      Complex.cosh (2 * (A * n) ^ (1 / 2 : ℂ)) / 2) / ((√π : ℝ) : ℂ) := by
  rw [n65d_B_eq_S A hn 1, n75_b2_npow32 hn]
  have hμ : ∀ m : ℕ, (m : ℂ) + (-(1 / 2) : ℂ) ≠ 0 := fun m ↦ by
    have := n65d_half_ne m (-1); push_cast at this; convert this using 1; ring
  have hrec := n65d_S_rec (A * n) (-(1 / 2)) hμ
  rw [show (-(((1 : ℕ) : ℂ) + 1 / 2)) = -(1 / 2) - 1 by push_cast; ring, hrec,
    show (-(1 / 2) + 1 : ℂ) = 1 / 2 by ring]
  set w := (A * n) ^ (1 / 2 : ℂ)
  have hw : A * n = w ^ 2 := (n60d_cpow_half_sq _).symm
  have hc := n65d_S_cosh w
  have hs := n65d_S_sinh w
  rw [hw, hc, show w ^ 2 * n65d_besselS (w ^ 2) (1 / 2) = w * (w * n65d_besselS (w ^ 2) (1 / 2)) by
    ring, hs]
  ring

/-! ### The asymptotics -/

/-- `κ = 17√(3V)/432`. -/
def n75_b2_kappa : ℝ := 17 * √(3 * Vcl) / 432

/-- The bracket `(1 + κ/√n)cos(√(Vn) + π/4) + (κ/√n)sin(√(Vn) + π/4)` of Corollary 90. -/
def n75_b2_br (n : ℕ) : ℝ :=
  (1 + n75_b2_kappa / √(n : ℝ)) * Real.cos (√(Vcl * n) + π / 4) +
    n75_b2_kappa / √(n : ℝ) * Real.sin (√(Vcl * n) + π / 4)

/-- `L(n) = 3^{−1/4}n^{−1/2}e^{√(Vn)}`. -/
def n75_b2_L (n : ℕ) : ℝ := (3 : ℝ) ^ (-(1 / 4 : ℝ)) / √(n : ℝ) * Real.exp (√(Vcl * n))

lemma n75_b2_kappa_eq : n75_b2_kappa = 17 * √3 / 216 / 2 * √Vcl := by
  rw [n75_b2_kappa, Real.sqrt_mul (by norm_num)]; ring

lemma n75_b2_kappa_pos : 0 < n75_b2_kappa := by
  have : 0 < Vcl := lt_of_lt_of_le one_pos Vcl_ge
  rw [n75_b2_kappa]; positivity

/-- The two terms `j = 0, 1` of Theorem 201, split into the main part and the rest. -/
lemma n75_b2_split {n : ℝ} (hn : 0 < n) :
    ((√π : ℝ) : ℂ) * ((1 + I) * (n60d_s : ℂ) * ∑ j ∈ Finset.range 2, bP j * n60d_B AV n j) =
      (1 + I) * (n60d_s : ℂ) / ((√n : ℝ) : ℂ) *
        (cexp ((√(Vcl * n) : ℂ) + (√(Vcl * n) : ℂ) * I) / 2 *
          (1 + (n75_b2_kappa : ℂ) * (1 - I) / ((√n : ℝ) : ℂ))) +
      (1 + I) * (n60d_s : ℂ) / ((√n : ℝ) : ℂ) *
        (cexp (-((√(Vcl * n) : ℂ) + (√(Vcl * n) : ℂ) * I)) / 2 *
          (1 - (n75_b2_kappa : ℂ) * (1 - I) / ((√n : ℝ) : ℂ)) -
          bP 1 * Complex.cosh ((√(Vcl * n) : ℂ) + (√(Vcl * n) : ℂ) * I) / (2 * n)) := by
  have hV : 0 < Vcl := lt_of_lt_of_le one_pos Vcl_ge
  have hz := n60d_two_sqrt_AVn hn
  have hw : (AV * n) ^ (1 / 2 : ℂ) =
      ((√(Vcl * n) : ℂ) + (√(Vcl * n) : ℂ) * I) / 2 := by rw [← hz]; ring
  rw [Finset.sum_range_succ, Finset.sum_range_one, bP_zero, n60d_p199_c0 AV hn, n75_b2_B1 AV hn,
    hz, hw]
  have hsn : 0 < √n := Real.sqrt_pos.2 hn
  have hsπ : 0 < √π := Real.sqrt_pos.2 Real.pi_pos
  have hπn : √(π * n) = √π * √n := Real.sqrt_mul Real.pi_pos.le n
  have hnn : ((n : ℝ) : ℂ) = ((√n : ℝ) : ℂ) * ((√n : ℝ) : ℂ) := by
    rw [← ofReal_mul, Real.mul_self_sqrt hn.le]
  have hsn0 : ((√n : ℝ) : ℂ) ≠ 0 := by exact_mod_cast hsn.ne'
  have hsπ0 : ((√π : ℝ) : ℂ) ≠ 0 := by exact_mod_cast hsπ.ne'
  generalize hE1 : cexp ((√(Vcl * n) : ℂ) + (√(Vcl * n) : ℂ) * I) = E1
  generalize hE2 : cexp (-((√(Vcl * n) : ℂ) + (√(Vcl * n) : ℂ) * I)) = E2
  simp only [Complex.cosh, Complex.sinh, hE1, hE2]
  rw [hπn, n75_b2_bP1, n75_b2_kappa_eq, Real.sqrt_mul hV.le]
  push_cast
  rw [hnn]
  field_simp
  have hI3 : I ^ 3 = -I := by rw [pow_succ, I_sq]; ring
  ring_nf
  simp only [I_sq, hI3]
  ring

/-- The real part of the main part is `L(n)·bracket(n)`. -/
lemma n75_b2_main_re {n : ℕ} (hn : 1 ≤ n) :
    ((1 + I) * (n60d_s : ℂ) / ((√(n : ℝ) : ℝ) : ℂ) *
        (cexp ((√(Vcl * n) : ℂ) + (√(Vcl * n) : ℂ) * I) / 2 *
          (1 + (n75_b2_kappa : ℂ) * (1 - I) / ((√(n : ℝ) : ℝ) : ℂ)))).re =
      n75_b2_L n * n75_b2_br n := by
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  have hsn : 0 < √(n : ℝ) := Real.sqrt_pos.2 hn0
  set X := √(Vcl * n)
  set a : ℝ := (3 : ℝ) ^ (-(1 / 4 : ℝ))
  have hs2 : n60d_s = a * √2 := by
    rw [show a = n60d_s / √2 from n60d_s_div_sqrt_two.symm]; field_simp
  have h22 : √2 * √2 = 2 := Real.mul_self_sqrt (by norm_num)
  have hE : cexp ((X : ℂ) + (X : ℂ) * I) =
      ((Real.exp X : ℝ) : ℂ) * ((Real.cos X : ℝ) + (Real.sin X : ℝ) * I) := by
    rw [Complex.exp_add, ← Complex.ofReal_exp, Complex.exp_mul_I, ← ofReal_cos, ← ofReal_sin]
  rw [hE, show (1 + I) * (n60d_s : ℂ) / ((√(n : ℝ) : ℝ) : ℂ) *
      (((Real.exp X : ℝ) : ℂ) * ((Real.cos X : ℝ) + (Real.sin X : ℝ) * I) / 2 *
        (1 + (n75_b2_kappa : ℂ) * (1 - I) / ((√(n : ℝ) : ℝ) : ℂ))) =
      ((n60d_s * Real.exp X / (2 * √(n : ℝ)) : ℝ) : ℂ) * ((1 + I) *
        ((Real.cos X : ℝ) + (Real.sin X : ℝ) * I) *
        (1 + ((n75_b2_kappa / √(n : ℝ) : ℝ) : ℂ) * (1 - I))) by push_cast; ring,
    Complex.re_ofReal_mul]
  simp only [Complex.mul_re, Complex.mul_im, Complex.add_re, Complex.add_im, Complex.sub_re,
    Complex.sub_im, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im,
    Complex.one_re, Complex.one_im]
  rw [n75_b2_L, n75_b2_br, Real.cos_add, Real.sin_add, Real.cos_pi_div_four,
    Real.sin_pi_div_four, hs2]
  field_simp
  simp only [a, X]
  ring_nf

/-- `e^{−X} ≤ e^{X}/n` for `X = √(Vn)`, `n ≥ 1`. -/
lemma n75_b2_exp_neg_le {n : ℕ} (hn : 1 ≤ n) :
    Real.exp (-√(Vcl * n)) ≤ Real.exp (√(Vcl * n)) / n := by
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  set X := √(Vcl * n)
  have hX2 : X ^ 2 = Vcl * n := Real.sq_sqrt (by have := Vcl_ge; positivity)
  have hXn : (n : ℝ) ≤ X ^ 2 := by rw [hX2]; nlinarith [Vcl_ge]
  have hX0 : 0 ≤ X := Real.sqrt_nonneg _
  have h2 := n60d_pow_le_exp 2 (by positivity : (0 : ℝ) ≤ 2 * X)
  simp only [Nat.factorial, Nat.cast_ofNat] at h2
  have he : Real.exp (2 * X) = Real.exp X * Real.exp X := by rw [← Real.exp_add]; ring_nf
  have he2 : Real.exp (-X) * Real.exp X = 1 := by rw [← Real.exp_add]; simp
  rw [le_div_iff₀ hn0]
  have hEX := Real.exp_pos X
  have hEm := Real.exp_pos (-X)
  have : (n : ℝ) ≤ Real.exp X * Real.exp X := by norm_num at h2; nlinarith
  calc Real.exp (-X) * n ≤ Real.exp (-X) * (Real.exp X * Real.exp X) := by gcongr
    _ = Real.exp X := by rw [← mul_assoc, he2, one_mul]

/-- The rest is `O(n^{−3/2}e^{√(Vn)})`. -/
lemma n75_b2_rest_le {n : ℕ} (hn : 1 ≤ n) :
    ‖(1 + I) * (n60d_s : ℂ) / ((√(n : ℝ) : ℝ) : ℂ) *
        (cexp (-((√(Vcl * n) : ℂ) + (√(Vcl * n) : ℂ) * I)) / 2 *
          (1 - (n75_b2_kappa : ℂ) * (1 - I) / ((√(n : ℝ) : ℝ) : ℂ)) -
          bP 1 * Complex.cosh ((√(Vcl * n) : ℂ) + (√(Vcl * n) : ℂ) * I) / (2 * (n : ℝ)))‖ ≤
      n60d_s * (1 + 2 * n75_b2_kappa + 17 * √3 / 216) *
        (((n : ℝ) * √(n : ℝ))⁻¹ * Real.exp (√(Vcl * n))) := by
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  have hsn : 0 < √(n : ℝ) := Real.sqrt_pos.2 hn0
  have hsn1 : 1 ≤ √(n : ℝ) := Real.one_le_sqrt.2 (by exact_mod_cast hn)
  have hs := n60d_s_pos
  have hκ := n75_b2_kappa_pos
  set X := √(Vcl * n)
  set z : ℂ := (X : ℂ) + (X : ℂ) * I
  have hzre : z.re = X := by simp [z]
  have hEz : ‖cexp z‖ = Real.exp X := by rw [Complex.norm_exp, hzre]
  have hEmz : ‖cexp (-z)‖ = Real.exp (-X) := by rw [Complex.norm_exp, neg_re, hzre]
  have hEle := n75_b2_exp_neg_le hn
  have hEX := Real.exp_pos X
  have hX0 : 0 ≤ X := Real.sqrt_nonneg _
  have hXle : Real.exp (-X) ≤ Real.exp X := Real.exp_le_exp.2 (by linarith)
  have h1I : ‖(1 + I : ℂ)‖ ≤ 2 := (norm_add_le _ _).trans (by simp; norm_num)
  have h1mI : ‖(1 - I : ℂ)‖ ≤ 2 := (norm_sub_le _ _).trans (by simp; norm_num)
  have hcosh : ‖Complex.cosh z‖ ≤ Real.exp X := by
    rw [Complex.cosh, norm_div]
    have := norm_add_le (cexp z) (cexp (-z))
    rw [hEz, hEmz] at this
    simp only [RCLike.norm_ofNat]
    linarith
  have hb : ‖bP 1‖ = 17 * √3 / 216 := by
    rw [n75_b2_bP1, norm_neg, norm_mul, norm_I, mul_one, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos (by positivity)]
  have hk : ‖1 - (n75_b2_kappa : ℂ) * (1 - I) / ((√(n : ℝ) : ℝ) : ℂ)‖ ≤ 1 + 2 * n75_b2_kappa := by
    refine (norm_sub_le _ _).trans ?_
    rw [norm_one, norm_div, norm_mul, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs,
      Real.norm_eq_abs, abs_of_pos hκ, abs_of_pos hsn]
    have : n75_b2_kappa * ‖1 - I‖ / √(n : ℝ) ≤ 2 * n75_b2_kappa := by
      rw [div_le_iff₀ hsn]; nlinarith [norm_nonneg (1 - I : ℂ)]
    linarith
  have hA : ‖(1 + I) * (n60d_s : ℂ) / ((√(n : ℝ) : ℝ) : ℂ)‖ ≤ 2 * n60d_s / √(n : ℝ) := by
    rw [norm_div, norm_mul, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs,
      Real.norm_eq_abs, abs_of_pos hs, abs_of_pos hsn]
    gcongr
  have hin : ‖cexp (-z) / 2 * (1 - (n75_b2_kappa : ℂ) * (1 - I) / ((√(n : ℝ) : ℝ) : ℂ)) -
      bP 1 * Complex.cosh z / (2 * (n : ℝ))‖ ≤
      Real.exp X / (2 * n) * (1 + 2 * n75_b2_kappa + 17 * √3 / 216) := by
    refine (norm_sub_le _ _).trans ?_
    rw [norm_mul, norm_div, norm_div, norm_mul, hEmz, hb]
    simp only [RCLike.norm_ofNat]
    rw [show ‖(2 : ℂ) * (n : ℝ)‖ = 2 * n by
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hn0]; simp]
    have h1 : Real.exp (-X) / 2 * ‖1 - (n75_b2_kappa : ℂ) * (1 - I) / ((√(n : ℝ) : ℝ) : ℂ)‖ ≤
        Real.exp X / (2 * n) * (1 + 2 * n75_b2_kappa) := by
      calc _ ≤ Real.exp X / n / 2 * (1 + 2 * n75_b2_kappa) := by gcongr
        _ = _ := by ring
    have h2 : 17 * √3 / 216 * ‖Complex.cosh z‖ / (2 * n) ≤
        Real.exp X / (2 * n) * (17 * √3 / 216) := by
      rw [div_le_iff₀ (by positivity)]
      have : Real.exp X / (2 * n) * (17 * √3 / 216) * (2 * n) = 17 * √3 / 216 * Real.exp X := by
        field_simp
      rw [this]; gcongr
    linarith
  rw [norm_mul]
  calc _ ≤ 2 * n60d_s / √(n : ℝ) *
        (Real.exp X / (2 * n) * (1 + 2 * n75_b2_kappa + 17 * √3 / 216)) := by gcongr
    _ = _ := by field_simp

lemma n75_b2_rpow32 {n : ℝ} (hn : 0 < n) :
    n ^ (-(((2 : ℕ) : ℝ) + 1) / 2) = (n * √n)⁻¹ := by
  rw [show (-(((2 : ℕ) : ℝ) + 1) / 2) = -(1 + 1 / 2) by push_cast; ring, Real.rpow_neg hn.le,
    Real.rpow_add hn, Real.rpow_one, ← Real.sqrt_eq_rpow]

/-- **Corollary 90** for `c(n)`: `c(n) = (−1)ⁿ3^{−1/4}n^{−1/2}e^{√(Vn)}·
[(1 + κ/√n)cos(√(Vn) + π/4) + (κ/√n)sin(√(Vn) + π/4) + O(1/n)]`.

Scope: `c(n)` is `N55.n55_c`; no hypotheses; the clauses for `p` and `V₃` are in `n75_b2_C90`.
[formalises: v224 Corollary 90 (the formula for c of n)] -/
theorem n75_b2_C90c : ∃ C : ℝ, ∃ N : ℕ, ∀ n : ℕ, N ≤ n → ∃ ε : ℝ, |ε| ≤ C / n ∧
    N55.n55_c n = (-1) ^ n * n75_b2_L n * (n75_b2_br n + ε) := by
  obtain ⟨C, N, h⟩ := n60_theorem201.1 2
  set a : ℝ := (3 : ℝ) ^ (-(1 / 4 : ℝ))
  have ha : 0 < a := by positivity
  set K : ℝ := |C| + n60d_s * (1 + 2 * n75_b2_kappa + 17 * √3 / 216)
  refine ⟨K / a, ⌈max N 1⌉₊, fun n hn ↦ ?_⟩
  have hnr : max N 1 ≤ (n : ℝ) := (Nat.le_ceil _).trans (by exact_mod_cast hn)
  have hn1' : (1 : ℝ) ≤ n := (le_max_right _ _).trans hnr
  have hn1 : 1 ≤ n := by exact_mod_cast hn1'
  have hn0 : (0 : ℝ) < n := by linarith
  have hsn : 0 < √(n : ℝ) := Real.sqrt_pos.2 hn0
  set X := √(Vcl * n)
  have hEX := Real.exp_pos X
  have hL : n75_b2_L n = a / √(n : ℝ) * Real.exp X := rfl
  have hLpos : 0 < n75_b2_L n := by rw [hL]; positivity
  have h201 := h n ((le_max_left _ _).trans hnr)
  rw [n75_b2_rpow32 hn0] at h201
  have hsp := n75_b2_split hn0
  set T : ℂ := (1 + I) * (n60d_s : ℂ) * ∑ j ∈ Finset.range 2, bP j * n60d_B AV n j
  set E : ℂ := (1 + I) * (n60d_s : ℂ) / ((√(n : ℝ) : ℝ) : ℂ) *
    (cexp (-((X : ℂ) + (X : ℂ) * I)) / 2 *
        (1 - (n75_b2_kappa : ℂ) * (1 - I) / ((√(n : ℝ) : ℝ) : ℂ)) -
      bP 1 * Complex.cosh ((X : ℂ) + (X : ℂ) * I) / (2 * (n : ℝ)))
  have hre : √π * T.re = n75_b2_L n * n75_b2_br n + E.re := by
    rw [← n75_b2_main_re hn1, ← Complex.add_re, ← hsp, Complex.re_ofReal_mul]
  have hEle : |E.re| ≤ n60d_s * (1 + 2 * n75_b2_kappa + 17 * √3 / 216) *
      (((n : ℝ) * √(n : ℝ))⁻¹ * Real.exp X) :=
    (Complex.abs_re_le_norm E).trans (n75_b2_rest_le hn1)
  set D : ℝ := (-1) ^ n * N55.n55_c n - n75_b2_L n * n75_b2_br n
  have hpm : ((-1 : ℝ) ^ n) * (-1) ^ n = 1 := by rw [← mul_pow]; norm_num
  have hD : D = (-1) ^ n * (N55.n55_c n - (-1) ^ n * √π * T.re) + E.re := by
    simp only [D]
    rw [show (-1 : ℝ) ^ n * (N55.n55_c n - (-1) ^ n * √π * T.re) =
      (-1) ^ n * N55.n55_c n - ((-1) ^ n * (-1) ^ n) * (√π * T.re) by ring, hpm, hre]
    ring
  have hDle : |D| ≤ K * (((n : ℝ) * √(n : ℝ))⁻¹ * Real.exp X) := by
    rw [hD]
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul]
    have h1 : |N55.n55_c n - (-1) ^ n * √π * T.re| ≤
        |C| * (((n : ℝ) * √(n : ℝ))⁻¹ * Real.exp X) := by
      refine h201.trans ?_
      rw [← mul_assoc]; gcongr; exact le_abs_self C
    simp only [K]; linarith
  refine ⟨D / n75_b2_L n, ?_, ?_⟩
  · rw [abs_div, abs_of_pos hLpos, div_le_iff₀ hLpos]
    calc |D| ≤ K * (((n : ℝ) * √(n : ℝ))⁻¹ * Real.exp X) := hDle
      _ = K / a / n * n75_b2_L n := by
        rw [hL]; field_simp
  · field_simp
    simp only [D]
    rw [show (-1 : ℝ) ^ n * (n75_b2_L n * n75_b2_br n + ((-1) ^ n * N55.n55_c n -
      n75_b2_L n * n75_b2_br n)) = ((-1) ^ n * (-1) ^ n) * N55.n55_c n by ring, hpm, one_mul]

/-- `n√n ≤ 48e^{w}`, `w = √(Vn)/2`. -/
lemma n75_b2_pow_le_exp {n : ℕ} :
    (n : ℝ) * √(n : ℝ) ≤ 48 * Real.exp (N44.n44_wn n) := by
  have hV := Vcl_ge
  have h := n60d_pow_le_exp 3 (by unfold N44.n44_wn; positivity : (0 : ℝ) ≤ N44.n44_wn n)
  have hw : N44.n44_wn n = √Vcl * √(n : ℝ) / 2 := by
    rw [N44.n44_wn, Real.sqrt_mul (by linarith)]
  have hsV : 1 ≤ √Vcl := Real.one_le_sqrt.2 hV
  have hsn := Real.sqrt_nonneg (n : ℝ)
  have e1 : (n : ℝ) * √(n : ℝ) = √(n : ℝ) ^ 3 := by
    rw [pow_succ, Real.sq_sqrt (Nat.cast_nonneg n)]
  simp only [Nat.factorial] at h
  norm_num at h
  rw [hw] at h
  rw [e1, hw]
  have h3 : √(n : ℝ) ^ 3 ≤ (√Vcl * √(n : ℝ)) ^ 3 := by
    gcongr; nlinarith
  have e2 : (√Vcl * √(n : ℝ)) ^ 3 = 8 * (√Vcl * √(n : ℝ) / 2) ^ 3 := by ring
  nlinarith

/-- A sequence within `O(e^{(√V/2)√n})` of `c(n)` has the expansion of Corollary 90 too. -/
lemma n75_b2_transfer (d : ℕ → ℝ) (hd : ∃ K : ℝ, ∃ N : ℕ, ∀ n : ℕ, N ≤ n →
    |d n - N55.n55_c n| ≤ K * Real.exp (N44.n44_wn n)) :
    ∃ C : ℝ, ∃ N : ℕ, ∀ n : ℕ, N ≤ n → ∃ ε : ℝ, |ε| ≤ C / n ∧
      d n = (-1) ^ n * n75_b2_L n * (n75_b2_br n + ε) := by
  obtain ⟨K, N₁, hK⟩ := hd
  obtain ⟨C, N₂, hC⟩ := n75_b2_C90c
  set a : ℝ := (3 : ℝ) ^ (-(1 / 4 : ℝ))
  have ha : 0 < a := by positivity
  refine ⟨C + 48 * |K| / a, max (max N₁ N₂) 1, fun n hn ↦ ?_⟩
  have hn1 : 1 ≤ n := le_of_max_le_right hn
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn1
  have hsn : 0 < √(n : ℝ) := Real.sqrt_pos.2 hn0
  obtain ⟨ε, hε, hc⟩ := hC n (le_trans (le_max_right _ _) (le_of_max_le_left hn))
  have hd := hK n (le_trans (le_max_left _ _) (le_of_max_le_left hn))
  set X := √(Vcl * n)
  have hL : n75_b2_L n = a / √(n : ℝ) * Real.exp X := rfl
  have hLpos : 0 < n75_b2_L n := by rw [hL]; positivity
  have hpm : ((-1 : ℝ) ^ n) * (-1) ^ n = 1 := by rw [← mul_pow]; norm_num
  have hw2 : Real.exp (N44.n44_wn n) * Real.exp (N44.n44_wn n) = Real.exp (√(Vcl * n)) := by
    rw [← Real.exp_add, N44.n44_wn]; ring_nf
  refine ⟨ε + (-1) ^ n * (d n - N55.n55_c n) / n75_b2_L n, ?_, ?_⟩
  · have hq : |(-1) ^ n * (d n - N55.n55_c n) / n75_b2_L n| ≤ 48 * |K| / a / n := by
      rw [abs_div, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul, abs_of_pos hLpos,
        div_le_iff₀ hLpos]
      have hP := n75_b2_pow_le_exp (n := n)
      have hE := Real.exp_pos (N44.n44_wn n)
      calc |d n - N55.n55_c n| ≤ |K| * Real.exp (N44.n44_wn n) :=
            hd.trans (by gcongr; exact le_abs_self K)
        _ ≤ 48 * |K| / a / n * n75_b2_L n := by
          rw [hL, ← hw2]
          have e : 48 * |K| / a / n * (a / √(n : ℝ) *
              (Real.exp (N44.n44_wn n) * Real.exp (N44.n44_wn n))) =
              |K| * Real.exp (N44.n44_wn n) * (48 * Real.exp (N44.n44_wn n) /
                ((n : ℝ) * √(n : ℝ))) := by field_simp
          rw [e]
          have : 1 ≤ 48 * Real.exp (N44.n44_wn n) / ((n : ℝ) * √(n : ℝ)) := by
            rw [le_div_iff₀ (by positivity)]; linarith
          have h0 : 0 ≤ |K| * Real.exp (N44.n44_wn n) := by positivity
          nlinarith
    calc |ε + (-1) ^ n * (d n - N55.n55_c n) / n75_b2_L n| ≤
          |ε| + |(-1) ^ n * (d n - N55.n55_c n) / n75_b2_L n| := abs_add_le _ _
      _ ≤ C / n + 48 * |K| / a / n := add_le_add hε hq
      _ = _ := by ring
  · have e : (-1) ^ n * n75_b2_L n * (n75_b2_br n + (ε + (-1) ^ n * (d n - N55.n55_c n) /
        n75_b2_L n)) = (-1) ^ n * n75_b2_L n * (n75_b2_br n + ε) +
          ((-1) ^ n * (-1) ^ n) * (d n - N55.n55_c n) := by
      field_simp
      ring
    rw [e, ← hc, hpm]; ring

/-- `(1 + κ/√n)cos(√(Vn) + π/4) + (κ/√n)sin(√(Vn) + π/4) = (1 + κ/√n)cos(√(Vn) + π/4 − κ/√n) +
O(1/n)`. -/
lemma n75_b2_bracket {n : ℕ} (hn : 1 ≤ n) :
    |n75_b2_br n - (1 + n75_b2_kappa / √(n : ℝ)) *
      Real.cos (√(Vcl * n) + π / 4 - n75_b2_kappa / √(n : ℝ))| ≤ 3 * n75_b2_kappa ^ 2 / n := by
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  have hsn : 0 < √(n : ℝ) := Real.sqrt_pos.2 hn0
  have hsn1 : 1 ≤ √(n : ℝ) := Real.one_le_sqrt.2 (by exact_mod_cast hn)
  have hκ := n75_b2_kappa_pos
  have hκ1 : n75_b2_kappa ≤ 1 := by
    have h3V : √(3 * Vcl) ≤ 2 := by
      rw [Real.sqrt_le_left (by norm_num)]; linarith [Vcl_le]
    rw [n75_b2_kappa]; linarith
  set k := n75_b2_kappa / √(n : ℝ)
  have hk0 : 0 < k := by positivity
  have hk1 : k ≤ 1 := by
    rw [div_le_one hsn]; linarith
  have hk2 : k ^ 2 = n75_b2_kappa ^ 2 / n := by
    simp only [k]; rw [div_pow, Real.sq_sqrt hn0.le]
  set y := √(Vcl * n) + π / 4
  have hc1 : |1 - Real.cos k| ≤ k ^ 2 / 2 := by
    rw [abs_of_nonneg (by linarith [Real.cos_le_one k])]
    linarith [Real.one_sub_sq_div_two_le_cos (x := k)]
  have hs1 : |k - Real.sin k| ≤ k ^ 3 / 6 := by
    rw [abs_of_nonneg (by linarith [Real.sin_le hk0.le])]
    linarith [Real.sin_gt_sub_cube hk0]
  have hs2 : |Real.sin k| ≤ k := by
    rw [abs_of_nonneg (Real.sin_nonneg_of_nonneg_of_le_pi hk0.le (by linarith [Real.pi_gt_three]))]
    exact Real.sin_le hk0.le
  have e : n75_b2_br n - (1 + k) * Real.cos (y - k) =
      (1 + k) * Real.cos y * (1 - Real.cos k) + Real.sin y * (k - Real.sin k) -
        k * Real.sin y * Real.sin k := by
    rw [n75_b2_br, Real.cos_sub]; ring
  rw [e, show 3 * n75_b2_kappa ^ 2 / (n : ℝ) = 3 * (n75_b2_kappa ^ 2 / n) by ring, ← hk2]
  have hcy := Real.abs_cos_le_one y
  have hsy := Real.abs_sin_le_one y
  calc |(1 + k) * Real.cos y * (1 - Real.cos k) + Real.sin y * (k - Real.sin k) -
        k * Real.sin y * Real.sin k|
      ≤ |(1 + k) * Real.cos y * (1 - Real.cos k)| + |Real.sin y * (k - Real.sin k)| +
          |k * Real.sin y * Real.sin k| := abs_sub_le_iff.2 ⟨by
            linarith [abs_add_le ((1 + k) * Real.cos y * (1 - Real.cos k))
              (Real.sin y * (k - Real.sin k)), abs_nonneg (k * Real.sin y * Real.sin k),
              le_abs_self ((1 + k) * Real.cos y * (1 - Real.cos k) +
                Real.sin y * (k - Real.sin k) - k * Real.sin y * Real.sin k),
              abs_sub ((1 + k) * Real.cos y * (1 - Real.cos k) + Real.sin y * (k - Real.sin k))
                (k * Real.sin y * Real.sin k)], by
            linarith [abs_add_le ((1 + k) * Real.cos y * (1 - Real.cos k))
              (Real.sin y * (k - Real.sin k)),
              abs_sub ((1 + k) * Real.cos y * (1 - Real.cos k) + Real.sin y * (k - Real.sin k))
                (k * Real.sin y * Real.sin k),
              neg_abs_le ((1 + k) * Real.cos y * (1 - Real.cos k) +
                Real.sin y * (k - Real.sin k) - k * Real.sin y * Real.sin k)]⟩
    _ ≤ (1 + k) * 1 * (k ^ 2 / 2) + 1 * (k ^ 3 / 6) + k * 1 * k := by
        rw [abs_mul, abs_mul, abs_mul, abs_mul, abs_mul, abs_of_pos (by linarith : (0 : ℝ) < 1 + k),
          abs_of_pos hk0]
        gcongr
    _ ≤ 3 * k ^ 2 := by nlinarith

/-- The form of Corollary 90 for a sequence `d`: `d(n) = (−1)ⁿ3^{−1/4}n^{−1/2}e^{√(Vn)}·
[(1 + κ/√n)cos(√(Vn) + π/4) + (κ/√n)sin(√(Vn) + π/4) + O(1/n)]`. -/
def n75_b2_C90form (d : ℕ → ℝ) : Prop :=
  ∃ C : ℝ, ∃ N : ℕ, ∀ n : ℕ, N ≤ n → ∃ ε : ℝ, |ε| ≤ C / n ∧
    d n = (-1) ^ n * n75_b2_L n * (n75_b2_br n + ε)

/-- **Corollary 90** of v224: with `κ = 17√(3V)/432`,
`c(n) = (−1)ⁿ3^{−1/4}n^{−1/2}e^{√(Vn)}·[(1 + κ/√n)cos(√(Vn) + π/4) + (κ/√n)sin(√(Vn) + π/4) +
O(1/n)]`, and the same for `−2p(n) = 2V₄(n)` and for `−V₃(n)`; the bracket is
`(1 + κ/√n)cos(√(Vn) + π/4 − κ/√n) + O(1/n)`.

Scope: `c(n)` is `N55.n55_c`; its expansion uses Theorem 201 of v192 (`N60.n60_theorem201`) and
`b₁ = β₁ = −(17√3/216)i` (from Theorem 226 / Corollary 75 of v213 and the recipe (S), proved here),
with no hypotheses. `V₁`, `p`, `V₃`, `V₄` are arbitrary real sequences; Ramanujan's identity
(L1), the identity `T = v₁(−q) + 2P` (`V₃(n) = (−1)ⁿV₁(n) + 2p(n)`), `V₄ = −p` and the bound
`V₁(n) = O(e^{(√V/2)√n})` of Folsom, Males, Rolen and Storzer enter as hypotheses (literature);
`O(1/n)` is `∃ ε, |ε| ≤ C/n` for `n ≥ N`, and the bracket clause is stated with `3κ²/n` for `n ≥ 1`.
[formalises: v224 Corollary 90 (given the identity L1 and the bound of FMRS)] -/
theorem n75_b2_C90 (V1 p V3 V4 : ℕ → ℝ) (hL1 : ∀ n, -2 * p n = N55.n55_c n - (-1) ^ n * V1 n)
    (hT : ∀ n, V3 n = (-1) ^ n * V1 n + 2 * p n) (hV4 : ∀ n, V4 n = -p n)
    (hFMRS : ∃ K : ℝ, ∃ N : ℕ, ∀ n : ℕ, N ≤ n → |V1 n| ≤ K * Real.exp (N44.n44_wn n)) :
    n75_b2_C90form N55.n55_c ∧ n75_b2_C90form (fun n ↦ -2 * p n) ∧
    n75_b2_C90form (fun n ↦ 2 * V4 n) ∧ n75_b2_C90form (fun n ↦ -V3 n) ∧
    ∀ n : ℕ, 1 ≤ n → |n75_b2_br n - (1 + n75_b2_kappa / √(n : ℝ)) *
      Real.cos (√(Vcl * n) + π / 4 - n75_b2_kappa / √(n : ℝ))| ≤ 3 * n75_b2_kappa ^ 2 / n := by
  obtain ⟨K, N, hK⟩ := hFMRS
  have hpm : ∀ n : ℕ, |((-1 : ℝ) ^ n)| = 1 := fun n ↦ by simp
  have hp : n75_b2_C90form (fun n ↦ -2 * p n) := by
    refine n75_b2_transfer _ ⟨K, N, fun n hn ↦ ?_⟩
    rw [hL1 n, show N55.n55_c n - (-1) ^ n * V1 n - N55.n55_c n = -((-1) ^ n * V1 n) by ring,
      abs_neg, abs_mul, hpm, one_mul]
    exact hK n hn
  refine ⟨n75_b2_C90c, hp, ?_, ?_, fun n hn ↦ n75_b2_bracket hn⟩
  · obtain ⟨C, N', h⟩ := hp
    refine ⟨C, N', fun n hn ↦ ?_⟩
    obtain ⟨ε, hε, he⟩ := h n hn
    exact ⟨ε, hε, by simp only at he ⊢; rw [hV4]; linarith [he]⟩
  · refine n75_b2_transfer _ ⟨2 * K, N, fun n hn ↦ ?_⟩
    have e : -V3 n - N55.n55_c n = -(2 * ((-1) ^ n * V1 n)) := by
      rw [hT n]; linarith [hL1 n]
    rw [e, abs_neg, abs_mul, abs_mul, hpm, one_mul, abs_two, mul_assoc]
    exact mul_le_mul_of_nonneg_left (hK n hn) (by norm_num)

end MockTheta.N75
