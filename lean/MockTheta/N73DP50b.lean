module

public import MockTheta.N73DP50a
public import MockTheta.N20I2a
public import MockTheta.N27KThm64
public import MockTheta.T5078d
import Mathlib.Tactic

/-!
# Lemma P50 of v83: the regularised functions and their values at `a = ½, ½ + x`

Notation of `MockTheta.N73DP50a`, `c₀ = 0` (the member `y = −q`). `r = (ix)^{1/2}`,
`G(a) = e^{−πi(a − 1 + x/2)²/x}`, so that `j(T; P²) = r·G(a)·j(−z; Q)` (`n73d_h_eq`).

* `n73d_Yh`: `Ŷ(a) = [i₀ᴱ(a)·ρ_{P²}(−P/T) − i₁ᴱ(a)·(P²/T)·ρ_{P²}(−P³/T)]/(r·G(a))`, entire, and
  `𝒦ᴱ_0[n⁰_P] = Ŷ/j(−z; Q)` off `½ + ℤ + xℤ` (`n73d_KE_Yh`);
* `n73d_Zh`: `Ẑ(a) = ρ_Q(−1/z)`, entire, `n⁰_Q = Ẑ/j(−z; Q)`;
* `n73d_P50_vals`: by Theorem 64 of v73 (`n27_theorem64`), the product formulas (P)
  (`n20_P_A1`, `n20_P_A0`) and Lemma P37 over `ℂ` (`T5.t5d_P37`): `D·Ŷ = K·Ẑ` at `a = ½` and
  `a = ½ + x`, with the constants `D = (Q;Q²)∞·(P;P²)∞·r·G(½) ≠ 0` and `K = κ₊/(b·e^{2πix/8}·P₀)`.
  These are the residues of v83 (the values of `j(−z; Q)·𝒦[n_P]` at the two poles).
-/

@[expose] public section

open Complex Set Filter Topology
open scoped Real QTheory

noncomputable section

namespace MockTheta.N73

open MockTheta.N20 MockTheta.N23 MockTheta.N27 MockTheta.N28 MockTheta.N33 MockTheta.N34
  MockTheta.N39 MockTheta.Z9 QSeries.AppellLerch

variable {x : ℂ}

/-- `G(a) = e^{−πi(a − 1 + x/2)²/x}`. -/
def n73d_GA (x a : ℂ) : ℂ := cexp (-(π * I * (a - 1 + x / 2) ^ 2 / x))

/-- `r = (ix)^{1/2}`. -/
def n73d_r (x : ℂ) : ℂ := (I * x) ^ (1 / 2 : ℂ)

/-- `Ŷ(a)`, the regularised `j(−z; Q)·𝒦ᴱ_0[n⁰_P](a)`. -/
def n73d_Yh (x a : ℂ) : ℂ :=
  (n73e_i0E x 0 a * n20_rho (n73e_P x ^ 2) (n73e_wt x 0 * n73e_P x / -n73e_T x a) -
    n73e_i1E x 0 a * (n73e_P x ^ 2 / n73e_T x a) *
      n20_rho (n73e_P x ^ 2) (n73e_wt x 0 * n73e_P x / (-n73e_T x a / n73e_P x ^ 2))) /
    (n73d_r x * n73d_GA x a)

/-- `Ẑ(a) = ρ_Q(−1/z)`, the regularised `j(−z; Q)·n⁰_Q`. -/
def n73d_Zh (x a : ℂ) : ℂ := n20_rho (n73e_Q x) (-n73e_E 0 / cexp (2 * π * I * a))

lemma n73d_r_ne (hx : x.im < 0) : n73d_r x ≠ 0 := by
  rw [n73d_r, Ne, Complex.cpow_eq_zero_iff]
  exact fun h ↦ mul_ne_zero I_ne_zero (n27_x_ne_zero hx) h.1

lemma n73d_GA_ne (x a : ℂ) : n73d_GA x a ≠ 0 := Complex.exp_ne_zero _

theorem n73d_KE_Yh (hx : x.im < 0) {a : ℂ} (ha : a ∉ n73d_L x (1 / 2)) :
    n73d_KE x 0 (n73d_nP x 0) a = n73d_Yh x a / n73d_JA x a := by
  have hP2 := n73d_P2_ne x
  have hTa := n73e_T_ne (x := x) a
  have hJ := n73d_JA_ne hx ha
  have hr := n73d_r_ne hx
  have hG := n73d_GA_ne x a
  have hj := n73d_h_eq hx a
  have hd := n73d_j_div hP2 (n73d_norm_P2 hx) hTa
  unfold n73d_KE n73d_nP n73d_Yh
  rw [neg_neg, show -(-n73e_T x a / n73e_P x ^ 2) = n73e_T x a / n73e_P x ^ 2 by ring, hd, hj]
  rw [show (I * x) ^ (1 / 2 : ℂ) = n73d_r x from rfl,
    show cexp (-(π * I * (a - 1 + x / 2) ^ 2 / x)) = n73d_GA x a from rfl]
  unfold n73d_JA at hJ ⊢
  field_simp
  ring

theorem n73d_nQ_Zh (a : ℂ) :
    n73d_nQ x 0 (cexp (2 * π * I * a)) = n73d_Zh x a / n73d_JA x a := rfl

lemma n73d_nuE_diff (x c₀ : ℂ) : Differentiable ℂ fun a ↦ n39_nuE x a c₀ := by
  unfold n39_nuE; fun_prop

lemma n73d_i0E_diff (hx : x ∈ slitPlane) (c₀ : ℂ) : Differentiable ℂ (n73e_i0E x c₀) := by
  have h := n73d_FI_diff hx (f := fun a ↦ (a - c₀ - 1) / z9_b x) (by fun_prop)
  unfold n73e_i0E
  exact (((n73d_nuE_diff x c₀).mul_const _).mul h).neg

lemma n73d_i1E_diff (hx : x ∈ slitPlane) (c₀ : ℂ) : Differentiable ℂ (n73e_i1E x c₀) := by
  have h := n73d_FI_diff hx (f := fun a ↦ (a - c₀) / z9_b x) (by fun_prop)
  unfold n73e_i1E
  exact ((((n73d_nuE_diff x c₀).mul_const _).mul_const _).mul (n73d_T_diff x)).mul h

theorem n73d_Yh_diff (hx : x.im < 0) : Differentiable ℂ (n73d_Yh x) := by
  have hs := n33_lower_slit hx
  have hP2 := n73d_P2_ne x
  have hrho := n20c_differentiable_rho hP2 (n73d_norm_P2 hx)
  have hT := n73d_T_diff x
  have hTn : ∀ a, n73e_T x a ≠ 0 := fun a ↦ n73e_T_ne a
  intro a
  have h1 : DifferentiableAt ℂ (fun a ↦ n73e_wt x 0 * n73e_P x / -n73e_T x a) a :=
    (differentiableAt_const _).div (hT a).neg (neg_ne_zero.2 (hTn a))
  have h2 : DifferentiableAt ℂ
      (fun a ↦ n73e_wt x 0 * n73e_P x / (-n73e_T x a / n73e_P x ^ 2)) a :=
    (differentiableAt_const _).div ((hT a).neg.div_const _)
      (div_ne_zero (neg_ne_zero.2 (hTn a)) hP2)
  have h3 : DifferentiableAt ℂ (fun a ↦ n73e_P x ^ 2 / n73e_T x a) a :=
    (differentiableAt_const _).div (hT a) (hTn a)
  have h4 : DifferentiableAt ℂ (fun a ↦ n73d_r x * n73d_GA x a) a := by
    unfold n73d_GA; fun_prop
  exact ((((n73d_i0E_diff hs 0) a).mul ((hrho _).comp a h1)).sub
    ((((n73d_i1E_diff hs 0) a).mul h3).mul ((hrho _).comp a h2))).div h4
    (mul_ne_zero (n73d_r_ne hx) (n73d_GA_ne x a))

theorem n73d_Zh_diff (hx : x.im < 0) : Differentiable ℂ (n73d_Zh x) := by
  have hrho := n20c_differentiable_rho (n73d_eQ_ne x) (n73d_norm_Q hx)
  intro a
  exact (hrho _).comp a ((differentiableAt_const _).div (by fun_prop) (Complex.exp_ne_zero _))

/-! ### The values at `a = ½, ½ + x` -/

lemma n73d_nu_zero (B s : ℂ) : n20_nu B s 0 = n20_rho B s := by
  unfold n20_nu n20_rho
  refine tsum_congr fun j ↦ ?_
  rw [show ((j : ℤ) ^ 2 + 0 * j) = ((j ^ 2 : ℕ) : ℤ) by push_cast; ring, zpow_natCast, neg_pow]
  ring

lemma n73d_nu_one (B s : ℂ) : n20_nu B s 1 = n20_rho B (s * B) := by
  unfold n20_nu n20_rho
  refine tsum_congr fun j ↦ ?_
  rw [show ((j : ℤ) ^ 2 + 1 * j) = ((j ^ 2 + j : ℕ) : ℤ) by push_cast; ring, zpow_natCast,
    neg_pow, pow_add, mul_pow]
  ring

lemma n73d_cnu_zero (q : ℂ) : V76C.cnu q 0 = n20_rho q 1 := by
  unfold V76C.cnu n20_rho
  refine tsum_congr fun j ↦ ?_
  rw [show ((j : ℤ) ^ 2 + 0 * j) = ((j ^ 2 : ℕ) : ℤ) by push_cast; ring, zpow_natCast, one_pow]
  ring

lemma n73d_cnu_one (q : ℂ) : V76C.cnu q 1 = n20_rho q q := by
  unfold V76C.cnu n20_rho
  refine tsum_congr fun j ↦ ?_
  rw [show ((j : ℤ) ^ 2 + 1 * j) = ((j ^ 2 + j : ℕ) : ℤ) by push_cast; ring, zpow_natCast,
    pow_add]
  ring

lemma n73d_T_half (x : ℂ) : n73e_T x (1 / 2) = 1 := by
  rw [n73e_T]; simp

lemma n73d_T_halfx (hx : x.im < 0) : n73e_T x (1 / 2 + x) = 1 := by
  rw [n73e_T, show π * I * (2 * (1 / 2 + x) - 1) / x = 2 * π * I by
    field_simp [n27_x_ne_zero hx]; ring, Complex.exp_two_pi_mul_I]

lemma n73d_GA_halfx (hx : x.im < 0) :
    n73d_GA x (1 / 2 + x) = -(n73e_Q x * n73d_GA x (1 / 2)) := by
  rw [show -(n73e_Q x * n73d_GA x (1 / 2)) = cexp (π * I) * n73e_Q x * n73d_GA x (1 / 2) by
    rw [Complex.exp_pi_mul_I]; ring]
  unfold n73d_GA n73e_Q
  rw [← Complex.exp_add, ← Complex.exp_add]
  congr 1
  field_simp [n27_x_ne_zero hx]
  ring

lemma n73d_Zh_half (x : ℂ) : n73d_Zh x (1 / 2) = V76C.cnu (n73e_Q x) 0 := by
  rw [n73d_cnu_zero, n73d_Zh, n73d_E_zero,
    show 2 * π * I * (1 / 2 : ℂ) = π * I by ring, Complex.exp_pi_mul_I]
  norm_num

lemma n73d_Zh_halfx (x : ℂ) : n73d_Zh x (1 / 2 + x) = V76C.cnu (n73e_Q x) 1 := by
  have hq : n73e_Q x * cexp (2 * π * I * x) = 1 := by
    rw [n73e_Q, ← Complex.exp_add]; simp
  rw [n73d_cnu_one, n73d_Zh, n73d_E_zero,
    show 2 * π * I * (1 / 2 + x) = π * I + 2 * π * I * x by ring, Complex.exp_add,
    Complex.exp_pi_mul_I]
  congr 1
  have : cexp (2 * π * I * x) ≠ 0 := Complex.exp_ne_zero _
  field_simp
  linear_combination -hq

/-- `ν°(a)` at `c₀ = 0` is `c_a/(b·e^{2πix/8}·P₀)`. -/
lemma n73d_nuE_zero (hx : x ∈ slitPlane) (a : ℂ) :
    n39_nuE x a 0 = n27_ca x a / (z9_b x * cexp (2 * π * I * x / 8) * n27_P0 x) := by
  have hb := n33_b_ne hx
  have hs : ((√2 : ℝ) : ℂ) ≠ 0 := by
    exact_mod_cast (Real.sqrt_pos.2 (by norm_num : (0 : ℝ) < 2)).ne'
  have hP0 : n27_P0 x ≠ 0 := by
    unfold n27_P0 n27_Qp n27_Pp
    rw [n73e_n27_b hx]
    exact mul_ne_zero (mul_ne_zero (div_ne_zero (inv_ne_zero hs) hb) (Complex.exp_ne_zero _))
      (Complex.exp_ne_zero _)
  have he := Complex.exp_ne_zero (2 * π * I * x / 8)
  unfold n39_nuE n27_ca
  field_simp
  simp

/-- The value of `r·G·Ŷ` where `T = 1`. -/
lemma n73d_Yh_T1 {a : ℂ} (hx : x.im < 0) (hT : n73e_T x a = 1) :
    n73d_r x * n73d_GA x a * n73d_Yh x a =
      n73e_i0E x 0 a * n20_rho (n73e_P x ^ 2) (-n73e_P x) -
        n73e_i1E x 0 a * n73e_P x ^ 2 * n20_rho (n73e_P x ^ 2) (-n73e_P x * n73e_P x ^ 2) := by
  have hP0 := n73e_P_ne (x := x)
  have hr := n73d_r_ne hx
  have hG := n73d_GA_ne x a
  unfold n73d_Yh
  rw [hT, n73d_wt_zero, show (1 : ℂ) * n73e_P x / -1 = -n73e_P x by ring,
    show (1 : ℂ) * n73e_P x / (-1 / n73e_P x ^ 2) = -n73e_P x * n73e_P x ^ 2 by field_simp]
  field_simp

end MockTheta.N73
