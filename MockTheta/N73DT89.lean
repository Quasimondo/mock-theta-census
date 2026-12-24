module

public import MockTheta.N73DT89a
import Mathlib.Tactic

/-!
# Theorem 89 of v88, given the image of the flat solution

Notation of v88 (`MockTheta.N73EP57`, `MockTheta.N73DT89a`). The member `y` at the base `Q` is
`(B, s) = (Q, E)` with the `q`-Borel sums `f_μ = n20_g Q E μ` (`n73d_f`); the dual member is
`(P², −w̃P)` with the sums `g_ν` (`n73d_g`); the flat solutions are
`n_Q(z) = ρ_E(1/z)/j(−z; Q)` (`n73d_nQ`) and `n_P(w) = ρ_{−w̃P}(1/w)/j(−w; P²)` (`n73d_nP`), with
`ρ_s(y) = Σ_j sʲB^{j²}yʲ/(B; B)_j` (`n20_rho B (−s·y)`).

`n73d_T89_core`: if `𝒦_y[n_P] = κ·n_Q` for some constant `κ` (Lemma P59), then for every
direction `α ∉ ℤ + xℤ`, `μ = e^{2πiα}`, `ν = e^{2πiα/x}`, and every `a ∉ ½ − α + ℤ + xℤ`:
`f_μ(e^{2πia}) = Φ_y[g_ν](a)`.

The proof follows v88 with one change: step 2 uses the theta identity
`𝔢(−T; ν, ν′) = x·𝔢(z; μ, μ′)` (`n73d_ee_dual`), so `D_μ − D_μ′ = (1 − λ)(f_μ − f_μ′)` with
`λ = xκ(−E; Q)∞/(w̃P; P²)∞`, the same constant for all pairs of directions; step 3 (three
directions) is not needed. Step 4: `C = D_μ − (1 − λ)f_μ` agrees with `D_μ′ − (1 − λ)f_μ′`
(`α′ = α + ½` or `α + x/2`), so it extends to an entire function of `a` with period `1` and
`L_E·C = −(1 − λ)`; Lemma P60 (`n73d_vanish`) gives `λ = 1` and `C = 0`.
-/

@[expose] public section

open Complex Set Filter Topology
open scoped Real QTheory

noncomputable section

namespace MockTheta.N73

open MockTheta.N20 MockTheta.N23 MockTheta.N27 MockTheta.N28 MockTheta.N33 MockTheta.N34
  MockTheta.N39 MockTheta.Z9 QSeries.AppellLerch

variable {x c₀ : ℂ} {δ h₀ : ℝ}

/-! ### Definitions -/

/-- The sums `f_μ` of the member `(Q, E)`. -/
def n73d_f (x c₀ μ z : ℂ) : ℂ := n20_g (n73e_Q x) (n73e_E c₀) μ z

/-- The sums `g_ν` of the dual member `(P², −w̃P)`. -/
def n73d_g (x c₀ ν w : ℂ) : ℂ := n20_g (n73e_P x ^ 2) (-(n73e_wt x c₀ * n73e_P x)) ν w

/-- The flat solution `n_Q(z) = ρ_E(1/z)/j(−z; Q)` of the member. -/
def n73d_nQ (x c₀ z : ℂ) : ℂ := n20_rho (n73e_Q x) (-n73e_E c₀ / z) / jTheta (n73e_Q x) (-z)

/-- The flat solution `n_P(w) = ρ_{−w̃P}(1/w)/j(−w; P²)` of the dual member. -/
def n73d_nP (x c₀ w : ℂ) : ℂ :=
  n20_rho (n73e_P x ^ 2) (n73e_wt x c₀ * n73e_P x / w) / jTheta (n73e_P x ^ 2) (-w)

/-- `f_μ(e^{2πia})`, `μ = e^{2πiα}`. -/
def n73d_F (x c₀ α a : ℂ) : ℂ := n73d_f x c₀ (cexp (2 * π * I * α)) (cexp (2 * π * I * a))

/-- The difference `D_μ(a) = f_μ(z) − Φ_y[g_ν](a)`, `ν = e^{2πiα/x}`. -/
def n73d_D (x c₀ : ℂ) (δ h₀ : ℝ) (α a : ℂ) : ℂ :=
  n73d_F x c₀ α a - n73e_Phi x c₀ δ h₀ (n73d_g x c₀ (cexp (2 * π * I * α / x))) a

/-! ### Exponentials -/

lemma n73d_exp_add_x (a : ℂ) : cexp (2 * π * I * (a + x)) = cexp (2 * π * I * a) / n73e_Q x := by
  rw [eq_div_iff (n73d_eQ_ne x), n73e_Q, ← Complex.exp_add]; congr 1; ring

lemma n73d_exp_add_two_x (a : ℂ) :
    cexp (2 * π * I * (a + 2 * x)) = cexp (2 * π * I * a) / n73e_Q x ^ 2 := by
  rw [eq_div_iff (pow_ne_zero 2 (n73d_eQ_ne x)), n73e_Q, ← Complex.exp_nat_mul, ← Complex.exp_add]
  congr 1; push_cast; ring

lemma n73d_exp_add_one (a : ℂ) : cexp (2 * π * I * (a + 1)) = cexp (2 * π * I * a) := by
  rw [show 2 * π * I * (a + 1) = 2 * π * I * a + 2 * π * I by ring, Complex.exp_add,
    Complex.exp_two_pi_mul_I, mul_one]

lemma n73d_mu_z (α a : ℂ) :
    -(cexp (2 * π * I * α) * cexp (2 * π * I * a)) = -cexp (2 * π * I * (α + a)) := by
  rw [mul_add, Complex.exp_add]

lemma n73d_nu_T (x α a : ℂ) (k : ℤ) :
    cexp (2 * π * I * α / x) * n73e_T x a * (n73e_P x ^ 2) ^ k =
      cexp (2 * π * I * (α + a - 1 / 2) / x) * (n73e_P x ^ 2) ^ k := by
  rw [n73e_T, ← Complex.exp_add]; congr 2; ring

/-! ### The conditions -/

lemma n73d_hs_E (hE : ∀ k : ℤ, -n73e_E c₀ ≠ n73e_Q x ^ k) (n : ℕ) :
    1 + n73e_E c₀ * n73e_Q x ^ n ≠ 0 := by
  intro h
  apply hE (-(n : ℤ))
  rw [zpow_neg, zpow_natCast]
  exact eq_inv_of_mul_eq_one_left (by linear_combination -h)

lemma n73d_PE_ne (hx : x.im < 0) (hE : ∀ k : ℤ, -n73e_E c₀ ≠ n73e_Q x ^ k) :
    qPochhammerInf (-n73e_E c₀) (n73e_Q x) ≠ 0 :=
  n20_Pinf_ne_zero (n73d_norm_Q hx) (n73d_hs_E hE)

lemma n73d_PW_ne (hx : x.im < 0)
    (hs : ∀ n : ℕ, 1 + -(n73e_wt x c₀ * n73e_P x) * (n73e_P x ^ 2) ^ n ≠ 0) :
    qPochhammerInf (n73e_wt x c₀ * n73e_P x) (n73e_P x ^ 2) ≠ 0 := by
  have := n20_Pinf_ne_zero (n73d_norm_P2 hx) hs
  rwa [neg_neg] at this

/-! ### The equation and the period -/

/-- `L_E·f_μ = 1` in the variable `a`, off the poles. -/
theorem n73d_LE_F (hx : x.im < 0) (hE : ∀ k : ℤ, -n73e_E c₀ ≠ n73e_Q x ^ k) {α a : ℂ}
    (hα : α ∉ n73d_L x 0) (ha : a ∉ n73d_L x (1 / 2 - α)) :
    n73e_LE x c₀ (n73d_F x c₀ α) a = 1 := by
  have h := n20_g_feq (s := n73e_E c₀) (n73d_eQ_ne x) (n73d_norm_Q hx) (n73d_PE_ne hx hE)
    (Complex.exp_ne_zero (2 * π * I * α)) (n73d_mu_ne hx hα) (Complex.exp_ne_zero (2 * π * I * a))
    (by unfold n20_theta; rw [n73d_mu_z]; exact n73d_jQ_ne hx ha)
  unfold n73e_LE n73d_F n73d_f
  rw [n73d_exp_add_x, n73d_exp_add_two_x]
  linear_combination h

/-- `L_E·Φ_y[g] = 1` for every `g` (only the values `g(−T)`, `g(−T/P²)` enter). -/
theorem n73d_LE_Phi (hx : x.im < 0) (ha : n34_l_adm x c₀ 0 δ h₀) (hP : c₀ + x / 2 ∉ n34_mc_P x)
    (g : ℂ → ℂ) (a : ℂ) : n73e_LE x c₀ (n73e_Phi x c₀ δ h₀ g) a = 1 := by
  have hs := n33_lower_slit hx
  have hx0 := n27_x_ne_zero hx
  have hj := n73e_P56_j0 hs ha hP a
  have hi0 := n73e_LE_i0 (c₀ := c₀) hs a
  have hi1 := n73e_LE_i1 (c₀ := c₀) hs a
  have hT1 := n73e_T_add_x hx0 a
  have hT2 : n73e_T x (a + 2 * x) = n73e_T x a := by
    rw [show a + 2 * x = a + x + x by ring, n73e_T_add_x hx0, hT1]
  unfold n73e_LE at hj hi0 hi1 ⊢
  unfold n73e_Phi
  rw [hT1, hT2]
  linear_combination hj + g (-n73e_T x a) * hi0 + g (-n73e_T x a / n73e_P x ^ 2) * hi1

/-- `Φ_y[g_ν]` has period `1` off the poles. -/
theorem n73d_Phi_period (hx : x.im < 0) (ha : n34_l_adm x c₀ 0 δ h₀)
    (hs : ∀ n : ℕ, 1 + -(n73e_wt x c₀ * n73e_P x) * (n73e_P x ^ 2) ^ n ≠ 0) {α a : ℂ}
    (hα : α ∉ n73d_L x 0) (haα : a ∉ n73d_L x (1 / 2 - α)) :
    n73e_Phi x c₀ δ h₀ (n73d_g x c₀ (cexp (2 * π * I * α / x))) (a + 1) =
      n73e_Phi x c₀ δ h₀ (n73d_g x c₀ (cexp (2 * π * I * α / x))) a := by
  have hsl := n33_lower_slit hx
  have hP0 := n73e_P_ne (x := x)
  have hT0 := n73e_T_ne (x := x) a
  set g := n73d_g x c₀ (cexp (2 * π * I * α / x))
  have hfe := n20_g_feq (s := -(n73e_wt x c₀ * n73e_P x)) (n73d_P2_ne x) (n73d_norm_P2 hx)
    (by rw [neg_neg]; exact n73d_PW_ne hx hs) (Complex.exp_ne_zero _) (n73d_nu_ne hx hα)
    (z := -(n73e_T x a * n73e_P x ^ 2)) (neg_ne_zero.2 (mul_ne_zero hT0 (n73d_P2_ne x)))
    (by
      unfold n20_theta
      have := n73d_jP_ne hx 1 haα
      rw [← n73d_nu_T x α a 1, zpow_one] at this
      convert this using 2; ring)
  have h1 := n73e_P57_b1 hsl ha a
  have h2 := n73e_P57_b2 (c₀ := c₀) hsl a
  have h3 := n73e_P57_b3 (x := x) (c₀ := c₀) a
  have e1 : -(n73e_T x a * n73e_P x ^ 2) / n73e_P x ^ 2 = -n73e_T x a := by field_simp
  have e2 : -(n73e_T x a * n73e_P x ^ 2) / (n73e_P x ^ 2) ^ 2 = -n73e_T x a / n73e_P x ^ 2 := by
    field_simp
  rw [e1, e2] at hfe
  have he : g (-(n73e_T x a * n73e_P x ^ 2)) = 1 - n73e_T x a * g (-n73e_T x a) +
      n73e_wt x c₀ * n73e_T x a / n73e_P x * g (-n73e_T x a / n73e_P x ^ 2) := by
    simp only [g, n73d_g]; rw [hfe]; field_simp; ring
  unfold n73e_Phi
  rw [n73e_T_add_one, neg_div, mul_div_assoc, div_self (pow_ne_zero 2 hP0), mul_one]
  linear_combination h1 + g (-n73e_T x a) * h2 + g (-n73e_T x a / n73e_P x ^ 2) * h3 +
    n73e_i0 x c₀ (a + 1) * he

/-! ### Holomorphy -/

theorem n73d_F_diff (hx : x.im < 0) {α a : ℂ} (hα : α ∉ n73d_L x 0)
    (ha : a ∉ n73d_L x (1 / 2 - α)) : DifferentiableAt ℂ (n73d_F x c₀ α) a :=
  n73d_g_diff (n73d_eQ_ne x) (n73d_norm_Q hx) (Complex.exp_ne_zero _) (n73d_mu_ne hx hα)
    (by fun_prop) (fun _ ↦ Complex.exp_ne_zero _)
    (by unfold n20_theta; rw [n73d_mu_z]; exact n73d_jQ_ne hx ha)

theorem n73d_Phi_diff (hx : x.im < 0) (ha : n34_l_adm x c₀ 0 δ h₀) {α a : ℂ}
    (hα : α ∉ n73d_L x 0) (haα : a ∉ n73d_L x (1 / 2 - α)) :
    DifferentiableAt ℂ (n73e_Phi x c₀ δ h₀ (n73d_g x c₀ (cexp (2 * π * I * α / x)))) a := by
  have hsl := n33_lower_slit hx
  have hP2 := n73d_P2_ne x
  have hg : ∀ k : ℤ, DifferentiableAt ℂ (fun a ↦ n73d_g x c₀ (cexp (2 * π * I * α / x))
      (-(n73e_T x a * (n73e_P x ^ 2) ^ k))) a := fun k ↦
    n73d_g_diff hP2 (n73d_norm_P2 hx) (Complex.exp_ne_zero _) (n73d_nu_ne hx hα)
      (((n73d_T_diff x) a).mul_const _).neg
      (fun a' ↦ neg_ne_zero.2 (mul_ne_zero (n73e_T_ne a') (zpow_ne_zero _ hP2)))
      (by
        unfold n20_theta
        have := n73d_jP_ne hx k haα
        rw [← n73d_nu_T x α a k] at this
        convert this using 2; ring)
  have e0 : ∀ a', -n73e_T x a' = -(n73e_T x a' * (n73e_P x ^ 2) ^ (0 : ℤ)) := fun a' ↦ by simp
  have e1 : ∀ a', -n73e_T x a' / n73e_P x ^ 2 = -(n73e_T x a' * (n73e_P x ^ 2) ^ (-1 : ℤ)) :=
    fun a' ↦ by rw [zpow_neg_one]; field_simp
  unfold n73e_Phi
  simp only [e1]
  simp only [e0]
  exact ((n73d_j0_diff hsl ha a).add ((n73d_i0_diff hsl c₀ a).mul (hg 0))).add
    ((n73d_i1_diff hsl c₀ a).mul (hg (-1)))

theorem n73d_D_diff (hx : x.im < 0) (ha : n34_l_adm x c₀ 0 δ h₀) {α a : ℂ}
    (hα : α ∉ n73d_L x 0) (haα : a ∉ n73d_L x (1 / 2 - α)) :
    DifferentiableAt ℂ (n73d_D x c₀ δ h₀ α) a :=
  (n73d_F_diff hx hα haα).sub (n73d_Phi_diff hx ha hα haα)

/-! ### Two directions -/

/-- `f_μ − f_μ′ = 𝔢_Q(z; μ, μ′)·n_Q(z)/(−E; Q)∞` (Lemma P51 (ii) of v83 for the member). -/
theorem n73d_F_sub (hx : x.im < 0) {α α' a : ℂ} (hα : α ∉ n73d_L x 0) (hα' : α' ∉ n73d_L x 0)
    (ha : a ∉ n73d_L x (1 / 2 - α)) (ha' : a ∉ n73d_L x (1 / 2 - α'))
    (ha0 : a ∉ n73d_L x (1 / 2)) :
    n73d_F x c₀ α a - n73d_F x c₀ α' a =
      n20_ee (n73e_Q x) (cexp (2 * π * I * α)) (cexp (2 * π * I * α')) (cexp (2 * π * I * a)) *
        n73d_nQ x c₀ (cexp (2 * π * I * a)) / qPochhammerInf (-n73e_E c₀) (n73e_Q x) := by
  have h := n20_K_sub (E := n73e_E c₀) (n73d_eQ_ne x) (n73d_norm_Q hx) (Complex.exp_ne_zero _)
    (n73d_mu_ne hx hα) (Complex.exp_ne_zero _) (n73d_mu_ne hx hα')
    (Complex.exp_ne_zero (2 * π * I * a))
    (by unfold n20_theta; rw [n73d_mu_z]; exact n73d_jQ_ne hx ha)
    (by unfold n20_theta; rw [n73d_mu_z]; exact n73d_jQ_ne hx ha')
    (by have := n73d_jQ_ne hx (β := 0) (a := a) (by simpa using ha0); simpa using this)
  unfold n73d_F n73d_f n73d_nQ
  rw [n20c_g_eq, n20c_g_eq, ← sub_div, h]
  ring

/-- `g_ν(w) − g_ν′(w) = 𝔢_{P²}(w; ν, ν′)·n_P(w)/(w̃P; P²)∞` at `w = −T·P^{2k}`. -/
theorem n73d_G_sub (hx : x.im < 0) {α α' a : ℂ} (hα : α ∉ n73d_L x 0) (hα' : α' ∉ n73d_L x 0)
    (ha : a ∉ n73d_L x (1 / 2 - α)) (ha' : a ∉ n73d_L x (1 / 2 - α'))
    (ha0 : a ∉ n73d_L x (1 / 2)) (k : ℤ) :
    n73d_g x c₀ (cexp (2 * π * I * α / x)) (-(n73e_T x a * (n73e_P x ^ 2) ^ k)) -
        n73d_g x c₀ (cexp (2 * π * I * α' / x)) (-(n73e_T x a * (n73e_P x ^ 2) ^ k)) =
      n20_ee (n73e_P x ^ 2) (cexp (2 * π * I * α / x)) (cexp (2 * π * I * α' / x))
          (-(n73e_T x a * (n73e_P x ^ 2) ^ k)) *
        n73d_nP x c₀ (-(n73e_T x a * (n73e_P x ^ 2) ^ k)) /
          qPochhammerInf (n73e_wt x c₀ * n73e_P x) (n73e_P x ^ 2) := by
  have hP2 := n73d_P2_ne x
  have hw0 : -(n73e_T x a * (n73e_P x ^ 2) ^ k) ≠ 0 :=
    neg_ne_zero.2 (mul_ne_zero (n73e_T_ne a) (zpow_ne_zero _ hP2))
  have hth : ∀ β : ℂ, a ∉ n73d_L x (1 / 2 - β) →
      n20_theta (n73e_P x ^ 2) (cexp (2 * π * I * β / x) * -(n73e_T x a * (n73e_P x ^ 2) ^ k))
        ≠ 0 := fun β hβ ↦ by
    unfold n20_theta
    have := n73d_jP_ne hx k hβ
    rw [← n73d_nu_T x β a k] at this
    convert this using 2; ring
  have h := n20_K_sub (E := -(n73e_wt x c₀ * n73e_P x)) hP2 (n73d_norm_P2 hx)
    (Complex.exp_ne_zero _) (n73d_nu_ne hx hα) (Complex.exp_ne_zero _) (n73d_nu_ne hx hα') hw0
    (hth α ha) (hth α' ha')
    (by
      have := n73d_jP_ne hx (β := 0) (a := a) k (by simpa using ha0)
      rw [neg_neg]; convert this using 2; rw [n73e_T]; congr 1; ring)
  unfold n73d_g n73d_nP
  rw [n20c_g_eq, n20c_g_eq, ← sub_div, h, neg_neg]
  ring

/-- **Step 2**: `D_μ − D_μ′ = (1 − λ)(f_μ − f_μ′)`, `λ = xκ(−E; Q)∞/(w̃P; P²)∞`. -/
theorem n73d_D_sub (hx : x.im < 0) (hE : ∀ k : ℤ, -n73e_E c₀ ≠ n73e_Q x ^ k)
    (hs : ∀ n : ℕ, 1 + -(n73e_wt x c₀ * n73e_P x) * (n73e_P x ^ 2) ^ n ≠ 0) {κ : ℂ}
    (hK : ∀ a, a ∉ n73d_L x (1 / 2) → a ∉ n73d_L x (c₀ + 1 / 2) →
      n73e_K x c₀ (n73d_nP x c₀) a = κ * n73d_nQ x c₀ (cexp (2 * π * I * a)))
    {α α' a : ℂ} (hα : α ∉ n73d_L x 0) (hα' : α' ∉ n73d_L x 0)
    (ha : a ∉ n73d_L x (1 / 2 - α)) (ha' : a ∉ n73d_L x (1 / 2 - α'))
    (ha0 : a ∉ n73d_L x (1 / 2)) (ha1 : a ∉ n73d_L x (c₀ + 1 / 2)) :
    n73d_D x c₀ δ h₀ α a - n73d_D x c₀ δ h₀ α' a =
      (1 - x * κ * qPochhammerInf (-n73e_E c₀) (n73e_Q x) /
        qPochhammerInf (n73e_wt x c₀ * n73e_P x) (n73e_P x ^ 2)) *
        (n73d_F x c₀ α a - n73d_F x c₀ α' a) := by
  have hP2 := n73d_P2_ne x
  have hP0 := n73e_P_ne (x := x)
  have hF := n73d_F_sub (c₀ := c₀) hx hα hα' ha ha' ha0
  have hG0 := n73d_G_sub (c₀ := c₀) hx hα hα' ha ha' ha0 0
  have hG1 := n73d_G_sub (c₀ := c₀) hx hα hα' ha ha' ha0 (-1)
  have e0 : -(n73e_T x a * (n73e_P x ^ 2) ^ (0 : ℤ)) = -n73e_T x a := by simp
  have e1 : -(n73e_T x a * (n73e_P x ^ 2) ^ (-1 : ℤ)) = -n73e_T x a / n73e_P x ^ 2 := by
    rw [zpow_neg_one]; field_simp
  rw [e0] at hG0
  rw [e1] at hG1
  have hper : n20_ee (n73e_P x ^ 2) (cexp (2 * π * I * α / x)) (cexp (2 * π * I * α' / x))
      (-n73e_T x a / n73e_P x ^ 2) =
      n20_ee (n73e_P x ^ 2) (cexp (2 * π * I * α / x)) (cexp (2 * π * I * α' / x))
        (-n73e_T x a) := by
    have := n23_ee_period hP2 (n73d_norm_P2 hx) (Complex.exp_ne_zero (2 * π * I * α / x))
      (Complex.exp_ne_zero (2 * π * I * α' / x))
      (z := -n73e_T x a / n73e_P x ^ 2) (div_ne_zero (neg_ne_zero.2 (n73e_T_ne a)) hP2)
    rw [show n73e_P x ^ 2 * (-n73e_T x a / n73e_P x ^ 2) = -n73e_T x a by
      field_simp] at this
    exact this.symm
  rw [hper] at hG1
  have hKa := hK a ha0 ha1
  unfold n73e_K at hKa
  have hdual := n73d_ee_dual hx α α' a
  have hPE := n73d_PE_ne hx hE
  have hPW := n73d_PW_ne hx hs
  unfold n73d_D n73e_Phi
  rw [hF]
  set eQ := n20_ee (n73e_Q x) (cexp (2 * π * I * α)) (cexp (2 * π * I * α'))
    (cexp (2 * π * I * a))
  set eP := n20_ee (n73e_P x ^ 2) (cexp (2 * π * I * α / x)) (cexp (2 * π * I * α' / x))
    (-n73e_T x a)
  have key : n73d_F x c₀ α a - (n73e_j0 x c₀ δ h₀ a + n73e_i0 x c₀ a *
      n73d_g x c₀ (cexp (2 * π * I * α / x)) (-n73e_T x a) + n73e_i1 x c₀ a *
      n73d_g x c₀ (cexp (2 * π * I * α / x)) (-n73e_T x a / n73e_P x ^ 2)) -
      (n73d_F x c₀ α' a - (n73e_j0 x c₀ δ h₀ a + n73e_i0 x c₀ a *
      n73d_g x c₀ (cexp (2 * π * I * α' / x)) (-n73e_T x a) + n73e_i1 x c₀ a *
      n73d_g x c₀ (cexp (2 * π * I * α' / x)) (-n73e_T x a / n73e_P x ^ 2))) =
      eQ * n73d_nQ x c₀ (cexp (2 * π * I * a)) / qPochhammerInf (-n73e_E c₀) (n73e_Q x) -
        eP * (κ * n73d_nQ x c₀ (cexp (2 * π * I * a))) /
          qPochhammerInf (n73e_wt x c₀ * n73e_P x) (n73e_P x ^ 2) := by
    rw [← hKa]
    linear_combination hF - n73e_i0 x c₀ a * hG0 - n73e_i1 x c₀ a * hG1
  rw [key, hdual]
  field_simp

/-! ### The theorem -/

/-- Off the coset `L(½ − α)` one of `α + ½`, `α + x/2` is a direction whose pole set is disjoint
from that of `α`. -/
lemma n73d_other_dir (hx : x.im < 0) (α : ℂ) :
    ∃ t : ℂ, t ∉ n73d_L x 0 ∧ α + t ∉ n73d_L x 0 := by
  have hx' : x.im ≠ 0 := hx.ne
  have h1 : (1 / 2 : ℂ) ∉ n73d_L x 0 := by
    rintro ⟨m, n, h⟩
    have him := congrArg Complex.im h
    simp at him
    rcases him with h' | h'
    · subst h'
      have hre := congrArg Complex.re h
      simp at hre
      have : (2 : ℝ) * m = 1 := by linarith
      have h2 : (2 * m : ℤ) = 1 := by exact_mod_cast this
      omega
    · exact hx' h'
  have h2 : x / 2 ∉ n73d_L x 0 := by
    rintro ⟨m, n, h⟩
    have him := congrArg Complex.im h
    simp at him
    have : ((1 : ℝ) / 2 - n) * x.im = 0 := by linarith
    rcases mul_eq_zero.1 this with h' | h'
    · have h3 : (2 * n : ℤ) = 1 := by
        have : (2 : ℝ) * n = 1 := by linarith
        exact_mod_cast this
      omega
    · exact hx' h'
  by_cases hh : α + 1 / 2 ∈ n73d_L x 0
  · refine ⟨x / 2, h2, fun h ↦ ?_⟩
    obtain ⟨m, n, hm⟩ := hh
    obtain ⟨m', n', hm'⟩ := h
    -- `½ − x/2 ∈ ℤ + xℤ`
    have : (1 / 2 : ℂ) - x / 2 = (m - m' : ℤ) + (n - n' : ℤ) * x := by
      push_cast; linear_combination hm - hm'
    have him := congrArg Complex.im this
    simp at him
    have : (n - n' + 1 / 2 : ℝ) * x.im = 0 := by linarith
    rcases mul_eq_zero.1 this with h' | h'
    · have h3 : (2 * (n - n') : ℤ) = -1 := by
        have : (2 : ℝ) * (n - n') = -1 := by linarith
        exact_mod_cast this
      omega
    · exact hx' h'
  · exact ⟨1 / 2, h1, hh⟩

/-- **Theorem 89, the core** (v88): given `𝒦_y[n_P] = κ·n_Q` (Lemma P59), for every direction
`α ∉ ℤ + xℤ` and every `a ∉ ½ − α + ℤ + xℤ`: `f_μ(e^{2πia}) = Φ_y[g_ν](a)`. -/
theorem n73d_T89_core (hx : x.im < 0) (ha : n34_l_adm x c₀ 0 δ h₀)
    (hP : c₀ + x / 2 ∉ n34_mc_P x) (hE : ∀ k : ℤ, -n73e_E c₀ ≠ n73e_Q x ^ k)
    (hs : ∀ n : ℕ, 1 + -(n73e_wt x c₀ * n73e_P x) * (n73e_P x ^ 2) ^ n ≠ 0)
    (hK : ∃ κ : ℂ, ∀ a, a ∉ n73d_L x (1 / 2) → a ∉ n73d_L x (c₀ + 1 / 2) →
      n73e_K x c₀ (n73d_nP x c₀) a = κ * n73d_nQ x c₀ (cexp (2 * π * I * a)))
    {α : ℂ} (hα : α ∉ n73d_L x 0) (a : ℂ) (haα : a ∉ n73d_L x (1 / 2 - α)) :
    n73d_f x c₀ (cexp (2 * π * I * α)) (cexp (2 * π * I * a)) =
      n73e_Phi x c₀ δ h₀ (n73d_g x c₀ (cexp (2 * π * I * α / x))) a := by
  obtain ⟨κ, hK⟩ := hK
  have hx' : x.im ≠ 0 := hx.ne
  obtain ⟨t, ht, hα'⟩ := n73d_other_dir hx α
  set α' := α + t
  set lam := x * κ * qPochhammerInf (-n73e_E c₀) (n73e_Q x) /
    qPochhammerInf (n73e_wt x c₀ * n73e_P x) (n73e_P x ^ 2)
  set S := n73d_L x (1 / 2 - α)
  set S' := n73d_L x (1 / 2 - α')
  have hSS : ∀ p, p ∈ S → p ∉ S' := by
    rintro p ⟨m, n, hm⟩ ⟨m', n', hm'⟩
    have hd : α' = α + t := rfl
    exact ht ⟨m' - m, n' - n, by push_cast; linear_combination hm' - hm - hd⟩
  set C : ℂ → ℂ := fun a ↦ n73d_D x c₀ δ h₀ α a - (1 - lam) * n73d_F x c₀ α a
  set C' : ℂ → ℂ := fun a ↦ n73d_D x c₀ δ h₀ α' a - (1 - lam) * n73d_F x c₀ α' a
  have hCd : ∀ a, a ∉ S → DifferentiableAt ℂ C a := fun a h ↦
    (n73d_D_diff hx ha hα h).sub ((n73d_F_diff hx hα h).const_mul _)
  have hCd' : ∀ a, a ∉ S' → DifferentiableAt ℂ C' a := fun a h ↦
    (n73d_D_diff hx ha hα' h).sub ((n73d_F_diff hx hα' h).const_mul _)
  have hCC : ∀ a, a ∉ S → a ∉ S' → a ∉ n73d_L x (1 / 2) → a ∉ n73d_L x (c₀ + 1 / 2) →
      C a = C' a := by
    intro a h1 h2 h3 h4
    have := n73d_D_sub (δ := δ) (h₀ := h₀) hx hE hs hK hα hα' h1 h2 h3 h4
    simp only [C, C']
    linear_combination this
  -- the extension
  classical
  set Ch : ℂ → ℂ := fun a ↦ if a ∈ S then C' a else C a
  have hChd : Differentiable ℂ Ch := by
    intro p
    by_cases hp : p ∈ S
    · have hp' := hSS p hp
      have hev : Ch =ᶠ[𝓝 p] C' := by
        have h1 := n73d_L_eventually hx' (1 / 2 - α) p
        have h2 := n73d_L_eventually hx' (1 / 2 - α') p
        have h3 := n73d_L_eventually hx' (1 / 2) p
        have h4 := n73d_L_eventually hx' (c₀ + 1 / 2) p
        have h5 := eventually_nhdsWithin_iff.1 (h1.and (h2.and (h3.and h4)))
        filter_upwards [h5] with a ha
        by_cases hap : a = p
        · rw [hap]
          change (if p ∈ S then C' p else C p) = C' p
          rw [ite_cond_eq_true _ _ (eq_true hp)]
        · obtain ⟨a1, a2, a3, a4⟩ := ha hap
          change (if a ∈ S then C' a else C a) = C' a
          rw [ite_cond_eq_false _ _ (eq_false a1)]
          exact hCC a a1 a2 a3 a4
      exact (hCd' p hp').congr_of_eventuallyEq hev
    · have hev : Ch =ᶠ[𝓝 p] C := by
        filter_upwards [n73d_L_eventually_nhds hx' hp] with a ha
        change (if a ∈ S then C' a else C a) = C a
        rw [ite_cond_eq_false _ _ (eq_false ha)]
      exact (hCd p hp).congr_of_eventuallyEq hev
  have hChS : ∀ a, a ∉ S → Ch a = C a := fun a h ↦ by
    change (if a ∈ S then C' a else C a) = C a
    rw [ite_cond_eq_false _ _ (eq_false h)]
  -- the period
  have hper : ∀ a, Ch (a + 1) = Ch a := by
    refine n73d_eq_of_countable (hChd.continuous.comp (continuous_id.add continuous_const))
      hChd.continuous
      (n73d_L_countable x (1 / 2 - α)) fun a h ↦ ?_
    simp only [hChS _ h, hChS _ (n73d_L_add_one h)]
    simp only [C, n73d_D, n73d_F, n73d_exp_add_one]
    rw [n73d_Phi_period hx ha hs hα h]
  -- the equation
  have hL : ∀ a, n73e_LE x c₀ Ch a = -(1 - lam) := by
    have hcont : Continuous fun a ↦ n73e_LE x c₀ Ch a := by
      unfold n73e_LE
      have := hChd.continuous
      fun_prop
    refine n73d_eq_of_countable hcont continuous_const (n73d_L_countable x (1 / 2 - α))
      fun a h ↦ ?_
    have hF := n73d_LE_F (c₀ := c₀) hx hE hα h
    have hPh := n73d_LE_Phi hx ha hP (n73d_g x c₀ (cexp (2 * π * I * α / x))) a
    unfold n73e_LE at hF hPh ⊢
    rw [hChS _ h, hChS _ (n73d_L_add_x h), hChS _ (n73d_L_add_two_x h)]
    simp only [C, n73d_D]
    linear_combination (1 - (1 - lam)) * hF - hPh
  obtain ⟨hγ, h0⟩ := n73d_vanish hx hE hChd hper hL
  have hlam : 1 - lam = 0 := by linear_combination -hγ
  have := h0 a
  rw [hChS a haα] at this
  simp only [C, n73d_D, hlam, zero_mul, sub_zero] at this
  unfold n73d_F at this
  exact sub_eq_zero.1 this

/-! ### Step 0: the conditions from `κ̂ > −½` and `y ∉ q^ℕ` -/

/-- `κ̂ = ½ + j` at `c₀ = jx + m + ½`. -/
lemma n73d_kh_of (hx : x.im < 0) {j m : ℤ} (h : c₀ = j * x + m + 1 / 2) :
    n28_kh x c₀ = 1 / 2 + j := by
  subst h
  unfold n28_kh
  have : (j * x + m + 1 / 2 : ℂ).im = j * x.im := by simp
  rw [this, mul_div_assoc, div_self hx.ne, mul_one]

/-- At `c₀ = jx + m + ½`, `j ≥ 0`: `−E = q^j` with `q = e^{2πix}`, that is `y = q^{j+1}`. -/
lemma n73d_E_pow {j m : ℤ} (hj : 0 ≤ j) (h : c₀ = j * x + m + 1 / 2) :
    -n73e_E c₀ = cexp (2 * π * I * x) ^ j.toNat := by
  subst h
  rw [n73e_E, ← Complex.exp_nat_mul]
  have hc : ((j.toNat : ℕ) : ℂ) = (j : ℂ) := by exact_mod_cast Int.toNat_of_nonneg hj
  rw [hc, show 2 * π * I * (j * x + m + 1 / 2) = j * (2 * π * I * x) + m * (2 * π * I) + π * I by
    ring, Complex.exp_add, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, Complex.exp_pi_mul_I]
  ring

/-- `−E = e^{2πit}` forces `c₀ ∈ t + ½ + ℤ`. -/
lemma n73d_c0_of {t : ℂ} (h : -n73e_E c₀ = cexp (2 * π * I * t)) :
    ∃ n : ℤ, c₀ = t + n + 1 / 2 := by
  have h' : cexp (2 * π * I * c₀ + π * I) = cexp (2 * π * I * t) := by
    rw [Complex.exp_add, Complex.exp_pi_mul_I, ← h, n73e_E]; ring
  obtain ⟨n, hn⟩ := Complex.exp_eq_exp_iff_exists_int.1 h'
  refine ⟨n - 1, ?_⟩
  have hpi : (π : ℂ) * I ≠ 0 := by simp [Real.pi_ne_zero]
  apply mul_left_cancel₀ hpi
  push_cast
  linear_combination hn / 2

/-- `y ∉ q^ℕ` with `κ̂ > −½` gives `−E ∉ Q^ℤ`. -/
theorem n73d_hE_of (hx : x.im < 0) (hk : -(1 / 2) < n28_kh x c₀)
    (hy : ∀ k : ℕ, -n73e_E c₀ ≠ cexp (2 * π * I * x) ^ k) (k : ℤ) :
    -n73e_E c₀ ≠ n73e_Q x ^ k := by
  intro h
  rw [n73e_Q, ← Complex.exp_int_mul, show (k : ℂ) * -(2 * π * I * x) = 2 * π * I * (-k * x) by
    ring] at h
  obtain ⟨n, hn⟩ := n73d_c0_of h
  have hn' : c₀ = ((-k : ℤ) : ℂ) * x + n + 1 / 2 := by rw [hn]; push_cast; ring
  have hkh := n73d_kh_of hx hn'
  have hk0 : 0 ≤ -k := by
    rw [hkh] at hk
    have : (-1 : ℝ) < (-k : ℤ) := by linarith
    exact_mod_cast (show (-1 : ℤ) < -k by exact_mod_cast this)
  exact hy _ (n73d_E_pow hk0 hn')

/-- `y ∉ q^ℕ` with `κ̂ > −½` gives `w̃P ∉ P^{−2ℕ₀}`. -/
theorem n73d_hs_of (hx : x.im < 0) (hk : -(1 / 2) < n28_kh x c₀)
    (hy : ∀ k : ℕ, -n73e_E c₀ ≠ cexp (2 * π * I * x) ^ k) (n : ℕ) :
    1 + -(n73e_wt x c₀ * n73e_P x) * (n73e_P x ^ 2) ^ n ≠ 0 := by
  intro h
  have hx0 : x ≠ 0 := fun h0 ↦ by simp [h0] at hx
  have h1 : cexp (π * I * (2 * c₀ + 1 + 2 * n) / x) = 1 := by
    rw [n73e_wt, n73e_P, ← pow_mul, ← Complex.exp_nat_mul, ← Complex.exp_add] at h
    rw [show π * I * (2 * c₀ + 1 + 2 * n) / x =
      2 * π * I * c₀ / x + π * I / x + ((2 * n : ℕ) : ℂ) * (π * I / x) by push_cast; ring,
      Complex.exp_add]
    linear_combination -h
  obtain ⟨j, hj⟩ := Complex.exp_eq_one_iff.1 h1
  have hc : c₀ = j * x + ((-n - 1 : ℤ) : ℂ) + 1 / 2 := by
    have hpi : (π : ℂ) * I ≠ 0 := by simp [Real.pi_ne_zero]
    rw [div_eq_iff hx0] at hj
    apply mul_left_cancel₀ hpi
    push_cast
    linear_combination hj / 2
  have hkh := n73d_kh_of hx hc
  have hj0 : 0 ≤ j := by
    rw [hkh] at hk
    have : (-1 : ℝ) < j := by linarith
    exact_mod_cast (show (-1 : ℤ) < j by exact_mod_cast this)
  exact hy _ (n73d_E_pow hj0 hc)

/-- `y ∉ q^ℕ` gives `κ = c₀ + x/2 ∉ Σ(x)` (the poles of `ν_y`). -/
theorem n73d_hP_of (hy : ∀ k : ℕ, -n73e_E c₀ ≠ cexp (2 * π * I * x) ^ k) :
    c₀ + x / 2 ∉ n34_mc_P x := by
  rintro ⟨m, n, h⟩
  have hc : c₀ = ((m : ℤ) : ℂ) * x + ((n : ℤ) : ℂ) + 1 / 2 := by
    push_cast; linear_combination h
  exact hy _ (n73d_E_pow (by positivity) hc)

/-- **Theorem 89** (v88), given Lemma P59. Let `Im x < 0`, `κ̂ > −½` and `y ∉ q^ℕ`, where
`y = −E·q`, `q = e^{2πix}` (so the condition is `−E ∉ q^ℕ₀`). Take an admissible line of the
strip `0` (one exists: `n73e_adm_of_kh`). Suppose `𝒦_y[n_P] = κ·n_Q` off `½ + ℤ + xℤ` and
`c₀ + ½ + ℤ + xℤ` (Lemma P59). Then for every direction `α ∉ ℤ + xℤ`, `μ = e^{2πiα}`,
`ν = e^{2πiα/x}`, and every `a ∉ ½ − α + ℤ + xℤ`:

  `f_μ(e^{2πia}) = ν_y(a)·[J₀ − w̃·I((a₁−1)/b)·g_ν(−T) + w̃P⁻¹T·I(a₁/b)·g_ν(−T/P²)]`

(`n73e_Phi`). Scope: the points `a ∈ ½ − α + ℤ + xℤ`, where both sides have poles, are left out.
The tagged form, with Lemma P59 derived from Lemma P50, is `n73d_theorem89_of_P50`. -/
theorem n73d_theorem89 (hx : x.im < 0) (hk : -(1 / 2) < n28_kh x c₀)
    (hy : ∀ k : ℕ, -n73e_E c₀ ≠ cexp (2 * π * I * x) ^ k) (ha : n34_l_adm x c₀ 0 δ h₀)
    (hK : ∃ κ : ℂ, ∀ a, a ∉ n73d_L x (1 / 2) → a ∉ n73d_L x (c₀ + 1 / 2) →
      n73e_K x c₀ (n73d_nP x c₀) a = κ * n73d_nQ x c₀ (cexp (2 * π * I * a)))
    {α : ℂ} (hα : α ∉ n73d_L x 0) (a : ℂ) (haα : a ∉ n73d_L x (1 / 2 - α)) :
    n73d_f x c₀ (cexp (2 * π * I * α)) (cexp (2 * π * I * a)) =
      n73e_Phi x c₀ δ h₀ (n73d_g x c₀ (cexp (2 * π * I * α / x))) a :=
  n73d_T89_core hx ha (n73d_hP_of hy) (n73d_hE_of hx hk hy) (n73d_hs_of hx hk hy) hK hα a haα

end MockTheta.N73
