module

public import MockTheta.N73DP59
import Mathlib.Tactic

/-!
# Lemma P50 of v83: the flat solutions and the regularised functions

Notation of `MockTheta.N73DP59`.

* `n73d_rho_rel`: `ρ_B(u) − ρ_B(uB) + uB·ρ_B(uB²) = 0`;
* `n73d_flat_eq`: the flat solution `n(w) = ρ_B(−s/w)/j(−w; B)` solves
  `n(w) = (w/B)·n(w/B) + s·(w/B²)·n(w/B²)` (the first step of the proof of Lemma P50 of v83,
  with the factor `sʲ` of v88);
* `n73d_KE_eq`: `𝒦ᴱ_y[n]` has period `1` and `L_E·𝒦ᴱ_y[n] = 0` for such `n` (as Lemma P57 (c));
* `n73d_JA`: `j(−z; Q)` as a function of `a`, its shifts;
* `n73d_Yh`, `n73d_Zh`: the entire functions `j(−z; Q)·𝒦ᴱ_0[n⁰_P]` and `j(−z; Q)·n⁰_Q`
  (`c₀ = 0`), written without denominators that vanish.
-/

@[expose] public section

open Complex Set Filter Topology
open scoped Real QTheory

noncomputable section

namespace MockTheta.N73

open MockTheta.N20 MockTheta.N23 MockTheta.N27 MockTheta.N28 MockTheta.N33 MockTheta.N34
  MockTheta.N39 MockTheta.Z9 QSeries.AppellLerch

variable {x c₀ : ℂ}

/-! ### The flat solutions -/

lemma n73d_p50_poch_ne {B : ℂ} (hB : ‖B‖ < 1) (j : ℕ) : qPochhammer B B j ≠ 0 := by
  induction j with
  | zero => simp [qPochhammer]
  | succ j ih =>
    rw [qPochhammer_succ']
    refine mul_ne_zero ih fun h ↦ ?_
    have h1 : B * B ^ j = 1 := by linear_combination -h
    have h2 : ‖B * B ^ j‖ < 1 := by
      rw [← pow_succ']
      rw [norm_pow]; exact pow_lt_one₀ (norm_nonneg _) hB (Nat.succ_ne_zero _)
    rw [h1, norm_one] at h2
    exact lt_irrefl _ h2

/-- `ρ_B(u) − ρ_B(uB) + uB·ρ_B(uB²) = 0`. -/
theorem n73d_rho_rel {B : ℂ} (hB0 : B ≠ 0) (hB : ‖B‖ < 1) (u : ℂ) :
    n20_rho B u - n20_rho B (u * B) + u * B * n20_rho B (u * B ^ 2) = 0 := by
  have h1 := (n20c_hasSum_rho hB0 hB u).sub (n20c_hasSum_rho hB0 hB (u * B))
  have h2 := (n20c_hasSum_rho hB0 hB (u * B ^ 2)).mul_left (-(u * B))
  have h3 : HasSum (fun j : ℕ ↦ (-1) ^ (j + 1) * B ^ ((j + 1) ^ 2) * u ^ (j + 1) /
      qPochhammer B B (j + 1) - (-1) ^ (j + 1) * B ^ ((j + 1) ^ 2) * (u * B) ^ (j + 1) /
      qPochhammer B B (j + 1)) (-(u * B) * n20_rho B (u * B ^ 2)) := by
    convert h2 using 1
    funext j
    have hp := n73d_p50_poch_ne hB j
    have hp1 : 1 - B * B ^ j ≠ 0 := by
      intro h; have := n73d_p50_poch_ne hB (j + 1); rw [qPochhammer_succ', h, mul_zero] at this
      exact this rfl
    rw [qPochhammer_succ']
    field_simp
    ring
  have h4 := (hasSum_nat_add_iff' 1).2 h1
  simp only [Finset.range_one, Finset.sum_singleton, pow_zero, mul_one, sub_self,
    sub_zero] at h4
  have := h4.unique h3
  linear_combination this

/-- The flat solution `n(w) = ρ_B(−s/w)/j(−w; B)`. -/
def n73d_flat (B s w : ℂ) : ℂ := n20_rho B (-s / w) / jTheta B (-w)

/-- The flat solution solves the homogeneous equation of the member `(B, s)`. -/
theorem n73d_flat_eq {B s : ℂ} (hB0 : B ≠ 0) (hB : ‖B‖ < 1) {w : ℂ} (hw : w ≠ 0) :
    n73d_flat B s w = 0 + w / B * n73d_flat B s (w / B) +
      s * (w / B ^ 2) * n73d_flat B s (w / B ^ 2) := by
  have j1 : jTheta B (-(w / B)) = w / B * jTheta B (-w) := by
    rw [show -(w / B) = -w / B by ring, n73d_j_div hB0 hB (neg_ne_zero.2 hw)]; ring
  have j2 : jTheta B (-(w / B ^ 2)) = w / B ^ 2 * (w / B * jTheta B (-w)) := by
    rw [show -(w / B ^ 2) = -(w / B) / B by ring,
      n73d_j_div hB0 hB (neg_ne_zero.2 (div_ne_zero hw hB0)), j1]; ring
  have r1 : -s / (w / B) = -s / w * B := by field_simp
  have r2 : -s / (w / B ^ 2) = -s / w * B ^ 2 := by field_simp
  have hr := n73d_rho_rel hB0 hB (-s / w)
  unfold n73d_flat
  rw [j1, j2, r1, r2]
  by_cases hJ : jTheta B (-w) = 0
  · simp [hJ]
  set u := -s / w with hu
  have hs : s = -(u * w) := by rw [hu]; field_simp
  clear_value u
  subst hs
  have hr' := n73d_rho_rel hB0 hB u
  rw [mul_comm u B, mul_comm u (B ^ 2)] at hr'
  field_simp
  linear_combination hr'

lemma n73d_nP_flat (x c₀ : ℂ) :
    n73d_nP x c₀ = n73d_flat (n73e_P x ^ 2) (-(n73e_wt x c₀ * n73e_P x)) := by
  funext w; unfold n73d_nP n73d_flat; rw [neg_neg]

lemma n73d_nQ_flat (x c₀ : ℂ) : n73d_nQ x c₀ = n73d_flat (n73e_Q x) (n73e_E c₀) := rfl

/-- `n_P` solves `(E_{P², −w̃P})` without the `1`. -/
theorem n73d_nP_eq (hx : x.im < 0) {w : ℂ} (hw : w ≠ 0) :
    n73d_nP x c₀ w = 0 + w / n73e_P x ^ 2 * n73d_nP x c₀ (w / n73e_P x ^ 2) +
      -(n73e_wt x c₀ * n73e_P x) * (w / (n73e_P x ^ 2) ^ 2) *
        n73d_nP x c₀ (w / (n73e_P x ^ 2) ^ 2) := by
  rw [n73d_nP_flat]; exact n73d_flat_eq (n73d_P2_ne x) (n73d_norm_P2 hx) hw

/-- `L_E·n_Q = 0` in the variable `a`. -/
theorem n73d_LE_nQ (hx : x.im < 0) (a : ℂ) :
    n73e_LE x c₀ (fun a ↦ n73d_nQ x c₀ (cexp (2 * π * I * a))) a = 0 := by
  have h := n73d_flat_eq (s := n73e_E c₀) (n73d_eQ_ne x) (n73d_norm_Q hx)
    (Complex.exp_ne_zero (2 * π * I * a))
  unfold n73e_LE
  beta_reduce
  rw [n73d_nQ_flat, n73d_exp_add_x, n73d_exp_add_two_x]
  linear_combination h

/-! ### `𝒦ᴱ` -/

/-- `𝒦ᴱ_y[n]` has period `1` and `L_E·𝒦ᴱ_y[n] = 0` if `n` solves `(E_{P², −w̃P})` without the
`1`. -/
theorem n73d_KE_eq (hx : x ∈ slitPlane) {n : ℂ → ℂ}
    (hn : ∀ w : ℂ, w ≠ 0 → n w = 0 + w / n73e_P x ^ 2 * n (w / n73e_P x ^ 2) +
      -(n73e_wt x c₀ * n73e_P x) * (w / (n73e_P x ^ 2) ^ 2) * n (w / (n73e_P x ^ 2) ^ 2))
    (a : ℂ) :
    n73d_KE x c₀ n (a + 1) = n73d_KE x c₀ n a ∧ n73e_LE x c₀ (n73d_KE x c₀ n) a = 0 := by
  have hx0 := slitPlane_ne_zero hx
  have hP0 := n73e_P_ne (x := x)
  constructor
  · have h2 := n73e_bE2 (c₀ := c₀) hx a
    have h3 := n73e_bE3 (x := x) (c₀ := c₀) a
    have he := n73e_eq_at 0 hn a
    unfold n73d_KE
    rw [n73e_T_add_one, neg_div, mul_div_assoc, div_self (pow_ne_zero 2 hP0), mul_one]
    linear_combination n (-n73e_T x a) * h2 + n (-n73e_T x a / n73e_P x ^ 2) * h3 +
      n73e_i0E x c₀ (a + 1) * he
  · have hi0 := n73e_LE_i0E (c₀ := c₀) hx a
    have hi1 := n73e_LE_i1E (c₀ := c₀) hx a
    have hT1 := n73e_T_add_x hx0 a
    have hT2 : n73e_T x (a + 2 * x) = n73e_T x a := by
      rw [show a + 2 * x = a + x + x by ring, n73e_T_add_x hx0, hT1]
    unfold n73e_LE at hi0 hi1 ⊢
    unfold n73d_KE
    rw [hT1, hT2]
    linear_combination n (-n73e_T x a) * hi0 + n (-n73e_T x a / n73e_P x ^ 2) * hi1

/-! ### `j(−z; Q)` -/

/-- `j(−z; Q)`, `z = e^{2πia}`. -/
def n73d_JA (x a : ℂ) : ℂ := jTheta (n73e_Q x) (-cexp (2 * π * I * a))

lemma n73d_JA_add_one (x a : ℂ) : n73d_JA x (a + 1) = n73d_JA x a := by
  rw [n73d_JA, n73d_JA, n73d_exp_add_one]

lemma n73d_JA_add_x (hx : x.im < 0) (a : ℂ) :
    n73d_JA x (a + x) = cexp (2 * π * I * a) / n73e_Q x * n73d_JA x a := by
  rw [n73d_JA, n73d_JA, n73d_exp_add_x, show -(cexp (2 * π * I * a) / n73e_Q x) =
    -cexp (2 * π * I * a) / n73e_Q x by ring,
    n73d_j_div (n73d_eQ_ne x) (n73d_norm_Q hx) (neg_ne_zero.2 (Complex.exp_ne_zero _))]
  ring

lemma n73d_JA_add_two_x (hx : x.im < 0) (a : ℂ) :
    n73d_JA x (a + 2 * x) =
      cexp (2 * π * I * a) / n73e_Q x ^ 2 * (cexp (2 * π * I * a) / n73e_Q x * n73d_JA x a) := by
  rw [show a + 2 * x = a + x + x by ring, n73d_JA_add_x hx, n73d_JA_add_x hx, n73d_exp_add_x]
  rw [div_div, ← pow_two]

lemma n73d_JA_ne (hx : x.im < 0) {a : ℂ} (ha : a ∉ n73d_L x (1 / 2)) : n73d_JA x a ≠ 0 := by
  have := n73d_jQ_ne hx (β := 0) (a := a) (by simpa using ha); simpa [n73d_JA] using this

lemma n73d_JA_zero (hx : x.im < 0) {a : ℂ} (h : n73d_JA x a = 0) : a ∈ n73d_L x (1 / 2) := by
  by_contra ha; exact n73d_JA_ne hx ha h

lemma n73d_JA_diff (hx : x.im < 0) : Differentiable ℂ (n73d_JA x) := fun a ↦
  (differentiableAt_jTheta (n73d_norm_Q hx) (neg_ne_zero.2 (Complex.exp_ne_zero _))).comp a
    (by fun_prop)

/-- The zeros of `j(−z; Q)` in `a` are simple. -/
lemma n73d_JA_deriv (hx : x.im < 0) {a : ℂ} (h : n73d_JA x a = 0) :
    deriv (n73d_JA x) a ≠ 0 := by
  have hQ := n73d_norm_Q hx
  have hQ0 := n73d_eQ_ne x
  have hz : -cexp (2 * π * I * a) ≠ 0 := neg_ne_zero.2 (Complex.exp_ne_zero _)
  obtain ⟨k, hk⟩ := (jTheta_eq_zero_iff hQ0 hQ hz).1 h
  have hd1 : HasDerivAt (fun a : ℂ ↦ -cexp (2 * π * I * a))
      (-(cexp (2 * π * I * a) * (2 * π * I))) a := by
    have := ((hasDerivAt_id a).const_mul (2 * π * I)).cexp.neg
    simp only [id_eq, mul_one] at this
    exact this
  have hd2 := (differentiableAt_jTheta hQ hz).hasDerivAt
  have hd := hd2.comp a hd1
  rw [show n73d_JA x = jTheta (n73e_Q x) ∘ fun a : ℂ ↦ -cexp (2 * π * I * a) from rfl, hd.deriv]
  refine mul_ne_zero ?_ (neg_ne_zero.2 (mul_ne_zero (Complex.exp_ne_zero _) (by
    simp [Real.pi_ne_zero])))
  rw [hk]; exact deriv_jTheta_zpow_ne_zero hQ0 hQ k

end MockTheta.N73
