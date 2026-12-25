module

public import MockTheta.N61G
public import MockTheta.N54FThm23
public import QSeries.Modular.Gamma0TwoPresentation
import Mathlib.Tactic

/-!
# v30 Theorem 21, the (group) clause: `Ω_g` and `Λ_g` depend only on `g ∈ Γ₀(2)`

`MockTheta.N61G` attaches `Λ_w`, `Ω_w` to words `w` in `T^{±1}`, `γ^{±1}` (`n61_Lw`, `n61_Ow`).
Here we show that they depend only on the matrix of the word, so that the text's `Λ_g`, `Ω_g`
(`g ∈ Γ₀(2)`) are well defined.

* `n69_b_Lw_EE`: along the word of `E₂² = (γT⁻¹)² = −1`, `Λ = diag(1, e^{−2πia}, e^{−2πia})`;
  hence the cocycle `Λ` respects the relations `E₂⁴ = 1` and `E₂²T = TE₂²`;
* `n69_b_Lw_eq`, `n69_b_Ow_eq`: two words with the same matrix give the same `Λ_w`, `Ω_w`
  (the relations and the presentation of `Γ₀(2)`, `QSeries.Modular.gamma0Two_eq_of_gen_eq`);
* `n69_b_Lam`, `n69_b_Om`: `Λ_g`, `Ω_g` for `g ∈ Γ₀(2)`, and their laws (`n69_b_group`);
* `n69_b_theorem21`: Theorem 21 of v30, all clauses.
-/

@[expose] public section

open Complex Matrix Set
open scoped QTheory Real MatrixGroups

noncomputable section

namespace MockTheta.N69

open MockTheta.Z9 MockTheta.N21 MockTheta.N27 MockTheta.N33 MockTheta.N54 MockTheta.N61
  QSeries.Modular

/-! ### `Λ` along the word of `E₂² = −1` -/

/-- `w^{−1/2}·(−1/w)^{−1/2} = −i` for `Im w > 0` (principal branches). -/
lemma n69_b_cpow {w : ℂ} (hw : 0 < w.im) :
    w ^ (-(1 / 2) : ℂ) * (-1 / w) ^ (-(1 / 2) : ℂ) = -I := by
  have hw0 : w ≠ 0 := fun h ↦ by simp [h] at hw
  have hv0 : -1 / w ≠ 0 := div_ne_zero (by norm_num) hw0
  rw [cpow_def_of_ne_zero hw0, cpow_def_of_ne_zero hv0, ← Complex.exp_add, ← add_mul]
  have hinv : (w⁻¹).im < 0 := by
    rw [inv_im]; exact div_neg_of_neg_of_pos (neg_lt_zero.mpr hw) (normSq_pos.mpr hw0)
  have harg : arg (-1 / w) = arg w⁻¹ + π := by
    rw [show (-1 / w) = -w⁻¹ by ring]
    exact arg_neg_eq_arg_add_pi_of_im_neg hinv
  have hargw : arg w ≠ π := by
    intro h
    have := arg_eq_pi_iff.mp h
    linarith [this.2]
  have hlog : log w + log (-1 / w) = π * I := by
    rw [Complex.log, Complex.log, harg, arg_inv, ite_eq_right hargw]
    rw [show ‖-1 / w‖ = ‖w‖⁻¹ by rw [norm_div, norm_neg, norm_one, one_div]]
    rw [Real.log_inv]
    push_cast; ring
  rw [hlog, show (π : ℂ) * I * (-(1 / 2)) = -(π / 2 * I) by ring, Complex.exp_neg,
    Complex.exp_pi_div_two_mul_I]
  simp

/-- `λ(x − 1, a)·λ(−x/(2x − 1), a/(2x − 1)) = i·e^{−2πia}` for `Im x > 0`. -/
lemma n69_b_lam_prod {x : ℂ} (hx : 0 < x.im) (a : ℂ) :
    n54_f_lam (x - 1) a * n54_f_lam (-x / (2 * x - 1)) (a / (2 * x - 1)) =
      I * cexp (-(2 * π * I * a)) := by
  set w := 2 * x - 1 with hw
  have hwi : 0 < w.im := by simp [hw, hx]
  have hw0 : w ≠ 0 := fun h ↦ by simp [h] at hwi
  have h1 : 1 + 2 * (x - 1) = w := by rw [hw]; ring
  have h2 : 1 + 2 * (-x / w) = -1 / w := by field_simp; rw [hw]; ring
  simp only [n54_f_lam, n54_f_xp, n54_f_ap, h1, h2]
  have hc := n69_b_cpow hwi
  have key : ∀ A B C D E F G H K L : ℂ,
      A * cexp B * cexp C * cexp D * cexp E * (F * cexp G * cexp H * cexp K * cexp L) =
        (A * F) * cexp (B + C + D + E + G + H + K + L) := by
    intro A B C D E F G H K L
    simp only [Complex.exp_add]; ring
  rw [key, hc]
  have hexp : π * I / 12 + -(5 * π * I * (x - 1) * ((x - 1) / w) / 6) +
      -(π * I * (a - a / w)) + -(π * I * a * (a / w)) + π * I / 12 +
      -(5 * π * I * (-x / w) * (-x / w / (-1 / w)) / 6) +
      -(π * I * (a / w - a / w / (-1 / w))) + -(π * I * (a / w) * (a / w / (-1 / w))) =
      -(2 * π * I * a) + π * I := by
    field_simp
    rw [hw]; ring
  rw [hexp, Complex.exp_add, Complex.exp_pi_mul_I]
  ring

/-- The word of `E₂² = (γT⁻¹)²`. -/
def n69_b_EE : List (Bool × Bool) := [(false, false), (true, true), (false, false), (true, true)]

lemma n69_b_CT_inv : n54_f_CT ^ (-1 : ℤ) = n54_f_CTi := by
  rw [Matrix.zpow_neg_one]
  exact Matrix.inv_eq_right_inv n54_f_CT_CTi

lemma n69_b_mat (x₁ a₁ x₂ a₂ : ℂ) :
    n54_f_Lam x₂ a₂ * (n54_f_CTi * (n54_f_Lam x₁ a₁ * n54_f_CTi)) =
      !![1, 0, 0; 0, -I * n54_f_lam x₁ a₁ * n54_f_lam x₂ a₂, 0;
        0, 0, -I * n54_f_lam x₁ a₁ * n54_f_lam x₂ a₂] := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [n54_f_Lam, n54_f_CTi, Matrix.mul_apply, Fin.sum_univ_three] <;> ring_nf <;> simp

/-- `Λ` along the word of `E₂²`: `diag(1, e^{−2πia}, e^{−2πia})`. -/
theorem n69_b_Lw_EE {P : ℂ × ℂ} (hP : 0 < P.1.im) :
    n61_Lw n69_b_EE P =
      !![1, 0, 0; 0, cexp (-(2 * π * I * P.2)), 0; 0, 0, cexp (-(2 * π * I * P.2))] := by
  obtain ⟨x, a⟩ := P
  simp only at hP
  have hw0 : 2 * x - 1 ≠ 0 := fun h ↦ by
    have := congrArg Complex.im h; simp at this; linarith
  have hQ2 : n54_f_act (n61_gm (true, true) * (n61_gm (false, false) * n61_gm (true, true)))
      (x, a) = (-x / (2 * x - 1), a / (2 * x - 1)) := by
    simp only [n54_f_act, n54_f_den, n61_gm, Tpow]
    simp [Matrix.mul_apply, Fin.sum_univ_two]
    constructor <;> ring_nf
  have hQ1 : n54_f_act (n61_gm (true, true)) (x, a) = (x - 1, a) := by
    rw [n61_gm, n54_f_act_Tpow]; push_cast; ring_nf
  have hprod := n69_b_lam_prod hP a
  simp only [n69_b_EE, n61_Lw, n61_wm, n61_Lg, n69_b_CT_inv, Matrix.mul_one, hQ2, hQ1]
  rw [n69_b_mat]
  have he : -I * n54_f_lam (x - 1) a * n54_f_lam (-x / (2 * x - 1)) (a / (2 * x - 1)) =
      cexp (-(2 * π * I * a)) := by
    rw [mul_assoc, hprod, ← mul_assoc, neg_mul, I_mul_I]; ring
  rw [he]

/-! ### The cocycle `Λ` as a homomorphism into permutations -/

/-- Points of the upper half-plane together with a `3 × 3` matrix. -/
abbrev n69_b_Y := {P : ℂ × ℂ // 0 < P.1.im} × Matrix (Fin 3) (Fin 3) ℂ

/-- One letter `s`: `(P, M) ↦ (s·P, Λ_s(P)·M)`. -/
def n69_b_step (s : Bool × Bool) (y : n69_b_Y) : n69_b_Y :=
  (⟨n54_f_act (n61_gm s) y.1.1, n61_act_upper _ (n61_det_gm s) y.1.2⟩, n61_Lg s y.1.1 * y.2)

lemma n69_b_gm_inv (b c : Bool) : n61_gm (b, !c) * n61_gm (b, c) = 1 := by
  rcases b with _ | _ <;> rcases c with _ | _ <;>
    ext i j <;> fin_cases i <;> fin_cases j <;> simp [n61_gm, Tpow, Matrix.mul_apply]

lemma n69_b_act_inv (b c : Bool) {P : ℂ × ℂ} (hP : 0 < P.1.im) :
    n54_f_act (n61_gm (b, !c)) (n54_f_act (n61_gm (b, c)) P) = P := by
  rw [← n54_f_act_mul _ _ _ (n54_f_act_upper _ (n61_det_gm _) hP).1, n69_b_gm_inv, n61_act_one]

lemma n69_b_CTi_CT : n54_f_CTi * n54_f_CT = 1 := by
  rw [← Matrix.inv_eq_right_inv n54_f_CT_CTi]; exact Matrix.nonsing_inv_mul _ n54_f_CT_det

lemma n69_b_Lam_unit {Q : ℂ × ℂ} (hQ : 0 < Q.1.im) : IsUnit (n54_f_Lam Q.1 Q.2).det := by
  simp [n54_f_Lam, Matrix.det_fin_three, n61_lam_ne hQ]

lemma n69_b_Lg_inv (b c : Bool) {P : ℂ × ℂ} (hP : 0 < P.1.im) :
    n61_Lg (b, !c) (n54_f_act (n61_gm (b, c)) P) * n61_Lg (b, c) P = 1 := by
  rcases b with _ | _ <;> rcases c with _ | _
  · have h := n69_b_act_inv false false hP
    simp only [Bool.not_false] at h
    simp only [Bool.not_false, n61_Lg]
    rw [h]
    exact Matrix.nonsing_inv_mul _ (n69_b_Lam_unit hP)
  · simp only [Bool.not_true, n61_Lg]
    exact Matrix.mul_nonsing_inv _
      (n69_b_Lam_unit (n61_act_upper _ (n61_det_gm (false, true)) hP))
  · simp only [Bool.not_false, n61_Lg, n69_b_CT_inv, zpow_one]; exact n69_b_CTi_CT
  · simp only [Bool.not_true, n61_Lg, n69_b_CT_inv, zpow_one]; exact n54_f_CT_CTi

lemma n69_b_step_inv (b c : Bool) (y : n69_b_Y) : n69_b_step (b, !c) (n69_b_step (b, c) y) = y := by
  obtain ⟨⟨P, hP⟩, M⟩ := y
  refine Prod.ext (Subtype.ext (n69_b_act_inv b c hP)) ?_
  simp only [n69_b_step]
  rw [← Matrix.mul_assoc, n69_b_Lg_inv b c hP, Matrix.one_mul]

/-- The generator `T` (`b = true`) or `γ` (`b = false`) as a permutation of `n69_b_Y`. -/
def n69_b_perm (b : Bool) : Equiv.Perm n69_b_Y where
  toFun := n69_b_step (b, false)
  invFun := n69_b_step (b, true)
  left_inv y := n69_b_step_inv b false y
  right_inv y := n69_b_step_inv b true y

/-- The cocycle `Λ` as a homomorphism: `true ↦ T`, `false ↦ E₂ = γT⁻¹`. -/
def n69_b_Phi : FreeGroup Bool →* Equiv.Perm n69_b_Y :=
  FreeGroup.lift fun b ↦ if b then n69_b_perm true else n69_b_perm false * (n69_b_perm true)⁻¹

/-- A letter of `MockTheta.N61` in the generators `T`, `E₂`. -/
def n69_b_fl : Bool × Bool → FreeGroup Bool
  | (true, false) => FreeGroup.of true
  | (true, true) => (FreeGroup.of true)⁻¹
  | (false, false) => FreeGroup.of false * FreeGroup.of true
  | (false, true) => (FreeGroup.of false * FreeGroup.of true)⁻¹

/-- A word of `MockTheta.N61` in the generators `T`, `E₂`. -/
def n69_b_fg : List (Bool × Bool) → FreeGroup Bool
  | [] => 1
  | s :: l => n69_b_fl s * n69_b_fg l

lemma n69_b_fg_append (w₁ w₂ : List (Bool × Bool)) :
    n69_b_fg (w₁ ++ w₂) = n69_b_fg w₁ * n69_b_fg w₂ := by
  induction w₁ with
  | nil => simp [n69_b_fg]
  | cons s l ih => rw [List.cons_append, n69_b_fg, n69_b_fg, ih, mul_assoc]

lemma n69_b_Phi_fl (s : Bool × Bool) (y : n69_b_Y) : n69_b_Phi (n69_b_fl s) y = n69_b_step s y := by
  rcases s with ⟨_ | _, _ | _⟩
  · simp [n69_b_Phi, n69_b_fl]; rfl
  · simp only [n69_b_Phi, n69_b_fl, map_inv, map_mul, FreeGroup.lift_apply_of]
    simp only [Bool.false_eq_true, ite_false, ite_true, inv_mul_cancel_right]
    rfl
  · simp [n69_b_Phi, n69_b_fl]; rfl
  · simp [n69_b_Phi, n69_b_fl]; rfl

/-- Along a word: `Φ(w)(P, M) = (w·P, Λ_w(P)·M)`. -/
lemma n69_b_Phi_fg (w : List (Bool × Bool)) (P : {P : ℂ × ℂ // 0 < P.1.im})
    (M : Matrix (Fin 3) (Fin 3) ℂ) :
    ((n69_b_Phi (n69_b_fg w) (P, M)).1 : ℂ × ℂ) = n54_f_act (n61_wm w) P ∧
      (n69_b_Phi (n69_b_fg w) (P, M)).2 = n61_Lw w P * M := by
  induction w with
  | nil => simp [n69_b_fg, n61_wm, n61_act_one, n61_Lw]
  | cons s l ih =>
    rw [n69_b_fg, map_mul, Equiv.Perm.mul_apply, n69_b_Phi_fl]
    obtain ⟨h1, h2⟩ := ih
    refine ⟨?_, ?_⟩
    · simp only [n69_b_step]; rw [h1, n61_act_cons s l P.2]
    · simp only [n69_b_step]; rw [h2, h1, n61_Lw, Matrix.mul_assoc]

lemma n69_b_gen_fl (s : Bool × Bool) :
    ((gamma0TwoGen (n69_b_fl s) : SL(2, ℤ)) : Matrix (Fin 2) (Fin 2) ℤ) = n61_gm s := by
  have hT : ((ModularGroup.T : SL(2, ℤ)) : Matrix (Fin 2) (Fin 2) ℤ) = !![1, 1; 0, 1] :=
    ModularGroup.coe_T
  have hE : ((gamma0TwoE : SL(2, ℤ)) : Matrix (Fin 2) (Fin 2) ℤ) = !![1, -1; 2, -1] := rfl
  rcases s with ⟨_ | _, _ | _⟩
  · simp only [n69_b_fl, map_mul, gamma0TwoGen, FreeGroup.lift_apply_of]
    simp only [Bool.false_eq_true, ite_false, ite_true, Matrix.SpecialLinearGroup.coe_mul, hT, hE]
    ext i j; fin_cases i <;> fin_cases j <;> simp [n61_gm, Matrix.mul_apply]
  · simp only [n69_b_fl, map_inv, map_mul, gamma0TwoGen, FreeGroup.lift_apply_of]
    simp only [Bool.false_eq_true, ite_false, ite_true, Matrix.SpecialLinearGroup.coe_inv,
      Matrix.SpecialLinearGroup.coe_mul, hT, hE, Matrix.adjugate_fin_two]
    ext i j; fin_cases i <;> fin_cases j <;> simp [n61_gm, Matrix.mul_apply]
  · simp only [n69_b_fl, gamma0TwoGen, FreeGroup.lift_apply_of, ite_true, hT]
    ext i j; fin_cases i <;> fin_cases j <;> simp [n61_gm, Tpow]
  · simp only [n69_b_fl, map_inv, gamma0TwoGen, FreeGroup.lift_apply_of, ite_true,
      Matrix.SpecialLinearGroup.coe_inv, hT, Matrix.adjugate_fin_two]
    ext i j; fin_cases i <;> fin_cases j <;> simp [n61_gm, Tpow]

lemma n69_b_gen_fg (w : List (Bool × Bool)) :
    ((gamma0TwoGen (n69_b_fg w) : SL(2, ℤ)) : Matrix (Fin 2) (Fin 2) ℤ) = n61_wm w := by
  induction w with
  | nil => simp [n69_b_fg, n61_wm]
  | cons s l ih =>
    rw [n69_b_fg, map_mul, Matrix.SpecialLinearGroup.coe_mul, ih, n69_b_gen_fl, n61_wm]

/-! ### The relations `E₂⁴ = 1` and `E₂²T = TE₂²` for `Λ` -/

lemma n69_b_fg_EE : n69_b_fg n69_b_EE = FreeGroup.of false ^ 2 := by
  simp only [n69_b_EE, n69_b_fg, n69_b_fl, sq]; group

lemma n69_b_wm_EE : n61_wm n69_b_EE = -1 := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [n69_b_EE, n61_wm, n61_gm, Tpow, Matrix.mul_apply]

lemma n69_b_perm_ext {σ τ : Equiv.Perm n69_b_Y}
    (h : ∀ P : {P : ℂ × ℂ // 0 < P.1.im}, ∀ M, σ (P, M) = τ (P, M)) : σ = τ := by
  ext1 y; obtain ⟨P, M⟩ := y; exact h P M

lemma n69_b_Phi_ext {u v : FreeGroup Bool} {w₁ w₂ : List (Bool × Bool)} (hu : u = n69_b_fg w₁)
    (hv : v = n69_b_fg w₂) (hm : n61_wm w₁ = n61_wm w₂)
    (hL : ∀ P : ℂ × ℂ, 0 < P.1.im → n61_Lw w₁ P = n61_Lw w₂ P) : n69_b_Phi u = n69_b_Phi v := by
  subst hu hv
  refine n69_b_perm_ext fun P M ↦ ?_
  obtain ⟨a1, a2⟩ := n69_b_Phi_fg w₁ P M
  obtain ⟨b1, b2⟩ := n69_b_Phi_fg w₂ P M
  refine Prod.ext (Subtype.ext (by rw [a1, b1, hm])) (by rw [a2, b2, hL P P.2])

lemma n69_b_rel4 : n69_b_Phi (FreeGroup.of false) ^ 4 = 1 := by
  rw [← map_pow, ← map_one n69_b_Phi]
  refine n69_b_Phi_ext (w₁ := n69_b_EE ++ n69_b_EE) (w₂ := []) ?_ rfl ?_ ?_
  · rw [n69_b_fg_append, n69_b_fg_EE]; group
  · rw [n61_wm_append, n69_b_wm_EE]; simp [n61_wm]
  · intro P hP
    rw [(n61_word_cocycle n69_b_EE n69_b_EE hP).2, n69_b_wm_EE, n61_act_neg_one,
      n69_b_Lw_EE hP, n69_b_Lw_EE (by simpa using hP)]
    ext i j
    fin_cases i <;> fin_cases j <;> simp [n61_Lw, Matrix.mul_apply, Fin.sum_univ_three,
      ← Complex.exp_add]

lemma n69_b_relC :
    Commute (n69_b_Phi (FreeGroup.of false) ^ 2) (n69_b_Phi (FreeGroup.of true)) := by
  change _ * _ = _ * _
  rw [← map_pow, ← map_mul, ← map_mul]
  refine n69_b_Phi_ext (w₁ := n69_b_EE ++ [(true, false)]) (w₂ := [(true, false)] ++ n69_b_EE)
    ?_ ?_ ?_ ?_
  · rw [n69_b_fg_append, n69_b_fg_EE]; simp [n69_b_fg, n69_b_fl]
  · rw [n69_b_fg_append, n69_b_fg_EE]; simp [n69_b_fg, n69_b_fl]
  · rw [n61_wm_append, n61_wm_append, n69_b_wm_EE]; simp
  · intro P hP
    have hT : n54_f_act (n61_wm [(true, false)]) P = (P.1 + 1, P.2) := by
      simp [n61_wm, n61_gm, n54_f_act_Tpow]
    have hTi : 0 < (P.1 + 1).im := by simpa using hP
    rw [(n61_word_cocycle n69_b_EE [(true, false)] hP).2,
      (n61_word_cocycle [(true, false)] n69_b_EE hP).2, hT,
      n69_b_Lw_EE (P := (P.1 + 1, P.2)) hTi, n69_b_Lw_EE hP]
    simp only [n61_Lw, n61_Lg, zpow_one, Matrix.mul_one]
    ext i j
    fin_cases i <;> fin_cases j <;> simp [n54_f_CT, Matrix.mul_apply, Fin.sum_univ_three] <;> ring

/-! ### `Λ_w` and `Ω_w` depend only on the matrix of `w` -/

/-- Two words with the same matrix give the same `Λ_w`. -/
theorem n69_b_Lw_eq {w₁ w₂ : List (Bool × Bool)} (h : n61_wm w₁ = n61_wm w₂) {P : ℂ × ℂ}
    (hP : 0 < P.1.im) : n61_Lw w₁ P = n61_Lw w₂ P := by
  have hgen : gamma0TwoGen (n69_b_fg w₁) = gamma0TwoGen (n69_b_fg w₂) := by
    ext1; rw [n69_b_gen_fg, n69_b_gen_fg, h]
  have := gamma0Two_eq_of_gen_eq n69_b_Phi n69_b_rel4 n69_b_relC hgen
  have h1 := (n69_b_Phi_fg w₁ ⟨P, hP⟩ 1).2
  have h2 := (n69_b_Phi_fg w₂ ⟨P, hP⟩ 1).2
  rw [this, h2, Matrix.mul_one] at h1
  simpa using h1.symm

/-- Two words with the same matrix give the same `Ω_w`. -/
theorem n69_b_Ow_eq {w₁ w₂ : List (Bool × Bool)} (h : n61_wm w₁ = n61_wm w₂) {P : ℂ × ℂ}
    (hP : 0 < P.1.im) : n61_Ow w₁ P = n61_Ow w₂ P := by
  have f1 := n61_word_frame w₁ hP
  have f2 := n61_word_frame w₂ hP
  rw [h, f2, n69_b_Lw_eq h hP] at f1
  have hdet := n54_f_Jq_det_ne (n61_act_upper _ (n61_det_wm w₂) hP)
    (n54_f_act (n61_wm w₂) P).2
  rw [f2, Matrix.det_mul, Matrix.det_mul] at hdet
  have hu : IsUnit (n61_Lw w₂ P * n27_d_Jq P.1 P.2).det := by
    rw [Matrix.det_mul]
    exact (mul_ne_zero (left_ne_zero_of_mul (left_ne_zero_of_mul hdet))
      (right_ne_zero_of_mul (left_ne_zero_of_mul hdet))).isUnit
  set L := n61_Lw w₂ P * n27_d_Jq P.1 P.2
  have f3 : L * n61_Ow w₁ P = L * n61_Ow w₂ P := by
    simp only [L, Matrix.mul_assoc] at f1 ⊢; exact f1.symm
  have := congrArg (fun M ↦ L⁻¹ * M) f3
  simp only [← Matrix.mul_assoc, Matrix.nonsing_inv_mul _ hu, Matrix.one_mul] at this
  exact this

/-! ### `Λ_g` and `Ω_g` for `g ∈ Γ₀(2)` -/

/-- A word for `g` (chosen; `[]` if there is none). -/
def n69_b_word (g : Matrix (Fin 2) (Fin 2) ℤ) : List (Bool × Bool) :=
  open Classical in if h : ∃ w, n61_wm w = g then h.choose else []

/-- `Λ_g(P)`: `Λ_w(P)` for any word `w` of `g` (`n69_b_Lam_word`). -/
def n69_b_Lam (g : Matrix (Fin 2) (Fin 2) ℤ) (P : ℂ × ℂ) : Matrix (Fin 3) (Fin 3) ℂ :=
  n61_Lw (n69_b_word g) P

/-- `Ω_g(P)`: `Ω_w(P)` for any word `w` of `g` (`n69_b_Om_word`). -/
def n69_b_Om (g : Matrix (Fin 2) (Fin 2) ℤ) (P : ℂ × ℂ) : Matrix (Fin 3) (Fin 3) ℂ :=
  n61_Ow (n69_b_word g) P

lemma n69_b_wm_word (w : List (Bool × Bool)) : n61_wm (n69_b_word (n61_wm w)) = n61_wm w := by
  have h : ∃ v, n61_wm v = n61_wm w := ⟨w, rfl⟩
  rw [n69_b_word, dite_eq_left h]; exact h.choose_spec

theorem n69_b_Lam_word (w : List (Bool × Bool)) {P : ℂ × ℂ} (hP : 0 < P.1.im) :
    n69_b_Lam (n61_wm w) P = n61_Lw w P := n69_b_Lw_eq (n69_b_wm_word w) hP

theorem n69_b_Om_word (w : List (Bool × Bool)) {P : ℂ × ℂ} (hP : 0 < P.1.im) :
    n69_b_Om (n61_wm w) P = n61_Ow w P := n69_b_Ow_eq (n69_b_wm_word w) hP

/-- `𝐉(g·P) = Λ_g(P)·𝐉(P)·Ω_g(P)`, `Λ_g` of block form, for `g ∈ Γ₀(2)`. -/
theorem n69_b_frame {g : Matrix (Fin 2) (Fin 2) ℤ} (hg : g.det = 1) (hc : Even (g 1 0))
    {P : ℂ × ℂ} (hP : 0 < P.1.im) :
    n27_d_Jq (n54_f_act g P).1 (n54_f_act g P).2 = n69_b_Lam g P * n27_d_Jq P.1 P.2 * n69_b_Om g P ∧
      n54_f_Blk (n69_b_Lam g P) := by
  obtain ⟨w, rfl⟩ := n61_generate g hg hc
  rw [n69_b_Lam_word w hP, n69_b_Om_word w hP]
  exact ⟨n61_word_frame w hP, n61_Blk_Lw w hP⟩

/-- The cocycle rule for `g₁, g₂ ∈ Γ₀(2)`. -/
theorem n69_b_cocycle {g₁ g₂ : Matrix (Fin 2) (Fin 2) ℤ} (hg₁ : g₁.det = 1) (hc₁ : Even (g₁ 1 0))
    (hg₂ : g₂.det = 1) (hc₂ : Even (g₂ 1 0)) {P : ℂ × ℂ} (hP : 0 < P.1.im) :
    n69_b_Om (g₁ * g₂) P = n69_b_Om g₂ P * n69_b_Om g₁ (n54_f_act g₂ P) ∧
      n69_b_Lam (g₁ * g₂) P = n69_b_Lam g₁ (n54_f_act g₂ P) * n69_b_Lam g₂ P := by
  obtain ⟨w₁, rfl⟩ := n61_generate g₁ hg₁ hc₁
  obtain ⟨w₂, rfl⟩ := n61_generate g₂ hg₂ hc₂
  have hP' := n61_act_upper _ (n61_det_wm w₂) hP
  rw [← n61_wm_append, n69_b_Om_word _ hP, n69_b_Om_word _ hP, n69_b_Om_word _ hP',
    n69_b_Lam_word _ hP, n69_b_Lam_word _ hP, n69_b_Lam_word _ hP']
  exact n61_word_cocycle w₁ w₂ hP

/-- `Ω_g` is holomorphic in `(x, a)` on `Im x > 0`, entry by entry. -/
theorem n69_b_Om_holo (g : Matrix (Fin 2) (Fin 2) ℤ) (i j : Fin 3) :
    DifferentiableOn ℂ (fun P ↦ n69_b_Om g P i j) {P : ℂ × ℂ | 0 < P.1.im} :=
  n61_word_holo _ i j

/-- `Ω_T = 1`, `Ω_γ(P) = 𝐒(P)⁻¹·𝐒(γ·P)`, `Λ_T = C_T`, `Λ_γ(P) = Λ(P)`, and for `−1`:
`Λ_{−1}(P) = diag(1, e^{−2πia}, e^{−2πia})`. -/
theorem n69_b_gens {P : ℂ × ℂ} (hP : 0 < P.1.im) :
    n69_b_Om (Tpow 1) P = 1 ∧ n69_b_Lam (Tpow 1) P = n54_f_CT ∧
    n69_b_Om !![1, 0; 2, 1] P =
      (n33_S P.1 P.2)⁻¹ * n33_S (n54_f_xp P.1) (n54_f_ap P.1 P.2) ∧
    n69_b_Lam !![1, 0; 2, 1] P = n54_f_Lam P.1 P.2 ∧
    n69_b_Lam (-1) P =
      !![1, 0, 0; 0, cexp (-(2 * π * I * P.2)), 0; 0, 0, cexp (-(2 * π * I * P.2))] := by
  have hT : Tpow 1 = n61_wm [(true, false)] := by simp [n61_wm, n61_gm]
  have hγ : !![(1 : ℤ), 0; 2, 1] = n61_wm [(false, false)] := by simp [n61_wm, n61_gm]
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · rw [hT, n69_b_Om_word _ hP]; simp [n61_Ow, n61_Og]
  · rw [hT, n69_b_Lam_word _ hP]; simp [n61_Lw, n61_Lg]
  · rw [hγ, n69_b_Om_word _ hP]
    simp [n61_Ow, n61_Og, n61_wm, n61_act_one, n61_act_gamma]
  · rw [hγ, n69_b_Lam_word _ hP]; simp [n61_Lw, n61_Lg, n61_wm, n61_act_one]
  · rw [← n69_b_wm_EE, n69_b_Lam_word _ hP, n69_b_Lw_EE hP]

/-! ### Theorem 21, all clauses -/

/-- **Theorem 21** of v30. Let `Im x > 0`, `a ∈ ℂ`.
(T) `𝐉(a; x + 1) = C_T·𝐉(a; x)`. (γ) With `x′ = x/(1 + 2x)`, `a′ = a/(1 + 2x)`:
`𝐉(a′; x′) = Λ(a, x)·𝐉(a; x)·Ω_γ(a, x)`, `Ω_γ = 𝐒(a, x)⁻¹·𝐒(a′, x′)`, `Λ = diag(1, λ, −λ)`,
`λ = δ(a, x)/δ(a′, x′)`. (continuation) `Ω_γ` is holomorphic in `(a, x)` for
`x ∈ ℂ \ (−∞, 0]`. (group) `T` and `γ` generate `Γ₀(2)`; for every `g ∈ Γ₀(2)` there are
`Λ_g`, `Ω_g` with `𝐉(g·P) = Λ_g(P)·𝐉(P)·Ω_g(P)`, `Λ_g` of block form `diag(1, 2 × 2)`, `Ω_g`
holomorphic, `Ω_T = 1`, `Ω_γ` as above, and `Ω_{g₁g₂}(P) = Ω_{g₂}(P)·Ω_{g₁}(g₂·P)`; each
`Ω_g` is the product of the matrices `𝐒^{±1}` along any word for `g`.

Scope: points `P = (x, a)` with `g·P = ((Ax + B)/(Cx + D), a/(Cx + D))`; `𝐉 = n27_d_Jq`,
`𝐒 = n33_S`, `δ = n27_d_del`, `C_T = n54_f_CT`, `Λ = n54_f_Lam`; `λ = δ/δ′` is stated as
`δ = λ·δ′`. `Λ_g = n69_b_Lam g`, `Ω_g = n69_b_Om g` are `Λ_w`, `Ω_w` (`n61_Lw`, `n61_Ow`: products
of `C_T^{±1}`, `Λ^{±1}`, resp. `𝐒(Q)⁻¹·𝐒(γ^{±1}·Q)` along the orbit) of a chosen word `w` for
`g`, and every word for `g` gives the same matrices (via the relations `E₂⁴ = 1`, `E₂²T = TE₂²`
of `Γ₀(2)`, `E₂ = γT⁻¹`). Text error: `T`, `γ` generate `Γ₀(2)` itself, not only
`Γ₀(2)/{±1}`, and this is needed: `−1 = (γT⁻¹)²` acts by `a ↦ −a` with
`Λ_{−1} = diag(1, e^{−2πia}, e^{−2πia}) ≠ 1`, so `Ω_g` is a function on `Γ₀(2)`, not on
`Γ₀(2)/{±1}`. "`Λ_g` elementary" is read as this product formula.
[formalises: v30 Theorem 21] -/
theorem n69_b_theorem21 :
    ((∀ x a : ℂ, 0 < x.im → n27_d_Jq (x + 1) a = n54_f_CT * n27_d_Jq x a) ∧
    (∀ x a : ℂ, 0 < x.im →
      n27_d_Jq (x / (1 + 2 * x)) (a / (1 + 2 * x)) = n54_f_Lam x a * n27_d_Jq x a *
        ((n33_S x a)⁻¹ * n33_S (x / (1 + 2 * x)) (a / (1 + 2 * x))) ∧
      n27_d_del x a = n54_f_lam x a * n27_d_del (x / (1 + 2 * x)) (a / (1 + 2 * x))) ∧
    (∀ i j : Fin 3, DifferentiableOn ℂ (fun p : ℂ × ℂ ↦
      ((n33_S p.2 p.1)⁻¹ * n33_S (p.2 / (1 + 2 * p.2)) (p.1 / (1 + 2 * p.2))) i j)
        (univ ×ˢ slitPlane))) ∧
    (∀ g : Matrix (Fin 2) (Fin 2) ℤ, g.det = 1 → Even (g 1 0) → ∃ w, n61_wm w = g) ∧
    n61_wm [(false, false), (true, true), (false, false), (true, true)] = -1 ∧
    (∀ P : ℂ × ℂ, n54_f_act (-1) P = (P.1, -P.2)) ∧
    (∀ g : Matrix (Fin 2) (Fin 2) ℤ, g.det = 1 → Even (g 1 0) → ∀ P : ℂ × ℂ, 0 < P.1.im →
      n27_d_Jq (n54_f_act g P).1 (n54_f_act g P).2 =
        n69_b_Lam g P * n27_d_Jq P.1 P.2 * n69_b_Om g P ∧ n54_f_Blk (n69_b_Lam g P)) ∧
    (∀ g : Matrix (Fin 2) (Fin 2) ℤ, ∀ i j : Fin 3,
      DifferentiableOn ℂ (fun P ↦ n69_b_Om g P i j) {P : ℂ × ℂ | 0 < P.1.im}) ∧
    (∀ P : ℂ × ℂ, 0 < P.1.im → n69_b_Om (Tpow 1) P = 1 ∧
      n69_b_Om !![1, 0; 2, 1] P = (n33_S P.1 P.2)⁻¹ * n33_S (n54_f_xp P.1) (n54_f_ap P.1 P.2) ∧
      n69_b_Lam (-1) P =
        !![1, 0, 0; 0, cexp (-(2 * π * I * P.2)), 0; 0, 0, cexp (-(2 * π * I * P.2))]) ∧
    (∀ g₁ g₂ : Matrix (Fin 2) (Fin 2) ℤ, g₁.det = 1 → Even (g₁ 1 0) → g₂.det = 1 →
      Even (g₂ 1 0) → ∀ P : ℂ × ℂ, 0 < P.1.im →
        n69_b_Om (g₁ * g₂) P = n69_b_Om g₂ P * n69_b_Om g₁ (n54_f_act g₂ P)) ∧
    (∀ w : List (Bool × Bool), ∀ P : ℂ × ℂ, 0 < P.1.im →
      n69_b_Om (n61_wm w) P = n61_Ow w P ∧ n69_b_Lam (n61_wm w) P = n61_Lw w P) := by
  refine ⟨n54_f_theorem21, n61_generate, ?_, n61_act_neg_one,
    fun g hg hc P hP ↦ n69_b_frame hg hc hP, n69_b_Om_holo, fun P hP ↦ ?_,
    fun g₁ g₂ h₁ c₁ h₂ c₂ P hP ↦ (n69_b_cocycle h₁ c₁ h₂ c₂ hP).1,
    fun w P hP ↦ ⟨n69_b_Om_word w hP, n69_b_Lam_word w hP⟩⟩
  · exact n69_b_wm_EE
  · obtain ⟨h1, -, h3, -, h5⟩ := n69_b_gens hP
    exact ⟨h1, h3, h5⟩

end MockTheta.N69
