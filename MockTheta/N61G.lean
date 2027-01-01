module

public import MockTheta.N54FThm24
public import MockTheta.N54FThm21
import Mathlib.Tactic

/-!
# v30 Theorem 21, the (group) clause: frames along words in `T^{±1}`, `γ^{±1}`

Points are `P = (x, a)` and `g = (A B; C D)` acts by `g·(x, a) = ((Ax + B)/(Cx + D), a/(Cx + D))`
(`N54.n54_f_act`), as in `MockTheta.N54FThm24`. The generators are `T = (1 1; 0 1)`,
`γ = (1 0; 2 1)` and their inverses; a word is a list of generators, `s :: l` meaning `s·l`.
Along a word, `Λ_w` and `Ω_w` are built by the cocycle rule from

  `Λ_T = C_T`, `Ω_T = 1`;  `Λ_γ(P) = Λ(a, x)`, `Ω_γ(P) = 𝐒(P)⁻¹·𝐒(γ·P)`

(and the inverses), `Λ_{s·l}(P) = Λ_s(l·P)·Λ_l(P)`, `Ω_{s·l}(P) = Ω_l(P)·Ω_s(l·P)`.

* `n61_word_frame`: `𝐉(w·P) = Λ_w(P)·𝐉(P)·Ω_w(P)` for `Im x > 0`;
* `n61_word_cocycle`: `Ω_{w₁w₂}(P) = Ω_{w₂}(P)·Ω_{w₁}(w₂·P)` (and the same for `Λ`);
* `n61_word_holo`: `Ω_w` is holomorphic in `(x, a)` on `Im x > 0`;
* `n61_generate`: every `g ∈ Γ₀(2)` (including `−1`) is the matrix of a word;
* `n61_act_neg_one`: `−1` acts by `a ↦ −a`, so the action does not factor through `±1`;
* `n61_thm21_group`: the (group) clause of Theorem 21 in this form.
-/

@[expose] public section

open Complex Matrix Set
open scoped QTheory Real

noncomputable section

namespace MockTheta.N61

open MockTheta.Z9 MockTheta.N21 MockTheta.N27 MockTheta.N33 MockTheta.N54

/-! ### Generators and words -/

/-- The generators: `(true, b)` is `T^{±1}`, `(false, b)` is `γ^{±1}` (`b = true`: inverse). -/
def n61_gm : Bool × Bool → Matrix (Fin 2) (Fin 2) ℤ
  | (true, false) => Tpow 1
  | (true, true) => Tpow (-1)
  | (false, false) => !![1, 0; 2, 1]
  | (false, true) => !![1, 0; -2, 1]

/-- The matrix of a word. -/
def n61_wm : List (Bool × Bool) → Matrix (Fin 2) (Fin 2) ℤ
  | [] => 1
  | s :: l => n61_gm s * n61_wm l

/-- `Λ_s(Q)` for a generator. -/
def n61_Lg : Bool × Bool → ℂ × ℂ → Matrix (Fin 3) (Fin 3) ℂ
  | (true, false), _ => n54_f_CT ^ (1 : ℤ)
  | (true, true), _ => n54_f_CT ^ (-1 : ℤ)
  | (false, false), Q => n54_f_Lam Q.1 Q.2
  | (false, true), Q => (n54_f_Lam (n54_f_act (n61_gm (false, true)) Q).1
      (n54_f_act (n61_gm (false, true)) Q).2)⁻¹

/-- `Ω_s(Q)` for a generator: `1` for `T^{±1}`, `𝐒(Q)⁻¹·𝐒(s·Q)` for `γ^{±1}`. -/
def n61_Og : Bool × Bool → ℂ × ℂ → Matrix (Fin 3) (Fin 3) ℂ
  | (true, _), _ => 1
  | (false, b), Q => (n33_S Q.1 Q.2)⁻¹ *
      n33_S (n54_f_act (n61_gm (false, b)) Q).1 (n54_f_act (n61_gm (false, b)) Q).2

/-- `Λ_w(P)` along a word. -/
def n61_Lw : List (Bool × Bool) → ℂ × ℂ → Matrix (Fin 3) (Fin 3) ℂ
  | [], _ => 1
  | s :: l, P => n61_Lg s (n54_f_act (n61_wm l) P) * n61_Lw l P

/-- `Ω_w(P)` along a word. -/
def n61_Ow : List (Bool × Bool) → ℂ × ℂ → Matrix (Fin 3) (Fin 3) ℂ
  | [], _ => 1
  | s :: l, P => n61_Ow l P * n61_Og s (n54_f_act (n61_wm l) P)

/-! ### Basic facts -/

lemma n61_det_gm (s : Bool × Bool) : (n61_gm s).det = 1 := by
  rcases s with ⟨_ | _, _ | _⟩ <;> simp [n61_gm, Tpow, Matrix.det_fin_two]

lemma n61_det_wm (w : List (Bool × Bool)) : (n61_wm w).det = 1 := by
  induction w with
  | nil => simp [n61_wm]
  | cons s l ih => rw [n61_wm, Matrix.det_mul, n61_det_gm, ih, one_mul]

lemma n61_wm_append (w₁ w₂ : List (Bool × Bool)) :
    n61_wm (w₁ ++ w₂) = n61_wm w₁ * n61_wm w₂ := by
  induction w₁ with
  | nil => simp [n61_wm]
  | cons s l ih => rw [List.cons_append, n61_wm, n61_wm, ih, Matrix.mul_assoc]

lemma n61_act_one (P : ℂ × ℂ) : n54_f_act 1 P = P := by
  simp [n54_f_act, n54_f_den]

lemma n61_act_upper (g : Matrix (Fin 2) (Fin 2) ℤ) (hg : g.det = 1) {P : ℂ × ℂ}
    (hP : 0 < P.1.im) : 0 < (n54_f_act g P).1.im := (n54_f_act_upper g hg hP).2

lemma n61_act_cons (s : Bool × Bool) (l : List (Bool × Bool)) {P : ℂ × ℂ} (hP : 0 < P.1.im) :
    n54_f_act (n61_wm (s :: l)) P = n54_f_act (n61_gm s) (n54_f_act (n61_wm l) P) :=
  n54_f_act_mul _ _ _ (n54_f_act_upper _ (n61_det_wm l) hP).1

lemma n61_act_append (w₁ w₂ : List (Bool × Bool)) {P : ℂ × ℂ} (hP : 0 < P.1.im) :
    n54_f_act (n61_wm (w₁ ++ w₂)) P = n54_f_act (n61_wm w₁) (n54_f_act (n61_wm w₂) P) := by
  rw [n61_wm_append]
  exact n54_f_act_mul _ _ _ (n54_f_act_upper _ (n61_det_wm w₂) hP).1

/-- `γ·(x, a) = (x′, a′)`. -/
lemma n61_act_gamma (Q : ℂ × ℂ) :
    n54_f_act (n61_gm (false, false)) Q = (n54_f_xp Q.1, n54_f_ap Q.1 Q.2) := by
  simp only [n54_f_act, n54_f_den, n61_gm, n54_f_xp, n54_f_ap]
  simp
  constructor <;> ring

lemma n61_gamma_inv (Q : ℂ × ℂ) (hQ : 0 < Q.1.im) :
    n54_f_act (n61_gm (false, false)) (n54_f_act (n61_gm (false, true)) Q) = Q := by
  rw [← n54_f_act_mul _ _ _ (n54_f_act_upper _ (n61_det_gm _) hQ).1]
  have : n61_gm (false, false) * n61_gm (false, true) = 1 := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [n61_gm]
  rw [this, n61_act_one]

lemma n61_lam_ne {Q : ℂ × ℂ} (hQ : 0 < Q.1.im) : n54_f_lam Q.1 Q.2 ≠ 0 := by
  intro h
  have := n54_f_del_ratio hQ Q.2
  rw [h, zero_mul] at this
  exact n54_f_del_ne hQ Q.2 this

lemma n61_Lam_inv {Q : ℂ × ℂ} (hQ : 0 < Q.1.im) :
    (n54_f_Lam Q.1 Q.2)⁻¹ =
      !![1, 0, 0; 0, (n54_f_lam Q.1 Q.2)⁻¹, 0; 0, 0, -(n54_f_lam Q.1 Q.2)⁻¹] := by
  have h := n61_lam_ne hQ
  refine Matrix.inv_eq_right_inv ?_
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [n54_f_Lam, Matrix.mul_apply, Fin.sum_univ_three, h]

/-- The frame identity for one generator. -/
lemma n61_gen_frame (s : Bool × Bool) {Q : ℂ × ℂ} (hQ : 0 < Q.1.im) :
    n27_d_Jq (n54_f_act (n61_gm s) Q).1 (n54_f_act (n61_gm s) Q).2 =
      n61_Lg s Q * n27_d_Jq Q.1 Q.2 * n61_Og s Q := by
  rcases s with ⟨_ | _, _ | _⟩
  · -- γ
    have h := n54_f_gamma hQ Q.2
    rw [n54_f_Om] at h
    simp only [n61_Lg, n61_Og, n61_act_gamma]
    exact h
  · -- γ⁻¹
    set Q' := n54_f_act (n61_gm (false, true)) Q with hQ'
    have hQ'i : 0 < Q'.1.im := n61_act_upper _ (n61_det_gm _) hQ
    have hb := n61_gamma_inv Q hQ
    rw [← hQ', n61_act_gamma, Prod.ext_iff] at hb
    simp only at hb
    have hg := n54_f_gamma hQ'i Q'.2
    rw [n54_f_Om, hb.1, hb.2] at hg
    have hL : IsUnit (n54_f_Lam Q'.1 Q'.2).det := by
      simp [n54_f_Lam, Matrix.det_fin_three, n61_lam_ne hQ'i]
    have hS1 := n54_f_S_unit (Or.inr hQ.ne') Q.2
    have hS2 := n54_f_S_unit (Or.inr hQ'i.ne') Q'.2
    rw [Matrix.isUnit_iff_isUnit_det] at hS1 hS2
    simp only [n61_Lg, n61_Og, ← hQ']
    rw [hg]
    simp only [← Matrix.mul_assoc]
    rw [Matrix.nonsing_inv_mul _ hL, Matrix.one_mul]
    simp only [Matrix.mul_assoc]
    rw [Matrix.mul_nonsing_inv_cancel_left _ _ hS1, Matrix.nonsing_inv_mul _ hS2, Matrix.mul_one]
  · -- T
    simp only [n61_gm, n54_f_act_Tpow, n61_Lg, n61_Og, Matrix.mul_one]
    exact n54_f_Jq_Tz hQ Q.2 1
  · simp only [n61_gm, n54_f_act_Tpow, n61_Lg, n61_Og, Matrix.mul_one]
    exact n54_f_Jq_Tz hQ Q.2 (-1)

/-! ### The frame along a word -/

/-- `𝐉(w·P) = Λ_w(P)·𝐉(P)·Ω_w(P)` for `Im x > 0`. -/
theorem n61_word_frame (w : List (Bool × Bool)) {P : ℂ × ℂ} (hP : 0 < P.1.im) :
    n27_d_Jq (n54_f_act (n61_wm w) P).1 (n54_f_act (n61_wm w) P).2 =
      n61_Lw w P * n27_d_Jq P.1 P.2 * n61_Ow w P := by
  induction w with
  | nil => simp [n61_wm, n61_act_one, n61_Lw, n61_Ow]
  | cons s l ih =>
    rw [n61_act_cons s l hP, n61_gen_frame s (n61_act_upper _ (n61_det_wm l) hP), ih]
    simp only [n61_Lw, n61_Ow, Matrix.mul_assoc]

lemma n61_Blk_Lg (s : Bool × Bool) {Q : ℂ × ℂ} (hQ : 0 < Q.1.im) : n54_f_Blk (n61_Lg s Q) := by
  rcases s with ⟨_ | _, _ | _⟩
  · refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> simp [n61_Lg, n54_f_Lam]
  · have hQ' := n61_act_upper _ (n61_det_gm (false, true)) hQ
    simp only [n61_Lg]
    rw [n61_Lam_inv hQ']
    refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> simp
  · exact n54_f_Blk_CTz _
  · exact n54_f_Blk_CTz _

/-- `Λ_w` has the block form `diag(1, 2 × 2)`. -/
theorem n61_Blk_Lw (w : List (Bool × Bool)) {P : ℂ × ℂ} (hP : 0 < P.1.im) :
    n54_f_Blk (n61_Lw w P) := by
  induction w with
  | nil => exact n54_f_Blk_one
  | cons s l ih =>
    exact n54_f_Blk_mul (n61_Blk_Lg s (n61_act_upper _ (n61_det_wm l) hP)) ih

/-- The cocycle rule: `Ω_{w₁w₂}(P) = Ω_{w₂}(P)·Ω_{w₁}(w₂·P)`,
`Λ_{w₁w₂}(P) = Λ_{w₁}(w₂·P)·Λ_{w₂}(P)`. -/
theorem n61_word_cocycle (w₁ w₂ : List (Bool × Bool)) {P : ℂ × ℂ} (hP : 0 < P.1.im) :
    n61_Ow (w₁ ++ w₂) P = n61_Ow w₂ P * n61_Ow w₁ (n54_f_act (n61_wm w₂) P) ∧
      n61_Lw (w₁ ++ w₂) P = n61_Lw w₁ (n54_f_act (n61_wm w₂) P) * n61_Lw w₂ P := by
  induction w₁ with
  | nil => simp [n61_Ow, n61_Lw]
  | cons s l ih =>
    simp only [List.cons_append, n61_Ow, n61_Lw]
    rw [ih.1, ih.2, n61_act_append l w₂ hP]
    simp only [Matrix.mul_assoc, and_true]

/-! ### Holomorphy -/

lemma n61_act_diff (g : Matrix (Fin 2) (Fin 2) ℤ) (hg : g.det = 1) :
    DifferentiableOn ℂ (n54_f_act g) {P : ℂ × ℂ | 0 < P.1.im} := by
  intro P hP
  have hd := (n54_f_act_upper g hg hP).1
  refine DifferentiableAt.differentiableWithinAt ?_
  unfold n54_f_act
  unfold n54_f_den at hd ⊢
  exact DifferentiableAt.prodMk (by fun_prop (disch := exact hd)) (by fun_prop (disch := exact hd))

lemma n61_S_diff (i j : Fin 3) :
    DifferentiableOn ℂ (fun P : ℂ × ℂ ↦ n33_S P.1 P.2 i j) {P : ℂ × ℂ | 0 < P.1.im} :=
  (n33_S_holo i j).comp (f := fun P : ℂ × ℂ ↦ (P.2, P.1)) (by fun_prop)
    (fun P hP ↦ ⟨mem_univ _, Or.inr (ne_of_gt hP)⟩)

lemma n61_Sinv_diff (i j : Fin 3) :
    DifferentiableOn ℂ (fun P : ℂ × ℂ ↦ (n33_S P.1 P.2)⁻¹ i j) {P : ℂ × ℂ | 0 < P.1.im} :=
  QSeries.Analytic.differentiableOn_inv_fin_three (M := fun P : ℂ × ℂ ↦ n33_S P.1 P.2)
    n61_S_diff (fun P hP ↦ n54_f_S_det_ne (Or.inr (ne_of_gt hP)) P.2) i j

lemma n61_Og_diff (s : Bool × Bool) (i j : Fin 3) :
    DifferentiableOn ℂ (fun Q ↦ n61_Og s Q i j) {P : ℂ × ℂ | 0 < P.1.im} := by
  rcases s with ⟨_ | _, b⟩
  · have hS' : ∀ k l : Fin 3, DifferentiableOn ℂ
        (fun Q ↦ n33_S (n54_f_act (n61_gm (false, b)) Q).1 (n54_f_act (n61_gm (false, b)) Q).2 k l)
        {P : ℂ × ℂ | 0 < P.1.im} := fun k l ↦
      (n61_S_diff k l).comp (n61_act_diff _ (n61_det_gm _))
        (fun Q hQ ↦ n61_act_upper _ (n61_det_gm _) hQ)
    simp only [n61_Og, Matrix.mul_apply, Fin.sum_univ_three]
    exact (((n61_Sinv_diff i 0).mul (hS' 0 j)).add ((n61_Sinv_diff i 1).mul (hS' 1 j))).add
      ((n61_Sinv_diff i 2).mul (hS' 2 j))
  · simp only [n61_Og]
    exact differentiableOn_const _

/-- `Ω_w` is holomorphic in `(x, a)` on `Im x > 0`, entry by entry. -/
theorem n61_word_holo (w : List (Bool × Bool)) (i j : Fin 3) :
    DifferentiableOn ℂ (fun P ↦ n61_Ow w P i j) {P : ℂ × ℂ | 0 < P.1.im} := by
  induction w generalizing i j with
  | nil => simp only [n61_Ow]; exact differentiableOn_const _
  | cons s l ih =>
    have hO : ∀ k : Fin 3, DifferentiableOn ℂ (fun P ↦ n61_Og s (n54_f_act (n61_wm l) P) k j)
        {P : ℂ × ℂ | 0 < P.1.im} := fun k ↦
      (n61_Og_diff s k j).comp (n61_act_diff _ (n61_det_wm l))
        (fun Q hQ ↦ n61_act_upper _ (n61_det_wm l) hQ)
    simp only [n61_Ow, Matrix.mul_apply, Fin.sum_univ_three]
    exact (((ih i 0).mul (hO 0)).add ((ih i 1).mul (hO 1))).add ((ih i 2).mul (hO 2))

/-! ### Generation of `Γ₀(2)` -/

lemma n61_Tpow_add (m n : ℤ) : Tpow (m + n) = Tpow m * Tpow n := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [Tpow]
  ring

/-- The set of matrices of words. -/
def n61_W : Set (Matrix (Fin 2) (Fin 2) ℤ) := {g | ∃ w, n61_wm w = g}

lemma n61_W_mul {g h : Matrix (Fin 2) (Fin 2) ℤ} (hg : g ∈ n61_W) (hh : h ∈ n61_W) :
    g * h ∈ n61_W := by
  obtain ⟨w₁, rfl⟩ := hg
  obtain ⟨w₂, rfl⟩ := hh
  exact ⟨w₁ ++ w₂, n61_wm_append w₁ w₂⟩

lemma n61_W_one : (1 : Matrix (Fin 2) (Fin 2) ℤ) ∈ n61_W := ⟨[], rfl⟩

lemma n61_W_gm (s : Bool × Bool) : n61_gm s ∈ n61_W := ⟨[s], by simp [n61_wm]⟩

lemma n61_W_Tpow (n : ℤ) : Tpow n ∈ n61_W := by
  induction n using Int.induction_on with
  | zero =>
    have : Tpow 0 = 1 := by ext i j; fin_cases i <;> fin_cases j <;> simp [Tpow]
    rw [this]; exact n61_W_one
  | succ k ih =>
    rw [add_comm, n61_Tpow_add]; exact n61_W_mul (n61_W_gm (true, false)) ih
  | pred k ih =>
    rw [sub_eq_neg_add, n61_Tpow_add]; exact n61_W_mul (n61_W_gm (true, true)) ih

lemma n61_W_low (k : ℤ) : !![1, 0; 2 * k, 1] ∈ n61_W := by
  induction k using Int.induction_on with
  | zero =>
    have : !![(1 : ℤ), 0; 2 * 0, 1] = 1 := by ext i j; fin_cases i <;> fin_cases j <;> simp
    rw [this]; exact n61_W_one
  | succ k ih =>
    have : !![(1 : ℤ), 0; 2 * ((k : ℤ) + 1), 1] =
        n61_gm (false, false) * !![1, 0; 2 * (k : ℤ), 1] := by
      ext i j; fin_cases i <;> fin_cases j <;> simp [n61_gm]
      ring
    rw [this]; exact n61_W_mul (n61_W_gm _) ih
  | pred k ih =>
    have : !![(1 : ℤ), 0; 2 * (-(k : ℤ) - 1), 1] =
        n61_gm (false, true) * !![1, 0; 2 * -(k : ℤ), 1] := by
      ext i j; fin_cases i <;> fin_cases j <;> simp [n61_gm]
      ring
    rw [this]; exact n61_W_mul (n61_W_gm _) ih

/-- `−1 = (γ·T⁻¹)²` is the matrix of a word. -/
lemma n61_W_neg_one : (-1 : Matrix (Fin 2) (Fin 2) ℤ) ∈ n61_W := by
  refine ⟨[(false, false), (true, true), (false, false), (true, true)], ?_⟩
  ext i j; fin_cases i <;> fin_cases j <;> simp [n61_wm, n61_gm, Tpow, Matrix.mul_apply]

lemma n61_W_neg {g : Matrix (Fin 2) (Fin 2) ℤ} (hg : g ∈ n61_W) : -g ∈ n61_W := by
  rw [← neg_one_mul]; exact n61_W_mul n61_W_neg_one hg

lemma n61_W_Sigma (m : ℤ) : Sigma m ∈ n61_W := by
  have : Sigma m = -!![1, 0; 2 * -m, 1] := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [Sigma]
  rw [this]; exact n61_W_neg (n61_W_low _)

lemma n61_W_wordSigma (ps : List (ℤ × ℤ)) (n₀ : ℤ) : wordSigma ps n₀ ∈ n61_W := by
  induction ps with
  | nil => exact n61_W_Tpow n₀
  | cons p l ih => exact n61_W_mul (n61_W_mul (n61_W_Tpow _) (n61_W_Sigma _)) ih

/-- `T` and `γ` generate `Γ₀(2)` (including `−1`): every `g = (a b; c d)` with `ad − bc = 1` and
`c` even is the matrix of a word in `T^{±1}`, `γ^{±1}`. -/
theorem n61_generate (g : Matrix (Fin 2) (Fin 2) ℤ) (hg : g.det = 1) (hc : Even (g 1 0)) :
    ∃ w, n61_wm w = g := by
  have heta := Matrix.eta_fin_two g
  rw [Matrix.det_fin_two] at hg
  rcases lt_trichotomy (g 1 0) 0 with h | h | h
  · obtain ⟨ps, n₀, -, he, -⟩ := lemmaW_v33_word (-g 0 0) (-g 0 1) (-g 1 0) (-g 1 1)
      (by linarith) (by linarith) (by simpa using hc)
    have : g = -wordSigma ps n₀ := by
      rw [← he, heta]; ext i j; fin_cases i <;> fin_cases j <;> simp
    rw [this]; exact n61_W_neg (n61_W_wordSigma ps n₀)
  · rw [h, mul_zero, sub_zero] at hg
    rcases Int.eq_one_or_neg_one_of_mul_eq_one hg with h1 | h1
    · have h2 : g 1 1 = 1 := by rw [h1, one_mul] at hg; exact hg
      have : g = Tpow (g 0 1) := by
        rw [heta]; ext i j; fin_cases i <;> fin_cases j <;> simp [Tpow, h, h1, h2]
      rw [this]; exact n61_W_Tpow _
    · have h2 : g 1 1 = -1 := by rw [h1] at hg; linarith
      have : g = -Tpow (-g 0 1) := by
        rw [heta]; ext i j; fin_cases i <;> fin_cases j <;> simp [Tpow, h, h1, h2]
      rw [this]; exact n61_W_neg (n61_W_Tpow _)
  · obtain ⟨ps, n₀, -, he, -⟩ := lemmaW_v33_word (g 0 0) (g 0 1) (g 1 0) (g 1 1) hg h hc
    rw [heta, he]; exact n61_W_wordSigma ps n₀

/-- `−1 ∈ Γ₀(2)` acts by `(x, a) ↦ (x, −a)`. -/
lemma n61_act_neg_one (P : ℂ × ℂ) : n54_f_act (-1) P = (P.1, -P.2) := by
  ext <;> simp [n54_f_act, n54_f_den, div_neg]

/-- **Theorem 21 (group)** of v30, for words. (a) Every `g ∈ Γ₀(2)` is the matrix of a word in
`T^{±1}`, `γ^{±1}`; `−1` is one, `(γT⁻¹)²`, and acts by `(x, a) ↦ (x, −a)`. (b) Along every word
`w`, for `Im x > 0`: `𝐉(w·P) = Λ_w(P)·𝐉(P)·Ω_w(P)` with `Λ_w` of block form `diag(1, 2 × 2)`;
`Ω_w` is holomorphic on `Im x > 0`; `Ω_T = 1`, `Ω_γ(P) = 𝐒(P)⁻¹·𝐒(γ·P)`; and
`Ω_{w₁w₂}(P) = Ω_{w₂}(P)·Ω_{w₁}(w₂·P)`.

Scope: points `(x, a)`, `𝐉 = n27_d_Jq`, `𝐒 = n33_S`, `C_T = n54_f_CT`, `Λ = n54_f_Lam`; `Λ_w`,
`Ω_w` are attached to words, not to group elements: the text's `Ω_g` (with the cocycle rule for
`g ∈ Γ₀(2)`) presupposes independence of the word, which is not proved. Text: `T`, `γ` generate
all of `Γ₀(2)`, not only `Γ₀(2)/{±1}`; this is needed, since `−1` acts by `a ↦ −a` (so
`Ω_{−1}` is that of the word `(γT⁻¹)²`, not `1`). "`Λ_g` elementary" is the product `n61_Lw`.
[formalises: v30 Theorem 21 (group)] -/
theorem n61_thm21_group :
    (∀ g : Matrix (Fin 2) (Fin 2) ℤ, g.det = 1 → Even (g 1 0) → ∃ w, n61_wm w = g) ∧
    n61_wm [(false, false), (true, true), (false, false), (true, true)] = -1 ∧
    (∀ P : ℂ × ℂ, n54_f_act (-1) P = (P.1, -P.2)) ∧
    (∀ w : List (Bool × Bool), ∀ P : ℂ × ℂ, 0 < P.1.im →
      n27_d_Jq (n54_f_act (n61_wm w) P).1 (n54_f_act (n61_wm w) P).2 =
        n61_Lw w P * n27_d_Jq P.1 P.2 * n61_Ow w P ∧ n54_f_Blk (n61_Lw w P)) ∧
    (∀ w : List (Bool × Bool), ∀ i j : Fin 3,
      DifferentiableOn ℂ (fun P ↦ n61_Ow w P i j) {P : ℂ × ℂ | 0 < P.1.im}) ∧
    (∀ P : ℂ × ℂ, n61_Ow [(true, false)] P = 1 ∧
      n61_Ow [(false, false)] P = (n33_S P.1 P.2)⁻¹ *
        n33_S (n54_f_act (n61_gm (false, false)) P).1 (n54_f_act (n61_gm (false, false)) P).2) ∧
    (∀ w₁ w₂ : List (Bool × Bool), ∀ P : ℂ × ℂ, 0 < P.1.im →
      n61_Ow (w₁ ++ w₂) P = n61_Ow w₂ P * n61_Ow w₁ (n54_f_act (n61_wm w₂) P)) := by
  refine ⟨n61_generate, ?_, n61_act_neg_one, fun w P hP ↦ ⟨n61_word_frame w hP, n61_Blk_Lw w hP⟩,
    n61_word_holo, fun P ↦ ⟨?_, ?_⟩, fun w₁ w₂ P hP ↦ (n61_word_cocycle w₁ w₂ hP).1⟩
  · ext i j; fin_cases i <;> fin_cases j <;> simp [n61_wm, n61_gm, Tpow, Matrix.mul_apply]
  · simp [n61_Ow, n61_Og]
  · simp [n61_Ow, n61_Og, n61_wm, n61_act_one]

end MockTheta.N61
