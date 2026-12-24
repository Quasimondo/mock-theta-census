module

public import MockTheta.N58CLemmaC
public import MockTheta.N58UPropU
import Mathlib.Tactic

/-!
# Two words for the same matrix give the same `Ω` and the same `Λ` (v37 §4)

* `n58_c_OmW_holo`: `Ω_g` along a word is holomorphic in `(a, x)` where the word is good;
* `n58_c_OmW_det`: and invertible there;
* `n58_c_unique_low`: for `Im x < 0`, two words for the same matrix give the same `Ω` (Lemma C
  makes the quotient `Y` periodic and covariant, Lemma U of v31 makes it `1`);
* `n58_c_words`: the same on every open preconnected set meeting the lower half-plane on which
  both are holomorphic, and then the same `Λ` above the axis.
-/

@[expose] public section

open Complex Set Filter Topology
open scoped Real

noncomputable section

namespace MockTheta.N58

open MockTheta MockTheta.N21 MockTheta.N27 MockTheta.N33 MockTheta.N54 QSeries.Modular
  QSeries.Analytic

/-- `Ω_g` along a word is holomorphic in `p = (a, x)` (entrywise, jointly) where the word is
good. -/
theorem n58_c_OmW_holo (ps : List (ℤ × ℤ)) (n₀ : ℤ) {W : Set ℂ}
    (hG : ∀ x ∈ W, n58_c_Good ps n₀ x) (i j : Fin 3) :
    DifferentiableOn ℂ (fun p : ℂ × ℂ ↦ n54_f_OmW ps n₀ (p.2, p.1) i j) {p | p.2 ∈ W} := by
  induction ps generalizing i j with
  | nil => simp only [n54_f_OmW]; exact differentiableOn_const _
  | cons q l ih =>
    have hq : ∀ p : ℂ × ℂ, p.2 ∈ W → _ := fun p hp ↦ (n58_c_Good_cons (hG p.2 hp)).2
    have ih' := fun i j ↦ ih (fun x hx ↦ (n58_c_Good_cons (hG x hx)).1) i j
    set g := wordSigma l n₀
    set G := Sigma q.2 * wordSigma l n₀
    have hS : ∀ k m : Fin 3, DifferentiableOn ℂ
        (fun p : ℂ × ℂ ↦ n33_S (n54_f_act g (p.2, p.1)).1 (n54_f_act g (p.2, p.1)).2 k m)
        {p | p.2 ∈ W} := fun k m ↦
      (n33_S_holo k m).comp
        (f := fun p : ℂ × ℂ ↦ ((n54_f_act g (p.2, p.1)).2, (n54_f_act g (p.2, p.1)).1))
        (fun p hp ↦ (n54_f_act_diff g (hq p hp).1).differentiableWithinAt)
        (fun p hp ↦ ⟨Set.mem_univ _, (hq p hp).2.1⟩)
    have hSi : ∀ k m : Fin 3, DifferentiableOn ℂ
        (fun p : ℂ × ℂ ↦ (n33_S (n54_f_act g (p.2, p.1)).1 (n54_f_act g (p.2, p.1)).2)⁻¹ k m)
        {p | p.2 ∈ W} := fun k m ↦
      differentiableOn_inv_fin_three
        (M := fun p : ℂ × ℂ ↦ n33_S (n54_f_act g (p.2, p.1)).1 (n54_f_act g (p.2, p.1)).2) hS
        (fun p hp ↦ n54_f_S_det_ne (hq p hp).2.1 _) k m
    have hSc : ∀ k m : Fin 3, DifferentiableOn ℂ
        (fun p : ℂ × ℂ ↦ n54_f_Sc (n54_f_act G (p.2, p.1)).1 (n54_f_act G (p.2, p.1)).2 k m)
        {p | p.2 ∈ W} := fun k m ↦
      (n54_f_Sc_holo k m).comp
        (f := fun p : ℂ × ℂ ↦ ((n54_f_act G (p.2, p.1)).2, (n54_f_act G (p.2, p.1)).1))
        (fun p hp ↦ (n54_f_act_diff G (hq p hp).2.2.1).differentiableWithinAt)
        (fun p hp ↦ ⟨Set.mem_univ _, (hq p hp).2.2.2⟩)
    simp only [n54_f_OmW]
    exact n54_f_diff_mul (n54_f_diff_mul ih' hSi) hSc i j

/-- `Ω_g` is invertible where the word is good. -/
theorem n58_c_OmW_det (ps : List (ℤ × ℤ)) (n₀ : ℤ) {x : ℂ} (hG : n58_c_Good ps n₀ x) (a : ℂ) :
    (n54_f_OmW ps n₀ (x, a)).det ≠ 0 := by
  induction ps with
  | nil => simp [n54_f_OmW]
  | cons q l ih =>
    obtain ⟨hGl, -, h2, -, h4⟩ := n58_c_Good_cons hG
    simp only [n54_f_OmW, Matrix.det_mul]
    refine mul_ne_zero (mul_ne_zero (ih hGl) ?_) (n54_f_Sc_det_ne h4 _)
    rw [Matrix.det_nonsing_inv, Ring.inverse_eq_inv']
    exact inv_ne_zero (n54_f_S_det_ne h2 _)

/-! ### The first column `(1, 0, 0)` -/

/-- The first column is `(1, 0, 0)` (block form `[1, ∗; 0, ∗]`). -/
def n58_c_Col (M : Matrix (Fin 3) (Fin 3) ℂ) : Prop := M 0 0 = 1 ∧ M 1 0 = 0 ∧ M 2 0 = 0

lemma n58_c_Col_mul {M N : Matrix (Fin 3) (Fin 3) ℂ} (hM : n58_c_Col M) (hN : n58_c_Col N) :
    n58_c_Col (M * N) := by
  obtain ⟨a1, a2, a3⟩ := hM
  obtain ⟨b1, b2, b3⟩ := hN
  refine ⟨?_, ?_, ?_⟩ <;> simp [Matrix.mul_apply, Fin.sum_univ_three, *]

lemma n58_c_Col_inv {M : Matrix (Fin 3) (Fin 3) ℂ} (hM : n58_c_Col M) (hd : M.det ≠ 0) :
    n58_c_Col M⁻¹ := by
  have h := Matrix.nonsing_inv_mul M (isUnit_iff_ne_zero.2 hd)
  obtain ⟨a1, a2, a3⟩ := hM
  have e : ∀ i, (M⁻¹ * M) i 0 = M⁻¹ i 0 := fun i ↦ by
    simp [Matrix.mul_apply, Fin.sum_univ_three, a1, a2, a3]
  refine ⟨?_, ?_, ?_⟩
  · rw [← e, h]; simp
  · rw [← e, h]; simp
  · rw [← e, h]; simp

lemma n58_c_Col_OmW (ps : List (ℤ × ℤ)) (n₀ : ℤ) {x : ℂ} (hG : n58_c_Good ps n₀ x) (a : ℂ) :
    n58_c_Col (n54_f_OmW ps n₀ (x, a)) := by
  induction ps with
  | nil => refine ⟨?_, ?_, ?_⟩ <;> simp [n54_f_OmW]
  | cons q l ih =>
    obtain ⟨hGl, -, h2, -, -⟩ := n58_c_Good_cons hG
    simp only [n54_f_OmW]
    refine n58_c_Col_mul (n58_c_Col_mul (ih hGl) (n58_c_Col_inv ?_ (n54_f_S_det_ne h2 _))) ?_
    · refine ⟨?_, ?_, ?_⟩ <;> simp [n33_S]
    · refine ⟨?_, ?_, ?_⟩ <;> simp [n54_f_Sc, n33_S]

/-! ### Uniqueness below the axis -/

lemma n58_c_conj_alg {X Ω Ω' M : Matrix (Fin 3) (Fin 3) ℂ} (hM : IsUnit M.det) :
    X * Ω * M * (X * Ω' * M)⁻¹ = X * (Ω * Ω'⁻¹) * X⁻¹ := by
  rw [Matrix.mul_inv_rev, Matrix.mul_inv_rev]
  simp only [Matrix.mul_assoc]
  rw [← Matrix.mul_assoc M, Matrix.mul_nonsing_inv _ hM, Matrix.one_mul]

/-- **Two words for the same matrix give the same `Ω` below the axis.** -/
theorem n58_c_unique_low (ps : List (ℤ × ℤ)) (n₀ : ℤ) (ps' : List (ℤ × ℤ)) (n₀' : ℤ)
    (hw : wordSigma ps n₀ = wordSigma ps' n₀') {x : ℂ} (hx : x.im < 0) (a : ℂ) :
    n54_f_OmW ps n₀ (x, a) = n54_f_OmW ps' n₀' (x, a) := by
  have hx0 : x.im ≠ 0 := hx.ne
  have hG := n58_c_Good_im ps n₀ hx0
  have hG' := n58_c_Good_im ps' n₀' hx0
  set g := wordSigma ps n₀ with hg
  set Y : ℂ → Matrix (Fin 3) (Fin 3) ℂ :=
    fun b ↦ n54_f_OmW ps n₀ (x, b) * (n54_f_OmW ps' n₀' (x, b))⁻¹ with hY
  -- holomorphy in `b`
  have hlow : ∀ y ∈ ({y : ℂ | y.im ≠ 0} : Set ℂ), n58_c_Good ps n₀ y :=
    fun y hy ↦ n58_c_Good_im ps n₀ hy
  have hlow' : ∀ y ∈ ({y : ℂ | y.im ≠ 0} : Set ℂ), n58_c_Good ps' n₀' y :=
    fun y hy ↦ n58_c_Good_im ps' n₀' hy
  have hb : ∀ (qs : List (ℤ × ℤ)) (m₀ : ℤ), (∀ y ∈ ({y : ℂ | y.im ≠ 0} : Set ℂ),
      n58_c_Good qs m₀ y) → ∀ i j, Differentiable ℂ (fun b ↦ n54_f_OmW qs m₀ (x, b) i j) := by
    intro qs m₀ h i j
    have := (n58_c_OmW_holo qs m₀ h i j).comp (f := fun b : ℂ ↦ (b, x)) (s := univ)
      (by fun_prop) (fun _ _ ↦ hx0)
    exact differentiableOn_univ.1 this
  have hYd : ∀ i j, Differentiable ℂ (fun b ↦ Y b i j) := by
    intro i j
    have hi := differentiableOn_inv_fin_three
      (M := fun b ↦ n54_f_OmW ps' n₀' (x, b)) (s := univ)
      (fun k l ↦ (hb ps' n₀' hlow' k l).differentiableOn) (fun b _ ↦ n58_c_OmW_det ps' n₀' hG' b)
    have hd := hb ps n₀ hlow
    refine differentiableOn_univ.1 ?_
    simp only [hY, Matrix.mul_apply, Fin.sum_univ_three]
    exact (((hd i 0).differentiableOn.mul (hi 0 j)).add
      ((hd i 1).differentiableOn.mul (hi 1 j))).add ((hd i 2).differentiableOn.mul (hi 2 j))
  -- Lemma C for both words
  have hC : ∀ (b : ℂ) (u v : ℤ), Y (b + u + v * x) =
      (n58_c_M (qOf x) (cexp (2 * π * I * b)) v)⁻¹ * Y b *
        ((n58_c_M (qOf x) (cexp (2 * π * I * b)) v)⁻¹)⁻¹ := by
    intro b u v
    simp only [hY]
    rw [n58_c_lemmaC_uv ps n₀ hG, n58_c_lemmaC_uv ps' n₀' hG', ← hw]
    exact n58_c_conj_alg (n58_c_M_unit (qOf_ne_zero _) (Complex.exp_ne_zero _) _)
  have hper : ∀ i j, ∀ b, Y (b + 1) i j = Y b i j := by
    intro i j b
    have h := hC b 1 0
    simp only [Int.cast_one, Int.cast_zero, zero_mul, add_zero, n58_c_M_zero, inv_one,
      Matrix.one_mul, Matrix.mul_one] at h
    rw [h]
  have hA : ∀ b, n54_f_A (qOf x) (cexp (2 * π * I * b)) * Y (b + x) =
      Y b * n54_f_A (qOf x) (cexp (2 * π * I * b)) := by
    intro b
    have h := hC b 0 1
    simp only [Int.cast_one, Int.cast_zero, one_mul, add_zero, n58_c_M_one] at h
    have hu := n58_c_A_unit (qOf_ne_zero x) (Complex.exp_ne_zero (2 * π * I * b))
    rw [h, Matrix.nonsing_inv_nonsing_inv _ hu]
    simp only [← Matrix.mul_assoc]
    rw [Matrix.mul_nonsing_inv _ hu, Matrix.one_mul]
  -- the Laurent expansion and Lemma U
  set c : Fin 3 → Fin 3 → ℤ → ℂ := fun i j ↦ periodicFourierCoeff 1 (fun b ↦ Y b i j)
  set V : ℂ → Matrix (Fin 3) (Fin 3) ℂ := fun z ↦ Matrix.of fun i j ↦ n54_f_L (c i j) z
  have hVY : ∀ b, V (cexp (2 * π * I * b)) = Y b := by
    intro b; ext i j
    exact (periodicLaurent_hasSum (hYd i j) (hper i j) b).tsum_eq
  have hexp : ∀ z : ℂ, z ≠ 0 → ∃ b, z = cexp (2 * π * I * b) := by
    intro z hz
    refine ⟨Complex.log z / (2 * π * I), ?_⟩
    rw [mul_div_cancel₀ _ (by simp [Real.pi_ne_zero, Complex.I_ne_zero]), Complex.exp_log hz]
  have hcol : ∀ b, n58_c_Col (Y b) := fun b ↦
    n58_c_Col_mul (n58_c_Col_OmW ps n₀ hG b)
      (n58_c_Col_inv (n58_c_Col_OmW ps' n₀' hG' b) (n58_c_OmW_det ps' n₀' hG' b))
  have hU := n54_f_lemmaU (n58_norm_qOf_gt hx) V c
    (fun i j r hr ↦ periodicLaurent_summable (hYd i j) (hper i j) hr)
    (fun z _ i j ↦ by simp [V])
    (fun z hz ↦ by obtain ⟨b, rfl⟩ := hexp z hz; rw [hVY]; exact (hcol b).1)
    (fun z hz ↦ by obtain ⟨b, rfl⟩ := hexp z hz; rw [hVY]; exact (hcol b).2.1)
    (fun z hz ↦ by obtain ⟨b, rfl⟩ := hexp z hz; rw [hVY]; exact (hcol b).2.2)
    (fun z hz ↦ by
      obtain ⟨b, rfl⟩ := hexp z hz
      rw [← n58_z_shift, hVY, hVY]
      exact hA b)
  have h1 : Y a = 1 := by
    rw [← hVY]; exact hU _ (Complex.exp_ne_zero _)
  have hd' := isUnit_iff_ne_zero.2 (n58_c_OmW_det ps' n₀' hG' a)
  calc n54_f_OmW ps n₀ (x, a) = Y a * n54_f_OmW ps' n₀' (x, a) := by
        simp only [hY, Matrix.mul_assoc, Matrix.nonsing_inv_mul _ hd', Matrix.mul_one]
    _ = _ := by rw [h1, Matrix.one_mul]

/-- The identity theorem: holomorphic functions on an open preconnected `V` that agree on its
part below the axis (which is not empty) agree on `V`. -/
lemma n58_c_eq_low {f h : ℂ → ℂ} {V : Set ℂ} (hV : IsOpen V) (hVc : IsPreconnected V)
    {x₀ : ℂ} (hx₀ : x₀ ∈ V) (hx₀i : x₀.im < 0) (hf : DifferentiableOn ℂ f V)
    (hh : DifferentiableOn ℂ h V) (heq : ∀ x ∈ V, x.im < 0 → f x = h x) {x : ℂ} (hx : x ∈ V) :
    f x = h x := by
  have hev : f =ᶠ[𝓝 x₀] h := by
    filter_upwards [hV.mem_nhds hx₀, (isOpen_lt continuous_im continuous_const).mem_nhds
      (show x₀.im < 0 from hx₀i)] with y hy (hyi : y.im < 0)
    exact heq y hy hyi
  exact (hf.analyticOnNhd hV).eqOn_of_preconnected_of_eventuallyEq (hh.analyticOnNhd hV) hVc hx₀
    hev hx

/-- **Two words for the same matrix** (v37, Theorem 30, last sentence): on every open
preconnected set `V` of moduli which meets the lower half-plane and on which both `Ω` are
holomorphic, the two `Ω` agree, and at the points of `V` above the axis the two `Λ` agree. -/
theorem n58_c_words (ps : List (ℤ × ℤ)) (n₀ : ℤ) (ps' : List (ℤ × ℤ)) (n₀' : ℤ)
    (hw : wordSigma ps n₀ = wordSigma ps' n₀') {V : Set ℂ} (hV : IsOpen V)
    (hVc : IsPreconnected V) (hlow : ∃ x ∈ V, x.im < 0)
    (hH : ∀ a i j, DifferentiableOn ℂ (fun x ↦ n54_f_OmW ps n₀ (x, a) i j) V)
    (hH' : ∀ a i j, DifferentiableOn ℂ (fun x ↦ n54_f_OmW ps' n₀' (x, a) i j) V) :
    (∀ x ∈ V, ∀ a, n54_f_OmW ps n₀ (x, a) = n54_f_OmW ps' n₀' (x, a)) ∧
      (∀ x ∈ V, 0 < x.im → ∀ a, n54_f_LamW ps n₀ (x, a) = n54_f_LamW ps' n₀' (x, a)) := by
  obtain ⟨x₀, hx₀, hx₀i⟩ := hlow
  have hΩ : ∀ x ∈ V, ∀ a, n54_f_OmW ps n₀ (x, a) = n54_f_OmW ps' n₀' (x, a) := by
    intro x hx a
    ext i j
    exact n58_c_eq_low (f := fun x ↦ n54_f_OmW ps n₀ (x, a) i j)
      (h := fun x ↦ n54_f_OmW ps' n₀' (x, a) i j) hV hVc hx₀ hx₀i (hH a i j) (hH' a i j)
      (fun y _ hy ↦ by rw [n58_c_unique_low ps n₀ ps' n₀' hw hy a]) hx
  refine ⟨hΩ, fun x hx hxi a ↦ ?_⟩
  have h1 := n54_f_word ps n₀ (P := (x, a)) hxi
  have h2 := n54_f_word ps' n₀' (P := (x, a)) hxi
  rw [hw, h2, hΩ x hx a] at h1
  have hu : IsUnit (n27_d_Jq x a * n54_f_OmW ps' n₀' (x, a)).det := by
    rw [Matrix.det_mul]
    exact isUnit_iff_ne_zero.2 (mul_ne_zero (n54_f_Jq_det_ne hxi a)
      (n58_c_OmW_det ps' n₀' (n58_c_Good_im ps' n₀' hxi.ne') a))
  have h3 : n54_f_LamW ps' n₀' (x, a) * (n27_d_Jq x a * n54_f_OmW ps' n₀' (x, a)) =
      n54_f_LamW ps n₀ (x, a) * (n27_d_Jq x a * n54_f_OmW ps' n₀' (x, a)) := by
    simpa only [Matrix.mul_assoc] using h1
  have h4 := congrArg (· * (n27_d_Jq x a * n54_f_OmW ps' n₀' (x, a))⁻¹) h3
  simp only [Matrix.mul_assoc, Matrix.mul_nonsing_inv _ hu, Matrix.mul_one] at h4
  exact h4.symm

end MockTheta.N58
