module

public import MockTheta.N58CUnique
import Mathlib.Tactic

/-!
# Theorem 30 of v37: on `Γ₀(2)` the cocycle `Ω_g` is a cocycle and `Λ_g` is multiplicative

* `n58_c_cat`: the concatenated word of `g₁·g₂` (the last `T^{n₀}` of `g₁` merges with the
  first `T^{n_k}` of `g₂`); `n58_c_cat_mat`, `n58_c_cat_Om`: it is a word for `g₁g₂` and
  `Ω_{cat}(P) = Ω_{g₂}(P)·Ω_{g₁}(g₂·P)`;
* `n58_c_U`: the domain `U` of Theorem 30; `n58_c_U_open`, `n58_c_U_preconnected`;
* `n58_theorem30`: **Theorem 30** of v37.
-/

@[expose] public section

open Complex Set
open scoped Real

noncomputable section

namespace MockTheta.N58

open MockTheta MockTheta.N21 MockTheta.N27 MockTheta.N33 MockTheta.N54 QSeries.Modular
  QSeries.Analytic

/-! ### The concatenated word -/

/-- The word `w₁·w₂` for `w₁ = (ps₁, n₁)`, `w₂ = (ps₂, n₂)`. -/
def n58_c_cat (ps₁ : List (ℤ × ℤ)) (n₁ : ℤ) (ps₂ : List (ℤ × ℤ)) (n₂ : ℤ) :
    List (ℤ × ℤ) × ℤ :=
  match ps₂ with
  | [] => (ps₁, n₁ + n₂)
  | p :: l => (ps₁ ++ ((n₁ + p.1, p.2) :: l), n₂)

lemma n58_c_Tpow_add (m n : ℤ) : Tpow (m + n) = Tpow m * Tpow n := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [Tpow, add_comm]

lemma n58_c_app_mat (ps₁ : List (ℤ × ℤ)) (n₁ : ℤ) (L : List (ℤ × ℤ)) (n : ℤ)
    (W₂ : Matrix (Fin 2) (Fin 2) ℤ) (hL : wordSigma L n = Tpow n₁ * W₂) :
    wordSigma (ps₁ ++ L) n = wordSigma ps₁ n₁ * W₂ := by
  induction ps₁ with
  | nil => exact hL
  | cons q l ih => simp only [List.cons_append, wordSigma, ih, Matrix.mul_assoc]

lemma n58_c_app_Om (ps₁ : List (ℤ × ℤ)) (n₁ : ℤ) (L : List (ℤ × ℤ)) (n : ℤ)
    (W₂ : Matrix (Fin 2) (Fin 2) ℤ) (Ω₂ : Matrix (Fin 3) (Fin 3) ℂ) {P : ℂ × ℂ}
    (hd : n54_f_den W₂ P ≠ 0) (hL : wordSigma L n = Tpow n₁ * W₂)
    (hΩ : n54_f_OmW L n P = Ω₂) :
    n54_f_OmW (ps₁ ++ L) n P = Ω₂ * n54_f_OmW ps₁ n₁ (n54_f_act W₂ P) := by
  induction ps₁ with
  | nil => rw [List.nil_append, hΩ]; simp [n54_f_OmW]
  | cons q l ih =>
    simp only [List.cons_append, n54_f_OmW, ih, n58_c_app_mat l n₁ L n W₂ hL]
    rw [n54_f_act_mul _ _ _ hd, ← Matrix.mul_assoc (Sigma q.2), n54_f_act_mul _ _ _ hd]
    simp only [Matrix.mul_assoc]

lemma n58_c_cat_mat (ps₁ : List (ℤ × ℤ)) (n₁ : ℤ) (ps₂ : List (ℤ × ℤ)) (n₂ : ℤ) :
    wordSigma (n58_c_cat ps₁ n₁ ps₂ n₂).1 (n58_c_cat ps₁ n₁ ps₂ n₂).2 =
      wordSigma ps₁ n₁ * wordSigma ps₂ n₂ := by
  cases ps₂ with
  | nil =>
    have h := n58_c_app_mat ps₁ n₁ [] (n₁ + n₂) (Tpow n₂) (by simp [wordSigma, n58_c_Tpow_add])
    simpa [n58_c_cat, wordSigma] using h
  | cons p l =>
    exact n58_c_app_mat ps₁ n₁ ((n₁ + p.1, p.2) :: l) n₂ (wordSigma (p :: l) n₂)
      (by simp [wordSigma, n58_c_Tpow_add, Matrix.mul_assoc])

/-- `Ω_{w₁·w₂}(P) = Ω_{w₂}(P)·Ω_{w₁}(g₂·P)`. -/
lemma n58_c_cat_Om (ps₁ : List (ℤ × ℤ)) (n₁ : ℤ) (ps₂ : List (ℤ × ℤ)) (n₂ : ℤ) {P : ℂ × ℂ}
    (hd : n54_f_den (wordSigma ps₂ n₂) P ≠ 0) :
    n54_f_OmW (n58_c_cat ps₁ n₁ ps₂ n₂).1 (n58_c_cat ps₁ n₁ ps₂ n₂).2 P =
      n54_f_OmW ps₂ n₂ P * n54_f_OmW ps₁ n₁ (n54_f_act (wordSigma ps₂ n₂) P) := by
  cases ps₂ with
  | nil =>
    have h := n58_c_app_Om ps₁ n₁ [] (n₁ + n₂) (Tpow n₂) 1 (P := P) hd
      (by simp [wordSigma, n58_c_Tpow_add]) (by simp [n54_f_OmW])
    simpa [n58_c_cat, wordSigma, n54_f_OmW] using h
  | cons p l =>
    exact n58_c_app_Om ps₁ n₁ ((n₁ + p.1, p.2) :: l) n₂ (wordSigma (p :: l) n₂) _ hd
      (by simp [wordSigma, n58_c_Tpow_add, Matrix.mul_assoc]) rfl

/-! ### The domain `U` -/

/-- `U = {x : x ∈ D_{g₂}, g₂·x ∈ D_{g₁}, x ∈ D_{g₁g₂}}`, `D_g = {x : Cx + D ∉ (−∞, 0]}`. -/
def n58_c_U (g₁ g₂ : Matrix (Fin 2) (Fin 2) ℤ) : Set ℂ :=
  {x | (g₂ 1 0 : ℂ) * x + g₂ 1 1 ∈ slitPlane ∧
    (g₁ 1 0 : ℂ) * ((g₂ 0 0 * x + g₂ 0 1) / (g₂ 1 0 * x + g₂ 1 1)) + g₁ 1 1 ∈ slitPlane ∧
    ((g₁ * g₂) 1 0 : ℂ) * x + (g₁ * g₂) 1 1 ∈ slitPlane}

lemma n58_c_U_open (g₁ g₂ : Matrix (Fin 2) (Fin 2) ℤ) : IsOpen (n58_c_U g₁ g₂) := by
  set s := {x : ℂ | (g₂ 1 0 : ℂ) * x + g₂ 1 1 ∈ slitPlane}
  have hs : IsOpen s := isOpen_slitPlane.preimage (by fun_prop)
  have hf : ContinuousOn (fun x : ℂ ↦
      (g₁ 1 0 : ℂ) * ((g₂ 0 0 * x + g₂ 0 1) / (g₂ 1 0 * x + g₂ 1 1)) + g₁ 1 1) s := by
    intro x hx
    have hx0 : (g₂ 1 0 : ℂ) * x + g₂ 1 1 ≠ 0 := slitPlane_ne_zero hx
    exact (by fun_prop (disch := exact hx0) : ContinuousAt (fun x : ℂ ↦
      (g₁ 1 0 : ℂ) * ((g₂ 0 0 * x + g₂ 0 1) / (g₂ 1 0 * x + g₂ 1 1)) + g₁ 1 1) x)
      |>.continuousWithinAt
  have h3 : IsOpen {x : ℂ | ((g₁ * g₂) 1 0 : ℂ) * x + (g₁ * g₂) 1 1 ∈ slitPlane} :=
    isOpen_slitPlane.preimage (by fun_prop)
  have e : n58_c_U g₁ g₂ = (s ∩ (fun x : ℂ ↦
      (g₁ 1 0 : ℂ) * ((g₂ 0 0 * x + g₂ 0 1) / (g₂ 1 0 * x + g₂ 1 1)) + g₁ 1 1) ⁻¹' slitPlane) ∩
      {x : ℂ | ((g₁ * g₂) 1 0 : ℂ) * x + (g₁ * g₂) 1 1 ∈ slitPlane} := by
    ext x; simp only [n58_c_U, s, mem_ofPred_eq, mem_inter_iff, mem_preimage]; tauto
  rw [e]
  exact (hf.isOpen_inter_preimage hs isOpen_slitPlane).inter h3

lemma n58_c_slit_im {z : ℂ} (h : z.im ≠ 0) : z ∈ slitPlane :=
  Complex.mem_slitPlane_iff.2 (Or.inr h)

/-- Non-real points lie in `U`. -/
lemma n58_c_U_im {g₁ g₂ : Matrix (Fin 2) (Fin 2) ℤ} (hg₂ : g₂.det = 1) (hc₁ : g₁ 1 0 ≠ 0)
    (hc₂ : g₂ 1 0 ≠ 0) (hc₁₂ : (g₁ * g₂) 1 0 ≠ 0) {x : ℂ} (hx : x.im ≠ 0) :
    x ∈ n58_c_U g₁ g₂ := by
  obtain ⟨-, hi⟩ := n54_f_act_im g₂ hg₂ (P := (x, 0)) hx
  have hd : n54_f_den g₂ (x, 0) ≠ 0 := (n54_f_act_im g₂ hg₂ (P := (x, 0)) hx).1
  refine ⟨n58_c_slit_im ?_, n58_c_slit_im ?_, n58_c_slit_im ?_⟩
  · simp [hx, hc₂]
  · have h : ((g₂ 0 0 * x + g₂ 0 1) / (g₂ 1 0 * x + g₂ 1 1)).im ≠ 0 := by
      change (n54_f_act g₂ (x, 0)).1.im ≠ 0
      rw [hi]; exact div_ne_zero hx (Complex.normSq_pos.2 hd).ne'
    simpa [hc₁] using h
  · simp [hx, hc₁₂]

lemma n58_c_slit_real {c d : ℤ} {r : ℝ} :
    (c : ℂ) * (r : ℂ) + d ∈ slitPlane ↔ 0 < (c : ℝ) * r + d := by
  rw [show (c : ℂ) * (r : ℂ) + d = (((c : ℝ) * r + d : ℝ) : ℂ) by push_cast; ring,
    Complex.ofReal_mem_slitPlane]

/-- Real points of `U`: `c₂r + d₂ > 0` and `c₁₂r + d₁₂ > 0`. -/
lemma n58_c_U_real {g₁ g₂ : Matrix (Fin 2) (Fin 2) ℤ} {r : ℝ} :
    (r : ℂ) ∈ n58_c_U g₁ g₂ ↔
      0 < (g₂ 1 0 : ℝ) * r + g₂ 1 1 ∧ 0 < ((g₁ * g₂) 1 0 : ℝ) * r + (g₁ * g₂) 1 1 := by
  constructor
  · rintro ⟨h1, -, h3⟩
    exact ⟨n58_c_slit_real.1 h1, n58_c_slit_real.1 h3⟩
  · rintro ⟨h1, h3⟩
    refine ⟨n58_c_slit_real.2 h1, ?_, n58_c_slit_real.2 h3⟩
    have hd : n54_f_den g₂ ((r : ℂ), 0) ≠ 0 := by
      change (g₂ 1 0 : ℂ) * (r : ℂ) + g₂ 1 1 ≠ 0
      exact_mod_cast (show ((g₂ 1 0 : ℝ) * r + g₂ 1 1) ≠ 0 from h1.ne')
    have e := n54_f_den_mul g₁ g₂ ((r : ℂ), 0) hd
    change n54_f_den g₁ (n54_f_act g₂ ((r : ℂ), 0)) ∈ slitPlane
    rw [eq_div_of_mul_eq hd e.symm]
    change (((g₁ * g₂) 1 0 : ℂ) * (r : ℂ) + (g₁ * g₂) 1 1) / ((g₂ 1 0 : ℂ) * (r : ℂ) + g₂ 1 1)
      ∈ slitPlane
    rw [show (((g₁ * g₂) 1 0 : ℂ) * (r : ℂ) + (g₁ * g₂) 1 1) / ((g₂ 1 0 : ℂ) * (r : ℂ) + g₂ 1 1)
      = (((((g₁ * g₂) 1 0 : ℝ) * r + (g₁ * g₂) 1 1) / ((g₂ 1 0 : ℝ) * r + g₂ 1 1) : ℝ) : ℂ) by
      push_cast; ring]
    exact Complex.ofReal_mem_slitPlane.2 (div_pos h3 h1)

/-- `U` is `ℂ` without the real points `x` with `c₂x + d₂ ≤ 0` or `c₁₂x + d₁₂ ≤ 0`, that is
without the real points `x ≤ max(−d₂/c₂, −d₁₂/c₁₂)`. -/
lemma n58_c_U_eq {g₁ g₂ : Matrix (Fin 2) (Fin 2) ℤ} (hg₂ : g₂.det = 1) (hc₁ : 0 < g₁ 1 0)
    (hc₂ : 0 < g₂ 1 0) (hc₁₂ : 0 < (g₁ * g₂) 1 0) :
    n58_c_U g₁ g₂ = {x : ℂ | x.im ≠ 0 ∨ (0 < (g₂ 1 0 : ℝ) * x.re + g₂ 1 1 ∧
      0 < ((g₁ * g₂) 1 0 : ℝ) * x.re + (g₁ * g₂) 1 1)} := by
  ext x
  by_cases hi : x.im = 0
  · have hx : x = (x.re : ℂ) := Complex.ext (by simp) (by simp [hi])
    simp only [mem_ofPred_eq, hi, ne_eq, not_true_eq_false, false_or]
    conv_lhs => rw [hx]
    exact n58_c_U_real
  · simp only [mem_ofPred_eq, hi, ne_eq, not_false_eq_true, true_or, iff_true]
    exact n58_c_U_im hg₂ hc₁.ne' hc₂.ne' hc₁₂.ne' hi

lemma n58_c_U_preconnected {g₁ g₂ : Matrix (Fin 2) (Fin 2) ℤ} (hg₂ : g₂.det = 1)
    (hc₁ : 0 < g₁ 1 0) (hc₂ : 0 < g₂ 1 0) (hc₁₂ : 0 < (g₁ * g₂) 1 0) :
    IsPreconnected (n58_c_U g₁ g₂) := by
  have hc₂' : (1 : ℝ) ≤ g₂ 1 0 := by exact_mod_cast hc₂
  have hc₁₂' : (1 : ℝ) ≤ (g₁ * g₂) 1 0 := by exact_mod_cast hc₁₂
  set R : ℝ := |(g₂ 1 1 : ℝ)| + |((g₁ * g₂) 1 1 : ℝ)| + 1 with hR
  have a1 := neg_abs_le (g₂ 1 1 : ℝ)
  have a2 := neg_abs_le ((g₁ * g₂) 1 1 : ℝ)
  have a3 := abs_nonneg (g₂ 1 1 : ℝ)
  have a4 := abs_nonneg ((g₁ * g₂) 1 1 : ℝ)
  have hR0 : 0 ≤ R := by rw [hR]; linarith
  have hR1 : 0 < (g₂ 1 0 : ℝ) * R + g₂ 1 1 := by
    have := mul_le_mul_of_nonneg_right hc₂' hR0
    rw [hR] at this ⊢; linarith
  have hR2 : 0 < ((g₁ * g₂) 1 0 : ℝ) * R + (g₁ * g₂) 1 1 := by
    have := mul_le_mul_of_nonneg_right hc₁₂' hR0
    rw [hR] at this ⊢; linarith
  have hm : (R : ℂ) ∈ n58_c_U g₁ g₂ := n58_c_U_real.2 ⟨hR1, hR2⟩
  have hU := fun {x : ℂ} (hx : x.im ≠ 0) ↦ n58_c_U_im hg₂ hc₁.ne' hc₂.ne' hc₁₂.ne' hx
  have hs : StarConvex ℝ (R : ℂ) (n58_c_U g₁ g₂) := by
    intro y hy s t hs ht hst
    by_cases hi : y.im = 0
    · have hy' : y = (y.re : ℂ) := Complex.ext (by simp) (by simp [hi])
      rw [hy'] at hy
      obtain ⟨h1, h2⟩ := n58_c_U_real.1 hy
      have e : s • (R : ℂ) + t • y = ((s * R + t * y.re : ℝ) : ℂ) := by
        rw [hy']; simp [Complex.real_smul]
      rw [e]
      have pos : ∀ A B : ℝ, 0 < A → 0 < B → 0 < s * A + t * B := by
        intro A B hA hB
        rcases hs.eq_or_lt with h | h
        · subst h; have : t = 1 := by linarith
          subst this; simpa using hB
        · exact add_pos_of_pos_of_nonneg (mul_pos h hA) (mul_nonneg ht hB.le)
      refine n58_c_U_real.2 ⟨?_, ?_⟩
      · have := pos _ _ hR1 h1
        have hst' : (g₂ 1 1 : ℝ) = s * g₂ 1 1 + t * g₂ 1 1 := by
          rw [← add_mul, hst, one_mul]
        nlinarith
      · have := pos _ _ hR2 h2
        have hst' : ((g₁ * g₂) 1 1 : ℝ) = s * (g₁ * g₂) 1 1 + t * (g₁ * g₂) 1 1 := by
          rw [← add_mul, hst, one_mul]
        nlinarith
    · by_cases ht0 : t = 0
      · have : s = 1 := by linarith
        subst ht0; subst this; simpa using hm
      · refine hU ?_
        simp [Complex.real_smul]
        exact ⟨ht0, hi⟩
  exact (hs.isPathConnected hm).isConnected.isPreconnected

/-! ### Theorem 30 -/

lemma n58_c_holo_x (ps : List (ℤ × ℤ)) (n₀ : ℤ) {W V : Set ℂ}
    (hG : ∀ x ∈ W, n58_c_Good ps n₀ x) (hVW : V ⊆ W) (a : ℂ) (i j : Fin 3) :
    DifferentiableOn ℂ (fun x ↦ n54_f_OmW ps n₀ (x, a) i j) V :=
  (n58_c_OmW_holo ps n₀ hG i j).comp (f := fun x : ℂ ↦ (a, x)) (by fun_prop)
    (fun _ hx ↦ hVW hx)

section thm30

variable {g₁ g₂ : Matrix (Fin 2) (Fin 2) ℤ} {ps₁ ps₂ ps₁₂ : List (ℤ × ℤ)} {n₁ n₂ n₁₂ : ℤ}
  (h₁ : wordSigma ps₁ n₁ = g₁) (h₂ : wordSigma ps₂ n₂ = g₂)
  (h₁₂ : wordSigma ps₁₂ n₁₂ = g₁ * g₂)
  (hp₁ : ∀ t ∈ ps₁.tails, ∀ p l, t = p :: l → n54_f_StepPos (g₁ 1 0) (g₁ 1 1) n₁ p l)
  (hp₂ : ∀ t ∈ ps₂.tails, ∀ p l, t = p :: l → n54_f_StepPos (g₂ 1 0) (g₂ 1 1) n₂ p l)
  (hp₁₂ : ∀ t ∈ ps₁₂.tails, ∀ p l, t = p :: l →
    n54_f_StepPos ((g₁ * g₂) 1 0) ((g₁ * g₂) 1 1) n₁₂ p l)
  (hc₁ : 0 < g₁ 1 0) (hc₂ : 0 < g₂ 1 0) (hc₁₂ : 0 < (g₁ * g₂) 1 0)

include h₁ h₂ h₁₂ hp₁ hp₂ hp₁₂ hc₁ hc₂ hc₁₂

/-- Theorem 30 (i): `Ω_{g₁g₂}(P) = Ω_{g₂}(P)·Ω_{g₁}(g₂·P)` on `ℂ × U`. -/
theorem n58_c_thm30_i {x : ℂ} (hx : x ∈ n58_c_U g₁ g₂) (a : ℂ) :
    n54_f_OmW ps₁₂ n₁₂ (x, a) =
      n54_f_OmW ps₂ n₂ (x, a) * n54_f_OmW ps₁ n₁ (n54_f_act g₂ (x, a)) := by
  have hg₂ : g₂.det = 1 := h₂ ▸ n54_f_det_word ps₂ n₂
  set c := n58_c_cat ps₁ n₁ ps₂ n₂
  have hw : wordSigma ps₁₂ n₁₂ = wordSigma c.1 c.2 := by rw [n58_c_cat_mat, h₁, h₂, h₁₂]
  have hd : ∀ y ∈ n58_c_U g₁ g₂, ∀ b, n54_f_den g₂ (y, b) ≠ 0 :=
    fun y hy _ ↦ slitPlane_ne_zero hy.1
  have hcat : ∀ y ∈ n58_c_U g₁ g₂, ∀ b, n54_f_OmW c.1 c.2 (y, b) =
      n54_f_OmW ps₂ n₂ (y, b) * n54_f_OmW ps₁ n₁ (n54_f_act g₂ (y, b)) := by
    intro y hy b
    rw [n58_c_cat_Om ps₁ n₁ ps₂ n₂ (by rw [h₂]; exact hd y hy b), h₂]
  have hH₁₂ := n58_c_holo_x ps₁₂ n₁₂ (W := {y | ((g₁ * g₂) 1 0 : ℂ) * y + (g₁ * g₂) 1 1 ∈
    slitPlane}) (V := n58_c_U g₁ g₂) (fun y hy ↦ n58_c_Good_pos hp₁₂ hy) (fun y hy ↦ hy.2.2)
  have hH₂ := n58_c_holo_x ps₂ n₂ (W := {y | (g₂ 1 0 : ℂ) * y + g₂ 1 1 ∈ slitPlane})
    (V := n58_c_U g₁ g₂) (fun y hy ↦ n58_c_Good_pos hp₂ hy) (fun y hy ↦ hy.1)
  have hH₁ : ∀ b k l, DifferentiableOn ℂ (fun y ↦ n54_f_OmW ps₁ n₁ (n54_f_act g₂ (y, b)) k l)
      (n58_c_U g₁ g₂) := by
    intro b k l
    refine (n58_c_OmW_holo ps₁ n₁ (W := {y | (g₁ 1 0 : ℂ) * y + g₁ 1 1 ∈ slitPlane})
      (fun y hy ↦ n58_c_Good_pos hp₁ hy) k l).comp
      (f := fun y : ℂ ↦ ((n54_f_act g₂ (y, b)).2, (n54_f_act g₂ (y, b)).1))
      (fun y hy ↦ ?_) (fun y hy ↦ hy.2.1)
    have h0 := hd y hy b
    simp only [n54_f_act, n54_f_den] at h0 ⊢
    exact (DifferentiableAt.prodMk (by fun_prop (disch := exact h0))
      (by fun_prop (disch := exact h0))).differentiableWithinAt
  have hHc : ∀ b k l, DifferentiableOn ℂ (fun y ↦ n54_f_OmW c.1 c.2 (y, b) k l)
      (n58_c_U g₁ g₂) := by
    intro b k l
    refine DifferentiableOn.congr ?_ (fun y hy ↦ by rw [hcat y hy b])
    simp only [Matrix.mul_apply, Fin.sum_univ_three]
    exact (((hH₂ b k 0).mul (hH₁ b 0 l)).add ((hH₂ b k 1).mul (hH₁ b 1 l))).add
      ((hH₂ b k 2).mul (hH₁ b 2 l))
  have hlow : (-I) ∈ n58_c_U g₁ g₂ := n58_c_U_im hg₂ hc₁.ne' hc₂.ne' hc₁₂.ne' (by simp)
  rw [← hcat x hx a]
  exact (n58_c_words ps₁₂ n₁₂ c.1 c.2 hw (n58_c_U_open g₁ g₂)
    (n58_c_U_preconnected hg₂ hc₁ hc₂ hc₁₂) ⟨-I, hlow, by simp⟩ hH₁₂ hHc).1 x hx a

/-- Theorem 30 (ii): `Λ_{g₁g₂}(P) = Λ_{g₁}(g₂·P)·Λ_{g₂}(P)` for `Im x > 0`. -/
theorem n58_c_thm30_ii {x : ℂ} (hx : 0 < x.im) (a : ℂ) :
    n54_f_LamW ps₁₂ n₁₂ (x, a) =
      n54_f_LamW ps₁ n₁ (n54_f_act g₂ (x, a)) * n54_f_LamW ps₂ n₂ (x, a) := by
  have hg₂ : g₂.det = 1 := h₂ ▸ n54_f_det_word ps₂ n₂
  obtain ⟨hd, hQ⟩ := n54_f_act_upper g₂ hg₂ (P := (x, a)) hx
  have hxU : x ∈ n58_c_U g₁ g₂ := n58_c_U_im hg₂ hc₁.ne' hc₂.ne' hc₁₂.ne' hx.ne'
  have hΩ := n58_c_thm30_i h₁ h₂ h₁₂ hp₁ hp₂ hp₁₂ hc₁ hc₂ hc₁₂ hxU a
  have e12 := n54_f_word ps₁₂ n₁₂ (P := (x, a)) hx
  have e1 := n54_f_word ps₁ n₁ hQ
  have e2 := n54_f_word ps₂ n₂ (P := (x, a)) hx
  rw [h₁₂, n54_f_act_mul _ _ _ hd] at e12
  rw [h₁] at e1
  rw [h₂] at e2
  rw [e1, e2] at e12
  have hu : IsUnit (n27_d_Jq x a * n54_f_OmW ps₁₂ n₁₂ (x, a)).det := by
    rw [Matrix.det_mul]
    exact isUnit_iff_ne_zero.2 (mul_ne_zero (n54_f_Jq_det_ne hx a)
      (n58_c_OmW_det ps₁₂ n₁₂ (n58_c_Good_im ps₁₂ n₁₂ hx.ne') a))
  have h3 : n54_f_LamW ps₁ n₁ (n54_f_act g₂ (x, a)) * n54_f_LamW ps₂ n₂ (x, a) *
      (n27_d_Jq x a * n54_f_OmW ps₁₂ n₁₂ (x, a)) =
      n54_f_LamW ps₁₂ n₁₂ (x, a) * (n27_d_Jq x a * n54_f_OmW ps₁₂ n₁₂ (x, a)) := by
    rw [hΩ] at e12 ⊢
    simpa only [Matrix.mul_assoc] using e12
  have h4 := congrArg (· * (n27_d_Jq x a * n54_f_OmW ps₁₂ n₁₂ (x, a))⁻¹) h3
  simp only [Matrix.mul_assoc, Matrix.mul_nonsing_inv _ hu, Matrix.mul_one] at h4
  exact h4.symm

end thm30

/-- **Theorem 30** of v37. Let `g₁, g₂ ∈ Γ₀(2)` with `c₁, c₂ > 0` and `c₁₂ > 0` for `g₁g₂`, with
their words (`T^{n_k}·Σ_{m_k} ⋯ Σ_{m_1}·T^{n₀}`) and `Ω`, `Λ` along them (Theorem 24). Let
`U = {x : x ∈ D_{g₂}, g₂·x ∈ D_{g₁}, x ∈ D_{g₁g₂}}`, `D_g = {x : cx + d ∉ (−∞, 0]}`; `U` is open
and connected, and it is `ℂ` without the real points `x ≤ max(−d₂/c₂, −d₁₂/c₁₂)`. Then
(i) `Ω_{g₁g₂}(P) = Ω_{g₂}(P)·Ω_{g₁}(g₂·P)` for `a ∈ ℂ`, `x ∈ U`;
(ii) `Λ_{g₁g₂}(P) = Λ_{g₁}(g₂·P)·Λ_{g₂}(P)` for `Im x > 0`.
More generally, two words in the `Tⁿ` and `Σ_m` for the same matrix give the same `Ω` on every
connected open set of `x` on which both products are holomorphic and which meets the lower
half-plane, and the same `Λ` at its points with `Im x > 0`.

Scope: points are `(x, a)`, `P = (x, a)`; "the word of `g`" is any word `wordSigma ps n₀ = g`
with the positivity of Lemma W at every step (`n54_f_StepPos`; the Euclid word of Lemma W has
it, `n54_f_wordPos`), so (i), (ii) hold for all such words of `g₁`, `g₂`, `g₁g₂`; `Γ₀(2)` enters
only through the existence of these words. "Connected" is `IsPreconnected`, "open set" is added
in the general statement (holomorphy needs it), holomorphy is in `x` for every fixed `a`; the
real ray is written as `c₂x + d₂ > 0 ∧ c₁₂x + d₁₂ > 0`. The proof is the one in the text:
`Y = Ω_{w}·Ω_{w′}⁻¹` is `1` below the axis by Lemma C (`n58_c_lemmaC_uv`) and Lemma U of
v31 (`n54_f_lemmaU`, Laurent coefficients from `periodicLaurent_hasSum`), then on `U` by the
identity theorem; (i) is the general statement for the word of `g₁g₂` and the concatenated
word `n58_c_cat`.
[formalises: v37 Theorem 30] -/
theorem n58_theorem30 {g₁ g₂ : Matrix (Fin 2) (Fin 2) ℤ} {ps₁ ps₂ ps₁₂ : List (ℤ × ℤ)}
    {n₁ n₂ n₁₂ : ℤ} (h₁ : wordSigma ps₁ n₁ = g₁) (h₂ : wordSigma ps₂ n₂ = g₂)
    (h₁₂ : wordSigma ps₁₂ n₁₂ = g₁ * g₂)
    (hp₁ : ∀ t ∈ ps₁.tails, ∀ p l, t = p :: l → n54_f_StepPos (g₁ 1 0) (g₁ 1 1) n₁ p l)
    (hp₂ : ∀ t ∈ ps₂.tails, ∀ p l, t = p :: l → n54_f_StepPos (g₂ 1 0) (g₂ 1 1) n₂ p l)
    (hp₁₂ : ∀ t ∈ ps₁₂.tails, ∀ p l, t = p :: l →
      n54_f_StepPos ((g₁ * g₂) 1 0) ((g₁ * g₂) 1 1) n₁₂ p l)
    (hc₁ : 0 < g₁ 1 0) (hc₂ : 0 < g₂ 1 0) (hc₁₂ : 0 < (g₁ * g₂) 1 0) :
    (IsOpen (n58_c_U g₁ g₂) ∧ IsPreconnected (n58_c_U g₁ g₂) ∧
      n58_c_U g₁ g₂ = {x : ℂ | x.im ≠ 0 ∨ (0 < (g₂ 1 0 : ℝ) * x.re + g₂ 1 1 ∧
        0 < ((g₁ * g₂) 1 0 : ℝ) * x.re + (g₁ * g₂) 1 1)}) ∧
    (∀ x ∈ n58_c_U g₁ g₂, ∀ a, n54_f_OmW ps₁₂ n₁₂ (x, a) =
      n54_f_OmW ps₂ n₂ (x, a) * n54_f_OmW ps₁ n₁ (n54_f_act g₂ (x, a))) ∧
    (∀ x : ℂ, 0 < x.im → ∀ a, n54_f_LamW ps₁₂ n₁₂ (x, a) =
      n54_f_LamW ps₁ n₁ (n54_f_act g₂ (x, a)) * n54_f_LamW ps₂ n₂ (x, a)) ∧
    (∀ (ps : List (ℤ × ℤ)) (n₀ : ℤ) (ps' : List (ℤ × ℤ)) (n₀' : ℤ),
      wordSigma ps n₀ = wordSigma ps' n₀' → ∀ V : Set ℂ, IsOpen V → IsPreconnected V →
      (∃ x ∈ V, x.im < 0) →
      (∀ a i j, DifferentiableOn ℂ (fun x ↦ n54_f_OmW ps n₀ (x, a) i j) V) →
      (∀ a i j, DifferentiableOn ℂ (fun x ↦ n54_f_OmW ps' n₀' (x, a) i j) V) →
      (∀ x ∈ V, ∀ a, n54_f_OmW ps n₀ (x, a) = n54_f_OmW ps' n₀' (x, a)) ∧
        (∀ x ∈ V, 0 < x.im → ∀ a, n54_f_LamW ps n₀ (x, a) = n54_f_LamW ps' n₀' (x, a))) :=
  ⟨⟨n58_c_U_open g₁ g₂, n58_c_U_preconnected (h₂ ▸ n54_f_det_word ps₂ n₂) hc₁ hc₂ hc₁₂,
      n58_c_U_eq (h₂ ▸ n54_f_det_word ps₂ n₂) hc₁ hc₂ hc₁₂⟩,
    fun _ hx a ↦ n58_c_thm30_i h₁ h₂ h₁₂ hp₁ hp₂ hp₁₂ hc₁ hc₂ hc₁₂ hx a,
    fun _ hx a ↦ n58_c_thm30_ii h₁ h₂ h₁₂ hp₁ hp₂ hp₁₂ hc₁ hc₂ hc₁₂ hx a,
    fun ps n₀ ps' n₀' hw _ hV hVc hlow hH hH' ↦ n58_c_words ps n₀ ps' n₀' hw hV hVc hlow hH hH'⟩

end MockTheta.N58
