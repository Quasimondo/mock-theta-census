module

public import MockTheta.N58CShift
public import MockTheta.N54FThm24
import Mathlib.Tactic

/-!
# Lemma C of v37: covariance of `Ω_g` under the lattice `a → a + 1, a + x`

Points are `P = (x, a)` (modulus first), `Ω_g = n54_f_OmW ps n₀` along a word
`g = T^{n_k}·Σ_{m_k} ⋯ Σ_{m_1}·T^{n₀}` (`wordSigma ps n₀`).

* `n58_c_Good`: at `x`, every step of the word acts at allowed moduli (`P_j ∈ ℂ \ (−∞, 0]`,
  `P_j′ ∈ ℂ \ [0, ∞)`, no vanishing denominators); true for every word if `Im x ≠ 0`
  (`n58_c_Good_im`) and for a positive word on `cx + d ∉ (−∞, 0]` (`n58_c_Good_pos`);
* `n58_c_lemmaC_uv`: `Ω_g(a + u + vx) = 𝐌_v(z, q)⁻¹·Ω_g(a)·𝐌_{vD−uC}(z_g, q_g)` for all
  `u, v ∈ ℤ`;
* `n58_lemmaC`: **Lemma C** of v37.
-/

@[expose] public section

open Complex Set
open scoped Real

noncomputable section

namespace MockTheta.N58

open MockTheta MockTheta.N21 MockTheta.N27 MockTheta.N33 MockTheta.N54 QSeries.Modular

/-- At `x` every step of the word acts at allowed moduli. -/
def n58_c_Good (ps : List (ℤ × ℤ)) (n₀ : ℤ) (x : ℂ) : Prop :=
  ∀ t ∈ ps.tails, ∀ p l, t = p :: l →
    n54_f_den (wordSigma l n₀) (x, 0) ≠ 0 ∧ (n54_f_act (wordSigma l n₀) (x, 0)).1 ∈ slitPlane ∧
      n54_f_den (Sigma p.2 * wordSigma l n₀) (x, 0) ≠ 0 ∧
      -(n54_f_act (Sigma p.2 * wordSigma l n₀) (x, 0)).1 ∈ slitPlane

lemma n58_c_Good_cons {p : ℤ × ℤ} {l : List (ℤ × ℤ)} {n₀ : ℤ} {x : ℂ}
    (h : n58_c_Good (p :: l) n₀ x) :
    n58_c_Good l n₀ x ∧ n54_f_den (wordSigma l n₀) (x, 0) ≠ 0 ∧
      (n54_f_act (wordSigma l n₀) (x, 0)).1 ∈ slitPlane ∧
      n54_f_den (Sigma p.2 * wordSigma l n₀) (x, 0) ≠ 0 ∧
      -(n54_f_act (Sigma p.2 * wordSigma l n₀) (x, 0)).1 ∈ slitPlane :=
  ⟨fun t ht ↦ h t (by rw [List.tails_cons]; exact List.mem_cons_of_mem _ ht),
    h _ (by rw [List.tails_cons]; exact List.mem_cons_self) p l rfl⟩

lemma n58_c_Good_im (ps : List (ℤ × ℤ)) (n₀ : ℤ) {x : ℂ} (hx : x.im ≠ 0) :
    n58_c_Good ps n₀ x := by
  intro t _ p l _
  have hdg := n54_f_det_word l n₀
  have hdS : (Sigma p.2 * wordSigma l n₀).det = 1 := by
    rw [Matrix.det_mul, n54_f_det_Sigma, hdg, one_mul]
  obtain ⟨d1, i1⟩ := n54_f_act_im _ hdg (P := (x, 0)) hx
  obtain ⟨d2, i2⟩ := n54_f_act_im _ hdS (P := (x, 0)) hx
  refine ⟨d1, Complex.mem_slitPlane_iff.2 (Or.inr ?_), d2,
    Complex.mem_slitPlane_iff.2 (Or.inr ?_)⟩
  · rw [i1]; exact div_ne_zero hx (Complex.normSq_pos.2 d1).ne'
  · rw [Complex.neg_im, i2, neg_ne_zero]; exact div_ne_zero hx (Complex.normSq_pos.2 d2).ne'

lemma n58_c_Good_pos {c d n₀ : ℤ} {ps : List (ℤ × ℤ)}
    (hpos : ∀ t ∈ ps.tails, ∀ p l, t = p :: l → n54_f_StepPos c d n₀ p l) {x : ℂ}
    (hx : (c : ℂ) * x + d ∈ slitPlane) : n58_c_Good ps n₀ x :=
  fun t ht p l htl ↦ n54_f_dom (hpos t ht p l htl) (P := (x, 0)) hx

lemma n58_c_qOf_add_int (x : ℂ) (n : ℤ) : qOf (x + n) = qOf x := by
  rw [qOf, qOf, show 2 * π * I * (x + n) = 2 * π * I * x + n * (2 * π * I) by ring,
    Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]

/-- `Ω` of `p :: l` is `Ω` of `l` times one level `Φ` at `P_j = g_l·P`. -/
lemma n58_c_OmW_cons (p : ℤ × ℤ) (l : List (ℤ × ℤ)) (n₀ : ℤ) {P : ℂ × ℂ}
    (hd : n54_f_den (wordSigma l n₀) P ≠ 0) :
    n54_f_OmW (p :: l) n₀ P = n54_f_OmW l n₀ P *
      n58_c_Phi (n54_f_act (wordSigma l n₀) P).1 p.2 (n54_f_act (wordSigma l n₀) P).2 := by
  simp only [n54_f_OmW, n58_c_Phi]
  rw [n54_f_act_mul _ _ _ hd, n54_f_act_Sigma, Matrix.mul_assoc]

/-- The image of the shifted point: `g·(x, a + u + vx) = (ξ, α + u′ + v′ξ)` with
`u′ = uA − vB`, `v′ = vD − uC`. -/
lemma n58_c_act_shift (g : Matrix (Fin 2) (Fin 2) ℤ) (hg : g.det = 1) {x a : ℂ}
    (hd : n54_f_den g (x, a) ≠ 0) (u v : ℤ) :
    n54_f_act g (x, a + u + v * x) = ((n54_f_act g (x, a)).1,
      (n54_f_act g (x, a)).2 + ((u * g 0 0 - v * g 0 1 : ℤ) : ℂ) +
        ((v * g 1 1 - u * g 1 0 : ℤ) : ℂ) * (n54_f_act g (x, a)).1) := by
  rw [Matrix.det_fin_two] at hg
  have hg' : ((g 0 0 : ℂ) * g 1 1 - g 0 1 * g 1 0) = 1 := by exact_mod_cast hg
  simp only [n54_f_act, n54_f_den] at hd ⊢
  ext
  · rfl
  · simp only
    push_cast
    rw [div_eq_iff hd, add_mul, add_mul, div_mul_cancel₀ _ hd, mul_assoc, div_mul_cancel₀ _ hd]
    linear_combination (-(u : ℂ) - v * x) * hg'

/-- **Lemma C for every lattice vector**: where the word is good,
`Ω_g(x, a + u + vx) = 𝐌_v(e(a), e(x))⁻¹·Ω_g(x, a)·𝐌_{vD−uC}(e(a_g), e(x_g))`,
`g = (A B; C D)`, `(x_g, a_g) = g·(x, a)`. -/
theorem n58_c_lemmaC_uv (ps : List (ℤ × ℤ)) (n₀ : ℤ) {x : ℂ} (hG : n58_c_Good ps n₀ x)
    (a : ℂ) (u v : ℤ) :
    n54_f_OmW ps n₀ (x, a + u + v * x) =
      (n58_c_M (qOf x) (cexp (2 * π * I * a)) v)⁻¹ * n54_f_OmW ps n₀ (x, a) *
        n58_c_M (qOf (n54_f_act (wordSigma ps n₀) (x, a)).1)
          (cexp (2 * π * I * (n54_f_act (wordSigma ps n₀) (x, a)).2))
          (v * wordSigma ps n₀ 1 1 - u * wordSigma ps n₀ 1 0) := by
  induction ps with
  | nil =>
    simp only [n54_f_OmW, wordSigma, n54_f_act_Tpow, n58_c_qOf_add_int]
    simp [Tpow, Matrix.nonsing_inv_mul _ (n58_c_M_unit (qOf_ne_zero x) (Complex.exp_ne_zero _) v)]
  | cons p l ih =>
    obtain ⟨hGl, hd1, hξ, hd2, hξ'⟩ := n58_c_Good_cons hG
    set g := wordSigma l n₀ with hg
    have hdg : g.det = 1 := n54_f_det_word l n₀
    have hd1' : n54_f_den g (x, a) ≠ 0 := hd1
    have hd1'' : n54_f_den g (x, a + u + v * x) ≠ 0 := hd1
    set ξ := (n54_f_act g (x, a)).1 with hξdef
    set α := (n54_f_act g (x, a)).2 with hαdef
    have hξ1 : ξ ∈ slitPlane := hξ
    have hρ : 2 * (p.2 : ℂ) * ξ - 1 ≠ 0 := by
      have h := n54_f_den_mul (Sigma p.2) g (x, a) hd1'
      have h2 : n54_f_den (Sigma p.2 * g) (x, a) ≠ 0 := hd2
      rw [h] at h2
      have h3 := left_ne_zero_of_mul h2
      refine fun h0 ↦ h3 ?_
      rw [hξdef] at h0
      simp [n54_f_den, Sigma]
      linear_combination h0
    have hξ'1 : -(-ξ / (2 * (p.2 : ℂ) * ξ - 1)) ∈ slitPlane := by
      have e : (n54_f_act (Sigma p.2 * g) (x, 0)).1 =
          (n54_f_act (Sigma p.2) (n54_f_act g (x, a))).1 := by
        rw [← n54_f_act_mul _ _ _ hd1']; rfl
      rw [e, n54_f_act_Sigma] at hξ'
      exact hξ'
    have hM := n58_c_M_unit (qOf_ne_zero ξ) (Complex.exp_ne_zero (2 * π * I * α))
      (v * g 1 1 - u * g 1 0)
    rw [n58_c_OmW_cons p l n₀ hd1'', n58_c_OmW_cons p l n₀ hd1', ih hGl,
      n58_c_act_shift g hdg hd1' u v]
    rw [← hg]
    simp only [← hξdef, ← hαdef]
    rw [n58_c_Phi_shift hξ1 hρ hξ'1]
    simp only [Matrix.mul_assoc]
    rw [← Matrix.mul_assoc (n58_c_M (qOf ξ) _ _) (n58_c_M (qOf ξ) _ _)⁻¹,
      Matrix.mul_nonsing_inv _ hM, Matrix.one_mul]
    -- the end point
    have hd2' : n54_f_den (Sigma p.2 * g) (x, a) ≠ 0 := hd2
    have e1 : wordSigma (p :: l) n₀ = Tpow p.1 * (Sigma p.2 * g) := by
      simp [wordSigma, hg, Matrix.mul_assoc]
    have e2 : n54_f_act (wordSigma (p :: l) n₀) (x, a) =
        ((-ξ / (2 * p.2 * ξ - 1)) + p.1, α / (2 * p.2 * ξ - 1)) := by
      rw [e1, n54_f_act_mul _ _ _ hd2', n54_f_act_mul _ _ _ hd1', n54_f_act_Sigma,
        n54_f_act_Tpow]
    rw [e2]
    simp only [n58_c_qOf_add_int]
    congr 4
    rw [e1]
    simp [Tpow, Sigma, Matrix.mul_apply, Fin.sum_univ_two, Matrix.vecMul, dotProduct]
    ring

/-- **Lemma C** of v37 (covariance). Let `g = (A B; C D) ∈ Γ₀(2)`, `C > 0`, with its word
`T^{n_k}·Σ_{m_k} ⋯ Σ_{m_1}·T^{n₀}` and `Ω_g` along it. For `a ∈ ℂ`, `Cx + D ∉ (−∞, 0]`, with
`z = e^{2πia}`, `q = e^{2πix}`, `z_g = e^{2πia/(Cx+D)}`, `q_g = e^{2πi g·x}`:
(C1) `Ω_g(a + x, x) = 𝐀(z)⁻¹·Ω_g(a, x)·𝐌_D(z_g, q_g)`,
(C2) `Ω_g(a + 1, x) = Ω_g(a, x)·𝐌_{−C}(z_g, q_g)`.

Scope: points are `(x, a)`; the word is any word `wordSigma ps n₀ = g` with the positivity of
Lemma W at every step (`n54_f_StepPos`, which the Euclid word has: `n54_f_wordPos`); `𝐌_n` is
`n58_c_M q z n`. Neither `Γ₀(2)` nor `C > 0` is used beyond that hypothesis. The general
lattice vector `u + vx` (`n58_c_lemmaC_uv`) holds for every word wherever its moduli are
allowed, in particular for every word when `Im x ≠ 0`.
[formalises: v37 Lemma C] -/
theorem n58_lemmaC {A B C D : ℤ} (ps : List (ℤ × ℤ)) (n₀ : ℤ)
    (hw : wordSigma ps n₀ = !![A, B; C, D])
    (hpos : ∀ t ∈ ps.tails, ∀ p l, t = p :: l → n54_f_StepPos C D n₀ p l) {x : ℂ}
    (hx : (C : ℂ) * x + D ∈ slitPlane) (a : ℂ) :
    n54_f_OmW ps n₀ (x, a + x) =
        (n54_f_A (qOf x) (cexp (2 * π * I * a)))⁻¹ * n54_f_OmW ps n₀ (x, a) *
          n58_c_M (qOf ((A * x + B) / (C * x + D))) (cexp (2 * π * I * (a / (C * x + D)))) D ∧
      n54_f_OmW ps n₀ (x, a + 1) = n54_f_OmW ps n₀ (x, a) *
          n58_c_M (qOf ((A * x + B) / (C * x + D))) (cexp (2 * π * I * (a / (C * x + D))))
            (-C) := by
  have hG := n58_c_Good_pos hpos hx
  have h1 := n58_c_lemmaC_uv ps n₀ hG a 0 1
  have h2 := n58_c_lemmaC_uv ps n₀ hG a 1 0
  simp only [hw, n54_f_act, n54_f_den] at h1 h2
  simp only [Int.cast_zero, Int.cast_one, add_zero, one_mul, zero_mul, sub_zero, zero_sub,
    n58_c_M_one, n58_c_M_zero, inv_one] at h1 h2
  simp at h1 h2
  exact ⟨h1, h2⟩

end MockTheta.N58
