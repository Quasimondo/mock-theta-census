module

public import MockTheta.N54FThm24
import Mathlib.Tactic

/-!
# Theorem 24 of v33, whole: `Λ_g` is elementary

`Λ_g = C_T^{n_k}·D_k ⋯ D₁·C_T^{n₀}` (`n54_f_LamW`) with `D_j = Δ(P_j′)⁻¹·E^{m_j}·Δ(P_j)`. The
factor `δ` of `Δ = diag(1, δ, δ)` is defined through the series `P`, `c` of v12; by Theorem 20 it
is the elementary function `δ = e^{πi/4}·q^{−5/24}·p^{1/24}·e^{−πia − πia²/(2x)}/(2√x)`
(`n54_f_del_eq`). So `Λ_g` is the same product with this closed form:

* `n58_delE`, `n58_DelE`, `n58_LamE`: the closed-form `δ`, `Δ` and the product;
* `n58_LamW_eq`: `n54_f_LamW = n58_LamE` at every point with `Im x > 0`, along every word;
* `n58_theorem24`: **Theorem 24** of v33 (all clauses).
-/

@[expose] public section

open Complex Set
open scoped QTheory Real ComplexConjugate

noncomputable section

namespace MockTheta.N58

open MockTheta.Z9 MockTheta.N21 MockTheta.N27 MockTheta.N33 MockTheta.N54 QSeries.Modular

/-- The elementary function `δ(a, x) = e^{πi/4}·q^{−5/24}·p^{1/24}·e^{−πia − πia²/(2x)}/(2√x)`. -/
def n58_delE (x a : ℂ) : ℂ :=
  cexp (π * I / 4) / (2 * Complex.sqrt x) *
    cexp (2 * π * I * (-(5 * x / 24)) + 2 * π * I * (1 / 24 * (-1 / x) / 2) +
      (-(π * I * a) - π * I * a ^ 2 / (2 * x)))

/-- `Δ = diag(1, δ, δ)` with the elementary `δ`. -/
def n58_DelE (x a : ℂ) : Matrix (Fin 3) (Fin 3) ℂ :=
  !![1, 0, 0; 0, n58_delE x a, 0; 0, 0, n58_delE x a]

/-- `D_j` with the elementary `Δ`. -/
def n58_DjE (m : ℤ) (Q Q' : ℂ × ℂ) : Matrix (Fin 3) (Fin 3) ℂ :=
  (n58_DelE Q'.1 Q'.2)⁻¹ * n54_f_E ^ m.natAbs * n58_DelE Q.1 Q.2

/-- `Λ_g = C_T^{n_k}·D_k ⋯ D₁·C_T^{n₀}` with the elementary `Δ`. -/
def n58_LamE : List (ℤ × ℤ) → ℤ → ℂ × ℂ → Matrix (Fin 3) (Fin 3) ℂ
  | [], n₀, _ => n54_f_CT ^ n₀
  | p :: l, n₀, P => n54_f_CT ^ p.1 *
      n58_DjE p.2 (n54_f_act (wordSigma l n₀) P) (n54_f_act (Sigma p.2 * wordSigma l n₀) P) *
        n58_LamE l n₀ P

lemma n58_Del_eq {x : ℂ} (hx : 0 < x.im) (a : ℂ) : n27_d_Del x a = n58_DelE x a := by
  rw [n27_d_Del, n58_DelE, n54_f_del_eq hx, n58_delE]

/-- Along every word, at every point with `Im x > 0`, `Λ_g` is the elementary product. -/
theorem n58_LamW_eq (ps : List (ℤ × ℤ)) (n₀ : ℤ) {P : ℂ × ℂ} (hP : 0 < P.1.im) :
    n54_f_LamW ps n₀ P = n58_LamE ps n₀ P := by
  induction ps with
  | nil => rfl
  | cons p l ih =>
    obtain ⟨hdQ, hQi⟩ := n54_f_act_upper _ (n54_f_det_word l n₀) hP
    have e1 : n54_f_act (Sigma p.2 * wordSigma l n₀) P =
        n54_f_act (Sigma p.2) (n54_f_act (wordSigma l n₀) P) := n54_f_act_mul _ _ _ hdQ
    have hQ'i := (n54_f_act_upper _ (n54_f_det_Sigma p.2) hQi).2
    simp only [n54_f_LamW, n58_LamE, n54_f_Dj, n58_DjE, ih]
    rw [n58_Del_eq hQi, e1, n58_Del_eq hQ'i]

/-- **Theorem 24** of v33. Let `g = (a b; c d) ∈ Γ₀(2)`.
(i) For `c > 0`, with the word `g = T^{n_k}·Σ_{m_k} ⋯ Σ_{m_1}·T^{n₀}` of Lemma W (`m_j ≥ 1`) and
`Ω_g`, `Λ_g` built along it: for `Im x > 0`, `𝐉(g·(a, x)) = Λ_g·𝐉(a; x)·Ω_g`; `Λ_g` has the
block form `diag(1, 2 × 2)` and is elementary. (ii) `Ω_g` is holomorphic in `(a, x)` where
`cx + d ∉ (−∞, 0]`. (iii) For `c < 0`, with `g* = (a −b; −c d)`, `Ω_g = conj Ω_{g*}(−ā, −x̄)` and
`Λ_g` likewise, (i) holds and `Ω_g` is holomorphic where `cx + d ∉ (−∞, 0]`.

Scope: (i)–(iii) as in `n54_f_theorem24` (points `(x, a)`, the positive Euclid word of Lemma W,
holomorphy entrywise and joint). "Elementary" is: along every word and at every point with
`Im x > 0`, `Λ_g` equals the product `n58_LamE` of the constant matrices `C_T^n`, `E^m` and
`diag(1, δ, δ)^{±1}` with `δ` the closed form `e^{πi/4}q^{−5/24}p^{1/24}e^{−πia−πia²/(2x)}/(2√x)`
(`√` principal); for `c < 0` this applies at the reflected point `(−x̄, −ā)`, also above the axis.
[formalises: v33 Theorem 24] -/
theorem n58_theorem24 (a b c d : ℤ) (hdet : a * d - b * c = 1) (heven : Even c) :
    ((∀ hc : 0 < c, type_of% (n54_f_thm24_pos a b c d hdet hc heven)) ∧
      (∀ hc : c < 0, type_of% (n54_f_thm24_neg a b c d hdet hc heven))) ∧
    ∀ (ps : List (ℤ × ℤ)) (n₀ : ℤ) (P : ℂ × ℂ), 0 < P.1.im →
      n54_f_LamW ps n₀ P = n58_LamE ps n₀ P :=
  ⟨n54_f_theorem24 a b c d hdet heven, fun ps n₀ _ hP ↦ n58_LamW_eq ps n₀ hP⟩

end MockTheta.N58
