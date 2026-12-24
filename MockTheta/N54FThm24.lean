module

public import MockTheta.N54FLemmaSigma
public import MockTheta.N54FThm23
public import MockTheta.Words
public import Mathlib.LinearAlgebra.Matrix.ZPow
import Mathlib.Tactic

/-!
# Theorem 24 of v33: the cocycle `Ω_g` along the Euclid word

Points are pairs `P = (x, a)` (modulus first, as in `n33_S x a`); `g = (A B; C D)` acts by
`g·(x, a) = ((Ax + B)/(Cx + D), a/(Cx + D))`.

* `n54_f_act`: the action; `n54_f_act_mul`: it is an action where the denominators do not vanish;
* `n54_f_OmW`, `n54_f_LamW`: `Ω_g` and `Λ_g` of a word `T^{n_k}·Σ_{m_k} ⋯ Σ_{m_1}·T^{n₀}`
  (`MockTheta.wordSigma`), with `P_j` the image of `(x, a)` under the partial word;
* `n54_f_word`: `𝐉(g·P) = Λ_g(P)·𝐉(P)·Ω_g(P)` for every word, `Im x > 0`;
* `n54_f_theorem24`: **Theorem 24 (i)** of v33.
-/

@[expose] public section

open Complex Matrix
open scoped QTheory Real ComplexConjugate

noncomputable section

namespace MockTheta.N54

open MockTheta.Z9 MockTheta.N21 MockTheta.N27 MockTheta.N33

/-- The denominator `Cx + D` of `g = (A B; C D)` at `P = (x, a)`. -/
def n54_f_den (g : Matrix (Fin 2) (Fin 2) ℤ) (P : ℂ × ℂ) : ℂ := g 1 0 * P.1 + g 1 1

/-- `g·(x, a) = ((Ax + B)/(Cx + D), a/(Cx + D))`. -/
def n54_f_act (g : Matrix (Fin 2) (Fin 2) ℤ) (P : ℂ × ℂ) : ℂ × ℂ :=
  ((g 0 0 * P.1 + g 0 1) / n54_f_den g P, P.2 / n54_f_den g P)

lemma n54_f_frac {α β γ δ Y D : ℂ} (hD : D ≠ 0) :
    (α * (Y / D) + β) / (γ * (Y / D) + δ) = (α * Y + β * D) / (γ * Y + δ * D) := by
  rw [mul_div_assoc', mul_div_assoc', div_add' _ _ _ hD, div_add' _ _ _ hD,
    div_div_div_cancel_right₀ hD]

lemma n54_f_den_mul (M N : Matrix (Fin 2) (Fin 2) ℤ) (P : ℂ × ℂ) (hN : n54_f_den N P ≠ 0) :
    n54_f_den (M * N) P = n54_f_den M (n54_f_act N P) * n54_f_den N P := by
  simp only [n54_f_den, n54_f_act, Matrix.mul_apply, Fin.sum_univ_two] at hN ⊢
  rw [add_mul, mul_assoc, div_mul_cancel₀ _ hN]
  push_cast
  ring

lemma n54_f_act_mul (M N : Matrix (Fin 2) (Fin 2) ℤ) (P : ℂ × ℂ) (hN : n54_f_den N P ≠ 0) :
    n54_f_act (M * N) P = n54_f_act M (n54_f_act N P) := by
  have h := n54_f_den_mul M N P hN
  ext
  · simp only [n54_f_act, n54_f_den, Matrix.mul_apply, Fin.sum_univ_two] at hN ⊢
    rw [n54_f_frac hN]
    push_cast
    congr 1 <;> ring
  · simp only [n54_f_act]
    rw [h, mul_comm, div_div]
    rfl

/-- For `det g = 1` and `Im x > 0`: `Cx + D ≠ 0` and `Im(g·x) = Im x/|Cx + D|²`. -/
lemma n54_f_act_upper (g : Matrix (Fin 2) (Fin 2) ℤ) (hg : g.det = 1) {P : ℂ × ℂ}
    (hP : 0 < P.1.im) : n54_f_den g P ≠ 0 ∧ 0 < (n54_f_act g P).1.im := by
  rw [Matrix.det_fin_two] at hg
  have hd : n54_f_den g P ≠ 0 := by
    intro h
    have h1 := congrArg Complex.im h
    have h2 := congrArg Complex.re h
    simp [n54_f_den] at h1 h2
    rcases h1 with h1 | h1
    · rw [h1] at h2 hg; simp at h2; rw [h2] at hg; simp at hg
    · exact hP.ne' h1
  refine ⟨hd, ?_⟩
  have : (n54_f_act g P).1.im = P.1.im / Complex.normSq (n54_f_den g P) := by
    simp only [n54_f_act, Complex.div_im]
    simp only [n54_f_den, Complex.normSq_apply]
    simp
    have hg' : ((g 0 0 : ℝ) * g 1 1 - g 0 1 * g 1 0) = 1 := by exact_mod_cast hg
    rw [div_sub_div_same, div_left_inj₀ (by
      have := Complex.normSq_pos.2 hd
      simpa [n54_f_den, Complex.normSq_apply] using this.ne')]
    linear_combination P.1.im * hg'
  rw [this]
  exact div_pos hP (Complex.normSq_pos.2 hd)

lemma n54_f_det_Tpow (n : ℤ) : (Tpow n).det = 1 := by simp [Tpow, Matrix.det_fin_two]

lemma n54_f_det_Sigma (m : ℤ) : (Sigma m).det = 1 := by simp [Sigma, Matrix.det_fin_two]

lemma n54_f_det_word (ps : List (ℤ × ℤ)) (n₀ : ℤ) : (wordSigma ps n₀).det = 1 := by
  induction ps with
  | nil => exact n54_f_det_Tpow n₀
  | cons p l ih =>
    simp only [wordSigma, Matrix.det_mul, n54_f_det_Tpow, n54_f_det_Sigma, ih, mul_one]

lemma n54_f_act_Tpow (n : ℤ) (P : ℂ × ℂ) : n54_f_act (Tpow n) P = (P.1 + n, P.2) := by
  simp [n54_f_act, n54_f_den, Tpow]

lemma n54_f_act_Sigma (m : ℤ) (P : ℂ × ℂ) :
    n54_f_act (Sigma m) P = (-P.1 / (2 * m * P.1 - 1), P.2 / (2 * m * P.1 - 1)) := by
  simp only [n54_f_act, n54_f_den, Sigma]
  simp
  constructor <;> ring

/-- `Ω_g` along the word: the factors `𝐒(P_j)⁻¹·𝐒ᶜ(P_j′)` accumulate on the right. -/
def n54_f_OmW : List (ℤ × ℤ) → ℤ → ℂ × ℂ → Matrix (Fin 3) (Fin 3) ℂ
  | [], _, _ => 1
  | p :: l, n₀, P =>
    n54_f_OmW l n₀ P * (n33_S (n54_f_act (wordSigma l n₀) P).1 (n54_f_act (wordSigma l n₀) P).2)⁻¹ *
      n54_f_Sc (n54_f_act (Sigma p.2 * wordSigma l n₀) P).1
        (n54_f_act (Sigma p.2 * wordSigma l n₀) P).2

/-- `D_j = Δ(P_j′)⁻¹·E^{m_j}·Δ(P_j)`. -/
def n54_f_Dj (m : ℤ) (Q Q' : ℂ × ℂ) : Matrix (Fin 3) (Fin 3) ℂ :=
  (n27_d_Del Q'.1 Q'.2)⁻¹ * n54_f_E ^ m.natAbs * n27_d_Del Q.1 Q.2

/-- `Λ_g = C_T^{n_k}·D_k ⋯ D₁·C_T^{n₀}` along the word. -/
def n54_f_LamW : List (ℤ × ℤ) → ℤ → ℂ × ℂ → Matrix (Fin 3) (Fin 3) ℂ
  | [], n₀, _ => n54_f_CT ^ n₀
  | p :: l, n₀, P => n54_f_CT ^ p.1 *
      n54_f_Dj p.2 (n54_f_act (wordSigma l n₀) P) (n54_f_act (Sigma p.2 * wordSigma l n₀) P) *
        n54_f_LamW l n₀ P

lemma n54_f_CT_det : IsUnit n54_f_CT.det :=
  Matrix.isUnit_det_of_right_inverse n54_f_CT_CTi

/-- Theorem 21 (T) for `T^n`, `n ∈ ℤ`. -/
lemma n54_f_Jq_Tz {x : ℂ} (hx : 0 < x.im) (a : ℂ) (n : ℤ) :
    n27_d_Jq (x + n) a = n54_f_CT ^ n * n27_d_Jq x a := by
  induction n using Int.induction_on with
  | zero => simp
  | succ k ih =>
    push_cast at ih ⊢
    have hk : 0 < (x + k).im := by simpa using hx
    rw [show x + ((k : ℂ) + 1) = x + k + 1 by ring, n54_f_Jq_T hk, ih,
      add_comm (k : ℤ) 1, Matrix.zpow_one_add n54_f_CT_det, Matrix.mul_assoc]
  | pred k ih =>
    have hk : 0 < (x + (-(k : ℤ) - 1 : ℤ)).im := by simpa using hx
    have e := n54_f_Jq_T hk a
    rw [show x + ((-(k : ℤ) - 1 : ℤ) : ℂ) + 1 = x + (-(k : ℤ) : ℤ) by push_cast; ring, ih] at e
    rw [show (-(k : ℤ) - 1 : ℤ) = -1 + -(k : ℤ) by ring, Matrix.zpow_add n54_f_CT_det,
      Matrix.zpow_neg_one, Matrix.mul_assoc, e, ← Matrix.mul_assoc,
      Matrix.nonsing_inv_mul _ n54_f_CT_det, Matrix.one_mul]
    congr 2; push_cast; ring

/-- **The cocycle along any word** (proof of v33 Theorem 24 (i)): for `Im x > 0`,
`𝐉(g·P) = Λ_g(P)·𝐉(P)·Ω_g(P)` with `g = T^{n_k}·Σ_{m_k} ⋯ Σ_{m_1}·T^{n₀}`. -/
theorem n54_f_word (ps : List (ℤ × ℤ)) (n₀ : ℤ) {P : ℂ × ℂ} (hP : 0 < P.1.im) :
    n27_d_Jq (n54_f_act (wordSigma ps n₀) P).1 (n54_f_act (wordSigma ps n₀) P).2 =
      n54_f_LamW ps n₀ P * n27_d_Jq P.1 P.2 * n54_f_OmW ps n₀ P := by
  induction ps with
  | nil =>
    simp only [wordSigma, n54_f_act_Tpow, n54_f_LamW, n54_f_OmW, Matrix.mul_one]
    exact n54_f_Jq_Tz hP P.2 n₀
  | cons p l ih =>
    set Q := n54_f_act (wordSigma l n₀) P with hQ
    obtain ⟨hdQ, hQi⟩ := n54_f_act_upper _ (n54_f_det_word l n₀) hP
    obtain ⟨hdS, -⟩ := n54_f_act_upper _ (n54_f_det_Sigma p.2) hQi
    have e1 : n54_f_act (Sigma p.2 * wordSigma l n₀) P = n54_f_act (Sigma p.2) Q :=
      n54_f_act_mul _ _ _ hdQ
    have hQ'i := (n54_f_act_upper _ (n54_f_det_Sigma p.2) hQi).2
    obtain ⟨hdT, -⟩ := n54_f_act_upper _ (n54_f_det_Tpow p.1) hQ'i
    have hd2 : n54_f_den (Sigma p.2 * wordSigma l n₀) P ≠ 0 := by
      rw [n54_f_den_mul _ _ _ hdQ]; exact mul_ne_zero hdS hdQ
    have e2 : n54_f_act (wordSigma (p :: l) n₀) P =
        n54_f_act (Tpow p.1) (n54_f_act (Sigma p.2) Q) := by
      rw [show wordSigma (p :: l) n₀ = Tpow p.1 * (Sigma p.2 * wordSigma l n₀) by
        simp [wordSigma, Matrix.mul_assoc], n54_f_act_mul _ _ _ hd2, e1]
    rw [e2, n54_f_act_Tpow, n54_f_Jq_Tz hQ'i]
    simp only [n54_f_LamW, n54_f_OmW, n54_f_Dj, e1, n54_f_act_Sigma]
    rw [n54_f_act_Sigma] at hQ'i
    have hS := n54_f_lemmaSigma hQi Q.2 p.2
    rw [hS, ih]
    simp only [Matrix.mul_assoc]
    rfl

/-! ### The block form of `Λ_g` -/

/-- Block form `diag(1, 2 × 2)`. -/
def n54_f_Blk (M : Matrix (Fin 3) (Fin 3) ℂ) : Prop :=
  M 0 0 = 1 ∧ M 0 1 = 0 ∧ M 0 2 = 0 ∧ M 1 0 = 0 ∧ M 2 0 = 0

lemma n54_f_Blk_mul {M N : Matrix (Fin 3) (Fin 3) ℂ} (hM : n54_f_Blk M) (hN : n54_f_Blk N) :
    n54_f_Blk (M * N) := by
  obtain ⟨a1, a2, a3, a4, a5⟩ := hM
  obtain ⟨b1, b2, b3, b4, b5⟩ := hN
  refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> simp [Matrix.mul_apply, Fin.sum_univ_three, *]

lemma n54_f_Blk_one : n54_f_Blk 1 := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> simp

lemma n54_f_Blk_pow {M : Matrix (Fin 3) (Fin 3) ℂ} (hM : n54_f_Blk M) (n : ℕ) :
    n54_f_Blk (M ^ n) := by
  induction n with
  | zero => simpa using n54_f_Blk_one
  | succ k ih => rw [pow_succ]; exact n54_f_Blk_mul ih hM

lemma n54_f_Blk_CTz (n : ℤ) : n54_f_Blk (n54_f_CT ^ n) := by
  have hCT : n54_f_Blk n54_f_CT := by
    refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> simp [n54_f_CT]
  have hCTi : n54_f_Blk n54_f_CTi := by
    refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> simp [n54_f_CTi]
  obtain ⟨k, rfl | rfl⟩ := Int.eq_nat_or_neg n
  · rw [zpow_natCast]; exact n54_f_Blk_pow hCT k
  · rw [Matrix.zpow_neg_natCast, ← Matrix.inv_pow', Matrix.inv_eq_right_inv n54_f_CT_CTi]
    exact n54_f_Blk_pow hCTi k

lemma n54_f_Blk_Dj {m : ℤ} {Q Q' : ℂ × ℂ} (hQ' : 0 < Q'.1.im) :
    n54_f_Blk (n54_f_Dj m Q Q') := by
  have hd := n54_f_del_ne hQ' Q'.2
  have hinv : (n27_d_Del Q'.1 Q'.2)⁻¹ =
      !![1, 0, 0; 0, (n27_d_del Q'.1 Q'.2)⁻¹, 0; 0, 0, (n27_d_del Q'.1 Q'.2)⁻¹] := by
    refine Matrix.inv_eq_right_inv ?_
    ext i j
    fin_cases i <;> fin_cases j <;> simp [n27_d_Del, Matrix.mul_apply, Fin.sum_univ_three, hd]
  have hE : n54_f_Blk n54_f_E := by
    refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> simp [n54_f_E]
  have h1 : n54_f_Blk (n27_d_Del Q'.1 Q'.2)⁻¹ := by
    rw [hinv]; refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> simp
  have h2 : n54_f_Blk (n27_d_Del Q.1 Q.2) := by
    refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> simp [n27_d_Del]
  exact n54_f_Blk_mul (n54_f_Blk_mul h1 (n54_f_Blk_pow hE _)) h2

lemma n54_f_Blk_LamW (ps : List (ℤ × ℤ)) (n₀ : ℤ) {P : ℂ × ℂ} (hP : 0 < P.1.im) :
    n54_f_Blk (n54_f_LamW ps n₀ P) := by
  induction ps with
  | nil => exact n54_f_Blk_CTz n₀
  | cons p l ih =>
    refine n54_f_Blk_mul (n54_f_Blk_mul (n54_f_Blk_CTz _) (n54_f_Blk_Dj ?_)) ih
    exact (n54_f_act_upper _ (by rw [Matrix.det_mul, n54_f_det_Sigma, n54_f_det_word, one_mul])
      hP).2

/-! ### Theorem 24 (ii): the domain -/

/-- The positivity of the word: at the step `p` with partial word `g_l` both rows of `g_l` and
the second row of `Σ_m·g_l` are positive. -/
def n54_f_StepPos (c d : ℤ) (n₀ : ℤ) (p : ℤ × ℤ) (l : List (ℤ × ℤ)) : Prop :=
  ∀ x : ℝ, 0 < (c : ℝ) * x + d → RowsPos (wordSigma l n₀) x ∧
    0 < ((Sigma p.2 * wordSigma l n₀) 1 0 : ℝ) * x + (Sigma p.2 * wordSigma l n₀) 1 1

/-- **Lemma W with positivity** (v33, from the step `lemmaW_v33`): the word of `g` with, at every
step, the positivity of the linear forms wherever `cx + d > 0`. -/
theorem n54_f_wordPos (a b c d : ℤ) (hdet : a * d - b * c = 1) (hc : 0 < c) (heven : Even c) :
    ∃ (ps : List (ℤ × ℤ)) (n₀ : ℤ), !![a, b; c, d] = wordSigma ps n₀ ∧ (∀ p ∈ ps, 1 ≤ p.2) ∧
      ∀ t ∈ ps.tails, ∀ p l, t = p :: l → n54_f_StepPos c d n₀ p l := by
  induction hk : c.toNat using Nat.strong_induction_on generalizing a b c d with
  | _ k ih =>
  obtain ⟨⟨hc1, hc1c⟩, hm, ⟨hc2lo, hc2hi⟩, hc2even, hdet', hw, -, hzero, hpos⟩ :=
    lemmaW_v33 a b c d hdet hc heven
  set n : ℤ := ⌊(a : ℚ) / c⌋ + 1 with hn
  set m : ℤ := ⌈(c : ℚ) / (2 * ((n * c - a : ℤ) : ℚ))⌉ with hm'
  -- the top step
  have htop : ∀ (l : List (ℤ × ℤ)) (n₀ : ℤ),
      wordSigma l n₀ = !![n * c - a, n * d - b; 2 * m * (n * c - a) - c,
        2 * m * (n * d - b) - d] → n54_f_StepPos c d n₀ (n, m) l := by
    intro l n₀ hl x hx
    rw [hl]
    obtain ⟨h1, h2⟩ := hpos x hx
    refine ⟨⟨by simpa using h1, by simpa using h2⟩, ?_⟩
    simp [Sigma, Matrix.mul_apply, Fin.sum_univ_two]
    linarith
  rcases eq_or_lt_of_le hc2lo with h0 | hlt
  · refine ⟨[(n, m)], n * d - b, ?_, ?_, ?_⟩
    · rw [hw, hzero h0.symm]; rfl
    · intro p hp; rw [List.mem_singleton] at hp; subst hp; exact hm
    · intro t ht p l htl
      simp only [List.tails, List.mem_cons, List.not_mem_nil, or_false] at ht
      rcases ht with rfl | rfl
      · simp only [List.cons.injEq] at htl
        obtain ⟨rfl, rfl⟩ := htl
        exact htop [] _ (hzero h0.symm).symm
      · exact absurd htl (by simp)
  · rw [Matrix.det_fin_two_of] at hdet'
    have hlt' : 2 * m * (n * c - a) - c < c := hc2hi
    obtain ⟨ps, n₀, hw', hps, htails⟩ :=
      ih (2 * m * (n * c - a) - c).toNat (by omega) _ _ _ _ hdet' hlt hc2even rfl
    refine ⟨(n, m) :: ps, n₀, hw.trans ?_, ?_, ?_⟩
    · rw [hw']; rfl
    · intro p hp
      rcases List.mem_cons.mp hp with rfl | hp
      · exact hm
      · exact hps p hp
    · intro t ht p l htl
      rw [List.tails_cons, List.mem_cons] at ht
      rcases ht with rfl | ht
      · simp only [List.cons.injEq] at htl
        obtain ⟨rfl, rfl⟩ := htl
        exact htop ps n₀ hw'.symm
      · intro x hx
        exact htails t ht p l htl x (hpos x hx).2

/-- For `det g = 1` and `Im x ≠ 0`: `Cx + D ≠ 0` and `Im(g·x) = Im x/|Cx + D|²`. -/
lemma n54_f_act_im (g : Matrix (Fin 2) (Fin 2) ℤ) (hg : g.det = 1) {P : ℂ × ℂ}
    (hP : P.1.im ≠ 0) : n54_f_den g P ≠ 0 ∧
      (n54_f_act g P).1.im = P.1.im / Complex.normSq (n54_f_den g P) := by
  rw [Matrix.det_fin_two] at hg
  have hd : n54_f_den g P ≠ 0 := by
    intro h
    have h1 := congrArg Complex.im h
    have h2 := congrArg Complex.re h
    simp [n54_f_den] at h1 h2
    rcases h1 with h1 | h1
    · rw [h1] at h2 hg; simp at h2; rw [h2] at hg; simp at hg
    · exact hP h1
  refine ⟨hd, ?_⟩
  simp only [n54_f_act, Complex.div_im]
  simp only [n54_f_den, Complex.normSq_apply]
  simp
  have hg' : ((g 0 0 : ℝ) * g 1 1 - g 0 1 * g 1 0) = 1 := by exact_mod_cast hg
  rw [div_sub_div_same, div_left_inj₀ (by
    have := Complex.normSq_pos.2 hd
    simpa [n54_f_den, Complex.normSq_apply] using this.ne')]
  linear_combination P.1.im * hg'

lemma n54_f_Sigma_mul_00 (m : ℤ) (g : Matrix (Fin 2) (Fin 2) ℤ) :
    (Sigma m * g) 0 0 = -g 0 0 ∧ (Sigma m * g) 0 1 = -g 0 1 := by
  simp [Sigma, Matrix.mul_apply, Fin.sum_univ_two]

/-- **The moduli of a step lie on the allowed sides**: if `cx + d ∉ (−∞, 0]` and the step is
positive, then `g_l·x ∉ (−∞, 0]` and `Σ_m·g_l·x ∉ [0, ∞)`, with nonvanishing denominators. -/
lemma n54_f_dom {c d n₀ : ℤ} {p : ℤ × ℤ} {l : List (ℤ × ℤ)} (hpos : n54_f_StepPos c d n₀ p l)
    {P : ℂ × ℂ} (hP : (c : ℂ) * P.1 + d ∈ slitPlane) :
    n54_f_den (wordSigma l n₀) P ≠ 0 ∧ (n54_f_act (wordSigma l n₀) P).1 ∈ slitPlane ∧
      n54_f_den (Sigma p.2 * wordSigma l n₀) P ≠ 0 ∧
      -(n54_f_act (Sigma p.2 * wordSigma l n₀) P).1 ∈ slitPlane := by
  have hdg := n54_f_det_word l n₀
  have hdS : (Sigma p.2 * wordSigma l n₀).det = 1 := by
    rw [Matrix.det_mul, n54_f_det_Sigma, hdg, one_mul]
  by_cases hi : P.1.im = 0
  · set r := P.1.re
    have hxr : P.1 = (r : ℂ) := Complex.ext (by simp [r]) (by simp [hi])
    have hcr : 0 < (c : ℝ) * r + d := by
      rw [hxr] at hP
      have := Complex.mem_slitPlane_iff.1 hP
      simp at this
      exact this
    obtain ⟨⟨h1, h2⟩, h3⟩ := hpos r hcr
    obtain ⟨e1, e2⟩ := n54_f_Sigma_mul_00 p.2 (wordSigma l n₀)
    set g := wordSigma l n₀
    set G := Sigma p.2 * wordSigma l n₀
    have hden : n54_f_den g P = (((g 1 0 : ℝ) * r + g 1 1 : ℝ) : ℂ) := by
      simp [n54_f_den, hxr]
    have hden' : n54_f_den G P = (((G 1 0 : ℝ) * r + G 1 1 : ℝ) : ℂ) := by
      simp [n54_f_den, hxr]
    refine ⟨?_, ?_, ?_, ?_⟩
    · rw [hden]; exact_mod_cast h2.ne'
    · have : (n54_f_act g P).1 =
          ((((g 0 0 : ℝ) * r + g 0 1) / ((g 1 0 : ℝ) * r + g 1 1) : ℝ) : ℂ) := by
        rw [n54_f_act, hden, hxr]; push_cast; rfl
      rw [this]
      exact Complex.ofReal_mem_slitPlane.2 (div_pos h1 h2)
    · rw [hden']; exact_mod_cast h3.ne'
    · have : -(n54_f_act G P).1 =
          ((((g 0 0 : ℝ) * r + g 0 1) / ((G 1 0 : ℝ) * r + G 1 1) : ℝ) : ℂ) := by
        rw [n54_f_act, hden', hxr, e1, e2]; push_cast; ring
      rw [this]
      exact Complex.ofReal_mem_slitPlane.2 (div_pos h1 h3)
  · obtain ⟨d1, i1⟩ := n54_f_act_im _ hdg hi
    obtain ⟨d2, i2⟩ := n54_f_act_im _ hdS hi
    refine ⟨d1, Complex.mem_slitPlane_iff.2 (Or.inr ?_), d2,
      Complex.mem_slitPlane_iff.2 (Or.inr ?_)⟩
    · rw [i1]; exact div_ne_zero hi (Complex.normSq_pos.2 d1).ne'
    · rw [Complex.neg_im, i2, neg_ne_zero]; exact div_ne_zero hi (Complex.normSq_pos.2 d2).ne'

lemma n54_f_diff_mul {U : Set (ℂ × ℂ)} {M N : ℂ × ℂ → Matrix (Fin 3) (Fin 3) ℂ}
    (hM : ∀ k l, DifferentiableOn ℂ (fun p ↦ M p k l) U)
    (hN : ∀ k l, DifferentiableOn ℂ (fun p ↦ N p k l) U) (i j : Fin 3) :
    DifferentiableOn ℂ (fun p ↦ (M p * N p) i j) U := by
  simp only [Matrix.mul_apply, Fin.sum_univ_three]
  exact (((hM i 0).mul (hN 0 j)).add ((hM i 1).mul (hN 1 j))).add ((hM i 2).mul (hN 2 j))

lemma n54_f_act_diff (g : Matrix (Fin 2) (Fin 2) ℤ) {p : ℂ × ℂ}
    (h : n54_f_den g (p.2, p.1) ≠ 0) :
    DifferentiableAt ℂ (fun p : ℂ × ℂ ↦
      ((n54_f_act g (p.2, p.1)).2, (n54_f_act g (p.2, p.1)).1)) p := by
  simp only [n54_f_act, n54_f_den] at h ⊢
  exact DifferentiableAt.prodMk (by fun_prop (disch := exact h)) (by fun_prop (disch := exact h))

/-- **`Ω_g` is holomorphic** in `(a, x)` (entrywise, `p = (a, x)`) on `cx + d ∉ (−∞, 0]`,
for a positive word. -/
theorem n54_f_OmW_holo {c d n₀ : ℤ} (ps : List (ℤ × ℤ))
    (hpos : ∀ t ∈ ps.tails, ∀ p l, t = p :: l → n54_f_StepPos c d n₀ p l) (i j : Fin 3) :
    DifferentiableOn ℂ (fun p : ℂ × ℂ ↦ n54_f_OmW ps n₀ (p.2, p.1) i j)
      {p | (c : ℂ) * p.2 + d ∈ slitPlane} := by
  induction ps generalizing i j with
  | nil => simp only [n54_f_OmW]; exact differentiableOn_const _
  | cons q l ih =>
    have hq := hpos _ (by rw [List.tails_cons]; exact List.mem_cons_self) q l rfl
    have ih' := fun i j ↦ ih (fun t ht ↦ hpos t (by
      rw [List.tails_cons]; exact List.mem_cons_of_mem _ ht)) i j
    set g := wordSigma l n₀
    set G := Sigma q.2 * wordSigma l n₀
    have hS : ∀ k m : Fin 3, DifferentiableOn ℂ
        (fun p : ℂ × ℂ ↦ n33_S (n54_f_act g (p.2, p.1)).1 (n54_f_act g (p.2, p.1)).2 k m)
        {p | (c : ℂ) * p.2 + d ∈ slitPlane} := fun k m ↦
      (n33_S_holo k m).comp
        (f := fun p : ℂ × ℂ ↦ ((n54_f_act g (p.2, p.1)).2, (n54_f_act g (p.2, p.1)).1))
        (fun p hp ↦ (n54_f_act_diff g (n54_f_dom hq hp).1).differentiableWithinAt)
        (fun p hp ↦ ⟨Set.mem_univ _, (n54_f_dom hq hp).2.1⟩)
    have hSi : ∀ k m : Fin 3, DifferentiableOn ℂ
        (fun p : ℂ × ℂ ↦ (n33_S (n54_f_act g (p.2, p.1)).1 (n54_f_act g (p.2, p.1)).2)⁻¹ k m)
        {p | (c : ℂ) * p.2 + d ∈ slitPlane} := fun k m ↦
      QSeries.Analytic.differentiableOn_inv_fin_three
        (M := fun p : ℂ × ℂ ↦ n33_S (n54_f_act g (p.2, p.1)).1 (n54_f_act g (p.2, p.1)).2) hS
        (fun p hp ↦ n54_f_S_det_ne (n54_f_dom hq hp).2.1 _) k m
    have hSc : ∀ k m : Fin 3, DifferentiableOn ℂ
        (fun p : ℂ × ℂ ↦ n54_f_Sc (n54_f_act G (p.2, p.1)).1 (n54_f_act G (p.2, p.1)).2 k m)
        {p | (c : ℂ) * p.2 + d ∈ slitPlane} := fun k m ↦
      (n54_f_Sc_holo k m).comp
        (f := fun p : ℂ × ℂ ↦ ((n54_f_act G (p.2, p.1)).2, (n54_f_act G (p.2, p.1)).1))
        (fun p hp ↦ (n54_f_act_diff G (n54_f_dom hq hp).2.2.1).differentiableWithinAt)
        (fun p hp ↦ ⟨Set.mem_univ _, (n54_f_dom hq hp).2.2.2⟩)
    simp only [n54_f_OmW]
    exact n54_f_diff_mul (n54_f_diff_mul ih' hSi) hSc i j

/-- Theorem 24 (i) and (ii) for `c > 0`, along the positive Euclid word. -/
theorem n54_f_thm24_pos (a b c d : ℤ) (hdet : a * d - b * c = 1) (hc : 0 < c)
    (heven : Even c) :
    ∃ (ps : List (ℤ × ℤ)) (n₀ : ℤ), !![a, b; c, d] = wordSigma ps n₀ ∧ (∀ p ∈ ps, 1 ≤ p.2) ∧
      (∀ P : ℂ × ℂ, 0 < P.1.im →
        n27_d_Jq (n54_f_act !![a, b; c, d] P).1 (n54_f_act !![a, b; c, d] P).2 =
          n54_f_LamW ps n₀ P * n27_d_Jq P.1 P.2 * n54_f_OmW ps n₀ P ∧
        n54_f_Blk (n54_f_LamW ps n₀ P)) ∧
      ∀ i j : Fin 3, DifferentiableOn ℂ (fun p : ℂ × ℂ ↦ n54_f_OmW ps n₀ (p.2, p.1) i j)
        {p | (c : ℂ) * p.2 + d ∈ slitPlane} := by
  obtain ⟨ps, n₀, hw, hm, hpos⟩ := n54_f_wordPos a b c d hdet hc heven
  refine ⟨ps, n₀, hw, hm, fun P hP ↦ ⟨?_, n54_f_Blk_LamW ps n₀ hP⟩, n54_f_OmW_holo ps hpos⟩
  rw [hw]
  exact n54_f_word ps n₀ hP

/-- `Ω_g(a, x) := conj Ω_{g*}(−ā, −x̄)` for `c < 0`. -/
def n54_f_OmC (ps : List (ℤ × ℤ)) (n₀ : ℤ) (P : ℂ × ℂ) : Matrix (Fin 3) (Fin 3) ℂ :=
  (n54_f_OmW ps n₀ (-conj P.1, -conj P.2)).map conj

/-- `Λ_g(a, x) := conj Λ_{g*}(−ā, −x̄)` for `c < 0`. -/
def n54_f_LamC (ps : List (ℤ × ℤ)) (n₀ : ℤ) (P : ℂ × ℂ) : Matrix (Fin 3) (Fin 3) ℂ :=
  (n54_f_LamW ps n₀ (-conj P.1, -conj P.2)).map conj

lemma n54_f_act_star (a b c d : ℤ) (P : ℂ × ℂ) :
    n54_f_act !![a, -b; -c, d] (-conj P.1, -conj P.2) =
      (-conj (n54_f_act !![a, b; c, d] P).1, -conj (n54_f_act !![a, b; c, d] P).2) := by
  ext <;> simp [n54_f_act, n54_f_den, map_div₀] <;> ring_nf

lemma n54_f_conj_slit {z : ℂ} : conj z ∈ slitPlane ↔ z ∈ slitPlane := by
  simp [Complex.mem_slitPlane_iff]

/-- Theorem 24 (iii): `c < 0`, by reflection. -/
theorem n54_f_thm24_neg (a b c d : ℤ) (hdet : a * d - b * c = 1) (hc : c < 0)
    (heven : Even c) :
    ∃ (ps : List (ℤ × ℤ)) (n₀ : ℤ), !![a, -b; -c, d] = wordSigma ps n₀ ∧
      (∀ P : ℂ × ℂ, 0 < P.1.im →
        n27_d_Jq (n54_f_act !![a, b; c, d] P).1 (n54_f_act !![a, b; c, d] P).2 =
          n54_f_LamC ps n₀ P * n27_d_Jq P.1 P.2 * n54_f_OmC ps n₀ P) ∧
      ∀ i j : Fin 3, DifferentiableOn ℂ (fun p : ℂ × ℂ ↦ n54_f_OmC ps n₀ (p.2, p.1) i j)
        {p | (c : ℂ) * p.2 + d ∈ slitPlane} := by
  obtain ⟨ps, n₀, hw, -, hJ, hH⟩ :=
    n54_f_thm24_pos a (-b) (-c) d (by linear_combination hdet) (by omega) heven.neg
  refine ⟨ps, n₀, hw, fun P hP ↦ ?_, fun i j ↦ ?_⟩
  · have hP' : 0 < (-conj P.1, -conj P.2).1.im := by simpa using hP
    have h := congrArg (fun M ↦ M.map conj) (hJ _ hP').1
    simp only [Matrix.map_mul] at h
    rw [n54_f_act_star, n54_f_conj_Jq, n54_f_conj_Jq] at h
    exact h
  · have hs : IsOpen {q : ℂ × ℂ | ((-c : ℤ) : ℂ) * (-q.2) + d ∈ slitPlane} :=
      isOpen_slitPlane.preimage (by fun_prop)
    have hG : DifferentiableOn ℂ (fun q : ℂ × ℂ ↦ n54_f_OmW ps n₀ (-q.2, -q.1) i j)
        {q : ℂ × ℂ | ((-c : ℤ) : ℂ) * (-q.2) + d ∈ slitPlane} :=
      (hH i j).comp (f := fun q : ℂ × ℂ ↦ (-q.1, -q.2)) (by fun_prop) (fun q hq ↦ hq)
    refine ((QSeries.Analytic.differentiableOn_conj_conj_prod hs hG).mono ?_).congr ?_
    · intro p hp
      simp only [Set.mem_preimage, Set.mem_ofPred_eq, QSeries.Analytic.conjPair] at hp ⊢
      rw [← n54_f_conj_slit]
      convert hp using 1
      push_cast; simp
    · intro p _
      simp [n54_f_OmC, QSeries.Analytic.conjPair]

/-- **Theorem 24** of v33. Let `g = (a b; c d) ∈ Γ₀(2)`.
(i) For `c > 0`, with the word `g = T^{n_k}·Σ_{m_k} ⋯ Σ_{m_1}·T^{n₀}` of Lemma W (`m_j ≥ 1`) and
`Ω_g`, `Λ_g` built along it (`P_j` = image of `(a, x)` under the partial word,
`D_j = Δ(P_j′)⁻¹·E^{m_j}·Δ(P_j)`): for `Im x > 0`, `𝐉(g·(a, x)) = Λ_g·𝐉(a; x)·Ω_g`, and `Λ_g`
has the block form `diag(1, 2 × 2)`. (ii) `Ω_g` is holomorphic in `(a, x)` where
`cx + d ∉ (−∞, 0]`. (iii) For `c < 0`, with `g* = (a −b; −c d)`, `Ω_g = conj Ω_{g*}(−ā, −x̄)` and
`Λ_g` likewise, (i) holds and `Ω_g` is holomorphic where `cx + d ∉ (−∞, 0]`.

Scope: points are `(x, a)`; the word is the positive Euclid word of Lemma W (`n54_f_wordPos`,
`P_j` via the partial products), and (i) holds for every word (`n54_f_word`); `E^m` is written
`E^{|m|}`; holomorphy is entrywise and joint; "`Λ_g` is elementary" is not stated (it is the
explicit product `n54_f_LamW`).
[formalises: v33 Theorem 24 (i, ii and iii)] -/
theorem n54_f_theorem24 (a b c d : ℤ) (hdet : a * d - b * c = 1) (heven : Even c) :
    (∀ hc : 0 < c, type_of% (n54_f_thm24_pos a b c d hdet hc heven)) ∧
      (∀ hc : c < 0, type_of% (n54_f_thm24_neg a b c d hdet hc heven)) :=
  ⟨fun hc ↦ n54_f_thm24_pos a b c d hdet hc heven, fun hc ↦ n54_f_thm24_neg a b c d hdet hc heven⟩

end MockTheta.N54
