module

public import Mathlib.LinearAlgebra.Matrix.SpecialLinearGroup
public import Mathlib.Data.Int.Interval
public import Mathlib.Order.Interval.Finset.Defs
import Mathlib.Tactic

/-!
# Binary quadratic forms: the action of matrices and Gauss's reduction theory

A form `[a, b, c] = ax² + bxy + cy²` is a triple `(a, b, c) : ℤ × ℤ × ℤ` (`Form`). An integer
matrix `M` acts on the right by substitution, `(f ∘ M)(v) = f(Mv)` (`act`, `act_mul`,
`val_act`); the discriminant is multiplied by `det M ²` (`disc_act`). For `D > 0`:

* `PD D f`: `f` is positive definite of discriminant `−D` (`b² + D = 4ac`, `a > 0`); this is
  preserved by every matrix with `det M ≠ 0`, with `D` multiplied by `det M ²` (`PD_act`);
* `IsRed D f`: `f` is reduced (`|b| ≤ a ≤ c`, and `b ≥ 0` if `|b| = a` or `a = c`); `red D` is
  the finite set of reduced forms of discriminant `−D` (`mem_red`);
* every positive definite form is `SL₂(ℤ)`-equivalent to a reduced one (`exists_red`), two
  equivalent reduced forms are equal (`red_unique`), and a reduced form with `b ≠ 0` other than
  `[a, a, a]` has only the automorphisms `±1` in `SL₂(ℤ)` (`red_stab`);
* `rd D f`: the reduced form equivalent to `f` (`rd_spec`, `rd_act`, `rd_of_red`).

So `#(red D)` is the number of `SL₂(ℤ)`-classes of positive definite forms of discriminant `−D`
(primitive or not).
-/

@[expose] public section

open Finset Matrix
open scoped MatrixGroups

namespace QSeries.Arithmetic.BQF

/-- A binary quadratic form `[a, b, c] = ax² + bxy + cy²`. -/
abbrev Form := ℤ × ℤ × ℤ

/-- The value `f(x, y) = ax² + bxy + cy²`. -/
def val (f : Form) (x y : ℤ) : ℤ := f.1 * x ^ 2 + f.2.1 * x * y + f.2.2 * y ^ 2

/-- The form `f ∘ M`, `(f ∘ M)(x, y) = f(M (x, y))`. -/
def act (f : Form) (M : Matrix (Fin 2) (Fin 2) ℤ) : Form :=
  (val f (M 0 0) (M 1 0),
    2 * f.1 * M 0 0 * M 0 1 + f.2.1 * (M 0 0 * M 1 1 + M 1 0 * M 0 1) +
      2 * f.2.2 * M 1 0 * M 1 1,
    val f (M 0 1) (M 1 1))

lemma act_mul (f : Form) (M N : Matrix (Fin 2) (Fin 2) ℤ) :
    act (act f M) N = act f (M * N) := by
  simp only [act, val, Matrix.mul_apply, Fin.sum_univ_two, Prod.mk.injEq]
  exact ⟨by ring, by ring, by ring⟩

lemma act_one (f : Form) : act f 1 = f := by
  obtain ⟨a, b, c⟩ := f
  simp [act, val]

lemma act_neg (f : Form) (M : Matrix (Fin 2) (Fin 2) ℤ) : act f (-M) = act f M := by
  simp only [act, val, Matrix.neg_apply, Prod.mk.injEq]
  exact ⟨by ring, by ring, by ring⟩

lemma val_act (f : Form) (M : Matrix (Fin 2) (Fin 2) ℤ) (x y : ℤ) :
    val (act f M) x y = val f (M 0 0 * x + M 0 1 * y) (M 1 0 * x + M 1 1 * y) := by
  simp only [act, val]
  ring

lemma disc_act (f : Form) (M : Matrix (Fin 2) (Fin 2) ℤ) :
    (act f M).2.1 ^ 2 - 4 * (act f M).1 * (act f M).2.2 =
      M.det ^ 2 * (f.2.1 ^ 2 - 4 * f.1 * f.2.2) := by
  simp only [act, val, Matrix.det_fin_two]
  ring

/-! ## Positive definite and reduced forms -/

/-- `f` is positive definite of discriminant `−D`. -/
def PD (D : ℕ) (f : Form) : Prop := f.2.1 ^ 2 + D = 4 * f.1 * f.2.2 ∧ 0 < f.1

lemma val_mul_four (f : Form) (x y : ℤ) :
    4 * f.1 * val f x y = (2 * f.1 * x + f.2.1 * y) ^ 2 +
      (4 * f.1 * f.2.2 - f.2.1 ^ 2) * y ^ 2 := by
  simp only [val]
  ring

lemma val_pos {D : ℕ} (hD : 0 < D) {f : Form} (hf : PD D f) {x y : ℤ} (h : x ≠ 0 ∨ y ≠ 0) :
    0 < val f x y := by
  have e := val_mul_four f x y
  rw [← hf.1] at e
  have ha := hf.2
  have hD' : (0 : ℤ) < D := by exact_mod_cast hD
  by_cases hy : y = 0
  · subst hy
    have hx : x ≠ 0 := by tauto
    simp only [val]
    have : 0 < x ^ 2 := by positivity
    nlinarith
  · have : 0 < y ^ 2 := by positivity
    have h4 : 0 < 4 * f.1 * val f x y := by
      rw [e]
      have : (f.2.1 ^ 2 + D - f.2.1 ^ 2) * y ^ 2 = D * y ^ 2 := by ring
      rw [this]
      positivity
    by_contra hn
    push Not at hn
    nlinarith

lemma PD_act {D : ℕ} (hD : 0 < D) {f : Form} (hf : PD D f) (M : Matrix (Fin 2) (Fin 2) ℤ)
    (hM : M.det ≠ 0) : PD (D * M.det.natAbs ^ 2) (act f M) := by
  refine ⟨?_, ?_⟩
  · have e := disc_act f M
    have e2 : ((M.det.natAbs ^ 2 : ℕ) : ℤ) = M.det ^ 2 := by
      push_cast
      exact sq_abs M.det
    push_cast at e2 ⊢
    rw [e2]
    have := hf.1
    nlinarith
  · refine val_pos hD hf ?_
    by_contra h
    push Not at h
    apply hM
    rw [Matrix.det_fin_two, h.1, h.2]
    ring

lemma PD_act_SL {D : ℕ} (hD : 0 < D) {f : Form} (hf : PD D f) (γ : SL(2, ℤ)) :
    PD D (act f γ) := by
  have := PD_act hD hf (γ : Matrix (Fin 2) (Fin 2) ℤ) (by simp)
  simpa using this

/-- `f` is reduced of discriminant `−D`: `b² + D = 4ac`, `|b| ≤ a ≤ c`, and `b ≥ 0` if
`|b| = a` or `a = c`. -/
def IsRed (D : ℕ) (f : Form) : Prop :=
  f.2.1 ^ 2 + D = 4 * f.1 * f.2.2 ∧ |f.2.1| ≤ f.1 ∧ f.1 ≤ f.2.2 ∧
    ((|f.2.1| = f.1 ∨ f.1 = f.2.2) → 0 ≤ f.2.1)

/-- The reduced forms of discriminant `−D` (they lie in the box, `mem_red`). -/
def red (D : ℕ) : Finset Form :=
  ((Icc (1 : ℤ) (D : ℤ)) ×ˢ (Icc (-(D : ℤ)) (D : ℤ)) ×ˢ (Icc (1 : ℤ) (D : ℤ))).filter fun f ↦
    f.2.1 ^ 2 + D = 4 * f.1 * f.2.2 ∧ |f.2.1| ≤ f.1 ∧ f.1 ≤ f.2.2 ∧
      ((|f.2.1| = f.1 ∨ f.1 = f.2.2) → 0 ≤ f.2.1)

lemma IsRed.pos {D : ℕ} (hD : 0 < D) {f : Form} (hf : IsRed D f) : 0 < f.1 := by
  obtain ⟨h1, h2, h3, -⟩ := hf
  have hD' : (0 : ℤ) < D := by exact_mod_cast hD
  have ha : 0 ≤ f.1 := (abs_nonneg _).trans h2
  rcases ha.lt_or_eq with h | h
  · exact h
  · rw [← h] at h1
    nlinarith [sq_nonneg f.2.1]

lemma IsRed.PD {D : ℕ} (hD : 0 < D) {f : Form} (hf : IsRed D f) : PD D f :=
  ⟨hf.1, hf.pos hD⟩

lemma mem_red {D : ℕ} (hD : 0 < D) (f : Form) : f ∈ red D ↔ IsRed D f := by
  obtain ⟨a, b, c⟩ := f
  simp only [red, mem_filter, mem_product, mem_Icc, IsRed]
  constructor
  · exact fun h ↦ h.2
  · rintro ⟨h1, h2, h3, h4⟩
    have ha1 : 1 ≤ a := IsRed.pos hD (f := (a, b, c)) ⟨h1, h2, h3, h4⟩
    have hD' : (0 : ℤ) < D := by exact_mod_cast hD
    have hb1 := neg_abs_le b
    have hb2 := le_abs_self b
    have hbb : b ^ 2 ≤ a ^ 2 := sq_le_sq' (by linarith) (by linarith)
    have hac : a * a ≤ a * c := mul_le_mul_of_nonneg_left h3 (by linarith)
    refine ⟨⟨⟨ha1, by nlinarith⟩, ⟨by nlinarith, by nlinarith⟩, ⟨by linarith, by nlinarith⟩⟩,
      h1, h2, h3, h4⟩

/-! ## Existence of a reduced form in each class -/

/-- The translation `T^k = [[1, k], [0, 1]]`. -/
def tr (k : ℤ) : SL(2, ℤ) := ⟨!![1, k; 0, 1], by simp [Matrix.det_fin_two_of]⟩

/-- `S = [[0, −1], [1, 0]]`. -/
def sw : SL(2, ℤ) := ⟨!![0, -1; 1, 0], by simp [Matrix.det_fin_two_of]⟩

lemma act_tr (f : Form) (k : ℤ) :
    act f (tr k) = (f.1, f.2.1 + 2 * f.1 * k, f.1 * k ^ 2 + f.2.1 * k + f.2.2) := by
  refine Prod.ext ?_ (Prod.ext ?_ ?_) <;> simp [act, val, tr]; ring

lemma act_sw (f : Form) : act f sw = (f.2.2, -f.2.1, f.1) := by
  simp only [act, val, sw, Prod.mk.injEq]
  simp

lemma act_SL_mul (f : Form) (γ δ : SL(2, ℤ)) :
    act (act f γ) δ = act f (γ * δ : SL(2, ℤ)) := by
  rw [act_mul]
  simp

/-- **Existence of a reduced form**: every positive definite form of discriminant `−D` is
`SL₂(ℤ)`-equivalent to a reduced one. -/
theorem exists_red {D : ℕ} (hD : 0 < D) :
    ∀ f : Form, PD D f → ∃ γ : SL(2, ℤ), IsRed D (act f γ) := by
  have key : ∀ n : ℕ, ∀ f : Form, f.1.toNat = n → PD D f → ∃ γ : SL(2, ℤ), IsRed D (act f γ) := by
    intro n
    induction n using Nat.strong_induction_on with
    | _ n ih =>
      intro f hn hf
      obtain ⟨a, b, c⟩ := f
      obtain ⟨h1, ha⟩ := hf
      simp only at h1 ha hn
      set k := (a - b) / (2 * a) with hk
      have hr1 : 0 ≤ (a - b) % (2 * a) := Int.emod_nonneg _ (by omega)
      have hr2 : (a - b) % (2 * a) < 2 * a := Int.emod_lt_of_pos _ (by omega)
      have hdiv : (a - b) = 2 * a * k + (a - b) % (2 * a) := (Int.mul_ediv_add_emod _ _).symm
      set b1 := b + 2 * a * k with hb1
      set c1 := a * k ^ 2 + b * k + c with hc1
      have hb1' : -a < b1 ∧ b1 ≤ a := by constructor <;> nlinarith
      have hdisc : b1 ^ 2 + D = 4 * a * c1 := by rw [hb1, hc1]; linear_combination h1
      have hD' : (0 : ℤ) < D := by exact_mod_cast hD
      have hc1pos : 0 < c1 := by nlinarith [sq_nonneg b1]
      have e1 : act (a, b, c) (tr k) = (a, b1, c1) := by rw [act_tr]
      by_cases hca : c1 < a
      · -- swap and recurse
        have e2 : act (a, b1, c1) sw = (c1, -b1, a) := act_sw _
        obtain ⟨γ, hγ⟩ := ih c1.toNat (by omega) (c1, -b1, a) rfl
          ⟨by simp only; linear_combination hdisc, hc1pos⟩
        refine ⟨tr k * sw * γ, ?_⟩
        rw [← act_SL_mul, ← act_SL_mul, e1, e2]
        exact hγ
      · push Not at hca
        by_cases hbad : a = c1 ∧ b1 < 0
        · refine ⟨tr k * sw, ?_⟩
          rw [← act_SL_mul, e1, act_sw]
          obtain ⟨hac, hneg⟩ := hbad
          refine ⟨by simp only; linear_combination hdisc, ?_, ?_, ?_⟩
          · simp only; rw [abs_neg, abs_of_neg hneg]; omega
          · simp only; omega
          · intro _; simp only; omega
        · refine ⟨tr k, ?_⟩
          rw [e1]
          refine ⟨hdisc, ?_, hca, ?_⟩
          · simp only; rw [abs_le]; omega
          · intro h
            simp only at h ⊢
            rcases h with h | h
            · rcases abs_cases b1 with ⟨h', -⟩ | ⟨h', -⟩ <;> omega
            · by_contra hn
              exact hbad ⟨h, by omega⟩
  exact fun f hf ↦ key _ f rfl hf

/-! ## Uniqueness of the reduced form and the automorphisms -/

/-- A reduced form takes values `≥ c` at all `(x, y)` with `y ≠ 0`. -/
lemma IsRed.val_ge_c {D : ℕ} (hD : 0 < D) {f : Form} (hf : IsRed D f) {x y : ℤ} (hy : y ≠ 0) :
    f.2.2 ≤ val f x y := by
  obtain ⟨a, b, c⟩ := f
  have ha := hf.pos hD
  obtain ⟨-, h2, h3, -⟩ := hf
  simp only [val] at ha h2 h3 ⊢
  have hY : 1 ≤ |y| := Int.one_le_abs hy
  have hxy : -(|b| * |x| * |y|) ≤ b * x * y := by
    have := neg_abs_le (b * x * y)
    rwa [abs_mul, abs_mul] at this
  have ex : x ^ 2 = |x| ^ 2 := (sq_abs x).symm
  have ey : y ^ 2 = |y| ^ 2 := (sq_abs y).symm
  have hX := abs_nonneg x
  have hb0 := abs_nonneg b
  rw [ex, ey]
  rcases le_or_gt |y| |x| with hle | hlt
  · have h4 : |b| * |x| * |y| ≤ a * |x| ^ 2 := by
      have : |b| * |x| * |y| ≤ a * |x| * |y| := by
        apply mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h2 hX) (by linarith)
      nlinarith [mul_le_mul_of_nonneg_left hle (show 0 ≤ a * |x| by positivity)]
    have hy2 : 1 ≤ |y| ^ 2 := by nlinarith
    have hcy : c ≤ c * |y| ^ 2 := by nlinarith
    nlinarith
  · have h4 : |b| * |x| * |y| ≤ c * |x| * |y| := by
      apply mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (h2.trans h3) hX)
        (by linarith)
    have h5 : c * |x| * |y| + c * |y| ≤ c * |y| ^ 2 := by
      have : |x| + 1 ≤ |y| := by omega
      nlinarith [mul_le_mul_of_nonneg_left this (show 0 ≤ c * |y| by nlinarith)]
    nlinarith [sq_nonneg |x|]

/-- A reduced form takes values `≥ a` at all `(x, y) ≠ 0`. -/
lemma IsRed.val_ge_a {D : ℕ} (hD : 0 < D) {f : Form} (hf : IsRed D f) {x y : ℤ}
    (h : x ≠ 0 ∨ y ≠ 0) : f.1 ≤ val f x y := by
  by_cases hy : y = 0
  · subst hy
    have hx : x ≠ 0 := by tauto
    have := hf.pos hD
    have : 1 ≤ x ^ 2 := by
      have := Int.one_le_abs hx
      nlinarith [sq_abs x]
    simp only [val]
    nlinarith
  · exact hf.2.2.1.trans (hf.val_ge_c hD hy)

lemma SL_inv_apply (γ : SL(2, ℤ)) :
    ((γ⁻¹ : SL(2, ℤ)) : Matrix (Fin 2) (Fin 2) ℤ) = !![γ 1 1, -γ 0 1; -γ 1 0, γ 0 0] := by
  rw [Matrix.SpecialLinearGroup.SL2_inv_expl]
  rfl

lemma SL_det (γ : SL(2, ℤ)) : γ 0 0 * γ 1 1 - γ 0 1 * γ 1 0 = 1 := by
  have := γ.2
  rwa [Matrix.det_fin_two] at this

lemma act_act_inv (f : Form) (γ : SL(2, ℤ)) : act (act f γ) (γ⁻¹ : SL(2, ℤ)) = f := by
  rw [act_SL_mul, mul_inv_cancel]
  simpa using act_one f

/-- Two reduced forms with `g = f ∘ γ`, `γ ∈ SL₂(ℤ)`, `γ₁₀ = 0`: then `g = f` and `γ₀₁ = 0`. -/
lemma red_unique_aux {D : ℕ} (hD : 0 < D) {f : Form} (hf : IsRed D f) (γ : SL(2, ℤ))
    (hg : IsRed D (act f γ)) (h10 : γ 1 0 = 0) : act f γ = f ∧ γ 0 1 = 0 := by
  have hdet := SL_det γ
  rw [h10] at hdet
  have hu : γ 0 0 * γ 1 1 = 1 := by linarith
  have hx2 : γ 0 0 ^ 2 = 1 := by
    rcases Int.eq_one_or_neg_one_of_mul_eq_one hu with h | h <;> rw [h] <;> norm_num
  obtain ⟨a, b, c⟩ := f
  have ha := hf.pos hD
  obtain ⟨f1, f2, f3, f4⟩ := hf
  obtain ⟨g1, g2, g3, g4⟩ := hg
  simp only [act, val, h10] at g1 g2 g3 g4 ha f1 f2 f3 f4 ⊢
  have ea : a * γ 0 0 ^ 2 + b * γ 0 0 * 0 + c * 0 ^ 2 = a := by rw [hx2]; ring
  have eb : 2 * a * γ 0 0 * γ 0 1 + b * (γ 0 0 * γ 1 1 + 0 * γ 0 1) + 2 * c * 0 * γ 1 1 =
      b + 2 * a * (γ 0 0 * γ 0 1) := by rw [hu]; ring
  rw [ea, eb] at g1 g2 g4
  rw [ea] at g3
  have hb : γ 0 0 * γ 0 1 = 0 := by
    by_contra hne
    have h1 : 1 ≤ |γ 0 0 * γ 0 1| := Int.one_le_abs hne
    rcases abs_cases (γ 0 0 * γ 0 1) with ⟨e, -⟩ | ⟨e, -⟩
    · rw [abs_le] at f2 g2
      have : b + 2 * a * (γ 0 0 * γ 0 1) ≥ b + 2 * a := by nlinarith
      have hb' : b = -a := by linarith
      have := f4 (Or.inl (by rw [hb', abs_neg, abs_of_pos ha]))
      linarith
    · rw [abs_le] at f2 g2
      have : b + 2 * a * (γ 0 0 * γ 0 1) ≤ b - 2 * a := by nlinarith
      have hb' : b + 2 * a * (γ 0 0 * γ 0 1) = -a := by linarith
      have := g4 (Or.inl (by rw [hb', abs_neg, abs_of_pos ha]))
      linarith
  have h01 : γ 0 1 = 0 := by
    rcases mul_eq_zero.1 hb with h | h
    · rw [h] at hu; simp at hu
    · exact h
  rw [hb, mul_zero, add_zero] at g1
  refine ⟨?_, h01⟩
  have hc : a * (val (a, b, c) (γ 0 1) (γ 1 1)) = a * c := by
    simp only [val]
    nlinarith
  simp only [val] at hc
  simp only [Prod.mk.injEq]
  exact ⟨ea, by rw [eb, hb]; ring, mul_left_cancel₀ ha.ne' hc⟩

/-- **Uniqueness of the reduced form**: if `f` and `f ∘ γ` (`γ ∈ SL₂(ℤ)`) are both reduced,
then `f ∘ γ = f`. -/
theorem red_unique {D : ℕ} (hD : 0 < D) {f : Form} (hf : IsRed D f) (γ : SL(2, ℤ))
    (hg : IsRed D (act f γ)) : act f γ = f := by
  by_cases h10 : γ 1 0 = 0
  · exact (red_unique_aux hD hf γ hg h10).1
  · set g := act f γ with hgdef
    have hfg : act g (γ⁻¹ : SL(2, ℤ)) = f := act_act_inv f γ
    have i10 : (γ⁻¹ : SL(2, ℤ)) 1 0 = -γ 1 0 := by
      rw [SL_inv_apply]; simp
    have i00 : (γ⁻¹ : SL(2, ℤ)) 0 0 = γ 1 1 := by rw [SL_inv_apply]; simp
    -- `a_g ≥ c_f` and `a_f ≥ c_g`
    have h1 : f.2.2 ≤ g.1 := hf.val_ge_c hD (x := γ 0 0) h10
    have h2 : g.2.2 ≤ f.1 := by
      have := hg.val_ge_c hD (x := γ 1 1) (y := -γ 1 0) (by simpa using h10)
      have e : (act g (γ⁻¹ : SL(2, ℤ))).1 = val g (γ 1 1) (-γ 1 0) := by
        simp only [act, i00, i10]
      rw [hfg] at e
      rw [e]; exact this
    have hfc := hf.2.2.1
    have hgc := hg.2.2.1
    have hac : f.2.2 = f.1 := by linarith
    have hgac : g.2.2 = g.1 := by linarith
    have hag : g.1 = f.1 := by linarith
    have hb1 := hf.2.2.2 (Or.inr hac.symm)
    have hb2 := hg.2.2.2 (Or.inr hgac.symm)
    have e1 := hf.1
    have e2 := hg.1
    rw [hac] at e1
    rw [hgac, hag] at e2
    have hbb : g.2.1 = f.2.1 := by nlinarith
    obtain ⟨a, b, c⟩ := f
    obtain ⟨a', b', c'⟩ := g
    simp only at hag hbb hac hgac ⊢
    rw [Prod.mk.injEq, Prod.mk.injEq]
    exact ⟨hag, hbb, by rw [hgac, hac, hag]⟩

/-- **The automorphisms of a reduced form**: if `f` is reduced with `b ≠ 0`, not `[a, a, a]`,
and `f ∘ γ = f`, then `γ = ±1`. -/
theorem red_stab {D : ℕ} (hD : 0 < D) {f : Form} (hf : IsRed D f) (hb : f.2.1 ≠ 0)
    (h3 : ¬ (f.2.1 = f.1 ∧ f.1 = f.2.2)) (γ : SL(2, ℤ)) (h : act f γ = f) :
    γ = 1 ∨ γ = -1 := by
  have hg : IsRed D (act f γ) := by rw [h]; exact hf
  have hdet := SL_det γ
  by_cases h10 : γ 1 0 = 0
  · have h01 := (red_unique_aux hD hf γ hg h10).2
    rw [h10, h01] at hdet
    have hu : γ 0 0 * γ 1 1 = 1 := by linarith
    rcases Int.eq_one_or_neg_one_of_mul_eq_one hu with e | e
    · have e' : γ 1 1 = 1 := by rw [e] at hu; linarith
      left
      ext i j
      fin_cases i <;> fin_cases j <;> simp [e, e', h10, h01]
    · have e' : γ 1 1 = -1 := by rw [e] at hu; linarith
      right
      ext i j
      fin_cases i <;> fin_cases j <;> simp [e, e', h10, h01]
  · exfalso
    have ha := hf.pos hD
    have h1 : f.2.2 ≤ f.1 := by
      have := hf.val_ge_c hD (x := γ 0 0) h10
      have e : (act f γ).1 = val f (γ 0 0) (γ 1 0) := rfl
      rw [h] at e
      rw [← e] at this
      exact this
    have hac : f.2.2 = f.1 := le_antisymm h1 hf.2.2.1
    have hb0 := hf.2.2.2 (Or.inr hac.symm)
    have hb2 := hf.2.1
    rw [abs_of_nonneg hb0] at hb2
    have hblt : f.2.1 < f.1 := by
      rcases hb2.lt_or_eq with e | e
      · exact e
      · exact absurd ⟨e, hac.symm⟩ h3
    have hbpos : 0 < f.2.1 := lt_of_le_of_ne hb0 (Ne.symm hb)
    have e : (act f γ).1 = val f (γ 0 0) (γ 1 0) := rfl
    rw [h] at e
    -- `γ 0 0 = 0`
    have h00 : γ 0 0 = 0 := by
      by_contra hx
      obtain ⟨a, b, c⟩ := f
      simp only [val] at e hac hblt hbpos ha
      rw [hac] at e
      have hX := Int.one_le_abs hx
      have hY := Int.one_le_abs h10
      have hxy : -(b * |γ 0 0| * |γ 1 0|) ≤ b * γ 0 0 * γ 1 0 := by
        have := neg_abs_le (b * γ 0 0 * γ 1 0)
        rwa [abs_mul, abs_mul, abs_of_pos hbpos] at this
      have ex : γ 0 0 ^ 2 = |γ 0 0| ^ 2 := (sq_abs _).symm
      have ey : γ 1 0 ^ 2 = |γ 1 0| ^ 2 := (sq_abs _).symm
      rw [ex, ey] at e
      nlinarith [sq_nonneg (|γ 0 0| - |γ 1 0|), mul_pos (by linarith : (0 : ℤ) < |γ 0 0|)
        (by linarith : (0 : ℤ) < |γ 1 0|)]
    rw [h00] at hdet
    have hm : γ 0 1 * γ 1 0 = -1 := by linarith
    have eb : (act f γ).2.1 = f.2.1 := by rw [h]
    simp only [act, h00] at eb
    have : f.1 * (γ 1 0 * γ 1 1) * 2 = 2 * f.2.1 := by
      rw [hac] at eb
      linear_combination eb - f.2.1 * hm
    have hdvd : f.1 ∣ f.2.1 := ⟨γ 1 0 * γ 1 1, by linarith⟩
    have := Int.le_of_dvd hbpos hdvd
    linarith

/-! ## The reduced representative -/

open Classical in
/-- The reduced form equivalent to `f` (for `f` positive definite of discriminant `−D`). -/
noncomputable def rd (D : ℕ) (f : Form) : Form :=
  if h : ∃ γ : SL(2, ℤ), IsRed D (act f γ) then act f h.choose else f

lemma rd_spec {D : ℕ} (hD : 0 < D) {f : Form} (hf : PD D f) :
    IsRed D (rd D f) ∧ ∃ γ : SL(2, ℤ), rd D f = act f γ := by
  have h := exists_red hD f hf
  rw [rd]
  split_ifs
  exact ⟨h.choose_spec, _, rfl⟩

lemma rd_mem {D : ℕ} (hD : 0 < D) {f : Form} (hf : PD D f) : rd D f ∈ red D :=
  (mem_red hD _).2 (rd_spec hD hf).1

lemma rd_of_red {D : ℕ} (hD : 0 < D) {f : Form} (hf : IsRed D f) : rd D f = f := by
  obtain ⟨h1, γ, hγ⟩ := rd_spec hD (hf.PD hD)
  rw [hγ] at h1 ⊢
  exact red_unique hD hf γ h1

lemma rd_act {D : ℕ} (hD : 0 < D) {f : Form} (hf : PD D f) (γ : SL(2, ℤ)) :
    rd D (act f γ) = rd D f := by
  obtain ⟨h1, δ, hδ⟩ := rd_spec hD hf
  obtain ⟨h2, ε, hε⟩ := rd_spec hD (PD_act_SL hD hf γ)
  rw [act_SL_mul] at hε
  -- `rd (f∘γ) = (rd f) ∘ (δ⁻¹ γ ε)`
  have : rd D (act f γ) = act (rd D f) ((δ⁻¹ * (γ * ε) : SL(2, ℤ))) := by
    rw [hε, hδ, act_SL_mul, mul_inv_cancel_left]
  rw [this] at h2 ⊢
  exact red_unique hD h1 _ h2

/-- Equivalent forms have the same reduced representative. -/
lemma rd_eq_of_act {D : ℕ} (hD : 0 < D) {f g : Form} (hf : PD D f) (γ : SL(2, ℤ))
    (h : g = act f γ) : rd D g = rd D f := by
  rw [h, rd_act hD hf]

end QSeries.Arithmetic.BQF
