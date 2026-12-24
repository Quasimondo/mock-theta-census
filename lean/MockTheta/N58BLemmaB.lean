module

public import MockTheta.N58QShiftC
import Mathlib.Tactic

/-!
# Lemma B of v33: the two monodromies of the lower block are incompatible at `x₀ = −h/k`

The lower `2 × 2` blocks of `𝐀(z; q)` and `𝐂(a, x)` (v30, v31) are
`A(z; q) = [0, 1/(zq²); 1, −1/q]` (`n58_Ab`) and `C_b(a, x) = [p, −p/T; −1, 0]` (`n58_Cb`),
`p = e^{−πi/x}`, `T = p·e^{2πia/x}`.

* `n58_AP`, `n58_CP`: the products `𝒜(z) = A(z)·A(zq₀)⋯A(zq₀^{k−1})` and
  `𝒞(a) = C_b(a − h)⁻¹⋯C_b(a − 1)⁻¹` as matrices of polynomials in `1/z` and in `T`;
* `n58_AP_deg`: `tr 𝒜` has degree `≤ k − 1` in `1/z`;
* `n58_CP_deg`: `tr 𝒞` has degree exactly `h` in `T` (leading coefficient `≠ 0`);
* `n58_lemmaB`: **Lemma B** of v33.
-/

@[expose] public section

open Complex
open scoped Real Polynomial

noncomputable section

namespace MockTheta.N58

open MockTheta.N21 MockTheta.N27 QSeries.Modular Polynomial

/-- The lower block `A(z; q) = [0, 1/(zq²); 1, −1/q]` of `𝐀(z) = n54_f_A q z`. -/
def n58_Ab (q z : ℂ) : Matrix (Fin 2) (Fin 2) ℂ := !![0, 1 / (z * q ^ 2); 1, -(1 / q)]

/-- The lower block `C_b(a, x) = [p, −p/T; −1, 0]` of `𝐂(a, x) = n58_C x a`. -/
def n58_Cb (x a : ℂ) : Matrix (Fin 2) (Fin 2) ℂ :=
  !![n21_p x, -(n21_p x / n27_d_T x a); -1, 0]

/-- `C_b(a, x)⁻¹ = [0, −1; −T/p, −T]`. -/
def n58_Cbi (x a : ℂ) : Matrix (Fin 2) (Fin 2) ℂ :=
  !![0, -1; -(n27_d_T x a / n21_p x), -n27_d_T x a]

lemma n58_Cbi_mul (x a : ℂ) : n58_Cbi x a * n58_Cb x a = 1 := by
  have hp := n21_p_ne x
  have hT := n58_T_ne x a
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [n58_Cbi, n58_Cb, Matrix.mul_apply, Fin.sum_univ_two] <;>
    field_simp
  ring

/-- `T(a − j) = T(a)·p^{2j}`. -/
lemma n58_T_sub {x : ℂ} (hx : x ≠ 0) (a : ℂ) (j : ℕ) :
    n27_d_T x (a - j) = n27_d_T x a * n21_p x ^ (2 * j) := by
  rw [n27_d_T, n27_d_T, n21_a_p_eq, ← Complex.exp_nat_mul, ← Complex.exp_add,
    ← Complex.exp_add, ← Complex.exp_add]
  congr 1
  push_cast
  field_simp
  ring

/-! ### The product `𝒜` -/

lemma n58_ndCX (α : ℂ) : (C α * X).natDegree ≤ 1 := by
  simpa using natDegree_C_mul_X_pow_le α 1

/-- `A(z)·A(zq)⋯A(zq^{j−1})` as a matrix of polynomials in `X = 1/z`. -/
def n58_AP (q : ℂ) : ℕ → Matrix (Fin 2) (Fin 2) ℂ[X]
  | 0 => 1
  | j + 1 => n58_AP q j * !![0, C (1 / (q ^ j * q ^ 2)) * X; 1, C (-(1 / q))]

/-- `A(z)·A(zq)⋯A(zq^{j−1})`. -/
def n58_An (q z : ℂ) : ℕ → Matrix (Fin 2) (Fin 2) ℂ
  | 0 => 1
  | j + 1 => n58_An q z j * n58_Ab q (z * q ^ j)

lemma n58_AP_eval {q z : ℂ} (hq : q ≠ 0) (hz : z ≠ 0) (j : ℕ) :
    (n58_AP q j).map (evalRingHom z⁻¹) = n58_An q z j := by
  induction j with
  | zero => simp [n58_AP, n58_An]
  | succ j ih =>
    rw [n58_AP, n58_An, Matrix.map_mul, ih]
    congr 1
    ext i l
    fin_cases i <;> fin_cases l <;> simp [n58_Ab]
    field_simp

lemma n58_AP_deg (q : ℂ) (j : ℕ) :
    (n58_AP q (j + 1) 0 0).natDegree ≤ j ∧ (n58_AP q (j + 1) 0 1).natDegree ≤ j + 1 ∧
      (n58_AP q (j + 1) 1 0).natDegree ≤ j ∧ (n58_AP q (j + 1) 1 1).natDegree ≤ j := by
  induction j with
  | zero =>
    simp only [n58_AP, Matrix.one_mul]
    simp [n58_ndCX]
  | succ j ih =>
    obtain ⟨h00, h01, h10, h11⟩ := ih
    rw [n58_AP]
    simp only [Matrix.mul_apply, Fin.sum_univ_two, Matrix.of_apply, Matrix.cons_val',
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.empty_val', Matrix.cons_val_fin_one,
      mul_zero, mul_one, zero_add]
    refine ⟨by omega, ?_, by omega, ?_⟩ <;>
    · refine natDegree_add_le_of_degree_le ?_ ?_
      · refine (natDegree_mul_le_of_le (by assumption) (n58_ndCX _)).trans ?_
        omega
      · refine (natDegree_mul_le_of_le (by assumption) (natDegree_C _).le).trans ?_
        omega

/-! ### The product `𝒞` -/

/-- `C_b(a − j)⁻¹⋯C_b(a − 1)⁻¹` as a matrix of polynomials in `X = T(a)`. -/
def n58_CP (p : ℂ) : ℕ → Matrix (Fin 2) (Fin 2) ℂ[X]
  | 0 => 1
  | j + 1 => !![0, -1; C (-(p ^ (2 * (j + 1)) / p)) * X, C (-p ^ (2 * (j + 1))) * X] *
      n58_CP p j

/-- `C_b(a − j)⁻¹⋯C_b(a − 1)⁻¹`. -/
def n58_Cn (x a : ℂ) : ℕ → Matrix (Fin 2) (Fin 2) ℂ
  | 0 => 1
  | j + 1 => n58_Cbi x (a - ((j : ℂ) + 1)) * n58_Cn x a j

lemma n58_CP_eval {x : ℂ} (hx : x ≠ 0) (a : ℂ) (j : ℕ) :
    (n58_CP (n21_p x) j).map (evalRingHom (n27_d_T x a)) = n58_Cn x a j := by
  induction j with
  | zero => simp [n58_CP, n58_Cn]
  | succ j ih =>
    rw [n58_CP, n58_Cn, Matrix.map_mul, ih]
    congr 1
    have e := n58_T_sub hx a (j + 1)
    push_cast at e
    have hp := n21_p_ne x
    ext i l
    fin_cases i <;> fin_cases l <;> simp [n58_Cbi, e]
    · field_simp
    · ring

lemma n58_coeff_CX (α : ℂ) (N : ℂ[X]) (n : ℕ) : (C α * X * N).coeff (n + 1) = α * N.coeff n := by
  rw [mul_assoc, coeff_C_mul, coeff_X_mul]

lemma n58_CP_deg {p : ℂ} (hp : p ≠ 0) (j : ℕ) :
    (n58_CP p (j + 1) 0 0).natDegree ≤ j ∧ (n58_CP p (j + 1) 0 1).natDegree ≤ j ∧
      (n58_CP p (j + 1) 1 0).natDegree ≤ j + 1 ∧ (n58_CP p (j + 1) 1 1).natDegree ≤ j + 1 ∧
      (n58_CP p (j + 1) 1 1).coeff (j + 1) ≠ 0 := by
  induction j with
  | zero =>
    simp only [n58_CP, Matrix.mul_one, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.empty_val', Matrix.cons_val_fin_one]
    refine ⟨by simp, by simp, n58_ndCX _, n58_ndCX _, ?_⟩
    rw [show ∀ β : ℂ, C β * X = C β * X * 1 from fun β ↦ (mul_one _).symm, zero_add, n58_coeff_CX]
    simp [hp]
  | succ j ih =>
    obtain ⟨h00, h01, h10, h11, hc⟩ := ih
    rw [n58_CP]
    simp only [Matrix.mul_apply, Fin.sum_univ_two, Matrix.of_apply, Matrix.cons_val',
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.empty_val', Matrix.cons_val_fin_one,
      zero_mul, zero_add, neg_mul, one_mul, natDegree_neg]
    have hX : ∀ (α : ℂ) (N : ℂ[X]) (n : ℕ), N.natDegree ≤ n → (C α * X * N).natDegree ≤ n + 1 :=
      fun α N n hN ↦ (natDegree_mul_le_of_le (n58_ndCX α) hN).trans (by omega)
    refine ⟨h10, h11, natDegree_add_le_of_degree_le (hX _ _ (j + 1) (h00.trans (by omega)))
      (hX _ _ _ h10), natDegree_add_le_of_degree_le (hX _ _ (j + 1) (h01.trans (by omega)))
      (hX _ _ _ h11), ?_⟩
    rw [coeff_add, n58_coeff_CX, n58_coeff_CX, coeff_eq_zero_of_natDegree_lt (by omega)]
    simp [hp, hc]

/-! ### Lemma B -/

/-- **Lemma B** of v33. Let `x₀ = −h/k` with integers `h, k ≥ 1`, `q₀ = e^{2πix₀}`. There is no
function `B̂ : ℂ → GL₂(ℂ)` with `B̂(a + x₀) = B̂(a)·A(z; q₀)` (`z = e^{2πia}`) and
`B̂(a + 1) = C_b(a, x₀)·B̂(a)` for all `a`.

Scope: `A(z; q) = [0, 1/(zq²); 1, −1/q]` (`n58_Ab`), `C_b(a, x) = [p, −p/T; −1, 0]` (`n58_Cb`)
with `p = n21_p x = e^{−πi/x}`, `T = n27_d_T x a = p·e^{2πia/x} = e^{πi(2a−1)/x}`;
`B̂ : ℂ → GL₂(ℂ)` is a `2 × 2`-matrix-valued function with `det B̂(a) ≠ 0` for all `a`. The
coprimality of `h, k` is not needed and dropped. Proof as in the text up to `tr 𝒜(z) = tr 𝒞(a)`,
with `tr 𝒜` of degree `≤ k − 1` in `1/z` and `tr 𝒞` of degree `h` in `T`; instead of the
invariance of `tr 𝒜` under `z → zq₀`, put `w = e^{−2πia/h}`: then `1/z = w^h`, `T = p·w^k`,
and the polynomial identity `tr 𝒞(p·w^k) = tr 𝒜(w^h)` in `w` has degree `hk` on the left and
`≤ h(k − 1)` on the right.
[formalises: v33 Lemma B] -/
theorem n58_lemmaB {h k : ℕ} (hh : 0 < h) (hk : 0 < k) :
    ¬ ∃ B : ℂ → Matrix (Fin 2) (Fin 2) ℂ, (∀ a, (B a).det ≠ 0) ∧
      (∀ a, B (a + -(h : ℂ) / k) = B a * n58_Ab (qOf (-(h : ℂ) / k)) (cexp (2 * π * I * a))) ∧
      (∀ a, B (a + 1) = n58_Cb (-(h : ℂ) / k) a * B a) := by
  rintro ⟨B, hdet, hA, hC⟩
  obtain ⟨h', rfl⟩ : ∃ h', h = h' + 1 := ⟨h - 1, by omega⟩
  obtain ⟨k', rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by omega⟩
  set x₀ : ℂ := -((h' + 1 : ℕ) : ℂ) / ((k' + 1 : ℕ) : ℂ) with hx₀
  set q₀ := qOf x₀
  set p := n21_p x₀
  have hk0 : ((k' + 1 : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.2 (by omega)
  have hh0 : ((h' + 1 : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.2 (by omega)
  have hx0 : x₀ ≠ 0 := div_ne_zero (neg_ne_zero.2 hh0) hk0
  have hp : p ≠ 0 := n21_p_ne x₀
  have hq : q₀ ≠ 0 := qOf_ne_zero _
  -- iterate the two relations
  have itA : ∀ a (j : ℕ), B (a + j * x₀) = B a * n58_An q₀ (cexp (2 * π * I * a)) j := by
    intro a j
    induction j with
    | zero => simp [n58_An]
    | succ j ih =>
      rw [n58_An, ← mul_assoc, ← ih, show a + ((j + 1 : ℕ) : ℂ) * x₀ = (a + j * x₀) + x₀ by
        push_cast; ring, hA]
      congr 3
      rw [show q₀ = cexp (2 * π * I * x₀) from rfl, ← Complex.exp_nat_mul, ← Complex.exp_add]
      congr 1
      ring
  have itC : ∀ a (j : ℕ), B (a - j) = n58_Cn x₀ a j * B a := by
    intro a j
    induction j with
    | zero => simp [n58_Cn]
    | succ j ih =>
      have e := hC (a - ((j : ℂ) + 1))
      rw [show a - ((j : ℂ) + 1) + 1 = a - j by ring, ih] at e
      rw [n58_Cn, mul_assoc, e, ← mul_assoc, n58_Cbi_mul, one_mul]
      push_cast
      rfl
  -- the traces agree
  have htr : ∀ a, (n58_An q₀ (cexp (2 * π * I * a)) (k' + 1)).trace =
      (n58_Cn x₀ a (h' + 1)).trace := by
    intro a
    have e1 := itA a (k' + 1)
    have e2 := itC a (h' + 1)
    rw [show a + ((k' + 1 : ℕ) : ℂ) * x₀ = a - ((h' + 1 : ℕ) : ℂ) by
      rw [hx₀]; field_simp; ring, e2] at e1
    have hu : IsUnit (B a).det := isUnit_iff_ne_zero.2 (hdet a)
    set An := n58_An q₀ (cexp (2 * π * I * a)) (k' + 1)
    set Cn := n58_Cn x₀ a (h' + 1)
    calc An.trace = ((B a)⁻¹ * (B a * An)).trace := by
          rw [← mul_assoc, Matrix.nonsing_inv_mul _ hu, one_mul]
      _ = (Cn * B a * (B a)⁻¹).trace := by rw [← e1, Matrix.trace_mul_comm]
      _ = Cn.trace := by rw [mul_assoc, Matrix.mul_nonsing_inv _ hu, mul_one]
  -- the two polynomials
  set P := (n58_CP p (h' + 1)).trace
  set Q := (n58_AP q₀ (k' + 1)).trace
  have hP : P.natDegree = h' + 1 := by
    obtain ⟨h00, -, -, h11, hc⟩ := n58_CP_deg hp h'
    simp only [P, Matrix.trace_fin_two]
    refine natDegree_eq_of_le_of_coeff_ne_zero ?_ ?_
    · exact natDegree_add_le_of_degree_le (h00.trans (by omega)) h11
    · rw [coeff_add, coeff_eq_zero_of_natDegree_lt (show (n58_CP p (h' + 1) 0 0).natDegree < h' + 1
        by omega), zero_add]
      exact hc
  have hQ : Q.natDegree ≤ k' := by
    obtain ⟨h00, -, -, h11⟩ := n58_AP_deg q₀ k'
    simp only [Q, Matrix.trace_fin_two]
    exact natDegree_add_le_of_degree_le h00 h11
  have hev : ∀ w : ℂ, w ≠ 0 → eval w (P.comp (C p * X ^ (k' + 1))) =
      eval w (Q.comp (X ^ (h' + 1))) := by
    intro w hw
    set a : ℂ := Complex.log w * ((h' + 1 : ℕ) : ℂ) * I / (2 * π)
    have hpi : (π : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 Real.pi_ne_zero
    have hT : n27_d_T x₀ a = p * w ^ (k' + 1) := by
      rw [n27_d_T, ← Complex.exp_log hw, ← Complex.exp_nat_mul]
      congr 2
      simp only [a, hx₀]
      field_simp
      ring_nf
      rw [I_sq]
      ring
    have hz : (cexp (2 * π * I * a))⁻¹ = w ^ (h' + 1) := by
      rw [← Complex.exp_neg, ← Complex.exp_log hw, ← Complex.exp_nat_mul]
      congr 1
      simp only [a]
      field_simp
      ring_nf
      rw [I_sq]
      ring
    have e := htr a
    rw [← n58_AP_eval hq (Complex.exp_ne_zero _), ← n58_CP_eval hx0] at e
    simp only [eval_comp, eval_mul, eval_C, eval_pow, eval_X]
    rw [← hT, ← hz]
    simpa [P, Q, Matrix.trace_fin_two] using e.symm
  have heq : P.comp (C p * X ^ (k' + 1)) = Q.comp (X ^ (h' + 1)) := by
    refine eq_of_infinite_eval_eq _ _ ((Set.finite_singleton (0 : ℂ)).infinite_compl.mono ?_)
    intro w hw
    exact hev w hw
  have d := congrArg natDegree heq
  rw [natDegree_comp, natDegree_comp, hP, natDegree_C_mul_X_pow _ _ hp, natDegree_X_pow] at d
  have : Q.natDegree * (h' + 1) ≤ k' * (h' + 1) := Nat.mul_le_mul_right _ hQ
  nlinarith

end MockTheta.N58
