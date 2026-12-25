module

public import Mathlib.Analysis.SpecialFunctions.Complex.Log
public import Mathlib.RingTheory.RootsOfUnity.Complex
public import Mathlib.LinearAlgebra.Matrix.Trace
public import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs
public import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Tactic

/-!
# v33 Lemma B: no continuation of the lower block at `x₀ = −h/k`

Notation of v30/v31: `z = e^{2πia}`, `p = e^{−πi/x}`, `T = e^{πi(2a−1)/x}`,
`A(z; q) = (0 1/(zq²); 1 −1/q)`, `C_b(a, x) = (p −p/T; −1 0)`. For `x₀ = −h/k` with coprime
`h, k ≥ 1` and `q₀ = e^{2πix₀}` there is no `B̂ : ℂ → GL₂(ℂ)` with `B̂(a + x₀) = B̂(a)A(z; q₀)`
and `B̂(a + 1) = C_b(a, x₀)B̂(a)` for all `a` (`lemmaB`).

The proof is v33's. Iterating, `B̂(a − h) = B̂(a)𝒜(a)` with `𝒜 = A(z)A(zq₀)⋯A(zq₀^{k−1})`, and
`B̂(a − h) = 𝒢(a)B̂(a)` with `𝒢 = C_b(a − h)⁻¹⋯C_b(a − 1)⁻¹`; so `tr 𝒜(a) = tr 𝒢(a)`.
`tr 𝒜 = F(1/z)` for a polynomial `F` of degree `≤ k` without the term of degree `k` (the
coefficient of `X^k` is the trace of a product of strictly upper triangular matrices), and
`tr 𝒢 = P(T)` for a polynomial `P` of degree `h` with leading coefficient `≠ 0` (the product of
the lower triangular coefficient matrices has nonzero `(1, 1)`-entry). As `T(a + x₀) = T(a)` and
`z(a + x₀) = z(a)q₀`, `F(w) = F(w/q₀)` for all `w ≠ 0`; `q₀` is a primitive `k`-th root of unity,
so `F` is constant, and then `P(T) = const` for all `T ≠ 0`, against `deg P = h ≥ 1`.
-/

@[expose] public section

open Polynomial Complex

noncomputable section

namespace MockTheta.T4

/-! ## The matrices of v30/v31 -/

/-- `A(z; q) = (0 1/(zq²); 1 −1/q)`. -/
def t4_lbA (z q : ℂ) : Matrix (Fin 2) (Fin 2) ℂ := !![0, 1 / (z * q ^ 2); 1, -1 / q]

/-- `p = e^{−πi/x}`. -/
def t4_lbp (x : ℂ) : ℂ := exp (-(Real.pi * I) / x)

/-- `T(a) = e^{πi(2a−1)/x}`. -/
def t4_lbT (a x : ℂ) : ℂ := exp (Real.pi * I * (2 * a - 1) / x)

/-- `C_b(a, x) = (p −p/T; −1 0)`. -/
def t4_lbC (a x : ℂ) : Matrix (Fin 2) (Fin 2) ℂ :=
  !![t4_lbp x, -t4_lbp x / t4_lbT a x; -1, 0]

/-- `C_b(a, x)⁻¹ = (0 −1; −T/p −T)`. -/
def t4_lbE (a x : ℂ) : Matrix (Fin 2) (Fin 2) ℂ :=
  !![0, -1; -t4_lbT a x / t4_lbp x, -t4_lbT a x]

lemma t4_lbE_mul_C (a x : ℂ) : t4_lbE a x * t4_lbC a x = 1 := by
  have hp : t4_lbp x ≠ 0 := exp_ne_zero _
  have hT : t4_lbT a x ≠ 0 := exp_ne_zero _
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [t4_lbE, t4_lbC, Matrix.mul_apply, Fin.sum_univ_two] <;> field_simp; ring

/-! ## Degrees of products of matrices with entries of degree `≤ 1` -/

/-- The entries of `M` have degree `≤ m`, with coefficients of `X^m` the entries of `M'`. -/
def t4_DegP (M : Matrix (Fin 2) (Fin 2) ℂ[X]) (m : ℕ) (M' : Matrix (Fin 2) (Fin 2) ℂ) : Prop :=
  ∀ i j, (M i j).natDegree ≤ m ∧ (M i j).coeff m = M' i j

lemma t4_DegP_one : t4_DegP 1 0 1 := fun i j ↦ by
  by_cases h : i = j
  · subst h; simp
  · simp [Matrix.one_apply_ne h]

lemma t4_DegP_mul {M N : Matrix (Fin 2) (Fin 2) ℂ[X]} {m n : ℕ} {M' N' : Matrix (Fin 2) (Fin 2) ℂ}
    (hM : t4_DegP M m M') (hN : t4_DegP N n N') : t4_DegP (M * N) (m + n) (M' * N') :=
  fun i j ↦ by
    simp only [Matrix.mul_apply, Fin.sum_univ_two]
    refine ⟨natDegree_add_le_of_degree_le ?_ ?_, ?_⟩
    · exact natDegree_mul_le.trans (add_le_add (hM i 0).1 (hN 0 j).1)
    · exact natDegree_mul_le.trans (add_le_add (hM i 1).1 (hN 1 j).1)
    · rw [coeff_add, coeff_mul_add_eq_of_natDegree_le (hM i 0).1 (hN 0 j).1,
        coeff_mul_add_eq_of_natDegree_le (hM i 1).1 (hN 1 j).1, (hM i 0).2, (hN 0 j).2,
        (hM i 1).2, (hN 1 j).2]

lemma t4_deg_CX (c : ℂ) : (Polynomial.C c * X).natDegree ≤ 1 :=
  (natDegree_C_mul_le _ _).trans natDegree_X_le

lemma t4_one_coeff0 (i j : Fin 2) : ((1 : Matrix (Fin 2) (Fin 2) ℂ[X]) i j).coeff 0 =
    (1 : Matrix (Fin 2) (Fin 2) ℂ) i j := by
  by_cases h : i = j
  · subst h; simp
  · simp [Matrix.one_apply_ne h]

/-! ## The polynomial matrices for `𝒜` and `𝒢` -/

/-- `A(zq₀^j; q₀)` as a polynomial matrix in `w = 1/z`. -/
def t4_lbAp (q : ℂ) (j : ℕ) : Matrix (Fin 2) (Fin 2) ℂ[X] :=
  !![0, Polynomial.C ((q ^ j * q ^ 2)⁻¹) * X; 1, Polynomial.C (-1 / q)]

/-- `A(z)A(zq₀)⋯A(zq₀^{n−1})` as a polynomial matrix in `w = 1/z`. -/
def t4_lbPA (q : ℂ) : ℕ → Matrix (Fin 2) (Fin 2) ℂ[X]
  | 0 => 1
  | n + 1 => t4_lbPA q n * t4_lbAp q n

/-- `C_b(a − j)⁻¹` as a polynomial matrix in `T = T(a)`, `T(a − j) = λʲT(a)`. -/
def t4_lbEp (p l : ℂ) (j : ℕ) : Matrix (Fin 2) (Fin 2) ℂ[X] :=
  !![0, -1; -Polynomial.C (l ^ j / p) * X, -Polynomial.C (l ^ j) * X]

/-- `C_b(a − n)⁻¹⋯C_b(a − 1)⁻¹` as a polynomial matrix in `T = T(a)`. -/
def t4_lbPG (p l : ℂ) : ℕ → Matrix (Fin 2) (Fin 2) ℂ[X]
  | 0 => 1
  | n + 1 => t4_lbEp p l (n + 1) * t4_lbPG p l n

lemma t4_lbPA_deg (q : ℂ) (n : ℕ) : ∃ U : Matrix (Fin 2) (Fin 2) ℂ, t4_DegP (t4_lbPA q n) n U ∧
    (n ≠ 0 → U 0 0 = 0 ∧ U 1 0 = 0 ∧ U 1 1 = 0) := by
  induction n with
  | zero => exact ⟨1, t4_DegP_one, fun h ↦ absurd rfl h⟩
  | succ n ih =>
    obtain ⟨U, hU, hU0⟩ := ih
    have hA : t4_DegP (t4_lbAp q n) 1 !![0, (q ^ n * q ^ 2)⁻¹; 0, 0] := fun i j ↦ by
      fin_cases i <;> fin_cases j <;>
        simp [t4_lbAp, t4_deg_CX, coeff_one, -map_inv₀, -map_mul]
    refine ⟨U * !![0, (q ^ n * q ^ 2)⁻¹; 0, 0], t4_DegP_mul hU hA, fun _ ↦ ?_⟩
    rcases eq_or_ne n 0 with rfl | hn
    · have : U = 1 := by ext i j; exact (hU i j).2.symm.trans (t4_one_coeff0 i j)
      simp [this]
    · obtain ⟨h1, h2, h3⟩ := hU0 hn
      simp [Matrix.mul_apply, Fin.sum_univ_two, h1, h2, h3]

lemma t4_lbPG_deg (p l : ℂ) (hl : l ≠ 0) (n : ℕ) :
    ∃ L : Matrix (Fin 2) (Fin 2) ℂ, t4_DegP (t4_lbPG p l n) n L ∧
      (n ≠ 0 → L 0 0 = 0 ∧ L 0 1 = 0 ∧ L 1 1 ≠ 0) := by
  induction n with
  | zero => exact ⟨1, t4_DegP_one, fun h ↦ absurd rfl h⟩
  | succ n ih =>
    obtain ⟨L, hL, hL0⟩ := ih
    have hE : t4_DegP (t4_lbEp p l (n + 1)) 1 !![0, 0; -(l ^ (n + 1) / p), -l ^ (n + 1)] :=
      fun i j ↦ by
        fin_cases i <;> fin_cases j <;>
          simp [t4_lbEp, t4_deg_CX, coeff_one, ← C_neg, -map_neg, -map_div₀, -map_pow]
    have hm := t4_DegP_mul hE hL
    rw [Nat.add_comm 1 n] at hm
    refine ⟨!![0, 0; -(l ^ (n + 1) / p), -l ^ (n + 1)] * L, hm, fun _ ↦ ?_⟩
    rcases eq_or_ne n 0 with rfl | hn
    · have : L = 1 := by ext i j; exact (hL i j).2.symm.trans (t4_one_coeff0 i j)
      simp [this, hl]
    · obtain ⟨h1, h2, h3⟩ := hL0 hn
      simp [Matrix.mul_apply, Fin.sum_univ_two, h1, h2, h3, hl]

/-! ## Evaluation -/

/-- `A(z)A(zq)⋯A(zq^{n−1})`. -/
def t4_lbAA (z q : ℂ) : ℕ → Matrix (Fin 2) (Fin 2) ℂ
  | 0 => 1
  | n + 1 => t4_lbAA z q n * t4_lbA (z * q ^ n) q

lemma t4_lbPA_eval (z q : ℂ) (n : ℕ) :
    (evalRingHom z⁻¹).mapMatrix (t4_lbPA q n) = t4_lbAA z q n := by
  induction n with
  | zero => simp [t4_lbPA, t4_lbAA]
  | succ n ih =>
    rw [t4_lbPA, t4_lbAA, map_mul, ih]
    congr 1
    ext i j
    fin_cases i <;> fin_cases j <;> simp [t4_lbAp, t4_lbA, mul_comm]
    ring

/-- `C_b(a − n)⁻¹⋯C_b(a − 1)⁻¹`. -/
def t4_lbGG (a x : ℂ) : ℕ → Matrix (Fin 2) (Fin 2) ℂ
  | 0 => 1
  | n + 1 => t4_lbE (a - (n + 1)) x * t4_lbGG a x n

lemma t4_lbT_sub (a x : ℂ) (j : ℕ) :
    t4_lbT (a - j) x = exp (-(2 * Real.pi * I) / x) ^ j * t4_lbT a x := by
  rw [t4_lbT, t4_lbT, ← exp_nat_mul, ← exp_add]
  congr 1
  ring

lemma t4_lbPG_eval (a x : ℂ) (n : ℕ) :
    (evalRingHom (t4_lbT a x)).mapMatrix
      (t4_lbPG (t4_lbp x) (exp (-(2 * Real.pi * I) / x)) n) = t4_lbGG a x n := by
  induction n with
  | zero => simp [t4_lbPG, t4_lbGG]
  | succ n ih =>
    rw [t4_lbPG, t4_lbGG, map_mul, ih]
    congr 1
    have h := t4_lbT_sub a x (n + 1)
    push_cast at h
    ext i j
    fin_cases i <;> fin_cases j <;> simp [t4_lbEp, t4_lbE, h]
    ring

/-! ## Lemma B -/

/-- `x₀ = −h/k`. -/
def t4_lbx (h k : ℕ) : ℂ := -(h : ℂ) / k

/-- **Lemma B** (v33). Let `x₀ = −h/k` with coprime integers `h, k ≥ 1`, `q₀ = e^{2πix₀}`. There is
no `B̂ : ℂ → GL₂(ℂ)` with `B̂(a + x₀) = B̂(a)·A(z; q₀)` (`z = e^{2πia}`) and
`B̂(a + 1) = C_b(a, x₀)·B̂(a)` for all `a`.

Scope: `A(z; q) = (0 1/(zq²); 1 −1/q)`, `C_b(a, x) = (p −p/T; −1 0)` with `p = e^{−πi/x}`,
`T = e^{πi(2a−1)/x}` as in v30/v31 (`t4_lbA`, `t4_lbC`); `B̂` is any function, no regularity is
used. Nothing is omitted.

[formalises: v33 Lemma B] -/
theorem lemmaB (h k : ℕ) (hh : 0 < h) (hk : 0 < k) (hcop : h.Coprime k) :
    ¬ ∃ B : ℂ → GL (Fin 2) ℂ,
      (∀ a, (B (a + t4_lbx h k) : Matrix (Fin 2) (Fin 2) ℂ) =
        B a * t4_lbA (exp (2 * Real.pi * I * a)) (exp (2 * Real.pi * I * t4_lbx h k))) ∧
      ∀ a, (B (a + 1) : Matrix (Fin 2) (Fin 2) ℂ) = t4_lbC a (t4_lbx h k) * B a := by
  rintro ⟨B, h1, h2⟩
  set x := t4_lbx h k with hx
  set q := exp (2 * Real.pi * I * x) with hq
  set l := exp (-(2 * Real.pi * I) / x) with hl
  set p := t4_lbp x
  have hk0 : (k : ℂ) ≠ 0 := by exact_mod_cast hk.ne'
  have hh0 : (h : ℂ) ≠ 0 := by exact_mod_cast hh.ne'
  have hx0 : x ≠ 0 := by rw [hx, t4_lbx]; exact div_ne_zero (neg_ne_zero.mpr hh0) hk0
  have hkx : (k : ℂ) * x = -h := by rw [hx, t4_lbx]; field_simp
  -- iterate the first relation
  have hA : ∀ a (n : ℕ), (B (a + n * x) : Matrix (Fin 2) (Fin 2) ℂ) =
      B a * t4_lbAA (exp (2 * Real.pi * I * a)) q n := by
    intro a n
    induction n with
    | zero => simp [t4_lbAA]
    | succ n ih =>
      rw [t4_lbAA, ← mul_assoc, ← ih, show a + ((n + 1 : ℕ) : ℂ) * x = (a + n * x) + x by
        push_cast; ring, h1, hq, ← exp_nat_mul, ← exp_add]
      congr 3
      ring
  -- iterate the second relation
  have hG : ∀ a (n : ℕ), (B (a - n) : Matrix (Fin 2) (Fin 2) ℂ) = t4_lbGG a x n * B a := by
    intro a n
    induction n with
    | zero => simp [t4_lbGG]
    | succ n ih =>
      have e := h2 (a - (n + 1 : ℕ))
      rw [show a - ((n + 1 : ℕ) : ℂ) + 1 = a - n by push_cast; ring, ih] at e
      rw [t4_lbGG, mul_assoc, e, ← mul_assoc]
      push_cast
      rw [t4_lbE_mul_C, one_mul]
  -- the traces agree
  have htr : ∀ a, (t4_lbAA (exp (2 * Real.pi * I * a)) q k).trace = (t4_lbGG a x h).trace := by
    intro a
    have e := hA a k
    rw [show a + (k : ℂ) * x = a - h by rw [hkx]; ring, hG a h] at e
    have hB : (↑((B a)⁻¹) : Matrix (Fin 2) (Fin 2) ℂ) * (B a : Matrix (Fin 2) (Fin 2) ℂ) = 1 := by
      rw [← Matrix.GeneralLinearGroup.coe_mul, inv_mul_cancel, Matrix.GeneralLinearGroup.coe_one]
    have hB' : (B a : Matrix (Fin 2) (Fin 2) ℂ) * (↑((B a)⁻¹) : Matrix (Fin 2) (Fin 2) ℂ) = 1 := by
      rw [← Matrix.GeneralLinearGroup.coe_mul, mul_inv_cancel, Matrix.GeneralLinearGroup.coe_one]
    have e' : t4_lbAA (exp (2 * Real.pi * I * a)) q k =
        (↑((B a)⁻¹) : Matrix (Fin 2) (Fin 2) ℂ) * (t4_lbGG a x h * B a) := by
      rw [e, ← mul_assoc, hB, one_mul]
    rw [e', Matrix.trace_mul_comm, mul_assoc, hB', mul_one]
  -- the polynomials
  obtain ⟨U, hU, hU0⟩ := t4_lbPA_deg q k
  obtain ⟨U00, U10, U11⟩ := hU0 hk.ne'
  have hl0 : l ≠ 0 := exp_ne_zero _
  obtain ⟨L, hL, hL0⟩ := t4_lbPG_deg p l hl0 h
  obtain ⟨L00, -, L11⟩ := hL0 hh.ne'
  set F := t4_lbPA q k 0 0 + t4_lbPA q k 1 1 with hFdef
  set P := t4_lbPG p l h 0 0 + t4_lbPG p l h 1 1 with hPdef
  have hFe : ∀ z : ℂ, F.eval z⁻¹ = (t4_lbAA z q k).trace := fun z ↦ by
    have e := t4_lbPA_eval z q k
    rw [Matrix.trace_fin_two, ← e]
    simp [hFdef]
  have hPe : ∀ a, P.eval (t4_lbT a x) = (t4_lbGG a x h).trace := fun a ↦ by
    have e := t4_lbPG_eval a x h
    rw [Matrix.trace_fin_two, ← e]
    simp [hPdef, p, l]
  have hFP : ∀ a, F.eval (exp (2 * Real.pi * I * a))⁻¹ = P.eval (t4_lbT a x) := fun a ↦ by
    rw [hFe, hPe, htr]
  have h2pi : (2 * Real.pi * I : ℂ) ≠ 0 := by simp [Real.pi_ne_zero]
  -- `F(w) = F(w/q)` for `w ≠ 0`
  have hinv : ∀ w : ℂ, w ≠ 0 → F.eval (w * q⁻¹) = F.eval w := by
    intro w hw
    set a := log w⁻¹ / (2 * Real.pi * I)
    have ha : exp (2 * Real.pi * I * a) = w⁻¹ := by
      rw [show 2 * Real.pi * I * a = log w⁻¹ by simp only [a]; field_simp]
      exact exp_log (inv_ne_zero hw)
    have ha' : exp (2 * Real.pi * I * (a + x)) = w⁻¹ * q := by
      rw [mul_add, exp_add, ha]
    have hT : t4_lbT (a + x) x = t4_lbT a x := by
      rw [t4_lbT, t4_lbT, show Real.pi * I * (2 * (a + x) - 1) / x =
        Real.pi * I * (2 * a - 1) / x + 2 * Real.pi * I by field_simp; ring, exp_add,
        exp_two_pi_mul_I, mul_one]
    have e1 := hFP (a + x)
    rw [ha', hT, ← hFP a, ha] at e1
    simpa only [mul_inv, inv_inv] using e1
  -- `q⁻¹` is a primitive `k`-th root of unity
  have hprim : IsPrimitiveRoot q⁻¹ k := by
    have := isPrimitiveRoot_exp_of_coprime h k hk.ne' hcop
    convert this using 1
    rw [hq, ← exp_neg, hx, t4_lbx]
    congr 1
    ring
  -- `F` is constant
  have hFc : ∀ d : ℕ, d ≠ 0 → F.coeff d = 0 := by
    have hz : F.comp (Polynomial.C q⁻¹ * X) - F = 0 := by
      apply eq_zero_of_infinite_isRoot
      refine Set.Infinite.mono (fun w (hw : w ∈ ({0} : Set ℂ)ᶜ) ↦ ?_)
        (Set.finite_singleton (0 : ℂ)).infinite_compl
      simp only [Set.mem_ofPred_eq, IsRoot, eval_sub, eval_comp, eval_mul, eval_C, eval_X]
      rw [mul_comm, hinv w hw, sub_self]
    intro d hd
    have e := congrArg (fun f : ℂ[X] ↦ f.coeff d) hz
    simp only [coeff_sub, comp_C_mul_X_coeff, coeff_zero] at e
    rcases lt_trichotomy d k with hdk | rfl | hdk
    · have hne := hprim.pow_ne_one_of_pos_of_lt hd hdk
      have : F.coeff d * (q⁻¹ ^ d - 1) = 0 := by linear_combination e
      exact (mul_eq_zero.mp this).resolve_right (sub_ne_zero.mpr hne)
    · rw [hFdef, coeff_add, (hU 0 0).2, (hU 1 1).2, U00, U11, add_zero]
    · exact coeff_eq_zero_of_natDegree_lt
        ((natDegree_add_le_of_degree_le (hU 0 0).1 (hU 1 1).1).trans_lt hdk)
  have hF0 : F = Polynomial.C (F.coeff 0) :=
    eq_C_of_natDegree_le_zero (natDegree_le_iff_coeff_eq_zero.mpr fun N hN ↦ hFc N hN.ne')
  -- `P` is constant on `ℂˣ`
  have hP : P - Polynomial.C (F.coeff 0) = 0 := by
    apply eq_zero_of_infinite_isRoot
    refine Set.Infinite.mono (fun t (ht : t ∈ ({0} : Set ℂ)ᶜ) ↦ ?_)
      (Set.finite_singleton (0 : ℂ)).infinite_compl
    have ht0 : t ≠ 0 := ht
    set a := (x * log t / (Real.pi * I) + 1) / 2
    have hTa : t4_lbT a x = t := by
      have hpi : (Real.pi * I : ℂ) ≠ 0 := by simp [Real.pi_ne_zero]
      rw [t4_lbT, show Real.pi * I * (2 * a - 1) / x = log t by simp only [a]; field_simp; ring]
      exact exp_log ht0
    simp only [Set.mem_ofPred_eq, IsRoot, eval_sub, eval_C]
    rw [← hTa, ← hFP a, hF0, eval_C, coeff_C_zero, sub_self]
  have e := congrArg (fun f : ℂ[X] ↦ f.coeff h) hP
  simp only [coeff_sub, coeff_C, hh.ne', ↓reduceIte, sub_zero, coeff_zero] at e
  rw [hPdef, coeff_add, (hL 0 0).2, (hL 1 1).2, L00, zero_add] at e
  exact L11 e

end MockTheta.T4

end
