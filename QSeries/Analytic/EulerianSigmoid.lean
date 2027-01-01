module

public import QSeries.Analytic.LaplaceAllOrdersGauss
public import Mathlib.Analysis.Calculus.Deriv.Polynomial
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Tactic

/-!
# Eulerian-type polynomials and derivatives of polynomials in the sigmoid `e^w/(1 + e^w)`

Notation: `σ(w) = e^w/(1 + e^w)` (`eul_sig`), so `σ′ = σ(1 − σ)` where `1 + e^w ≠ 0`.

* `eul_op Q = X(1 − X)Q′` and `eul_opr r Q = rQ + X(1 − X)Q′` on `R[X]`; the Eulerian-type
  polynomials `eul_P m ∈ ℤ[X]`: `P₀ = X`, `P_{m+1} = X(1 − X)P_m′` (v248 §2);
* `eul_iteratedDeriv_exp`: on an open set `U` where `1 + e^w ≠ 0`, if
  `f(w) = e^{r(w − a)}·Q(σ(w))` on `U` then `f⁽ⁿ⁾(w) = e^{r(w − a)}·(eul_opr r)ⁿQ(σ(w))` on `U`;
  `eul_iteratedDeriv` (`r = 0`): `f = Q∘σ` on `U` gives `f⁽ⁿ⁾ = (eul_op)ⁿQ∘σ` on `U`;
* `eul_lao_coeff_mem`: for any `ℚ`-subalgebra `S` of the functions `ι → ℂ`, if `i ↦ −1/A₂(i)`,
  `i ↦ A_i(j + 3)` and `i ↦ B_i(m, l)` lie in `S`, so does `i ↦ lao_coeff N A₂(i) A_i B_i k`
  (Lemma P337's `c_k` is a polynomial with rational coefficients in these data);
  `eul_lao_coeff_congr`: `lao_coeff` only depends on `A₂`, `A (j + 3)` and `B`.
-/

@[expose] public section

open Complex Polynomial

noncomputable section

namespace QSeries.Analytic

/-- The sigmoid `σ(w) = e^w/(1 + e^w)`. -/
def eul_sig (v : ℂ) : ℂ := cexp v / (1 + cexp v)

/-- `Q ↦ X(1 − X)Q′`. -/
def eul_op {R : Type*} [CommRing R] (Q : R[X]) : R[X] := X * (1 - X) * derivative Q

/-- `Q ↦ rQ + X(1 − X)Q′` (the derivative of `e^{rw}Q(σ(w))` is `e^{rw}(eul_opr r Q)(σ(w))`). -/
def eul_opr {R : Type*} [CommRing R] (r : ℕ) (Q : R[X]) : R[X] := (r : R[X]) * Q + eul_op Q

/-- **The Eulerian-type polynomials** of v248 §2: `P₀ = X`, `P_{m+1} = X(1 − X)P_m′`. -/
def eul_P : ℕ → ℤ[X]
  | 0 => X
  | m + 1 => eul_op (eul_P m)

lemma eul_P_zero : eul_P 0 = X := rfl

lemma eul_P_succ (m : ℕ) : eul_P (m + 1) = X * (1 - X) * derivative (eul_P m) := rfl

lemma eul_P_one : eul_P 1 = X * (1 - X) := by
  simp [eul_P_succ, eul_P_zero]

lemma eul_op_neg {R : Type*} [CommRing R] (Q : R[X]) : eul_op (-Q) = -eul_op Q := by
  simp [eul_op]

lemma eul_op_iterate_neg {R : Type*} [CommRing R] (n : ℕ) (Q : R[X]) :
    eul_op^[n] (-Q) = -eul_op^[n] Q := by
  induction n with
  | zero => rfl
  | succ n ih => rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ih, eul_op_neg]

lemma eul_op_iterate_P (m n : ℕ) : eul_op^[n] (eul_P m) = eul_P (m + n) := by
  induction n with
  | zero => rfl
  | succ n ih => rw [Function.iterate_succ_apply', ih]; rfl

lemma eul_opr_zero {R : Type*} [CommRing R] : eul_opr (R := R) 0 = eul_op := by
  funext Q; simp [eul_opr]

/-! ### Derivatives -/

lemma eul_sig_hasDerivAt {v : ℂ} (h : 1 + cexp v ≠ 0) :
    HasDerivAt eul_sig (eul_sig v * (1 - eul_sig v)) v := by
  have hd := (hasDerivAt_exp v).div ((hasDerivAt_exp v).const_add 1) h
  refine hd.congr_deriv ?_
  simp only [eul_sig]
  field_simp

lemma eul_hasDerivAt_aeval {R : Type*} [CommRing R] [Algebra R ℂ] (Q : R[X]) {v : ℂ}
    (h : 1 + cexp v ≠ 0) :
    HasDerivAt (fun v ↦ aeval (eul_sig v) Q) (aeval (eul_sig v) (eul_op Q)) v := by
  have hd := (Q.hasDerivAt_aeval (eul_sig v)).comp v (eul_sig_hasDerivAt h)
  refine hd.congr_deriv ?_
  simp only [eul_op, map_mul, map_sub, aeval_X, map_one]
  ring

lemma eul_hasDerivAt_exp_aeval {R : Type*} [CommRing R] [Algebra R ℂ] (r : ℕ) (a : ℂ)
    (Q : R[X]) {v : ℂ} (h : 1 + cexp v ≠ 0) :
    HasDerivAt (fun v ↦ cexp (r * (v - a)) * aeval (eul_sig v) Q)
      (cexp (r * (v - a)) * aeval (eul_sig v) (eul_opr r Q)) v := by
  have he : HasDerivAt (fun v ↦ cexp (r * (v - a))) (cexp (r * (v - a)) * r) v := by
    have := (((hasDerivAt_id' v).sub_const a).const_mul (r : ℂ)).cexp
    simpa using this
  have hd := he.mul (eul_hasDerivAt_aeval Q h)
  refine hd.congr_deriv ?_
  simp only [eul_opr, map_add, map_mul, map_natCast]
  ring

/-- **Iterated derivatives of `e^{r(w − a)}·Q(σ(w))`** on an open set where `1 + e^w ≠ 0`. -/
theorem eul_iteratedDeriv_exp {R : Type*} [CommRing R] [Algebra R ℂ] {U : Set ℂ}
    (hU : IsOpen U) (hU1 : ∀ v ∈ U, 1 + cexp v ≠ 0) {f : ℂ → ℂ} (r : ℕ) (a : ℂ) (Q : R[X])
    (hf : ∀ v ∈ U, f v = cexp (r * (v - a)) * aeval (eul_sig v) Q) (n : ℕ) :
    ∀ v ∈ U, iteratedDeriv n f v = cexp (r * (v - a)) * aeval (eul_sig v) ((eul_opr r)^[n] Q) := by
  induction n with
  | zero => intro v hv; rw [iteratedDeriv_zero, hf v hv]; rfl
  | succ n ih =>
    intro v hv
    rw [iteratedDeriv_succ]
    have e : iteratedDeriv n f =ᶠ[nhds v]
        fun v ↦ cexp (r * (v - a)) * aeval (eul_sig v) ((eul_opr r)^[n] Q) := by
      filter_upwards [hU.mem_nhds hv] with z hz using ih z hz
    rw [e.deriv_eq, (eul_hasDerivAt_exp_aeval r a _ (hU1 v hv)).deriv,
      Function.iterate_succ_apply']

/-- **Iterated derivatives of `Q(σ(w))`** on an open set where `1 + e^w ≠ 0`:
`f = Q∘σ` on `U` gives `f⁽ⁿ⁾ = (X(1 − X)d/dX)ⁿQ∘σ` on `U`. -/
theorem eul_iteratedDeriv {R : Type*} [CommRing R] [Algebra R ℂ] {U : Set ℂ}
    (hU : IsOpen U) (hU1 : ∀ v ∈ U, 1 + cexp v ≠ 0) {f : ℂ → ℂ} (Q : R[X])
    (hf : ∀ v ∈ U, f v = aeval (eul_sig v) Q) (n : ℕ) :
    ∀ v ∈ U, iteratedDeriv n f v = aeval (eul_sig v) (eul_op^[n] Q) := by
  intro v hv
  have h := eul_iteratedDeriv_exp (f := f) hU hU1 0 0 Q (fun z hz ↦ by simp [hf z hz]) n v hv
  simpa [eul_opr_zero] using h

/-! ### Rationality of Lemma P337's coefficients -/

section Mem

variable {ι : Type*} (S : Subalgebra ℚ (ι → ℂ))

lemma eul_mem_sum {α : Type*} (s : Finset α) {F : ι → α → ℂ}
    (h : ∀ a ∈ s, (fun i ↦ F i a) ∈ S) : (fun i ↦ ∑ a ∈ s, F i a) ∈ S := by
  convert S.sum_mem h using 1
  funext i; simp [Finset.sum_apply]

lemma eul_mem_prod {α : Type*} (s : Finset α) {F : ι → α → ℂ}
    (h : ∀ a ∈ s, (fun i ↦ F i a) ∈ S) : (fun i ↦ ∏ a ∈ s, F i a) ∈ S := by
  convert S.prod_mem h using 1
  funext i; simp [Finset.prod_apply]

lemma eul_mem_mul {F G : ι → ℂ} (hF : F ∈ S) (hG : G ∈ S) : (fun i ↦ F i * G i) ∈ S :=
  S.mul_mem hF hG

lemma eul_mem_ratCast (q : ℚ) : (fun _ : ι ↦ (q : ℂ)) ∈ S := by
  convert S.algebraMap_mem q using 1
  funext i; simp

lemma eul_mem_div_nat {F : ι → ℂ} (hF : F ∈ S) (n : ℕ) : (fun i ↦ F i / (n : ℂ)) ∈ S := by
  convert eul_mem_mul S hF (eul_mem_ratCast S ((n : ℚ)⁻¹)) using 1
  funext i; push_cast; ring

lemma eul_mem_mul_nat {F : ι → ℂ} (hF : F ∈ S) (n : ℕ) : (fun i ↦ F i * (n : ℂ)) ∈ S := by
  convert eul_mem_mul S hF (eul_mem_ratCast S (n : ℚ)) using 1
  funext i; push_cast; ring

lemma eul_mem_pow {F : ι → ℂ} (hF : F ∈ S) (n : ℕ) : (fun i ↦ F i ^ n) ∈ S :=
  S.pow_mem hF n

lemma eul_mem_aeval {F : ι → ℂ} (hF : F ∈ S) (Q : ℚ[X]) : (fun i ↦ aeval (F i) Q) ∈ S := by
  induction Q using Polynomial.induction_on with
  | C a => simpa using eul_mem_ratCast S a
  | add p q hp hq =>
    simp only [map_add]; exact S.add_mem hp hq
  | monomial n a _ =>
    simp only [map_mul, aeval_C, map_pow, aeval_X]
    exact eul_mem_mul S (by simpa using eul_mem_ratCast S a) (eul_mem_pow S hF (n + 1))

/-- **Lemma P337's `c_k` is a rational polynomial in the data**: for a `ℚ`-subalgebra `S` of
`ι → ℂ`, if `i ↦ −1/A₂(i)`, `i ↦ A_i(j + 3)` (`j ≥ 0`) and `i ↦ B_i(m, l)` lie in `S`, then
so does `i ↦ lao_coeff N (A₂ i) (A i) (B i) k`. -/
theorem eul_lao_coeff_mem (N : ℕ) (A2 : ι → ℂ) (A : ι → ℕ → ℂ) (B : ι → ℕ → ℕ → ℂ)
    (h2 : (fun i ↦ -1 / A2 i) ∈ S) (hA : ∀ j, (fun i ↦ A i (j + 3)) ∈ S)
    (hB : ∀ m l, (fun i ↦ B i m l) ∈ S) (k : ℕ) :
    (fun i ↦ lao_coeff N (A2 i) (A i) (B i) k) ∈ S := by
  unfold lao_coeff
  refine eul_mem_sum S _ fun m _ ↦ eul_mem_sum S _ fun l _ ↦ eul_mem_sum S _ fun p _ ↦
    eul_mem_sum S _ fun f _ ↦ ?_
  split_ifs
  · unfold lao_term
    refine eul_mem_mul S (eul_mem_mul_nat S (eul_mem_mul S (eul_mem_div_nat S (hB m l) _)
      (eul_mem_prod S _ fun i _ ↦ hA _)) _) (eul_mem_pow S h2 _)
  · simpa using eul_mem_ratCast S 0

/-- `lao_coeff` depends on `A` only through `A (j + 3)`. -/
theorem eul_lao_coeff_congr (N : ℕ) (A2 : ℂ) {A A' : ℕ → ℂ} (B : ℕ → ℕ → ℂ)
    (h : ∀ j, A (j + 3) = A' (j + 3)) (k : ℕ) : lao_coeff N A2 A B k = lao_coeff N A2 A' B k := by
  unfold lao_coeff lao_term
  simp only [h]

end Mem

end QSeries.Analytic
