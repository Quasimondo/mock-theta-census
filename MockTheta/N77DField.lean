module

public import MockTheta.N76FLemP298
import Mathlib.Tactic

/-!
# `ϱ_j ∈ 𝕂 = ℚ[y, (1 + y/2)^{−1}]` (v230 Lemma P298 (a))

Every ingredient of the recipe (R) is built from `y` by rational operations whose only
denominators are powers of `1 + y/2` (`Li_{−n}(z) = p_n(y)` with integer coefficients, Bernoulli
numbers, factorials, `1/Φ″ = −(1 + y/2)^{−1}`). Hence `c_j(y)` and `ϱ_j(y)` are polynomials over
`ℚ` in `y` and `(1 + y/2)^{−1}` (`n77_rho_mem`), independent of everything but `j`.
-/

@[expose] public section

open Complex PowerSeries Finset

noncomputable section

namespace MockTheta.N77

open MockTheta.V190 MockTheta.V210 MockTheta.N76

/-- The generators `y` and `(1 + y/2)^{−1}`, as functions of `y`. -/
def n77_gen : Fin 2 → (ℂ → ℂ) := ![fun y ↦ y, fun y ↦ (1 + y / 2)⁻¹]

/-- `𝕂 = ℚ[y, (1 + y/2)^{−1}]`, as an algebra of functions of `y`. -/
def n77_KK : Subalgebra ℚ (ℂ → ℂ) := (MvPolynomial.aeval n77_gen).range

lemma n77_KK_y : (fun y : ℂ ↦ y) ∈ n77_KK := ⟨MvPolynomial.X 0, by simp [n77_gen]⟩

lemma n77_KK_inv : (fun y : ℂ ↦ (1 + y / 2)⁻¹) ∈ n77_KK := ⟨MvPolynomial.X 1, by simp [n77_gen]⟩

lemma n77_KK_rat (q : ℚ) : (fun _ : ℂ ↦ (q : ℂ)) ∈ n77_KK := by
  have h := n77_KK.algebraMap_mem q
  convert h using 1
  funext y
  simp [Pi.algebraMap_apply]

lemma n77_KK_add {f g : ℂ → ℂ} (hf : f ∈ n77_KK) (hg : g ∈ n77_KK) :
    (fun y ↦ f y + g y) ∈ n77_KK := n77_KK.add_mem hf hg

lemma n77_KK_mul {f g : ℂ → ℂ} (hf : f ∈ n77_KK) (hg : g ∈ n77_KK) :
    (fun y ↦ f y * g y) ∈ n77_KK := n77_KK.mul_mem hf hg

lemma n77_KK_pow {f : ℂ → ℂ} (hf : f ∈ n77_KK) (m : ℕ) : (fun y ↦ f y ^ m) ∈ n77_KK :=
  n77_KK.pow_mem hf m

lemma n77_KK_sum {ι : Type*} (s : Finset ι) {f : ι → ℂ → ℂ} (hf : ∀ i ∈ s, f i ∈ n77_KK) :
    (fun y ↦ ∑ i ∈ s, f i y) ∈ n77_KK := by
  have h := n77_KK.sum_mem hf
  convert h using 1
  funext y; simp [Finset.sum_apply]

lemma n77_KK_const_mul (q : ℚ) {f : ℂ → ℂ} (hf : f ∈ n77_KK) :
    (fun y ↦ (q : ℂ) * f y) ∈ n77_KK := n77_KK_mul (n77_KK_rat q) hf

lemma n77_KK_zero : (fun _ : ℂ ↦ (0 : ℂ)) ∈ n77_KK := by
  simpa using n77_KK_rat 0

/-- Evaluation: an element of `𝕂` is `P(y, (1 + y/2)^{−1})` for a polynomial `P` over `ℚ`. -/
lemma n77_KK_eval {f : ℂ → ℂ} (hf : f ∈ n77_KK) :
    ∃ P : MvPolynomial (Fin 2) ℚ, ∀ y : ℂ, f y = MvPolynomial.aeval ![y, (1 + y / 2)⁻¹] P := by
  obtain ⟨P, hP⟩ := hf
  refine ⟨P, fun y ↦ ?_⟩
  have h := congrArg (fun φ : MvPolynomial (Fin 2) ℚ →ₐ[ℚ] ℂ ↦ φ P)
    (MvPolynomial.comp_aeval (R := ℚ) n77_gen (Pi.evalAlgHom ℚ (fun _ : ℂ ↦ ℂ) y))
  simp only [AlgHom.comp_apply, Pi.evalAlgHom_apply] at h
  rw [← hP]
  change (MvPolynomial.aeval n77_gen) P y = _
  rw [h]
  have hg : (fun i ↦ n77_gen i y) = ![y, (1 + y / 2)⁻¹] := by
    funext i; fin_cases i <;> simp [n77_gen]
  rw [hg]

/-! ### The ingredients of the recipe -/

lemma n77_KK_dN (n i : ℕ) : (fun _ : ℂ ↦ dN n i) ∈ n77_KK := by
  have e : dN n i = ((∑ k ∈ range (i + 1), (-1 : ℚ) ^ (i - k) * i.choose k * (1 + k) ^ n : ℚ) : ℂ)
    := by
    rw [dN, DN]; push_cast
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    ring
  rw [e]; exact n77_KK_rat _

lemma n77_KK_pN (n : ℕ) : (fun y ↦ pN n y) ∈ n77_KK := by
  simp only [pN]
  exact n77_KK_sum _ fun i _ ↦ n77_KK_mul (n77_KK_dN n i) (n77_KK_pow n77_KK_y _)

/-- A family of power series with coefficients in `𝕂`. -/
def n77_SK (S : ℂ → ℂ⟦X⟧) : Prop := ∀ n, (fun y ↦ coeff n (S y)) ∈ n77_KK

lemma n77_SK_mk {c : ℕ → ℂ → ℂ} (hc : ∀ n, c n ∈ n77_KK) :
    n77_SK fun y ↦ PowerSeries.mk fun n ↦ c n y := fun n ↦ by simpa using hc n

lemma n77_SK_add {S T : ℂ → ℂ⟦X⟧} (hS : n77_SK S) (hT : n77_SK T) :
    n77_SK fun y ↦ S y + T y := fun n ↦ by simpa using n77_KK_add (hS n) (hT n)

lemma n77_SK_mul {S T : ℂ → ℂ⟦X⟧} (hS : n77_SK S) (hT : n77_SK T) :
    n77_SK fun y ↦ S y * T y := fun n ↦ by
  simp only [coeff_mul]
  exact n77_KK_sum _ fun p _ ↦ n77_KK_mul (hS p.1) (hT p.2)

lemma n77_SK_C {f : ℂ → ℂ} (hf : f ∈ n77_KK) : n77_SK fun y ↦ C (f y) := fun n ↦ by
  rcases n with _ | n
  · simpa using hf
  · simpa [coeff_C] using n77_KK_zero

lemma n77_SK_one : n77_SK fun _ ↦ (1 : ℂ⟦X⟧) := by
  have h := n77_SK_C (n77_KK_rat 1)
  simpa using h

lemma n77_SK_zero : n77_SK fun _ ↦ (0 : ℂ⟦X⟧) := fun n ↦ by simpa using n77_KK_zero

lemma n77_SK_pow {S : ℂ → ℂ⟦X⟧} (hS : n77_SK S) (m : ℕ) : n77_SK fun y ↦ S y ^ m := by
  induction m with
  | zero => simpa using n77_SK_one
  | succ m ih => simpa [pow_succ] using n77_SK_mul ih hS

lemma n77_SK_smul (q : ℚ) {S : ℂ → ℂ⟦X⟧} (hS : n77_SK S) : n77_SK fun y ↦ (q : ℂ) • S y :=
  fun n ↦ by simpa [coeff_smul] using n77_KK_const_mul q (hS n)

lemma n77_SK_sum {ι : Type*} (s : Finset ι) {S : ι → ℂ → ℂ⟦X⟧} (hS : ∀ i ∈ s, n77_SK (S i)) :
    n77_SK fun y ↦ ∑ i ∈ s, S i y := fun n ↦ by
  simp only [map_sum]
  exact n77_KK_sum s fun i hi ↦ hS i hi n

lemma n77_KK_eRec {q : ℂ → ℕ → ℂ} (hq : ∀ m, (fun y ↦ q y m) ∈ n77_KK) (n : ℕ) :
    (fun y ↦ eRec (q y) n) ∈ n77_KK := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    rcases n with _ | n
    · simpa [eRec_zero] using n77_KK_rat 1
    · have e : (fun y ↦ eRec (q y) (n + 1)) = fun y ↦ ((1 / (n + 1) : ℚ) : ℂ) *
          ∑ i ∈ range (n + 1), (((i + 1 : ℕ) : ℚ) : ℂ) * (q y (i + 1) * eRec (q y) (n - i)) := by
        funext y; rw [eRec_succ, Finset.mul_sum, Finset.sum_div]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        push_cast; field_simp
      rw [e]
      refine n77_KK_const_mul _ (n77_KK_sum _ fun i hi ↦ n77_KK_const_mul _
        (n77_KK_mul (hq _) (ih _ ?_)))
      have := Finset.mem_range.1 hi; omega

lemma n77_SK_eRecA {q : ℂ → ℕ → ℂ⟦X⟧} (hq : ∀ m, n77_SK fun y ↦ q y m) (n : ℕ) :
    n77_SK fun y ↦ eRecA (q y) n := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    rcases n with _ | n
    · simpa [eRecA_zero] using n77_SK_one
    · have e : (fun y ↦ eRecA (q y) (n + 1)) = fun y ↦ ((1 / (n + 1) : ℚ) : ℂ) •
          ∑ i ∈ range (n + 1), (((i + 1 : ℕ) : ℚ) : ℂ) • (q y (i + 1) * eRecA (q y) (n - i)) := by
        funext y; rw [eRecA_succ]; push_cast
        congr 1
        rw [one_div]
      rw [e]
      refine n77_SK_smul _ (n77_SK_sum _ fun i hi ↦ n77_SK_smul _
        (n77_SK_mul (hq _) (ih _ ?_)))
      have := Finset.mem_range.1 hi; omega

lemma n77_SK_expS {S : ℂ → ℂ⟦X⟧} (hS : n77_SK S) : n77_SK fun y ↦ expS (S y) := by
  simp only [expS]
  refine n77_SK_mk fun n ↦ n77_KK_eRec (fun m ↦ ?_) n
  by_cases hm : m = 0
  · simpa [hm] using n77_KK_zero
  · simpa [hm] using hS m

lemma n77_SK_chiR : n77_SK chiR := by
  intro m
  by_cases hm : m < 3
  · simpa [chiR, hm] using n77_KK_zero
  · have e : (fun y ↦ coeff m (chiR y)) = fun y ↦ ((1 / (2 * m.factorial) : ℚ) : ℂ) *
        pN (m - 2) y := by
      funext y; simp only [chiR, coeff_mk, hm, ite_false]; push_cast; ring
    rw [e]; exact n77_KK_const_mul _ (n77_KK_pN _)

lemma n77_SK_a0R : n77_SK a0R := by
  intro m
  by_cases hm : m = 0
  · simpa [a0R, hm] using n77_KK_zero
  · have e : (fun y ↦ coeff m (a0R y)) = fun y ↦ ((1 / (2 * m.factorial) : ℚ) : ℂ) *
        (((if m = 1 then 1 else 0 : ℚ) : ℂ) + pN (m - 1) y) := by
      funext y; simp only [a0R, coeff_mk, hm, ite_false]; push_cast
      split_ifs <;> ring
    rw [e]; exact n77_KK_const_mul _ (n77_KK_add (n77_KK_rat _) (n77_KK_pN _))

lemma n77_SK_PS (n : ℕ) : n77_SK fun y ↦ PS y n := by
  simp only [PS]
  refine n77_SK_mk fun p ↦ ?_
  have e : (fun y ↦ pN (n + p) y / p.factorial) = fun y ↦ ((1 / p.factorial : ℚ) : ℂ) *
      pN (n + p) y := by
    funext y; push_cast; ring
  rw [e]; exact n77_KK_const_mul _ (n77_KK_pN _)

lemma n77_SK_qR (m : ℕ) : n77_SK fun y ↦ qR y m := by
  simp only [qR]
  refine n77_SK_add ?_ ?_
  · have h := n77_SK_C (n77_KK_rat (if m = 1 then 1 / 8 else 0))
    convert h using 3; split_ifs <;> simp
  · by_cases hm : m % 2 = 1
    · simp only [hm, ite_true]
      refine n77_SK_mul (n77_SK_C ?_) (n77_SK_PS _)
      have e : (fun _ : ℂ ↦ bc ((m + 1) / 2) * 2 ^ m) = fun _ ↦
          ((bernoulli (2 * ((m + 1) / 2)) / (2 * ((m + 1) / 2)).factorial * 2 ^ m : ℚ) : ℂ) := by
        funext y; simp only [bc]; push_cast; ring
      rw [e]; exact n77_KK_rat _
    · simpa [hm] using n77_SK_zero

lemma n77_SK_ampR (k : ℕ) : n77_SK fun y ↦ ampR y k := by
  simp only [ampR]
  exact n77_SK_mul (n77_SK_expS n77_SK_a0R) (n77_SK_eRecA n77_SK_qR k)

lemma n77_KK_cR (j : ℕ) : (fun y ↦ cR y j) ∈ n77_KK := by
  simp only [cR]
  refine n77_KK_sum _ fun x _ ↦ ?_
  have e : (fun y ↦ coeff (2 * x.2.2) (chiR y ^ x.2.1 * ampR y x.1) / x.2.1.factorial *
      ((2 * x.2.2 - 1).doubleFactorial : ℂ) / PhiPP y ^ x.2.2) = fun y ↦
      (((2 * x.2.2 - 1).doubleFactorial / x.2.1.factorial * (-1) ^ x.2.2 : ℚ) : ℂ) *
        (coeff (2 * x.2.2) (chiR y ^ x.2.1 * ampR y x.1) * ((1 + y / 2)⁻¹) ^ x.2.2) := by
    funext y
    have hP : PhiPP y = -(1 + y / 2) := by rw [PhiPP]; ring
    rw [hP, div_eq_mul_inv _ ((-(1 + y / 2)) ^ x.2.2), ← inv_pow, inv_neg, neg_pow]
    push_cast; ring
  rw [e]
  exact n77_KK_const_mul _ (n77_KK_mul (n77_SK_mul (n77_SK_pow n77_SK_chiR _) (n77_SK_ampR _) _)
    (n77_KK_pow n77_KK_inv _))

/-- **`ϱ_j ∈ 𝕂`**: `ϱ_j(y) = P_j(y, (1 + y/2)^{−1})` with `P_j ∈ ℚ[Y₀, Y₁]` depending only on
`j`. -/
theorem n77_rho_mem (j : ℕ) : ∃ P : MvPolynomial (Fin 2) ℚ,
    ∀ y : ℂ, n76_rho y j = MvPolynomial.aeval ![y, (1 + y / 2)⁻¹] P := by
  refine n77_KK_eval ?_
  have e : (fun y ↦ n76_rho y j) = fun y ↦ ∑ k ∈ range (j + 1),
      (((-1 / 8) ^ k / k.factorial : ℚ) : ℂ) * cR y (j - k) := by
    funext y; rw [n76_rho_eq]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    push_cast; ring
  rw [e]
  exact n77_KK_sum _ fun k _ ↦ n77_KK_const_mul _ (n77_KK_cR _)

end MockTheta.N77
