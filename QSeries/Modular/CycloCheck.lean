module

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Analysis.SpecialFunctions.Complex.Log
import Mathlib.Tactic

/-!
# Kernel-checked identities in cyclotomic fields

Identities `Σ cᵢ ζ^{eᵢ} = 0` for a root of unity `ζ` are checked by the kernel (`decide +kernel`,
no `native_decide`) through integer polynomial arithmetic on lists:

* `cyEv ζ l = Σ c ζ^e` for a list `l` of monomials `(c, e) ∈ ℤ × ℤ` (`zpow`); `cyMul n` multiplies
  two lists, with exponents reduced mod `n` (`cyEv_mul`, for `ζⁿ = 1`);
* `cyDense n l` is the coefficient list (length `n`) of `l`, `cyPev ζ p = Σ pᵢ ζⁱ`
  (`cyPev_dense`), and `cyPmul` the product of coefficient lists (`cyPev_pmul`);
* `cyCheck f p`: `p = f·q` up to trailing zeros, where `q = cyDiv f p` is the quotient by long
  division (computed, not proved correct); `cyPev_eq_zero_of_check`: if `f(ζ) = 0` and the check
  passes, `p(ζ) = 0`;
* `cyPhi140`, the 140th cyclotomic polynomial, and `cyPev_phi140`: `Φ₁₄₀(ζ₁₄₀) = 0` for
  `ζ₁₄₀ = e^{2πi/140}`, from the kernel identity `Φ₁₄₀(x)(x¹⁰ + 1)(x¹⁴ + 1) = (x⁷⁰ + 1)(x² + 1)`;
  `cyEv_cos140`: `2cos(πn/70) = ζ₁₄₀ⁿ + ζ₁₄₀⁻ⁿ`; `cyEv_sqrt5`: `√5 = ζ²⁸ − ζ⁵⁶ − ζ⁸⁴ + ζ¹¹²`.
-/

@[expose] public section

open Complex
open scoped Real

namespace QSeries.Modular

/-! ## Monomial lists -/

/-- `Σ c ζ^e` over the monomials `(c, e)` of `l`. -/
noncomputable def cyEv {K : Type*} [Field K] (ζ : K) (l : List (ℤ × ℤ)) : K :=
  (l.map fun p ↦ (p.1 : K) * ζ ^ p.2).sum

/-- The product of two monomial lists, exponents mod `n`. -/
def cyMul (n : ℤ) (l₁ l₂ : List (ℤ × ℤ)) : List (ℤ × ℤ) :=
  l₁.flatMap fun p ↦ l₂.map fun q ↦ (p.1 * q.1, (p.2 + q.2) % n)

/-- `c·l`. -/
def cyScale (c : ℤ) (l : List (ℤ × ℤ)) : List (ℤ × ℤ) := l.map fun p ↦ (c * p.1, p.2)

section Ev

variable {K : Type*} [Field K] (ζ : K)

@[simp] lemma cyEv_nil : cyEv ζ [] = 0 := rfl

@[simp] lemma cyEv_cons (p : ℤ × ℤ) (l : List (ℤ × ℤ)) :
    cyEv ζ (p :: l) = p.1 * ζ ^ p.2 + cyEv ζ l := by
  simp [cyEv]

@[simp] lemma cyEv_append (l₁ l₂ : List (ℤ × ℤ)) : cyEv ζ (l₁ ++ l₂) = cyEv ζ l₁ + cyEv ζ l₂ := by
  simp [cyEv]

lemma cyEv_flatten (L : List (List (ℤ × ℤ))) : cyEv ζ L.flatten = (L.map (cyEv ζ)).sum := by
  induction L with
  | nil => simp
  | cons l L ih => simp [ih]

@[simp] lemma cyEv_scale (c : ℤ) (l : List (ℤ × ℤ)) : cyEv ζ (cyScale c l) = c * cyEv ζ l := by
  induction l with
  | nil => simp [cyScale]
  | cons p l ih =>
    simp only [cyScale, List.map_cons, cyEv_cons] at ih ⊢
    rw [ih]; push_cast; ring

lemma zpow_emod_of_pow_eq_one {ζ : K} {n : ℕ} (hn : 0 < n) (hζ : ζ ^ n = 1) (e : ℤ) :
    ζ ^ (e % (n : ℤ)) = ζ ^ e := by
  have hζ0 : ζ ≠ 0 := by
    rintro rfl; rw [zero_pow hn.ne'] at hζ; exact zero_ne_one hζ
  conv_rhs => rw [← Int.emod_add_mul_ediv e n]
  rw [zpow_add₀ hζ0, zpow_mul, zpow_natCast, hζ, one_zpow, mul_one]

lemma cyEv_map_mul {ζ : K} {n : ℕ} (hn : 0 < n) (hζ : ζ ^ n = 1) (p : ℤ × ℤ)
    (l₂ : List (ℤ × ℤ)) :
    cyEv ζ (l₂.map fun q ↦ (p.1 * q.1, (p.2 + q.2) % (n : ℤ))) = p.1 * ζ ^ p.2 * cyEv ζ l₂ := by
  have hζ0 : ζ ≠ 0 := by
    rintro rfl; rw [zero_pow hn.ne'] at hζ; exact zero_ne_one hζ
  induction l₂ with
  | nil => simp
  | cons q l₂ ih₂ =>
    simp only [List.map_cons, cyEv_cons, ih₂, zpow_emod_of_pow_eq_one hn hζ, zpow_add₀ hζ0]
    push_cast; ring

lemma cyEv_mul {ζ : K} {n : ℕ} (hn : 0 < n) (hζ : ζ ^ n = 1) (l₁ l₂ : List (ℤ × ℤ)) :
    cyEv ζ (cyMul n l₁ l₂) = cyEv ζ l₁ * cyEv ζ l₂ := by
  induction l₁ with
  | nil => simp [cyMul]
  | cons p l ih =>
    simp only [cyMul, List.flatMap_cons, cyEv_append, cyEv_cons] at ih ⊢
    rw [ih, cyEv_map_mul hn hζ]; ring

end Ev

/-! ## Coefficient lists -/

/-- `Σ pᵢ ζⁱ` (Horner). -/
noncomputable def cyPev {K : Type*} [Field K] (ζ : K) : List ℤ → K
  | [] => 0
  | a :: p => a + ζ * cyPev ζ p

/-- Coefficientwise sum. -/
def cyPadd : List ℤ → List ℤ → List ℤ
  | [], q => q
  | a :: p, [] => a :: p
  | a :: p, b :: q => (a + b) :: cyPadd p q

/-- Product of coefficient lists. -/
def cyPmul : List ℤ → List ℤ → List ℤ
  | [], _ => []
  | a :: p, q => cyPadd (q.map (a * ·)) (0 :: cyPmul p q)

/-- Drop trailing zeros. -/
def cyTrim (p : List ℤ) : List ℤ := (p.reverse.dropWhile (· == 0)).reverse

/-- Add `c` at index `i`. -/
def cyAddAt : List ℤ → ℕ → ℤ → List ℤ
  | [], _, _ => []
  | a :: p, 0, c => (a + c) :: p
  | a :: p, i + 1, c => a :: cyAddAt p i c

/-- The coefficient list (length `n`) of a monomial list, exponents mod `n`. -/
def cyDense (n : ℕ) (l : List (ℤ × ℤ)) : List ℤ :=
  l.foldl (fun acc p ↦ cyAddAt acc (p.2 % (n : ℤ)).toNat p.1) (List.replicate n 0)

/-- Long division of a high-first list by a monic high-first `fh`: the quotient, accumulated. -/
def cyDivAux (fh : List ℤ) : ℕ → List ℤ → List ℤ → List ℤ
  | 0, _, acc => acc
  | fuel + 1, ph, acc =>
    if ph.length < fh.length then acc else
    match ph with
    | [] => acc
    | c :: t =>
      cyDivAux fh fuel (t.zipWith (fun a b ↦ a - c * b) (fh.drop 1) ++ t.drop (fh.length - 1))
        (c :: acc)

/-- The quotient of `p` by a monic `f` (low-first lists; not proved correct, only used as a
certificate). -/
def cyDiv (f p : List ℤ) : List ℤ := cyDivAux (cyTrim f).reverse p.length (cyTrim p).reverse []

/-- `p = f·(p / f)` up to trailing zeros. -/
def cyCheck (f p : List ℤ) : Bool := cyTrim p == cyTrim (cyPmul f (cyDiv f p))

section Pev

variable {K : Type*} [Field K] (ζ : K)

@[simp] lemma cyPev_nil : cyPev ζ [] = 0 := rfl

@[simp] lemma cyPev_cons (a : ℤ) (p : List ℤ) : cyPev ζ (a :: p) = a + ζ * cyPev ζ p := rfl

lemma cyPev_padd (p q : List ℤ) : cyPev ζ (cyPadd p q) = cyPev ζ p + cyPev ζ q := by
  induction p generalizing q with
  | nil => simp [cyPadd]
  | cons a p ih =>
    cases q with
    | nil => simp [cyPadd]
    | cons b q => simp only [cyPadd, cyPev_cons, ih]; push_cast; ring

lemma cyPev_map_mul (a : ℤ) (q : List ℤ) : cyPev ζ (q.map (a * ·)) = a * cyPev ζ q := by
  induction q with
  | nil => simp
  | cons b q ih => simp only [List.map_cons, cyPev_cons, ih]; push_cast; ring

lemma cyPev_pmul (p q : List ℤ) : cyPev ζ (cyPmul p q) = cyPev ζ p * cyPev ζ q := by
  induction p with
  | nil => simp [cyPmul]
  | cons a p ih => simp only [cyPmul, cyPev_padd, cyPev_map_mul, cyPev_cons, ih]; push_cast; ring

lemma cyPev_replicate_zero (n : ℕ) : cyPev ζ (List.replicate n 0) = 0 := by
  induction n with
  | zero => rfl
  | succ n ih => simp [List.replicate_succ, ih]

lemma cyPev_append_zeros (p : List ℤ) (k : ℕ) :
    cyPev ζ (p ++ List.replicate k 0) = cyPev ζ p := by
  induction p with
  | nil => simp [cyPev_replicate_zero]
  | cons a p ih => simp [ih]

lemma cyPev_trim (p : List ℤ) : cyPev ζ (cyTrim p) = cyPev ζ p := by
  have h : ∀ r : List ℤ, ∃ k, r.reverse = (r.dropWhile (· == 0)).reverse ++ List.replicate k 0 := by
    intro r
    induction r with
    | nil => exact ⟨0, by simp⟩
    | cons a r ih =>
      by_cases ha : a = 0
      · obtain ⟨k, hk⟩ := ih
        refine ⟨k + 1, ?_⟩
        simp [ha, hk, List.replicate_succ']
      · exact ⟨0, by simp [ha]⟩
  obtain ⟨k, hk⟩ := h p.reverse
  rw [List.reverse_reverse] at hk
  conv_rhs => rw [hk]
  rw [cyPev_append_zeros, cyTrim]

lemma cyPev_addAt (p : List ℤ) (i : ℕ) (hi : i < p.length) (c : ℤ) :
    cyPev ζ (cyAddAt p i c) = cyPev ζ p + c * ζ ^ i := by
  induction p generalizing i with
  | nil => simp at hi
  | cons a p ih =>
    cases i with
    | zero => simp [cyAddAt]; ring
    | succ i =>
      simp only [cyAddAt, cyPev_cons, List.length_cons] at hi ⊢
      rw [ih i (by omega)]; ring

lemma length_cyAddAt (p : List ℤ) (i : ℕ) (c : ℤ) : (cyAddAt p i c).length = p.length := by
  induction p generalizing i with
  | nil => rfl
  | cons a p ih => cases i <;> simp [cyAddAt, ih]

lemma cyPev_dense {n : ℕ} (hn : 0 < n) (hζ : ζ ^ n = 1) (l : List (ℤ × ℤ)) :
    cyPev ζ (cyDense n l) = cyEv ζ l := by
  have key : ∀ (acc : List ℤ), acc.length = n →
      cyPev ζ (l.foldl (fun acc p ↦ cyAddAt acc (p.2 % (n : ℤ)).toNat p.1) acc) =
        cyPev ζ acc + cyEv ζ l := by
    induction l with
    | nil => intro acc _; simp
    | cons p l ih =>
      intro acc hacc
      have hn' : (0 : ℤ) < n := by exact_mod_cast hn
      have h0 : 0 ≤ p.2 % (n : ℤ) := Int.emod_nonneg _ hn'.ne'
      have hlt : (p.2 % (n : ℤ)).toNat < acc.length := by
        rw [hacc]; have := Int.emod_lt_of_pos p.2 hn'; omega
      rw [List.foldl_cons, ih _ (by rw [length_cyAddAt, hacc]), cyPev_addAt _ _ _ hlt,
        cyEv_cons]
      have : ζ ^ (p.2 % (n : ℤ)).toNat = ζ ^ p.2 := by
        rw [← zpow_natCast, Int.toNat_of_nonneg h0, zpow_emod_of_pow_eq_one hn hζ]
      rw [this]; ring
  rw [cyDense, key _ (List.length_replicate ..), cyPev_replicate_zero, zero_add]

/-- **Soundness of the check**: `f(ζ) = 0` and `cyCheck f p` give `p(ζ) = 0`. -/
theorem cyPev_eq_zero_of_check {f p : List ℤ} (hf : cyPev ζ f = 0) (h : cyCheck f p = true) :
    cyPev ζ p = 0 := by
  rw [cyCheck, beq_iff_eq] at h
  rw [← cyPev_trim, h, cyPev_trim, cyPev_pmul, hf, zero_mul]

/-- The check for a monomial list. -/
theorem cyEv_eq_zero_of_check {f : List ℤ} {n : ℕ} (hn : 0 < n) (hζ : ζ ^ n = 1)
    (hf : cyPev ζ f = 0) {l : List (ℤ × ℤ)} (h : cyCheck f (cyDense n l) = true) :
    cyEv ζ l = 0 := by
  rw [← cyPev_dense ζ hn hζ]; exact cyPev_eq_zero_of_check ζ hf h

end Pev

/-! ## The 140th roots of unity -/

/-- `ζ₁₄₀ = e^{2πi/140}`. -/
noncomputable def zeta140 : ℂ := cexp (2 * π * I / 140)

/-- `Φ₁₄₀` (low-first coefficients; `Φ₁₄₀(x) = Φ₃₅(−x²)`). -/
def cyPhi140 : List ℤ :=
  [1, 0, 1, 0, 0, 0, 0, 0, 0, 0, -1, 0, -1, 0, -1, 0, -1, 0, 0, 0, 1, 0, 1, 0, 1, 0, 1, 0, 1,
    0, 0, 0, -1, 0, -1, 0, -1, 0, -1, 0, 0, 0, 0, 0, 0, 0, 1, 0, 1]

lemma zeta140_pow (n : ℕ) : zeta140 ^ n = cexp (π * I * n / 70) := by
  rw [zeta140, ← Complex.exp_nat_mul]; congr 1; ring

lemma zeta140_pow_140 : zeta140 ^ 140 = 1 := by
  rw [zeta140_pow, show π * I * ((140 : ℕ) : ℂ) / 70 = 2 * π * I by push_cast; ring,
    Complex.exp_two_pi_mul_I]

lemma zeta140_ne_zero : zeta140 ≠ 0 := Complex.exp_ne_zero _

lemma zeta140_zpow (e : ℤ) : zeta140 ^ e = cexp (π * I * e / 70) := by
  rw [zeta140, ← Complex.exp_int_mul]; congr 1; ring

lemma one_add_cexp_ne_zero {x : ℝ} (h1 : -(π / 2) < x) (h2 : x < π / 2) :
    1 + cexp (x * I) ≠ 0 := by
  intro h
  have := congrArg Complex.re h
  rw [add_re, one_re, Complex.exp_ofReal_mul_I_re, zero_re] at this
  have := Real.cos_pos_of_mem_Ioo ⟨h1, h2⟩
  linarith

set_option maxRecDepth 10000 in
lemma cyPhi140_mul_check :
    cyTrim (cyPmul (cyPmul cyPhi140 (cyDense 140 [(1, 0), (1, 10)]))
      (cyDense 140 [(1, 0), (1, 14)])) =
      cyTrim (cyPmul (cyDense 140 [(1, 0), (1, 70)]) (cyDense 140 [(1, 0), (1, 2)])) := by
  decide +kernel

/-- `Φ₁₄₀(ζ₁₄₀) = 0`. -/
theorem cyPev_phi140 : cyPev zeta140 cyPhi140 = 0 := by
  have h := congrArg (cyPev zeta140) cyPhi140_mul_check
  simp only [cyPev_trim, cyPev_pmul, cyPev_dense zeta140 (by norm_num) zeta140_pow_140,
    cyEv_cons, cyEv_nil] at h
  have h70 : zeta140 ^ (70 : ℤ) = -1 := by
    rw [zeta140_zpow, show π * I * ((70 : ℤ) : ℂ) / 70 = π * I by push_cast; ring,
      Complex.exp_pi_mul_I]
  rw [h70] at h
  have h10 : (1 : ℂ) + zeta140 ^ (10 : ℤ) ≠ 0 := by
    rw [zeta140_zpow, show π * I * ((10 : ℤ) : ℂ) / 70 = ((π / 7 : ℝ) : ℂ) * I by push_cast; ring]
    exact one_add_cexp_ne_zero (by linarith [Real.pi_pos]) (by linarith [Real.pi_pos])
  have h14 : (1 : ℂ) + zeta140 ^ (14 : ℤ) ≠ 0 := by
    rw [zeta140_zpow, show π * I * ((14 : ℤ) : ℂ) / 70 = ((π / 5 : ℝ) : ℂ) * I by push_cast; ring]
    exact one_add_cexp_ne_zero (by linarith [Real.pi_pos]) (by linarith [Real.pi_pos])
  simp only [Int.cast_one, one_mul, zpow_zero, add_zero] at h h10 h14
  have h' : cyPev zeta140 cyPhi140 * ((1 + zeta140 ^ (10 : ℤ)) * (1 + zeta140 ^ (14 : ℤ))) = 0 := by
    rw [← mul_assoc, h]; ring
  exact (mul_eq_zero.1 h').resolve_right (mul_ne_zero h10 h14)

lemma cyEv_mul140 (l₁ l₂ : List (ℤ × ℤ)) :
    cyEv zeta140 (cyMul 140 l₁ l₂) = cyEv zeta140 l₁ * cyEv zeta140 l₂ :=
  cyEv_mul (n := 140) (by norm_num) zeta140_pow_140 l₁ l₂

/-- `2cos(πn/70) = ζ₁₄₀ⁿ + ζ₁₄₀⁻ⁿ`, as the monomial list `[(1, n mod 140), (1, −n mod 140)]`. -/
def cyCos140 (n : ℤ) : List (ℤ × ℤ) := [(1, n % 140), (1, (-n) % 140)]

lemma cyEv_cos140 (n : ℤ) : cyEv zeta140 (cyCos140 n) = 2 * Real.cos (π * n / 70) := by
  have h := zpow_emod_of_pow_eq_one (n := 140) (by norm_num) zeta140_pow_140
  simp only [cyCos140, cyEv_cons, cyEv_nil, Int.cast_one, one_mul, add_zero]
  rw [show ((140 : ℕ) : ℤ) = 140 by rfl] at h
  rw [h, h, zeta140_zpow, zeta140_zpow, Complex.ofReal_cos, Complex.cos]
  push_cast
  rw [show π * I * n / 70 = (π * n / 70) * I by ring,
    show π * I * -(n : ℂ) / 70 = -(π * n / 70) * I by ring]
  ring

/-- `√5 = ζ²⁸ − ζ⁵⁶ − ζ⁸⁴ + ζ¹¹²` (`ζ = ζ₁₄₀`, so `ζ²⁸ = e^{2πi/5}`). -/
def cySqrt5 : List (ℤ × ℤ) := [(1, 28), (-1, 56), (-1, 84), (1, 112)]

lemma cyEv_sqrt5 : cyEv zeta140 cySqrt5 = Real.sqrt 5 := by
  have e1 : cyEv zeta140 cySqrt5 = cyEv zeta140 (cyCos140 28) - cyEv zeta140 (cyCos140 56) := by
    simp only [cySqrt5, cyCos140, cyEv_cons, cyEv_nil]
    norm_num
    ring
  rw [e1, cyEv_cos140, cyEv_cos140]
  have c1 : Real.cos (π * ((28 : ℤ) : ℝ) / 70) = 2 * Real.cos (π / 5) ^ 2 - 1 := by
    rw [← Real.cos_two_mul]; congr 1; push_cast; ring
  have c2 : Real.cos (π * ((56 : ℤ) : ℝ) / 70) = -Real.cos (π / 5) := by
    rw [show π * ((56 : ℤ) : ℝ) / 70 = π - π / 5 by push_cast; ring, Real.cos_pi_sub]
  rw [c1, c2, Real.cos_pi_div_five]
  have h5 : Real.sqrt 5 ^ 2 = 5 := Real.sq_sqrt (by norm_num)
  push_cast
  linear_combination (1 / 4 : ℂ) * (by exact_mod_cast h5 : ((Real.sqrt 5 : ℂ)) ^ 2 = 5)

end QSeries.Modular
