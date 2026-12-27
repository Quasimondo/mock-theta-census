module

public import Mathlib.NumberTheory.BernoulliPolynomials
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
public import Mathlib.Analysis.Complex.CauchyIntegral
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.Tactic

/-!
# v283 Lemma P396 (2): the Taylor coefficients of the Mordell kernels

`K₀(v) = 2cosh(9v/10)/(2cosh v − 1)`, `K₁(v) = 2cosh(3v/10)/(2cosh v − 1)` (`n77_v2_K`),
`χ₀ = χ_A`, `χ₁ = χ_B` mod 60 (`n77_v2_chi`), `S_{j,k} = Σ_{a=1}^{59} χ_j(a)B_k(a/60)`
(`n77_v2_S`), `b_{j,m} = −30^m/(m!(2m + 1))·S_{j,2m+1}` (`n77_v2_b`).

* `n77_v2_K_mul`: `K_j(v)(1 − e^{−6v}) = Σ_a χ_j(a)e^{−av/10}`;
* `n77_v2_iteratedDeriv_K`: `K_j^{(r)}(0) = −(−6)^r/(r + 1)·S_{j,r+1}`, by Leibniz' rule applied to
  the previous identity and the recursion `Σ_{k≤n} C(n+1, k)B_k(x) = (n + 1)xⁿ` of the Bernoulli
  polynomials (no generating functions);
* `n77_v2_p396_two`: **Lemma P396 (2)**.
-/

@[expose] public section

open Complex Filter Topology Finset
open scoped Nat

noncomputable section

namespace MockTheta.N77

/-! ### Definitions -/

/-- `χ_A` (`j = 0`: `+1` at `1, 11, 19, 29`, `−1` at `31, 41, 49, 59`) and `χ_B` (`j = 1`: `+1`
at `7, 13, 17, 23`, `−1` at `37, 43, 47, 53`), for `0 ≤ a < 60`. -/
def n77_v2_chi (j : Fin 2) (a : ℕ) : ℤ :=
  if j = 0 then
    if a = 1 ∨ a = 11 ∨ a = 19 ∨ a = 29 then 1
    else if a = 31 ∨ a = 41 ∨ a = 49 ∨ a = 59 then -1 else 0
  else
    if a = 7 ∨ a = 13 ∨ a = 17 ∨ a = 23 then 1
    else if a = 37 ∨ a = 43 ∨ a = 47 ∨ a = 53 then -1 else 0

/-- `c₀ = 9/10`, `c₁ = 3/10`. -/
def n77_v2_c (j : Fin 2) : ℂ := if j = 0 then 9 / 10 else 3 / 10

/-- The Mordell kernel `K_j(v) = 2cosh(c_jv)/(2cosh v − 1)`. -/
def n77_v2_K (j : Fin 2) (v : ℂ) : ℂ := 2 * cosh (n77_v2_c j * v) / (2 * cosh v - 1)

/-- `S_{j,k} = Σ_{a<60} χ_j(a)B_k(a/60)`. -/
def n77_v2_S (j : Fin 2) (k : ℕ) : ℚ :=
  ∑ a ∈ range 60, (n77_v2_chi j a : ℚ) * (Polynomial.bernoulli k).eval ((a : ℚ) / 60)

/-- `b_{j,m} = −30^m/(m!(2m + 1))·Σ_{a=1}^{59} χ_j(a)B_{2m+1}(a/60)`. -/
def n77_v2_b (j : Fin 2) (m : ℕ) : ℚ := -(30 ^ m / (m ! * (2 * m + 1))) * n77_v2_S j (2 * m + 1)

/-- The candidate Taylor coefficients `−(−6)^r/(r + 1)·S_{j,r+1}`. -/
def n77_v2_cq (j : Fin 2) (r : ℕ) : ℚ := -((-6 : ℚ) ^ r / (r + 1)) * n77_v2_S j (r + 1)

/-! ### Sums over the characters -/

lemma n77_v2_chi_sum {R : Type*} [CommRing R] (j : Fin 2) (f : ℕ → R) :
    ∑ a ∈ range 60, (n77_v2_chi j a : R) * f a =
      if j = 0 then f 1 + f 11 + f 19 + f 29 - f 31 - f 41 - f 49 - f 59
      else f 7 + f 13 + f 17 + f 23 - f 37 - f 43 - f 47 - f 53 := by
  fin_cases j <;> simp [Finset.sum_range_succ, n77_v2_chi] <;> ring

lemma n77_v2_S_zero (j : Fin 2) : n77_v2_S j 0 = 0 := by
  unfold n77_v2_S; rw [n77_v2_chi_sum]; fin_cases j <;> simp

lemma n77_v2_sum_choose_S (j : Fin 2) (n : ℕ) :
    ∑ k ∈ range (n + 1), ((n + 1).choose k : ℚ) * n77_v2_S j k =
      (n + 1) * ∑ a ∈ range 60, (n77_v2_chi j a : ℚ) * ((a : ℚ) / 60) ^ n := by
  unfold n77_v2_S
  simp_rw [Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  have h := congrArg (Polynomial.eval ((a : ℚ) / 60)) (Polynomial.sum_bernoulli n)
  simp only [Polynomial.eval_finsetSum, Polynomial.eval_smul, smul_eq_mul,
    Polynomial.eval_monomial] at h
  calc ∑ k ∈ range (n + 1), ((n + 1).choose k : ℚ) * ((n77_v2_chi j a : ℚ) *
        (Polynomial.bernoulli k).eval ((a : ℚ) / 60))
      = (n77_v2_chi j a : ℚ) * ∑ k ∈ range (n + 1), ((n + 1).choose k : ℚ) *
          (Polynomial.bernoulli k).eval ((a : ℚ) / 60) := by
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun k _ ↦ ?_; ring
    _ = _ := by rw [h]; ring

/-- The recursion satisfied by the candidate coefficients. -/
lemma n77_v2_rec_q (j : Fin 2) (n : ℕ) :
    ∑ i ∈ range (n + 1), ((n + 1).choose i : ℚ) * n77_v2_cq j i * (-(-6 : ℚ) ^ (n + 1 - i)) =
      ∑ a ∈ range 60, (n77_v2_chi j a : ℚ) * (-(a : ℚ) / 10) ^ (n + 1) := by
  have step : ∀ i ∈ range (n + 1),
      ((n + 1).choose i : ℚ) * n77_v2_cq j i * (-(-6 : ℚ) ^ (n + 1 - i)) =
        (-6 : ℚ) ^ (n + 1) / (n + 2) * (((n + 2).choose (i + 1) : ℚ) * n77_v2_S j (i + 1)) := by
    intro i hi
    have hi' : i ≤ n + 1 := by simp at hi; omega
    have hc : ((n + 1 + 1 : ℕ) : ℚ) * ((n + 1).choose i) = ((n + 2).choose (i + 1)) * (i + 1) := by
      exact_mod_cast Nat.add_one_mul_choose_eq (n + 1) i
    have hp : (-6 : ℚ) ^ (n + 1) = (-6) ^ i * (-6) ^ (n + 1 - i) := by
      rw [← pow_add]; congr 1; omega
    unfold n77_v2_cq
    rw [hp]
    push_cast at hc
    have h1 : (i : ℚ) + 1 ≠ 0 := by positivity
    have h2 : (n : ℚ) + 2 ≠ 0 := by positivity
    rw [show ((n + 2).choose (i + 1) : ℚ) = (n + 2) * (n + 1).choose i / (i + 1) by
      rw [eq_div_iff h1]; linear_combination -hc]
    field_simp
  rw [Finset.sum_congr rfl step, ← Finset.mul_sum]
  have h3 := Finset.sum_range_succ' (fun k ↦ ((n + 2).choose k : ℚ) * n77_v2_S j k) (n + 1)
  simp only [n77_v2_S_zero, mul_zero, add_zero] at h3
  rw [← h3, show n + 1 + 1 = (n + 1) + 1 by rfl, n77_v2_sum_choose_S, Finset.mul_sum,
    Finset.mul_sum]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  have h2 : (n : ℚ) + 2 ≠ 0 := by positivity
  push_cast
  field_simp
  rw [show -((a : ℚ) / 10) = (-6) * ((a : ℚ) / 60) by ring, mul_pow]
  ring

/-! ### The kernel identity -/

lemma n77_v2_K_mul (j : Fin 2) {v : ℂ} (hv : 2 * cosh v - 1 ≠ 0) :
    n77_v2_K j v * (1 - cexp (-6 * v)) =
      ∑ a ∈ range 60, (n77_v2_chi j a : ℂ) * cexp (-(a : ℂ) / 10 * v) := by
  rw [n77_v2_chi_sum]
  set w := cexp (v / 10) with hw_def
  have hw : w ≠ 0 := exp_ne_zero _
  have e : ∀ (k : ℕ) (z : ℂ), z = (k : ℂ) * (v / 10) → cexp z = w ^ k := by
    intro k z hz; rw [hz, exp_nat_mul]
  have en : ∀ (k : ℕ) (z : ℂ), z = -((k : ℂ) * (v / 10)) → cexp z = (w ^ k)⁻¹ := by
    intro k z hz; rw [hz, exp_neg, exp_nat_mul]
  have hc1 : 2 * cosh v = w ^ 10 + (w ^ 10)⁻¹ := by
    rw [two_cosh, e 10 v (by push_cast; ring), en 10 (-v) (by push_cast; ring)]
  rw [hc1] at hv
  unfold n77_v2_K n77_v2_c
  rw [hc1, div_mul_eq_mul_div, div_eq_iff hv, en 60 (-6 * v) (by push_cast; ring)]
  fin_cases j
  · simp only [Fin.zero_eta, ite_true, Fin.isValue]
    rw [two_cosh, e 9 _ (by push_cast; ring), en 9 _ (by push_cast; ring)]
    simp only [Nat.cast_ofNat]
    rw [en 1 _ (by push_cast; ring), en 11 _ (by push_cast; ring), en 19 _ (by push_cast; ring),
      en 29 _ (by push_cast; ring), en 31 _ (by push_cast; ring), en 41 _ (by push_cast; ring),
      en 49 _ (by push_cast; ring), en 59 _ (by push_cast; ring)]
    field_simp
    ring
  · simp only [Fin.mk_one, Fin.isValue, one_ne_zero, ite_false]
    rw [two_cosh, e 3 _ (by push_cast; ring), en 3 _ (by push_cast; ring)]
    simp only [Nat.cast_ofNat]
    rw [en 7 _ (by push_cast; ring), en 13 _ (by push_cast; ring), en 17 _ (by push_cast; ring),
      en 23 _ (by push_cast; ring), en 37 _ (by push_cast; ring), en 43 _ (by push_cast; ring),
      en 47 _ (by push_cast; ring), en 53 _ (by push_cast; ring)]
    field_simp
    ring

/-! ### Derivatives at `0` -/

/-- The set where `2cosh v ≠ 1`. -/
def n77_v2_U : Set ℂ := {v : ℂ | 2 * cosh v - 1 ≠ 0}

lemma n77_v2_U_open : IsOpen n77_v2_U :=
  isOpen_ne_fun (by fun_prop) continuous_const

lemma n77_v2_zero_mem_U : (0 : ℂ) ∈ n77_v2_U := by
  simp [n77_v2_U]; norm_num

lemma n77_v2_K_diffOn (j : Fin 2) : DifferentiableOn ℂ (n77_v2_K j) n77_v2_U :=
  have hc := Complex.differentiable_cosh
  DifferentiableOn.div (by fun_prop) (by fun_prop) fun _ hv ↦ hv

lemma n77_v2_K_contDiffAt (j : Fin 2) {n : WithTop ℕ∞} : ContDiffAt ℂ n (n77_v2_K j) 0 :=
  ((n77_v2_K_diffOn j).contDiffOn n77_v2_U_open).contDiffAt
    (n77_v2_U_open.mem_nhds n77_v2_zero_mem_U)

lemma n77_v2_iteratedDeriv_E (k : ℕ) :
    iteratedDeriv k (fun v : ℂ ↦ 1 - cexp (-6 * v)) 0 = if k = 0 then 0 else -(-6) ^ k := by
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · simp
  · rw [iteratedDeriv_const_sub hk, iteratedDeriv_neg, iteratedDeriv_cexp_const_mul]
    simp [hk.ne']

lemma n77_v2_iteratedDeriv_N (j : Fin 2) (k : ℕ) :
    iteratedDeriv k (fun v : ℂ ↦ ∑ a ∈ range 60, (n77_v2_chi j a : ℂ) * cexp (-(a : ℂ) / 10 * v))
      0 = ∑ a ∈ range 60, (n77_v2_chi j a : ℂ) * (-(a : ℂ) / 10) ^ k := by
  rw [iteratedDeriv_fun_sum fun a _ ↦ by fun_prop]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  rw [iteratedDeriv_const_mul _ (by fun_prop), iteratedDeriv_cexp_const_mul]
  simp

/-- The recursion satisfied by the derivatives of `K_j` at `0`. -/
lemma n77_v2_rec_K (j : Fin 2) (n : ℕ) :
    ∑ i ∈ range (n + 1), ((n + 1).choose i : ℂ) * iteratedDeriv i (n77_v2_K j) 0 *
        (-(-6 : ℂ) ^ (n + 1 - i)) =
      ∑ a ∈ range 60, (n77_v2_chi j a : ℂ) * (-(a : ℂ) / 10) ^ (n + 1) := by
  have hev : (n77_v2_K j * fun v : ℂ ↦ 1 - cexp (-6 * v)) =ᶠ[𝓝 0]
      fun v : ℂ ↦ ∑ a ∈ range 60, (n77_v2_chi j a : ℂ) * cexp (-(a : ℂ) / 10 * v) :=
    Filter.mem_of_superset (n77_v2_U_open.mem_nhds n77_v2_zero_mem_U) fun v hv ↦
      n77_v2_K_mul j hv
  have h := hev.iteratedDeriv_eq (n + 1)
  rw [iteratedDeriv_mul (n77_v2_K_contDiffAt j) (by fun_prop), n77_v2_iteratedDeriv_N,
    Finset.sum_range_succ] at h
  rw [← h, n77_v2_iteratedDeriv_E, Nat.sub_self]
  simp only [ite_true, mul_zero, add_zero]
  refine Finset.sum_congr rfl fun i hi ↦ ?_
  have hi' : i < n + 1 := Finset.mem_range.1 hi
  rw [n77_v2_iteratedDeriv_E, ite_eq_right_of_eq_false _ _ (eq_false (by omega))]

/-- `K_j^{(r)}(0) = −(−6)^r/(r + 1)·Σ_a χ_j(a)B_{r+1}(a/60)`. -/
theorem n77_v2_iteratedDeriv_K (j : Fin 2) (r : ℕ) :
    iteratedDeriv r (n77_v2_K j) 0 = (n77_v2_cq j r : ℂ) := by
  induction r using Nat.strong_induction_on with
  | _ n ih =>
    have hK := n77_v2_rec_K j n
    have hq := congrArg (fun x : ℚ ↦ (x : ℂ)) (n77_v2_rec_q j n)
    simp only [Rat.cast_sum, Rat.cast_mul, Rat.cast_natCast, Rat.cast_neg, Rat.cast_pow,
      Rat.cast_ofNat, Rat.cast_intCast, Rat.cast_div] at hq
    rw [← hq, Finset.sum_range_succ, Finset.sum_range_succ] at hK
    have hs : ∑ i ∈ range n, ((n + 1).choose i : ℂ) * iteratedDeriv i (n77_v2_K j) 0 *
        (-(-6 : ℂ) ^ (n + 1 - i)) = ∑ i ∈ range n, ((n + 1).choose i : ℂ) *
          (n77_v2_cq j i : ℂ) * (-(-6 : ℂ) ^ (n + 1 - i)) :=
      Finset.sum_congr rfl fun i hi ↦ by rw [ih i (Finset.mem_range.1 hi)]
    rw [hs, add_right_inj, Nat.choose_succ_self_right, show n + 1 - n = 1 by omega] at hK
    have hn : ((n + 1 : ℕ) : ℂ) * 6 ≠ 0 := by
      have : ((n + 1) * 6 : ℕ) ≠ 0 := by positivity
      exact_mod_cast this
    apply mul_left_cancel₀ hn
    linear_combination hK

/-- `K_j` is even, so its odd derivatives at `0` vanish. -/
theorem n77_v2_iteratedDeriv_K_odd (j : Fin 2) (m : ℕ) :
    iteratedDeriv (2 * m + 1) (n77_v2_K j) 0 = 0 := by
  have he : (fun v ↦ n77_v2_K j (-v)) = n77_v2_K j := by
    funext v; simp [n77_v2_K, mul_neg, cosh_neg]
  have h := iteratedDeriv_comp_neg (2 * m + 1) (n77_v2_K j) 0
  rw [he, neg_zero, pow_succ, pow_mul] at h
  simp only [even_two, Even.neg_pow, one_pow, one_mul, neg_smul, one_smul] at h
  linear_combination h / 2

/-- **v283 Lemma P396 (2)**: for every `m ≥ 0` and `j ∈ {0, 1}`,
`K_j^{(2m)}(0)/m!·(5/3)^m = 2^m b_{j,m} = −60^m/(m!(2m + 1))·Σ_{a=1}^{59} χ_j(a)B_{2m+1}(a/60)`.

Scope: `K_j` is the complex function `n77_v2_K j` (`χ₀ = χ_A`, `χ₁ = χ_B`, sums over
`0 ≤ a < 60`); the odd derivatives vanish (`n77_v2_iteratedDeriv_K_odd`). The proof replaces the
generating function of the text by Leibniz' rule for `K_j(v)(1 − e^{−6v}) = Σ_a χ_j(a)e^{−av/10}`
and the recursion of the Bernoulli polynomials.
[formalises: v283 Lemma P396 (2)] -/
theorem n77_v2_p396_two (j : Fin 2) (m : ℕ) :
    iteratedDeriv (2 * m) (n77_v2_K j) 0 / m ! * (5 / 3) ^ m = 2 ^ m * (n77_v2_b j m : ℂ) ∧
      2 ^ m * (n77_v2_b j m : ℂ) = -(60 ^ m / (m ! * (2 * m + 1))) *
        ∑ a ∈ range 60, (n77_v2_chi j a : ℂ) *
          (((Polynomial.bernoulli (2 * m + 1)).eval ((a : ℚ) / 60) : ℚ) : ℂ) := by
  have hb : 2 ^ m * (n77_v2_b j m : ℂ) = -(60 ^ m / (m ! * (2 * m + 1))) *
      ∑ a ∈ range 60, (n77_v2_chi j a : ℂ) *
        (((Polynomial.bernoulli (2 * m + 1)).eval ((a : ℚ) / 60) : ℚ) : ℂ) := by
    unfold n77_v2_b n77_v2_S
    push_cast
    rw [show (60 : ℂ) ^ m = 2 ^ m * 30 ^ m by rw [← mul_pow]; norm_num]
    ring
  refine ⟨?_, hb⟩
  rw [n77_v2_iteratedDeriv_K]
  unfold n77_v2_cq n77_v2_b
  push_cast
  have key : (36 : ℂ) ^ m * (5 / 3) ^ m = 2 ^ m * 30 ^ m := by
    rw [← mul_pow, ← mul_pow]; norm_num
  rw [pow_mul, show ((-6 : ℂ) ^ 2) = 36 by norm_num]
  calc -((36 : ℂ) ^ m / (2 * m + 1)) * (n77_v2_S j (2 * m + 1) : ℂ) / m ! * (5 / 3) ^ m
      = -((36 : ℂ) ^ m * (5 / 3) ^ m) * (n77_v2_S j (2 * m + 1) : ℂ) / (m ! * (2 * m + 1)) := by
        field_simp
    _ = _ := by rw [key]; field_simp

end MockTheta.N77
