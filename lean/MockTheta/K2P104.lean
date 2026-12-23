module

public import MockTheta.LemmaP104
import Mathlib.Tactic

/-!
# Lemma P104 (v128), whole: the closed forms of `φ_α`, `ψ_m` and their uniqueness

`LemmaP104.lean` proves that the closed forms
`φ_{2a+1}(x) = x + Σ_{r<a} q^{−(r+1)(a−1−r)}[a + r + 1; 2r + 2]x^{−r}(x)_{r+1}` and
`ψ_m(x) = Σ_{r<m} q^{−r(m−1−r)}[m + r; 2r + 1]x^{−r}(qx)_r` have the stated images under `𝒯₁`,
`𝒯₂` at the points `x = qⁿ`. Here: the images for every `x` at which the targets are defined, and
the second sentence of the lemma, *`φ_α` and `ψ_m` are the only elements of the domains of `𝒯₁`
and `𝒯₂` with the stated images* (Step 3 of v128).

An element of the domain of `𝒯₁` is `c·x + Σ_{j<J} c_j x^{−j}(x)_{j+1}` (`φval c J c_j`), its
image `c·x + Σ_j c_j x^{−j}(1 − x)(xq^{−j})_{2j+1}` (`T1val`); for `𝒯₂` the elements are
`Σ_{j<J} c_j x^{−j}(qx)_j` with images `Σ_j c_j x^{−j}(xq^{1−j})_{2j}` (`T2val`).

The proof of uniqueness is v128's: `x^{−j}(1 − x)(xq^{−j})_{2j+1} = x(y − 2)P_j(y)` with
`y = x + x⁻¹`, `P_j = Π_{r=1}^{j}(y − s_r)`, `s_r = q^r + q^{−r}`, and
`x^{−j}(xq^{1−j})_{2j} = Q_j(z)` with `z = x⁻¹ + qx`, `Q_j = Π_{r=1}^{j}(z − t_r)`,
`t_r = q^r + q^{1−r}`. A Newton sum `Σ d_jP_j` that vanishes at all the (distinct) nodes has
`d = 0` (triangular); for `𝒯₁` the constant `c` is read off at `y = 2` from the polynomial in `y`,
which has infinitely many roots `s_n`.
-/

public section

open Finset
open scoped QTheory LaurentSeries

namespace MockTheta.K2P104

open MockTheta.V128 MockTheta.Theorem31 MockTheta.V105 WithZero

variable {K : Type*} [Field K]

/-! ## Newton sums -/

/-- A Newton sum `Σ_{j<N} d_j Π_{i<j}(y − s_i)` that vanishes at all the nodes `y = s_r` of an
injective sequence has all coefficients zero. -/
lemma k2_newton_uniq {L : Type*} [Field L] (s : ℕ → L) (hs : Function.Injective s) (N : ℕ)
    (d : ℕ → L) (h : ∀ r, ∑ j ∈ range N, d j * ∏ i ∈ range j, (s r - s i) = 0) :
    ∀ j < N, d j = 0 := by
  intro j
  induction j using Nat.strong_induction_on with
  | _ j ih =>
    intro hj
    have hr := h j
    rw [sum_eq_single j (fun j' hj' hne ↦ ?_) (fun hn ↦ absurd (mem_range.mpr hj) hn)] at hr
    · have hp : ∏ i ∈ range j, (s j - s i) ≠ 0 :=
        prod_ne_zero_iff.mpr fun i hi ↦
          sub_ne_zero.mpr fun he ↦ (mem_range.mp hi).ne' (hs he)
      exact (mul_eq_zero.mp hr).resolve_right hp
    · rcases lt_or_gt_of_ne hne with hlt | hgt
      · rw [ih j' hlt (hlt.trans hj), zero_mul]
      · rw [prod_eq_zero (mem_range.mpr hgt) (sub_self _), mul_zero]

/-! ## The Newton bases and the closed forms, over any field

`LemmaP104.lean` keeps the bodies of its definitions private to its module, so the two Newton
bases and the Newton sums are defined again here (same formulas) and the recurrences of
`LemmaP104.lean` (`newton_rec`, `Aφ_rec`, `Bψ_rec`) are applied to them. -/

section Field

variable {F : Type*} [Field F]

/-- `x^{−r}(1 − x)(xq^{−r})_{2r+1} = 𝒯₁[x^{−r}(x)_{r+1}]`. -/
noncomputable def k2_P (q x : F) (r : ℕ) : F :=
  x ^ (-(r : ℤ)) * (1 - x) * (x * q ^ (-(r : ℤ)); q)_(2 * r + 1)

/-- `x^{−r}(xq^{1−r})_{2r} = 𝒯₂[x^{−r}(qx)_r]`. -/
noncomputable def k2_Q (q x : F) (r : ℕ) : F := x ^ (-(r : ℤ)) * (x * q ^ (1 - (r : ℤ)); q)_(2 * r)

lemma k2_zq {q : F} (hq : q ≠ 0) (a b c : ℤ) (h : a + b = c) : q ^ a * q ^ b = q ^ c := by
  rw [← zpow_add₀ hq, h]

lemma k2_P_zero (q x : F) : k2_P q x 0 = (1 - x) ^ 2 := by
  simp [k2_P, qPochhammer]; ring

lemma k2_P_succ {q x : F} (hq : q ≠ 0) (hx : x ≠ 0) (r : ℕ) :
    k2_P q x (r + 1) = (x + x⁻¹ - (q ^ (r + 1) + q ^ (-((r : ℤ) + 1)))) * k2_P q x r := by
  simp only [k2_P]
  rw [show 2 * (r + 1) + 1 = (2 * r + 1) + 1 + 1 by ring, qPochhammer_succ, qPochhammer_succ',
    mul_assoc x (q ^ (-((r + 1 : ℕ) : ℤ))) q,
    show q ^ (-((r + 1 : ℕ) : ℤ)) * q = q ^ (-(r : ℤ)) by
      rw [← zpow_add_one₀ hq]; congr 1; push_cast; ring,
    mul_assoc x (q ^ (-(r : ℤ))) (q ^ (2 * r + 1)),
    show q ^ (-(r : ℤ)) * q ^ (2 * r + 1) = q ^ (r + 1) by
      rw [← zpow_natCast, ← zpow_natCast, ← zpow_add₀ hq]; congr 1; push_cast; ring]
  have e1 : x ^ (-((r + 1 : ℕ) : ℤ)) = x⁻¹ * x ^ (-(r : ℤ)) := by
    rw [← zpow_neg_one, ← zpow_add₀ hx]; congr 1; push_cast; ring
  have e2 : q ^ (-((r + 1 : ℕ) : ℤ)) = q ^ (-((r : ℤ) + 1)) := by push_cast; ring_nf
  rw [e1, e2]
  have huv : q ^ (-((r : ℤ) + 1)) * q ^ (r + 1) = 1 := by
    rw [← zpow_natCast, k2_zq hq _ _ 0 (by push_cast; ring), zpow_zero]
  have hx' : x⁻¹ * x = 1 := inv_mul_cancel₀ hx
  linear_combination (x ^ (-(r : ℤ)) * (1 - x) * (x * q ^ (-(r : ℤ)); q)_(2 * r + 1)) *
    ((-q ^ (-((r : ℤ) + 1)) - q ^ (r + 1) + x) * hx' + x * x⁻¹ * x * huv)

lemma k2_Q_succ {q x : F} (hq : q ≠ 0) (hx : x ≠ 0) (r : ℕ) :
    k2_Q q x (r + 1) = (x⁻¹ + q * x - (q ^ (r + 1) + q ^ (-(r : ℤ)))) * k2_Q q x r := by
  simp only [k2_Q]
  rw [show 2 * (r + 1) = (2 * r + 1) + 1 by ring, qPochhammer_succ, qPochhammer_succ',
    mul_assoc x (q ^ (1 - ((r + 1 : ℕ) : ℤ))) q,
    show q ^ (1 - ((r + 1 : ℕ) : ℤ)) * q = q ^ (1 - (r : ℤ)) by
      rw [← zpow_add_one₀ hq]; congr 1; push_cast; ring,
    mul_assoc x (q ^ (1 - (r : ℤ))) (q ^ (2 * r)),
    show q ^ (1 - (r : ℤ)) * q ^ (2 * r) = q ^ (r + 1) by
      rw [← zpow_natCast, ← zpow_natCast, ← zpow_add₀ hq]; congr 1; push_cast; ring]
  have e1 : x ^ (-((r + 1 : ℕ) : ℤ)) = x⁻¹ * x ^ (-(r : ℤ)) := by
    rw [← zpow_neg_one, ← zpow_add₀ hx]; congr 1; push_cast; ring
  have e2 : q ^ (1 - ((r + 1 : ℕ) : ℤ)) = q ^ (-(r : ℤ)) := by congr 1; push_cast; ring
  rw [e1, e2]
  have hq' : q ^ (-(r : ℤ)) * q ^ (r + 1) = q := by
    rw [← zpow_natCast, k2_zq hq _ _ 1 (by push_cast; ring), zpow_one]
  have hx' : x⁻¹ * x = 1 := inv_mul_cancel₀ hx
  linear_combination (x ^ (-(r : ℤ)) * (x * q ^ (1 - (r : ℤ)); q)_(2 * r)) *
    ((-q ^ (-(r : ℤ)) - q ^ (r + 1) + q * x) * hx' + x * x⁻¹ * x * hq')

/-- `Σ_r A_{i−1,r}·x^{−r}(1 − x)(xq^{−r})_{2r+1}`. -/
noncomputable def k2_Sφ (q x : F) (i : ℕ) : F := ∑ r ∈ range (i + 1), Aφ q i r * k2_P q x r

/-- `Σ_r B_{m,r}·x^{−r}(xq^{1−r})_{2r}`. -/
noncomputable def k2_Sψ (q x : F) (m : ℕ) : F := ∑ r ∈ range (m + 1), Bψ q m r * k2_Q q x r

lemma k2_Sφ_eq {q x : F} (hq : q ≠ 0) (hx : x ≠ 0) (i : ℕ) :
    (1 + x) * x ^ i * (x + k2_Sφ q x i) = x * (1 + x ^ (2 * i + 1)) := by
  suffices h : ∀ i, (1 + x) * x ^ i * (x + k2_Sφ q x i) = x * (1 + x ^ (2 * i + 1)) ∧
      (1 + x) * x ^ (i + 1) * (x + k2_Sφ q x (i + 1)) = x * (1 + x ^ (2 * (i + 1) + 1)) from
    (h i).1
  intro i
  induction i with
  | zero =>
    constructor
    · simp [k2_Sφ, Aφ_eq_zero q (le_refl 0)]; ring
    · simp [k2_Sφ, Aφ_one_zero, Aφ_eq_zero q (le_refl 1), k2_P_zero, sum_range_succ]; ring
  | succ i ih =>
    refine ⟨ih.2, ?_⟩
    have hrec := newton_rec (Aφ q) (k2_P q x) (fun r ↦ q ^ (r + 1) + q ^ (-((r : ℤ) + 1)))
      (x + x⁻¹) 1 1 (k2_P_succ hq hx) (Aφ_rec0 hq) (Aφ_rec hq)
      (fun m r h ↦ Aφ_eq_zero q h.le) i
    have hz : x ^ (i + 2) * x⁻¹ = x ^ (i + 1) := by
      rw [pow_succ, mul_assoc, mul_inv_cancel₀ hx, mul_one]
    change (1 + x) * x ^ (i + 2) * (x + ∑ r ∈ range (i + 3), Aφ q (i + 2) r * k2_P q x r) = _
    rw [hrec, show ∑ r ∈ range (i + 2), Aφ q (i + 1) r * k2_P q x r = k2_Sφ q x (i + 1) from rfl,
      show ∑ r ∈ range (i + 1), Aφ q i r * k2_P q x r = k2_Sφ q x i from rfl, k2_P_zero]
    linear_combination (x ^ 2 + 1) * ih.2 - x ^ 2 * ih.1 + (1 + x) * k2_Sφ q x (i + 1) * hz

lemma k2_Sψ_eq {q x : F} (hq : q ≠ 0) (hx : x ≠ 0) (m : ℕ) :
    x ^ m * (1 - q * x ^ 2) * k2_Sψ q x m = x * (1 - q ^ m * x ^ (2 * m)) := by
  suffices h : ∀ m, x ^ m * (1 - q * x ^ 2) * k2_Sψ q x m = x * (1 - q ^ m * x ^ (2 * m)) ∧
      x ^ (m + 1) * (1 - q * x ^ 2) * k2_Sψ q x (m + 1) =
        x * (1 - q ^ (m + 1) * x ^ (2 * (m + 1))) from (h m).1
  intro m
  induction m with
  | zero =>
    constructor
    · simp [k2_Sψ, Bψ_zero]
    · simp [k2_Sψ, Bψ_zero, Bψ_eq_zero q (le_refl 1), k2_Q, sum_range_succ]
  | succ m ih =>
    refine ⟨ih.2, ?_⟩
    have hrec := newton_rec (Bψ q) (k2_Q q x) (fun r ↦ q ^ (r + 1) + q ^ (-(r : ℤ)))
      (x⁻¹ + q * x) q 0 (k2_Q_succ hq hx) (Bψ_rec0 q) (Bψ_rec hq)
      (fun m r h ↦ Bψ_eq_zero q h.le) m
    have hz : x ^ (m + 2) * x⁻¹ = x ^ (m + 1) := by
      rw [pow_succ, mul_assoc, mul_inv_cancel₀ hx, mul_one]
    change x ^ (m + 2) * (1 - q * x ^ 2) * ∑ r ∈ range (m + 3), Bψ q (m + 2) r * k2_Q q x r = _
    rw [hrec, show ∑ r ∈ range (m + 2), Bψ q (m + 1) r * k2_Q q x r = k2_Sψ q x (m + 1) from rfl,
      show ∑ r ∈ range (m + 1), Bψ q m r * k2_Q q x r = k2_Sψ q x m from rfl]
    linear_combination (1 + q * x ^ 2) * ih.2 - q * x ^ 2 * ih.1 +
      (1 - q * x ^ 2) * k2_Sψ q x (m + 1) * hz

end Field

/-- Extending a finite coefficient family by zero. -/
noncomputable def k2_ext (J : ℕ) (c : ℕ → K⸨X⸩) (j : ℕ) : K⸨X⸩ := if j < J then c j else 0

lemma k2_sum_ext {J N : ℕ} (hJ : J ≤ N) (c f : ℕ → K⸨X⸩) :
    ∑ j ∈ range J, c j * f j = ∑ j ∈ range N, k2_ext J c j * f j := by
  rw [← sum_range_add_sum_Ico _ hJ, sum_eq_zero (s := Ico J N) fun j hj ↦ by
    rw [k2_ext, ite_eq_right (by simp at hj; omega), zero_mul], add_zero]
  exact sum_congr rfl fun j hj ↦ by rw [k2_ext, ite_eq_left (mem_range.mp hj)]

/-! ## Valuations of the nodes -/

lemma k2_v_node (a b : ℕ) (h : 0 < a + b) :
    Valued.v ((pp : K⸨X⸩) ^ a + pp ^ (-(b : ℤ))) = exp (b : ℤ) := by
  have h2 : Valued.v ((pp : K⸨X⸩) ^ (-(b : ℤ))) = exp (b : ℤ) := by
    rw [map_zpow₀, v_pp, ← exp_zsmul]; congr 1; simp
  rw [Valuation.map_add_eq_of_lt_right, h2]
  rw [v_pp_pow, h2, exp_lt_exp]
  omega

/-! ## `𝒯₁`: the images in the variable `y = x + x⁻¹` -/

/-- The nodes `s_{r+1} = q^{r+1} + q^{−(r+1)}` of `𝒯₁`. -/
noncomputable def k2_s (r : ℕ) : K⸨X⸩ := pp ^ (r + 1) + pp ^ (-((r : ℤ) + 1))

lemma k2_v_s (r : ℕ) : Valued.v (k2_s (K := K) r) = exp ((r : ℤ) + 1) := by
  rw [k2_s, show (-((r : ℤ) + 1)) = -((r + 1 : ℕ) : ℤ) by push_cast; ring,
    k2_v_node _ _ (by omega)]
  push_cast; rfl

lemma k2_s_inj : Function.Injective (k2_s (K := K)) := fun i i' he ↦ by
  have := congrArg Valued.v he
  rw [k2_v_s, k2_v_s, exp_inj] at this
  omega

lemma k2_s_ne_two (r : ℕ) : k2_s (K := K) r ≠ 2 := fun h ↦ by
  have h1 := k2_v_s (K := K) r
  rw [h] at h1
  have h2 : Valued.v (2 : K⸨X⸩) ≤ 1 := by
    rw [show (2 : K⸨X⸩) = 1 + 1 by norm_num]
    exact (Valuation.map_add _ _ _).trans (by simp)
  rw [h1, ← exp_zero, exp_le_exp] at h2
  omega

/-- `x^{−j}(1 − x)(xq^{−j})_{2j+1} = x(y − 2)P_j(y)`, `y = x + x⁻¹` (Step 1 of v128). -/
lemma k2_Pφ_eq {x : K⸨X⸩} (hx : x ≠ 0) (j : ℕ) :
    k2_P pp x j = x * ((x + x⁻¹) - 2) * ∏ i ∈ range j, ((x + x⁻¹) - k2_s i) := by
  induction j with
  | zero => rw [k2_P_zero, prod_range_zero]; field_simp; ring
  | succ j ih => rw [k2_P_succ pp_ne_zero hx, ih, prod_range_succ, k2_s]; ring

/-- The polynomial `G(Y) = c + (Y − 2)Σ_{j<N} d_j P_j(Y)`. -/
noncomputable def k2_G (c : K⸨X⸩) (N : ℕ) (d : ℕ → K⸨X⸩) : Polynomial K⸨X⸩ :=
  Polynomial.C c + (Polynomial.X - Polynomial.C 2) * ∑ j ∈ range N,
    Polynomial.C (d j) * ∏ i ∈ range j, (Polynomial.X - Polynomial.C (k2_s i))

lemma k2_G_eval (c : K⸨X⸩) (N : ℕ) (d : ℕ → K⸨X⸩) (y : K⸨X⸩) :
    (k2_G c N d).eval y = c + (y - 2) * ∑ j ∈ range N, d j * ∏ i ∈ range j, (y - k2_s i) := by
  simp [k2_G, Polynomial.eval_finsetSum, Polynomial.eval_prod]

lemma k2_T1_G {x : K⸨X⸩} (hx : x ≠ 0) (c : K⸨X⸩) (N : ℕ) (d : ℕ → K⸨X⸩) :
    c * x + ∑ j ∈ range N, d j * k2_P pp x j = x * (k2_G c N d).eval (x + x⁻¹) := by
  rw [k2_G_eval, mul_add, mul_sum, mul_sum]
  congr 1
  · ring
  · refine sum_congr rfl fun j _ ↦ ?_
    rw [k2_Pφ_eq hx]; ring

/-- Injectivity of `𝒯₁` on the points `x = q^{n}`, `n ≥ 1`. -/
lemma k2_T1_inj (c : K⸨X⸩) (N : ℕ) (d : ℕ → K⸨X⸩)
    (h : ∀ n : ℕ, c * pp ^ (n + 1) + ∑ j ∈ range N, d j * k2_P pp (pp ^ (n + 1)) j = 0) :
    c = 0 ∧ ∀ j < N, d j = 0 := by
  have hx (n : ℕ) : (pp : K⸨X⸩) ^ (n + 1) ≠ 0 := pow_ne_zero _ pp_ne_zero
  have hy (n : ℕ) : (pp : K⸨X⸩) ^ (n + 1) + (pp ^ (n + 1))⁻¹ = k2_s n := by
    rw [k2_s, ← zpow_natCast, ← zpow_neg]; push_cast; rfl
  have hroot (n : ℕ) : (k2_G c N d).eval (k2_s n) = 0 := by
    have := h n
    rw [k2_T1_G (hx n), hy] at this
    exact (mul_eq_zero.mp this).resolve_left (hx n)
  have hG : k2_G c N d = 0 := by
    apply Polynomial.eq_zero_of_infinite_isRoot
    refine Set.infinite_of_injective_forall_mem k2_s_inj fun n ↦ ?_
    exact hroot n
  have hc : c = 0 := by
    have := congrArg (Polynomial.eval 2) hG
    rwa [k2_G_eval, sub_self, zero_mul, add_zero, Polynomial.eval_zero] at this
  refine ⟨hc, k2_newton_uniq k2_s k2_s_inj N d fun r ↦ ?_⟩
  have := hroot r
  rw [k2_G_eval, hc, zero_add] at this
  exact (mul_eq_zero.mp this).resolve_left (sub_ne_zero.mpr (k2_s_ne_two r))

/-! ## `𝒯₂`: the images in the variable `z = x⁻¹ + qx` -/

/-- The nodes `t_{r+1} = q^{r+1} + q^{−r}` of `𝒯₂`. -/
noncomputable def k2_t (r : ℕ) : K⸨X⸩ := pp ^ (r + 1) + pp ^ (-(r : ℤ))

lemma k2_t_inj : Function.Injective (k2_t (K := K)) := fun i i' he ↦ by
  have := congrArg Valued.v he
  rw [k2_t, k2_t, k2_v_node _ _ (by omega), k2_v_node _ _ (by omega), exp_inj] at this
  omega

/-- `x^{−j}(xq^{1−j})_{2j} = Q_j(z)`, `z = x⁻¹ + qx` (Step 1 of v128). -/
lemma k2_Qψ_eq {x : K⸨X⸩} (hx : x ≠ 0) (j : ℕ) :
    k2_Q pp x j = ∏ i ∈ range j, ((x⁻¹ + pp * x) - k2_t i) := by
  induction j with
  | zero => simp [k2_Q, qPochhammer]
  | succ j ih => rw [k2_Q_succ pp_ne_zero hx, ih, prod_range_succ, k2_t]; ring

/-- Injectivity of `𝒯₂` on the points `x = qⁿ`, `n ≥ 0`. -/
lemma k2_T2_inj (N : ℕ) (d : ℕ → K⸨X⸩)
    (h : ∀ n : ℕ, ∑ j ∈ range N, d j * k2_Q pp (pp ^ n) j = 0) : ∀ j < N, d j = 0 := by
  refine k2_newton_uniq k2_t k2_t_inj N d fun r ↦ ?_
  have hx : (pp : K⸨X⸩) ^ r ≠ 0 := pow_ne_zero _ pp_ne_zero
  have hz : ((pp : K⸨X⸩) ^ r)⁻¹ + pp * pp ^ r = k2_t r := by
    rw [k2_t, show (pp : K⸨X⸩) * pp ^ r = pp ^ (r + 1) by ring, ← zpow_natCast, ← zpow_neg,
      add_comm]
  simpa only [k2_Qψ_eq hx, hz] using h r

/-! ## The images for every `x` -/

lemma k2_T1val_eq (c : K⸨X⸩) (J : ℕ) (cj : ℕ → K⸨X⸩) (x : K⸨X⸩) {N : ℕ} (hJ : J ≤ N) :
    T1val c J cj x = c * x + ∑ j ∈ range N, k2_ext J cj j * k2_P pp x j := by
  rw [T1val, ← k2_sum_ext hJ]
  exact congrArg (c * x + ·) (sum_congr rfl fun j _ ↦ by simp only [k2_P, mul_assoc])

lemma k2_T2val_eq (J : ℕ) (cj : ℕ → K⸨X⸩) (x : K⸨X⸩) {N : ℕ} (hJ : J ≤ N) :
    T2val J cj x = ∑ j ∈ range N, k2_ext J cj j * k2_Q pp x j := by
  rw [T2val, ← k2_sum_ext hJ]
  exact sum_congr rfl fun j _ ↦ by simp only [k2_Q, mul_assoc]

lemma k2_ext_Aφ (a j : ℕ) : k2_ext a (Aφ (pp : K⸨X⸩) a) j = Aφ pp a j := by
  unfold k2_ext; split_ifs with h
  · rfl
  · exact (Aφ_eq_zero _ (by omega)).symm

lemma k2_ext_Bψ (m j : ℕ) : k2_ext m (Bψ (pp : K⸨X⸩) m) j = Bψ pp m j := by
  unfold k2_ext; split_ifs with h
  · rfl
  · exact (Bψ_eq_zero _ (by omega)).symm

/-- The image of `φ_{2a+1}` at every `x ≠ 0` with `1 + x ≠ 0`. -/
theorem k2_φ_image (a : ℕ) {x : K⸨X⸩} (hx : x ≠ 0) (hden : 1 + x ≠ 0) :
    T1val 1 a (Aφ (pp : K⸨X⸩) a) x = x ^ (1 - (a : ℤ)) * (1 + x ^ (2 * a + 1)) / (1 + x) := by
  have hT : T1val 1 a (Aφ (pp : K⸨X⸩) a) x = x + k2_Sφ pp x a := by
    rw [k2_Sφ, sum_range_succ, Aφ_eq_zero _ le_rfl, zero_mul, add_zero, T1val, one_mul]
    refine congrArg (x + ·) (sum_congr rfl fun r _ ↦ ?_)
    simp only [k2_P, mul_assoc]
  have key := k2_Sφ_eq (pp_ne_zero (K := K)) hx a
  rw [hT, eq_div_iff hden, zpow_sub₀ hx, zpow_one, zpow_natCast]
  have hxa : x ^ a ≠ 0 := pow_ne_zero _ hx
  field_simp
  linear_combination key

/-- The image of `ψ_m` at every `x ≠ 0` with `1 − qx² ≠ 0`. -/
theorem k2_ψ_image (m : ℕ) {x : K⸨X⸩} (hx : x ≠ 0) (hden : 1 - pp * x ^ 2 ≠ 0) :
    T2val m (Bψ (pp : K⸨X⸩) m) x =
      x ^ (1 - (m : ℤ)) * (1 - pp ^ m * x ^ (2 * m)) / (1 - pp * x ^ 2) := by
  have hT : T2val m (Bψ (pp : K⸨X⸩) m) x = k2_Sψ pp x m := by
    rw [k2_Sψ, sum_range_succ, Bψ_eq_zero _ le_rfl, zero_mul, add_zero, T2val]
    exact sum_congr rfl fun r _ ↦ by rw [k2_Q, mul_assoc]
  have key := k2_Sψ_eq (pp_ne_zero (K := K)) hx m
  rw [hT, eq_div_iff hden, zpow_sub₀ hx, zpow_one, zpow_natCast]
  have hxm : x ^ m ≠ 0 := pow_ne_zero _ hx
  field_simp
  linear_combination key

/-! ## Uniqueness -/

/-- `φ_{2a+1}` is the only element `c·x + Σ_{j<J} c_j x^{−j}(x)_{j+1}` of the domain of `𝒯₁`
whose image is `x^{1−a}(1 + x^{2a+1})/(1 + x)` (at every `x` where this is defined). -/
theorem k2_φ_unique (a : ℕ) (c : K⸨X⸩) (J : ℕ) (cj : ℕ → K⸨X⸩)
    (h : ∀ x : K⸨X⸩, x ≠ 0 → 1 + x ≠ 0 →
      T1val c J cj x = x ^ (1 - (a : ℤ)) * (1 + x ^ (2 * a + 1)) / (1 + x)) :
    c = 1 ∧ ∀ j, k2_ext J cj j = Aφ pp a j := by
  have hd := k2_T1_inj (c - 1) (J + a) (fun j ↦ k2_ext J cj j - k2_ext a (Aφ pp a) j)
    fun n ↦ by
      have hx : (pp : K⸨X⸩) ^ (n + 1) ≠ 0 := pow_ne_zero _ pp_ne_zero
      have h1 : (1 : K⸨X⸩) + pp ^ (n + 1) ≠ 0 := one_add_pp_pow_ne (by omega)
      have e := (h _ hx h1).trans (k2_φ_image a hx h1).symm
      rw [k2_T1val_eq _ _ _ _ (Nat.le_add_right J a),
        k2_T1val_eq _ _ _ _ (Nat.le_add_left a J)] at e
      simp only [sub_mul, sum_sub_distrib]
      linear_combination e
  refine ⟨sub_eq_zero.mp hd.1, fun j ↦ ?_⟩
  by_cases hj : j < J + a
  · have := hd.2 j hj
    rwa [sub_eq_zero, k2_ext_Aφ] at this
  · rw [k2_ext, ite_eq_right (show ¬ _ by omega), Aφ_eq_zero _ (by omega)]

/-- `ψ_m` is the only element `Σ_{j<J} c_j x^{−j}(qx)_j` of the domain of `𝒯₂` whose image is
`x^{1−m}(1 − q^mx^{2m})/(1 − qx²)` (at every `x` where this is defined). -/
theorem k2_ψ_unique (m J : ℕ) (cj : ℕ → K⸨X⸩)
    (h : ∀ x : K⸨X⸩, x ≠ 0 → 1 - pp * x ^ 2 ≠ 0 →
      T2val J cj x = x ^ (1 - (m : ℤ)) * (1 - pp ^ m * x ^ (2 * m)) / (1 - pp * x ^ 2)) :
    ∀ j, k2_ext J cj j = Bψ pp m j := by
  have hd := k2_T2_inj (J + m) (fun j ↦ k2_ext J cj j - k2_ext m (Bψ pp m) j) fun n ↦ by
    have hx : (pp : K⸨X⸩) ^ n ≠ 0 := pow_ne_zero _ pp_ne_zero
    have hden : (1 : K⸨X⸩) - pp * (pp ^ n) ^ 2 ≠ 0 := by
      rw [show (pp : K⸨X⸩) * (pp ^ n) ^ 2 = pp ^ (2 * n + 1) by ring]
      exact sub_ne_zero.mpr ((Lovejoy.gen_pp (K := K)).2 _ (by omega)).symm
    have e := (h _ hx hden).trans (k2_ψ_image m hx hden).symm
    rw [k2_T2val_eq _ _ _ (Nat.le_add_right J m), k2_T2val_eq _ _ _ (Nat.le_add_left m J)] at e
    simp only [sub_mul, sum_sub_distrib]
    linear_combination e
  intro j
  by_cases hj : j < J + m
  · have := hd j hj
    rwa [sub_eq_zero, k2_ext_Bψ] at this
  · rw [k2_ext, ite_eq_right (show ¬ _ by omega), Bψ_eq_zero _ (by omega)]

/-- **Lemma P104** (v128), whole: (1) the closed forms
`φ_{2a+1}(x) = x + Σ_{r<a} q^{−(r+1)(a−1−r)}[a + r + 1; 2r + 2]x^{−r}(x)_{r+1}` (`φ₁ = x`,
`φ_{2j+3}` with `a = j + 1`) and `ψ_m(x) = Σ_{r<m} q^{−r(m−1−r)}[m + r; 2r + 1]x^{−r}(qx)_r` have
`𝒯₁φ_{2a+1} = x^{1−a}(1 + x^{2a+1})/(1 + x)` and `𝒯₂ψ_m = x^{1−m}(1 − q^mx^{2m})/(1 − qx²)`;
(2) they are the only elements of the domains of `𝒯₁`, `𝒯₂` with these images: an element
`c·x + Σ_{j<J} c_j x^{−j}(x)_{j+1}` with image `x^{1−a}(1 + x^{2a+1})/(1 + x)` has `c = 1` and
`c_j = A_{a−1,j}` (zero for `j ≥ a`), and an element `Σ_{j<J} c_j x^{−j}(qx)_j` with image
`x^{1−m}(1 − q^mx^{2m})/(1 − qx²)` has `c_j = B_{m,j}` (zero for `j ≥ m`).

Scope: in `K⸨X⸩` (`K` any field) at `q = X`; the images are compared as functions of `x` on all
`x ≠ 0` at which the target is defined (`1 + x ≠ 0`, resp. `1 − qx² ≠ 0`); an element of a domain
is given by its coefficients in the Newton basis (`T1val c J c_j`, `T2val J c_j`), extended by
zero (`k2_ext`).

[formalises: v128 Lemma P104] -/
theorem lemmaP104_whole :
    (∀ (a : ℕ) (x : K⸨X⸩), x ≠ 0 → 1 + x ≠ 0 →
      T1val 1 a (Aφ (pp : K⸨X⸩) a) x = x ^ (1 - (a : ℤ)) * (1 + x ^ (2 * a + 1)) / (1 + x)) ∧
    (∀ (m : ℕ) (x : K⸨X⸩), x ≠ 0 → 1 - pp * x ^ 2 ≠ 0 →
      T2val m (Bψ (pp : K⸨X⸩) m) x =
        x ^ (1 - (m : ℤ)) * (1 - pp ^ m * x ^ (2 * m)) / (1 - pp * x ^ 2)) ∧
    (∀ (a : ℕ) (c : K⸨X⸩) (J : ℕ) (cj : ℕ → K⸨X⸩), (∀ x : K⸨X⸩, x ≠ 0 → 1 + x ≠ 0 →
      T1val c J cj x = x ^ (1 - (a : ℤ)) * (1 + x ^ (2 * a + 1)) / (1 + x)) →
        c = 1 ∧ ∀ j, k2_ext J cj j = Aφ pp a j) ∧
    (∀ (m J : ℕ) (cj : ℕ → K⸨X⸩), (∀ x : K⸨X⸩, x ≠ 0 → 1 - pp * x ^ 2 ≠ 0 →
      T2val J cj x = x ^ (1 - (m : ℤ)) * (1 - pp ^ m * x ^ (2 * m)) / (1 - pp * x ^ 2)) →
        ∀ j, k2_ext J cj j = Bψ pp m j) :=
  ⟨fun a _ hx h1 ↦ k2_φ_image a hx h1, fun m _ hx h1 ↦ k2_ψ_image m hx h1,
    fun a c J cj h ↦ k2_φ_unique a c J cj h, fun m J cj h ↦ k2_ψ_unique m J cj h⟩

end MockTheta.K2P104
