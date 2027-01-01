module

public import MockTheta.G3Shift
public import Mathlib.RingTheory.Polynomial.Cyclotomic.Basic
import Mathlib.Tactic

/-!
# The g₃ paper: two telescoping identities and the four-way unification
(v238 Lemma P318, Theorem 250)

Paper `papers/g3-radial-limits`, §2. With `Δ_m(x) = (1 − x^m)(1 − x^{−m})`,

* `S_m(x, q) = Σ_{j=1}^m (q/x; q)_{j−1} (x; q)_j q^j`,
  `T_m(x, q) = Σ_{n=0}^{m−1} qⁿ (x; q)_n (q/x; q)_n`;
* `F_m^{tail} = −x^{−1} + x^{−2} (1 − Δ_m)^{−1} S_m`,
  `F_m^{fwd} = (1 − Δ_m^{−1})^{−1} Σ_{j=1}^m q^{j(j−1)} / (x, q/x; q)_j`,
  `F_m^{Sch} = (1 − x^m − x^{−m})^{−1} T_m`.

`lemmaP318` is the pair of identities (a), (b) for all `x, q ≠ 0`; `theorem250_pt` the equalities
`G_m = F_m^{tail} = F_m^{Sch} = F_m^{fwd}` at every point `x` of a field where they are defined.
The identity in `K(x)` and the divisibility `(1 + x^m) ∣ N_m` are in `G3RatFunc.lean`.

The two-variable lemmas `g3_tele2` (telescoping) and `g3_rev` (reversal) are shared with
v242 Lemma P326 (`G3P326.lean`).
-/

@[expose] public section

open Finset
open scoped QTheory

namespace MockTheta.G3

variable {K : Type*} [Field K]

/-- `Δ_m(x) = (1 − x^m)(1 − x^{−m})`. -/
def g3_Δ (m : ℕ) (x : K) : K := (1 - x ^ m) * (1 - x⁻¹ ^ m)

/-- `S_m(x, q) = Σ_{j=1}^m (q/x; q)_{j−1} (x; q)_j q^j`, summed over `j = i + 1`. -/
def g3_S (m : ℕ) (q x : K) : K := ∑ i ∈ range m, (q / x; q)_i * (x; q)_(i + 1) * q ^ (i + 1)

/-- `T_m(x, q) = Σ_{n=0}^{m−1} qⁿ (x; q)_n (q/x; q)_n`. -/
def g3_T (m : ℕ) (q x : K) : K := ∑ n ∈ range m, q ^ n * (x; q)_n * (q / x; q)_n

/-- `F_m^{tail}(x; q) = −x^{−1} + x^{−2} (1 − Δ_m(x))^{−1} S_m(x, q)`. -/
def g3_Ftail (m : ℕ) (q x : K) : K := -x⁻¹ + x⁻¹ ^ 2 * (1 - g3_Δ m x)⁻¹ * g3_S m q x

/-- `F_m^{fwd}(x; q) = (1 − Δ_m(x)^{−1})^{−1} Σ_{j=1}^m q^{j(j−1)} / ((x; q)_j (q/x; q)_j)`,
summed over `j = i + 1`. -/
def g3_Ffwd (m : ℕ) (q x : K) : K :=
  (1 - (g3_Δ m x)⁻¹)⁻¹ * ∑ i ∈ range m, q ^ ((i + 1) * i) / ((x; q)_(i + 1) * (q / x; q)_(i + 1))

/-- `F_m^{Sch}(x; q) = (1 − x^m − x^{−m})^{−1} T_m(x, q)`. -/
def g3_FSch (m : ℕ) (q x : K) : K := (1 - x ^ m - x⁻¹ ^ m)⁻¹ * g3_T m q x

/-! ### Two-variable lemmas -/

/-- Telescoping: `x₂ Σ_{j<m} (qx₂; q)_j (x₁; q)_{j+1} q^{j+1}
= 1 − (qx₂; q)_m (x₁; q)_m − x₁ Σ_{r<m} q^r (x₁; q)_r (qx₂; q)_r`, for all `q, x₁, x₂`. -/
lemma g3_tele2 (q x₁ x₂ : K) (m : ℕ) :
    x₂ * ∑ j ∈ range m, (q * x₂; q)_j * (x₁; q)_(j + 1) * q ^ (j + 1) =
      1 - (q * x₂; q)_m * (x₁; q)_m - x₁ * ∑ r ∈ range m, q ^ r * (x₁; q)_r * (q * x₂; q)_r := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [sum_range_succ, sum_range_succ, mul_add, ih, qPochhammer_succ' (n := m),
      qPochhammer_succ' (a := q * x₂) (n := m)]
    ring

/-- Reversal: if `q^m = 1` and `n + j = m`, then
`(x₁; q)_m (qx₂; q)_m = (x₁; q)_n (qx₂; q)_n (x₁x₂)^j q^{−j²} (q/x₁; q)_j (x₂^{−1}; q)_j`. -/
lemma g3_rev {q : K} (hq : q ≠ 0) {m : ℕ} (hqm : q ^ m = 1) {x₁ x₂ : K} (h₁ : x₁ ≠ 0)
    (h₂ : x₂ ≠ 0) {n j : ℕ} (hnj : n + j = m) :
    (x₁; q)_m * (q * x₂; q)_m = (x₁; q)_n * (q * x₂; q)_n *
      ((x₁ * x₂) ^ j * q⁻¹ ^ (j ^ 2) * (q / x₁; q)_j * (x₂⁻¹; q)_j) := by
  have hc : q ^ n = q⁻¹ ^ j := by
    rw [inv_pow]; exact eq_inv_of_mul_eq_one_left (by rw [← pow_add, hnj, hqm])
  have hw : q⁻¹ * q = 1 := inv_mul_cancel₀ hq
  have key : ∀ j : ℕ, (x₁ * q⁻¹ ^ j; q)_j * (q * x₂ * q⁻¹ ^ j; q)_j =
      (x₁ * x₂) ^ j * q⁻¹ ^ (j ^ 2) * (q / x₁; q)_j * (x₂⁻¹; q)_j := by
    intro j
    induction j with
    | zero => simp
    | succ j ih =>
      have a1 : x₁ * q⁻¹ ^ (j + 1) * q = x₁ * q⁻¹ ^ j := by
        rw [pow_succ]; linear_combination (x₁ * q⁻¹ ^ j) * hw
      have a2 : q * x₂ * q⁻¹ ^ (j + 1) = x₂ * q⁻¹ ^ j := by
        rw [pow_succ]; linear_combination (x₂ * q⁻¹ ^ j) * hw
      have a3 : q * x₂ * q⁻¹ ^ (j + 1) * q = q * x₂ * q⁻¹ ^ j := by
        rw [a2]; ring
      have s : (1 - x₁ * q⁻¹ ^ (j + 1)) * (1 - x₂ * q⁻¹ ^ j) =
          x₁ * x₂ * q⁻¹ ^ (2 * j + 1) * (1 - q / x₁ * q ^ j) * (1 - x₂⁻¹ * q ^ j) := by
        simp only [inv_pow]
        field_simp
        ring
      rw [qPochhammer_succ, a1, qPochhammer_succ (a := q * x₂ * q⁻¹ ^ (j + 1)), a3, a2,
        qPochhammer_succ', qPochhammer_succ' (a := x₂⁻¹),
        show (j + 1) ^ 2 = j ^ 2 + (2 * j + 1) by ring, pow_add]
      linear_combination ((1 - x₁ * q⁻¹ ^ (j + 1)) * (1 - x₂ * q⁻¹ ^ j)) * ih +
        ((x₁ * x₂) ^ j * q⁻¹ ^ (j ^ 2) * (q / x₁; q)_j * (x₂⁻¹; q)_j) * s
  rw [← hnj, qPochhammer_add', qPochhammer_add' (a := q * x₂), hc]
  have := key j
  linear_combination ((x₁; q)_n * (q * x₂; q)_n) * this

/-! ### Roots of unity -/

variable {m : ℕ} {q : K}

/-- `(a; q)_m = 1 − a^m` for a primitive `m`-th root of unity `q`. -/
lemma g3_poch_root (hm : 0 < m) (hq : IsPrimitiveRoot q m) (a : K) : (a; q)_m = 1 - a ^ m := by
  have : NeZero m := ⟨hm.ne'⟩
  rw [← one_pow m, hq.pow_sub_pow_eq_prod_sub_mul 1 a hm, qPochhammer]
  refine prod_nbij (fun i ↦ q ^ i) (fun i _ ↦ ?_) (fun i hi j hj hij ↦ ?_) (fun z hz ↦ ?_)
    (fun i _ ↦ by ring)
  · rw [Polynomial.mem_nthRootsFinset hm, ← pow_mul, mul_comm, pow_mul, hq.pow_eq_one, one_pow]
  · exact hq.pow_inj (mem_range.1 hi) (mem_range.1 hj) hij
  · rw [mem_coe, Polynomial.mem_nthRootsFinset hm] at hz
    obtain ⟨i, hi, e⟩ := hq.eq_pow_of_pow_eq_one hz
    exact ⟨i, mem_coe.2 (mem_range.2 hi), e⟩

lemma g3_Δ_eq (hm : 0 < m) (hq : IsPrimitiveRoot q m) (x : K) :
    (x; q)_m * (q / x; q)_m = g3_Δ m x := by
  rw [g3_poch_root hm hq, g3_poch_root hm hq, div_pow, hq.pow_eq_one, g3_Δ, inv_pow, one_div]

lemma g3_Δ_shift (hq : IsPrimitiveRoot q m) (x : K) (k : ℕ) : g3_Δ m (x * q ^ k) = g3_Δ m x := by
  have e : (x * q ^ k) ^ m = x ^ m := by
    rw [mul_pow, ← pow_mul, mul_comm k m, pow_mul, hq.pow_eq_one, one_pow, mul_one]
  rw [g3_Δ, g3_Δ, inv_pow, e, inv_pow]

/-- `1 − Δ_m(x) = x^{−m}(1 − x^m + x^{2m})`, and `1 + x^{3m} = (1 + x^m)(1 − x^m + x^{2m})`. -/
lemma g3_one_sub_Δ_ne {x : K} (hx : x ≠ 0) (h3 : 1 + x ^ (3 * m) ≠ 0) : 1 - g3_Δ m x ≠ 0 := by
  intro h
  apply h3
  have e : 1 + x ^ (3 * m) = (1 + x ^ m) * (x ^ m * (1 - g3_Δ m x)) := by
    rw [g3_Δ, inv_pow]
    have : x ^ m ≠ 0 := pow_ne_zero _ hx
    field_simp
    ring
  rw [e, h]; ring

/-! ### Lemma P318 -/

lemma g3_P318a_aux {x : K} (hx : x ≠ 0) (hq : q ≠ 0) (n : ℕ) :
    g3_S (n + 1) q (x * q) + x ^ 3 * q ^ 2 * g3_S (n + 1) q x + x ^ 3 * q ^ 2 - x * q =
      q * (1 - x ^ 2 * q) * (q / x; q)_n * (x; q)_(n + 2) := by
  have h1 : q / (x * q) = x⁻¹ := by field_simp
  unfold g3_S
  simp only [h1]
  induction n with
  | zero =>
    simp only [zero_add, sum_range_one, qPochhammer_zero, qPochhammer_two, qPochhammer_one]
    ring
  | succ n ih =>
    rw [sum_range_succ _ (n + 1), sum_range_succ _ (n + 1)]
    simp only [show n + 1 + 1 = n + 2 from rfl, show n + 1 + 2 = n + 3 from rfl] at ih ⊢
    have E : (x⁻¹; q)_(n + 1) * (x * q; q)_(n + 2) * q ^ (n + 2) +
        x ^ 3 * q ^ 2 * ((q / x; q)_(n + 1) * (x; q)_(n + 2) * q ^ (n + 2)) =
        q * (1 - x ^ 2 * q) * (q / x; q)_(n + 1) * (x; q)_(n + 3) -
          q * (1 - x ^ 2 * q) * (q / x; q)_n * (x; q)_(n + 2) := by
      have C : (x⁻¹; q)_(n + 1) = (1 - x⁻¹) * (q / x; q)_n := by
        rw [qPochhammer_succ, show x⁻¹ * q = q / x by ring]
      rw [C, qPochhammer_succ' (a := q / x), qPochhammer_succ' (a := x * q) (n := n + 1),
        show n + 3 = n + 2 + 1 from rfl, qPochhammer_succ (a := x) (n := n + 2),
        qPochhammer_succ (a := x) (n := n + 1), qPochhammer_succ' (a := x * q) (n := n + 1)]
      field_simp
      ring
    linear_combination ih + E

/-- **v238 Lemma P318**: (a) `S_m(xq, q) + x³q² S_m(x, q) + x³q² − xq
= q(1 − x²q)(q/x; q)_{m−1}(x; q)_{m+1}` and (b) `S_m(x, q) + x² T_m(x, q)
= x(1 − (x; q)_m (q/x; q)_m)`.

Scope: `x, q` nonzero elements of a field `K` (the identities in `ℚ(x, q)` are the case
`K = ℚ(x, q)`), `m ≥ 1`; (b) holds for every `m` and `q`. Nothing omitted.

[formalises: v238 Lemma P318] -/
theorem lemmaP318 {x : K} (hx : x ≠ 0) (hq : q ≠ 0) (hm : 0 < m) :
    g3_S m q (x * q) + x ^ 3 * q ^ 2 * g3_S m q x + x ^ 3 * q ^ 2 - x * q =
      q * (1 - x ^ 2 * q) * (q / x; q)_(m - 1) * (x; q)_(m + 1) ∧
    g3_S m q x + x ^ 2 * g3_T m q x = x * (1 - (x; q)_m * (q / x; q)_m) := by
  constructor
  · obtain ⟨n, rfl⟩ : ∃ n, m = n + 1 := ⟨m - 1, by omega⟩
    exact g3_P318a_aux hx hq n
  · have h := g3_tele2 q x x⁻¹ m
    simp only [show q * x⁻¹ = q / x by ring] at h
    unfold g3_S g3_T
    have e : ∑ j ∈ range m, (q / x; q)_j * (x; q)_(j + 1) * q ^ (j + 1) =
        x * (x⁻¹ * ∑ j ∈ range m, (q / x; q)_j * (x; q)_(j + 1) * q ^ (j + 1)) := by
      field_simp
    rw [e, h]
    field_simp
    ring

/-- **v238 Lemma P318 (a)**: `S_m(xq, q) + x³q² S_m(x, q) + x³q² − xq
= q(1 − x²q)(q/x; q)_{m−1}(x; q)_{m+1}`.

Scope: as in `lemmaP318` (`x, q ≠ 0` in a field `K`, `m ≥ 1`). Nothing omitted.

[formalises: v238 Lemma P318 (a)] -/
theorem lemmaP318_a {x : K} (hx : x ≠ 0) (hq : q ≠ 0) (hm : 0 < m) :
    g3_S m q (x * q) + x ^ 3 * q ^ 2 * g3_S m q x + x ^ 3 * q ^ 2 - x * q =
      q * (1 - x ^ 2 * q) * (q / x; q)_(m - 1) * (x; q)_(m + 1) :=
  (lemmaP318 hx hq hm).1

/-- **v238 Lemma P318 (b)**: `S_m(x, q) + x² T_m(x, q) = x(1 − (x; q)_m (q/x; q)_m)`.

Scope: as in `lemmaP318` (`x, q ≠ 0` in a field `K`, `m ≥ 1`). Nothing omitted.

[formalises: v238 Lemma P318 (b)] -/
theorem lemmaP318_b {x : K} (hx : x ≠ 0) (hq : q ≠ 0) (hm : 0 < m) :
    g3_S m q x + x ^ 2 * g3_T m q x = x * (1 - (x; q)_m * (q / x; q)_m) :=
  (lemmaP318 hx hq hm).2

/-! ### Theorem 250 -/

/-- `(q/x; q)_{m−1} (x; q)_{m+1} = −x Δ_m(x)` at a primitive `m`-th root of unity. -/
lemma g3_tail_prod (hm : 0 < m) (hq : IsPrimitiveRoot q m) {x : K} (hx : x ≠ 0) :
    (q / x; q)_(m - 1) * (x; q)_(m + 1) = -x * g3_Δ m x := by
  obtain ⟨n, rfl⟩ : ∃ n, m = n + 1 := ⟨m - 1, by omega⟩
  rw [← g3_Δ_eq hm hq, Nat.add_sub_cancel, qPochhammer_succ' (a := x) (n := n + 1),
    qPochhammer_succ' (a := q / x) (n := n), hq.pow_eq_one]
  have : q / x * q ^ n = x⁻¹ := by
    rw [div_mul_eq_mul_div, ← pow_succ', hq.pow_eq_one, one_div]
  rw [this]
  field_simp
  ring

/-- `F_m^{tail}` solves the shift equation (1.1) where it is defined. -/
lemma g3_Ftail_shift (hm : 0 < m) (hq : IsPrimitiveRoot q m) {x : K} (hx : x ≠ 0)
    (hD : 1 - g3_Δ m x ≠ 0) :
    g3_Ftail m q (x * q) + x ^ 3 * g3_Ftail m q x + x ^ 2 + x = 0 := by
  have hq0 : q ≠ 0 := hq.ne_zero hm.ne'
  have hS := lemmaP318_a hx hq0 hm
  have tp := g3_tail_prod hm hq hx
  have eS : g3_S m q (x * q) = -x * g3_Δ m x * q * (1 - x ^ 2 * q) -
      x ^ 3 * q ^ 2 * g3_S m q x - x ^ 3 * q ^ 2 + x * q := by
    linear_combination hS + q * (1 - x ^ 2 * q) * tp
  have eΔ : g3_Δ m (x * q) = g3_Δ m x := by simpa using g3_Δ_shift hq x 1
  unfold g3_Ftail
  rw [eS, eΔ]
  set Δ := g3_Δ m x
  field_simp
  ring

/-- `F_m^{tail} = −(1 − Δ_m)^{−1} T_m = F_m^{Sch}`. -/
lemma g3_Ftail_eq_FSch (hm : 0 < m) (hq : IsPrimitiveRoot q m) {x : K} (hx : x ≠ 0)
    (hD : 1 - g3_Δ m x ≠ 0) : g3_Ftail m q x = g3_FSch m q x := by
  have hq0 : q ≠ 0 := hq.ne_zero hm.ne'
  have hb := lemmaP318_b hx hq0 hm
  rw [g3_Δ_eq hm hq] at hb
  have eS : g3_S m q x = x * (1 - g3_Δ m x) - x ^ 2 * g3_T m q x := by linear_combination hb
  have e2 : 1 - x ^ m - x⁻¹ ^ m = -(1 - g3_Δ m x) := by
    rw [g3_Δ]; have : x ^ m * x⁻¹ ^ m = 1 := by rw [← mul_pow, mul_inv_cancel₀ hx, one_pow]
    linear_combination -this
  unfold g3_Ftail g3_FSch
  rw [eS, e2]
  field_simp
  ring

/-- The reversed terms of `F_m^{fwd}`: `q^{j(j−1)} / (x, q/x; q)_j = q^n (x, q/x; q)_n / Δ_m(x)`
for `n + j = m`, `j = i + 1`. -/
lemma g3_fwd_term (hm : 0 < m) (hq : IsPrimitiveRoot q m) {x : K} (hx : x ≠ 0)
    (hΔ : g3_Δ m x ≠ 0) {i n : ℕ} (hin : n + (i + 1) = m) :
    q ^ ((i + 1) * i) / ((x; q)_(i + 1) * (q / x; q)_(i + 1)) =
      q ^ n * (x; q)_n * (q / x; q)_n / g3_Δ m x := by
  have hq0 : q ≠ 0 := hq.ne_zero hm.ne'
  have hr := g3_rev hq0 hq.pow_eq_one hx (inv_ne_zero hx) hin
  simp only [mul_inv_cancel₀ hx, one_pow, one_mul, inv_inv, show q * x⁻¹ = q / x by ring] at hr
  rw [g3_Δ_eq hm hq] at hr
  have hc : q ^ n = q⁻¹ ^ (i + 1) := by
    rw [inv_pow]; exact eq_inv_of_mul_eq_one_left (by rw [← pow_add, hin, hq.pow_eq_one])
  have he : q ^ ((i + 1) * i) * q⁻¹ ^ ((i + 1) ^ 2) = q⁻¹ ^ (i + 1) := by
    rw [show (i + 1) ^ 2 = (i + 1) * i + (i + 1) by ring, pow_add, ← mul_assoc, ← mul_pow,
      mul_inv_cancel₀ hq0, one_pow, one_mul]
  have hP : (x; q)_(i + 1) * (q / x; q)_(i + 1) ≠ 0 := by
    intro h0; apply hΔ; rw [hr]
    linear_combination ((x; q)_n * (q / x; q)_n * q⁻¹ ^ ((i + 1) ^ 2)) * h0
  rw [div_eq_div_iff hP hΔ, hr, hc, ← he]
  ring

/-- `F_m^{fwd} = F_m^{Sch}` (Schneider's reversal). -/
lemma g3_Ffwd_eq_FSch (hm : 0 < m) (hq : IsPrimitiveRoot q m) {x : K} (hx : x ≠ 0)
    (hΔ : g3_Δ m x ≠ 0) (hD : 1 - g3_Δ m x ≠ 0) : g3_Ffwd m q x = g3_FSch m q x := by
  have hsum : ∑ i ∈ range m, q ^ ((i + 1) * i) / ((x; q)_(i + 1) * (q / x; q)_(i + 1)) =
      g3_T m q x / g3_Δ m x := by
    rw [g3_T, sum_div, ← sum_range_reflect]
    refine sum_congr rfl fun i hi ↦ ?_
    have hi := mem_range.1 hi
    exact g3_fwd_term hm hq hx hΔ (by omega)
  have e2 : 1 - x ^ m - x⁻¹ ^ m = g3_Δ m x - 1 := by
    rw [g3_Δ]; have : x ^ m * x⁻¹ ^ m = 1 := by rw [← mul_pow, mul_inv_cancel₀ hx, one_pow]
    linear_combination -this
  have hD' : g3_Δ m x - 1 ≠ 0 := fun h ↦ hD (by linear_combination -h)
  unfold g3_Ffwd g3_FSch
  rw [hsum, e2]
  field_simp

/-- `G_m = F_m^{tail}` (via the uniqueness of Lemma P317 (b)). -/
lemma g3_G_eq_Ftail (hm : 0 < m) (hq : IsPrimitiveRoot q m) {x : K} (hx : x ≠ 0)
    (h3 : 1 + x ^ (3 * m) ≠ 0) : g3_G m q x = g3_Ftail m q x := by
  have hq0 : q ≠ 0 := hq.ne_zero hm.ne'
  refine ((lemmaP317_b_pt hm hq).2 (g3_Ftail m q) x h3 fun k _ ↦ ?_).symm
  refine g3_Ftail_shift hm hq (mul_ne_zero hx (pow_ne_zero _ hq0)) ?_
  rw [g3_Δ_shift hq]; exact g3_one_sub_Δ_ne hx h3

/-- v238 Theorem 250, pointwise: for a primitive `m`-th root of unity `q` and every `x ≠ 0`
with `1 + x^{3m} ≠ 0`, `G_m(x; q) = F_m^{tail}(x; q) = F_m^{Sch}(x; q)`, and `= F_m^{fwd}(x; q)`
when moreover `x^m ≠ 1` (`Δ_m(x) ≠ 0`, where `F_m^{fwd}` is defined).

Scope: `q, x` in a field `K`, `m ≥ 1`; the hypotheses are the points where all four rational
functions are defined (Lean's `0⁻¹ = 0` would give junk values at the others). The identity in
`K(x)` and the divisibility `(1 + x^m) ∣ N_m(x; q)` of the "in particular" are
`theorem250_ratFunc`, `theorem250_dvd` (`G3RatFunc.lean`); `theorem250` combines them. -/
theorem theorem250_pt (hm : 0 < m) (hq : IsPrimitiveRoot q m) {x : K} (hx : x ≠ 0)
    (h3 : 1 + x ^ (3 * m) ≠ 0) :
    g3_G m q x = g3_Ftail m q x ∧ g3_Ftail m q x = g3_FSch m q x ∧
      (x ^ m ≠ 1 → g3_FSch m q x = g3_Ffwd m q x) := by
  have hD := g3_one_sub_Δ_ne hx h3
  refine ⟨g3_G_eq_Ftail hm hq hx h3, g3_Ftail_eq_FSch hm hq hx hD, fun h1 ↦ ?_⟩
  refine (g3_Ffwd_eq_FSch hm hq hx ?_ hD).symm
  rw [g3_Δ]
  refine mul_ne_zero (sub_ne_zero.2 (Ne.symm h1)) (sub_ne_zero.2 ?_)
  rw [inv_pow]; exact fun h ↦ h1 (by rw [← inv_inv (x ^ m), ← h, inv_one])

end MockTheta.G3
