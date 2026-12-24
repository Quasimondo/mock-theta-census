module

public import RogersRamanujan.NumberTheory.QTheory.Defs
public import Mathlib.RingTheory.LaurentSeries
public import QSeries.Identities.QGauss
public import QSeries.Identities.Theta
import RogersRamanujan.NumberTheory.QTheory.Basic
import Mathlib.Topology.Algebra.InfiniteSum.Nonarchimedean
import Mathlib.Tactic

/-!
# Rogers' false theta identity in formal Laurent series

In `K⸨X⸩` (any field `K`), for a base `q` with `v(q) < 1`:

  `Σ_{m≥0} (−1)^m q^{m(m+1)/2}/(−q; q)_m = Σ_{n≥0} q^{n(3n+1)/2} (1 − q^{2n+1})`

(`falseTheta`; L. J. Rogers, Proc. London Math. Soc. (2) 16 (1917); N. J. Fine, *Basic
Hypergeometric Series and Applications*, AMS 1988, (12.3) / the case `a → ∞`, `t = 1/a`,
`b = −1` of the Rogers–Fine identity).

Proof: both sides are the value at `w = 1` of
`f(w) = Σ (−w)^m q^{m(m+1)/2}/(−q; q)_m` and
`R(w) = Σ w^n q^{n(3n+1)/2} (−wq; q)_n/(−q; q)_n · (1 − wq^{2n+1})`.
Both satisfy `E(w) = 2 − (1 + wq) E(wq)` for `v(w) ≤ 1` (for `R` the terms telescope), and
`f(w) − R(w)` has valuation `≤ v(w)`, so `v(f(1) − R(1)) = v(f(q^k) − R(q^k)) ≤ e^{−k}` for
every `k`.
-/

@[expose] public section

open Finset Filter Topology WithZero
open scoped QTheory LaurentSeries

namespace QSeries.Identities

variable {K : Type*} [Field K]

attribute [local instance] nonarchimedeanRing_of_valued strongNonarchimedeanRing_of_valued

/-- The ultrametric inequality for a convergent series in `K⸨X⸩`. -/
theorem valuation_le_of_hasSum_exp {f : ℕ → K⸨X⸩} {s : K⸨X⸩} (hf : HasSum f s) (a : ℤ)
    (h : ∀ n, Valued.v (f n) ≤ exp a) : Valued.v s ≤ exp a := by
  have hy : Valued.v (HahnSeries.single (-a) (1 : K) : K⸨X⸩) = exp a := by
    simpa using LaurentSeries.valuation_single_zpow K (-a)
  have hC := Valued.isClosed_closedBall (Γ₀ := ℤᵐ⁰) K⸨X⸩
    (Valued.v.restrict (HahnSeries.single (-a) (1 : K) : K⸨X⸩))
  have hmem : ∀ n, ∑ i ∈ Finset.range n, f i ∈
      {x : K⸨X⸩ | Valued.v.restrict x ≤
        Valued.v.restrict (HahnSeries.single (-a) (1 : K) : K⸨X⸩)} := by
    intro n
    rw [Set.mem_ofPred_eq, Valuation.restrict_le_iff, hy]
    exact Valuation.map_sum_le _ fun i _ ↦ h i
  have := hC.mem_of_tendsto hf.tendsto_sum_nat (Eventually.of_forall hmem)
  rwa [Set.mem_ofPred_eq, Valuation.restrict_le_iff, hy] at this

/-- `(−w)^m q^{m(m+1)/2}/(−q; q)_m`. -/
noncomputable def falseThetaT (q w : K⸨X⸩) (m : ℕ) : K⸨X⸩ :=
  (-w) ^ m * q ^ (m + 1).choose 2 / (-q; q)_m

/-- `w^n q^{n(3n+1)/2} (−wq; q)_n/(−q; q)_n`, with `n(3n+1)/2 = C(n+1, 2) + n²`. -/
noncomputable def falseThetaU (q w : K⸨X⸩) (n : ℕ) : K⸨X⸩ :=
  w ^ n * q ^ ((n + 1).choose 2 + n ^ 2) * (-(w * q); q)_n / (-q; q)_n

/-- `w^n q^{n(3n+1)/2} (−wq; q)_n/(−q; q)_n · (1 − wq^{2n+1})`. -/
noncomputable def falseThetaR (q w : K⸨X⸩) (n : ℕ) : K⸨X⸩ :=
  falseThetaU q w n * (1 - w * q ^ (2 * n + 1))

lemma ft_choose_ge (m : ℕ) : m ≤ (m + 1).choose 2 := by
  rw [Nat.choose_succ_succ', Nat.choose_one_right]
  omega

section valuation

variable {q : K⸨X⸩} (hq : Valued.v q ≤ exp (-1))
include hq

omit hq in
lemma ft_v_pow {x : K⸨X⸩} {a : ℤ} (h : Valued.v x ≤ exp a) (n : ℕ) :
    Valued.v (x ^ n) ≤ exp (n * a) := by
  rw [map_pow, ← nsmul_eq_mul, exp_nsmul]
  exact pow_le_pow_left₀ zero_le h n

lemma ft_v_q_lt : Valued.v q < 1 := hq.trans_lt (by rw [← exp_zero, exp_lt_exp]; omega)

lemma ft_v_negq_poch (n : ℕ) : Valued.v ((-q; q)_n) = 1 :=
  valuation_qPochhammer (by rw [Valuation.map_neg]; exact ft_v_q_lt hq) (ft_v_q_lt hq).le n

lemma ft_negq_poch_ne (n : ℕ) : (-q; q)_n ≠ 0 := by
  intro h
  have := ft_v_negq_poch hq n
  rw [h, map_zero] at this
  exact zero_ne_one this

lemma ft_v_T {w : K⸨X⸩} {k : ℕ} (hw : Valued.v w ≤ exp (-(k : ℤ))) (m : ℕ) :
    Valued.v (falseThetaT q w m) ≤ exp (-(k * m + m : ℤ)) := by
  rw [falseThetaT, map_div₀, ft_v_negq_poch hq, div_one, map_mul]
  have h1 := ft_v_pow (x := -w) (by rwa [Valuation.map_neg]) m
  have h2 := ft_v_pow hq ((m + 1).choose 2)
  have h3 := ft_choose_ge m
  calc _ ≤ exp (m * -(k : ℤ)) * exp ((((m + 1).choose 2 : ℕ) : ℤ) * (-1)) := mul_le_mul' h1 h2
    _ ≤ _ := by
      rw [← exp_add, exp_le_exp]
      have : (m : ℤ) ≤ ((m + 1).choose 2 : ℕ) := by exact_mod_cast h3
      linarith

lemma ft_v_U {w : K⸨X⸩} {k : ℕ} (hw : Valued.v w ≤ exp (-(k : ℤ))) (n : ℕ) :
    Valued.v (falseThetaU q w n) ≤ exp (-(k * n + n : ℤ)) := by
  have hw1 : Valued.v w ≤ 1 := hw.trans (by rw [← exp_zero, exp_le_exp]; omega)
  rw [falseThetaU, map_div₀, ft_v_negq_poch hq, div_one, map_mul, map_mul]
  have h1 := ft_v_pow hw n
  have h2 := ft_v_pow hq ((n + 1).choose 2 + n ^ 2)
  have h3 := ft_choose_ge n
  have h4 : Valued.v ((-(w * q); q)_n) ≤ 1 := by
    refine valuation_qPochhammer_le ?_ (ft_v_q_lt hq).le n
    rw [Valuation.map_neg, map_mul]
    exact mul_le_one' hw1 (ft_v_q_lt hq).le
  calc _ ≤ exp (n * -(k : ℤ)) * exp ((((n + 1).choose 2 + n ^ 2 : ℕ) : ℤ) * (-1)) * 1 :=
        mul_le_mul' (mul_le_mul' h1 h2) h4
    _ ≤ _ := by
      rw [mul_one, ← exp_add, exp_le_exp]
      have : (n : ℤ) ≤ ((n + 1).choose 2 : ℕ) := by exact_mod_cast h3
      push_cast
      nlinarith

lemma ft_v_one_sub {w : K⸨X⸩} (hw : Valued.v w ≤ 1) (j : ℕ) :
    Valued.v (1 - w * q ^ (j + 1)) ≤ 1 := by
  refine Valuation.map_sub_le _ (by simp) ?_
  rw [map_mul, map_pow]
  exact mul_le_one' hw (pow_le_one₀ zero_le (ft_v_q_lt hq).le)

lemma ft_v_R {w : K⸨X⸩} {k : ℕ} (hw : Valued.v w ≤ exp (-(k : ℤ))) (n : ℕ) :
    Valued.v (falseThetaR q w n) ≤ exp (-(k * n + n : ℤ)) := by
  have hw1 : Valued.v w ≤ 1 := hw.trans (by rw [← exp_zero, exp_le_exp]; omega)
  rw [falseThetaR, map_mul]
  exact (mul_le_mul' (ft_v_U hq hw n) (ft_v_one_sub hq hw1 (2 * n))).trans (by rw [mul_one])

omit hq in
lemma ft_summable_aux {f : ℕ → K⸨X⸩} (h : ∀ n, Valued.v (f n) ≤ exp (-((0 : ℕ) * n + n : ℤ))) :
    Summable f :=
  summable_of_valuation_le_exp (fun n ↦ n) (by rw [Nat.cofinite_eq_atTop]; exact tendsto_id)
    fun n ↦ by simpa using h n

lemma ft_summable_T {w : K⸨X⸩} (hw : Valued.v w ≤ 1) : Summable (falseThetaT q w) :=
  ft_summable_aux (ft_v_T hq (k := 0) (by simpa using hw))

lemma ft_summable_R {w : K⸨X⸩} (hw : Valued.v w ≤ 1) : Summable (falseThetaR q w) :=
  ft_summable_aux (ft_v_R hq (k := 0) (by simpa using hw))

lemma ft_v_mul_q {w : K⸨X⸩} (hw : Valued.v w ≤ 1) : Valued.v (w * q) ≤ 1 := by
  rw [map_mul]; exact mul_le_one' hw (ft_v_q_lt hq).le

end valuation

/-! ### The functional equations -/

lemma ft_T_mul_q (q w : K⸨X⸩) (m : ℕ) : falseThetaT q (w * q) m = q ^ m * falseThetaT q w m := by
  simp only [falseThetaT]
  ring

lemma ft_T_succ {q : K⸨X⸩} (hq : Valued.v q ≤ exp (-1)) (w : K⸨X⸩) (m : ℕ) :
    falseThetaT q w (m + 1) * (1 + q ^ (m + 1)) = -(w * q) * (q ^ m * falseThetaT q w m) := by
  have h1 := ft_negq_poch_ne hq m
  have h2 := ft_negq_poch_ne hq (m + 1)
  simp only [falseThetaT] at *
  simp only [qPochhammer_succ'] at h2 ⊢
  rw [show (1 : K⸨X⸩) - -q * q ^ m = 1 + q ^ (m + 1) by ring] at h2 ⊢
  have h3 : 1 + q ^ (m + 1) ≠ 0 := right_ne_zero_of_mul h2
  rw [show (m + 1 + 1).choose 2 = (m + 1).choose 2 + m + 1 by
    rw [Nat.choose_succ_succ' (m + 1), Nat.choose_one_right]; ring]
  field_simp
  ring

/-- `f(w) = 2 − (1 + wq) f(wq)` for `v(w) ≤ 1`. -/
lemma ft_fe_T {q : K⸨X⸩} (hq : Valued.v q ≤ exp (-1)) {w : K⸨X⸩} (hw : Valued.v w ≤ 1) :
    ∑' m, falseThetaT q w m = 2 - (1 + w * q) * ∑' m, falseThetaT q (w * q) m := by
  have hs1 := (ft_summable_T hq hw).hasSum
  have hs2 := (ft_summable_T hq (ft_v_mul_q hq hw)).hasSum
  have H : HasSum (fun m ↦ falseThetaT q w m * (1 + q ^ m))
      (∑' m, falseThetaT q w m + ∑' m, falseThetaT q (w * q) m) := by
    refine (hs1.add hs2).congr_fun fun m ↦ ?_
    simp only [ft_T_mul_q]
    ring
  have H1 := (hasSum_nat_add_iff' 1).2 H
  have H2 : HasSum (fun m ↦ falseThetaT q w (m + 1) * (1 + q ^ (m + 1)))
      (-(w * q) * ∑' m, falseThetaT q (w * q) m) := by
    refine (hs2.mul_left (-(w * q))).congr_fun fun m ↦ ?_
    simp only [ft_T_succ hq, ft_T_mul_q]
  have h0 : ∑ i ∈ range 1, falseThetaT q w i * (1 + q ^ i) = 2 := by
    simp [falseThetaT, qPochhammer_zero]
    norm_num
  have := H1.unique H2
  rw [h0] at this
  linear_combination this

lemma ft_U_succ {q : K⸨X⸩} (hq : Valued.v q ≤ exp (-1)) (w : K⸨X⸩) (n : ℕ) :
    falseThetaU q w (n + 1) * (1 + q ^ (n + 1)) =
      falseThetaU q w n * (w * q ^ (3 * n + 2) * (1 + w * q * q ^ n)) := by
  have h1 := ft_negq_poch_ne hq n
  have h2 := ft_negq_poch_ne hq (n + 1)
  simp only [falseThetaU] at *
  simp only [qPochhammer_succ'] at h2 ⊢
  rw [show (1 : K⸨X⸩) - -q * q ^ n = 1 + q ^ (n + 1) by ring] at h2 ⊢
  have h3 : 1 + q ^ (n + 1) ≠ 0 := right_ne_zero_of_mul h2
  rw [show (n + 1 + 1).choose 2 + (n + 1) ^ 2 =
    (n + 1).choose 2 + n ^ 2 + (3 * n + 2) by
    rw [Nat.choose_succ_succ' (n + 1), Nat.choose_one_right]; ring]
  field_simp
  ring

lemma ft_R_tel {q : K⸨X⸩} (hq : Valued.v q ≤ exp (-1)) (w : K⸨X⸩) (n : ℕ) :
    falseThetaR q w n + (1 + w * q) * falseThetaR q (w * q) n =
      falseThetaU q w n * (1 + q ^ n) - falseThetaU q w (n + 1) * (1 + q ^ (n + 1)) := by
  rw [ft_U_succ hq]
  have hP : (1 + w * q) * (-(w * q * q); q)_n = (-(w * q); q)_n * (1 + w * q * q ^ n) := by
    have e1 := qPochhammer_succ (a := -(w * q)) (q := q) (n := n)
    have e2 := qPochhammer_succ' (a := -(w * q)) (q := q) (n := n)
    rw [neg_mul] at e1
    linear_combination e2 - e1
  have h1 := ft_negq_poch_ne hq n
  simp only [falseThetaR, falseThetaU]
  rw [show (1 + w * q) * ((w * q) ^ n * q ^ ((n + 1).choose 2 + n ^ 2) * (-(w * q * q); q)_n /
      (-q; q)_n * (1 - w * q * q ^ (2 * n + 1))) =
      (w * q) ^ n * q ^ ((n + 1).choose 2 + n ^ 2) * ((1 + w * q) * (-(w * q * q); q)_n) /
        (-q; q)_n * (1 - w * q * q ^ (2 * n + 1)) by ring, hP]
  field_simp
  ring

/-- `R(w) + (1 + wq) R(wq) = 2` for `v(w) ≤ 1` (the terms telescope). -/
lemma ft_fe_R {q : K⸨X⸩} (hq : Valued.v q ≤ exp (-1)) {w : K⸨X⸩} (hw : Valued.v w ≤ 1) :
    ∑' n, falseThetaR q w n + (1 + w * q) * ∑' n, falseThetaR q (w * q) n = 2 := by
  have hs1 := (ft_summable_R hq hw).hasSum
  have hs2 := (ft_summable_R hq (ft_v_mul_q hq hw)).hasSum
  set c : ℕ → K⸨X⸩ := fun n ↦ falseThetaU q w n * (1 + q ^ n)
  have hc : Summable c := by
    refine ft_summable_aux fun n ↦ ?_
    simp only [c, map_mul]
    refine (mul_le_mul' (ft_v_U hq (k := 0) (by simpa using hw) n) (Valuation.map_add_le _
      (g := 1) (by simp) (by rw [map_pow]; exact pow_le_one₀ zero_le (ft_v_q_lt hq).le))).trans
      (by rw [mul_one])
  have H := hc.hasSum.sub ((hasSum_nat_add_iff' 1).2 hc.hasSum)
  simp only [range_one, sum_singleton, sub_sub_cancel] at H
  have H2 : HasSum (fun n ↦ c n - c (n + 1))
      (∑' n, falseThetaR q w n + (1 + w * q) * ∑' n, falseThetaR q (w * q) n) :=
    (hs1.add (hs2.mul_left (1 + w * q))).congr_fun fun n ↦ (ft_R_tel hq w n).symm
  rw [H2.unique H]
  simp [c, falseThetaU, qPochhammer_zero]
  norm_num

/-! ### The identity -/

/-- `v(f(w) − R(w)) ≤ e^{−k}` if `v(w) ≤ e^{−k}`. -/
lemma ft_v_diff {q : K⸨X⸩} (hq : Valued.v q ≤ exp (-1)) {w : K⸨X⸩} {k : ℕ}
    (hw : Valued.v w ≤ exp (-(k : ℤ))) :
    Valued.v (∑' m, falseThetaT q w m - ∑' n, falseThetaR q w n) ≤ exp (-(k : ℤ)) := by
  have hw1 : Valued.v w ≤ 1 := hw.trans (by rw [← exp_zero, exp_le_exp]; omega)
  refine valuation_le_of_hasSum_exp
    ((ft_summable_T hq hw1).hasSum.sub (ft_summable_R hq hw1).hasSum) _ fun m ↦ ?_
  rcases m with _ | m
  · simp only [falseThetaT, pow_zero, zero_add, Nat.choose_succ_self, mul_one,
      qPochhammer_zero, ne_eq, one_ne_zero, not_false_eq_true, div_self, falseThetaR,
      falseThetaU, OfNat.ofNat_ne_zero, zero_pow, add_zero, mul_zero, pow_one, one_mul,
      sub_sub_cancel, map_mul]
    exact (mul_le_mul' hw (ft_v_q_lt hq).le).trans (by rw [mul_one])
  · refine (Valuation.map_sub _ _ _).trans (max_le ((ft_v_T hq hw _).trans ?_)
      ((ft_v_R hq hw _).trans ?_)) <;>
    · rw [exp_le_exp]; push_cast; nlinarith

/-- **Rogers' false theta identity**: in `K⸨X⸩`, for `v(q) < 1`,
`Σ_{m≥0} (−1)^m q^{m(m+1)/2}/(−q; q)_m = Σ_{n≥0} q^{n(3n+1)/2}(1 − q^{2n+1})`, and both
series converge. -/
theorem falseTheta {q : K⸨X⸩} (hq1 : Valued.v q < 1) :
    Summable (fun m : ℕ ↦ (-1) ^ m * q ^ (m * (m + 1) / 2) / (-q; q)_m) ∧
    Summable (fun n : ℕ ↦ q ^ (n * (3 * n + 1) / 2) * (1 - q ^ (2 * n + 1))) ∧
    ∑' m : ℕ, (-1) ^ m * q ^ (m * (m + 1) / 2) / (-q; q)_m =
      ∑' n : ℕ, q ^ (n * (3 * n + 1) / 2) * (1 - q ^ (2 * n + 1)) := by
  have hq := le_exp_neg_one_of_lt_one hq1
  have e1 : (fun m : ℕ ↦ (-1) ^ m * q ^ (m * (m + 1) / 2) / (-q; q)_m) = falseThetaT q 1 := by
    funext m
    rw [falseThetaT, Nat.choose_two_right, Nat.add_sub_cancel, mul_comm m]
  have e2 : (fun n : ℕ ↦ q ^ (n * (3 * n + 1) / 2) * (1 - q ^ (2 * n + 1))) =
      falseThetaR q 1 := by
    funext n
    have h1 := ft_negq_poch_ne hq n
    rw [falseThetaR, falseThetaU, show n * (3 * n + 1) = (n + 1) * n + n ^ 2 * 2 by ring,
      Nat.add_mul_div_right _ _ two_pos, Nat.choose_two_right, Nat.add_sub_cancel]
    simp only [one_pow, one_mul]
    field_simp
  rw [e1, e2]
  have hw1 : Valued.v (1 : K⸨X⸩) ≤ 1 := by simp
  refine ⟨ft_summable_T hq hw1, ft_summable_R hq hw1, ?_⟩
  -- `D(q^j) = −(1 + q^{j+1}) D(q^{j+1})`, so `v(D(1)) = v(D(q^k)) ≤ e^{−k}`.
  set D : K⸨X⸩ → K⸨X⸩ := fun w ↦ ∑' m, falseThetaT q w m - ∑' n, falseThetaR q w n
  have hD : ∀ k : ℕ, Valued.v (D 1) = Valued.v (D (q ^ k)) := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      have hw : Valued.v (q ^ k) ≤ 1 := by rw [map_pow]; exact pow_le_one₀ zero_le hq1.le
      have h1 := ft_fe_T hq hw
      have h2 := ft_fe_R hq hw
      have : D (q ^ k) = -(1 + q ^ k * q) * D (q ^ (k + 1)) := by
        simp only [D, pow_succ]
        linear_combination h1 - h2
      rw [ih, this, map_mul, Valuation.map_neg, Valuation.map_one_add_of_lt, one_mul]
      rw [← pow_succ, map_pow]
      exact pow_lt_one₀ zero_le hq1 (by omega)
  have hk : ∀ k : ℕ, Valued.v (D 1) ≤ exp (-(k : ℤ)) := fun k ↦ by
    rw [hD k]
    exact ft_v_diff hq (by simpa using valuation_pow_le hq k)
  by_contra hne
  have h0 : Valued.v (D 1) ≠ 0 := (map_ne_zero _).2 (sub_ne_zero.2 hne)
  obtain ⟨a, ha⟩ : ∃ a, Valued.v (D 1) = exp a := ⟨_, (exp_log h0).symm⟩
  have := hk (-a + 1).toNat
  rw [ha, exp_le_exp] at this
  omega

end QSeries.Identities
