module

public import RogersRamanujan.NumberTheory.QTheory.Defs
public import Mathlib.RingTheory.LaurentSeries
public import QSeries.Identities.FalseTheta
import RogersRamanujan.NumberTheory.QTheory.Basic
import Mathlib.Topology.Algebra.InfiniteSum.Nonarchimedean
import Mathlib.Tactic

/-!
# The Rogers–Fine identity in the limit `a → ∞`, with general `b`, in formal Laurent series

In `K⸨X⸩` (any field `K`), for a base `q` with `v(q) < 1` and `b, c` with `v(b), v(c) ≤ 1`:

  `Σ_{m≥0} (−c)^m q^{m(m+1)/2}/(bq; q)_m`
  `  = Σ_{n≥0} (−c)^n q^{n(3n+1)/2} ∏_{i<n}(b − cq^{i+1}) (1 − cq^{2n+1})/(bq; q)_n`

(`hasSum_falseThetaFine`). This is the limit `a → ∞`, `t = c/a` of the Rogers–Fine identity
`Σ (aq; q)_n tⁿ/(bq; q)_n`
`  = Σ (aq; q)_n (atq/b; q)_n bⁿ tⁿ q^{n²}(1 − atq^{2n+1})/((bq; q)_n (t; q)_{n+1})`
(N. J. Fine, *Basic Hypergeometric Series and Applications*, AMS 1988, (14.1)), with
`(cq/b; q)_n bⁿ = ∏_{i<n}(b − cq^{i+1})` so that `b = 0` is allowed. The case `b = −1` is Rogers'
false theta identity `falseTheta` of `FalseTheta.lean`; for `q = p²`, `b = p`, `c = 1` it gives
`Σ (−1)^m p^{m²+m}/(p³; p²)_m = (1 − p) Σ (−1)ⁿ p^{3n²+2n}(1 + p^{2n+1})`.

Proof (as in `FalseTheta.lean`): both sides `f(c)`, `R(c)` satisfy
`E(c) = (1 − b) + (b − cq) E(cq)` (for `R` the terms telescope), and `v(f(c) − R(c)) ≤ v(c)`;
so `v(f(c) − R(c)) ≤ v(f(cq^k) − R(cq^k)) ≤ e^{−k}` for every `k`.
-/

@[expose] public section

open Finset Filter Topology WithZero
open scoped QTheory LaurentSeries

namespace QSeries.Identities

variable {K : Type*} [Field K]

attribute [local instance] nonarchimedeanRing_of_valued strongNonarchimedeanRing_of_valued

/-- `(−c)^m q^{m(m+1)/2}/(bq; q)_m`. -/
noncomputable def falseThetaFineT (q b c : K⸨X⸩) (m : ℕ) : K⸨X⸩ :=
  (-c) ^ m * q ^ (m + 1).choose 2 / (b * q; q)_m

/-- `∏_{i<n} (b − cq^{i+1})`. -/
noncomputable def falseThetaFineP (q b c : K⸨X⸩) (n : ℕ) : K⸨X⸩ :=
  ∏ i ∈ range n, (b - c * q ^ (i + 1))

/-- `(−c)^n q^{n(3n+1)/2} ∏_{i<n}(b − cq^{i+1})/(bq; q)_n`, `n(3n+1)/2 = C(n+1, 2) + n²`. -/
noncomputable def falseThetaFineU (q b c : K⸨X⸩) (n : ℕ) : K⸨X⸩ :=
  (-c) ^ n * q ^ ((n + 1).choose 2 + n ^ 2) * falseThetaFineP q b c n / (b * q; q)_n

/-- The terms of the right side: `falseThetaFineU q b c n · (1 − cq^{2n+1})`. -/
noncomputable def falseThetaFineR (q b c : K⸨X⸩) (n : ℕ) : K⸨X⸩ :=
  falseThetaFineU q b c n * (1 - c * q ^ (2 * n + 1))

section valuation

variable {q b : K⸨X⸩} (hq : Valued.v q ≤ exp (-1)) (hb : Valued.v b ≤ 1)
include hq hb

lemma ftf_v_bq : Valued.v (b * q) < 1 := by
  rw [map_mul]
  exact lt_of_le_of_lt (mul_le_of_le_one_left' hb) (ft_v_q_lt hq)

lemma ftf_v_poch (n : ℕ) : Valued.v ((b * q; q)_n) = 1 :=
  valuation_qPochhammer (ftf_v_bq hq hb) (ft_v_q_lt hq).le n

lemma ftf_poch_ne (n : ℕ) : (b * q; q)_n ≠ 0 := by
  intro h
  have := ftf_v_poch hq hb n
  rw [h, map_zero] at this
  exact zero_ne_one this

lemma ftf_v_T {c : K⸨X⸩} {k : ℕ} (hc : Valued.v c ≤ exp (-(k : ℤ))) (m : ℕ) :
    Valued.v (falseThetaFineT q b c m) ≤ exp (-(k * m + m : ℤ)) := by
  rw [falseThetaFineT, map_div₀, ftf_v_poch hq hb, div_one, map_mul]
  have h1 := ft_v_pow (x := -c) (by rwa [Valuation.map_neg]) m
  have h2 := ft_v_pow hq ((m + 1).choose 2)
  have h3 := ft_choose_ge m
  calc _ ≤ exp (m * -(k : ℤ)) * exp ((((m + 1).choose 2 : ℕ) : ℤ) * (-1)) := mul_le_mul' h1 h2
    _ ≤ _ := by
      rw [← exp_add, exp_le_exp]
      have : (m : ℤ) ≤ ((m + 1).choose 2 : ℕ) := by exact_mod_cast h3
      linarith

lemma ftf_v_P {c : K⸨X⸩} (hc : Valued.v c ≤ 1) (n : ℕ) :
    Valued.v (falseThetaFineP q b c n) ≤ 1 := by
  rw [falseThetaFineP, map_prod]
  refine prod_le_one fun i _ ↦ Valuation.map_sub_le _ hb ?_
  rw [map_mul, map_pow]
  exact mul_le_one' hc (pow_le_one₀ zero_le (ft_v_q_lt hq).le)

lemma ftf_v_U {c : K⸨X⸩} {k : ℕ} (hc : Valued.v c ≤ exp (-(k : ℤ))) (n : ℕ) :
    Valued.v (falseThetaFineU q b c n) ≤ exp (-(k * n + n : ℤ)) := by
  have hc1 : Valued.v c ≤ 1 := hc.trans (by rw [← exp_zero, exp_le_exp]; omega)
  rw [falseThetaFineU, map_div₀, ftf_v_poch hq hb, div_one, map_mul, map_mul]
  have h1 := ft_v_pow (x := -c) (a := -(k : ℤ)) (by rwa [Valuation.map_neg]) n
  have h2 := ft_v_pow hq ((n + 1).choose 2 + n ^ 2)
  have h3 := ft_choose_ge n
  calc _ ≤ exp (n * -(k : ℤ)) * exp ((((n + 1).choose 2 + n ^ 2 : ℕ) : ℤ) * (-1)) * 1 :=
        mul_le_mul' (mul_le_mul' h1 h2) (ftf_v_P hq hb hc1 n)
    _ ≤ _ := by
      rw [mul_one, ← exp_add, exp_le_exp]
      have : (n : ℤ) ≤ ((n + 1).choose 2 : ℕ) := by exact_mod_cast h3
      push_cast
      nlinarith

lemma ftf_v_R {c : K⸨X⸩} {k : ℕ} (hc : Valued.v c ≤ exp (-(k : ℤ))) (n : ℕ) :
    Valued.v (falseThetaFineR q b c n) ≤ exp (-(k * n + n : ℤ)) := by
  have hc1 : Valued.v c ≤ 1 := hc.trans (by rw [← exp_zero, exp_le_exp]; omega)
  rw [falseThetaFineR, map_mul]
  exact (mul_le_mul' (ftf_v_U hq hb hc n) (ft_v_one_sub hq hc1 (2 * n))).trans (by rw [mul_one])

lemma ftf_summable_T {c : K⸨X⸩} (hc : Valued.v c ≤ 1) : Summable (falseThetaFineT q b c) :=
  ft_summable_aux (ftf_v_T hq hb (k := 0) (by simpa using hc))

lemma ftf_summable_R {c : K⸨X⸩} (hc : Valued.v c ≤ 1) : Summable (falseThetaFineR q b c) :=
  ft_summable_aux (ftf_v_R hq hb (k := 0) (by simpa using hc))

end valuation

/-! ### The functional equations -/

lemma ftf_T_mul_q (q b c : K⸨X⸩) (m : ℕ) :
    falseThetaFineT q b (c * q) m = q ^ m * falseThetaFineT q b c m := by
  simp only [falseThetaFineT]
  ring

lemma ftf_T_succ {q b : K⸨X⸩} (hq : Valued.v q ≤ exp (-1)) (hb : Valued.v b ≤ 1) (c : K⸨X⸩)
    (m : ℕ) : falseThetaFineT q b c (m + 1) * (1 - b * q ^ (m + 1)) =
      -(c * q) * (q ^ m * falseThetaFineT q b c m) := by
  have h1 := ftf_poch_ne hq hb m
  have h2 := ftf_poch_ne hq hb (m + 1)
  simp only [falseThetaFineT] at *
  simp only [qPochhammer_succ'] at h2 ⊢
  rw [show (1 : K⸨X⸩) - b * q * q ^ m = 1 - b * q ^ (m + 1) by ring] at h2 ⊢
  have h3 : 1 - b * q ^ (m + 1) ≠ 0 := right_ne_zero_of_mul h2
  rw [show (m + 1 + 1).choose 2 = (m + 1).choose 2 + m + 1 by
    rw [Nat.choose_succ_succ' (m + 1), Nat.choose_one_right]; ring]
  field_simp
  ring

/-- `f(c) = (1 − b) + (b − cq) f(cq)` for `v(c) ≤ 1`. -/
lemma ftf_fe_T {q b : K⸨X⸩} (hq : Valued.v q ≤ exp (-1)) (hb : Valued.v b ≤ 1) {c : K⸨X⸩}
    (hc : Valued.v c ≤ 1) :
    ∑' m, falseThetaFineT q b c m =
      (1 - b) + (b - c * q) * ∑' m, falseThetaFineT q b (c * q) m := by
  have hs1 := (ftf_summable_T hq hb hc).hasSum
  have hs2 := (ftf_summable_T hq hb (ft_v_mul_q hq hc)).hasSum
  have H : HasSum (fun m ↦ falseThetaFineT q b c m * (1 - b * q ^ m))
      (∑' m, falseThetaFineT q b c m - b * ∑' m, falseThetaFineT q b (c * q) m) := by
    refine (hs1.sub (hs2.mul_left b)).congr_fun fun m ↦ ?_
    simp only [ftf_T_mul_q]
    ring
  have H1 := (hasSum_nat_add_iff' 1).2 H
  have H2 : HasSum (fun m ↦ falseThetaFineT q b c (m + 1) * (1 - b * q ^ (m + 1)))
      (-(c * q) * ∑' m, falseThetaFineT q b (c * q) m) := by
    refine (hs2.mul_left (-(c * q))).congr_fun fun m ↦ ?_
    simp only [ftf_T_succ hq hb, ftf_T_mul_q]
  have h0 : ∑ i ∈ range 1, falseThetaFineT q b c i * (1 - b * q ^ i) = 1 - b := by
    simp [falseThetaFineT, qPochhammer_zero]
  have := H1.unique H2
  rw [h0] at this
  linear_combination this

lemma ftf_P_succ (q b c : K⸨X⸩) (n : ℕ) :
    falseThetaFineP q b c (n + 1) = falseThetaFineP q b c n * (b - c * q * q ^ n) := by
  rw [falseThetaFineP, falseThetaFineP, prod_range_succ]
  ring_nf

lemma ftf_P_shift (q b c : K⸨X⸩) (n : ℕ) :
    (b - c * q) * falseThetaFineP q b (c * q) n =
      falseThetaFineP q b c n * (b - c * q * q ^ n) := by
  rw [← ftf_P_succ, falseThetaFineP, falseThetaFineP, prod_range_succ']
  simp only [zero_add, pow_one]
  rw [mul_comm]
  congr 1
  refine prod_congr rfl fun i _ ↦ ?_
  ring

lemma ftf_U_succ {q b : K⸨X⸩} (hq : Valued.v q ≤ exp (-1)) (hb : Valued.v b ≤ 1) (c : K⸨X⸩)
    (n : ℕ) : falseThetaFineU q b c (n + 1) * (1 - b * q ^ (n + 1)) =
      falseThetaFineU q b c n * (-c * q ^ (3 * n + 2) * (b - c * q * q ^ n)) := by
  have h1 := ftf_poch_ne hq hb n
  have h2 := ftf_poch_ne hq hb (n + 1)
  simp only [falseThetaFineU, ftf_P_succ] at *
  simp only [qPochhammer_succ'] at h2 ⊢
  rw [show (1 : K⸨X⸩) - b * q * q ^ n = 1 - b * q ^ (n + 1) by ring] at h2 ⊢
  have h3 : 1 - b * q ^ (n + 1) ≠ 0 := right_ne_zero_of_mul h2
  rw [show (n + 1 + 1).choose 2 + (n + 1) ^ 2 =
    (n + 1).choose 2 + n ^ 2 + (3 * n + 2) by
    rw [Nat.choose_succ_succ' (n + 1), Nat.choose_one_right]; ring]
  field_simp
  ring

lemma ftf_R_tel {q b : K⸨X⸩} (hq : Valued.v q ≤ exp (-1)) (hb : Valued.v b ≤ 1) (c : K⸨X⸩)
    (n : ℕ) : falseThetaFineR q b c n - (b - c * q) * falseThetaFineR q b (c * q) n =
      falseThetaFineU q b c n * (1 - b * q ^ n) -
        falseThetaFineU q b c (n + 1) * (1 - b * q ^ (n + 1)) := by
  rw [ftf_U_succ hq hb]
  have hP := ftf_P_shift q b c n
  have h1 := ftf_poch_ne hq hb n
  simp only [falseThetaFineR, falseThetaFineU]
  rw [show (b - c * q) * ((-(c * q)) ^ n * q ^ ((n + 1).choose 2 + n ^ 2) *
      falseThetaFineP q b (c * q) n / (b * q; q)_n * (1 - c * q * q ^ (2 * n + 1))) =
      (-(c * q)) ^ n * q ^ ((n + 1).choose 2 + n ^ 2) *
        ((b - c * q) * falseThetaFineP q b (c * q) n) / (b * q; q)_n *
          (1 - c * q * q ^ (2 * n + 1)) by ring, hP]
  field_simp
  ring

/-- `R(c) = (1 − b) + (b − cq) R(cq)` for `v(c) ≤ 1` (the terms telescope). -/
lemma ftf_fe_R {q b : K⸨X⸩} (hq : Valued.v q ≤ exp (-1)) (hb : Valued.v b ≤ 1) {c : K⸨X⸩}
    (hc : Valued.v c ≤ 1) :
    ∑' n, falseThetaFineR q b c n - (b - c * q) * ∑' n, falseThetaFineR q b (c * q) n =
      1 - b := by
  have hs1 := (ftf_summable_R hq hb hc).hasSum
  have hs2 := (ftf_summable_R hq hb (ft_v_mul_q hq hc)).hasSum
  set d : ℕ → K⸨X⸩ := fun n ↦ falseThetaFineU q b c n * (1 - b * q ^ n)
  have hd : Summable d := by
    refine ft_summable_aux fun n ↦ ?_
    simp only [d, map_mul]
    refine (mul_le_mul' (ftf_v_U hq hb (k := 0) (by simpa using hc) n) (Valuation.map_sub_le _
      (g := 1) (by simp) ?_)).trans (by rw [mul_one])
    rw [map_mul, map_pow]
    exact mul_le_one' hb (pow_le_one₀ zero_le (ft_v_q_lt hq).le)
  have H := hd.hasSum.sub ((hasSum_nat_add_iff' 1).2 hd.hasSum)
  simp only [range_one, sum_singleton, sub_sub_cancel] at H
  have H2 : HasSum (fun n ↦ d n - d (n + 1))
      (∑' n, falseThetaFineR q b c n - (b - c * q) * ∑' n, falseThetaFineR q b (c * q) n) :=
    (hs1.sub (hs2.mul_left (b - c * q))).congr_fun fun n ↦ (ftf_R_tel hq hb c n).symm
  rw [H2.unique H]
  simp [d, falseThetaFineU, falseThetaFineP, qPochhammer_zero]

/-! ### The identity -/

/-- `v(f(c) − R(c)) ≤ e^{−k}` if `v(c) ≤ e^{−k}`. -/
lemma ftf_v_diff {q b : K⸨X⸩} (hq : Valued.v q ≤ exp (-1)) (hb : Valued.v b ≤ 1) {c : K⸨X⸩}
    {k : ℕ} (hc : Valued.v c ≤ exp (-(k : ℤ))) :
    Valued.v (∑' m, falseThetaFineT q b c m - ∑' n, falseThetaFineR q b c n) ≤
      exp (-(k : ℤ)) := by
  have hc1 : Valued.v c ≤ 1 := hc.trans (by rw [← exp_zero, exp_le_exp]; omega)
  refine valuation_le_of_hasSum_exp
    ((ftf_summable_T hq hb hc1).hasSum.sub (ftf_summable_R hq hb hc1).hasSum) _ fun m ↦ ?_
  rcases m with _ | m
  · have e : falseThetaFineT q b c 0 - falseThetaFineR q b c 0 = c * q := by
      simp [falseThetaFineT, falseThetaFineR, falseThetaFineU, falseThetaFineP,
        qPochhammer_zero]
    rw [e, map_mul]
    exact (mul_le_mul' hc (ft_v_q_lt hq).le).trans (by rw [mul_one])
  · refine (Valuation.map_sub _ _ _).trans (max_le ((ftf_v_T hq hb hc _).trans ?_)
      ((ftf_v_R hq hb hc _).trans ?_)) <;>
    · rw [exp_le_exp]; push_cast; nlinarith

/-- **The Rogers–Fine identity at `a → ∞`**: in `K⸨X⸩`, for `v(q) < 1`, `v(b) ≤ 1`, `v(c) ≤ 1`,
`Σ_{m≥0} (−c)^m q^{C(m+1,2)}/(bq; q)_m`
`  = Σ_{n≥0} (−c)ⁿ q^{C(n+1,2)+n²} ∏_{i<n}(b − cq^{i+1}) (1 − cq^{2n+1})/(bq; q)_n`,
both series converging. -/
theorem hasSum_falseThetaFine {q b c : K⸨X⸩} (hq1 : Valued.v q < 1) (hb : Valued.v b ≤ 1)
    (hc : Valued.v c ≤ 1) :
    HasSum (falseThetaFineT q b c) (∑' n, falseThetaFineR q b c n) ∧
      HasSum (falseThetaFineR q b c) (∑' n, falseThetaFineR q b c n) := by
  have hq := le_exp_neg_one_of_lt_one hq1
  refine ⟨?_, (ftf_summable_R hq hb hc).hasSum⟩
  convert (ftf_summable_T hq hb hc).hasSum using 1
  -- `D(cq^j) = (b − cq^{j+1}) D(cq^{j+1})`, so `v(D(c)) ≤ v(D(cq^k)) ≤ e^{−k}`.
  set D : K⸨X⸩ → K⸨X⸩ := fun w ↦ ∑' m, falseThetaFineT q b w m - ∑' n, falseThetaFineR q b w n
  have hcq : ∀ k : ℕ, Valued.v (c * q ^ k) ≤ 1 := fun k ↦ by
    rw [map_mul, map_pow]; exact mul_le_one' hc (pow_le_one₀ zero_le hq1.le)
  have hD : ∀ k : ℕ, Valued.v (D c) ≤ Valued.v (D (c * q ^ k)) := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      have h1 := ftf_fe_T hq hb (hcq k)
      have h2 := ftf_fe_R hq hb (hcq k)
      have : D (c * q ^ k) = (b - c * q ^ k * q) * D (c * q ^ (k + 1)) := by
        simp only [D, pow_succ, ← mul_assoc]
        linear_combination h1 - h2
      refine ih.trans ?_
      rw [this, map_mul]
      refine mul_le_of_le_one_left' (Valuation.map_sub_le _ hb ?_)
      rw [map_mul]; exact mul_le_one' (hcq k) hq1.le
  have hk : ∀ k : ℕ, Valued.v (D c) ≤ exp (-(k : ℤ)) := fun k ↦ by
    refine (hD k).trans (ftf_v_diff hq hb ?_)
    rw [map_mul]
    exact (mul_le_of_le_one_left' hc).trans (valuation_pow_le hq k)
  by_contra hne
  have h0 : Valued.v (D c) ≠ 0 := (map_ne_zero _).2 (sub_ne_zero.2 (Ne.symm hne))
  obtain ⟨a, ha⟩ : ∃ a, Valued.v (D c) = exp a := ⟨_, (exp_log h0).symm⟩
  have := hk (-a + 1).toNat
  rw [ha, exp_le_exp] at this
  omega

end QSeries.Identities
