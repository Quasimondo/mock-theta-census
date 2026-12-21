module

public import MockTheta.LemmaP39
import Mathlib.Tactic

/-!
# Theorem 72 (v76), the part about `ν`: closed form and recurrence on all of `ℤ`

For `i ∈ ℤ`, `ν_i = Σ_{j≥0} (−1)ʲq^{j²+ij}/(q;q)_j` (v76; for `i ≥ 0` the `ν_i` of v73). Here:

* (b) for `ν`: `ν_i − ν_{i+1} + q^{i+1}ν_{i+2} = 0` for every `i ∈ ℤ` (`L_nuZ`);
* (a), second statement: `ν_i = (q;q²)∞·q^{−i(i−1)/2}·Σ_k (−1)ᵏq^{k²+k}/(q;q)_{i+2k}` for every
  `i ∈ ℤ`, with `1/(q;q)_n = 0` for `n < 0` (`theorem72_a_nu`).

The proof is not v76's (which reads the coefficients off a generating function in `z`). Both sides
solve the same recurrence on `ℤ`: for the right side, `S_i = Σ_k (−1)ᵏq^{k²+k}/(q;q)_{i+2k}`
satisfies `qⁱS_i = S_{i+1} − S_{i+2}`, termwise from `1/(q;q)_n − 1/(q;q)_{n+1} =
−q^{n+1}/(q;q)_{n+1}` (true for all `n ∈ ℤ`) and the shift `k → k + 1`. They agree at `i = 0, 1`
(Lemma P37 of v73, `nu_eq`), and the recurrence determines a sequence on `ℤ` from two
consecutive values because `q ≠ 0`.

`q` is a base `Q` of the field `K⸨X⸩` with `v(Q) = exp(−d)`, `d > 0` (`IsBase`). The generating
function of (a), parts (c), (d) and the statements about `Υ` are not formalised here.
-/

open Finset Filter WithZero
open scoped QTheory LaurentSeries

@[expose] public section

namespace MockTheta.V76

open Theorem31 PropN V73

variable {K : Type*} [Field K] {Q : K⸨X⸩} {d : ℤ}

/-- `ν_i = Σ_{j≥0} (−1)ʲQ^{j²+ij}/(Q;Q)_j` for `i ∈ ℤ`. -/
noncomputable def nuZ (Q : K⸨X⸩) (i : ℤ) : K⸨X⸩ :=
  ∑' j : ℕ, (-1) ^ j * Q ^ ((j : ℤ) ^ 2 + i * j) / (Q; Q)_j

/-- `1/(Q;Q)_n`, with `1/(Q;Q)_n = 0` for `n < 0`. -/
noncomputable def invPoch (Q : K⸨X⸩) (n : ℤ) : K⸨X⸩ :=
  if 0 ≤ n then ((Q; Q)_n.toNat)⁻¹ else 0

/-- `S_i = Σ_{k∈ℤ} (−1)ᵏQ^{k²+k}/(Q;Q)_{i+2k}`. -/
noncomputable def SZ (Q : K⸨X⸩) (i : ℤ) : K⸨X⸩ :=
  ∑' k : ℤ, (-1) ^ k * Q ^ (k ^ 2 + k) * invPoch Q (i + 2 * k)

/-- `i(i−1)/2`. -/
def tri (i : ℤ) : ℤ := i * (i - 1) / 2

lemma tri_succ (i : ℤ) : tri (i + 1) = tri i + i := by
  unfold tri
  rw [show (i + 1) * (i + 1 - 1) = i * (i - 1) + 2 * i by ring]
  generalize i * (i - 1) = p
  omega

/-- A sequence on `ℤ` with `Qⁱ·E_i = E_{i+1} − E_{i+2}` that vanishes at `0` and `1` is `0`. -/
lemma rec_zero (hne : Q ≠ 0) (E : ℤ → K⸨X⸩) (h : ∀ i, Q ^ i * E i = E (i + 1) - E (i + 2))
    (h0 : E 0 = 0) (h1 : E 1 = 0) (i : ℤ) : E i = 0 := by
  have hup : ∀ n : ℕ, E n = 0 ∧ E (n + 1) = 0 := by
    intro n
    induction n with
    | zero => exact ⟨by simpa using h0, by simpa using h1⟩
    | succ n ih =>
      push_cast
      refine ⟨ih.2, ?_⟩
      have := h n
      rw [ih.1, ih.2] at this
      rw [show (n : ℤ) + 1 + 1 = n + 2 by ring]
      linear_combination this
  have hdn : ∀ n : ℕ, E (-n) = 0 ∧ E (-n + 1) = 0 := by
    intro n
    induction n with
    | zero => exact ⟨by simpa using h0, by simpa using h1⟩
    | succ n ih =>
      push_cast
      rw [show -((n : ℤ) + 1) + 1 = -n by ring]
      refine ⟨?_, ih.1⟩
      have := h (-((n : ℤ) + 1))
      rw [show -((n : ℤ) + 1) + 1 = -n by ring, show -((n : ℤ) + 1) + 2 = -n + 1 by ring,
        ih.1, ih.2, sub_zero] at this
      exact (mul_eq_zero.mp this).resolve_left (zpow_ne_zero _ hne)
  obtain ⟨n, rfl | rfl⟩ := Int.eq_nat_or_neg i
  · exact (hup n).1
  · exact (hdn n).1

section

variable (hB : IsBase Q d)
include hB

lemma invPoch_sub (n : ℤ) :
    invPoch Q n - invPoch Q (n + 1) = -Q ^ (n + 1) * invPoch Q (n + 1) := by
  rcases lt_trichotomy n (-1) with h | h | h
  · simp [invPoch, show ¬ (0 ≤ n) by omega, show ¬ (0 ≤ n + 1) by omega]
  · rw [h]
    simp [invPoch, qPochhammer_zero]
  · obtain ⟨m, rfl⟩ : ∃ m : ℕ, n = m := ⟨n.toNat, by omega⟩
    simp only [invPoch, show (0 : ℤ) ≤ m by omega, show (0 : ℤ) ≤ m + 1 by omega, ite_true]
    rw [show ((m : ℤ) + 1).toNat = m + 1 by omega, show (m : ℤ).toNat = m by omega,
      show (m : ℤ) + 1 = ((m + 1 : ℕ) : ℤ) by push_cast; ring, zpow_natCast, qPochhammer_succ']
    have h1 := hB.poch_ne_zero m
    have h2 : (1 : K⸨X⸩) - Q * Q ^ m ≠ 0 := by
      have := hB.poch_ne_zero (m + 1)
      rw [qPochhammer_succ'] at this
      exact right_ne_zero_of_mul this
    field_simp
    ring

lemma v_invPoch (n : ℤ) : Valued.v (invPoch Q n) ≤ 1 := by
  unfold invPoch
  split_ifs
  · rw [map_inv₀, hB.v_poch, inv_one]
  · simp

lemma hasSum_nuZ (i : ℤ) :
    HasSum (fun j : ℕ ↦ (-1) ^ j * Q ^ ((j : ℤ) ^ 2 + i * j) / (Q; Q)_j) (nuZ Q i) := by
  refine (hB.summable ((i - 1) ^ 2) fun j ↦ ?_).hasSum
  rw [map_div₀, map_mul, V61.v_sign_pow, one_mul, hB.v_zpow, hB.v_poch, div_one]
  have hj : (j : ℤ) - (i - 1) ^ 2 ≤ (j : ℤ) ^ 2 + i * j := by
    nlinarith [sq_nonneg ((j : ℤ) + (i - 1)), sq_nonneg (j : ℤ), sq_nonneg (i - 1)]
  exact hB.exp_le hj

/-- **Theorem 72 (b)** for `ν`: `ν_i − ν_{i+1} + Q^{i+1}ν_{i+2} = 0` for every `i ∈ ℤ`. -/
lemma L_nuZ (i : ℤ) : nuZ Q i - nuZ Q (i + 1) + Q ^ (i + 1) * nuZ Q (i + 2) = 0 := by
  have hne := hB.ne_zero
  have h0 := hasSum_nuZ hB i
  have h1 := hasSum_nuZ hB (i + 1)
  have h2 := (hasSum_nuZ hB (i + 2)).mul_left (Q ^ (i + 1))
  have hf : HasSum (fun j : ℕ ↦ (-1) ^ j * Q ^ ((j : ℤ) ^ 2 + i * j) / (Q; Q)_j -
      (-1) ^ j * Q ^ ((j : ℤ) ^ 2 + (i + 1) * j) / (Q; Q)_j) (-(Q ^ (i + 1) * nuZ Q (i + 2))) := by
    rw [← hasSum_nat_add_iff' 1]
    simp only [range_one, sum_singleton, CharP.cast_eq_zero]
    convert h2.neg using 1
    swap
    · simp
    funext n
    have e1 : Q ^ ((((n + 1 : ℕ) : ℤ)) ^ 2 + i * ((n + 1 : ℕ) : ℤ)) =
        Q ^ (i + 1) * Q ^ ((n : ℤ) ^ 2 + (i + 2) * n) := by
      rw [← zpow_add₀ hne]; congr 1; push_cast; ring
    have e2 : Q ^ ((((n + 1 : ℕ) : ℤ)) ^ 2 + (i + 1) * ((n + 1 : ℕ) : ℤ)) =
        Q ^ (i + 1) * Q ^ ((n : ℤ) ^ 2 + (i + 2) * n) * Q ^ (n + 1) := by
      rw [← zpow_natCast, ← zpow_add₀ hne, ← zpow_add₀ hne]; congr 1; push_cast; ring
    rw [e1, e2, qPochhammer_succ', pow_succ]
    have h3 := hB.poch_ne_zero n
    have h4 : (1 : K⸨X⸩) - Q * Q ^ n ≠ 0 := by
      have := hB.poch_ne_zero (n + 1)
      rw [qPochhammer_succ'] at this
      exact right_ne_zero_of_mul this
    field_simp
    ring
  have := (h0.sub h1).unique hf
  linear_combination this

lemma summable_S (i : ℤ) :
    Summable (fun k : ℤ ↦ (-1 : K⸨X⸩) ^ k * Q ^ (k ^ 2 + k) * invPoch Q (i + 2 * k)) := by
  apply NonarchimedeanAddGroup.summable_of_tendsto_cofinite_zero
  refine LaurentSeries.tendsto_zero_of_valuation_le fun D ↦ ?_
  have hd : (1 : ℤ) ≤ d := hB.1
  have hfin : {k : ℤ | d * (k ^ 2 + k) < D}.Finite := by
    refine (Set.finite_Icc (-|D| - 1) (|D| + 1)).subset fun k hk ↦ ?_
    simp only [Set.mem_ofPred_eq] at hk
    have hA := le_abs_self D
    have hk0 : 0 ≤ k ^ 2 + k := by nlinarith [sq_nonneg (2 * k + 1)]
    have hm := mul_le_mul_of_nonneg_right hd hk0
    refine ⟨?_, ?_⟩
    · by_contra hc
      push Not at hc
      nlinarith
    · by_contra hc
      push Not at hc
      nlinarith
  filter_upwards [hfin.eventually_cofinite_notMem] with k hk
  simp only [not_lt] at hk
  rw [map_mul, map_mul, map_zpow₀, Valuation.map_neg, map_one, one_zpow, one_mul, hB.v_zpow]
  refine (mul_le_of_le_one_right' (v_invPoch hB _)).trans ?_
  rw [exp_le_exp]
  exact neg_le_neg hk

lemma S_rec (i : ℤ) : Q ^ i * SZ Q i = SZ Q (i + 1) - SZ Q (i + 2) := by
  have hne := hB.ne_zero
  have h1 := (summable_S hB (i + 1)).hasSum.sub (summable_S hB (i + 2)).hasSum
  have h0 := (summable_S hB i).hasSum.mul_left (Q ^ i)
  rw [← (Equiv.addRight (1 : ℤ)).hasSum_iff] at h0
  refine h0.unique ?_
  rw [SZ, SZ]
  convert h1 using 1
  funext k
  simp only [Function.comp_apply, Equiv.coe_addRight]
  have e := invPoch_sub hB (i + 1 + 2 * k)
  rw [show i + 1 + 2 * k + 1 = i + 2 * (k + 1) by ring] at e
  have e1 : Q ^ i * Q ^ ((k + 1) ^ 2 + (k + 1)) = Q ^ (k ^ 2 + k) * Q ^ (i + 2 * (k + 1)) := by
    rw [← zpow_add₀ hne, ← zpow_add₀ hne]; ring_nf
  rw [show i + 2 + 2 * k = i + 2 * (k + 1) by ring,
    zpow_add₀ (by norm_num : (-1 : K⸨X⸩) ≠ 0), zpow_one]
  linear_combination (-(-1) ^ k * Q ^ (k ^ 2 + k)) * e +
    (-(-1) ^ k * invPoch Q (i + 2 * (k + 1))) * e1

lemma SZ_nat (b : ℕ) (hb : b ≤ 1) :
    SZ Q b = ∑' k : ℕ, (-1) ^ k * Q ^ (k ^ 2 + k) / (Q; Q)_(2 * k + b) := by
  have hs' : Summable (fun k : ℕ ↦ (-1 : K⸨X⸩) ^ k * Q ^ (k ^ 2 + k) / (Q; Q)_(2 * k + b)) :=
    hB.summable 0 fun k ↦ by
      rw [map_div₀, map_mul, V61.v_sign_pow, one_mul, hB.v_pow, hB.v_poch, div_one]
      exact hB.exp_le (by push_cast; nlinarith)
  have hpos : HasSum (fun k : ℕ ↦ (-1 : K⸨X⸩) ^ (k : ℤ) * Q ^ ((k : ℤ) ^ 2 + k) *
      invPoch Q (b + 2 * (k : ℤ))) (∑' k : ℕ, (-1) ^ k * Q ^ (k ^ 2 + k) / (Q; Q)_(2 * k + b)) := by
    convert hs'.hasSum using 1
    funext k
    rw [zpow_natCast, show (k : ℤ) ^ 2 + k = ((k ^ 2 + k : ℕ) : ℤ) by push_cast; ring,
      zpow_natCast, invPoch, ite_eq_left_of_eq_true _ _ (eq_true (by positivity)),
      show ((b : ℤ) + 2 * k).toNat = 2 * k + b by omega, div_eq_mul_inv]
  have hneg : HasSum (fun k : ℕ ↦ (-1 : K⸨X⸩) ^ (-((k : ℤ) + 1)) *
      Q ^ ((-((k : ℤ) + 1)) ^ 2 + -((k : ℤ) + 1)) * invPoch Q (b + 2 * (-((k : ℤ) + 1)))) 0 := by
    have hz : (fun k : ℕ ↦ (-1 : K⸨X⸩) ^ (-((k : ℤ) + 1)) *
        Q ^ ((-((k : ℤ) + 1)) ^ 2 + -((k : ℤ) + 1)) * invPoch Q (b + 2 * (-((k : ℤ) + 1)))) =
        fun _ ↦ 0 := by
      funext k
      rw [invPoch, ite_eq_right_of_eq_false _ _ (eq_false (by omega)), mul_zero]
    rw [hz]
    exact hasSum_zero
  have := HasSum.of_nat_of_neg_add_one
    (f := fun k : ℤ ↦ (-1 : K⸨X⸩) ^ k * Q ^ (k ^ 2 + k) * invPoch Q (b + 2 * k)) hpos hneg
  rw [add_zero] at this
  exact this.tsum_eq

omit hB in
lemma nuZ_nat (b : ℕ) : nuZ Q b = nu Q b := by
  refine tsum_congr fun j ↦ ?_
  rw [show (j : ℤ) ^ 2 + (b : ℤ) * j = ((j ^ 2 + b * j : ℕ) : ℤ) by push_cast; ring, zpow_natCast]

/-- `Q^{i(i−1)/2}·ν_i = (Q;Q²)∞·S_i` for every `i ∈ ℤ`. -/
theorem nuZ_closed (i : ℤ) : Q ^ tri i * nuZ Q i = (Q; Q ^ 2)_∞ * SZ Q i := by
  have hne := hB.ne_zero
  set c := (Q; Q ^ 2)_∞
  set E : ℤ → K⸨X⸩ := fun i ↦ Q ^ tri i * nuZ Q i - c * SZ Q i with hE
  have hrec : ∀ i, Q ^ i * E i = E (i + 1) - E (i + 2) := by
    intro i
    simp only [hE]
    have hL := L_nuZ hB i
    have hS := S_rec hB i
    have ht2 : tri (i + 2) = tri i + i + (i + 1) := by
      rw [show i + 2 = i + 1 + 1 by ring, tri_succ, tri_succ]
    rw [tri_succ, ht2, zpow_add₀ hne, zpow_add₀ hne (tri i + i), zpow_add₀ hne (tri i)]
    linear_combination (Q ^ tri i * Q ^ i) * hL - c * hS
  have hb : ∀ b : ℕ, b ≤ 1 → E b = 0 := by
    intro b hb
    simp only [hE]
    have ht : tri b = 0 := by interval_cases b <;> rfl
    rw [ht, zpow_zero, one_mul, nuZ_nat, SZ_nat hB b hb, ← nu_eq hB.v_le b hb, sub_self]
  have := rec_zero hne E hrec (by simpa using hb 0 (by omega)) (by simpa using hb 1 le_rfl) i
  simp only [hE] at this
  exact sub_eq_zero.mp this

end

/-- **Theorem 72 (a)**, second statement (v76): for every `i ∈ ℤ`,
`ν_i = (q;q²)∞·q^{−i(i−1)/2}·Σ_k (−1)ᵏq^{k²+k}/(q;q)_{i+2k}`, with `1/(q;q)_n = 0` for `n < 0`.

Scope: Laurent series over a field `K` (`X`-adic topology) in a base `Q` with `v(Q) = exp(−d)`,
`d > 0` (`IsBase`; `q = Q`); the sum over `k ∈ ℤ` (`SZ`) is an unordered sum, `i(i−1)/2` is
`tri i`; the proof is by the recurrence (b) and Lemma P37 at `i = 0, 1`, not by the generating
function; the generating-function statement of (a) for `z ≠ 0` and the analytic statement for
complex `|q| < 1` are not formalised.

[formalises: v76 Theorem 72 (a, second statement)] -/
theorem theorem72_a_nu (hB : IsBase Q d) (i : ℤ) :
    nuZ Q i = (Q; Q ^ 2)_∞ * Q ^ (-tri i) * SZ Q i := by
  have h := nuZ_closed hB i
  rw [mul_comm (Q; Q ^ 2)_∞, mul_assoc, ← h, ← mul_assoc, ← zpow_add₀ hB.ne_zero, neg_add_cancel,
    zpow_zero, one_mul]

/-- **Theorem 72 (b)** for `ν` (v76): `L(ν)_i = ν_i − ν_{i+1} + q^{i+1}ν_{i+2} = 0` for every
`i ∈ ℤ`.

Scope: Laurent series over a field `K` (`X`-adic topology) in a base `Q` with `v(Q) = exp(−d)`,
`d > 0` (`IsBase`; `q = Q`); the statement for `Υ` (which needs `β_n` for `n < −1`) is not
formalised; the analytic statement for complex `|q| < 1` is not formalised.

[formalises: v76 Theorem 72 (b, for ν)] -/
theorem theorem72_b_nu (hB : IsBase Q d) (i : ℤ) :
    nuZ Q i - nuZ Q (i + 1) + Q ^ (i + 1) * nuZ Q (i + 2) = 0 :=
  L_nuZ hB i

end MockTheta.V76
