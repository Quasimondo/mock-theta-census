module

public import MockTheta.Theorem31
public import MockTheta.ForMathlib.ValuedStrong
public import RogersRamanujan.NumberTheory.QTheory.BinomialTheorem
public import RogersRamanujan.NumberTheory.QTheory.StrongNonarchimedean
import Mathlib.Tactic

/-!
# Proposition N (v28): double sums for `f*` and `θ₄R` (N1), (N2)

With `M = (−q;q)∞`, `θ₄ = (q;q)∞/(−q;q)∞`, `f₁* = Σ (−1)ⁿ q^{n²+n}/(−q;q)ₙ`,
`f₀* = Σ (−1)ⁿ q^{n²}/(−q;q)ₙ`, `R₁ = Σ (−1)ⁿ q^{n²+n}/(q;q)ₙ`, `R₀ = Σ (−1)ⁿ q^{n²}/(q;q)ₙ` and
`Q₁(n,k) = n² + n + nk + k(k+1)/2`, `Q₀(n,k) = n² + nk + k(k+1)/2`:

* (N1) `M·f₁* = Σ_{n,k≥0} (−1)ⁿ q^{Q₁(n,k)}/(q;q)ₖ`, and the same for `f₀*` with `Q₀`;
* (N2) `M·θ₄·R₁ = Σ_{n,k≥0} (−1)^{n+k} q^{Q₁(n,k)}/(q;q)ₖ`, and the same for `R₀` with `Q₀`.

`q` is formal: the variable of the field `K⸨X⸩` of Laurent series over a field `K`, with the
`X`-adic topology; the sums are infinite sums there (the double sums over `ℕ × ℕ`, unordered).
The proof is v28's: `M/(−q;q)ₙ = (−q^{n+1};q)∞` and Euler's identity (from
AxiomMath/RogersRamanujan), then the double sum is summed over `k` first. For complex `|q| < 1`
both sides are absolutely convergent power series in `q`, so the analytic statement follows
(this step is not formalised). (N4), (N5) are in `MockTheta/PropN45.lean`, (N3) in
`MockTheta/K2N3.lean`.
-/

open Finset Filter WithZero
open scoped QTheory LaurentSeries

@[expose] public section

namespace MockTheta.PropN

open Theorem31

variable {K : Type*} [Field K]

/-! ## Valuations -/

lemma v_one_sub_lt {y : K⸨X⸩} (hy : Valued.v y < 1) : Valued.v (1 - y) = 1 := by
  rw [Valuation.map_sub_eq_of_lt_left] <;> simp [hy]

lemma v_pp_lt_one : Valued.v (pp : K⸨X⸩) < 1 := by
  rw [v_pp, ← exp_zero, exp_lt_exp]; norm_num

/-- `v((a;b)ₙ) = 1` if `v a < 1` and `v b ≤ 1`. -/
lemma v_qPoch {a b : K⸨X⸩} (ha : Valued.v a < 1) (hb : Valued.v b ≤ 1) (n : ℕ) :
    Valued.v ((a; b)_n) = 1 := by
  induction n with
  | zero => simp [qPochhammer_zero]
  | succ n ih =>
    rw [qPochhammer_succ', map_mul, ih, one_mul]
    refine v_one_sub_lt (lt_of_le_of_lt ?_ ha)
    rw [map_mul, map_pow]
    exact mul_le_of_le_one_right' (pow_le_one₀ zero_le hb)

lemma qPoch_ne_zero' {a b : K⸨X⸩} (ha : Valued.v a < 1) (hb : Valued.v b ≤ 1) (n : ℕ) :
    (a; b)_n ≠ 0 := fun h ↦ by simpa [h] using v_qPoch ha hb n

lemma v_sign {ε : K⸨X⸩} (hε : ε = 1 ∨ ε = -1) : Valued.v ε = 1 := by
  rcases hε with rfl | rfl <;> simp

lemma bInv_eq_inv {x : K⸨X⸩} (hx : x ≠ 0) : bInv x = x⁻¹ := by
  rw [IsUnit.bInv_eq_inv_unit (isUnit_iff_ne_zero.mpr hx)]
  simp

/-! ## The general double sum -/

/-- `(−εq;q)∞ · Σₙ (−1)ⁿ q^{n²+sn}/(−εq;q)ₙ = Σ_{n,k} (−1)ⁿ εᵏ q^{n²+sn+nk+k(k+1)/2}/(q;q)ₖ`,
for `ε = ±1`. -/
theorem hasSum_double {ε : K⸨X⸩} (hε : ε = 1 ∨ ε = -1) (s : ℕ) :
    HasSum (fun x : ℕ × ℕ ↦ (-1) ^ x.1 * ε ^ x.2 *
        pp ^ (x.1 ^ 2 + s * x.1 + x.1 * x.2 + (x.2 + 1).choose 2) / (pp; pp)_x.2)
      ((-ε * pp; pp)_∞ * ∑' n : ℕ, (-1) ^ n * pp ^ (n ^ 2 + s * n) / (-ε * pp; pp)_n) := by
  have hq : IsTopologicallyNilpotent (pp : K⸨X⸩) :=
    LaurentSeries.isTopologicallyNilpotent_single_one
  have hvε := v_sign hε
  have hεp : Valued.v (-ε * pp) < 1 := by
    rw [map_mul, Valuation.map_neg, hvε, one_mul]; exact v_pp_lt_one
  have hp1 : Valued.v (pp : K⸨X⸩) ≤ 1 := v_pp_lt_one.le
  set A := (-ε * pp; pp)_∞
  -- the outer series
  have hO : Summable fun n : ℕ ↦ (-1) ^ n * pp ^ (n ^ 2 + s * n) / (-ε * pp; pp)_n := by
    refine LaurentSeries.summable_of_valuation_le 0 fun n ↦ ?_
    rw [map_div₀, map_mul, map_pow, map_pow, Valuation.map_neg, map_one, one_pow, one_mul,
      v_qPoch hεp hp1, div_one, v_pp, ← exp_nsmul, exp_le_exp]
    simp only [smul_neg, nsmul_eq_mul, mul_one, add_zero, neg_le_neg_iff]
    push_cast
    nlinarith
  -- the inner sums, by Euler's identity
  have hI : ∀ n : ℕ, HasSum (fun k ↦ (-1) ^ n * ε ^ k *
        pp ^ (n ^ 2 + s * n + n * k + (k + 1).choose 2) / (pp; pp)_k)
      (A * ((-1) ^ n * pp ^ (n ^ 2 + s * n) / (-ε * pp; pp)_n)) := by
    intro n
    have hE := (hasSum_qPochhammerInf_neg (ε * pp * pp ^ n) hq).mul_left
      ((-1) ^ n * pp ^ (n ^ 2 + s * n))
    have hA : A * ((-1) ^ n * pp ^ (n ^ 2 + s * n) / (-ε * pp; pp)_n) =
        (-1) ^ n * pp ^ (n ^ 2 + s * n) * (-(ε * pp * pp ^ n); pp)_∞ := by
      rw [show A = (-ε * pp; pp)_n * (-ε * pp * pp ^ n; pp)_∞ from
        qPochhammerInf_eq_qPochhammer_mul_qPochhammerInf n hq]
      have h' : (-(ε * pp); pp)_n ≠ 0 := by simpa [neg_mul] using qPoch_ne_zero' hεp hp1 n
      rw [show -(ε * pp * pp ^ n) = -ε * pp * pp ^ n by ring]
      simp only [neg_mul] at h' ⊢
      field_simp
    rw [hA]
    convert hE using 2 with k
    have hk := qPoch_ne_zero' (v_pp_lt_one (K := K)) hp1 k
    rw [qPochhammerInfInner, bInv_eq_inv hk]
    have e : (k + 1).choose 2 = k.choose 2 + k := by
      rw [Nat.choose_succ_succ', Nat.choose_one_right, add_comm]
    rw [e]
    field_simp
    ring
  -- the double sum is summable
  have hD : Summable fun x : ℕ × ℕ ↦ (-1) ^ x.1 * ε ^ x.2 *
      pp ^ (x.1 ^ 2 + s * x.1 + x.1 * x.2 + (x.2 + 1).choose 2) / (pp; pp)_x.2 := by
    apply NonarchimedeanAddGroup.summable_of_tendsto_cofinite_zero
    refine LaurentSeries.tendsto_zero_of_valuation_le fun D ↦ ?_
    have hfin : {x : ℕ × ℕ | x.1 + x.2 < D.toNat}.Finite :=
      ((Set.finite_Iio D.toNat).prod (Set.finite_Iio D.toNat)).subset fun x hx ↦ by
        simp only [Set.mem_ofPred_eq] at hx
        simp only [Set.mem_prod, Set.mem_Iio]
        omega
    filter_upwards [hfin.eventually_cofinite_notMem] with x hx
    simp only [not_lt] at hx
    rw [map_div₀, map_mul, map_mul, map_pow, map_pow, map_pow, Valuation.map_neg, map_one, one_pow,
      one_mul, hvε, one_pow, one_mul, v_qPoch v_pp_lt_one hp1, div_one, v_pp, ← exp_nsmul,
      exp_le_exp]
    have hc : x.2 ≤ (x.2 + 1).choose 2 := by
      rw [Nat.choose_succ_succ', Nat.choose_one_right]; omega
    simp only [smul_neg, nsmul_eq_mul, mul_one, neg_le_neg_iff]
    push_cast
    have h1 : (x.1 : ℤ) ≤ (x.1 : ℤ) ^ 2 := by nlinarith
    have h2 : (x.2 : ℤ) ≤ ((x.2 + 1).choose 2 : ℕ) := by exact_mod_cast hc
    have h3 : D ≤ (D.toNat : ℤ) := Int.self_le_toNat D
    have h4 : ((D.toNat : ℕ) : ℤ) ≤ x.1 + x.2 := by exact_mod_cast hx
    nlinarith
  -- sum over `k` first
  have h1 := hD.hasSum.prod_fiberwise hI
  rw [(hO.hasSum.mul_left A).unique h1]
  exact hD.hasSum

/-! ## (N1), (N2) -/

/-- `f₁* = Σ (−1)ⁿ q^{n²+n}/(−q;q)ₙ` (`s = 1`) and `f₀* = Σ (−1)ⁿ q^{n²}/(−q;q)ₙ` (`s = 0`). -/
noncomputable def fStar (s : ℕ) : K⸨X⸩ :=
  ∑' n : ℕ, (-1) ^ n * pp ^ (n ^ 2 + s * n) / (-pp; pp)_n

/-- `R₁ = Σ (−1)ⁿ q^{n²+n}/(q;q)ₙ` (`s = 1`) and `R₀ = Σ (−1)ⁿ q^{n²}/(q;q)ₙ` (`s = 0`). -/
noncomputable def Rs (s : ℕ) : K⸨X⸩ :=
  ∑' n : ℕ, (-1) ^ n * pp ^ (n ^ 2 + s * n) / (pp; pp)_n

/-- `M = (−q;q)∞`. -/
noncomputable def Mq : K⸨X⸩ := (-pp; pp)_∞

/-- `θ₄ = (q;q)∞/(−q;q)∞`. -/
noncomputable def theta4 : K⸨X⸩ := (pp; pp)_∞ / Mq

/-- **Proposition N (N1)** (v28): `M·f₁* = Σ_{n,k≥0} (−1)ⁿ q^{Q₁(n,k)}/(q;q)ₖ` (`s = 1`), and
`M·f₀*` is the same with `Q₀` (`s = 0`), `Q_s(n,k) = n² + sn + nk + k(k+1)/2`.

Scope: Laurent series in `q` over a field `K` (`X`-adic topology), the double sum an unordered
sum over `ℕ × ℕ`; no hypotheses beyond the addendum's; the analytic statement for complex `|q| <
1` follows by absolute convergence; not formalised.

[formalises: v28 Proposition N (N1)] -/
theorem propN_N1 (s : ℕ) :
    HasSum (fun x : ℕ × ℕ ↦ (-1) ^ x.1 *
        pp ^ (x.1 ^ 2 + s * x.1 + x.1 * x.2 + (x.2 + 1).choose 2) / (pp; pp)_x.2)
      (Mq * fStar (K := K) s) := by
  simpa [Mq, fStar] using hasSum_double (K := K) (ε := 1) (Or.inl rfl) s

lemma Mq_ne_zero : (Mq : K⸨X⸩) ≠ 0 := by
  have hq : IsTopologicallyNilpotent (pp : K⸨X⸩) :=
    LaurentSeries.isTopologicallyNilpotent_single_one
  have hn : IsTopologicallyNilpotent (-pp : K⸨X⸩) := by
    refine LaurentSeries.tendsto_zero_of_valuation_le fun D ↦ ?_
    filter_upwards [eventually_ge_atTop D.toNat] with n hn
    rw [map_pow, Valuation.map_neg, v_pp, ← exp_nsmul, exp_le_exp]
    simp only [smul_neg, nsmul_eq_mul, mul_one, neg_le_neg_iff]
    omega
  exact (isUnit_qPochhammerInf (a := -pp) hn hq).ne_zero

/-- **Proposition N (N2)** (v28): `M·θ₄·R₁ = Σ_{n,k≥0} (−1)^{n+k} q^{Q₁(n,k)}/(q;q)ₖ` (`s = 1`),
and `M·θ₄·R₀` is the same with `Q₀` (`s = 0`).

Scope: Laurent series in `q` over a field `K` (`X`-adic topology), the double sum an unordered
sum over `ℕ × ℕ`; no hypotheses beyond the addendum's; the analytic statement for complex `|q| <
1` follows by absolute convergence; not formalised.

[formalises: v28 Proposition N (N2)] -/
theorem propN_N2 (s : ℕ) :
    HasSum (fun x : ℕ × ℕ ↦ (-1) ^ (x.1 + x.2) *
        pp ^ (x.1 ^ 2 + s * x.1 + x.1 * x.2 + (x.2 + 1).choose 2) / (pp; pp)_x.2)
      (Mq * theta4 * Rs (K := K) s) := by
  have h := hasSum_double (K := K) (ε := -1) (Or.inr rfl) s
  rw [show Mq * theta4 = ((pp : K⸨X⸩); pp)_∞ by
    rw [theta4, mul_div_cancel₀ _ Mq_ne_zero]]
  simp only [neg_neg, one_mul] at h
  convert h using 2 with x <;> first | rfl | rw [pow_add]

end MockTheta.PropN
