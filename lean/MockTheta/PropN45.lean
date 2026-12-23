module

public import MockTheta.LemmaP39
import RogersRamanujan.NumberTheory.QTheory.JacobiTripleProduct.Basic
import Mathlib.Tactic

/-!
# Proposition N (v28): (N4) and (N5)

Notation of `MockTheta/PropN.lean` (`q = pp`, `M = (−q;q)∞`, `θ₄ = (q;q)∞/(−q;q)∞`,
`Q_s(n,k) = n² + sn + nk + k(k+1)/2`), and `ψ₁* = Σ_{n≥0} (−1)ⁿq^{n(n+1)/2}(−q;q)ₙ`.

* (N4) with `n` over all of `ℤ`: `Σ_{n∈ℤ, k≥0} (−1)ⁿq^{Q₁(n,k)}/(q;q)ₖ
  = −θ₄·Σ_{m≥0} (−1)ᵐq^{m²+m}/(q;q)_{2m+1}` and `Σ (−1)ⁿq^{Q₀(n,k)}/(q;q)ₖ
  = θ₄·Σ_{m≥0} (−1)ᵐq^{m²+m}/(q;q)_{2m}`;
* (N5) `ψ₁* = (q²;q²)∞·Σ_{n,j≥0} (−1)ⁿq^{n(n+1)/2+2nj+2j}/((q;q)ₙ(q²;q²)ⱼ)`.

The proofs are v28's. (N4): for fixed `k`, `Σ_{n∈ℤ} (−1)ⁿq^{n² + (k+s)n}` is `0` when `k + s`
is odd (the terms `n` and `−n − k − s` cancel) and `(−1)^r q^{−r²}θ₄` when `k + s = 2r` (a
shift of Gauss's `θ₄ = Σ_{n∈ℤ} (−1)ⁿq^{n²}`, here from the Jacobi triple product of
AxiomMath/RogersRamanujan at base `q²`). (N5): `(−q;q)ₙ = (q²;q²)ₙ/(q;q)ₙ` and Euler's
`1/(q^{2n+2};q²)∞ = Σⱼ q^{(2n+2)j}/(q²;q²)ⱼ`.

Everything is in `K⸨X⸩` with the `X`-adic topology; the double sums are unordered sums over
`ℤ × ℕ` and `ℕ × ℕ`. (N3), with identities (I), (II) of v2, is in `MockTheta/K2N3.lean`.
-/

open Finset Filter WithZero
open scoped QTheory LaurentSeries

@[expose] public section

namespace MockTheta.PropN

open Theorem31 V73

variable {K : Type*} [Field K]

lemma isBase_pp : IsBase (pp : K⸨X⸩) 1 := ⟨one_pos, v_pp⟩

/-- `(q;q)∞ = (q;q²)∞·(q²;q²)∞`. -/
lemma qPochInf_split : ((pp : K⸨X⸩); pp)_∞ = (pp; pp ^ 2)_∞ * (pp ^ 2; pp ^ 2)_∞ := by
  have hB := isBase_pp (K := K)
  have hq := hB.isTopNil
  have hq2 := hB.isTopNil_sq
  have he : Multipliable fun k : ℕ ↦ 1 - (pp : K⸨X⸩) * pp ^ (2 * k) :=
    (multipliable_one_sub_mul_pow hq2 (a := (pp : K⸨X⸩))).congr fun k ↦ by rw [pow_mul]
  have ho : Multipliable fun k : ℕ ↦ 1 - (pp : K⸨X⸩) * pp ^ (2 * k + 1) :=
    (multipliable_one_sub_mul_pow hq2 (a := (pp : K⸨X⸩) ^ 2)).congr fun k ↦ by ring
  rw [qPochhammerInf_eq_tprod hq, qPochhammerInf_eq_tprod hq2, qPochhammerInf_eq_tprod hq2,
    ← tprod_even_mul_odd (f := fun i ↦ 1 - (pp : K⸨X⸩) * pp ^ i) he ho]
  congr 1 <;> exact tprod_congr fun i ↦ by ring

/-- `θ₄ = (q²;q²)∞(q;q²)∞²`. -/
lemma theta4_eq : (theta4 : K⸨X⸩) = (pp ^ 2; pp ^ 2)_∞ * (pp; pp ^ 2)_∞ * (pp; pp ^ 2)_∞ := by
  have e := euler_odd_gen (isBase_pp (K := K))
  rw [theta4, qPochInf_split, div_eq_iff Mq_ne_zero, Mq]
  linear_combination (-((pp : K⸨X⸩) ^ 2; pp ^ 2)_∞ * (pp; pp ^ 2)_∞) * e

lemma gauss_term (m : ℕ) :
    (-1 : K⸨X⸩) ^ m * (pp : K⸨X⸩) ^ (m ^ 2) = (-pp) ^ m * (pp ^ 2) ^ m.choose 2 := by
  rw [show m ^ 2 = m + 2 * m.choose 2 by have := V61.two_mul_choose_two m; omega, pow_add,
    neg_pow, pow_mul]
  ring

lemma neg_one_zpow_neg (r : ℤ) : (-1 : K⸨X⸩) ^ (-r) = (-1) ^ r := by
  rw [← inv_zpow', inv_neg_one]

/-- Gauss: `θ₄ = Σ_{n∈ℤ} (−1)ⁿq^{n²}`, from the Jacobi triple product at base `q²`. -/
theorem hasSum_gauss :
    HasSum (fun n : ℤ ↦ (-1 : K⸨X⸩) ^ n * (pp : K⸨X⸩) ^ (n ^ 2)) theta4 := by
  have hB := isBase_pp (K := K)
  have h := jacobi_triple_product_hasSum' (a := (pp : K⸨X⸩)) (b := pp) hB.isTopNil_sq (by ring)
  rw [theta4_eq]
  convert h using 1
  funext n
  rcases n with m | m
  · rw [Int.ofNat_eq_natCast, zpow_natCast,
      show ((m : ℤ) ^ 2) = ((m ^ 2 : ℕ) : ℤ) by push_cast; rfl,
      zpow_natCast, abPow_nat, Int.natAbs_natCast, gauss_term]
  · rw [zpow_negSucc, ← inv_pow, inv_neg_one,
      show (Int.negSucc m) ^ 2 = (((m + 1) ^ 2 : ℕ) : ℤ) by rw [Int.negSucc_eq]; push_cast; ring,
      zpow_natCast, gauss_term]
    rfl

/-- `Σ_{n∈ℤ} (−1)ⁿq^{n²+2rn} = (−1)^r q^{−r²}θ₄`. -/
lemma hasSum_even (r : ℤ) :
    HasSum (fun n : ℤ ↦ (-1 : K⸨X⸩) ^ n * (pp : K⸨X⸩) ^ (n ^ 2 + 2 * r * n))
      ((-1) ^ r * pp ^ (-r ^ 2) * theta4) := by
  rw [← (Equiv.addRight (-r)).hasSum_iff]
  convert (hasSum_gauss (K := K)).mul_left ((-1 : K⸨X⸩) ^ r * pp ^ (-r ^ 2)) using 1
  funext n
  simp only [Function.comp_apply, Equiv.coe_addRight]
  rw [show (n + -r) ^ 2 + 2 * r * (n + -r) = n ^ 2 + -r ^ 2 by ring,
    zpow_add₀ pp_ne_zero, zpow_add₀ (by norm_num : (-1 : K⸨X⸩) ≠ 0), neg_one_zpow_neg]
  ring

/-- `Σ_{n∈ℤ} (−1)ⁿq^{n²+n} = 0`: the terms `n` and `−n − 1` cancel. -/
lemma hasSum_odd0 : HasSum (fun n : ℤ ↦ (-1 : K⸨X⸩) ^ n * (pp : K⸨X⸩) ^ (n ^ 2 + n)) 0 := by
  set g : ℕ → K⸨X⸩ := fun n ↦ (-1) ^ n * (pp : K⸨X⸩) ^ (n ^ 2 + n) with hg
  have hs : Summable g := by
    refine LaurentSeries.summable_of_valuation_le 0 fun n ↦ ?_
    rw [hg]
    dsimp only
    rw [map_mul, V61.v_sign_pow, one_mul, v_pp_pow, exp_le_exp]
    push_cast
    nlinarith
  have h1 : HasSum (fun n : ℕ ↦ (-1 : K⸨X⸩) ^ (n : ℤ) * (pp : K⸨X⸩) ^ ((n : ℤ) ^ 2 + n))
      (∑' n, g n) := by
    convert hs.hasSum using 1
    funext n
    rw [zpow_natCast, show ((n : ℤ) ^ 2 + n) = ((n ^ 2 + n : ℕ) : ℤ) by push_cast; ring,
      zpow_natCast]
  have h2 : HasSum (fun n : ℕ ↦ (-1 : K⸨X⸩) ^ (-((n : ℤ) + 1)) *
      (pp : K⸨X⸩) ^ ((-((n : ℤ) + 1)) ^ 2 + -((n : ℤ) + 1))) (-∑' n, g n) := by
    convert hs.hasSum.neg using 1
    funext n
    rw [neg_one_zpow_neg, show (-((n : ℤ) + 1)) ^ 2 + -((n : ℤ) + 1) = ((n ^ 2 + n : ℕ) : ℤ) by
      push_cast; ring, zpow_natCast, show (n : ℤ) + 1 = ((n + 1 : ℕ) : ℤ) by push_cast; ring,
      zpow_natCast, hg, pow_succ]
    ring
  simpa using HasSum.of_nat_of_neg_add_one
    (f := fun n : ℤ ↦ (-1 : K⸨X⸩) ^ n * (pp : K⸨X⸩) ^ (n ^ 2 + n)) h1 h2

/-- `Σ_{n∈ℤ} (−1)ⁿq^{n²+(2r+1)n} = 0`. -/
lemma hasSum_odd (r : ℤ) :
    HasSum (fun n : ℤ ↦ (-1 : K⸨X⸩) ^ n * (pp : K⸨X⸩) ^ (n ^ 2 + (2 * r + 1) * n)) 0 := by
  rw [← (Equiv.addRight (-r)).hasSum_iff]
  have h := (hasSum_odd0 (K := K)).mul_left ((-1 : K⸨X⸩) ^ r * pp ^ (-r ^ 2 - r))
  rw [mul_zero] at h
  convert h using 1
  funext n
  simp only [Function.comp_apply, Equiv.coe_addRight]
  rw [show (n + -r) ^ 2 + (2 * r + 1) * (n + -r) = (n ^ 2 + n) + (-r ^ 2 - r) by ring,
    zpow_add₀ pp_ne_zero, zpow_add₀ (by norm_num : (-1 : K⸨X⸩) ≠ 0), neg_one_zpow_neg]
  ring

/-! ## (N4) -/

/-- The terms `(−1)ⁿq^{Q_s(n,k)}/(q;q)ₖ` of (N4), `n ∈ ℤ`, `k ∈ ℕ`. -/
noncomputable def termN4 (s : ℕ) (x : ℤ × ℕ) : K⸨X⸩ :=
  (-1) ^ x.1 * (pp : K⸨X⸩) ^ (x.1 ^ 2 + s * x.1 + x.1 * x.2 + ((x.2 + 1).choose 2 : ℕ)) /
    (pp; pp)_x.2

lemma summable_termN4 (s : ℕ) (hs : s ≤ 1) : Summable (termN4 (K := K) s) := by
  apply NonarchimedeanAddGroup.summable_of_tendsto_cofinite_zero
  refine LaurentSeries.tendsto_zero_of_valuation_le fun D ↦ ?_
  set T : ℕ := D.toNat with hT
  have hfin :
      {x : ℤ × ℕ | x.1 ^ 2 + s * x.1 + x.1 * x.2 + ((x.2 + 1).choose 2 : ℕ) < D}.Finite := by
    refine ((Set.finite_Icc (-(4 * T + 4 : ℤ)) (4 * T + 4)).prod
      (Set.finite_Iio (4 * T + 4))).subset fun x hx ↦ ?_
    simp only [Set.mem_ofPred_eq] at hx
    simp only [Set.mem_prod, Set.mem_Icc, Set.mem_Iio]
    have hc : (2 * ((x.2 + 1).choose 2 : ℕ) : ℤ) = (x.2 : ℤ) ^ 2 + x.2 := by
      exact_mod_cast two_mul_choose_two_succ x.2
    have hD : D ≤ (T : ℤ) := Int.self_le_toNat D
    have hs0 : (0 : ℤ) ≤ s := by positivity
    have hs1 : (s : ℤ) ≤ 1 := by exact_mod_cast hs
    have hk0 : (0 : ℤ) ≤ x.2 := by positivity
    set n := x.1
    set k : ℤ := (x.2 : ℤ)
    have h4 : (2 * n + k + s) ^ 2 + k ^ 2 ≤ 4 * T + 1 := by nlinarith
    have hk : k ≤ 4 * T + 1 := by nlinarith
    have hy1 : 2 * n + k + s ≤ 4 * T + 1 := by nlinarith
    have hy2 : -(4 * T + 1 : ℤ) ≤ 2 * n + k + s := by nlinarith
    refine ⟨⟨by omega, by omega⟩, ?_⟩
    have : (x.2 : ℤ) < 4 * T + 4 := by omega
    exact_mod_cast this
  filter_upwards [hfin.eventually_cofinite_notMem] with x hx
  simp only [not_lt] at hx
  rw [termN4, map_div₀, map_mul, map_zpow₀, Valuation.map_neg, map_one, one_zpow, one_mul,
    V61.v_pp_zpow, v_qPoch v_pp_lt_one v_pp_lt_one.le, div_one, exp_le_exp]
  exact neg_le_neg hx

lemma hasSum_fiber_even (s k : ℕ) (r : ℤ) (h : (k : ℤ) + s = 2 * r) :
    HasSum (fun n : ℤ ↦ termN4 (K := K) s (n, k))
      ((-1) ^ r * pp ^ (-r ^ 2) * theta4 * (pp ^ (((k + 1).choose 2 : ℕ) : ℤ) / (pp; pp)_k)) := by
  convert (hasSum_even (K := K) r).mul_right
    ((pp : K⸨X⸩) ^ (((k + 1).choose 2 : ℕ) : ℤ) / (pp; pp)_k) using 1
  funext n
  simp only [termN4]
  rw [show n ^ 2 + (s : ℤ) * n + n * k + (((k + 1).choose 2 : ℕ) : ℤ) =
      (n ^ 2 + 2 * r * n) + (((k + 1).choose 2 : ℕ) : ℤ) by linear_combination n * h,
    zpow_add₀ pp_ne_zero]
  ring

lemma hasSum_fiber_odd (s k : ℕ) (r : ℤ) (h : (k : ℤ) + s = 2 * r + 1) :
    HasSum (fun n : ℤ ↦ termN4 (K := K) s (n, k)) 0 := by
  have h0 := (hasSum_odd (K := K) r).mul_right
    ((pp : K⸨X⸩) ^ (((k + 1).choose 2 : ℕ) : ℤ) / (pp; pp)_k)
  rw [zero_mul] at h0
  convert h0 using 1
  funext n
  simp only [termN4]
  rw [show n ^ 2 + (s : ℤ) * n + n * k + (((k + 1).choose 2 : ℕ) : ℤ) =
      (n ^ 2 + (2 * r + 1) * n) + (((k + 1).choose 2 : ℕ) : ℤ) by linear_combination n * h,
    zpow_add₀ pp_ne_zero]
  ring

/-- Summing (N4) by columns: if the columns `k` of one parity vanish and those of the other
parity are `c·a_m`, the double sum is `c·Σ a_m`. -/
lemma hasSum_N4_of_fibers (s : ℕ) (hs : s ≤ 1) (e : ℕ) (he : e ≤ 1) (c : K⸨X⸩) (a : ℕ → K⸨X⸩)
    (h0 : ∀ m, HasSum (fun n : ℤ ↦ termN4 (K := K) s (n, 2 * m + (1 - e))) 0)
    (h1 : ∀ m, HasSum (fun n : ℤ ↦ termN4 (K := K) s (n, 2 * m + e)) (c * a m)) :
    HasSum (termN4 (K := K) s) (c * ∑' m, a m) := by
  have hS := summable_termN4 (K := K) s hs
  have hS' : HasSum (fun y : ℕ × ℤ ↦ termN4 (K := K) s (y.2, y.1)) (∑' x, termN4 s x) :=
    (Equiv.prodComm ℕ ℤ).hasSum_iff.mpr hS.hasSum
  set row : ℕ → K⸨X⸩ := fun k ↦ ∑' n : ℤ, termN4 (K := K) s (n, k) with hrow
  have hr := hS'.prod_fiberwise fun k ↦ (hS'.summable.prod_factor k).hasSum
  have hsum : Summable row := hr.summable
  have hA : HasSum (fun m ↦ row (2 * m + (1 - e))) 0 := by
    have hz : (fun m ↦ row (2 * m + (1 - e))) = fun _ ↦ 0 := funext fun m ↦ (h0 m).tsum_eq
    rw [hz]
    exact hasSum_zero
  have hB' : Summable fun m ↦ row (2 * m + e) :=
    hsum.comp_injective fun a b hab ↦ by omega
  have hval : ∑' m, row (2 * m + e) = c * ∑' m, a m := by
    rw [← tsum_mul_left]
    exact tsum_congr fun m ↦ (h1 m).tsum_eq
  have h2 : HasSum row (c * ∑' m, a m) := by
    rcases Nat.le_one_iff_eq_zero_or_eq_one.mp he with rfl | rfl
    · have h := HasSum.even_add_odd (f := row) hB'.hasSum hA
      rwa [add_zero, hval] at h
    · have h := HasSum.even_add_odd (f := row) hA hB'.hasSum
      rwa [zero_add, hval] at h
  rw [← hr.unique h2]
  exact hS.hasSum

lemma choose_N4 (m : ℕ) : (2 * m + 1 + 1).choose 2 = (m ^ 2 + m) + (m + 1) ^ 2 := by
  have := two_mul_choose_two_succ (2 * m + 1)
  ring_nf at this ⊢
  linarith

lemma choose_N4' (m : ℕ) : (2 * m + 1).choose 2 = (m ^ 2 + m) + m ^ 2 := by
  have := V61.two_mul_choose_two (2 * m + 1)
  ring_nf at this ⊢
  linarith

/-- **Proposition N (N4)** (v28): with `n` over all of `ℤ`,
`Σ_{n∈ℤ, k≥0} (−1)ⁿq^{Q₁(n,k)}/(q;q)ₖ = −θ₄·Σ_{m≥0} (−1)ᵐq^{m²+m}/(q;q)_{2m+1}` and
`Σ_{n∈ℤ, k≥0} (−1)ⁿq^{Q₀(n,k)}/(q;q)ₖ = θ₄·Σ_{m≥0} (−1)ᵐq^{m²+m}/(q;q)_{2m}`.

Scope: Laurent series in `q` over a field `K` (`X`-adic topology); the double sums are unordered
sums over `ℤ × ℕ`, with the exponent `Q_s(n,k)` in `ℤ`; `θ₄ = (q;q)∞/(−q;q)∞` (`theta4`), and
the sum `θ₄ = Σ (−1)ⁿq^{n²}` is proved here (`hasSum_gauss`); no hypotheses beyond the
addendum's; the analytic statement for complex `|q| < 1` follows by absolute convergence; not
formalised.

[formalises: v28 Proposition N (N4)] -/
theorem propN_N4 :
    HasSum (termN4 (K := K) 1)
      (-theta4 * ∑' m : ℕ, (-1) ^ m * (pp : K⸨X⸩) ^ (m ^ 2 + m) / (pp; pp)_(2 * m + 1)) ∧
    HasSum (termN4 (K := K) 0)
      (theta4 * ∑' m : ℕ, (-1) ^ m * (pp : K⸨X⸩) ^ (m ^ 2 + m) / (pp; pp)_(2 * m)) := by
  have hp := pp_ne_zero (K := K)
  constructor
  · refine hasSum_N4_of_fibers 1 le_rfl 1 le_rfl _ _ (fun m ↦ ?_) (fun m ↦ ?_)
    · exact hasSum_fiber_odd 1 (2 * m + (1 - 1)) m (by push_cast; ring)
    · convert hasSum_fiber_even (K := K) 1 (2 * m + 1) (m + 1) (by push_cast; ring) using 1
      rw [choose_N4, Nat.cast_add, zpow_add₀ hp, zpow_natCast, zpow_natCast,
        show -((m : ℤ) + 1) ^ 2 = -(((m + 1) ^ 2 : ℕ) : ℤ) by push_cast; ring, zpow_neg,
        zpow_natCast, show (m : ℤ) + 1 = ((m + 1 : ℕ) : ℤ) by push_cast; ring, zpow_natCast,
        pow_succ]
      have := qPoch_ne_zero' (v_pp_lt_one (K := K)) v_pp_lt_one.le (2 * m + 1)
      field_simp
      ring
  · refine hasSum_N4_of_fibers 0 zero_le_one 0 zero_le_one _ _ (fun m ↦ ?_) (fun m ↦ ?_)
    · exact hasSum_fiber_odd 0 (2 * m + (1 - 0)) m (by push_cast; ring)
    · convert hasSum_fiber_even (K := K) 0 (2 * m + 0) m (by push_cast; ring) using 1
      rw [add_zero, choose_N4', Nat.cast_add, zpow_add₀ hp, zpow_natCast, zpow_natCast,
        show -(m : ℤ) ^ 2 = -((m ^ 2 : ℕ) : ℤ) by push_cast; ring, zpow_neg, zpow_natCast]
      have := qPoch_ne_zero' (v_pp_lt_one (K := K)) v_pp_lt_one.le (2 * m)
      field_simp

/-! ## (N5) -/

/-- `ψ₁* = Σ_{n≥0} (−1)ⁿq^{n(n+1)/2}(−q;q)ₙ`. -/
noncomputable def psiStar1 : K⸨X⸩ :=
  ∑' n : ℕ, (-1) ^ n * (pp : K⸨X⸩) ^ ((n + 1).choose 2) * (-pp; pp)_n

/-- The terms `(−1)ⁿq^{n(n+1)/2+2nj+2j}/((q;q)ₙ(q²;q²)ⱼ)` of (N5). -/
noncomputable def termN5 (x : ℕ × ℕ) : K⸨X⸩ :=
  (-1) ^ x.1 * (pp : K⸨X⸩) ^ ((x.1 + 1).choose 2 + 2 * x.1 * x.2 + 2 * x.2) /
    ((pp; pp)_x.1 * (pp ^ 2; pp ^ 2)_x.2)

/-- **Proposition N (N5)** (v28):
`ψ₁* = (q²;q²)∞·Σ_{n,j≥0} (−1)ⁿq^{n(n+1)/2+2nj+2j}/((q;q)ₙ(q²;q²)ⱼ)`.

Scope: Laurent series in `q` over a field `K` (`X`-adic topology); the double sum is an
unordered sum over `ℕ × ℕ` (`termN5`), summable; no hypotheses beyond the addendum's; the
analytic statement for complex `|q| < 1` follows by absolute convergence; not formalised.

[formalises: v28 Proposition N (N5)] -/
theorem propN_N5 :
    Summable (termN5 (K := K)) ∧ psiStar1 (K := K) = (pp ^ 2; pp ^ 2)_∞ * ∑' x, termN5 x := by
  have hB := isBase_pp (K := K)
  have hq2 := hB.isTopNil_sq
  have hv2 := v_sq_lt_one hB.v_le
  have hP : ∀ m, ((pp : K⸨X⸩) ^ 2; pp ^ 2)_m ≠ 0 := qPoch_ne_zero' hv2 hv2.le
  have hO : ∀ m, ((pp : K⸨X⸩); pp)_m ≠ 0 := qPoch_ne_zero' v_pp_lt_one v_pp_lt_one.le
  have hc : ((pp : K⸨X⸩) ^ 2; pp ^ 2)_∞ ≠ 0 := (isUnit_qPochhammerInf hq2 hq2).ne_zero
  have hD : Summable (termN5 (K := K)) := by
    apply NonarchimedeanAddGroup.summable_of_tendsto_cofinite_zero
    refine LaurentSeries.tendsto_zero_of_valuation_le fun D ↦ ?_
    have hfin : {x : ℕ × ℕ | x.1 + x.2 < D.toNat}.Finite :=
      ((Set.finite_Iio D.toNat).prod (Set.finite_Iio D.toNat)).subset fun x hx ↦ by
        simp only [Set.mem_ofPred_eq] at hx
        simp only [Set.mem_prod, Set.mem_Iio]
        omega
    filter_upwards [hfin.eventually_cofinite_notMem] with x hx
    simp only [not_lt] at hx
    rw [termN5, map_div₀, map_mul, map_mul, V61.v_sign_pow, one_mul, v_pp_pow,
      v_qPoch hv2 hv2.le, v_qPoch v_pp_lt_one v_pp_lt_one.le, mul_one, div_one, exp_le_exp]
    have h3 : D ≤ (D.toNat : ℤ) := Int.self_le_toNat D
    have h4 : ((D.toNat : ℕ) : ℤ) ≤ x.1 + x.2 := by exact_mod_cast hx
    have h5 : x.1 ≤ (x.1 + 1).choose 2 := by
      rw [Nat.choose_succ_succ', Nat.choose_one_right]; omega
    have h6 : ((x.1 : ℕ) : ℤ) ≤ (((x.1 + 1).choose 2 : ℕ) : ℤ) := by exact_mod_cast h5
    push_cast
    nlinarith
  have hrow : ∀ n : ℕ, HasSum (fun j ↦ termN5 (K := K) (n, j))
      ((-1) ^ n * (pp : K⸨X⸩) ^ ((n + 1).choose 2) * (-pp; pp)_n / (pp ^ 2; pp ^ 2)_∞) := by
    intro n
    have ha : IsTopologicallyNilpotent ((pp : K⸨X⸩) ^ 2 * (pp ^ 2) ^ n) := by
      refine isTopNil_of_v ?_
      rw [← pow_mul, ← pow_add, v_pp_pow, exp_le_exp]
      push_cast
      omega
    have hT : ((pp : K⸨X⸩) ^ 2 * (pp ^ 2) ^ n; pp ^ 2)_∞ ≠ 0 :=
      (isUnit_qPochhammerInf ha hq2).ne_zero
    have hE := (hasSum_bInv_qPochhammerInf _ _ ha hq2).mul_left
      ((-1) ^ n * (pp : K⸨X⸩) ^ ((n + 1).choose 2) / (pp; pp)_n)
    rw [bInv_eq_inv hT] at hE
    rw [qPochhammerInf_eq_qPochhammer_mul_qPochhammerInf n hq2, qPoch_sq_split]
    convert hE using 1
    · funext j
      rw [termN5, bInv_eq_inv (hP j)]
      dsimp only
      rw [show ((pp : K⸨X⸩) ^ 2 * (pp ^ 2) ^ n) ^ j = pp ^ (2 * n * j + 2 * j) by ring,
        add_assoc, pow_add]
      have := hO n
      have := hP j
      field_simp
    · have := hO n
      have := hP n
      have h2 : ((-pp : K⸨X⸩); pp)_n ≠ 0 := by
        intro h; apply hP n; rw [qPoch_sq_split, h, mul_zero]
      field_simp
  refine ⟨hD, ?_⟩
  have h1 := hD.hasSum.prod_fiberwise hrow
  rw [← h1.tsum_eq, tsum_div_const, psiStar1, mul_div_cancel₀ _ hc]

end MockTheta.PropN
