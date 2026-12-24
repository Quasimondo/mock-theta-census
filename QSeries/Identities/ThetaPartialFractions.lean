module

public import QSeries.Identities.JacobiTheta
public import QSeries.Identities.FalseTheta
public import QSeries.Identities.QPochhammerSplit
public import RogersRamanujan.NumberTheory.QTheory.JacobiTriangular
import Mathlib.Topology.Algebra.InfiniteSum.Nonarchimedean
import Mathlib.Tactic

/-!
# The partial fraction expansion of `1/j(z; q)` in formal Laurent series

In `K⸨X⸩` (any field `K`), for a base `q ≠ 0` with `v(q) < 1` and `z` with `v(z) = 1`, `z ≠ 1`:

  `Σ_{n∈ℤ} (−1)ⁿ q^{n(n+1)/2}/(1 − zqⁿ) = (q; q)∞²/((z; q)∞ (q/z; q)∞)`

(`hasSum_inv_theta`; the case `b = aq` of Ramanujan's `₁ψ₁`, see e.g. B. C. Berndt,
*Ramanujan's Notebooks* III, Entry 17.(ii), or Gasper–Rahman (5.2.1)). At `z = −1`
(`2 ≠ 0`) it gives `Σ_{n∈ℤ} (−1)ⁿ q^{n(n+1)/2}/(1 + qⁿ) = (q; q)∞²/(2(−q; q)∞²)`
(`hasSum_inv_theta_neg_one`) and, with `θ₄(q) = Σ (−1)ⁿ q^{n²} = (q; q)∞/(−q; q)∞`, the Lambert
form `1 + 4 Σ_{n≥1} (−1)ⁿ q^{n(n+1)/2}/(1 + qⁿ) = θ₄(q)²` (`hasSum_theta4_sq_lambert`).

Proof (no `₁ψ₁` and no function theory). Let `θ_m = (−1)^m q^{m(m−1)/2}`, so that
`j(z; q) = Σ θ_m z^m = (q; q)∞(z; q)∞(q/z; q)∞` (Jacobi's triple product), and
`t_j = Σ_{m ≤ j} θ_m`. Then `v(t_j) ≤ v(q)^{j(j−1)/2}` (for `j > 0` because `Σ θ_m = j(1; q) = 0`),
and the family `t_j q^{n² + nj} z^{n+j}` over `ℤ²` is summable. Summed over `j` first, with
`(1 − w)Σ t_j w^j = j(w; q)` and `j(zqⁿ; q) = (−1)ⁿ z^{−n} q^{−n(n−1)/2} j(z; q)`, it gives
`j(z; q) Σ_n (−1)ⁿ q^{n(n+1)/2}/(1 − zqⁿ)`. Summed along `n + j = N`, it gives
`z^N Σ_n t_{N−n} q^{nN}`; for `N ≠ 0` this sum `c` satisfies `c = q^{−N} c` because
`j(q^{−N}; q) = 0`, and for `N = 0` it is `Σ_n t_n = −Σ_n n θ_n = (q; q)∞³` by Abel summation and
Jacobi's identity `(q; q)∞³ = Σ (−1)^k (2k + 1) q^{k(k+1)/2}`.
-/

@[expose] public section

open Finset Filter Topology WithZero
open scoped QTheory LaurentSeries

namespace QSeries.Identities

variable {K : Type*} [Field K]

attribute [local instance] nonarchimedeanRing_of_valued strongNonarchimedeanRing_of_valued

/-! ### Integer facts and filters -/

theorem zChoose2_ge_abs (n : ℤ) : |n| - 1 ≤ zChoose2 n := by
  have h := zChoose2_mul_two n
  rcases abs_cases n with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · rw [h1]
    by_cases h3 : n ≤ 1
    · interval_cases n <;> omega
    · nlinarith [mul_nonneg (show (0 : ℤ) ≤ n - 1 by omega) (show (0 : ℤ) ≤ n - 2 by omega)]
  · nlinarith

theorem zTri_neg (n : ℤ) : zTri (-n) = zChoose2 n := by
  have h1 := zTri_mul_two (-n); have h2 := zChoose2_mul_two n
  have : zTri (-n) * 2 = zChoose2 n * 2 := by rw [h1, h2]; ring
  omega

theorem zTri_eq (n : ℤ) : zTri n = zChoose2 n + n := by
  have h1 := zTri_mul_two n; have h2 := zChoose2_mul_two n
  have : zTri n * 2 = (zChoose2 n + n) * 2 := by rw [h1, add_mul, h2]; ring
  omega

/-- `|x| − (|b| + 1)² ≤ x² + bx`. -/
theorem abs_sub_le_sq_add_mul (x b : ℤ) : |x| - (|b| + 1) ^ 2 ≤ x ^ 2 + b * x := by
  have h1 : -(|b| * |x|) ≤ b * x := by rw [← abs_mul]; exact neg_abs_le _
  have h2 : x ^ 2 = |x| ^ 2 := (sq_abs x).symm
  have h3 := abs_nonneg x; have h4 := abs_nonneg b
  nlinarith [sq_nonneg (|x| - (|b| + 1))]

theorem tendsto_cofinite_int {f : ℤ → ℤ} (c C : ℤ) (hc : 0 < c) (h : ∀ x, |x| ≤ c * f x + C) :
    Tendsto f cofinite atTop := by
  rw [tendsto_atTop]
  intro b
  rw [eventually_cofinite]
  refine (Set.finite_Icc (-(|c * b| + |C|)) (|c * b| + |C|)).subset fun x hx ↦ ?_
  simp only [Set.mem_ofPred_eq, not_le] at hx
  have := h x
  have h1 := le_abs_self (c * b); have h2 := le_abs_self C
  have h3 : c * f x < c * b := by nlinarith
  rw [Set.mem_Icc, ← abs_le]
  linarith

theorem tendsto_cofinite_nat {f : ℕ → ℤ} (c C : ℤ) (hc : 0 < c) (h : ∀ x : ℕ, x ≤ c * f x + C) :
    Tendsto f cofinite atTop := by
  rw [tendsto_atTop]
  intro b
  rw [eventually_cofinite]
  refine (Set.finite_Iic (|c * b| + |C|).toNat).subset fun x hx ↦ ?_
  simp only [Set.mem_ofPred_eq, not_le] at hx
  have := h x
  have h1 := le_abs_self (c * b); have h2 := le_abs_self C
  have h3 : c * f x < c * b := by nlinarith
  rw [Set.mem_Iic]
  omega

theorem tendsto_cofinite_int_prod {f : ℤ × ℤ → ℤ} (c C : ℤ) (hc : 0 < c)
    (h : ∀ x, |x.1| + |x.2| ≤ c * f x + C) : Tendsto f cofinite atTop := by
  rw [tendsto_atTop]
  intro b
  rw [eventually_cofinite]
  set B := |c * b| + |C|
  refine ((Set.finite_Icc (-B) B).prod (Set.finite_Icc (-B) B)).subset fun x hx ↦ ?_
  simp only [Set.mem_ofPred_eq, not_le] at hx
  have := h x
  have h1 := le_abs_self (c * b); have h2 := le_abs_self C
  have h3 : c * f x < c * b := by nlinarith
  have h4 := abs_nonneg x.1; have h5 := abs_nonneg x.2
  simp only [Set.mem_prod, Set.mem_Icc, ← abs_le]
  constructor <;> linarith

/-! ### Valuations -/

section Val

variable {q : K⸨X⸩} {d : ℤ}

theorem valuation_zpow_of_eq (hq : Valued.v q = exp (-d)) (E : ℤ) :
    Valued.v (q ^ E) = exp (-(d * E)) := by
  rw [map_zpow₀, hq, ← exp_zsmul, smul_eq_mul]; congr 1; ring

theorem valuation_intCast_le (n : ℤ) : Valued.v ((n : K⸨X⸩)) ≤ 1 := by
  have hn : ∀ m : ℕ, Valued.v ((m : K⸨X⸩)) ≤ 1 := by
    intro m
    induction m with
    | zero => simp
    | succ m ih =>
      push_cast
      exact (Valuation.map_add _ _ _).trans (max_le ih (by simp))
  cases n with
  | ofNat m => simpa using hn m
  | negSucc m => rw [Int.cast_negSucc, Valuation.map_neg]; exact hn _

/-- A family with `v(f x) ≤ e^{−d·E(x)}`, `d ≥ 1`, `E → ∞` along the cofinite filter, is
summable. -/
theorem summable_of_valuation_le_exp_mul {ι : Type*} {f : ι → K⸨X⸩} (hd : 1 ≤ d) (E : ι → ℤ)
    (hE : Tendsto E cofinite atTop) (hf : ∀ x, Valued.v (f x) ≤ exp (-(d * E x))) :
    Summable f := by
  apply NonarchimedeanAddGroup.summable_of_tendsto_cofinite_zero
  refine tendsto_zero_of_valuation_le fun D ↦ ?_
  filter_upwards [hE.eventually_ge_atTop (max D 0)] with x hx
  refine (hf x).trans (exp_le_exp.mpr ?_)
  have h1 := le_max_left D 0; have h2 := le_max_right D 0
  nlinarith

/-- The ultrametric bound for an infinite sum over any index type. -/
theorem valuation_le_of_hasSum' {ι : Type*} {f : ι → K⸨X⸩} {s : K⸨X⸩} (hf : HasSum f s)
    (a : ℤ) (h : ∀ i, Valued.v (f i) ≤ exp a) : Valued.v s ≤ exp a := by
  have hy : Valued.v (HahnSeries.single (-a) (1 : K) : K⸨X⸩) = exp a := by
    simpa using LaurentSeries.valuation_single_zpow K (-a)
  have hC := Valued.isClosed_closedBall (Γ₀ := ℤᵐ⁰) K⸨X⸩
    (Valued.v.restrict (HahnSeries.single (-a) (1 : K) : K⸨X⸩))
  have hmem : ∀ S : Finset ι, ∑ i ∈ S, f i ∈
      {x : K⸨X⸩ | Valued.v.restrict x ≤
        Valued.v.restrict (HahnSeries.single (-a) (1 : K) : K⸨X⸩)} := by
    intro S
    rw [Set.mem_ofPred_eq, Valuation.restrict_le_iff, hy]
    exact Valuation.map_sum_le _ fun i _ ↦ h i
  have := hC.mem_of_tendsto hf (Eventually.of_forall hmem)
  rwa [Set.mem_ofPred_eq, Valuation.restrict_le_iff, hy] at this

end Val

/-! ### `θ_m` and the partial sums `t_j` -/

/-- `θ_m = (−1)^m q^{m(m−1)/2}`: `j(z; q) = Σ θ_m z^m`. -/
noncomputable def thetaCoeff (q : K⸨X⸩) (m : ℤ) : K⸨X⸩ := (-1 : K⸨X⸩) ^ m * q ^ zChoose2 m

/-- `t_j = Σ_{m ≤ j} θ_m`. -/
noncomputable def thetaPartial (q : K⸨X⸩) (j : ℤ) : K⸨X⸩ := ∑' m : ℕ, thetaCoeff q (j - m)

section Main

variable {q : K⸨X⸩} {d : ℤ}

theorem valuation_thetaCoeff (hq : Valued.v q = exp (-d)) (m : ℤ) :
    Valued.v (thetaCoeff q m) = exp (-(d * zChoose2 m)) := by
  rw [thetaCoeff, map_mul, valuation_zpow_of_eq hq, map_zpow₀, Valuation.map_neg,
    Valuation.map_one, one_zpow, one_mul]

theorem summable_thetaCoeff_sub (hd : 1 ≤ d) (hq : Valued.v q = exp (-d)) (j : ℤ) :
    Summable fun m : ℕ ↦ thetaCoeff q (j - m) := by
  refine summable_of_valuation_le_exp_mul hd (fun m : ℕ ↦ zChoose2 (j - m))
    (tendsto_cofinite_nat 1 (|j| + 1) one_pos fun m ↦ ?_)
    fun m ↦ (valuation_thetaCoeff hq _).le
  have := zChoose2_ge_abs (j - m)
  have := abs_sub_abs_le_abs_sub (m : ℤ) j
  rw [abs_sub_comm, Nat.abs_cast] at this
  linarith

theorem thetaPartial_sub (hd : 1 ≤ d) (hq : Valued.v q = exp (-d)) (j : ℤ) :
    thetaPartial q j - thetaPartial q (j - 1) = thetaCoeff q j := by
  rw [thetaPartial, (summable_thetaCoeff_sub hd hq j).tsum_eq_zero_add, thetaPartial]
  simp only [Nat.cast_zero, sub_zero, Nat.cast_add, Nat.cast_one]
  rw [add_sub_assoc, sub_eq_zero.2 (tsum_congr fun m ↦ by ring_nf), add_zero]

/-- `(q^e; q)∞ = 0` for `e ≤ 0`. -/
theorem qPochhammerInf_zpow_nonpos (hq0 : q ≠ 0) (hq : IsTopologicallyNilpotent q) {e : ℤ}
    (he : e ≤ 0) : (q ^ e; q)_∞ = 0 := by
  rw [qPochhammerInf_eq_qPochhammer_mul_qPochhammerInf ((-e).toNat + 1) hq, qPochhammer]
  refine mul_eq_zero_of_left (Finset.prod_eq_zero (i := (-e).toNat) (by simp) ?_) _
  rw [← zpow_natCast, ← zpow_add₀ hq0, show e + ((-e).toNat : ℤ) = 0 by omega, zpow_zero,
    sub_self]

/-- `j(q^k; q) = 0` for every integer `k`. -/
theorem hasSum_thetaCoeff_zpow (hq0 : q ≠ 0) (hq : IsTopologicallyNilpotent q) (k : ℤ) :
    HasSum (fun m ↦ thetaCoeff q m * (q ^ k) ^ m) 0 := by
  have h := hasSum_jacobiJ hq0 hq (zpow_ne_zero k hq0)
  have h0 : (q; q)_∞ * (q ^ k; q)_∞ * (q / q ^ k; q)_∞ = 0 := by
    rcases le_or_gt k 0 with hk | hk
    · rw [qPochhammerInf_zpow_nonpos hq0 hq hk]; ring
    · rw [show q / q ^ k = q ^ (1 - k) by rw [zpow_sub₀ hq0, zpow_one],
        qPochhammerInf_zpow_nonpos hq0 hq (e := 1 - k) (by omega)]
      ring
  rw [h0] at h
  exact h.congr_fun fun m ↦ by rw [thetaCoeff]

theorem valuation_thetaPartial (hd : 1 ≤ d) (hq : Valued.v q = exp (-d)) (j : ℤ) :
    Valued.v (thetaPartial q j) ≤ exp (-(d * zChoose2 j)) := by
  have h2 := zChoose2_mul_two j
  rcases le_or_gt j 0 with hj | hj
  · refine valuation_le_of_hasSum' (summable_thetaCoeff_sub hd hq j).hasSum _ fun m ↦ ?_
    rw [valuation_thetaCoeff hq, exp_le_exp]
    have h3 := zChoose2_mul_two (j - m)
    have : zChoose2 j ≤ zChoose2 (j - m) := by
      have : zChoose2 j * 2 ≤ zChoose2 (j - m) * 2 := by
        rw [h2, h3]; nlinarith [(Nat.cast_nonneg m : (0 : ℤ) ≤ m)]
      omega
    nlinarith
  · have hq0 : q ≠ 0 := fun h ↦ by rw [h, map_zero] at hq; exact exp_ne_zero hq.symm
    have hnil : IsTopologicallyNilpotent q :=
      isTopologicallyNilpotent_of_valuation_le (by rw [hq, exp_le_exp]; omega)
    have h0 := hasSum_thetaCoeff_zpow hq0 hnil 0
    simp only [zpow_zero, one_zpow, mul_one] at h0
    rw [← (Equiv.subLeft j).hasSum_iff] at h0
    have hneg : Summable fun i : ℕ ↦ thetaCoeff q (j + i + 1) := by
      have hinj : Function.Injective (fun i : ℕ ↦ (-(i + 1 : ℤ))) := fun a b h ↦ by
        simp only [neg_inj] at h; exact_mod_cast (by linarith : (a : ℤ) = b)
      convert h0.summable.comp_injective hinj using 2 with i
      simp only [Function.comp_apply, Equiv.subLeft_apply]
      ring_nf
    have hsum := HasSum.of_nat_of_neg_add_one (f := fun m ↦ thetaCoeff q (Equiv.subLeft j m))
      (summable_thetaCoeff_sub hd hq j).hasSum (hneg.hasSum.congr_fun fun i ↦ by
        simp only [Equiv.subLeft_apply]; ring_nf)
    have e : thetaPartial q j = -∑' i : ℕ, thetaCoeff q (j + i + 1) := by
      rw [thetaPartial, eq_neg_iff_add_eq_zero]; exact hsum.unique h0
    rw [e, Valuation.map_neg]
    refine valuation_le_of_hasSum' hneg.hasSum _ fun i ↦ ?_
    rw [valuation_thetaCoeff hq, exp_le_exp]
    have h3 := zChoose2_mul_two (j + i + 1)
    have : zChoose2 j ≤ zChoose2 (j + i + 1) := by
      have : zChoose2 j * 2 ≤ zChoose2 (j + i + 1) * 2 := by
        rw [h2, h3]; nlinarith [(Nat.cast_nonneg i : (0 : ℤ) ≤ i)]
      omega
    nlinarith

/-! ### Summing over `j`: `(1 − w) Σ t_j w^j = j(w; q)` -/

theorem summable_thetaPartial_mul (hd : 1 ≤ d) (hq : Valued.v q = exp (-d)) {w : K⸨X⸩} {a : ℤ}
    (hw : Valued.v w = exp (-(d * a))) : Summable fun j ↦ thetaPartial q j * w ^ j := by
  refine summable_of_valuation_le_exp_mul hd (fun j ↦ zChoose2 j + a * j)
    (tendsto_cofinite_int 2 ((|2 * a - 1| + 1) ^ 2) two_pos fun j ↦ ?_) fun j ↦ ?_
  · have h1 := abs_sub_le_sq_add_mul j (2 * a - 1)
    have h2 := zChoose2_mul_two j
    nlinarith
  · rw [map_mul, map_zpow₀, hw, ← exp_zsmul, smul_eq_mul]
    calc _ ≤ exp (-(d * zChoose2 j)) * exp (j * -(d * a)) :=
          mul_le_mul_left (valuation_thetaPartial hd hq j) _
      _ = _ := by rw [← exp_add]; congr 1; ring

theorem hasSum_thetaCoeff_mul_of_partial (hd : 1 ≤ d) (hq : Valued.v q = exp (-d))
    {w : K⸨X⸩} {a : ℤ} (hw : Valued.v w = exp (-(d * a))) :
    HasSum (fun j ↦ thetaCoeff q j * w ^ j) ((1 - w) * ∑' j, thetaPartial q j * w ^ j) := by
  have hw0 : w ≠ 0 := fun h ↦ by rw [h, map_zero] at hw; exact exp_ne_zero hw.symm
  have hT := (summable_thetaPartial_mul hd hq hw).hasSum
  set T := ∑' j, thetaPartial q j * w ^ j
  have h2 : HasSum (fun j ↦ thetaPartial q (j - 1) * w ^ j) (w * T) := by
    have := (Equiv.subRight (1 : ℤ)).hasSum_iff.2 (hT.mul_left w)
    refine this.congr_fun fun j ↦ ?_
    simp only [Function.comp_apply, Equiv.subRight_apply]
    rw [zpow_sub₀ hw0, zpow_one]
    field_simp
  rw [show (1 - w) * T = T - w * T by ring]
  refine (hT.sub h2).congr_fun fun j ↦ ?_
  rw [← sub_mul, thetaPartial_sub hd hq]

/-! ### Quasi-periodicity of `j(z; q)` -/

theorem zChoose2_add (a b : ℤ) : zChoose2 (a + b) = zChoose2 a + zChoose2 b + a * b := by
  have h1 := zChoose2_mul_two (a + b); have h2 := zChoose2_mul_two a
  have h3 := zChoose2_mul_two b
  have : zChoose2 (a + b) * 2 = (zChoose2 a + zChoose2 b + a * b) * 2 := by
    linear_combination h1 - h2 - h3
  omega

/-- `j(zqⁿ; q) = (−1)ⁿ z^{−n} q^{−n(n−1)/2} j(z; q)`, as sums. -/
theorem hasSum_thetaCoeff_shift (hq0 : q ≠ 0) {z Θ : K⸨X⸩} (hz : z ≠ 0)
    (h : HasSum (fun m ↦ thetaCoeff q m * z ^ m) Θ) (n : ℤ) :
    HasSum (fun j ↦ thetaCoeff q j * (z * q ^ n) ^ j)
      ((-1 : K⸨X⸩) ^ n * z ^ (-n) * q ^ (-zChoose2 n) * Θ) := by
  refine (((Equiv.addRight n).hasSum_iff.2 h).mul_left
    ((-1 : K⸨X⸩) ^ n * z ^ (-n) * q ^ (-zChoose2 n))).congr_fun fun j ↦ ?_
  simp only [Function.comp_apply, Equiv.coe_addRight, thetaCoeff]
  have hm : (-1 : K⸨X⸩) ≠ 0 := by norm_num
  have hs : ((-1 : K⸨X⸩) ^ n) * (-1) ^ n = 1 := by
    rw [← zpow_add₀ hm, ← two_mul, zpow_mul]; norm_num
  have hzz : z ^ (-n) * z ^ n = 1 := by rw [← zpow_add₀ hz]; simp
  have hqq : q ^ (-zChoose2 n) * q ^ zChoose2 n = 1 := by rw [← zpow_add₀ hq0]; simp
  rw [zChoose2_add, zpow_add₀ hm, zpow_add₀ hz, zpow_add₀ hq0, zpow_add₀ hq0, mul_zpow,
    ← zpow_mul, mul_comm n j]
  linear_combination (-((-1 : K⸨X⸩) ^ j * q ^ zChoose2 j * z ^ j * q ^ (j * n))) *
    (z ^ (-n) * z ^ n * (q ^ (-zChoose2 n) * q ^ zChoose2 n) * hs +
      q ^ (-zChoose2 n) * q ^ zChoose2 n * hzz + hqq)

/-! ### `Σ n θ_n = −(q; q)∞³` (Jacobi's identity) -/

theorem hasSum_mul_thetaCoeff (hd : 1 ≤ d) (hq : Valued.v q = exp (-d)) :
    HasSum (fun n : ℤ ↦ (n : K⸨X⸩) * thetaCoeff q n) (-(q; q)_∞ ^ 3) := by
  have hnil : IsTopologicallyNilpotent q :=
    isTopologicallyNilpotent_of_valuation_le (by rw [hq, exp_le_exp]; omega)
  have hJ := hasSum_qPochhammerInf_self_pow_three hnil
  have hv : ∀ (c : ℤ) (k : ℕ), Valued.v ((c : K⸨X⸩) * (-1) ^ k * q ^ (k + 1).choose 2) ≤
      exp (-(d * (((k + 1).choose 2 : ℕ) : ℤ))) := fun c k ↦ by
    rw [map_mul, map_mul, map_pow, Valuation.map_neg, Valuation.map_one, one_pow, mul_one,
      ← zpow_natCast, valuation_zpow_of_eq hq]
    exact mul_le_of_le_one_left' (valuation_intCast_le c)
  have hE : Tendsto (fun k : ℕ ↦ (((k + 1).choose 2 : ℕ) : ℤ)) cofinite atTop :=
    tendsto_cofinite_nat 1 1 one_pos fun k ↦ by
      have := le_choose_two_add_one (k + 1); push_cast at this ⊢; linarith
  have ha := (summable_of_valuation_le_exp_mul
    (f := fun k : ℕ ↦ ((k : K⸨X⸩) + 1) * (-1) ^ k * q ^ (k + 1).choose 2) hd _ hE fun k ↦ by
      have := hv ((k : ℤ) + 1) k; push_cast at this; exact this).hasSum
  have hb := (summable_of_valuation_le_exp_mul
    (f := fun k : ℕ ↦ (k : K⸨X⸩) * (-1) ^ k * q ^ (k + 1).choose 2) hd _ hE fun k ↦ by
      have := hv (k : ℤ) k; push_cast at this; exact this).hasSum
  obtain ⟨P, ha⟩ := ha.summable
  obtain ⟨R, hb⟩ := hb.summable
  have hPR : P + R = (q; q)_∞ ^ 3 := by
    refine (ha.add hb).unique (hJ.congr_fun fun k ↦ ?_)
    ring
  have hnat : HasSum (fun k : ℕ ↦ ((k : ℤ) : K⸨X⸩) * thetaCoeff q k) (-P) := by
    refine (hasSum_nat_add_iff' 1).1 ?_
    simp only [range_one, sum_singleton, Nat.cast_zero, Int.cast_zero, zero_mul, sub_zero]
    refine ha.neg.congr_fun fun k ↦ ?_
    rw [thetaCoeff, zChoose2_natCast, zpow_natCast, zpow_natCast]
    push_cast
    ring
  have hneg : HasSum (fun k : ℕ ↦ ((-((k : ℤ) + 1) : ℤ) : K⸨X⸩) * thetaCoeff q (-((k : ℤ) + 1)))
      (-R) := by
    have h1 := (hasSum_nat_add_iff' 1).2 hb
    simp only [range_one, sum_singleton, Nat.cast_zero, zero_mul, sub_zero] at h1
    refine h1.neg.congr_fun fun k ↦ ?_
    have e : -((k : ℤ) + 1) = -((k + 1 : ℕ) : ℤ) := by push_cast; ring
    have hc : ((k + 1 : ℕ) : ℤ) + (((k + 1).choose 2 : ℕ) : ℤ) =
        (((k + 1 + 1).choose 2 : ℕ) : ℤ) := by
      rw [Nat.choose_succ_succ' (k + 1), Nat.choose_one_right]; push_cast; ring
    have h1' : ((-1 : K⸨X⸩) ^ (k + 1))⁻¹ = (-1) ^ (k + 1) := by
      rw [← inv_pow, inv_neg, inv_one]
    rw [thetaCoeff, e, zChoose2_neg_natCast, hc, zpow_natCast, zpow_neg, zpow_natCast, h1']
    push_cast
    ring
  have := HasSum.of_nat_of_neg_add_one (f := fun n : ℤ ↦ (n : K⸨X⸩) * thetaCoeff q n) hnat hneg
  rwa [show -P + -R = -(q; q)_∞ ^ 3 by rw [← hPR]; ring] at this

/-! ### The sums along `n + j = N` -/

theorem summable_thetaPartial (hd : 1 ≤ d) (hq : Valued.v q = exp (-d)) :
    Summable fun n ↦ thetaPartial q n :=
  summable_of_valuation_le_exp_mul hd zChoose2
    (tendsto_cofinite_int 1 1 one_pos fun n ↦ by have := zChoose2_ge_abs n; linarith)
    (valuation_thetaPartial hd hq)

/-- `Σ_n t_n = (q; q)∞³`, by Abel summation: `Σ_n t_n = −Σ_n n θ_n`. -/
theorem hasSum_thetaPartial (hd : 1 ≤ d) (hq : Valued.v q = exp (-d)) :
    HasSum (fun n ↦ thetaPartial q n) ((q; q)_∞ ^ 3) := by
  obtain ⟨S, hT⟩ := summable_thetaPartial hd hq
  have hsA : Summable fun n : ℤ ↦ (n : K⸨X⸩) * thetaPartial q n :=
    summable_of_valuation_le_exp_mul hd zChoose2
      (tendsto_cofinite_int 1 1 one_pos fun n ↦ by have := zChoose2_ge_abs n; linarith)
      fun n ↦ by
        rw [map_mul]
        exact mul_le_of_le_one_left' (valuation_intCast_le n) |>.trans
          (valuation_thetaPartial hd hq n)
  obtain ⟨A, hA⟩ := hsA
  have hB : HasSum (fun n : ℤ ↦ (n : K⸨X⸩) * thetaPartial q (n - 1)) (A + S) := by
    refine ((Equiv.subRight (1 : ℤ)).hasSum_iff.2 (hA.add hT)).congr_fun fun n ↦ ?_
    simp only [Function.comp_apply, Equiv.subRight_apply]
    push_cast
    ring
  have hD := (hA.sub hB).congr_fun fun n ↦ by
    rw [← mul_sub, thetaPartial_sub hd hq]
  have := hD.unique (hasSum_mul_thetaCoeff hd hq)
  rw [show S = (q; q)_∞ ^ 3 by linear_combination -this] at hT
  exact hT

theorem hasSum_column (hd : 1 ≤ d) (hq : Valued.v q = exp (-d)) (N : ℤ) :
    HasSum (fun n ↦ thetaPartial q (N - n) * q ^ (n * N))
      (if N = 0 then (q; q)_∞ ^ 3 else 0) := by
  have hq0 : q ≠ 0 := fun h ↦ by rw [h, map_zero] at hq; exact exp_ne_zero hq.symm
  split_ifs with hN
  · subst hN
    refine ((Equiv.neg ℤ).hasSum_iff.2 (hasSum_thetaPartial hd hq)).congr_fun fun n ↦ ?_
    simp
  have hsu : Summable fun n ↦ thetaPartial q (N - n) * q ^ (n * N) := by
    refine summable_of_valuation_le_exp_mul hd (fun n ↦ zChoose2 (N - n) + n * N)
      (tendsto_cofinite_int 2 6 two_pos fun n ↦ ?_) fun n ↦ ?_
    · have h1 := abs_sub_le_sq_add_mul n 1
      have h2 := zChoose2_mul_two (N - n)
      have h3 := zChoose2_ge_abs N; have h4 := zChoose2_mul_two N; have h5 := abs_nonneg N
      norm_num at h1
      nlinarith
    · rw [map_mul, valuation_zpow_of_eq hq]
      calc _ ≤ exp (-(d * zChoose2 (N - n))) * exp (-(d * (n * N))) :=
            mul_le_mul_left (valuation_thetaPartial hd hq _) _
        _ = _ := by rw [← exp_add]; congr 1; ring
  obtain ⟨U, hU⟩ := hsu
  have hU1 : HasSum (fun n ↦ q ^ (-N) * (thetaPartial q (N - (n + 1)) * q ^ ((n + 1) * N)))
      (q ^ (-N) * U) := ((Equiv.addRight (1 : ℤ)).hasSum_iff.2 hU).mul_left _
  have hθ : HasSum (fun n ↦ thetaCoeff q (N - n) * q ^ (n * N)) 0 := by
    have h := ((Equiv.subLeft N).hasSum_iff.2
      (hasSum_thetaCoeff_zpow hq0 (isTopologicallyNilpotent_of_valuation_le
        (by rw [hq, exp_le_exp]; omega)) (-N))).mul_left (q ^ (N * N))
    rw [mul_zero] at h
    refine h.congr_fun fun n ↦ ?_
    simp only [Function.comp_apply, Equiv.subLeft_apply]
    rw [← zpow_mul, mul_left_comm, ← zpow_add₀ hq0]
    congr 2
    ring
  have hdiff := (hU.sub hU1).unique (hθ.congr_fun fun n ↦ by
    rw [mul_left_comm, ← zpow_add₀ hq0, show -N + (n + 1) * N = n * N by ring,
      show N - (n + 1) = N - n - 1 by ring, ← sub_mul, thetaPartial_sub hd hq])
  have hne : (1 : K⸨X⸩) - q ^ (-N) ≠ 0 := by
    intro h
    have h' := congrArg Valued.v (sub_eq_zero.1 h)
    rw [map_one, valuation_zpow_of_eq hq, ← exp_zero, exp_inj] at h'
    have : d * N ≠ 0 := mul_ne_zero (by omega) hN
    exact this (by linarith)
  have : U * (1 - q ^ (-N)) = 0 := by linear_combination hdiff
  rw [show U = 0 from (mul_eq_zero.1 this).resolve_right hne] at hU
  exact hU

/-! ### The double sum -/

theorem hasSum_theta_mul_of_exp (hd : 1 ≤ d) (hq : Valued.v q = exp (-d)) {z : K⸨X⸩}
    (hz : Valued.v z = 1) (hz1 : z ≠ 1) :
    HasSum (fun n : ℤ ↦ (q; q)_∞ * (z; q)_∞ * (q / z; q)_∞ *
      ((-1) ^ n * q ^ zTri n / (1 - z * q ^ n))) ((q; q)_∞ ^ 3) := by
  have hq0 : q ≠ 0 := fun h ↦ by rw [h, map_zero] at hq; exact exp_ne_zero hq.symm
  have hz0 : z ≠ 0 := fun h ↦ by rw [h, map_zero] at hz; exact zero_ne_one hz
  have hnil : IsTopologicallyNilpotent q :=
    isTopologicallyNilpotent_of_valuation_le (by rw [hq, exp_le_exp]; omega)
  set Θ := (q; q)_∞ * (z; q)_∞ * (q / z; q)_∞ with hΘdef
  have hΘ : HasSum (fun m ↦ thetaCoeff q m * z ^ m) Θ :=
    (hasSum_jacobiJ hq0 hnil hz0).congr_fun fun m ↦ by rw [thetaCoeff]
  have hvw : ∀ n : ℤ, Valued.v (z * q ^ n) = exp (-(d * n)) := fun n ↦ by
    rw [map_mul, hz, one_mul, valuation_zpow_of_eq hq]
  have hw1 : ∀ n : ℤ, 1 - z * q ^ n ≠ 0 := fun n h ↦ by
    have h' := sub_eq_zero.1 h
    rcases eq_or_ne n 0 with rfl | hn
    · exact hz1 (by simpa using h'.symm)
    · have := congrArg Valued.v h'
      rw [hvw, map_one, ← exp_zero, exp_inj] at this
      exact (mul_ne_zero (show d ≠ 0 by omega) hn) (by linarith)
  -- the double family
  let g : ℤ × ℤ → K⸨X⸩ := fun x ↦
    q ^ (x.1 * x.1) * z ^ x.1 * (thetaPartial q x.2 * (z * q ^ x.1) ^ x.2)
  have hg : Summable g := by
    refine summable_of_valuation_le_exp_mul hd
      (fun x ↦ x.1 * x.1 + zChoose2 x.2 + x.1 * x.2)
      (tendsto_cofinite_int_prod 4 16 (by norm_num) fun x ↦ ?_) fun x ↦ ?_
    · have h1 := abs_sub_le_sq_add_mul x.1 1
      have h2 := abs_sub_le_sq_add_mul (x.1 + x.2) (-1)
      have h3 := zChoose2_mul_two x.2
      have h4 : |x.2| ≤ |x.1 + x.2| + |x.1| := by
        have := abs_sub (x.1 + x.2) x.1; rwa [add_sub_cancel_left] at this
      norm_num at h1 h2
      nlinarith
    · simp only [g, map_mul, map_zpow₀, hz, one_zpow, mul_one, hvw, valuation_zpow_of_eq hq]
      rw [← exp_zsmul, smul_eq_mul]
      calc _ ≤ exp (-(d * (x.1 * x.1))) * (exp (-(d * zChoose2 x.2)) * exp (x.2 * -(d * x.1))) :=
            mul_le_mul_right (mul_le_mul_left (valuation_thetaPartial hd hq _) _) _
        _ = _ := by rw [← exp_add, ← exp_add]; congr 1; ring
  obtain ⟨S, hS⟩ := hg
  -- summed over `j`
  have hrow : ∀ n : ℤ, HasSum (fun j ↦ g (n, j))
      (Θ * ((-1) ^ n * q ^ zTri n / (1 - z * q ^ n))) := by
    intro n
    have h1 := hasSum_thetaCoeff_mul_of_partial hd hq (hvw n)
    have h2 := hasSum_thetaCoeff_shift hq0 hz0 hΘ n
    have hT := h1.unique h2
    have hs := ((summable_thetaPartial_mul hd hq (hvw n)).hasSum).mul_left (q ^ (n * n) * z ^ n)
    convert hs using 1
    have hzz : z ^ n * z ^ (-n) = 1 := by rw [← zpow_add₀ hz0]; simp
    have hqq : q ^ (n * n) * q ^ (-zChoose2 n) = q ^ zTri n := by
      rw [← zpow_add₀ hq0]; congr 1
      have := zTri_eq n; have := zChoose2_mul_two n; linarith
    have hT' : ∑' j, thetaPartial q j * (z * q ^ n) ^ j =
        (-1) ^ n * z ^ (-n) * q ^ (-zChoose2 n) * Θ / (1 - z * q ^ n) :=
      eq_div_of_mul_eq (hw1 n) (by rw [mul_comm]; exact hT)
    rw [hT', ← hqq, div_eq_mul_inv, div_eq_mul_inv]
    linear_combination (-(Θ * (-1) ^ n * q ^ (n * n) * q ^ (-zChoose2 n) *
      (1 - z * q ^ n)⁻¹)) * hzz
  -- summed along `n + j = N`
  let e : ℤ × ℤ ≃ ℤ × ℤ :=
    { toFun := fun p ↦ (p.2, p.1 - p.2)
      invFun := fun x ↦ (x.1 + x.2, x.1)
      left_inv := fun p ↦ by ext <;> simp
      right_inv := fun x ↦ by ext <;> simp }
  have hcol : ∀ N : ℤ, HasSum (fun n ↦ (g ∘ e) (N, n))
      (z ^ N * (if N = 0 then (q; q)_∞ ^ 3 else 0)) := by
    intro N
    refine ((hasSum_column hd hq N).mul_left (z ^ N)).congr_fun fun n ↦ ?_
    simp only [Function.comp_apply, g, e, Equiv.coe_fn_mk]
    have h1 : z ^ n * z ^ (N - n) = z ^ N := by rw [← zpow_add₀ hz0]; ring_nf
    have h2 : q ^ (n * n) * q ^ (n * (N - n)) = q ^ (n * N) := by
      rw [← zpow_add₀ hq0]; ring_nf
    rw [mul_zpow, ← zpow_mul]
    linear_combination (thetaPartial q (N - n) * q ^ (n * n) * q ^ (n * (N - n))) * h1 +
      (thetaPartial q (N - n) * z ^ N) * h2
  have hS' : S = (q; q)_∞ ^ 3 := by
    have h1 := ((e.hasSum_iff).2 hS).prod_fiberwise hcol
    have h2 : HasSum (fun N : ℤ ↦ z ^ N * (if N = 0 then (q; q)_∞ ^ 3 else 0))
        ((q; q)_∞ ^ 3) := by
      convert hasSum_single (f := fun N : ℤ ↦ z ^ N * (if N = 0 then (q; q)_∞ ^ 3 else 0))
        (0 : ℤ) fun N hN ↦ by simp [hN] using 1
      simp
    exact h1.unique h2
  rw [← hS']
  exact hS.prod_fiberwise hrow

end Main

/-! ### The identities -/

theorem exists_valuation_eq_exp {q : K⸨X⸩} (hq0 : q ≠ 0) (hq : Valued.v q < 1) :
    ∃ d : ℤ, 1 ≤ d ∧ Valued.v q = exp (-d) := by
  have h0 : Valued.v q ≠ 0 := (map_ne_zero _).2 hq0
  refine ⟨-log (Valued.v q), ?_, by rw [neg_neg, exp_log h0]⟩
  rw [← exp_log h0, ← exp_zero, exp_lt_exp] at hq
  omega

/-- The partial fraction expansion of `1/j(z; q)`, multiplied out:
`(q; q)∞(z; q)∞(q/z; q)∞ · Σ_{n∈ℤ} (−1)ⁿ q^{n(n+1)/2}/(1 − zqⁿ) = (q; q)∞³`, in `K⸨X⸩`, for
`q ≠ 0`, `v(q) < 1`, `v(z) = 1`, `z ≠ 1`. -/
theorem hasSum_theta_mul_inv_theta {q z : K⸨X⸩} (hq0 : q ≠ 0) (hq : Valued.v q < 1)
    (hz : Valued.v z = 1) (hz1 : z ≠ 1) :
    HasSum (fun n : ℤ ↦ (q; q)_∞ * (z; q)_∞ * (q / z; q)_∞ *
      ((-1) ^ n * q ^ zTri n / (1 - z * q ^ n))) ((q; q)_∞ ^ 3) := by
  obtain ⟨d, hd, hqd⟩ := exists_valuation_eq_exp hq0 hq
  exact hasSum_theta_mul_of_exp hd hqd hz hz1

theorem qPochhammerInf_theta_ne_zero {q z : K⸨X⸩} (hq : Valued.v q < 1) (hz : Valued.v z = 1)
    (hz1 : z ≠ 1) : (q; q)_∞ * (z; q)_∞ * (q / z; q)_∞ ≠ 0 := by
  have hq1 := le_exp_neg_one_of_lt_one hq
  have hz0 : z ≠ 0 := fun h ↦ by rw [h, map_zero] at hz; exact zero_ne_one hz
  have hnil := isTopologicallyNilpotent_of_valuation_le hq1
  have hzq : IsTopologicallyNilpotent (z * q) :=
    isTopologicallyNilpotent_of_valuation_le (by rw [map_mul, hz, one_mul]; exact hq1)
  have hqz : IsTopologicallyNilpotent (q / z) :=
    isTopologicallyNilpotent_of_valuation_le (by rw [map_div₀, hz, div_one]; exact hq1)
  rw [qPochhammerInf_eq_qPochhammer_mul_qPochhammerInf (a := z) 1 hnil]
  simp only [qPochhammer, range_one, prod_singleton, pow_zero, mul_one, pow_one]
  refine mul_ne_zero (mul_ne_zero (isUnit_qPochhammerInf hnil hnil).ne_zero
    (mul_ne_zero (sub_ne_zero.2 (Ne.symm hz1)) (isUnit_qPochhammerInf hzq hnil).ne_zero))
    (isUnit_qPochhammerInf hqz hnil).ne_zero

/-- **The partial fraction expansion of `1/j(z; q)`** (Kronecker; the case `b = aq` of
Ramanujan's `₁ψ₁`): in `K⸨X⸩`, for `q ≠ 0`, `v(q) < 1`, `v(z) = 1` and `z ≠ 1`,
`Σ_{n∈ℤ} (−1)ⁿ q^{n(n+1)/2}/(1 − zqⁿ) = (q; q)∞²/((z; q)∞ (q/z; q)∞)`. -/
theorem hasSum_inv_theta {q z : K⸨X⸩} (hq0 : q ≠ 0) (hq : Valued.v q < 1)
    (hz : Valued.v z = 1) (hz1 : z ≠ 1) :
    HasSum (fun n : ℤ ↦ (-1) ^ n * q ^ zTri n / (1 - z * q ^ n))
      ((q; q)_∞ ^ 2 / ((z; q)_∞ * (q / z; q)_∞)) := by
  have hne := qPochhammerInf_theta_ne_zero hq hz hz1
  have h := (hasSum_theta_mul_inv_theta hq0 hq hz hz1).mul_left
    ((q; q)_∞ * (z; q)_∞ * (q / z; q)_∞)⁻¹
  convert h using 1
  · funext n; rw [← mul_assoc, inv_mul_cancel₀ hne, one_mul]
  · have h1 : (q; q)_∞ ≠ 0 := by intro h; apply hne; rw [h]; ring
    have h2 : (z; q)_∞ * (q / z; q)_∞ ≠ 0 := by intro h; apply hne; rw [mul_assoc, h, mul_zero]
    field_simp

/-- `(−1; q)∞ = 2(−q; q)∞`. -/
theorem qPochhammerInf_neg_one {q : K⸨X⸩} (hq : IsTopologicallyNilpotent q) :
    (-1; q)_∞ = 2 * (-q; q)_∞ := by
  rw [qPochhammerInf_eq_qPochhammer_mul_qPochhammerInf 1 hq]
  simp only [qPochhammer, range_one, prod_singleton, pow_zero, mul_one, pow_one]
  norm_num

/-- **The case `z = −1`**: `Σ_{n∈ℤ} (−1)ⁿ q^{n(n+1)/2}/(1 + qⁿ) = (q; q)∞²/(2(−q; q)∞²)`, in
`K⸨X⸩` with `2 ≠ 0` in `K`, `q ≠ 0`, `v(q) < 1`. -/
theorem hasSum_inv_theta_neg_one (h2 : (2 : K) ≠ 0) {q : K⸨X⸩} (hq0 : q ≠ 0)
    (hq : Valued.v q < 1) :
    HasSum (fun n : ℤ ↦ (-1) ^ n * q ^ zTri n / (1 + q ^ n))
      ((q; q)_∞ ^ 2 / (2 * (-q; q)_∞ ^ 2)) := by
  have h2' : (2 : K⸨X⸩) ≠ 0 := by
    rw [← map_ofNat (HahnSeries.C (Γ := ℤ) (R := K)) 2]
    exact (map_ne_zero_iff _ HahnSeries.C_injective).2 h2
  have hm1 : (-1 : K⸨X⸩) ≠ 1 := fun h ↦ h2' (by linear_combination -h)
  have h := hasSum_inv_theta hq0 hq (z := -1) (by simp) hm1
  have hnil := isTopologicallyNilpotent_of_valuation_le (le_exp_neg_one_of_lt_one hq)
  rw [qPochhammerInf_neg_one hnil, div_neg, div_one] at h
  convert h using 1
  · funext n; congr 1; ring
  · ring

/-- `θ₄(q) = Σ_{n∈ℤ} (−1)ⁿ q^{n²} = (q; q)∞/(−q; q)∞` (Jacobi's triple product). -/
theorem hasSum_theta4 {q : K⸨X⸩} (hq0 : q ≠ 0) (hq : Valued.v q < 1) :
    HasSum (fun n : ℤ ↦ (-1) ^ n * q ^ (n ^ 2)) ((q; q)_∞ / (-q; q)_∞) := by
  have hnil := isTopologicallyNilpotent_of_valuation_le (le_exp_neg_one_of_lt_one hq)
  have hnil2 := isTopologicallyNilpotent_sq hnil
  have h := hasSum_jacobiJ (pow_ne_zero 2 hq0) hnil2 hq0
  have hm : (-q; q)_∞ ≠ 0 := by
    have hnq : IsTopologicallyNilpotent (-q) := by
      simpa using isTopologicallyNilpotent_of_valuation_le (q := -q)
        (by rw [Valuation.map_neg]; exact le_exp_neg_one_of_lt_one hq)
    exact (isUnit_qPochhammerInf hnq hnil).ne_zero
  have e1 := qPochhammerInf_mul_neg q hnil
  have e2 := qPochhammerInf_eq_mul_sq q hnil
  rw [show q * q = q ^ 2 by ring] at e2
  have hv : (q ^ 2; q ^ 2)_∞ * (q; q ^ 2)_∞ * (q ^ 2 / q; q ^ 2)_∞ = (q; q)_∞ / (-q; q)_∞ := by
    rw [show q ^ 2 / q = q by field_simp, eq_div_iff hm]
    linear_combination (q; q ^ 2)_∞ * e1 - ((q; q ^ 2)_∞ * (-q; q)_∞ + 1) * e2
  rw [hv] at h
  refine h.congr_fun fun n ↦ ?_
  rw [← zpow_natCast, ← zpow_mul, mul_assoc, ← zpow_add₀ hq0]
  congr 2
  have := zChoose2_mul_two n
  push_cast
  linarith

theorem one_add_zpow_ne_zero (h2 : (2 : K) ≠ 0) {q : K⸨X⸩} (hq0 : q ≠ 0) (hq : Valued.v q < 1)
    (n : ℤ) : 1 + q ^ n ≠ 0 := by
  obtain ⟨d, hd, hqd⟩ := exists_valuation_eq_exp hq0 hq
  intro h
  rcases eq_or_ne n 0 with rfl | hn
  · apply h2
    have : (2 : K⸨X⸩) = 0 := by rw [zpow_zero] at h; linear_combination h
    rw [← map_ofNat (HahnSeries.C (Γ := ℤ) (R := K)) 2] at this
    exact (map_eq_zero_iff _ HahnSeries.C_injective).1 this
  · have := congrArg Valued.v (eq_neg_of_add_eq_zero_right h)
    rw [Valuation.map_neg, map_one, valuation_zpow_of_eq hqd, ← exp_zero, exp_inj] at this
    exact (mul_ne_zero (show d ≠ 0 by omega) hn) (by linarith)

/-- The terms `n` and `−n` of `Σ (−1)ⁿ q^{n(n+1)/2}/(1 + qⁿ)` are equal. -/
theorem inv_theta_neg_one_term_neg (h2 : (2 : K) ≠ 0) {q : K⸨X⸩} (hq0 : q ≠ 0)
    (hq : Valued.v q < 1) (n : ℤ) :
    (-1 : K⸨X⸩) ^ (-n) * q ^ zTri (-n) / (1 + q ^ (-n)) =
      (-1) ^ n * q ^ zTri n / (1 + q ^ n) := by
  have h1 := one_add_zpow_ne_zero h2 hq0 hq n
  have h1' := one_add_zpow_ne_zero h2 hq0 hq (-n)
  have hs : ((-1 : K⸨X⸩) ^ n) * (-1) ^ n = 1 := by
    rw [← zpow_add₀ (by norm_num), ← two_mul, zpow_mul]; norm_num
  have hqn : q ^ (-n) * q ^ n = 1 := by rw [← zpow_add₀ hq0]; simp
  rw [zTri_neg, zTri_eq, zpow_add₀ hq0, zpow_neg, inv_eq_of_mul_eq_one_right hs]
  rw [div_eq_div_iff h1' h1]
  linear_combination (-((-1 : K⸨X⸩) ^ n * q ^ zChoose2 n)) * hqn

/-- **`θ₄²` as a Lambert-type series**: `1 + 4 Σ_{n≥1} (−1)ⁿ q^{n(n+1)/2}/(1 + qⁿ) = θ₄(q)²`
with `θ₄ = (q; q)∞/(−q; q)∞`, in `K⸨X⸩` (`2 ≠ 0` in `K`, `q ≠ 0`, `v(q) < 1`); the sum is
indexed by `n + 1`, `n ≥ 0`. -/
theorem hasSum_theta4_sq_lambert (h2 : (2 : K) ≠ 0) {q : K⸨X⸩} (hq0 : q ≠ 0)
    (hq : Valued.v q < 1) :
    HasSum (fun n : ℕ ↦ (-1) ^ (n + 1) * q ^ (n + 2).choose 2 / (1 + q ^ (n + 1)))
      ((((q; q)_∞ / (-q; q)_∞) ^ 2 - 1) / 4) := by
  have h2' : (2 : K⸨X⸩) ≠ 0 := by
    rw [← map_ofNat (HahnSeries.C (Γ := ℤ) (R := K)) 2]
    exact (map_ne_zero_iff _ HahnSeries.C_injective).2 h2
  have hB := hasSum_inv_theta_neg_one h2 hq0 hq
  set f : ℤ → K⸨X⸩ := fun n ↦ (-1) ^ n * q ^ zTri n / (1 + q ^ n) with hf
  have hinj : Function.Injective (fun k : ℕ ↦ (k : ℤ) + 1) := fun a b h ↦ by
    simpa using h
  obtain ⟨s1, hs1⟩ := hB.summable.comp_injective hinj
  have hnat : HasSum (fun k : ℕ ↦ f k) (f 0 + s1) := by
    refine (hasSum_nat_add_iff' 1).1 ?_
    simp only [range_one, sum_singleton, Nat.cast_zero, add_sub_cancel_left]
    refine hs1.congr_fun fun k ↦ ?_
    simp
  have hneg : HasSum (fun k : ℕ ↦ f (-((k : ℤ) + 1))) s1 :=
    hs1.congr_fun fun k ↦ by
      simp only [Function.comp_apply, hf]
      rw [inv_theta_neg_one_term_neg h2 hq0 hq]
  have hall := (HasSum.of_nat_of_neg_add_one hnat hneg).unique hB
  have hf0 : f 0 = 1 / 2 := by simp [hf, zTri]; norm_num
  have hs : s1 = (((q; q)_∞ / (-q; q)_∞) ^ 2 - 1) / 4 := by
    rw [hf0] at hall
    have hm : (-q; q)_∞ ≠ 0 := fun h ↦ by
      have := qPochhammerInf_theta_ne_zero hq (z := -1) (by simp)
        (fun h' ↦ h2' (by linear_combination -h'))
      apply this; rw [qPochhammerInf_neg_one
        (isTopologicallyNilpotent_of_valuation_le (le_exp_neg_one_of_lt_one hq)), h]; ring
    have h4 : (4 : K⸨X⸩) ≠ 0 := by
      rw [show (4 : K⸨X⸩) = 2 * 2 by norm_num]; exact mul_ne_zero h2' h2'
    have key : ((q; q)_∞ / (-q; q)_∞) ^ 2 = 1 + 4 * s1 := by
      rw [div_pow, div_eq_iff (pow_ne_zero 2 hm)]
      field_simp at hall
      linear_combination -hall
    rw [key, show 1 + 4 * s1 - 1 = 4 * s1 by ring, mul_div_cancel_left₀ _ h4]
  rw [← hs]
  refine hs1.congr_fun fun k ↦ ?_
  simp only [Function.comp_apply, hf]
  have e : zTri ((k : ℤ) + 1) = (((k + 2).choose 2 : ℕ) : ℤ) := by
    rw [← zChoose2_natCast]
    have h1 := zTri_mul_two ((k : ℤ) + 1); have h3 := zChoose2_mul_two ((k + 2 : ℕ) : ℤ)
    push_cast at h3 ⊢
    have : zTri ((k : ℤ) + 1) * 2 = zChoose2 ((k : ℤ) + 2) * 2 := by rw [h1, h3]; ring
    omega
  rw [e, zpow_natCast, show ((k : ℤ) + 1) = ((k + 1 : ℕ) : ℤ) by push_cast; ring, zpow_natCast,
    zpow_natCast]

/-- **`A(−1) = −½θ₄²`**: `Σ_{n∈ℤ} (−1)ⁿ q^{n(n−1)/2}/(1 + qⁿ) = −(q; q)∞²/(2(−q; q)∞²)`. -/
theorem hasSum_appell_neg_one (h2 : (2 : K) ≠ 0) {q : K⸨X⸩} (hq0 : q ≠ 0)
    (hq : Valued.v q < 1) :
    HasSum (fun n : ℤ ↦ (-1) ^ n * q ^ zChoose2 n / (1 + q ^ n))
      (-((q; q)_∞ ^ 2 / (2 * (-q; q)_∞ ^ 2))) := by
  have hnil := isTopologicallyNilpotent_of_valuation_le (le_exp_neg_one_of_lt_one hq)
  have h0 := hasSum_thetaCoeff_zpow hq0 hnil 0
  have h := h0.sub (hasSum_inv_theta_neg_one h2 hq0 hq)
  rw [zero_sub] at h
  refine h.congr_fun fun n ↦ ?_
  have h1 := one_add_zpow_ne_zero h2 hq0 hq n
  rw [thetaCoeff, zpow_zero, one_zpow, mul_one, zTri_eq, zpow_add₀ hq0]
  field_simp
  ring

end QSeries.Identities
