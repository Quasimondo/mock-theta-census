module

public import MockTheta.G3RadialDecay
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Cotangent
public import Mathlib.NumberTheory.Harmonic.Bounds
import Mathlib.Tactic

/-!
# The g₃ paper, §4: the exact decay rate (4.5)

The bounds of `MockTheta.G3RadialDecay` lose a factor `e^{K/√t}`. Here the size of
`(x; Q)_∞` near a root of unity is determined up to a bounded factor, without modular
transformations:

* `(x; Q)_∞ = ∏_{r<m} (xQʳ; Qᵐ)_∞` with `Qᵐ = e^{−c}` real (`g3_sigma_split`);
* for `x = ωe^{−a}`, `‖ω‖ = 1`: `σ(x, e^{−c}) = Li₂(x)/c − ½ log(1 − x) + c Σ xˡ g(lc)`, where
  `1/(1 − e^{−u}) = 1/u + 1/2 + u g(u)` and `g(u) = Σ_{n≥1} 2/(u² + 4π²n²)` is antitone (the
  Mittag-Leffler expansion of the cotangent); summation by parts bounds the last sum;
* `Li₂(ω) − Li₂(ωe^{−a}) = O(a)` for `ω ≠ 1` (summation by parts), and
  `= a log(1/a) + O(a)` for `ω = 1`.
-/

@[expose] public section

open Finset Complex Filter Topology QSeries.Analytic
open scoped QTheory Real

noncomputable section

namespace MockTheta.G3

/-! ### The function `g` -/

/-- `g(u) = Σ_{n≥1} 2/(u² + 4π²n²)`. -/
def g3_gf (u : ℝ) : ℝ := ∑' n : ℕ, 2 / (u ^ 2 + 4 * π ^ 2 * ((n : ℝ) + 1) ^ 2)

lemma g3_gf_summable (u : ℝ) :
    Summable fun n : ℕ ↦ 2 / (u ^ 2 + 4 * π ^ 2 * ((n : ℝ) + 1) ^ 2) := by
  have h := ((summable_nat_add_iff 1).2 (Real.summable_one_div_nat_pow.2 one_lt_two)).mul_left
    (2 / (4 * π ^ 2))
  refine h.of_nonneg_of_le (fun n ↦ by positivity) fun n ↦ ?_
  have hπ : 0 < π := Real.pi_pos
  push_cast
  rw [div_mul_div_comm, mul_one]
  apply div_le_div_of_nonneg_left (by norm_num) (by positivity)
  nlinarith [sq_nonneg u]

lemma g3_gf_nonneg (u : ℝ) : 0 ≤ g3_gf u := tsum_nonneg fun n ↦ by positivity

lemma g3_gf_anti {u v : ℝ} (hu : 0 ≤ u) (huv : u ≤ v) : g3_gf v ≤ g3_gf u := by
  refine (g3_gf_summable v).tsum_le_tsum (fun n ↦ ?_) (g3_gf_summable u)
  have : u ^ 2 ≤ v ^ 2 := by nlinarith
  apply div_le_div_of_nonneg_left (by norm_num) (by positivity)
  linarith

/-- `1/(1 − e^{−u}) − 1/u − 1/2 = u g(u)` for `u > 0` (Mittag-Leffler). -/
lemma g3_phi_eq {u : ℝ} (hu : 0 < u) :
    1 / (1 - Real.exp (-u)) - 1 / u - 1 / 2 = u * g3_gf u := by
  have hπ : 0 < π := Real.pi_pos
  set x : ℂ := ((u / (2 * π) : ℝ) : ℂ) * I
  have hx : x ∈ Complex.integerComplement := by
    have : 0 < x.im := by simp only [x, mul_im, ofReal_re, I_im, ofReal_im, I_re]; positivity
    exact UpperHalfPlane.coe_mem_integerComplement ⟨x, this⟩
  have h := (summable_cotTerm hx).hasSum
  rw [← cot_series_rep' hx] at h
  have hE : cexp (2 * π * I * x) = (Real.exp (-u) : ℂ) := by
    rw [ofReal_exp]; congr 1; simp only [x]; push_cast
    field_simp; rw [I_sq]; ring
  have he1 : Real.exp (-u) < 1 := Real.exp_lt_one_iff.2 (by linarith)
  have hd : (1 : ℂ) - (Real.exp (-u) : ℂ) ≠ 0 := by
    rw [← ofReal_one, ← ofReal_sub, ofReal_ne_zero]; linarith
  have hx0 : x ≠ 0 := Complex.integerComplement.ne_zero hx
  have hc : (2 * π * I : ℂ) ≠ 0 := by
    simp [Real.pi_ne_zero, I_ne_zero]
  have hxim : x.im = u / (2 * π) := by
    simp only [x, mul_im, ofReal_re, ofReal_im, I_re, I_im]; ring
  have hy : (0 : ℝ) < u / (2 * π) := by positivity
  have hL : (π : ℂ) * Complex.cot (π * x) - 1 / x =
      -(2 * π * I) * ((1 / (1 - Real.exp (-u)) - 1 / u - 1 / 2 : ℝ) : ℂ) := by
    rw [Complex.cot_pi_eq_exp_ratio, hE]
    have hu0 : (u : ℂ) ≠ 0 := ofReal_ne_zero.2 hu.ne'
    have hπ0 : (π : ℂ) ≠ 0 := ofReal_ne_zero.2 hπ.ne'
    have e1 : (π : ℂ) * (((Real.exp (-u) : ℂ) + 1) / (I * (1 - (Real.exp (-u) : ℂ)))) =
        -(π * I) * (((Real.exp (-u) : ℂ) + 1) / (1 - (Real.exp (-u) : ℂ))) := by
      rw [mul_comm I, ← div_div, div_I]; ring
    have e2 : 1 / x = -(2 * π * I) / u := by
      simp only [x]; rw [one_div, mul_inv, inv_I]; push_cast; field_simp
    rw [e1, e2]
    simp only [ofReal_sub, ofReal_div, ofReal_one, ofReal_ofNat]
    generalize (Real.exp (-u) : ℂ) = E at hd ⊢
    field_simp
    ring
  have hT : ∀ n : ℕ, cotTerm x n =
      -(2 * π * I) * ((2 * u / (u ^ 2 + 4 * π ^ 2 * ((n : ℝ) + 1) ^ 2) : ℝ) : ℂ) := fun n ↦ by
    have hk : (0 : ℝ) < u ^ 2 + 4 * π ^ 2 * ((n : ℝ) + 1) ^ 2 := by positivity
    have hk' : ((u ^ 2 + 4 * π ^ 2 * ((n : ℝ) + 1) ^ 2 : ℝ) : ℂ) ≠ 0 := ofReal_ne_zero.2 hk.ne'
    have h1 : x - ((n : ℂ) + 1) ≠ 0 := by
      intro h0; have := congrArg Complex.im h0
      rw [sub_im, hxim] at this; simp at this; linarith
    have h2 : x + ((n : ℂ) + 1) ≠ 0 := by
      intro h0; have := congrArg Complex.im h0
      rw [add_im, hxim] at this; simp at this; linarith
    have hπ0 : (π : ℂ) ≠ 0 := ofReal_ne_zero.2 hπ.ne'
    have hprod : (x - ((n : ℂ) + 1)) * (x + ((n : ℂ) + 1)) =
        -(((u ^ 2 + 4 * π ^ 2 * ((n : ℝ) + 1) ^ 2 : ℝ) : ℂ) / (4 * π ^ 2)) := by
      simp only [x]; push_cast; field_simp; ring_nf; rw [I_sq]; ring
    simp only [cotTerm]
    rw [div_add_div _ _ h1 h2, hprod]
    simp only [x]
    push_cast at hk' ⊢
    field_simp
    ring
  simp only [hT, hL] at h
  have h1 := h.mul_left (-(2 * π * I))⁻¹
  simp only [← mul_assoc, inv_mul_cancel₀ (neg_ne_zero.2 hc), one_mul] at h1
  have h2 := (hasSum_ofReal.1 h1).tsum_eq
  rw [← h2, g3_gf, ← tsum_mul_left]
  congr 1; ext n
  have hk : (0 : ℝ) < u ^ 2 + 4 * π ^ 2 * ((n : ℝ) + 1) ^ 2 := by positivity
  field_simp

/-! ### Summation by parts -/

lemma g3_geom_partial_le {z : ℂ} (hz : ‖z‖ ≤ 1) (hz1 : z ≠ 1) (k : ℕ) :
    ‖∑ i ∈ range k, z ^ (i + 1)‖ ≤ 2 / ‖1 - z‖ := by
  have h1 : (1 : ℂ) - z ≠ 0 := sub_ne_zero.2 (Ne.symm hz1)
  have hpos : 0 < ‖1 - z‖ := norm_pos_iff.2 h1
  have e : ∑ i ∈ range k, z ^ (i + 1) = z * (1 - z ^ k) / (1 - z) := by
    rw [eq_div_iff h1]
    have : ∑ i ∈ range k, z ^ (i + 1) = z * ∑ i ∈ range k, z ^ i := by
      rw [mul_sum]; exact sum_congr rfl fun i _ ↦ by ring
    rw [this, mul_assoc, mul_comm (∑ i ∈ range k, z ^ i), mul_neg_geom_sum]
  rw [e, norm_div, div_le_div_iff_of_pos_right hpos, norm_mul]
  calc ‖z‖ * ‖1 - z ^ k‖ ≤ 1 * (1 + 1) := by
        gcongr
        refine (norm_sub_le _ _).trans ?_
        rw [norm_one, norm_pow]
        gcongr
        exact pow_le_one₀ (norm_nonneg _) hz
    _ = 2 := by ring

/-- Summation by parts: for `‖z‖ ≤ 1`, `z ≠ 1` and `ψ ≥ 0` antitone,
`‖Σ_{n≥0} z^{n+1} ψ(n)‖ ≤ 2ψ(0)/‖1 − z‖`. -/
lemma g3_abel {z : ℂ} (hz : ‖z‖ ≤ 1) (hz1 : z ≠ 1) {ψ : ℕ → ℝ} (hψ : Antitone ψ)
    (hψ0 : ∀ n, 0 ≤ ψ n) (hs : Summable fun n ↦ z ^ (n + 1) * ψ n) :
    ‖∑' n, z ^ (n + 1) * ψ n‖ ≤ 2 * ψ 0 / ‖1 - z‖ := by
  set M := 2 / ‖1 - z‖
  have hM : 0 ≤ M := by positivity
  have hpart : ∀ N, ‖∑ n ∈ range N, z ^ (n + 1) * ψ n‖ ≤ ψ 0 * M := fun N ↦ by
    have e : ∑ n ∈ range N, z ^ (n + 1) * ψ n = ∑ n ∈ range N, ψ n • z ^ (n + 1) := by
      refine sum_congr rfl fun n _ ↦ ?_
      rw [Complex.real_smul, mul_comm]
    rw [e, sum_range_by_parts]
    refine (norm_sub_le _ _).trans ?_
    rw [norm_smul, Real.norm_of_nonneg (hψ0 _)]
    have h1 := mul_le_mul_of_nonneg_left (g3_geom_partial_le hz hz1 N) (hψ0 (N - 1))
    have h2 : ‖∑ i ∈ range (N - 1), (ψ (i + 1) - ψ i) • ∑ j ∈ range (i + 1), z ^ (j + 1)‖ ≤
        ∑ i ∈ range (N - 1), (ψ i - ψ (i + 1)) * M := by
      refine (norm_sum_le _ _).trans (sum_le_sum fun i _ ↦ ?_)
      rw [norm_smul, Real.norm_eq_abs, abs_of_nonpos (by linarith [hψ (Nat.le_succ i)]), neg_sub]
      exact mul_le_mul_of_nonneg_left (g3_geom_partial_le hz hz1 _)
        (by linarith [hψ (Nat.le_succ i)])
    have h3 : ∑ i ∈ range (N - 1), (ψ i - ψ (i + 1)) * M = (ψ 0 - ψ (N - 1)) * M := by
      rw [← sum_mul, sum_range_sub']
    rw [h3] at h2
    nlinarith
  have ht := hs.hasSum.tendsto_sum_nat
  exact le_of_tendsto' ht.norm hpart |>.trans_eq (by ring)

/-! ### The decomposition of `σ(ωe^{−a}, e^{−c})` -/

/-- `D(ω, a) = Li₂(ω) − Li₂(ωe^{−a}) = Σ_{l≥1} ωˡ (1 − e^{−la})/l²`. -/
def g3_D (ω : ℂ) (a : ℝ) : ℂ :=
  ∑' n : ℕ, ω ^ (n + 1) * (((1 - Real.exp (-((n + 1) * a))) / ((n : ℝ) + 1) ^ 2 : ℝ) : ℂ)

lemma g3_summable_inv_sq : Summable fun n : ℕ ↦ 1 / ((n : ℝ) + 1) ^ 2 := by
  have h := (summable_nat_add_iff 1).2 (Real.summable_one_div_nat_pow.2 one_lt_two)
  exact h.congr fun n ↦ by push_cast; ring

lemma g3_summable_Li2' {w : ℂ} (hw : ‖w‖ ≤ 1) :
    Summable fun l : ℕ ↦ w ^ (l + 1) / ((l + 1 : ℂ) ^ 2) := by
  refine Summable.of_norm_bounded g3_summable_inv_sq fun l ↦ ?_
  rw [norm_div, norm_pow, norm_pow, show ((l : ℂ) + 1) = (((l : ℝ) + 1 : ℝ) : ℂ) by push_cast; ring,
    Complex.norm_real, Real.norm_of_nonneg (by positivity)]
  exact div_le_div_of_nonneg_right (pow_le_one₀ (norm_nonneg _) hw) (by positivity)

lemma g3_D_term_le (a : ℝ) (ha : 0 ≤ a) (n : ℕ) :
    0 ≤ (1 - Real.exp (-((n + 1) * a))) / ((n : ℝ) + 1) ^ 2 ∧
      (1 - Real.exp (-((n + 1) * a))) / ((n : ℝ) + 1) ^ 2 ≤ 1 / ((n : ℝ) + 1) ^ 2 := by
  have h1 : Real.exp (-((n + 1) * a)) ≤ 1 := Real.exp_le_one_iff.2 (by
    have : 0 ≤ ((n : ℝ) + 1) * a := by positivity
    linarith)
  have h2 := Real.exp_pos (-((n + 1) * a))
  constructor
  · exact div_nonneg (by linarith) (by positivity)
  · exact div_le_div_of_nonneg_right (by linarith) (by positivity)

lemma g3_summable_D (ω : ℂ) (hω : ‖ω‖ = 1) {a : ℝ} (ha : 0 ≤ a) :
    Summable fun n : ℕ ↦
      ω ^ (n + 1) * (((1 - Real.exp (-((n + 1) * a))) / ((n : ℝ) + 1) ^ 2 : ℝ) : ℂ) := by
  refine Summable.of_norm_bounded g3_summable_inv_sq fun n ↦ ?_
  rw [norm_mul, norm_pow, hω, one_pow, one_mul, Complex.norm_real,
    Real.norm_of_nonneg (g3_D_term_le a ha n).1]
  exact (g3_D_term_le a ha n).2

/-- `Li₂(ωe^{−a}) = Li₂(ω) − D(ω, a)`. -/
lemma g3_Li2_shift {ω : ℂ} (hω : ‖ω‖ = 1) {a : ℝ} (ha : 0 ≤ a) :
    g3_Li2 (ω * (Real.exp (-a) : ℂ)) = g3_Li2 ω - g3_D ω a := by
  have hx : ‖ω * (Real.exp (-a) : ℂ)‖ ≤ 1 := by
    rw [norm_mul, hω, one_mul, Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le]
    exact Real.exp_le_one_iff.2 (by linarith)
  rw [g3_Li2, g3_Li2, g3_D, eq_sub_iff_add_eq, ← (g3_summable_Li2' hx).tsum_add
    (g3_summable_D ω hω ha)]
  refine tsum_congr fun n ↦ ?_
  rw [mul_pow, ← ofReal_pow, ← Real.exp_nat_mul]
  have hn : ((n : ℂ) + 1) ≠ 0 := by exact_mod_cast Nat.succ_ne_zero n
  push_cast
  field_simp
  ring_nf

/-- `σ(x, e^{−c}) = Li₂(x)/c − ½ log(1 − x) + c Σ_{l≥1} xˡ g(lc)` for `‖x‖ < 1`, `c > 0`. -/
lemma g3_sigma_decomp {x : ℂ} (hx : ‖x‖ < 1) {c : ℝ} (hc : 0 < c) :
    Summable (fun n : ℕ ↦ x ^ (n + 1) * (g3_gf ((n + 1) * c) : ℂ)) ∧
    g3_σ x (Real.exp (-c) : ℂ) = g3_Li2 x / c - Complex.log (1 - x) / 2 +
      c * ∑' n : ℕ, x ^ (n + 1) * (g3_gf ((n + 1) * c) : ℂ) := by
  have hG : Summable fun n : ℕ ↦ x ^ (n + 1) * (g3_gf ((n + 1) * c) : ℂ) := by
    have hg := (summable_geometric_of_lt_one (norm_nonneg _) hx).mul_left (g3_gf 0)
    refine Summable.of_norm_bounded hg fun n ↦ ?_
    rw [norm_mul, norm_pow, Complex.norm_real, Real.norm_of_nonneg (g3_gf_nonneg _)]
    have h1 : ‖x‖ ^ (n + 1) ≤ ‖x‖ ^ n := pow_le_pow_of_le_one (norm_nonneg _) hx.le (Nat.le_succ n)
    have h2 : g3_gf ((n + 1) * c) ≤ g3_gf 0 := g3_gf_anti le_rfl (by positivity)
    calc ‖x‖ ^ (n + 1) * g3_gf ((n + 1) * c) ≤ ‖x‖ ^ n * g3_gf 0 :=
          mul_le_mul h1 h2 (g3_gf_nonneg _) (by positivity)
      _ = _ := by ring
  refine ⟨hG, ?_⟩
  have hL := (g3_summable_Li2' hx.le).hasSum.div_const (c : ℂ)
  have hlog := (hasSum_taylorSeries_neg_log' hx).div_const 2
  have h3 := (hG.hasSum.mul_left (c : ℂ))
  have hsum := (hL.add hlog).add h3
  have key : ∀ n : ℕ, x ^ (n + 1) / ((n + 1) * (1 - (Real.exp (-c) : ℂ) ^ (n + 1))) =
      x ^ (n + 1) / ((n + 1 : ℂ) ^ 2) / c + x ^ (n + 1) / (n + 1) / 2 +
        c * (x ^ (n + 1) * (g3_gf ((n + 1) * c) : ℂ)) := fun n ↦ by
    have hu : 0 < ((n : ℝ) + 1) * c := by positivity
    have hph := g3_phi_eq hu
    have hE : Real.exp (-(((n : ℝ) + 1) * c)) < 1 := Real.exp_lt_one_iff.2 (by linarith)
    have hq : (Real.exp (-c) : ℂ) ^ (n + 1) = (Real.exp (-(((n : ℝ) + 1) * c)) : ℂ) := by
      rw [← ofReal_pow, ← Real.exp_nat_mul]; push_cast; ring_nf
    rw [hq]
    have h1 : (1 : ℂ) - (Real.exp (-(((n : ℝ) + 1) * c)) : ℂ) ≠ 0 := by
      rw [← ofReal_one, ← ofReal_sub, ofReal_ne_zero]; linarith
    have hg : (g3_gf (((n : ℝ) + 1) * c) : ℂ) =
        ((1 / (1 - Real.exp (-(((n : ℝ) + 1) * c))) - 1 / (((n : ℝ) + 1) * c) - 1 / 2) /
          (((n : ℝ) + 1) * c) : ℝ) := by
      rw [hph]; field_simp
    have hn : ((n : ℂ) + 1) ≠ 0 := by exact_mod_cast Nat.succ_ne_zero n
    have hc0 : (c : ℂ) ≠ 0 := ofReal_ne_zero.2 hc.ne'
    push_cast at hg ⊢
    rw [hg]
    field_simp
    ring
  rw [g3_σ, tsum_congr key, hsum.tsum_eq, g3_Li2]
  ring

/-! ### The three error terms -/

lemma g3_gsum_bound {x : ℂ} (hx : ‖x‖ < 1) {c : ℝ} (hc : 0 < c) :
    ‖∑' n : ℕ, x ^ (n + 1) * (g3_gf ((n + 1) * c) : ℂ)‖ ≤ 2 * g3_gf 0 / ‖1 - x‖ := by
  have hx1 : x ≠ 1 := fun h ↦ by rw [h, norm_one] at hx; exact lt_irrefl _ hx
  refine (g3_abel hx.le hx1 (ψ := fun n ↦ g3_gf ((n + 1) * c)) (fun i j hij ↦ ?_)
    (fun n ↦ g3_gf_nonneg _) (g3_sigma_decomp hx hc).1).trans ?_
  · exact g3_gf_anti (by positivity) (by gcongr)
  · have : g3_gf ((0 + 1) * c) ≤ g3_gf 0 := g3_gf_anti le_rfl (by positivity)
    have : 0 < ‖1 - x‖ := norm_pos_iff.2 (sub_ne_zero.2 (Ne.symm hx1))
    simp only [Nat.cast_zero] at *
    gcongr

/-- `(1 − e^{−u})/u` is antitone: `u(1 − e^{−v}) ≤ v(1 − e^{−u})` for `0 ≤ u ≤ v`. -/
lemma g3_one_sub_exp_slope {u v : ℝ} (hu : 0 ≤ u) (huv : u ≤ v) :
    u * (1 - Real.exp (-v)) ≤ v * (1 - Real.exp (-u)) := by
  rcases eq_or_lt_of_le (hu.trans huv) with hv | hv
  · rw [← hv] at huv ⊢; have : u = 0 := le_antisymm huv hu; subst this; simp
  have hl0 : 0 ≤ u / v := div_nonneg hu hv.le
  have hl1 : u / v ≤ 1 := (div_le_one hv).2 huv
  have h := convexOn_exp.2 (Set.mem_univ (0 : ℝ)) (Set.mem_univ (-v)) (by linarith : 0 ≤ 1 - u / v)
    hl0 (by ring)
  simp only [smul_eq_mul, mul_zero, zero_add, Real.exp_zero, mul_one] at h
  rw [show u / v * -v = -u by field_simp] at h
  have : v * Real.exp (-u) ≤ v * (1 - u / v + u / v * Real.exp (-v)) :=
    mul_le_mul_of_nonneg_left h hv.le
  rw [show v * (1 - u / v + u / v * Real.exp (-v)) = v - u + u * Real.exp (-v) by
    field_simp] at this
  nlinarith

lemma g3_D_anti {a : ℝ} (ha : 0 ≤ a) :
    Antitone fun n : ℕ ↦ (1 - Real.exp (-((n + 1) * a))) / ((n : ℝ) + 1) ^ 2 := by
  refine antitone_nat_of_succ_le fun n ↦ ?_
  have h1 : (0 : ℝ) < (n : ℝ) + 1 := by positivity
  have h := g3_one_sub_exp_slope (u := ((n : ℝ) + 1) * a) (v := ((n : ℝ) + 1 + 1) * a)
    (by positivity) (by nlinarith)
  have h0 : 0 ≤ 1 - Real.exp (-(((n : ℝ) + 1) * a)) := by
    have := Real.exp_le_one_iff.2 (show -(((n : ℝ) + 1) * a) ≤ 0 by
      have : 0 ≤ ((n : ℝ) + 1) * a := by positivity
      linarith)
    linarith
  push_cast
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  rcases eq_or_lt_of_le ha with ha0 | ha0
  · subst ha0; simp
  · have h' : ((n : ℝ) + 1) * (1 - Real.exp (-(((n : ℝ) + 1 + 1) * a))) ≤
        ((n : ℝ) + 1 + 1) * (1 - Real.exp (-(((n : ℝ) + 1) * a))) := by
      have := mul_le_mul_of_nonneg_left h (inv_nonneg.2 ha0.le)
      have e1 : a⁻¹ * (((n : ℝ) + 1) * a * (1 - Real.exp (-(((n : ℝ) + 1 + 1) * a)))) =
          ((n : ℝ) + 1) * (1 - Real.exp (-(((n : ℝ) + 1 + 1) * a))) := by field_simp
      have e2 : a⁻¹ * (((n : ℝ) + 1 + 1) * a * (1 - Real.exp (-(((n : ℝ) + 1) * a)))) =
          ((n : ℝ) + 1 + 1) * (1 - Real.exp (-(((n : ℝ) + 1) * a))) := by field_simp
      linarith
    nlinarith

/-- `‖D(ω, a)‖ ≤ 2a/‖1 − ω‖` for `ω ≠ 1`. -/
lemma g3_D_bound {ω : ℂ} (hω : ‖ω‖ = 1) (hω1 : ω ≠ 1) {a : ℝ} (ha : 0 ≤ a) :
    ‖g3_D ω a‖ ≤ 2 * a / ‖1 - ω‖ := by
  refine (g3_abel hω.le hω1 (g3_D_anti ha) (fun n ↦ (g3_D_term_le a ha n).1)
    (g3_summable_D ω hω ha)).trans ?_
  have : 0 < ‖1 - ω‖ := norm_pos_iff.2 (sub_ne_zero.2 (Ne.symm hω1))
  gcongr
  simp only [Nat.cast_zero, zero_add, one_mul, one_pow, div_one]
  linarith [Real.add_one_le_exp (-a)]

lemma g3_D_one (a : ℝ) : g3_D 1 a =
    ((∑' n : ℕ, (1 - Real.exp (-((n + 1) * a))) / ((n : ℝ) + 1) ^ 2 : ℝ) : ℂ) := by
  rw [g3_D, ofReal_tsum]; simp

lemma g3_harm_eq (L : ℕ) : ∑ n ∈ range L, 1 / ((n : ℝ) + 1) = (harmonic L : ℝ) := by
  simp [harmonic]

/-- `D(1, a) = a log(1/a) + O(a)` for `0 < a ≤ 1`. -/
lemma g3_D_one_bounds {a : ℝ} (ha : 0 < a) (ha1 : a ≤ 1) :
    a * Real.log (1 / a) - a ≤
        ∑' n : ℕ, (1 - Real.exp (-((n + 1) * a))) / ((n : ℝ) + 1) ^ 2 ∧
      ∑' n : ℕ, (1 - Real.exp (-((n + 1) * a))) / ((n : ℝ) + 1) ^ 2 ≤
        a * Real.log (1 / a) + 3 * a := by
  set ψ : ℕ → ℝ := fun n ↦ (1 - Real.exp (-((n + 1) * a))) / ((n : ℝ) + 1) ^ 2
  have hψ0 : ∀ n, 0 ≤ ψ n := fun n ↦ (g3_D_term_le a ha.le n).1
  have hs : Summable ψ := g3_summable_inv_sq.of_nonneg_of_le hψ0 fun n ↦ (g3_D_term_le a ha.le n).2
  set L := ⌊1 / a⌋₊
  have h1a : 1 ≤ 1 / a := by rw [le_div_iff₀ ha]; linarith
  have hL1 : 1 ≤ L := Nat.le_floor (by simpa using h1a)
  have hLa : (L : ℝ) ≤ 1 / a := Nat.floor_le (by positivity)
  have hLa' : 1 / a < (L : ℝ) + 1 := Nat.lt_floor_add_one _
  have hL0 : (0 : ℝ) < L := by exact_mod_cast hL1
  have hLa2 : (L : ℝ) * a ≤ 1 := by rwa [le_div_iff₀ ha] at hLa
  constructor
  · have hlow : ∀ n ∈ range L, a / ((n : ℝ) + 1) - a ^ 2 ≤ ψ n := fun n hn ↦ by
      have hn : (n : ℝ) + 1 ≤ L := by
        have := mem_range.1 hn; exact_mod_cast this
      set y := ((n : ℝ) + 1) * a
      have hy0 : 0 ≤ y := by positivity
      have hy1 : y ≤ 1 := by nlinarith
      have he : Real.exp (-y) * (1 + y) ≤ 1 := by
        have h1 : y + 1 ≤ Real.exp y := Real.add_one_le_exp y
        have h2 : Real.exp (-y) * Real.exp y = 1 := by rw [← Real.exp_add]; simp
        nlinarith [Real.exp_pos (-y)]
      have hk : y - y ^ 2 ≤ 1 - Real.exp (-y) := by
        have : Real.exp (-y) ≤ 1 - y + y ^ 2 := by
          have h3 : 0 ≤ y ^ 3 := by positivity
          nlinarith [Real.exp_pos (-y)]
        nlinarith
      simp only [ψ]
      rw [le_div_iff₀ (by positivity)]
      have : (a / ((n : ℝ) + 1) - a ^ 2) * ((n : ℝ) + 1) ^ 2 = y - y ^ 2 := by
        simp only [y]; field_simp
      rw [this]; exact hk
    have h1 := sum_le_sum hlow
    rw [sum_sub_distrib, sum_const, card_range, nsmul_eq_mul] at h1
    have h2 : ∑ n ∈ range L, a / ((n : ℝ) + 1) = a * (harmonic L : ℝ) := by
      rw [← g3_harm_eq, mul_sum]; exact sum_congr rfl fun n _ ↦ by ring
    have h3 := log_add_one_le_harmonic L
    have h4 : Real.log (1 / a) ≤ Real.log ((L + 1 : ℕ) : ℝ) :=
      Real.log_le_log (by positivity) (by push_cast; linarith)
    have h5 := hs.sum_le_tsum (range L) (fun n _ ↦ hψ0 n)
    nlinarith
  · have hL2 : 1 / (L : ℝ) ≤ 2 * a := by
      rw [div_le_iff₀ hL0]
      rcases lt_or_ge (1 / a) 2 with h2 | h2
      · have : L = 1 := by
          have : L < 2 := Nat.floor_lt (by positivity) |>.2 (by exact_mod_cast h2)
          omega
        rw [this]; push_cast
        have : 1 < 2 * a := by rw [div_lt_iff₀ ha] at h2; linarith
        linarith
      · have : 1 / a - 1 < L := by linarith
        have : 1 ≤ a * (L + 1) := by rw [div_lt_iff₀ ha] at hLa'; linarith
        nlinarith
    have htail : ∀ K : ℕ, ∑ n ∈ range K, ψ (L + n) ≤ 2 * a := fun K ↦ by
      have hle : ∀ n ∈ range K, ψ (L + n) ≤
          1 / ((L : ℝ) + n) - 1 / ((L : ℝ) + (n + 1 : ℕ)) := fun n _ ↦ by
        refine (g3_D_term_le a ha.le (L + n)).2.trans ?_
        have h0 : (0 : ℝ) < (L : ℝ) + n := by positivity
        push_cast
        rw [div_sub_div _ _ h0.ne' (by positivity), div_le_div_iff₀ (by positivity) (by positivity)]
        nlinarith
      refine (sum_le_sum hle).trans ?_
      rw [sum_range_sub' (fun n : ℕ ↦ 1 / ((L : ℝ) + n))]
      simp only [Nat.cast_zero, add_zero]
      have : 0 ≤ 1 / ((L : ℝ) + K) := by positivity
      linarith
    have hhead : ∑ n ∈ range L, ψ n ≤ a * (1 + Real.log (1 / a)) := by
      have hle : ∀ n ∈ range L, ψ n ≤ a * (1 / ((n : ℝ) + 1)) := fun n _ ↦ by
        simp only [ψ]
        have h1 : 1 - Real.exp (-((n + 1) * a)) ≤ ((n : ℝ) + 1) * a := by
          linarith [Real.add_one_le_exp (-((n + 1) * a))]
        rw [div_le_iff₀ (by positivity)]
        calc _ ≤ ((n : ℝ) + 1) * a := h1
          _ = _ := by field_simp
      refine (sum_le_sum hle).trans ?_
      rw [← mul_sum, g3_harm_eq]
      have h3 := harmonic_le_one_add_log L
      have h4 : Real.log L ≤ Real.log (1 / a) := Real.log_le_log hL0 hLa
      nlinarith
    refine hs.tsum_le_of_sum_range_le fun N ↦ ?_
    calc ∑ n ∈ range N, ψ n ≤ ∑ n ∈ range (L + N), ψ n :=
          sum_le_sum_of_subset_of_nonneg (range_mono (Nat.le_add_left N L)) fun n _ _ ↦ hψ0 n
      _ = ∑ n ∈ range L, ψ n + ∑ n ∈ range N, ψ (L + n) := sum_range_add _ _ _
      _ ≤ a * (1 + Real.log (1 / a)) + 2 * a := add_le_add hhead (htail N)
      _ = _ := by ring

/-! ### One block `(ωe^{−a}; e^{−c})_∞` -/

lemma g3_one_sub_exp_ge {a : ℝ} (ha : 0 ≤ a) (ha1 : a ≤ 1) : a / 2 ≤ 1 - Real.exp (-a) := by
  have h1 : a + 1 ≤ Real.exp a := Real.add_one_le_exp a
  have h2 : Real.exp (-a) * Real.exp a = 1 := by rw [← Real.exp_add]; simp
  nlinarith [Real.exp_pos (-a)]

/-- The exact form: `Re σ(x, e^{−c}) − Re Li₂(ω)/c + Re D(ω, a)/c + ½ log‖1 − x‖` is at most
`2c g(0)/‖1 − x‖` in absolute value, for `x = ωe^{−a}`. -/
lemma g3_block_exact {ω : ℂ} (hω : ‖ω‖ = 1) {a c : ℝ} (ha : 0 < a) (hc : 0 < c) :
    |(g3_σ (ω * (Real.exp (-a) : ℂ)) (Real.exp (-c) : ℂ)).re - (g3_Li2 ω).re / c +
        (g3_D ω a).re / c + Real.log ‖1 - ω * (Real.exp (-a) : ℂ)‖ / 2| ≤
      2 * c * g3_gf 0 / ‖1 - ω * (Real.exp (-a) : ℂ)‖ := by
  set x := ω * (Real.exp (-a) : ℂ)
  have hx : ‖x‖ < 1 := by
    rw [norm_mul, hω, one_mul, Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le]
    exact Real.exp_lt_one_iff.2 (by linarith)
  obtain ⟨-, hdec⟩ := g3_sigma_decomp hx hc
  have hS := g3_gsum_bound hx hc
  set S := ∑' n : ℕ, x ^ (n + 1) * (g3_gf ((n + 1) * c) : ℂ)
  rw [hdec, g3_Li2_shift hω ha.le]
  have e : (((g3_Li2 ω - g3_D ω a) / c - Complex.log (1 - x) / 2 + c * S).re -
      (g3_Li2 ω).re / c + (g3_D ω a).re / c + Real.log ‖1 - x‖ / 2) = c * S.re := by
    simp only [add_re, sub_re, div_ofNat_re, Complex.log_re, div_ofReal_re,
      ofReal_re, ofReal_im, zero_mul, sub_zero, mul_re]
    ring
  rw [e, abs_mul, abs_of_pos hc]
  calc c * |S.re| ≤ c * ‖S‖ := by gcongr; exact Complex.abs_re_le_norm _
    _ ≤ c * (2 * g3_gf 0 / ‖1 - x‖) := by gcongr
    _ = _ := by ring

lemma g3_abs_log_le {y ρ : ℝ} (hρ : 0 < ρ) (h1 : ρ ≤ y) (h2 : y ≤ 2) :
    |Real.log y| ≤ Real.log 2 + |Real.log ρ| := by
  have hy : 0 < y := hρ.trans_le h1
  rw [abs_le]
  constructor
  · have := Real.log_le_log hρ h1
    have := neg_abs_le (Real.log ρ)
    have : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
    linarith
  · have := Real.log_le_log hy h2
    have := abs_nonneg (Real.log ρ)
    linarith

/-- A block with `ω ≠ 1`: `|Re σ − Re Li₂(ω)/c|` is bounded when `a ≤ Λc`, `c ≤ 1`. -/
lemma g3_block_ne {ω : ℂ} (hω : ‖ω‖ = 1) (hω1 : ω ≠ 1) {ρ : ℝ} (hρ : 0 < ρ)
    (hray : ∀ r : ℝ, 0 ≤ r → ρ ≤ ‖1 - ω * r‖) {Λ a c : ℝ} (ha : 0 < a) (hc : 0 < c)
    (hc1 : c ≤ 1) (haΛ : a ≤ Λ * c) :
    |(g3_σ (ω * (Real.exp (-a) : ℂ)) (Real.exp (-c) : ℂ)).re - (g3_Li2 ω).re / c| ≤
      2 * Λ / ‖1 - ω‖ + (Real.log 2 + |Real.log ρ|) / 2 + 2 * g3_gf 0 / ρ := by
  have h := g3_block_exact hω ha hc
  have hn1 : 0 < ‖1 - ω‖ := norm_pos_iff.2 (sub_ne_zero.2 (Ne.symm hω1))
  have hr := hray (Real.exp (-a)) (Real.exp_pos _).le
  have hx2 : ‖1 - ω * (Real.exp (-a) : ℂ)‖ ≤ 2 := by
    refine (norm_sub_le _ _).trans ?_
    rw [norm_one, norm_mul, hω, one_mul, Complex.norm_real,
      Real.norm_of_nonneg (Real.exp_pos _).le]
    linarith [Real.exp_le_one_iff.2 (show -a ≤ 0 by linarith)]
  have hD := g3_D_bound hω hω1 ha.le
  have hDre : |(g3_D ω a).re / c| ≤ 2 * Λ / ‖1 - ω‖ := by
    rw [abs_div, abs_of_pos hc, div_le_iff₀ hc]
    calc |(g3_D ω a).re| ≤ ‖g3_D ω a‖ := Complex.abs_re_le_norm _
      _ ≤ 2 * a / ‖1 - ω‖ := hD
      _ ≤ 2 * (Λ * c) / ‖1 - ω‖ := by gcongr
      _ = _ := by ring
  have hlog := g3_abs_log_le hρ hr hx2
  have hE : 2 * c * g3_gf 0 / ‖1 - ω * (Real.exp (-a) : ℂ)‖ ≤ 2 * g3_gf 0 / ρ := by
    have := g3_gf_nonneg 0
    calc _ ≤ 2 * 1 * g3_gf 0 / ‖1 - ω * (Real.exp (-a) : ℂ)‖ := by gcongr
      _ ≤ _ := by rw [mul_one]; gcongr
  have := abs_add_three ((g3_σ (ω * (Real.exp (-a) : ℂ)) (Real.exp (-c) : ℂ)).re -
    (g3_Li2 ω).re / c + (g3_D ω a).re / c + Real.log ‖1 - ω * (Real.exp (-a) : ℂ)‖ / 2)
    (-((g3_D ω a).re / c)) (-(Real.log ‖1 - ω * (Real.exp (-a) : ℂ)‖ / 2))
  rw [abs_neg, abs_neg, abs_div (Real.log _), abs_two] at this
  have e : (g3_σ (ω * (Real.exp (-a) : ℂ)) (Real.exp (-c) : ℂ)).re - (g3_Li2 ω).re / c +
      (g3_D ω a).re / c + Real.log ‖1 - ω * (Real.exp (-a) : ℂ)‖ / 2 + -((g3_D ω a).re / c) +
      -(Real.log ‖1 - ω * (Real.exp (-a) : ℂ)‖ / 2) =
      (g3_σ (ω * (Real.exp (-a) : ℂ)) (Real.exp (-c) : ℂ)).re - (g3_Li2 ω).re / c := by ring
  rw [e] at this
  linarith

/-- The block with `ω = 1`: `Re σ(e^{−a}, e^{−c}) = Re Li₂(1)/c − (a/c − ½) log(1/a) + O(1)`
when `a ≤ 1`, `a ≤ Λc`, `c ≤ Λ′a`. -/
lemma g3_block_one {Λ Λ' a c : ℝ} (ha : 0 < a) (ha1 : a ≤ 1) (hc : 0 < c) (haΛ : a ≤ Λ * c)
    (hcΛ : c ≤ Λ' * a) :
    |(g3_σ (1 * (Real.exp (-a) : ℂ)) (Real.exp (-c) : ℂ)).re - (g3_Li2 1).re / c +
        (a / c - 1 / 2) * Real.log (1 / a)| ≤ 3 * Λ + Real.log 2 / 2 + 4 * g3_gf 0 * Λ' := by
  have h := g3_block_exact (ω := 1) (by simp) ha hc
  have hE1 : Real.exp (-a) < 1 := Real.exp_lt_one_iff.2 (by linarith)
  have hge := g3_one_sub_exp_ge ha.le ha1
  have hle : 1 - Real.exp (-a) ≤ a := by linarith [Real.add_one_le_exp (-a)]
  have hn : ‖1 - 1 * (Real.exp (-a) : ℂ)‖ = 1 - Real.exp (-a) := by
    rw [one_mul, ← ofReal_one, ← ofReal_sub, Complex.norm_real, Real.norm_of_nonneg (by linarith)]
  rw [hn] at h
  have hDr : (g3_D 1 a).re =
      ∑' n : ℕ, (1 - Real.exp (-((n + 1) * a))) / ((n : ℝ) + 1) ^ 2 := by
    rw [g3_D_one, ofReal_re]
  rw [hDr] at h
  obtain ⟨d1, d2⟩ := g3_D_one_bounds ha ha1
  set Dr := ∑' n : ℕ, (1 - Real.exp (-((n + 1) * a))) / ((n : ℝ) + 1) ^ 2
  have hl1 : Real.log (1 - Real.exp (-a)) ≤ Real.log a := Real.log_le_log (by linarith) hle
  have hl2 : Real.log (a / 2) ≤ Real.log (1 - Real.exp (-a)) := Real.log_le_log (by positivity) hge
  rw [Real.log_div ha.ne' two_ne_zero] at hl2
  have hla : Real.log (1 / a) = -Real.log a := by rw [one_div, Real.log_inv]
  have hE : 2 * c * g3_gf 0 / (1 - Real.exp (-a)) ≤ 4 * g3_gf 0 * Λ' := by
    have hG := g3_gf_nonneg 0
    have hΛ' : 0 < Λ' := by
      by_contra hn; push Not at hn; nlinarith
    rw [div_le_iff₀ (by linarith)]
    have h1 : 2 * c * g3_gf 0 ≤ 2 * (Λ' * a) * g3_gf 0 := by gcongr
    have h2 : 2 * (Λ' * a) * g3_gf 0 ≤ 4 * g3_gf 0 * Λ' * (1 - Real.exp (-a)) := by
      have := mul_le_mul_of_nonneg_left hge (by positivity : (0 : ℝ) ≤ 4 * g3_gf 0 * Λ')
      nlinarith
    linarith
  have hDc : |Dr / c - a / c * Real.log (1 / a)| ≤ 3 * Λ := by
    have hac : a / c ≤ Λ := by rw [div_le_iff₀ hc]; linarith
    rw [abs_le]
    constructor
    · have : (a * Real.log (1 / a) - a) / c ≤ Dr / c := by gcongr
      have e : (a * Real.log (1 / a) - a) / c = a / c * Real.log (1 / a) - a / c := by ring
      have : 0 ≤ a / c := by positivity
      linarith
    · have : Dr / c ≤ (a * Real.log (1 / a) + 3 * a) / c := by gcongr
      have e : (a * Real.log (1 / a) + 3 * a) / c = a / c * Real.log (1 / a) + 3 * (a / c) := by
        ring
      linarith
  rw [abs_le] at h hDc ⊢
  have hl2' : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
  constructor <;> nlinarith [h.1, h.2, hDc.1, hDc.2]

/-! ### Splitting into blocks, and the distribution relation -/

/-- `σ(x, Q) = Σ_{r<m} σ(xQʳ, Qᵐ)`. -/
lemma g3_sigma_split {x Q : ℂ} (hx : ‖x‖ < 1) (hQ : ‖Q‖ < 1) {m : ℕ} (hm : 0 < m) :
    g3_σ x Q = ∑ r ∈ range m, g3_σ (x * Q ^ r) (Q ^ m) := by
  have hxr : ∀ r : ℕ, ‖x * Q ^ r‖ < 1 := fun r ↦ by
    rw [norm_mul, norm_pow]
    exact (mul_le_of_le_one_right (norm_nonneg _) (pow_le_one₀ (norm_nonneg _) hQ.le)).trans_lt hx
  have hQm : ‖Q ^ m‖ < 1 := by rw [norm_pow]; exact pow_lt_one₀ (norm_nonneg _) hQ hm.ne'
  simp only [g3_σ]
  rw [← Summable.tsum_finsetSum (fun r _ ↦ (g3_poch_eq_exp (hxr r) hQm).1)]
  refine tsum_congr fun n ↦ ?_
  have hQn : Q ^ (n + 1) ≠ 1 := fun h ↦ by
    have := congrArg norm h
    rw [norm_one, norm_pow] at this
    exact absurd this (pow_lt_one₀ (norm_nonneg _) hQ (by omega)).ne
  have hQnm : (Q ^ m) ^ (n + 1) ≠ 1 := fun h ↦ by
    have := congrArg norm h
    rw [norm_one, norm_pow] at this
    exact absurd this (pow_lt_one₀ (norm_nonneg _) hQm (by omega)).ne
  have hg : ∑ r ∈ range m, (Q ^ (n + 1)) ^ r = (1 - (Q ^ m) ^ (n + 1)) / (1 - Q ^ (n + 1)) := by
    rw [eq_div_iff (sub_ne_zero.2 (Ne.symm hQn)), mul_comm, mul_neg_geom_sum, ← pow_mul,
      ← pow_mul, mul_comm]
  have e : ∀ r ∈ range m, (x * Q ^ r) ^ (n + 1) / ((n + 1) * (1 - (Q ^ m) ^ (n + 1))) =
      x ^ (n + 1) / ((n + 1) * (1 - (Q ^ m) ^ (n + 1))) * (Q ^ (n + 1)) ^ r := fun r _ ↦ by
    rw [mul_pow, ← pow_mul, ← pow_mul, mul_comm r]; ring
  rw [sum_congr rfl e, ← mul_sum, hg]
  have h1 : (1 : ℂ) - (Q ^ m) ^ (n + 1) ≠ 0 := sub_ne_zero.2 (Ne.symm hQnm)
  have h2 : (1 : ℂ) - Q ^ (n + 1) ≠ 0 := sub_ne_zero.2 (Ne.symm hQn)
  have hn : ((n : ℂ) + 1) ≠ 0 := by exact_mod_cast Nat.succ_ne_zero n
  field_simp

/-- The distribution relation `Σ_{r<m} Li₂(zζʳ) = Li₂(zᵐ)/m`. -/
lemma g3_Li2_dist {ζ z : ℂ} {m : ℕ} (hm : 0 < m) (hζ : IsPrimitiveRoot ζ m) (hz : ‖z‖ ≤ 1) :
    ∑ r ∈ range m, g3_Li2 (z * ζ ^ r) = g3_Li2 (z ^ m) / m := by
  have hzr : ∀ r : ℕ, ‖z * ζ ^ r‖ ≤ 1 := fun r ↦ by
    rw [norm_mul, norm_pow, hζ.norm'_eq_one hm.ne', one_pow, mul_one]; exact hz
  have hzm : ‖z ^ m‖ ≤ 1 := by rw [norm_pow]; exact pow_le_one₀ (norm_nonneg _) hz
  simp only [g3_Li2]
  rw [← Summable.tsum_finsetSum (fun r _ ↦ g3_summable_Li2' (hzr r))]
  set f : ℕ → ℂ := fun n ↦ ∑ r ∈ range m, (z * ζ ^ r) ^ (n + 1) / ((n + 1 : ℂ) ^ 2)
  set e : ℕ → ℕ := fun k ↦ m * k + (m - 1)
  have he1 : ∀ k, e k + 1 = m * (k + 1) := fun k ↦ by simp only [e]; rw [mul_add, mul_one]; omega
  have heinj : Function.Injective e := fun a b h ↦ by
    simp only [e] at h
    exact Nat.eq_of_mul_eq_mul_left hm (by omega)
  have hf : ∀ n, f n = if m ∣ n + 1 then m * (z ^ (n + 1) / ((n + 1 : ℂ) ^ 2)) else 0 := by
    intro n
    have e1 : f n = z ^ (n + 1) / ((n + 1 : ℂ) ^ 2) * ∑ r ∈ range m, (ζ ^ (n + 1)) ^ r := by
      simp only [f]; rw [mul_sum]
      exact sum_congr rfl fun r _ ↦ by rw [mul_pow, ← pow_mul, ← pow_mul, mul_comm r]; ring
    rw [e1]
    split_ifs with hd
    · have : ζ ^ (n + 1) = 1 := (hζ.pow_eq_one_iff_dvd _).2 hd
      rw [this]; simp; ring
    · have hne : ζ ^ (n + 1) ≠ 1 := fun h ↦ hd ((hζ.pow_eq_one_iff_dvd _).1 h)
      have : ∑ r ∈ range m, (ζ ^ (n + 1)) ^ r = 0 := by
        have h := geom_sum_mul_neg (ζ ^ (n + 1)) m
        have h1 : (ζ ^ (n + 1)) ^ m = 1 := by
          rw [← pow_mul, mul_comm, pow_mul, hζ.pow_eq_one, one_pow]
        rw [h1, sub_self] at h
        exact (mul_eq_zero.1 h).resolve_right (sub_ne_zero.2 (Ne.symm hne))
      rw [this, mul_zero]
  have hsupp : ∀ n ∉ Set.range e, f n = 0 := fun n hn ↦ by
    rw [hf, ite_eq_right_iff.2 (fun h ↦ absurd h ?_)]
    rintro ⟨k, hk⟩
    have : 1 ≤ k := by
      rcases Nat.eq_zero_or_pos k with h | h
      · simp [h] at hk
      · exact h
    exact hn ⟨k - 1, by simp only [e]; zify [this, hm] at hk ⊢; nlinarith⟩
  have hL := (g3_summable_Li2' hzm).hasSum.div_const (m : ℂ)
  have hcomp : HasSum (f ∘ e) (∑' l : ℕ, (z ^ m) ^ (l + 1) / ((l + 1 : ℂ) ^ 2) / m) := by
    rw [tsum_div_const]
    refine hL.congr_fun fun k ↦ ?_
    simp only [Function.comp, hf, he1, dvd_mul_right, ite_true]
    have hm0 : (m : ℂ) ≠ 0 := Nat.cast_ne_zero.2 hm.ne'
    have hk : ((k : ℂ) + 1) ≠ 0 := by exact_mod_cast Nat.succ_ne_zero k
    rw [show ((e k : ℕ) : ℂ) + 1 = (m : ℂ) * ((k : ℂ) + 1) by exact_mod_cast he1 k, ← pow_mul]
    field_simp
  rw [← tsum_div_const]
  exact ((heinj.hasSum_iff hsupp).1 hcomp).tsum_eq

/-! ### `σ(x₀e^{−μt}, Q₀e^{−Bt})` up to `O(1)` -/

/-- One block along the ray: `a = λt`, `c = νt`. -/
lemma g3_block_t {ω : ℂ} (hω : ‖ω‖ = 1) {lam ν : ℝ} (hl : 0 < lam) (hν : 0 < ν) :
    ∃ K, ∀ t : ℝ, 0 < t → lam * t ≤ 1 → ν * t ≤ 1 →
      |(g3_σ (ω * (Real.exp (-(lam * t)) : ℂ)) (Real.exp (-(ν * t)) : ℂ)).re -
        (g3_Li2 ω).re / (ν * t) + (if ω = 1 then lam / ν - 1 / 2 else 0) * Real.log (1 / t)| ≤
        K := by
  by_cases h1 : ω = 1
  · subst h1
    refine ⟨3 * (lam / ν) + Real.log 2 / 2 + 4 * g3_gf 0 * (ν / lam) +
      |lam / ν - 1 / 2| * |Real.log lam|, fun t ht hlt hνt ↦ ?_⟩
    have h := g3_block_one (Λ := lam / ν) (Λ' := ν / lam) (a := lam * t) (c := ν * t)
      (by positivity) hlt (by positivity)
      (le_of_eq (by field_simp)) (le_of_eq (by field_simp))
    simp only [ite_true]
    have hlog : Real.log (1 / (lam * t)) = Real.log (1 / t) - Real.log lam := by
      rw [one_div, Real.log_inv, Real.log_mul hl.ne' ht.ne', one_div, Real.log_inv]; ring
    rw [hlog, show lam * t / (ν * t) = lam / ν by field_simp] at h
    have e : (g3_σ (1 * (Real.exp (-(lam * t)) : ℂ)) (Real.exp (-(ν * t)) : ℂ)).re -
        (g3_Li2 1).re / (ν * t) + (lam / ν - 1 / 2) * Real.log (1 / t) =
        ((g3_σ (1 * (Real.exp (-(lam * t)) : ℂ)) (Real.exp (-(ν * t)) : ℂ)).re -
          (g3_Li2 1).re / (ν * t) + (lam / ν - 1 / 2) * (Real.log (1 / t) - Real.log lam)) +
        (lam / ν - 1 / 2) * Real.log lam := by ring
    rw [e]
    refine (abs_add_le _ _).trans (add_le_add h ?_)
    rw [abs_mul]
  · obtain ⟨ρ, hρ, hray⟩ := g3_ray hω h1
    refine ⟨2 * (lam / ν) / ‖1 - ω‖ + (Real.log 2 + |Real.log ρ|) / 2 + 2 * g3_gf 0 / ρ,
      fun t ht hlt hνt ↦ ?_⟩
    simp only [h1, ite_false, zero_mul, add_zero]
    exact g3_block_ne hω h1 hρ hray (by positivity) (by positivity) hνt
      (le_of_eq (by field_simp))

/-- `κ(x₀, μ) = Σ_{r<m, x₀Q₀ʳ = 1} ((μ + rB)/(mB) − 1/2)`. -/
def g3_κ (m : ℕ) (Q₀ x₀ : ℂ) (B : ℕ) (μ : ℝ) : ℝ :=
  ∑ r ∈ range m, if x₀ * Q₀ ^ r = 1 then (μ + r * B) / (m * B) - 1 / 2 else 0

variable {m : ℕ} {Q₀ x₀ : ℂ} {B : ℕ}

/-- `Re σ(x₀e^{−μt}, Q₀e^{−Bt}) = R(x₀^m)/(m²Bt) − κ log(1/t) + O(1)` for `μ > 0`. -/
lemma g3_sigma_exact (hm : 0 < m) (hq : IsPrimitiveRoot Q₀ m) (hx : ‖x₀‖ = 1) (hB : 0 < B)
    {μ : ℝ} (hμ : 0 < μ) : ∃ K, ∀ t : ℝ, 0 < t → t ≤ 1 / (μ + m * B) →
      |(g3_σ (g3_xt x₀ μ t) (g3_Qt Q₀ B t)).re - g3_R (x₀ ^ m) / (m * (m * B * t)) +
        g3_κ m Q₀ x₀ B μ * Real.log (1 / t)| ≤ K := by
  have hQ1 : ‖Q₀‖ = 1 := hq.norm'_eq_one hm.ne'
  have hmR : (0 : ℝ) < m := by exact_mod_cast hm
  have hBR : (0 : ℝ) < B := by exact_mod_cast hB
  have hblk : ∀ r : ℕ, ∃ K, ∀ t : ℝ, 0 < t → (μ + r * B) * t ≤ 1 → (m * B) * t ≤ 1 →
      |(g3_σ ((x₀ * Q₀ ^ r) * (Real.exp (-((μ + r * B) * t)) : ℂ))
          (Real.exp (-((m * B) * t)) : ℂ)).re - (g3_Li2 (x₀ * Q₀ ^ r)).re / ((m * B) * t) +
        (if x₀ * Q₀ ^ r = 1 then (μ + r * B) / (m * B) - 1 / 2 else 0) * Real.log (1 / t)| ≤ K :=
    fun r ↦ g3_block_t (by rw [norm_mul, norm_pow, hx, hQ1]; simp) (by positivity)
      (by positivity)
  choose K hK using hblk
  refine ⟨∑ r ∈ range m, K r, fun t ht ht1 ↦ ?_⟩
  have hsum : μ * t + m * B * t ≤ 1 := by
    rw [le_div_iff₀ (by positivity)] at ht1; linarith
  have hx' : ‖g3_xt x₀ μ t‖ < 1 := by
    rw [g3_norm_xt hx]; exact Real.exp_lt_one_iff.2 (by nlinarith)
  have hQ' : ‖g3_Qt Q₀ B t‖ < 1 := by
    rw [g3_norm_Qt hQ1]; exact Real.exp_lt_one_iff.2 (by nlinarith)
  rw [g3_sigma_split hx' hQ' hm]
  have hQm : g3_Qt Q₀ B t ^ m = (Real.exp (-((m * B) * t)) : ℂ) := by
    rw [g3_Qt, mul_pow, hq.pow_eq_one, one_mul, ← ofReal_pow, ← Real.exp_nat_mul]
    congr 2; ring
  have hy : ∀ r : ℕ, g3_xt x₀ μ t * g3_Qt Q₀ B t ^ r =
      (x₀ * Q₀ ^ r) * (Real.exp (-((μ + r * B) * t)) : ℂ) := fun r ↦ by
    rw [g3_xt_mul_Qt_pow, g3_xt]
  simp only [hy, hQm]
  have hdist := g3_Li2_dist hm hq hx.le
  have hmain : g3_R (x₀ ^ m) / (m * (m * B * t)) =
      ∑ r ∈ range m, (g3_Li2 (x₀ * Q₀ ^ r)).re / ((m * B) * t) := by
    rw [← sum_div, ← re_sum, hdist, div_natCast_re]
    field_simp
  rw [hmain, g3_κ, sum_mul, re_sum, ← sum_sub_distrib, ← sum_add_distrib]
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun r hr ↦ ?_)
  have hr : (r : ℝ) ≤ m := by exact_mod_cast (mem_range.1 hr).le
  have hμt := mul_pos hμ ht
  have hrB : (r : ℝ) * B * t ≤ m * B * t := by gcongr
  refine hK r t ht (by linarith [show (μ + r * B) * t = μ * t + r * B * t by ring]) (by linarith)

/-! ### The coefficients `κ` -/

lemma g3_κ_zero (hq : IsPrimitiveRoot Q₀ m) (hx : x₀ ^ m ≠ 1) (μ : ℝ) :
    g3_κ m Q₀ x₀ B μ = 0 := by
  refine sum_eq_zero fun r _ ↦ ?_
  split_ifs with h
  swap; · rfl
  exfalso; refine hx ?_
  have := congrArg (· ^ m) h
  simp only [one_pow, mul_pow] at this
  rwa [← pow_mul, mul_comm r, pow_mul, hq.pow_eq_one, one_pow, mul_one] at this

lemma g3_κ_eq (hq : IsPrimitiveRoot Q₀ m) {r₀ : ℕ} (hr₀ : r₀ < m)
    (h : x₀ * Q₀ ^ r₀ = 1) (μ : ℝ) : g3_κ m Q₀ x₀ B μ = (μ + r₀ * B) / (m * B) - 1 / 2 := by
  rw [g3_κ, sum_eq_single r₀]
  · simp only [h, ite_true]
  · intro r hr hne
    split_ifs with h'
    swap; · rfl
    exfalso; refine hne (hq.pow_inj (mem_range.1 hr) hr₀ ?_)
    have hx0 : x₀ ≠ 0 := left_ne_zero_of_mul_eq_one h
    exact mul_left_cancel₀ hx0 (h'.trans h.symm)
  · intro h'; exact absurd (mem_range.2 hr₀) h'

lemma g3_κ_QQ (hm : 0 < m) (hq : IsPrimitiveRoot Q₀ m) (hB : 0 < B) :
    g3_κ m Q₀ Q₀ B B = 1 / 2 := by
  rw [g3_κ_eq hq (r₀ := m - 1) (by omega)
    (by rw [← pow_succ', Nat.sub_add_cancel hm, hq.pow_eq_one])]
  have hmR : (0 : ℝ) < m := by exact_mod_cast hm
  have hBR : (0 : ℝ) < B := by exact_mod_cast hB
  rw [Nat.cast_sub hm]; field_simp; ring

/-- `κ(x₀, μ) + κ(Q₀/x₀, B − μ) = 0`. -/
lemma g3_κ_pair (hm : 0 < m) (hq : IsPrimitiveRoot Q₀ m) (hB : 0 < B) (hx0 : x₀ ≠ 0) (μ : ℝ) :
    g3_κ m Q₀ x₀ B μ + g3_κ m Q₀ (Q₀ / x₀) B (B - μ) = 0 := by
  have hmR : (0 : ℝ) < m := by exact_mod_cast hm
  have hBR : (0 : ℝ) < B := by exact_mod_cast hB
  have hQ0 : Q₀ ≠ 0 := hq.ne_zero hm.ne'
  by_cases hx : x₀ ^ m = 1
  · have : NeZero m := ⟨hm.ne'⟩
    obtain ⟨j, hj, rfl⟩ := hq.eq_pow_of_pow_eq_one hx
    rcases Nat.eq_zero_or_pos j with h0 | h0
    · subst h0
      rw [g3_κ_eq hq (r₀ := 0) hm (by simp), g3_κ_eq hq (r₀ := m - 1) (by omega)
        (by rw [pow_zero, div_one, ← pow_succ', Nat.sub_add_cancel hm, hq.pow_eq_one])]
      rw [Nat.cast_sub hm]; push_cast; field_simp; ring
    · rw [g3_κ_eq hq (r₀ := m - j) (by omega)
        (by rw [← pow_add, Nat.add_sub_cancel' hj.le, hq.pow_eq_one]),
        g3_κ_eq hq (r₀ := j - 1) (by omega) (by
          rw [div_mul_eq_mul_div, ← pow_succ', Nat.sub_add_cancel h0,
            div_self (pow_ne_zero _ hQ0)])]
      rw [Nat.cast_sub hj.le, Nat.cast_sub h0]; push_cast; field_simp; ring
  · have hx' : (Q₀ / x₀) ^ m ≠ 1 := by
      rw [div_pow, hq.pow_eq_one]; intro h
      exact hx (by rw [← inv_eq_one, ← one_div, h])
    rw [g3_κ_zero hq hx, g3_κ_zero hq hx', add_zero]

/-- `κ(x₀Q₀, B) + κ(Q₀/x₀, B) = 0` for `x₀ ≠ 1`. -/
lemma g3_κ_pair0 (hm : 0 < m) (hq : IsPrimitiveRoot Q₀ m) (hB : 0 < B) (hx0 : x₀ ≠ 0)
    (hx1 : x₀ ≠ 1) : g3_κ m Q₀ (x₀ * Q₀) B B + g3_κ m Q₀ (Q₀ / x₀) B B = 0 := by
  have hmR : (0 : ℝ) < m := by exact_mod_cast hm
  have hBR : (0 : ℝ) < B := by exact_mod_cast hB
  have hQ0 : Q₀ ≠ 0 := hq.ne_zero hm.ne'
  by_cases hx : x₀ ^ m = 1
  · have : NeZero m := ⟨hm.ne'⟩
    obtain ⟨j, hj, rfl⟩ := hq.eq_pow_of_pow_eq_one hx
    have h0 : 0 < j := Nat.pos_of_ne_zero fun h ↦ hx1 (by rw [h, pow_zero])
    rw [g3_κ_eq hq (r₀ := m - 1 - j) (by omega)
        (by rw [← pow_succ, ← pow_add, show j + 1 + (m - 1 - j) = m by omega, hq.pow_eq_one]),
      g3_κ_eq hq (r₀ := j - 1) (by omega) (by
          rw [div_mul_eq_mul_div, ← pow_succ', Nat.sub_add_cancel h0,
            div_self (pow_ne_zero _ hQ0)])]
    rw [Nat.cast_sub (by omega : j ≤ m - 1), Nat.cast_sub hm, Nat.cast_sub h0]
    push_cast; field_simp; ring
  · have hx' : (Q₀ / x₀) ^ m ≠ 1 := by
      rw [div_pow, hq.pow_eq_one]; intro h
      exact hx (by rw [← inv_eq_one, ← one_div, h])
    have hx'' : (x₀ * Q₀) ^ m ≠ 1 := by rwa [mul_pow, hq.pow_eq_one, mul_one]
    rw [g3_κ_zero hq hx'', g3_κ_zero hq hx', add_zero]

/-! ### `‖(x; Q)_∞‖` and `‖j(x, Q)‖` up to bounded factors -/

/-- `log ‖(x₀e^{−μt}; Q)_∞‖ = −R(x₀^m)/(m²Bt) + κ log(1/t) + O(1)` for `μ > 0`. -/
lemma g3_poch_exact (hm : 0 < m) (hq : IsPrimitiveRoot Q₀ m) (hx : ‖x₀‖ = 1) (hB : 0 < B)
    {μ : ℝ} (hμ : 0 < μ) : ∃ K, ∀ t : ℝ, 0 < t → t ≤ 1 / (μ + m * B) →
      0 < ‖(g3_xt x₀ μ t; g3_Qt Q₀ B t)_∞‖ ∧
      |Real.log ‖(g3_xt x₀ μ t; g3_Qt Q₀ B t)_∞‖ + g3_R (x₀ ^ m) / (m * (m * B * t)) -
        g3_κ m Q₀ x₀ B μ * Real.log (1 / t)| ≤ K := by
  obtain ⟨K, hK⟩ := g3_sigma_exact hm hq hx hB hμ
  have hQ1 : ‖Q₀‖ = 1 := hq.norm'_eq_one hm.ne'
  refine ⟨K, fun t ht ht1 ↦ ?_⟩
  have hx' : ‖g3_xt x₀ μ t‖ < 1 := by
    rw [g3_norm_xt hx]; exact Real.exp_lt_one_iff.2 (by nlinarith)
  have hQ' : ‖g3_Qt Q₀ B t‖ < 1 := by
    have hBR : (0 : ℝ) < B := by exact_mod_cast hB
    rw [g3_norm_Qt hQ1]; exact Real.exp_lt_one_iff.2 (by nlinarith)
  have he := (g3_poch_eq_exp hx' hQ').2
  have hn : ‖(g3_xt x₀ μ t; g3_Qt Q₀ B t)_∞‖ =
      Real.exp (-(g3_σ (g3_xt x₀ μ t) (g3_Qt Q₀ B t)).re) := by
    rw [he, Complex.norm_exp, neg_re]; rfl
  rw [hn, Real.log_exp]
  refine ⟨Real.exp_pos _, ?_⟩
  rw [← abs_neg]
  convert hK t ht ht1 using 2
  ring

/-- `P(x₀, μ)`: `log ‖j(x₀e^{−μt}, Q)‖ = −M/(m²Bt) + ½ log(1/t) + O(1)` as `t → 0⁺`, with
`M = R(x₀^m) + R(x₀^{−m}) + R(1)`. -/
def g3_Pj (m : ℕ) (Q₀ : ℂ) (B : ℕ) (x₀ : ℂ) (μ : ℝ) : Prop :=
  ∃ K, ∃ t₀ > 0, ∀ t : ℝ, 0 < t → t ≤ t₀ →
    0 < ‖g3_j (g3_xt x₀ μ t) (g3_Qt Q₀ B t)‖ ∧
    |Real.log ‖g3_j (g3_xt x₀ μ t) (g3_Qt Q₀ B t)‖ +
      (g3_R (x₀ ^ m) + g3_R (x₀ ^ m)⁻¹ + g3_R 1) / (m * (m * B * t)) - Real.log (1 / t) / 2| ≤ K

lemma g3_Pj_mid (hm : 0 < m) (hq : IsPrimitiveRoot Q₀ m) (hx : ‖x₀‖ = 1) (hB : 0 < B)
    {μ : ℝ} (hμ : 0 < μ) (hμB : μ < B) : g3_Pj m Q₀ B x₀ μ := by
  have hQ1 : ‖Q₀‖ = 1 := hq.norm'_eq_one hm.ne'
  have hx0 : x₀ ≠ 0 := norm_ne_zero_iff.1 (by rw [hx]; norm_num)
  have hBR : (0 : ℝ) < B := by exact_mod_cast hB
  have hmR : (0 : ℝ) < m := by exact_mod_cast hm
  obtain ⟨K1, h1⟩ := g3_poch_exact hm hq hx hB hμ
  obtain ⟨K2, h2⟩ := g3_poch_exact (x₀ := Q₀ / x₀) hm hq (by rw [norm_div, hx, hQ1, div_one])
    hB (sub_pos.2 hμB)
  obtain ⟨K3, h3⟩ := g3_poch_exact (x₀ := Q₀) hm hq hQ1 hB hBR
  have e2 : (Q₀ / x₀) ^ m = (x₀ ^ m)⁻¹ := by rw [div_pow, hq.pow_eq_one, one_div]
  rw [e2] at h2
  rw [hq.pow_eq_one, g3_κ_QQ hm hq hB] at h3
  have hκ := g3_κ_pair hm hq hB hx0 μ (B := B)
  refine ⟨K1 + K2 + K3, 1 / (2 * B + m * B), by positivity, fun t ht ht1 ↦ ?_⟩
  have hle : ∀ ν : ℝ, 0 < ν → ν ≤ 2 * B → t ≤ 1 / (ν + m * B) := fun ν h0 hν ↦
    ht1.trans (one_div_le_one_div_of_le (by positivity) (by linarith))
  obtain ⟨p1, l1⟩ := h1 t ht (hle μ hμ (by linarith))
  obtain ⟨p2, l2⟩ := h2 t ht (hle _ (by linarith) (by linarith))
  obtain ⟨p3, l3⟩ := h3 t ht (hle _ hBR (by linarith))
  have hj : g3_j (g3_xt x₀ μ t) (g3_Qt Q₀ B t) = (g3_xt x₀ μ t; g3_Qt Q₀ B t)_∞ *
      (g3_xt (Q₀ / x₀) (B - μ) t; g3_Qt Q₀ B t)_∞ * (g3_Qt Q₀ B t; g3_Qt Q₀ B t)_∞ := by
    rw [g3_j, g3_Qt_div_xt hx0]
  rw [← g3_Qt_eq_xt] at p3 l3
  rw [hj, norm_mul, norm_mul]
  refine ⟨by positivity, ?_⟩
  rw [Real.log_mul (by positivity) p3.ne', Real.log_mul p1.ne' p2.ne']
  have e : Real.log ‖(g3_xt x₀ μ t; g3_Qt Q₀ B t)_∞‖ +
      Real.log ‖(g3_xt (Q₀ / x₀) (B - μ) t; g3_Qt Q₀ B t)_∞‖ +
      Real.log ‖(g3_Qt Q₀ B t; g3_Qt Q₀ B t)_∞‖ +
      (g3_R (x₀ ^ m) + g3_R (x₀ ^ m)⁻¹ + g3_R 1) / (m * (m * B * t)) - Real.log (1 / t) / 2 =
      (Real.log ‖(g3_xt x₀ μ t; g3_Qt Q₀ B t)_∞‖ + g3_R (x₀ ^ m) / (m * (m * B * t)) -
        g3_κ m Q₀ x₀ B μ * Real.log (1 / t)) +
      (Real.log ‖(g3_xt (Q₀ / x₀) (B - μ) t; g3_Qt Q₀ B t)_∞‖ +
        g3_R (x₀ ^ m)⁻¹ / (m * (m * B * t)) -
        g3_κ m Q₀ (Q₀ / x₀) B (B - μ) * Real.log (1 / t)) +
      (Real.log ‖(g3_Qt Q₀ B t; g3_Qt Q₀ B t)_∞‖ + g3_R 1 / (m * (m * B * t)) -
        1 / 2 * Real.log (1 / t)) +
      (g3_κ m Q₀ x₀ B μ + g3_κ m Q₀ (Q₀ / x₀) B (B - μ)) * Real.log (1 / t) := by ring
  rw [e, hκ, zero_mul, add_zero]
  exact (abs_add_three _ _ _).trans (add_le_add (add_le_add l1 l2) l3)

lemma g3_Pj_zero (hm : 0 < m) (hq : IsPrimitiveRoot Q₀ m) (hx : ‖x₀‖ = 1) (hB : 0 < B)
    (hx1 : x₀ ≠ 1) : g3_Pj m Q₀ B x₀ 0 := by
  have hQ1 : ‖Q₀‖ = 1 := hq.norm'_eq_one hm.ne'
  have hx0 : x₀ ≠ 0 := norm_ne_zero_iff.1 (by rw [hx]; norm_num)
  have hBR : (0 : ℝ) < B := by exact_mod_cast hB
  have hmR : (0 : ℝ) < m := by exact_mod_cast hm
  have hxQ : ‖x₀ * Q₀‖ = 1 := by rw [norm_mul, hx, hQ1, one_mul]
  obtain ⟨K1, h1⟩ := g3_poch_exact hm hq hxQ hB hBR
  obtain ⟨K2, h2⟩ := g3_poch_exact (x₀ := Q₀ / x₀) hm hq (by rw [norm_div, hx, hQ1, div_one])
    hB hBR
  obtain ⟨K3, h3⟩ := g3_poch_exact (x₀ := Q₀) hm hq hQ1 hB hBR
  have e1 : (x₀ * Q₀) ^ m = x₀ ^ m := by rw [mul_pow, hq.pow_eq_one, mul_one]
  have e2 : (Q₀ / x₀) ^ m = (x₀ ^ m)⁻¹ := by rw [div_pow, hq.pow_eq_one, one_div]
  rw [e1] at h1
  rw [e2] at h2
  rw [hq.pow_eq_one, g3_κ_QQ hm hq hB] at h3
  have hκ := g3_κ_pair0 hm hq hB hx0 hx1
  have h1x : 0 < ‖1 - x₀‖ := norm_pos_iff.2 (sub_ne_zero.2 (Ne.symm hx1))
  refine ⟨K1 + K2 + K3 + |Real.log ‖1 - x₀‖|, 1 / (B + m * B), by positivity,
    fun t ht ht1 ↦ ?_⟩
  obtain ⟨p1, l1⟩ := h1 t ht ht1
  obtain ⟨p2, l2⟩ := h2 t ht ht1
  obtain ⟨p3, l3⟩ := h3 t ht ht1
  have hQ' : ‖g3_Qt Q₀ B t‖ < 1 := by
    rw [g3_norm_Qt hQ1]; exact Real.exp_lt_one_iff.2 (by nlinarith)
  have hx00 : g3_xt x₀ 0 t = x₀ := by simp [g3_xt]
  have hxQ' : x₀ * g3_Qt Q₀ B t = g3_xt (x₀ * Q₀) B t := by
    have := g3_xt_mul_Qt_pow x₀ Q₀ 0 B t 1
    rw [hx00] at this; simpa using this
  have hQx : g3_Qt Q₀ B t / x₀ = g3_xt (Q₀ / x₀) B t := by
    have := g3_Qt_div_xt hx0 Q₀ B 0 t
    rwa [hx00, sub_zero] at this
  have hj : g3_j (g3_xt x₀ 0 t) (g3_Qt Q₀ B t) = (1 - x₀) *
      (g3_xt (x₀ * Q₀) B t; g3_Qt Q₀ B t)_∞ * (g3_xt (Q₀ / x₀) B t; g3_Qt Q₀ B t)_∞ *
        (g3_Qt Q₀ B t; g3_Qt Q₀ B t)_∞ := by
    rw [hx00, g3_j, hQx, qPochhammerInf_eq_one_sub_mul _ hQ', hxQ']
  rw [← g3_Qt_eq_xt] at p3 l3
  rw [hj, norm_mul, norm_mul, norm_mul]
  refine ⟨by positivity, ?_⟩
  rw [Real.log_mul (by positivity) p3.ne', Real.log_mul (by positivity) p2.ne',
    Real.log_mul h1x.ne' p1.ne']
  have e : Real.log ‖1 - x₀‖ + Real.log ‖(g3_xt (x₀ * Q₀) B t; g3_Qt Q₀ B t)_∞‖ +
      Real.log ‖(g3_xt (Q₀ / x₀) B t; g3_Qt Q₀ B t)_∞‖ +
      Real.log ‖(g3_Qt Q₀ B t; g3_Qt Q₀ B t)_∞‖ +
      (g3_R (x₀ ^ m) + g3_R (x₀ ^ m)⁻¹ + g3_R 1) / (m * (m * B * t)) - Real.log (1 / t) / 2 =
      (Real.log ‖(g3_xt (x₀ * Q₀) B t; g3_Qt Q₀ B t)_∞‖ + g3_R (x₀ ^ m) / (m * (m * B * t)) -
        g3_κ m Q₀ (x₀ * Q₀) B B * Real.log (1 / t)) +
      (Real.log ‖(g3_xt (Q₀ / x₀) B t; g3_Qt Q₀ B t)_∞‖ +
        g3_R (x₀ ^ m)⁻¹ / (m * (m * B * t)) -
        g3_κ m Q₀ (Q₀ / x₀) B B * Real.log (1 / t)) +
      (Real.log ‖(g3_Qt Q₀ B t; g3_Qt Q₀ B t)_∞‖ + g3_R 1 / (m * (m * B * t)) -
        1 / 2 * Real.log (1 / t)) +
      (g3_κ m Q₀ (x₀ * Q₀) B B + g3_κ m Q₀ (Q₀ / x₀) B B) * Real.log (1 / t) +
      Real.log ‖1 - x₀‖ := by ring
  rw [e, hκ, zero_mul, add_zero]
  exact (abs_add_le _ _).trans (add_le_add ((abs_add_three _ _ _).trans
    (add_le_add (add_le_add l1 l2) l3)) le_rfl)

/-- `j(yQ, Q) = −y⁻¹ j(y, Q)`. -/
lemma g3_j_quasi {y Q : ℂ} (hQ : ‖Q‖ < 1) (hQ0 : Q ≠ 0) (hy : y ≠ 0) :
    g3_j (y * Q) Q = -y⁻¹ * g3_j y Q := by
  rw [g3_j, g3_j, show Q / (y * Q) = y⁻¹ by field_simp,
    qPochhammerInf_eq_one_sub_mul y⁻¹ hQ, qPochhammerInf_eq_one_sub_mul y hQ,
    show y⁻¹ * Q = Q / y by ring]
  field_simp
  ring

lemma g3_Pj_shift (hm : 0 < m) (hq : IsPrimitiveRoot Q₀ m) (hB : 0 < B) (hx : ‖x₀‖ = 1)
    (μ : ℝ) : g3_Pj m Q₀ B x₀ μ ↔ g3_Pj m Q₀ B (x₀ * Q₀) (μ + B) := by
  have hQ1 : ‖Q₀‖ = 1 := hq.norm'_eq_one hm.ne'
  have hx0 : x₀ ≠ 0 := norm_ne_zero_iff.1 (by rw [hx]; norm_num)
  have hBR : (0 : ℝ) < B := by exact_mod_cast hB
  have e1 : (x₀ * Q₀) ^ m = x₀ ^ m := by rw [mul_pow, hq.pow_eq_one, mul_one]
  have key : ∀ t : ℝ, 0 < t → ‖g3_j (g3_xt (x₀ * Q₀) (μ + B) t) (g3_Qt Q₀ B t)‖ =
      Real.exp (μ * t) * ‖g3_j (g3_xt x₀ μ t) (g3_Qt Q₀ B t)‖ := fun t ht ↦ by
    have hQ' : ‖g3_Qt Q₀ B t‖ < 1 := by
      rw [g3_norm_Qt hQ1]; exact Real.exp_lt_one_iff.2 (by nlinarith)
    have hQ0 : g3_Qt Q₀ B t ≠ 0 := by
      rw [← norm_ne_zero_iff, g3_norm_Qt hQ1]; exact (Real.exp_pos _).ne'
    have hy : g3_xt x₀ μ t ≠ 0 := by
      rw [g3_xt]; exact mul_ne_zero hx0 (ofReal_ne_zero.2 (Real.exp_pos _).ne')
    rw [show g3_xt (x₀ * Q₀) (μ + B) t = g3_xt x₀ μ t * g3_Qt Q₀ B t by
      rw [show g3_Qt Q₀ B t = g3_Qt Q₀ B t ^ 1 by rw [pow_one], g3_xt_mul_Qt_pow]; simp,
      g3_j_quasi hQ' hQ0 hy, norm_mul, norm_neg, norm_inv, g3_norm_xt hx, ← Real.exp_neg, neg_neg]
  rw [g3_Pj, g3_Pj, e1]
  constructor
  · rintro ⟨K, t₀, ht₀, h⟩
    refine ⟨K + |μ| * t₀, t₀, ht₀, fun t ht htt ↦ ?_⟩
    obtain ⟨p, l⟩ := h t ht htt
    rw [key t ht]
    refine ⟨by positivity, ?_⟩
    rw [Real.log_mul (Real.exp_pos _).ne' p.ne', Real.log_exp]
    have : |μ * t| ≤ |μ| * t₀ := by
      rw [abs_mul, abs_of_pos ht]; exact mul_le_mul_of_nonneg_left htt (abs_nonneg _)
    calc _ = |(Real.log ‖g3_j (g3_xt x₀ μ t) (g3_Qt Q₀ B t)‖ +
          (g3_R (x₀ ^ m) + g3_R (x₀ ^ m)⁻¹ + g3_R 1) / (m * (m * B * t)) -
          Real.log (1 / t) / 2) + μ * t| := by ring_nf
      _ ≤ _ := (abs_add_le _ _).trans (add_le_add l this)
  · rintro ⟨K, t₀, ht₀, h⟩
    refine ⟨K + |μ| * t₀, t₀, ht₀, fun t ht htt ↦ ?_⟩
    obtain ⟨p, l⟩ := h t ht htt
    rw [key t ht] at p l
    have p' : 0 < ‖g3_j (g3_xt x₀ μ t) (g3_Qt Q₀ B t)‖ :=
      (mul_pos_iff_of_pos_left (Real.exp_pos _)).1 p
    refine ⟨p', ?_⟩
    rw [Real.log_mul (Real.exp_pos _).ne' p'.ne', Real.log_exp] at l
    have : |-(μ * t)| ≤ |μ| * t₀ := by
      rw [abs_neg, abs_mul, abs_of_pos ht]; exact mul_le_mul_of_nonneg_left htt (abs_nonneg _)
    calc _ = |(μ * t + Real.log ‖g3_j (g3_xt x₀ μ t) (g3_Qt Q₀ B t)‖ +
          (g3_R (x₀ ^ m) + g3_R (x₀ ^ m)⁻¹ + g3_R 1) / (m * (m * B * t)) -
          Real.log (1 / t) / 2) + -(μ * t)| := by ring_nf
      _ ≤ _ := (abs_add_le _ _).trans (add_le_add l this)

lemma g3_Pj_zshift (hm : 0 < m) (hq : IsPrimitiveRoot Q₀ m) (hB : 0 < B) (hx : ‖x₀‖ = 1)
    (μ : ℝ) (n : ℤ) : g3_Pj m Q₀ B x₀ μ ↔ g3_Pj m Q₀ B (x₀ * Q₀ ^ n) (μ + n * B) := by
  have hQ1 : ‖Q₀‖ = 1 := hq.norm'_eq_one hm.ne'
  have hQ0 : Q₀ ≠ 0 := hq.ne_zero hm.ne'
  have hxn : ∀ n : ℤ, ‖x₀ * Q₀ ^ n‖ = 1 := fun n ↦ by rw [norm_mul, norm_zpow, hQ1, one_zpow, hx,
    one_mul]
  induction n using Int.induction_on with
  | zero => simp
  | succ n ih =>
    refine ih.trans ((g3_Pj_shift hm hq hB (hxn n) _).trans ?_)
    rw [zpow_add_one₀ hQ0, ← mul_assoc]
    push_cast; ring_nf
  | pred n ih =>
    have hs := g3_Pj_shift hm hq hB (hxn (-(n : ℤ) - 1)) (μ + ((-(n : ℤ) - 1 : ℤ) : ℝ) * B)
    have e1 : x₀ * Q₀ ^ (-(n : ℤ) - 1) * Q₀ = x₀ * Q₀ ^ (-(n : ℤ)) := by
      rw [mul_assoc, ← zpow_add_one₀ hQ0]; ring_nf
    have e2 : μ + ((-(n : ℤ) - 1 : ℤ) : ℝ) * B + B = μ + ((-(n : ℤ) : ℤ) : ℝ) * B := by
      push_cast; ring
    rw [e1, e2] at hs
    exact ih.trans hs.symm

/-- `P(x₀, μ)` for every `x₀` on the unit circle and `μ ∈ ℝ` with `x₀e^{−μt}` never a power
of `Q`. -/
lemma g3_Pj_all (hm : 0 < m) (hq : IsPrimitiveRoot Q₀ m) (hB : 0 < B) (hx : ‖x₀‖ = 1) (μ : ℝ)
    (hpole : ∀ n : ℤ, ¬(x₀ = Q₀ ^ n ∧ μ = n * B)) : g3_Pj m Q₀ B x₀ μ := by
  have hQ1 : ‖Q₀‖ = 1 := hq.norm'_eq_one hm.ne'
  have hQ0 : Q₀ ≠ 0 := hq.ne_zero hm.ne'
  have hBR : (0 : ℝ) < B := by exact_mod_cast hB
  set n := ⌊μ / B⌋
  set μ' := μ - n * B
  have h0 : 0 ≤ μ' := by
    have := Int.floor_le (μ / B); rw [le_div_iff₀ hBR] at this; simp only [μ']; linarith
  have h1 : μ' < B := by
    have := Int.lt_floor_add_one (μ / B); rw [div_lt_iff₀ hBR] at this; simp only [μ']; linarith
  set x' := x₀ * Q₀ ^ (-n)
  have hx' : ‖x'‖ = 1 := by rw [norm_mul, norm_zpow, hQ1, one_zpow, hx, one_mul]
  have e : g3_Pj m Q₀ B x' μ' ↔ g3_Pj m Q₀ B x₀ μ := by
    rw [g3_Pj_zshift hm hq hB hx' μ' n]
    simp only [x', μ', mul_assoc, ← zpow_add₀ hQ0, neg_add_cancel, zpow_zero, mul_one,
      sub_add_cancel]
  rw [← e]
  rcases eq_or_lt_of_le h0 with h | h
  · rw [← h]
    refine g3_Pj_zero hm hq hx' hB fun h' ↦ hpole n ⟨?_, ?_⟩
    · simp only [x'] at h'
      rw [zpow_neg, ← div_eq_mul_inv, div_eq_one_iff_eq (zpow_ne_zero _ hQ0)] at h'
      exact h'
    · simp only [μ'] at h; linarith
  · exact g3_Pj_mid hm hq hx' hB h h1

/-! ### The Appell–Lerch sum is `O(t^{−1/2})` (4.7) -/

lemma g3_gauss_le' {A : ℤ} (hB : 0 < B) {t : ℝ} (ht : 0 < t) (ht1 : t ≤ 1) (n : ℤ) :
    -((A * n + B / 2 * n ^ 2) * t) ≤ -(√t * n.natAbs) + (|(A : ℝ)| + 1) ^ 2 / (2 * B) := by
  have hBR : (0 : ℝ) < B := by exact_mod_cast hB
  have hn : ((n.natAbs : ℕ) : ℝ) = |(n : ℝ)| := by rw [Nat.cast_natAbs, Int.cast_abs]
  rw [hn]
  have hst : √t * √t = t := Real.mul_self_sqrt ht.le
  have hs0 : 0 ≤ √t := Real.sqrt_nonneg t
  have hs1 : √t ≤ 1 := Real.sqrt_le_one.2 ht1
  set y := √t * |(n : ℝ)|
  have hy : 0 ≤ y := by positivity
  have h1 : (A : ℝ) * n * t ≥ -(|(A : ℝ)| * y) := by
    have : (A : ℝ) * n * t ≥ -(|(A : ℝ)| * |(n : ℝ)| * t) := by
      have := neg_abs_le ((A : ℝ) * n)
      rw [abs_mul] at this
      nlinarith
    have h2 : |(A : ℝ)| * |(n : ℝ)| * t ≤ |(A : ℝ)| * y := by
      have e : |(A : ℝ)| * |(n : ℝ)| * t = |(A : ℝ)| * y * √t := by
        simp only [y]
        calc |(A : ℝ)| * |(n : ℝ)| * t = |(A : ℝ)| * |(n : ℝ)| * (√t * √t) := by rw [hst]
          _ = _ := by ring
      rw [e]
      have : 0 ≤ |(A : ℝ)| * y := by positivity
      nlinarith
    linarith
  have h3 : B / 2 * (n : ℝ) ^ 2 * t = B / 2 * y ^ 2 := by
    simp only [y]; rw [mul_pow, sq_abs, sq (√t), hst]; ring
  have key : B / 2 * y ^ 2 - (|(A : ℝ)| + 1) * y + (|(A : ℝ)| + 1) ^ 2 / (2 * B) ≥ 0 := by
    have : B / 2 * y ^ 2 - (|(A : ℝ)| + 1) * y + (|(A : ℝ)| + 1) ^ 2 / (2 * B) =
        B / 2 * (y - (|(A : ℝ)| + 1) / B) ^ 2 := by field_simp; ring
    rw [this]; positivity
  nlinarith

/-- `|Σ_{n∈ℤ} (−X)ⁿ Q_h^{n²}/(1 − w_n)| ≤ C₀/√t` for `0 < t ≤ 1` (4.7). -/
lemma g3_ALsum_bound' {Qh₀ X₀ : ℂ} (hq : IsPrimitiveRoot Q₀ m) (hX : ‖X₀‖ = 1)
    {s : ℝ} (hs : |s| ≤ 1 / 4) (hXs : X₀ ^ m = g3_e s) (hQh : ‖Qh₀‖ = 1) (hQhm : Qh₀ ^ m = -1)
    (A : ℤ) (hB : 0 < B) {t : ℝ} (ht : 0 < t) (ht1 : t ≤ 1) :
    ‖∑' n : ℤ, (-g3_Xt X₀ A t) ^ n * g3_Qht Qh₀ B t ^ (n ^ 2) /
        (1 - (g3_Xt X₀ A t)⁻¹ * (g3_Qht Qh₀ B t)⁻¹ * g3_Qt Q₀ B t ^ n)‖ ≤
      2 ^ m * Real.exp ((|(A : ℝ)| + 1) ^ 2 / (2 * B)) * 4 / √t := by
  set K₀ := (|(A : ℝ)| + 1) ^ 2 / (2 * B)
  have hst : 0 < √t := Real.sqrt_pos.2 ht
  set ρ := Real.exp (-√t)
  have hρ0 : 0 ≤ ρ := (Real.exp_pos _).le
  have hρ1 : ρ < 1 := Real.exp_lt_one_iff.2 (by linarith)
  have hS := (g3_hasSum_abs hρ0 hρ1).mul_left (2 ^ m * Real.exp K₀)
  refine (tsum_of_norm_bounded hS fun n ↦ ?_).trans ?_
  · have hw := g3_wn_lower hq hs hXs hQhm A B t n
    have hwpos : 0 < ‖1 - (g3_Xt X₀ A t)⁻¹ * (g3_Qht Qh₀ B t)⁻¹ * g3_Qt Q₀ B t ^ n‖ :=
      lt_of_lt_of_le (by positivity) hw
    have hnum : ‖(-g3_Xt X₀ A t) ^ n * g3_Qht Qh₀ B t ^ (n ^ 2)‖ =
        Real.exp ((n : ℝ) * -(A * t) + ((n ^ 2 : ℤ) : ℝ) * -(B / 2 * t)) := by
      rw [norm_mul, norm_zpow, norm_zpow, norm_neg,
        show ‖g3_Xt X₀ A t‖ = _ from g3_norm_xt hX (A : ℝ) t,
        show ‖g3_Qht Qh₀ B t‖ = _ from g3_norm_xt hQh ((B : ℝ) / 2) t,
        g3_exp_zpow, g3_exp_zpow, ← Real.exp_add]
    rw [norm_div, hnum, div_le_iff₀ hwpos]
    have hg := g3_gauss_le' (A := A) hB ht ht1 n
    have h1 : Real.exp ((n : ℝ) * -(A * t) + ((n ^ 2 : ℤ) : ℝ) * -(B / 2 * t)) ≤
        Real.exp K₀ * ρ ^ n.natAbs := by
      rw [show ρ ^ n.natAbs = Real.exp (n.natAbs * -√t) by rw [Real.exp_nat_mul],
        ← Real.exp_add]
      apply Real.exp_le_exp.2
      push_cast
      linarith
    calc _ ≤ Real.exp K₀ * ρ ^ n.natAbs := h1
      _ = 2 ^ m * Real.exp K₀ * ρ ^ n.natAbs * (1 / 2 ^ m) := by field_simp
      _ ≤ _ := by gcongr
  · have h2 : (1 - ρ)⁻¹ + ρ * (1 - ρ)⁻¹ ≤ 2 * (1 + 1 / √t) := by
      have := one_div_one_sub_exp_neg_le hst
      rw [one_div] at this
      have : 0 < (1 - ρ)⁻¹ := inv_pos.2 (by linarith)
      nlinarith
    have h4 : 2 * (1 + 1 / √t) ≤ 4 / √t := by
      have : √t ≤ 1 := Real.sqrt_le_one.2 ht1
      have : 1 ≤ 1 / √t := by rw [le_div_iff₀ hst]; linarith
      have e : 4 / √t = 2 * (1 / √t) + 2 * (1 / √t) := by ring
      linarith
    have : 0 ≤ 2 ^ m * Real.exp K₀ := by positivity
    calc _ ≤ 2 ^ m * Real.exp K₀ * (2 * (1 + 1 / √t)) := by gcongr
      _ ≤ 2 ^ m * Real.exp K₀ * (4 / √t) := by gcongr
      _ = _ := by ring

/-! ### The exact decay (4.5) -/

lemma g3_exp_bounds_of_log {y F K : ℝ} (hy : 0 < y) (h : |Real.log y - F| ≤ K) :
    Real.exp (F - K) ≤ y ∧ y ≤ Real.exp (F + K) := by
  rw [abs_le] at h
  constructor
  · rw [← Real.exp_log hy]; exact Real.exp_le_exp.2 (by linarith)
  · rw [← Real.exp_log hy]; exact Real.exp_le_exp.2 (by linarith)

/-- **The decay (4.5)** at the exact rate, in the normalized variables: for `‖X₀‖ = 1`,
`X₀^m = e(s)` with `|s| < 1/6`, `Q₀` a primitive `m`-th root of unity, `‖Q_{h,0}‖ = 1`,
`Q_{h,0}^m = −1` and `X ≠ Qⁿ`, `‖AL‖ ≤ C exp(−(2π²/(m²Bt))(1/6 − |s|))` for `0 < t ≤ t₀`. -/
theorem g3_AL_decay_exact {Qh₀ X₀ : ℂ} (hm : 0 < m) (hq : IsPrimitiveRoot Q₀ m)
    (hX : ‖X₀‖ = 1) {s : ℝ} (hs : |s| < 1 / 6) (hXs : X₀ ^ m = g3_e s) (hQh : ‖Qh₀‖ = 1)
    (hQhm : Qh₀ ^ m = -1) (A : ℤ) (hB : 0 < B)
    (hpole : ∀ n : ℤ, ¬(X₀ = Q₀ ^ n ∧ A = n * B)) : ∃ C > 0, ∃ t₀ > 0, ∀ t : ℝ, 0 < t → t ≤ t₀ →
      ‖g3_AL (g3_Xt X₀ A t) (g3_Qt Q₀ B t) (g3_Qht Qh₀ B t)‖ ≤
        C * Real.exp (-(2 * π ^ 2 / (m ^ 2 * B * t)) * (1 / 6 - |s|)) := by
  have hQ1 : ‖Q₀‖ = 1 := hq.norm'_eq_one hm.ne'
  have hBR : (0 : ℝ) < B := by exact_mod_cast hB
  have hmR : (0 : ℝ) < m := by exact_mod_cast hm
  have hXQ : ‖X₀ * Qh₀‖ = 1 := by rw [norm_mul, hX, hQh, one_mul]
  have hXQm : (X₀ * Qh₀) ^ m = -g3_e s := by rw [mul_pow, hXs, hQhm, mul_neg_one]
  have hne : (X₀ * Qh₀) ^ m ≠ 1 := by
    rw [hXQm]; intro h
    have := g3_e_re_nonneg (s := s) (by linarith [abs_nonneg s])
    have h' : (-g3_e s).re = 1 := by rw [h]; simp
    rw [neg_re] at h'; linarith
  have hP1 := g3_Pj_all hm hq hB hX (A : ℝ) fun n ⟨h1, h2⟩ ↦ hpole n ⟨h1, by exact_mod_cast h2⟩
  have hP3 := g3_Pj_all hm hq hB hXQ ((A : ℝ) + B / 2) fun n ⟨h1, _⟩ ↦ hne (by
    rw [h1, ← zpow_natCast, ← zpow_mul, mul_comm, zpow_mul, zpow_natCast, hq.pow_eq_one, one_zpow])
  obtain ⟨K1, t1, ht1, h1⟩ := hP1
  obtain ⟨K3, t3, ht3, h3⟩ := hP3
  obtain ⟨K2, h2⟩ := g3_poch_exact (x₀ := Q₀) hm hq hQ1 hB hBR
  rw [hq.pow_eq_one, g3_κ_QQ hm hq hB] at h2
  rw [hXs] at h1
  rw [hXQm] at h3
  obtain ⟨r1, r2, r3, r4, r5⟩ := g3_R_values (s := s) (by linarith)
  set K₀ := (|(A : ℝ)| + 1) ^ 2 / (2 * B)
  set c := 2 ^ m * Real.exp K₀ * 4
  refine ⟨Real.exp (3 * |(A : ℝ)| + K1 + K2 + K3) * c, by positivity,
    min (min t1 t3) (min 1 (1 / (B + m * B))), by positivity, fun t ht htt ↦ ?_⟩
  have ht1' : t ≤ t1 := htt.trans ((min_le_left _ _).trans (min_le_left _ _))
  have ht3' : t ≤ t3 := htt.trans ((min_le_left _ _).trans (min_le_right _ _))
  have htone : t ≤ 1 := htt.trans ((min_le_right _ _).trans (min_le_left _ _))
  have ht2' : t ≤ 1 / (B + m * B) := htt.trans ((min_le_right _ _).trans (min_le_right _ _))
  obtain ⟨p1, l1⟩ := h1 t ht ht1'
  obtain ⟨p3, l3⟩ := h3 t ht ht3'
  obtain ⟨p2, l2⟩ := h2 t ht ht2'
  rw [← g3_Qt_eq_xt] at p2 l2
  set D := (m : ℝ) * (m * B * t)
  set L := Real.log (1 / t)
  have hsq : 1 / √t = Real.exp (L / 2) := by
    have e : 1 / t = Real.exp (L / 2) ^ 2 := by
      rw [← Real.exp_nat_mul]; push_cast
      rw [show (2 : ℝ) * (L / 2) = L by ring, Real.exp_log (by positivity)]
    rw [← Real.sqrt_sq (Real.exp_pos (L / 2)).le, ← e, Real.sqrt_div' _ ht.le, Real.sqrt_one]
  have u1 := (g3_exp_bounds_of_log p1 (F := -((g3_R (g3_e s) + g3_R (g3_e s)⁻¹ + g3_R 1) / D) +
    L / 2) (by convert l1 using 2; ring)).2
  have u3 := (g3_exp_bounds_of_log p3 (F := -((g3_R (-g3_e s) + g3_R (-g3_e s)⁻¹ + g3_R 1) / D) +
    L / 2) (by convert l3 using 2; ring)).1
  have u2 := (g3_exp_bounds_of_log p2 (F := -(g3_R 1 / D) + 1 / 2 * L)
    (by convert l2 using 2; ring)).1
  have hS := g3_ALsum_bound' hq hX (by linarith [abs_nonneg s]) hXs hQh hQhm A hB ht htone
  rw [div_eq_mul_one_div _ (√t), hsq] at hS
  have hXn : Real.exp (-(3 * |(A : ℝ)|)) ≤ ‖g3_Xt X₀ A t‖ ^ 3 := by
    rw [show ‖g3_Xt X₀ A t‖ = _ from g3_norm_xt hX (A : ℝ) t, ← Real.exp_nat_mul]
    apply Real.exp_le_exp.2
    push_cast
    have h1 : (A : ℝ) * t ≤ |(A : ℝ)| * t := mul_le_mul_of_nonneg_right (le_abs_self _) ht.le
    have h2 : |(A : ℝ)| * t ≤ |(A : ℝ)| := by nlinarith [abs_nonneg (A : ℝ)]
    linarith
  have hXQh : g3_Xt X₀ A t * g3_Qht Qh₀ B t = g3_xt (X₀ * Qh₀) (A + B / 2) t :=
    g3_xt_mul _ _ _ _ _
  rw [g3_AL, hXQh, norm_mul, norm_div, norm_mul, norm_mul, norm_pow]
  set E1 := Real.exp (-((g3_R (g3_e s) + g3_R (g3_e s)⁻¹ + g3_R 1) / D) + L / 2 + K1)
  set E2 := Real.exp (-(g3_R 1 / D) + 1 / 2 * L - K2)
  set E3 := Real.exp (-((g3_R (-g3_e s) + g3_R (-g3_e s)⁻¹ + g3_R 1) / D) + L / 2 - K3)
  have hden : Real.exp (-(3 * |(A : ℝ)|)) * E2 * E3 ≤
      ‖g3_Xt X₀ A t‖ ^ 3 * ‖(g3_Qt Q₀ B t; g3_Qt Q₀ B t)_∞‖ *
        ‖g3_j (g3_xt (X₀ * Qh₀) (A + B / 2) t) (g3_Qt Q₀ B t)‖ := by
    gcongr
  have hdpos : 0 < Real.exp (-(3 * |(A : ℝ)|)) * E2 * E3 := by positivity
  have u1' : ‖g3_j (g3_Xt X₀ A t) (g3_Qt Q₀ B t)‖ ≤ E1 := u1
  calc _ ≤ E1 / (Real.exp (-(3 * |(A : ℝ)|)) * E2 * E3) * (c * Real.exp (L / 2)) :=
        mul_le_mul (div_le_div₀ (by positivity) u1' hdpos hden) (by linarith)
          (norm_nonneg _) (by positivity)
    _ = _ := by
        have key : ∀ x y z w u : ℝ, Real.exp x / (Real.exp y * Real.exp z * Real.exp w) *
            (c * Real.exp u) = c * Real.exp (x - y - z - w + u) := by
          intros; simp only [Real.exp_add, Real.exp_sub]; field_simp
        simp only [E1, E2, E3]
        rw [key, mul_comm (Real.exp _) c, mul_assoc c, ← Real.exp_add]
        congr 2
        rw [r1, r2, r3, r4, r5]
        simp only [D]
        field_simp
        ring

end MockTheta.G3
