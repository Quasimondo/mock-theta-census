module

public import MockTheta.N75ACor54
public import Mathlib.Analysis.Complex.AbelLimit
public import Mathlib.Analysis.SpecialFunctions.Complex.LogBounds
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Tactic

/-!
# The sizes of `Ψ` at `e(−1/N)` (Observations M71 of v186 and M72 of v187)

`L₁ = Σ_{k≥1} sin(πk/3)/k = π/3` (`n75_L1_eq`, by Abel's limit theorem), `Λ(y) = 2/3 + O(y^{−1/2})`
(`n75_Lam_bound`), and from Corollary 54 of v193: the radial limit `X` of `Ψ` at `e(−1/N)` satisfies
`X = −(1/3)(2 + (−1)^N)e^{iπ/4}N^{1/2}e^{iπN/3} + 2/3 + O(N^{−1/2})` (`n75_size`).
-/

@[expose] public section

open Filter Topology Finset Complex QSeries.Analytic
open scoped Real

noncomputable section

namespace MockTheta.N75

/-! ### `L₁ = π/3` -/

lemma n75_cexp_third : cexp (π / 3 * I) = 1 / 2 + (√3 / 2 : ℝ) * I := by
  rw [show (π / 3 : ℂ) = ((π / 3 : ℝ) : ℂ) by push_cast; ring, Complex.exp_mul_I,
    ← ofReal_cos, ← ofReal_sin, Real.cos_pi_div_three, Real.sin_pi_div_three]
  push_cast; ring

lemma n75_cexp_neg_third : cexp (-(π / 3) * I) = 1 / 2 - (√3 / 2 : ℝ) * I := by
  rw [show (-(π / 3) : ℂ) = ((-(π / 3) : ℝ) : ℂ) by push_cast; ring, Complex.exp_mul_I,
    ← ofReal_cos, ← ofReal_sin, Real.cos_neg, Real.sin_neg, Real.cos_pi_div_three,
    Real.sin_pi_div_three]
  push_cast; ring

lemma n75_s_exp (k : ℕ) : n75_sk k =
    (cexp (π / 3 * I) ^ (k + 1) - cexp (-(π / 3) * I) ^ (k + 1)) / (2 * I) := by
  rw [n75_sk, ofReal_sin, Complex.sin, ← Complex.exp_nat_mul, ← Complex.exp_nat_mul]
  have : (2 : ℂ) * I ≠ 0 := mul_ne_zero two_ne_zero I_ne_zero
  rw [eq_div_iff this]
  have e1 : (((k + 1 : ℕ) : ℂ) * (π / 3 * I)) = ((π * ((k : ℝ) + 1) / 3 : ℝ) : ℂ) * I := by
    push_cast; ring
  have e2 : (((k + 1 : ℕ) : ℂ) * (-(π / 3) * I)) = -((π * ((k : ℝ) + 1) / 3 : ℝ) : ℂ) * I := by
    push_cast; ring
  rw [e1, e2]
  linear_combination (cexp (-((π * ((k : ℝ) + 1) / 3 : ℝ) : ℂ) * I) -
    cexp (((π * ((k : ℝ) + 1) / 3 : ℝ) : ℂ) * I)) * I_sq

lemma n75_abel_closed {r : ℝ} (hr : r ∈ Set.Ioo (-1 : ℝ) 1) :
    (r : ℂ) * ∑' n, n75_sk n / ((n : ℂ) + 1) * (r : ℂ) ^ n =
      (-log (1 - r * cexp (π / 3 * I)) + log (1 - r * cexp (-(π / 3) * I))) / (2 * I) := by
  have hn : ∀ x : ℝ, ‖(r : ℂ) * cexp (x * I)‖ < 1 := by
    intro x
    rw [norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one, Complex.norm_real, Real.norm_eq_abs,
      abs_lt]
    exact hr
  have h1 := hasSum_taylorSeries_neg_log' (hn (π / 3))
  have h2 := hasSum_taylorSeries_neg_log' (hn (-(π / 3)))
  push_cast at h1 h2
  have h := (h1.sub h2).div_const (2 * I)
  rw [← tsum_mul_left]
  refine HasSum.tsum_eq (h.congr_fun fun n ↦ ?_) |>.trans ?_
  · rw [n75_s_exp, mul_pow, mul_pow]
    have : (n : ℂ) + 1 ≠ 0 := by exact_mod_cast n.succ_ne_zero
    field_simp
    ring
  · ring

lemma n75_one_sub_third : 1 - cexp (π / 3 * I) = cexp (-(π / 3) * I) := by
  rw [n75_cexp_third, n75_cexp_neg_third]; ring

lemma n75_one_sub_neg_third : 1 - cexp (-(π / 3) * I) = cexp (π / 3 * I) := by
  rw [n75_cexp_third, n75_cexp_neg_third]; ring

lemma n75_L1_eq : Tendsto (fun K ↦ ∑ k ∈ range K, n75_sk k / ((k : ℂ) + 1)) atTop
    (𝓝 ((π : ℂ) / 3)) := by
  obtain ⟨L, hL⟩ := n75_L1_exists
  have hA := Complex.tendsto_tsum_powerSeries_nhdsWithin_lt hL
  rw [tendsto_map'_iff] at hA
  have h2 : Tendsto (fun r : ℝ ↦ (r : ℂ) * ∑' n, n75_sk n / ((n : ℂ) + 1) * (r : ℂ) ^ n)
      (𝓝[<] 1) (𝓝 (((1 : ℝ) : ℂ) * L)) :=
    ((continuous_ofReal.tendsto 1).mono_left nhdsWithin_le_nhds).mul hA
  have hs1 : 1 - cexp (π / 3 * I) ∈ slitPlane := by
    rw [n75_one_sub_third, n75_cexp_neg_third, mem_slitPlane_iff]; left; simp
  have hs2 : 1 - cexp (-(π / 3) * I) ∈ slitPlane := by
    rw [n75_one_sub_neg_third, n75_cexp_third, mem_slitPlane_iff]; left; simp
  have hc : ContinuousAt (fun r : ℝ ↦ (-log (1 - r * cexp (π / 3 * I)) +
      log (1 - r * cexp (-(π / 3) * I))) / (2 * I)) 1 := by
    have c1 : ContinuousAt (fun r : ℝ ↦ log (1 - r * cexp (π / 3 * I))) 1 := by
      refine (continuousAt_clog ?_).comp (by fun_prop)
      simpa using hs1
    have c2 : ContinuousAt (fun r : ℝ ↦ log (1 - r * cexp (-(π / 3) * I))) 1 := by
      refine (continuousAt_clog ?_).comp (by fun_prop)
      simpa using hs2
    exact (c1.neg.add c2).div_const _
  have h3 := hc.tendsto.mono_left (nhdsWithin_le_nhds (s := Set.Iio 1))
  have hv : (-log (1 - ((1 : ℝ) : ℂ) * cexp (π / 3 * I)) +
      log (1 - ((1 : ℝ) : ℂ) * cexp (-(π / 3) * I))) / (2 * I) = (π : ℂ) / 3 := by
    rw [ofReal_one, one_mul, one_mul, n75_one_sub_third, n75_one_sub_neg_third,
      Complex.log_exp (by simp; linarith [Real.pi_pos]) (by simp; linarith [Real.pi_pos]),
      Complex.log_exp (by simp; linarith [Real.pi_pos]) (by simp; linarith [Real.pi_pos])]
    field_simp
    ring
  rw [hv] at h3
  have h4 : Tendsto (fun r : ℝ ↦ (r : ℂ) * ∑' n, n75_sk n / ((n : ℂ) + 1) * (r : ℂ) ^ n)
      (𝓝[<] 1) (𝓝 ((π : ℂ) / 3)) := by
    refine h3.congr' ?_
    filter_upwards [Ioo_mem_nhdsLT (show (-1 : ℝ) < 1 by norm_num)] with r hr
    exact (n75_abel_closed hr).symm
  have := tendsto_nhds_unique h2 h4
  rw [ofReal_one, one_mul] at this
  rwa [this] at hL

/-! ### `Λ(y) = 2/3 + O(y^{−1/2})` -/

lemma n75_w_re_nonneg {y : ℝ} (k : ℕ) : 0 ≤ (n75_wk y k).re := by
  have he : cexp (π * I / 4) = ((√2 / 2 : ℝ) : ℂ) + ((√2 / 2 : ℝ) : ℂ) * I := by
    rw [show (π : ℂ) * I / 4 = ((π / 4 : ℝ) : ℂ) * I by push_cast; ring, Complex.exp_mul_I,
      ← ofReal_cos, ← ofReal_sin, Real.cos_pi_div_four, Real.sin_pi_div_four]
  rw [n75_wk, he, show ((k : ℂ) + 1) = (((k : ℝ) + 1 : ℝ) : ℂ) by push_cast; ring]
  simp only [mul_re, add_re, ofReal_re, ofReal_im, mul_im, I_re, I_im, add_im]
  ring_nf
  positivity

lemma n75_norm_w {y : ℝ} (hy : 0 ≤ y) (k : ℕ) :
    ‖n75_wk y k‖ = ((k : ℝ) + 1) * √(π * y / 3) := by
  rw [n75_wk, norm_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs,
    abs_of_nonneg (Real.sqrt_nonneg _), show cexp (π * I / 4) = cexp (((π / 4 : ℝ) : ℂ) * I) by
      congr 1; push_cast; ring, Complex.norm_exp_ofReal_mul_I, mul_one]
  congr 1
  rw [show ((k : ℂ) + 1) = (((k : ℝ) + 1 : ℝ) : ℂ) by push_cast; ring, Complex.norm_real,
    Real.norm_eq_abs, abs_of_pos (by positivity)]

theorem n75_Lam_bound : ∃ C : ℝ, ∀ y : ℝ, 0 < y → ‖n75_Lam y - 2 / 3‖ ≤ C / √y := by
  obtain ⟨C0, hC0⟩ := norm_erfcx_sub_le
  set S := ∑' k : ℕ, 1 / ((k : ℝ) + 1) ^ 2
  refine ⟨6 * |C0| * S / π, fun y hy ↦ ?_⟩
  set a := √(π * y / 3) with ha_def
  have ha : 0 < a := Real.sqrt_pos.2 (by positivity)
  set e := cexp (π * I / 4)
  have he0 : e ≠ 0 := Complex.exp_ne_zero _
  have hsp : ((√π : ℝ) : ℂ) ≠ 0 := ofReal_ne_zero.2 (Real.sqrt_pos.2 Real.pi_pos).ne'
  set δ : ℕ → ℂ := fun k ↦ erfcx (n75_wk y k) - 1 / (((√π : ℝ) : ℂ) * n75_wk y k)
  have hw0 : ∀ k, n75_wk y k ≠ 0 := by
    intro k h0
    have := n75_norm_w hy.le k
    rw [h0, norm_zero] at this
    have : 0 < ((k : ℝ) + 1) * a := by positivity
    linarith
  have hδ : ∀ k, ‖n75_sk k * δ k‖ ≤ |C0| / a ^ 2 * (1 / ((k : ℝ) + 1) ^ 2) := by
    intro k
    rw [norm_mul]
    have h1 := hC0 (n75_wk y k) (n75_w_re_nonneg k) (hw0 k)
    rw [n75_norm_w hy.le k] at h1
    calc ‖n75_sk k‖ * ‖δ k‖ ≤ 1 * (C0 / (((k : ℝ) + 1) * a) ^ 2) :=
          mul_le_mul (n75_norm_s_le k) h1 (norm_nonneg _) zero_le_one
      _ ≤ |C0| / a ^ 2 * (1 / ((k : ℝ) + 1) ^ 2) := by
          rw [one_mul, mul_pow, div_mul_div_comm, mul_one, mul_comm (a ^ 2)]
          gcongr
          exact le_abs_self _
  have hsum : Summable (fun k ↦ n75_sk k * δ k) :=
    Summable.of_norm_bounded (n75_summable_inv_sq.mul_left _) hδ
  have hfirst : ∀ k, n75_sk k * (1 / (((√π : ℝ) : ℂ) * n75_wk y k)) =
      1 / (((√π : ℝ) : ℂ) * a * e) * (n75_sk k / ((k : ℂ) + 1)) := by
    intro k
    have : (k : ℂ) + 1 ≠ 0 := by exact_mod_cast k.succ_ne_zero
    have ha' : (a : ℂ) ≠ 0 := ofReal_ne_zero.2 ha.ne'
    have hw : n75_wk y k = ((k : ℂ) + 1) * a * e := by rw [n75_wk, ← ha_def]
    rw [hw]
    field_simp
  set V := 1 / (((√π : ℝ) : ℂ) * a * e) * ((π : ℂ) / 3) + ∑' k, n75_sk k * δ k
  have hlim : Tendsto (fun K ↦ ∑ k ∈ range K, n75_sk k * erfcx (n75_wk y k)) atTop (𝓝 V) := by
    refine ((n75_L1_eq.const_mul _).add hsum.hasSum.tendsto_sum_nat).congr fun K ↦ ?_
    rw [mul_sum, ← sum_add_distrib]
    refine sum_congr rfl fun k _ ↦ ?_
    rw [← hfirst, ← mul_add]
    simp only [δ]
    ring
  rw [n75_Lam, hlim.limUnder_eq]
  have hsq : ((√(y / 3) : ℝ) : ℂ) * (1 / (((√π : ℝ) : ℂ) * a * e) * ((π : ℂ) / 3)) * 2 * e =
      2 / 3 := by
    have hpa : √π * √(y / 3) = a := by
      rw [ha_def, ← Real.sqrt_mul Real.pi_pos.le]; ring_nf
    have hpa' : ((√π : ℝ) : ℂ) * ((√(y / 3) : ℝ) : ℂ) = a := by rw [← ofReal_mul, hpa]
    have hpp : ((√π : ℝ) : ℂ) * ((√π : ℝ) : ℂ) = π := by
      rw [← ofReal_mul, Real.mul_self_sqrt Real.pi_pos.le]
    have ha' : (a : ℂ) ≠ 0 := ofReal_ne_zero.2 ha.ne'
    have hy3' : ((√(y / 3) : ℝ) : ℂ) ≠ 0 :=
      ofReal_ne_zero.2 (Real.sqrt_pos.2 (by positivity)).ne'
    rw [← hpa']
    field_simp
    rw [← hpp]
    ring
  have hrem : 2 * e * ((√(y / 3) : ℝ) : ℂ) * V - 2 / 3 =
      2 * e * ((√(y / 3) : ℝ) : ℂ) * ∑' k, n75_sk k * δ k := by
    rw [← hsq]; ring
  have he' : e = cexp (((π / 4 : ℝ) : ℂ) * I) := by simp only [e]; congr 1; push_cast; ring
  rw [hrem, norm_mul, norm_mul, norm_mul, Complex.norm_ofNat, he', Complex.norm_exp_ofReal_mul_I,
    Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg _)]
  have htsum : ‖∑' k, n75_sk k * δ k‖ ≤ |C0| / a ^ 2 * S := by
    rw [← tsum_mul_left]
    exact tsum_of_norm_bounded ((n75_summable_inv_sq.mul_left _).hasSum) hδ
  have ha2 : a ^ 2 = π * y / 3 := Real.sq_sqrt (by positivity)
  have hy3 : √(y / 3) ≤ √y := Real.sqrt_le_sqrt (by linarith)
  have hsy : 0 < √y := Real.sqrt_pos.2 hy
  have hS : 0 ≤ S := tsum_nonneg fun k ↦ by positivity
  calc 2 * 1 * √(y / 3) * ‖∑' k, n75_sk k * δ k‖ ≤ 2 * 1 * √y * (|C0| / a ^ 2 * S) := by
        gcongr
    _ = 6 * |C0| * S / π / √y := by
        rw [ha2, eq_div_iff hsy.ne']
        have h2 : √y ^ 2 = y := Real.sq_sqrt hy.le
        field_simp
        rw [h2]
        ring

/-! ### The sizes -/

lemma n75_norm_lead (N : ℕ) :
    ‖-(1 / 3) * (2 + (-1) ^ N) * cexp (π * I / 4) * ((√(N : ℝ) : ℝ) : ℂ) *
      cexp (π * I * N / 3)‖ ≤ √(N : ℝ) := by
  have h1 : ‖cexp (π * I / 4)‖ = 1 := by
    rw [show (π : ℂ) * I / 4 = ((π / 4 : ℝ) : ℂ) * I by push_cast; ring,
      Complex.norm_exp_ofReal_mul_I]
  have h2 : ‖cexp (π * I * N / 3)‖ = 1 := by
    rw [show (π : ℂ) * I * N / 3 = ((π * N / 3 : ℝ) : ℂ) * I by push_cast; ring,
      Complex.norm_exp_ofReal_mul_I]
  have h3 : ‖(-(1 / 3) * (2 + (-1) ^ N) : ℂ)‖ ≤ 1 := by
    rcases Nat.even_or_odd N with h | h
    · rw [h.neg_one_pow]; norm_num
    · rw [h.neg_one_pow]; norm_num
  rw [norm_mul, norm_mul, norm_mul, h1, h2, mul_one, mul_one, Complex.norm_real, Real.norm_eq_abs,
    abs_of_nonneg (Real.sqrt_nonneg _)]
  exact mul_le_of_le_one_left (Real.sqrt_nonneg _) h3

/-- The size of the radial limit `X` of `Ψ` at `e(−1/N)`, any `N ≥ 1`:
`X = −(1/3)(2 + (−1)^N)e^{iπ/4}N^{1/2}e^{iπN/3} + 2/3 + O(N^{−1/2})`. -/
theorem n75_size : ∃ C : ℝ, ∀ N : ℕ, 0 < N → ∀ X : ℂ,
    Tendsto (fun t : ℝ ↦ n75_Psi (cexp (-(2 * π * I / N)) * cexp (-(t : ℂ)))) (𝓝[>] 0) (𝓝 X) →
    ‖X - (-(1 / 3) * (2 + (-1) ^ N) * cexp (π * I / 4) * ((√(N : ℝ) : ℝ) : ℂ) *
      cexp (π * I * N / 3) + 2 / 3)‖ ≤ C / √(N : ℝ) := by
  obtain ⟨C, hC⟩ := n75_Lam_bound
  refine ⟨π / 6 + |C|, fun N hN X hX ↦ ?_⟩
  have hNr : (0 : ℝ) < N := Nat.cast_pos.2 hN
  have hsN : 0 < √(N : ℝ) := Real.sqrt_pos.2 hNr
  have hX' := tendsto_nhds_unique hX (n75_cor54a hN).2
  set ld := -(1 / 3) * (2 + (-1) ^ N) * cexp (π * I / 4) * ((√(N : ℝ) : ℝ) : ℂ) *
    cexp (π * I * N / 3)
  set c := cexp (I * ((2 * π / (24 * N) : ℝ) : ℂ))
  have hc0 : cexp (-(2 * π * I / (24 * N))) * c = 1 := by
    rw [← Complex.exp_add, ← Complex.exp_zero]; congr 1; push_cast; ring
  have hXc : X = (ld + n75_Lam N) * c := by
    rw [hX', div_eq_iff (Complex.exp_ne_zero _)]
    linear_combination -(ld + n75_Lam N) * hc0
  have hc1 : ‖c - 1‖ ≤ π / (12 * N) := by
    refine Real.norm_exp_I_mul_ofReal_sub_one_le.trans (le_of_eq ?_)
    rw [Real.norm_eq_abs, abs_of_pos (by positivity)]
    field_simp; ring
  have hcn : ‖c‖ = 1 := by simp only [c]; rw [mul_comm, Complex.norm_exp_ofReal_mul_I]
  have hld := n75_norm_lead N
  have e : X - (ld + 2 / 3) = (ld + 2 / 3) * (c - 1) + (n75_Lam N - 2 / 3) * c := by
    rw [hXc]; ring
  have h1N : 1 ≤ √(N : ℝ) := Real.one_le_sqrt.2 (by exact_mod_cast hN)
  rw [e]
  calc ‖(ld + 2 / 3) * (c - 1) + (n75_Lam N - 2 / 3) * c‖
      ≤ (√(N : ℝ) + √(N : ℝ)) * (π / (12 * N)) + C / √(N : ℝ) * 1 := by
        refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
        · rw [norm_mul]
          refine mul_le_mul ((norm_add_le _ _).trans (add_le_add hld ?_)) hc1 (norm_nonneg _)
            (by positivity)
          rw [show ‖(2 / 3 : ℂ)‖ = 2 / 3 by norm_num]; linarith
        · rw [norm_mul, hcn]; gcongr; exact hC N hNr
    _ ≤ (π / 6 + |C|) / √(N : ℝ) := by
        have hq : (√(N : ℝ) + √(N : ℝ)) * (π / (12 * N)) = π / 6 / √(N : ℝ) := by
          rw [eq_div_iff hsN.ne']
          field_simp
          rw [Real.sq_sqrt hNr.le]
          ring
        rw [mul_one, add_div, hq]
        gcongr
        exact le_abs_self C

/-- **Observation M71** of v186, the size of `Ψ°`: for `N` odd and `ζ = e(−1/N)`,
`Ψ°(ζ) = −(1/3)e^{iπ/4}N^{1/2}e^{iπN/3} + 2/3 + O(N^{−1/2})`, uniformly in `N`.

Scope: `Ψ°(ζ) = n75_Psi ζ` (the value at `ζ`, equal to the radial limit by Theorem 200 of v191);
proved from Corollary 54 of v193 and `Λ(N) = 2/3 + O(N^{−1/2})`; the text has `o(1)`. Not
formalised: the sizes of `V_{±1}°` and the comparison with the term of rate 0 of d437, d457.
[formalises: v186 Observation M71 (the size of Ψ°)] -/
theorem n75_obsM71 : ∃ C : ℝ, ∀ N : ℕ, Odd N →
    ‖n75_Psi (cexp (-(2 * π * I / N))) - (-(1 / 3) * cexp (π * I / 4) * ((√(N : ℝ) : ℝ) : ℂ) *
      cexp (π * I * N / 3) + 2 / 3)‖ ≤ C / √(N : ℝ) := by
  obtain ⟨C, hC⟩ := n75_size
  refine ⟨C, fun N hN ↦ ?_⟩
  obtain ⟨-, h1, -⟩ := n75_thm200 hN (n75_zeta_prim hN.pos)
  have := hC N hN.pos _ h1
  rw [hN.neg_one_pow] at this
  convert this using 4
  norm_num

/-- **Observation M72** of v187, the size of `Ψ` at even order: for `N = 2M` and `ζ = e(−1/N)`,
the radial limit `Ψ(ζ) = 2Σ_{i<M}(−1)^i(−ζ; ζ)_i` satisfies
`Ψ(ζ) = −e^{iπ/4}N^{1/2}e^{iπN/3} + 2/3 + O(N^{−1/2})`, uniformly in `M`.

Scope: the value of `Ψ` is `n75_thm199_limit` (Theorem 199 of v191); the size from Corollary 54 of
v193. Not formalised: the size of `Δ₋₁` and `Σ_{i<M}(−ζ; ζ)_i`.
[formalises: v187 Observation M72 (the size of Ψ)] -/
theorem n75_obsM72_size : ∃ C : ℝ, ∀ M : ℕ, 0 < M →
    ‖2 * ∑ i ∈ range M, (-1) ^ i *
        qPochhammer (-cexp (-(2 * π * I / (2 * M : ℕ)))) (cexp (-(2 * π * I / (2 * M : ℕ)))) i -
      (-cexp (π * I / 4) * ((√((2 * M : ℕ) : ℝ) : ℝ) : ℂ) * cexp (π * I * (2 * M : ℕ) / 3) +
        2 / 3)‖ ≤ C / √((2 * M : ℕ) : ℝ) := by
  obtain ⟨C, hC⟩ := n75_size
  refine ⟨C, fun M hM ↦ ?_⟩
  have hN : 0 < 2 * M := by positivity
  have := hC (2 * M) hN _ (n75_thm199_limit (n75_zeta_prim hN) hM)
  have hev : (-1 : ℂ) ^ (2 * M) = 1 := by rw [pow_mul]; simp
  rw [hev] at this
  convert this using 4
  norm_num

end MockTheta.N75
