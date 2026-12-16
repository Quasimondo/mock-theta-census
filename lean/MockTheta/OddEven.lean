module

public import MockTheta.LemmaP184
public import Mathlib.Analysis.Normed.Ring.InfiniteSum
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
public import Mathlib.Analysis.Complex.LocallyUniformLimit
public import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Tactic

/-!
# v189: the odd-even partitions `OE(n)`

`𝒪(q) = Σ_{k≥0} q^{k(k+1)/2}/(q²; q²)_k = Σ_n OE(n)qⁿ`, so that `g₁(τ) = 𝒪(e^{−τ})`
(`V189.gc`). Here `OE(n)` is defined as a finite sum of partition counts:
`OE(n) = Σ_k p_k((n − k(k+1)/2)/2)`, the sum over the `k` with `k(k+1)/2 ≤ n` and
`n − k(k+1)/2` even, where `p_k(m)` is the number of partitions of `m` into parts `≤ k`
(`1/(y; y)_k = Σ_m p_k(m)y^m`). Proved here: the generating function (`hasSum_OE`), Cauchy's
formula for `OE(n)` on any interval of length `2π`, the periodicity and the conjugation symmetry
of `g_c`, the splitting `𝒪(−e^{−τ}) = ½(1 + i)g_i(τ) + ½(1 − i)g_{−i}(τ)`, and the continuity of
`g_c` in `Re τ > 0` for `|c| ≤ 1`.
-/

@[expose] public section

open Complex Finset Filter Topology MeasureTheory
open scoped Real

noncomputable section

namespace MockTheta.V189

/-! ### The definition -/

/-- `p_k(m)`, the number of partitions of `m` into parts `≤ k`: `p_0(m) = [m = 0]` and
`p_{k+1}(m) = Σ_{a+b=m, (k+1) ∣ a} p_k(b)`. -/
def pLe : ℕ → ℕ → ℕ
  | 0, m => if m = 0 then 1 else 0
  | k + 1, m => ∑ p ∈ antidiagonal m, if (k + 1) ∣ p.1 then pLe k p.2 else 0

/-- The contribution of the term `k` of `𝒪` to `OE(n)`: `p_k(m)` if `n = k(k+1)/2 + 2m`. -/
def oeK (k n : ℕ) : ℕ := ∑ m ∈ range (n + 1), if k * (k + 1) / 2 + 2 * m = n then pLe k m else 0

/-- `OE(n)`, the coefficients of `𝒪(q) = Σ_k q^{k(k+1)/2}/(q²; q²)_k`. -/
def OE (n : ℕ) : ℕ := ∑ k ∈ range (n + 1), oeK k n

/-- The first entry of the table of v189 §7: `OE(100) = 8736`. -/
lemma OE_hundred : OE 100 = 8736 := by decide +kernel

/-! ### The generating function of `p_k` -/

lemma hasSum_div_ind {y : ℂ} (hy : ‖y‖ < 1) (k : ℕ) :
    HasSum (fun a : ℕ ↦ (if (k + 1) ∣ a then (1 : ℂ) else 0) * y ^ a) (1 - y ^ (k + 1))⁻¹ := by
  have hg : Function.Injective fun i : ℕ ↦ (k + 1) * i := fun i j h ↦ by
    simpa using h
  rw [← hg.hasSum_iff]
  · have h := hasSum_geometric_of_norm_lt_one (ξ := y ^ (k + 1))
      (by rw [norm_pow]; exact pow_lt_one₀ (norm_nonneg _) hy (by omega))
    convert h using 1
    funext i
    simp [pow_mul]
  · intro a ha
    have : ¬ (k + 1) ∣ a := fun ⟨i, hi⟩ ↦ ha ⟨i, hi.symm⟩
    simp [this]

lemma summable_norm_div_ind {y : ℂ} (hy : ‖y‖ < 1) (k : ℕ) :
    Summable fun a : ℕ ↦ ‖(if (k + 1) ∣ a then (1 : ℂ) else 0) * y ^ a‖ := by
  refine Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun a ↦ ?_)
    (summable_geometric_of_lt_one (norm_nonneg y) hy)
  rw [norm_mul, norm_pow]
  split_ifs <;> simp [pow_nonneg (norm_nonneg y)]

/-- `Σ_m p_k(m)y^m = 1/(y; y)_k` for `|y| < 1`, with absolute convergence. -/
theorem hasSum_pLe {y : ℂ} (hy : ‖y‖ < 1) (k : ℕ) :
    HasSum (fun m : ℕ ↦ (pLe k m : ℂ) * y ^ m) (pochQ y k)⁻¹ ∧
      Summable fun m : ℕ ↦ ‖(pLe k m : ℂ) * y ^ m‖ := by
  induction k with
  | zero =>
    have h : (fun m : ℕ ↦ (pLe 0 m : ℂ) * y ^ m) = fun m ↦ if m = 0 then 1 else 0 := by
      funext m; by_cases hm : m = 0 <;> simp [pLe, hm]
    refine ⟨?_, ?_⟩
    · rw [h]; simpa [pochQ] using hasSum_ite_eq 0 (1 : ℂ)
    · exact summable_of_ne_finset_zero (s := {0}) fun m hm ↦ by
        simp at hm; simp [pLe, hm]
  | succ k ih =>
    obtain ⟨h1, h2⟩ := ih
    set d : ℕ → ℂ := fun a ↦ (if (k + 1) ∣ a then (1 : ℂ) else 0) * y ^ a
    set f : ℕ → ℂ := fun m ↦ (pLe k m : ℂ) * y ^ m
    have hd : HasSum d (1 - y ^ (k + 1))⁻¹ := hasSum_div_ind hy k
    have hdn : Summable fun a ↦ ‖d a‖ := summable_norm_div_ind hy k
    have h1' : HasSum f (pochQ y k)⁻¹ := h1
    have h2' : Summable fun a ↦ ‖f a‖ := h2
    have he : (fun m : ℕ ↦ (pLe (k + 1) m : ℂ) * y ^ m) =
        fun m ↦ ∑ kl ∈ antidiagonal m, d kl.1 * f kl.2 := by
      funext m
      simp only [pLe, Nat.cast_sum, Finset.sum_mul, d, f]
      refine Finset.sum_congr rfl fun p hp ↦ ?_
      rw [mem_antidiagonal] at hp
      rw [← hp, pow_add]
      split_ifs <;> simp; ring
    refine ⟨?_, (summable_norm_sum_mul_antidiagonal_of_summable_norm hdn h2').congr fun m ↦ by
      rw [congrFun he m]⟩
    rw [he]
    have hs := (summable_norm_sum_mul_antidiagonal_of_summable_norm hdn h2').of_norm
    have ht := tsum_mul_tsum_eq_tsum_sum_antidiagonal_of_summable_norm hdn h2'
    rw [hd.tsum_eq, h1'.tsum_eq] at ht
    rw [pochQ_succ, mul_inv, mul_comm, ht]
    exact hs.hasSum

/-! ### The generating function of `OE` -/

lemma tri_cast (k : ℕ) : ((k * (k + 1) / 2 : ℕ) : ℂ) = (k : ℂ) * (k + 1) / 2 := by
  rw [Nat.cast_div (Nat.even_mul_succ_self k).two_dvd (by norm_num)]
  push_cast; ring

lemma le_tri (k : ℕ) : k ≤ k * (k + 1) / 2 := by
  rw [Nat.le_div_iff_mul_le (by norm_num)]
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · simp
  · nlinarith

lemma oeK_eq (k m : ℕ) : oeK k (k * (k + 1) / 2 + 2 * m) = pLe k m := by
  rw [oeK, Finset.sum_eq_single m]
  · simp
  · intro b _ hb
    rw [ite_eq_right_iff]; intro h; omega
  · intro hm; simp at hm; omega

lemma oeK_eq_zero {k n : ℕ} (h : ∀ m, k * (k + 1) / 2 + 2 * m ≠ n) : oeK k n = 0 := by
  rw [oeK]
  exact Finset.sum_eq_zero fun m _ ↦ by rw [ite_eq_right_iff]; exact fun h' ↦ absurd h' (h m)

lemma oeK_eq_zero_of_lt {k n : ℕ} (h : n < k) : oeK k n = 0 :=
  oeK_eq_zero fun m ↦ by
    have := le_tri k
    omega

/-- The row `k`: `Σ_n oeK(k, n)xⁿ = x^{k(k+1)/2}/(x²; x²)_k`. -/
lemma hasSum_oeK {x : ℂ} (hx : ‖x‖ < 1) (k : ℕ) :
    HasSum (fun n : ℕ ↦ (oeK k n : ℂ) * x ^ n) (x ^ (k * (k + 1) / 2) * (pochQ (x ^ 2) k)⁻¹) ∧
      Summable fun n : ℕ ↦ ‖(oeK k n : ℂ) * x ^ n‖ := by
  have hx2 : ‖x ^ 2‖ < 1 := by rw [norm_pow]; exact pow_lt_one₀ (norm_nonneg _) hx (by norm_num)
  obtain ⟨h1, h2⟩ := hasSum_pLe hx2 k
  have hg : Function.Injective fun m : ℕ ↦ k * (k + 1) / 2 + 2 * m := fun i j h ↦ by
    simp only at h; omega
  have hz : ∀ n, n ∉ Set.range (fun m : ℕ ↦ k * (k + 1) / 2 + 2 * m) →
      (oeK k n : ℂ) * x ^ n = 0 := fun n hn ↦ by
    rw [oeK_eq_zero fun m h ↦ hn ⟨m, h⟩]; simp
  have hcomp : ((fun n : ℕ ↦ (oeK k n : ℂ) * x ^ n) ∘ fun m ↦ k * (k + 1) / 2 + 2 * m) =
      fun m ↦ x ^ (k * (k + 1) / 2) * ((pLe k m : ℂ) * (x ^ 2) ^ m) := by
    funext m; simp only [Function.comp_apply, oeK_eq]; rw [pow_add, pow_mul]; ring
  refine ⟨?_, ?_⟩
  · rw [← hg.hasSum_iff hz, hcomp]
    exact h1.mul_left _
  · have hz' : ∀ n, n ∉ Set.range (fun m : ℕ ↦ k * (k + 1) / 2 + 2 * m) →
        ‖(oeK k n : ℂ) * x ^ n‖ = 0 := fun n hn ↦ by rw [hz n hn, norm_zero]
    rw [← hg.summable_iff hz']
    have : ((fun n : ℕ ↦ ‖(oeK k n : ℂ) * x ^ n‖) ∘ fun m ↦ k * (k + 1) / 2 + 2 * m) =
        fun m ↦ ‖x ^ (k * (k + 1) / 2)‖ * ‖(pLe k m : ℂ) * (x ^ 2) ^ m‖ := by
      funext m; rw [Function.comp_apply, ← norm_mul, ← (congrFun hcomp m)]; rfl
    rw [this]
    exact h2.mul_left _

/-- `Σ_n OE(n)xⁿ = Σ_k x^{k(k+1)/2}/(x²; x²)_k` for `|x| < 1`. -/
theorem hasSum_OE {x : ℂ} (hx : ‖x‖ < 1) :
    HasSum (fun n : ℕ ↦ (OE n : ℂ) * x ^ n)
      (∑' k : ℕ, x ^ (k * (k + 1) / 2) * (pochQ (x ^ 2) k)⁻¹) := by
  set F : ℕ × ℕ → ℂ := fun p ↦ (oeK p.1 p.2 : ℂ) * x ^ p.2
  set r : ℝ := ‖x‖
  have hr : ‖(r : ℂ)‖ < 1 := by simpa [r] using hx
  -- absolute summability over `ℕ × ℕ`
  have hrow : ∀ k, ∑' n : ℕ, ‖F (k, n)‖ = r ^ (k * (k + 1) / 2) * ‖(pochQ ((r : ℂ) ^ 2) k)⁻¹‖ := by
    intro k
    have h := (hasSum_oeK hr k).1
    have e : (fun n : ℕ ↦ ‖F (k, n)‖) = fun n ↦ ((oeK k n : ℂ) * (r : ℂ) ^ n).re := by
      funext n; simp [F, r, ← Complex.ofReal_pow]
    rw [e, ← Complex.re_tsum (hasSum_oeK hr k).1.summable, h.tsum_eq]
    have hp : ∀ j, (pochQ ((r : ℂ) ^ 2) j) = ((∏ i ∈ range j, (1 - (r ^ 2) ^ (i + 1)) : ℝ) : ℂ) :=
      fun j ↦ by simp [pochQ]
    rw [hp, ← Complex.ofReal_inv, ← Complex.ofReal_pow, ← Complex.ofReal_mul, Complex.ofReal_re,
      Complex.norm_real, Real.norm_eq_abs]
    congr 1
    refine (abs_of_nonneg (inv_nonneg.2 (Finset.prod_nonneg fun i _ ↦ ?_))).symm
    have : (r ^ 2) ^ (i + 1) ≤ 1 := pow_le_one₀ (by positivity)
      (pow_le_one₀ (norm_nonneg _) hx.le)
    linarith
  have hsum : Summable fun p : ℕ × ℕ ↦ ‖F p‖ := by
    refine summable_prod_of_nonneg (fun _ ↦ norm_nonneg _) |>.2 ⟨fun k ↦ (hasSum_oeK hx k).2, ?_⟩
    simp only [hrow]
    have hr2 : ‖(r : ℂ) ^ 2‖ < 1 := by
      rw [norm_pow]; exact pow_lt_one₀ (norm_nonneg _) hr (by norm_num)
    refine Summable.of_nonneg_of_le (fun _ ↦ by positivity) (fun k ↦ ?_)
      ((summable_geometric_of_lt_one (norm_nonneg x) hx).mul_right
        (Real.exp (‖(r : ℂ) ^ 2‖ / (1 - ‖(r : ℂ) ^ 2‖) ^ 2)))
    refine mul_le_mul (pow_le_pow_of_le_one (norm_nonneg _) hx.le ?_)
      (norm_inv_pochQ_le hr2 k) (norm_nonneg _) (by positivity)
    exact le_tri k
  have hF := hsum.of_norm.hasSum
  -- summing the rows
  have h1 := hF.prod_fiberwise fun k ↦ (hasSum_oeK hx k).1
  -- summing the columns
  have hF' : HasSum (F ∘ Prod.swap) (∑' p, F p) := (Equiv.prodComm ℕ ℕ).hasSum_iff.2 hF
  have h2 := hF'.prod_fiberwise fun n ↦ (show HasSum (fun k ↦ F (k, n)) ((OE n : ℂ) * x ^ n) by
    rw [OE, Nat.cast_sum, Finset.sum_mul]
    exact hasSum_sum_of_ne_finset_zero fun k hk ↦ by
      simp only [F]; rw [oeK_eq_zero_of_lt (by simp at hk; omega)]; simp)
  rw [h1.tsum_eq.symm] at h2
  exact h2

/-- `g₁(τ) = 𝒪(e^{−τ}) = Σ_n OE(n)e^{−nτ}` for `Re τ > 0`. -/
theorem hasSum_OE_gc {τ : ℂ} (hτ : 0 < τ.re) :
    HasSum (fun n : ℕ ↦ (OE n : ℂ) * cexp (-(n : ℂ) * τ)) (gc 1 τ) := by
  have hx : ‖cexp (-τ)‖ < 1 := by
    rw [Complex.norm_exp]
    calc Real.exp (-τ).re < Real.exp 0 := Real.exp_lt_exp.2 (by simp; linarith)
      _ = 1 := Real.exp_zero
  have h := hasSum_OE hx
  have e1 : ∀ n : ℕ, cexp (-(n : ℂ) * τ) = cexp (-τ) ^ n := fun n ↦ by
    rw [← Complex.exp_nat_mul]; ring_nf
  simp only [e1]
  convert h using 1
  rw [gc]
  refine tsum_congr fun k ↦ ?_
  have e2 : cexp (-τ) ^ 2 = cexp (-2 * τ) := by rw [← Complex.exp_nat_mul]; ring_nf
  have e3 : cexp (-τ) ^ (k * (k + 1) / 2) = cexp (-τ * ((k : ℂ) * (k + 1) / 2)) := by
    rw [← Complex.exp_nat_mul, tri_cast]; ring_nf
  rw [one_pow, one_mul, div_eq_mul_inv, e2, e3]

/-! ### Convergence, continuity, periodicity and symmetry of `g_c` -/

/-- The terms of `g_c(τ)` for `|c| ≤ 1` and `Re τ > t₀ > 0` are at most `K·e^{−nt₀/2}`. -/
lemma norm_gc_term_le {c τ : ℂ} (hc : ‖c‖ ≤ 1) {t0 : ℝ} (ht0 : 0 < t0) (hτ : t0 ≤ τ.re) (n : ℕ) :
    ‖c ^ n * cexp (-τ * ((n : ℂ) * (n + 1) / 2)) / pochQ (cexp (-2 * τ)) n‖ ≤
      Real.exp (Real.exp (-2 * t0) / (1 - Real.exp (-2 * t0)) ^ 2) * Real.exp (-t0 / 2) ^ n := by
  set r0 := Real.exp (-2 * t0)
  have hr0 : r0 < 1 := by
    simp only [r0]; rw [← Real.exp_zero]; exact Real.exp_lt_exp.2 (by linarith)
  have hr00 : 0 ≤ r0 := (Real.exp_pos _).le
  have hQ : ‖cexp (-2 * τ)‖ < 1 := norm_Q_lt (by linarith)
  have hQr : ‖cexp (-2 * τ)‖ ≤ r0 := by
    rw [Complex.norm_exp]; simp only [r0]
    exact Real.exp_le_exp.2 (by simp; linarith)
  rw [div_eq_mul_inv, norm_mul, norm_mul, norm_pow]
  have h0 : ‖c‖ ^ n ≤ 1 := pow_le_one₀ (norm_nonneg _) hc
  have h1 : ‖cexp (-τ * ((n : ℂ) * (n + 1) / 2))‖ ≤ Real.exp (-t0 / 2) ^ n := by
    rw [Complex.norm_exp, ← Real.exp_nat_mul]
    refine Real.exp_le_exp.2 ?_
    have : (-τ * ((n : ℂ) * (n + 1) / 2)).re = -τ.re * ((n : ℝ) * (n + 1) / 2) := by
      simp [mul_re]
    rw [this]
    have hn : (n : ℝ) / 2 ≤ (n : ℝ) * (n + 1) / 2 := by
      have : (0 : ℝ) ≤ n := Nat.cast_nonneg n
      nlinarith
    have : (0 : ℝ) ≤ n := Nat.cast_nonneg n
    nlinarith
  have h2 : ‖(pochQ (cexp (-2 * τ)) n)⁻¹‖ ≤ Real.exp (r0 / (1 - r0) ^ 2) := by
    refine (norm_inv_pochQ_le hQ n).trans (Real.exp_le_exp.2 ?_)
    have hn0 := norm_nonneg (cexp (-2 * τ))
    have hd : (1 - r0) ^ 2 ≤ (1 - ‖cexp (-2 * τ)‖) ^ 2 := by
      apply pow_le_pow_left₀ (by linarith); linarith
    exact div_le_div₀ hr00 hQr (by nlinarith) hd
  calc ‖c‖ ^ n * ‖cexp (-τ * ((n : ℂ) * (n + 1) / 2))‖ * ‖(pochQ (cexp (-2 * τ)) n)⁻¹‖
      ≤ 1 * Real.exp (-t0 / 2) ^ n * Real.exp (r0 / (1 - r0) ^ 2) := by
        gcongr
    _ = _ := by ring

lemma summable_exp_half {t0 : ℝ} (ht0 : 0 < t0) (K : ℝ) :
    Summable fun n : ℕ ↦ K * Real.exp (-t0 / 2) ^ n :=
  (summable_geometric_of_lt_one (Real.exp_pos _).le (by
    rw [← Real.exp_zero]; exact Real.exp_lt_exp.2 (by linarith))).mul_left _

lemma summable_gc {c τ : ℂ} (hc : ‖c‖ ≤ 1) (hτ : 0 < τ.re) :
    Summable fun n : ℕ ↦ c ^ n * cexp (-τ * ((n : ℂ) * (n + 1) / 2)) / pochQ (cexp (-2 * τ)) n :=
  Summable.of_norm_bounded (summable_exp_half hτ _) (norm_gc_term_le hc hτ le_rfl)

/-- `g_c` is holomorphic in `Re τ > 0` for `|c| ≤ 1`. -/
lemma differentiableAt_gc {c τ : ℂ} (hc : ‖c‖ ≤ 1) (hτ : 0 < τ.re) :
    DifferentiableAt ℂ (gc c) τ := by
  set U : Set ℂ := {w : ℂ | τ.re / 2 < w.re}
  have hU : IsOpen U := isOpen_lt continuous_const Complex.continuous_re
  have hτU : τ ∈ U := by change τ.re / 2 < τ.re; linarith
  have ht0 : 0 < τ.re / 2 := by linarith
  have hd : DifferentiableOn ℂ (gc c) U := by
    refine differentiableOn_tsum_of_summable_norm (summable_exp_half ht0 _) (fun n ↦ ?_) hU
      fun n w hw ↦ norm_gc_term_le hc ht0 (le_of_lt hw) n
    refine DifferentiableOn.div (by fun_prop) ?_ fun w hw ↦ pochQ_ne
      (norm_Q_lt (by have : τ.re / 2 < w.re := hw; linarith)) n
    unfold pochQ
    exact (Differentiable.fun_finsetProd fun k _ ↦ by fun_prop).differentiableOn
  exact hd.differentiableAt (hU.mem_nhds hτU)

lemma continuousOn_gc' {c : ℂ} (hc : ‖c‖ ≤ 1) : ContinuousOn (gc c) {τ : ℂ | 0 < τ.re} :=
  fun _ hτ ↦ (differentiableAt_gc hc hτ).continuousAt.continuousWithinAt

lemma cexp_tri (τ : ℂ) (k : ℕ) :
    cexp (-τ * ((k : ℂ) * (k + 1) / 2)) = cexp (-τ) ^ (k * (k + 1) / 2) := by
  rw [← Complex.exp_nat_mul, tri_cast]; ring_nf

lemma cexp_two_pi_I_pow (k : ℕ) : cexp (-(2 * π * I)) ^ k = 1 := by
  rw [← Complex.exp_nat_mul, show (k : ℂ) * -(2 * π * I) = (-(k : ℤ) : ℤ) * (2 * π * I) by
    push_cast; ring, Complex.exp_int_mul_two_pi_mul_I]

/-- `g_c(τ + 2πi) = g_c(τ)`. -/
lemma gc_add_two_pi_I (c τ : ℂ) : gc c (τ + 2 * π * I) = gc c τ := by
  refine tsum_congr fun k ↦ ?_
  have e1 : cexp (-(τ + 2 * π * I)) = cexp (-τ) * cexp (-(2 * π * I)) := by
    rw [← Complex.exp_add]; ring_nf
  have e2 : cexp (-2 * (τ + 2 * π * I)) = cexp (-2 * τ) := by
    rw [show -2 * (τ + 2 * π * I) = -2 * τ + (-(2 : ℤ) : ℤ) * (2 * π * I) by push_cast; ring,
      Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]
  rw [cexp_tri, cexp_tri, e1, e2, mul_pow, cexp_two_pi_I_pow, mul_one]

lemma neg_one_pow_tri (k : ℕ) :
    ((-1 : ℂ)) ^ (k * (k + 1) / 2) = (1 + I) / 2 * I ^ k + (1 - I) / 2 * (-I) ^ k := by
  obtain ⟨j, r, hr, rfl⟩ : ∃ j r, r < 4 ∧ k = 4 * j + r :=
    ⟨k / 4, k % 4, Nat.mod_lt _ (by norm_num), (Nat.div_add_mod k 4).symm⟩
  have ht : (4 * j + r) * (4 * j + r + 1) / 2 =
      r * (r + 1) / 2 + 2 * (j * (4 * j + 2 * r + 1)) := by
    rw [show (4 * j + r) * (4 * j + r + 1) = r * (r + 1) + 2 * (2 * (j * (4 * j + 2 * r + 1))) by
      ring, Nat.add_mul_div_left _ _ (by norm_num)]
  have hI : ∀ z : ℂ, z ^ 4 = 1 → z ^ (4 * j + r) = z ^ r := fun z hz ↦ by
    rw [pow_add, pow_mul, hz, one_pow, one_mul]
  rw [ht, pow_add, pow_mul, show ((-1 : ℂ)) ^ 2 = 1 by norm_num, one_pow, mul_one,
    hI I (by rw [show (4 : ℕ) = 2 * 2 from rfl, pow_mul, I_sq]; norm_num),
    hI (-I) (by rw [show (4 : ℕ) = 2 * 2 from rfl, pow_mul, neg_sq, I_sq]; norm_num)]
  interval_cases r <;> simp [pow_succ] <;> ring_nf <;> simp [I_sq]

/-- `𝒪(−e^{−τ}) = g₁(τ − πi) = ½(1 + i)g_i(τ) + ½(1 − i)g_{−i}(τ)`. -/
lemma gc_sub_pi_I {τ : ℂ} (hτ : 0 < τ.re) :
    gc 1 (τ - π * I) = (1 + I) / 2 * gc I τ + (1 - I) / 2 * gc (-I) τ := by
  have hI : ‖I‖ ≤ 1 := by simp
  have hI' : ‖-I‖ ≤ 1 := by simp
  rw [gc, gc, gc, ← tsum_mul_left, ← tsum_mul_left,
    ← ((summable_gc hI hτ).mul_left _).tsum_add ((summable_gc hI' hτ).mul_left _)]
  refine tsum_congr fun k ↦ ?_
  have e1 : cexp (-(τ - π * I)) = cexp (-τ) * (-1) := by
    rw [show -(τ - π * I) = -τ + π * I by ring, Complex.exp_add, Complex.exp_pi_mul_I]
  have e2 : cexp (-2 * (τ - π * I)) = cexp (-2 * τ) := by
    rw [show -2 * (τ - π * I) = -2 * τ + (1 : ℤ) * (2 * π * I) by push_cast; ring,
      Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]
  rw [cexp_tri, cexp_tri, e1, e2, mul_pow, neg_one_pow_tri]
  ring

/-- `g_{c̄}(τ̄) = conj(g_c(τ))`. -/
lemma gc_conj (c τ : ℂ) : gc (starRingEnd ℂ c) (starRingEnd ℂ τ) = starRingEnd ℂ (gc c τ) := by
  rw [gc, gc, Complex.conj_tsum]
  refine tsum_congr fun k ↦ ?_
  have hp : ∀ Q : ℂ, starRingEnd ℂ (pochQ Q k) = pochQ (starRingEnd ℂ Q) k := fun Q ↦ by
    simp [pochQ, map_prod]
  have h2 : starRingEnd ℂ (2 : ℂ) = 2 := map_ofNat _ 2
  rw [map_div₀, map_mul, map_pow, hp, ← Complex.exp_conj, ← Complex.exp_conj]
  simp [h2]

/-! ### Cauchy's formula for `OE(n)` -/

lemma integral_exp_period (a : ℝ) (k : ℤ) :
    ∫ θ in a..a + 2 * π, cexp ((k * I) * θ) = if k = 0 then (2 * π : ℂ) else 0 := by
  split_ifs with hk
  · subst hk; simp
  · have hc : (k : ℂ) * I ≠ 0 := mul_ne_zero (by exact_mod_cast hk) I_ne_zero
    rw [integral_exp_mul_complex hc, show (k : ℂ) * I * ((a + 2 * π : ℝ) : ℂ) =
      k * I * a + k * (2 * π * I) by push_cast; ring, Complex.exp_add,
      Complex.exp_int_mul_two_pi_mul_I, mul_one, sub_self, zero_div]

/-- The terms of Cauchy's integral. -/
def cauchyF (t : ℝ) (n m : ℕ) (θ : ℝ) : ℂ :=
  (OE m : ℂ) * cexp (-(m : ℂ) * ((t : ℂ) - θ * I)) * cexp (n * ((t : ℂ) - θ * I))

lemma continuous_cauchyF (t : ℝ) (n m : ℕ) : Continuous (cauchyF t n m) := by
  unfold cauchyF; fun_prop

lemma norm_cauchyF (t : ℝ) (n m : ℕ) (θ : ℝ) :
    ‖cauchyF t n m θ‖ = (OE m : ℝ) * Real.exp (-(m * t)) * Real.exp (n * t) := by
  simp only [cauchyF, norm_mul, Complex.norm_natCast, Complex.norm_exp]
  congr 3 <;> simp

lemma integral_cauchyF (t a : ℝ) (n m : ℕ) :
    ∫ θ in a..a + 2 * π, cauchyF t n m θ = if m = n then 2 * π * (OE n : ℂ) else 0 := by
  have e : ∀ θ : ℝ, cauchyF t n m θ = (OE m : ℂ) * cexp ((n - m : ℂ) * t) *
      cexp ((((m : ℤ) - n : ℤ) : ℂ) * I * θ) := fun θ ↦ by
    simp only [cauchyF, mul_assoc, ← Complex.exp_add]; congr 2; push_cast; ring
  simp_rw [e]
  rw [intervalIntegral.integral_const_mul, integral_exp_period]
  by_cases h : m = n
  · subst h; simp; ring
  · have h' : ((m : ℤ) - n : ℤ) ≠ 0 := by omega
    simp [h, h']

/-- **Cauchy's formula**: `OE(n) = (1/2π)∫_a^{a+2π} 𝒪(e^{−t+iθ})e^{n(t−iθ)}dθ` for `t > 0`. -/
theorem OE_eq_integral {t : ℝ} (ht : 0 < t) (a : ℝ) (n : ℕ) :
    (OE n : ℂ) = (2 * π)⁻¹ * ∫ θ in a..a + 2 * π,
      gc 1 ((t : ℂ) - θ * I) * cexp (n * ((t : ℂ) - θ * I)) := by
  have hre : ∀ θ : ℝ, 0 < ((t : ℂ) - θ * I).re := fun θ ↦ by simpa using ht
  have hlim : ∀ θ : ℝ, HasSum (fun m ↦ cauchyF t n m θ)
      (gc 1 ((t : ℂ) - θ * I) * cexp (n * ((t : ℂ) - θ * I))) := fun θ ↦
    (hasSum_OE_gc (hre θ)).mul_right _
  have hbs : Summable fun m : ℕ ↦ (OE m : ℝ) * Real.exp (-(m * t)) * Real.exp (n * t) := by
    have h := (hasSum_OE_gc (τ := (t : ℂ)) (by simpa using ht)).summable.norm
    refine (h.mul_right (Real.exp (n * t))).congr fun m ↦ ?_
    simp only [norm_mul, Complex.norm_natCast, Complex.norm_exp]
    congr 2; simp
  have hs := intervalIntegral.hasSum_integral_of_dominated_convergence (μ := volume)
    (a := a) (b := a + 2 * π) (F := cauchyF t n)
    (fun m _ ↦ (OE m : ℝ) * Real.exp (-(m * t)) * Real.exp (n * t))
    (fun m ↦ (continuous_cauchyF t n m).aestronglyMeasurable)
    (fun m ↦ Eventually.of_forall fun θ _ ↦ (norm_cauchyF t n m θ).le)
    (Eventually.of_forall fun _ _ ↦ hbs) intervalIntegrable_const
    (Eventually.of_forall fun θ _ ↦ hlim θ)
  simp only [integral_cauchyF] at hs
  have hu := (hasSum_ite_eq n (2 * π * (OE n : ℂ))).unique hs
  rw [← hu]
  have : (π : ℂ) ≠ 0 := by simp [Real.pi_ne_zero]
  push_cast
  field_simp

end MockTheta.V189
