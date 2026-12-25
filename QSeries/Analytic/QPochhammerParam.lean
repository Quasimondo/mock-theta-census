module

public import QSeries.Analytic.QPochhammerInf
public import Mathlib.Analysis.Complex.LocallyUniformLimit
public import Mathlib.Analysis.Normed.Module.MultipliableUniformlyOn
import Mathlib.Tactic

/-!
# `(a(z); q(z))_∞` as a holomorphic function of a parameter

* `norm_qPochhammer_sub_one_le`, `norm_qPochhammerInf_sub_one_le`:
  `‖(a; q)_∞ − 1‖ ≤ exp(‖a‖/(1 − ‖q‖)) − 1` for `‖q‖ < 1` (and the same for `(a; q)_n`);
  `qPochhammerInf_zero_eq_one`: `(0; q)_∞ = 1`;
* `differentiableOn_qPochhammerInf_comp`: if `a`, `q` are holomorphic on an open set `U ⊆ ℂ` and
  `‖q‖ < 1` there, then `z ↦ (a(z); q(z))_∞` is holomorphic on `U` (the product converges
  locally uniformly). So, for example, `p ↦ (−p; p²)_∞` is holomorphic on the unit disc;
* `norm_qPochhammerInf_sub_one_le_mul`, `isBigO_qPochhammerInf_sub_one`:
  `‖(a; q)_∞ − 1‖ ≤ 2e²·‖a‖` for `‖a‖ ≤ 1`, `‖q‖ ≤ ½`; so if `a = O(g)` along a filter on which
  eventually `‖a‖ ≤ 1` and `‖q‖ ≤ ½`, then `(a; q)_∞ − 1 = O(g)`.
-/

@[expose] public section

namespace QSeries.Analytic

open Filter Topology Finset Asymptotics

section Field

variable {𝕜 : Type*} [NormedField 𝕜] {q : 𝕜}

/-- `‖(a; q)_n − 1‖ ≤ exp(‖a‖/(1 − ‖q‖)) − 1`. -/
theorem norm_qPochhammer_sub_one_le (a : 𝕜) (hq : ‖q‖ < 1) (N : ℕ) :
    ‖qPochhammer a q N - 1‖ ≤ Real.exp (‖a‖ / (1 - ‖q‖)) - 1 := by
  have hg := summable_geometric_of_lt_one (norm_nonneg q) hq
  have h := (range N).norm_prod_one_add_sub_one_le fun k ↦ -(a * q ^ k)
  rw [qPochhammer]
  simp only [← sub_eq_add_neg, norm_neg, norm_mul, norm_pow] at h
  refine h.trans (sub_le_sub_right (Real.exp_le_exp.mpr ?_) 1)
  refine ((hg.mul_left ‖a‖).sum_le_tsum _ fun _ _ ↦ by positivity).trans_eq ?_
  rw [tsum_mul_left, tsum_geometric_of_lt_one (norm_nonneg q) hq, div_eq_mul_inv]

/-- `‖(a; q)_∞ − 1‖ ≤ exp(‖a‖/(1 − ‖q‖)) − 1`. -/
theorem norm_qPochhammerInf_sub_one_le [CompleteSpace 𝕜] (a : 𝕜) (hq : ‖q‖ < 1) :
    ‖qPochhammerInf a q - 1‖ ≤ Real.exp (‖a‖ / (1 - ‖q‖)) - 1 :=
  le_of_tendsto ((tendsto_qPochhammer_qPochhammerInf a hq).sub_const 1).norm
    (Eventually.of_forall fun N ↦ norm_qPochhammer_sub_one_le a hq N)

/-- `‖(a; q)_∞ − 1‖ ≤ 2e²·‖a‖` for `‖a‖ ≤ 1`, `‖q‖ ≤ ½`. -/
theorem norm_qPochhammerInf_sub_one_le_mul [CompleteSpace 𝕜] {a : 𝕜} (ha : ‖a‖ ≤ 1)
    (hq : ‖q‖ ≤ 1 / 2) : ‖qPochhammerInf a q - 1‖ ≤ 2 * Real.exp 2 * ‖a‖ := by
  have hq1 : ‖q‖ < 1 := by linarith
  have hx : ‖a‖ / (1 - ‖q‖) ≤ 2 * ‖a‖ := by
    rw [div_le_iff₀ (by linarith)]
    nlinarith [norm_nonneg a]
  have hx0 : 0 ≤ ‖a‖ / (1 - ‖q‖) := div_nonneg (norm_nonneg a) (by linarith)
  have h1 : Real.exp (‖a‖ / (1 - ‖q‖)) - 1 ≤
      ‖a‖ / (1 - ‖q‖) * Real.exp (‖a‖ / (1 - ‖q‖)) := by
    have := Real.add_one_le_exp (-(‖a‖ / (1 - ‖q‖)))
    have he := Real.exp_pos (‖a‖ / (1 - ‖q‖))
    have hm : Real.exp (‖a‖ / (1 - ‖q‖)) * Real.exp (-(‖a‖ / (1 - ‖q‖))) = 1 := by
      rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
    nlinarith
  have h2 : Real.exp (‖a‖ / (1 - ‖q‖)) ≤ Real.exp 2 := Real.exp_le_exp.mpr (by linarith)
  calc ‖qPochhammerInf a q - 1‖ ≤ Real.exp (‖a‖ / (1 - ‖q‖)) - 1 :=
        norm_qPochhammerInf_sub_one_le a hq1
    _ ≤ ‖a‖ / (1 - ‖q‖) * Real.exp (‖a‖ / (1 - ‖q‖)) := h1
    _ ≤ 2 * ‖a‖ * Real.exp 2 := by gcongr
    _ = 2 * Real.exp 2 * ‖a‖ := by ring

/-- `(0; q)_∞ = 1`. -/
theorem qPochhammerInf_zero_eq_one [CompleteSpace 𝕜] (hq : ‖q‖ < 1) :
    qPochhammerInf (0 : 𝕜) q = 1 := by
  have h := norm_qPochhammerInf_sub_one_le (0 : 𝕜) hq
  rw [norm_zero, zero_div, Real.exp_zero, sub_self] at h
  exact sub_eq_zero.mp (norm_le_zero_iff.mp h)

end Field

/-- If `a`, `q` are holomorphic on an open set `U` and `‖q‖ < 1` there, then
`z ↦ (a(z); q(z))_∞` is holomorphic on `U`. -/
theorem differentiableOn_qPochhammerInf_comp {U : Set ℂ} (hU : IsOpen U) {a q : ℂ → ℂ}
    (ha : DifferentiableOn ℂ a U) (hq : DifferentiableOn ℂ q U) (hq1 : ∀ z ∈ U, ‖q z‖ < 1) :
    DifferentiableOn ℂ (fun z ↦ qPochhammerInf (a z) (q z)) U := by
  intro z₀ hz₀
  obtain ⟨ρ, hρ1, hρ2⟩ := exists_between (hq1 z₀ hz₀)
  have hρ0 : 0 ≤ ρ := (norm_nonneg _).trans hρ1.le
  set K : Set ℂ := (U ∩ (fun z ↦ ‖q z‖) ⁻¹' Set.Iio ρ) ∩
    (U ∩ (fun z ↦ ‖a z‖) ⁻¹' Set.Iio (‖a z₀‖ + 1)) with hKdef
  have hK : IsOpen K :=
    (hq.continuousOn.norm.isOpen_inter_preimage hU isOpen_Iio).inter
      (ha.continuousOn.norm.isOpen_inter_preimage hU isOpen_Iio)
  have hz : z₀ ∈ K := ⟨⟨hz₀, hρ1⟩, hz₀, by simp⟩
  have hKU : K ⊆ U := fun z hz ↦ hz.1.1
  have hsum : Summable fun n : ℕ ↦ (‖a z₀‖ + 1) * ρ ^ n :=
    (summable_geometric_of_lt_one hρ0 hρ2).mul_left _
  have hprod : HasProdLocallyUniformlyOn (fun (n : ℕ) z ↦ 1 + -(a z * q z ^ n))
      (fun z ↦ ∏' i : ℕ, (1 + -(a z * q z ^ i))) K := by
    refine hsum.hasProdLocallyUniformlyOn_nat_one_add hK (.of_forall fun n z hz ↦ ?_) fun n ↦ ?_
    · rw [norm_neg, norm_mul, norm_pow]
      have h1 : ‖q z‖ < ρ := hz.1.2
      have h2 : ‖a z‖ < ‖a z₀‖ + 1 := hz.2.2
      gcongr
    · exact (((ha.mono hKU).continuousOn).mul ((hq.mono hKU).continuousOn.pow n)).neg
  have hd : DifferentiableOn ℂ (fun z ↦ ∏' i : ℕ, (1 + -(a z * q z ^ i))) K :=
    hprod.differentiableOn (.of_forall fun s ↦ by
      simpa [Finset.prod_fn] using DifferentiableOn.finsetProd fun i _ ↦
        (differentiableOn_const 1).add
          (((ha.mono hKU).mul ((hq.mono hKU).pow i)).neg)) hK
  have hat := (hd z₀ hz).differentiableAt (hK.mem_nhds hz)
  refine (hat.congr_of_eventuallyEq ?_).differentiableWithinAt
  filter_upwards [hK.mem_nhds hz] with z hz'
  rw [qPochhammerInf_eq_tprod _ (hq1 z (hKU hz'))]
  simp only [sub_eq_add_neg]

/-- If `a = O(g)` along `l`, and eventually `‖a‖ ≤ 1` and `‖q‖ ≤ ½`, then
`(a; q)_∞ − 1 = O(g)` along `l`. -/
theorem isBigO_qPochhammerInf_sub_one {α 𝕜 : Type*} [NormedField 𝕜] [CompleteSpace 𝕜]
    {l : Filter α} {a q g : α → 𝕜} (ha : a =O[l] g) (ha1 : ∀ᶠ z in l, ‖a z‖ ≤ 1)
    (hq : ∀ᶠ z in l, ‖q z‖ ≤ 1 / 2) :
    (fun z ↦ qPochhammerInf (a z) (q z) - 1) =O[l] g := by
  refine IsBigO.trans (IsBigO.of_bound (2 * Real.exp 2) ?_) ha
  filter_upwards [ha1, hq] with z h1 h2
  exact norm_qPochhammerInf_sub_one_le_mul h1 h2

end QSeries.Analytic
