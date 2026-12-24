module

public import QSeries.Analytic.QPochhammerParam
import Mathlib.Tactic

/-!
# `(a; q)_∞` is jointly continuous in `(a, q)` on `ℂ × {‖q‖ < 1}`

* `continuousAt_qPochhammerInf`: `(a, q) ↦ (a; q)_∞` is continuous at every `(a₀, q₀)` with
  `‖q₀‖ < 1` (the product converges locally uniformly in both variables);
* `continuousAt_qPochhammerInf_comp`: the same for `p ↦ (a(p); q(p))_∞` with `a`, `q` continuous
  at a point of any topological space.
-/

@[expose] public section

namespace QSeries.Analytic

open Filter Topology Set

/-- `(a, q) ↦ (a; q)_∞` is continuous at every point with `‖q‖ < 1`. -/
theorem continuousAt_qPochhammerInf {a₀ q₀ : ℂ} (hq₀ : ‖q₀‖ < 1) :
    ContinuousAt (fun p : ℂ × ℂ ↦ qPochhammerInf p.1 p.2) (a₀, q₀) := by
  obtain ⟨ρ, hρ1, hρ2⟩ := exists_between hq₀
  have hρ0 : 0 ≤ ρ := (norm_nonneg _).trans hρ1.le
  set K : Set (ℂ × ℂ) := {p | ‖p.2‖ < ρ} ∩ {p | ‖p.1‖ < ‖a₀‖ + 1}
  have hK : IsOpen K :=
    (isOpen_lt (by fun_prop) continuous_const).inter (isOpen_lt (by fun_prop) continuous_const)
  have hz : (a₀, q₀) ∈ K := ⟨hρ1, by simp⟩
  have hsum : Summable fun n : ℕ ↦ (‖a₀‖ + 1) * ρ ^ n :=
    (summable_geometric_of_lt_one hρ0 hρ2).mul_left _
  have hprod : HasProdLocallyUniformlyOn (fun (n : ℕ) (p : ℂ × ℂ) ↦ 1 + -(p.1 * p.2 ^ n))
      (fun p ↦ ∏' i : ℕ, (1 + -(p.1 * p.2 ^ i))) K := by
    refine hsum.hasProdLocallyUniformlyOn_nat_one_add hK (.of_forall fun n p hp ↦ ?_)
      fun n ↦ ?_
    · rw [norm_neg, norm_mul, norm_pow]
      have h1 : ‖p.2‖ < ρ := hp.1
      have h2 : ‖p.1‖ < ‖a₀‖ + 1 := hp.2
      gcongr
    · exact (by fun_prop : Continuous fun p : ℂ × ℂ ↦ -(p.1 * p.2 ^ n)).continuousOn
  have hc : ContinuousOn (fun p : ℂ × ℂ ↦ ∏' i : ℕ, (1 + -(p.1 * p.2 ^ i))) K :=
    hprod.tendstoLocallyUniformlyOn_finsetRange.continuousOn
      (Frequently.of_forall fun N ↦ (by fun_prop :
        Continuous fun p : ℂ × ℂ ↦ ∏ i ∈ Finset.range N, (1 + -(p.1 * p.2 ^ i))).continuousOn)
  have hat := hc.continuousAt (hK.mem_nhds hz)
  refine hat.congr ?_
  filter_upwards [hK.mem_nhds hz] with p hp
  have hp1 : ‖p.2‖ < 1 := lt_trans hp.1 hρ2
  rw [qPochhammerInf_eq_tprod _ hp1]
  simp only [sub_eq_add_neg]

/-- `p ↦ (a(p); q(p))_∞` is continuous at `p₀` if `a`, `q` are and `‖q(p₀)‖ < 1`. -/
theorem continuousAt_qPochhammerInf_comp {X : Type*} [TopologicalSpace X] {a q : X → ℂ}
    {p₀ : X} (ha : ContinuousAt a p₀) (hq : ContinuousAt q p₀) (hq₀ : ‖q p₀‖ < 1) :
    ContinuousAt (fun p ↦ qPochhammerInf (a p) (q p)) p₀ :=
  (continuousAt_qPochhammerInf (a₀ := a p₀) hq₀).comp (f := fun p ↦ (a p, q p))
    (ha.prodMk hq)

end QSeries.Analytic
