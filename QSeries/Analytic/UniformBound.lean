module

public import Mathlib.Analysis.Complex.Exponential
public import Mathlib.Analysis.Normed.Group.Basic
public import Mathlib.Topology.MetricSpace.Pseudo.Basic
public import Mathlib.Topology.UniformSpace.UniformConvergence
import Mathlib.Tactic

/-!
# Uniform convergence from an error bound

Two small tools for radial limits that are uniform in a parameter:

* `tendstoUniformlyOn_of_norm_sub_le`: if `‖F i x − f x‖ ≤ E i` for all `x ∈ s`, eventually
  along a filter, and `E → 0`, then `F → f` uniformly on `s`;
* `exp_neg_le_two_div_sq`: `e^{−z} ≤ 2/z²` for `z > 0`.

Source: `MockTheta/N7V251A.lean` (v251 Theorem 276 (2), Lemma P341 (2)).
-/

@[expose] public section

namespace QSeries.Analytic

open Filter Topology

/-- `e^{−z} ≤ 2/z²` for `z > 0`. -/
theorem exp_neg_le_two_div_sq {z : ℝ} (hz : 0 < z) : Real.exp (-z) ≤ 2 / z ^ 2 := by
  have h := Real.quadratic_le_exp_of_nonneg hz.le
  rw [Real.exp_neg, le_div_iff₀ (by positivity), inv_mul_le_iff₀ (Real.exp_pos _)]
  nlinarith

/-- From an error bound `E → 0` valid on `s` to uniform convergence on `s`. -/
theorem tendstoUniformlyOn_of_norm_sub_le {ι α G : Type*} [SeminormedAddCommGroup G]
    {F : ι → α → G} {f : α → G} {p : Filter ι} {s : Set α} {E : ι → ℝ}
    (hE : Tendsto E p (𝓝 0)) (h : ∀ᶠ i in p, ∀ x ∈ s, ‖F i x - f x‖ ≤ E i) :
    TendstoUniformlyOn F f p s := by
  rw [Metric.tendstoUniformlyOn_iff]
  intro ε hε
  filter_upwards [h, hE.eventually (gt_mem_nhds hε)] with i h1 h2 x hx
  rw [dist_comm, dist_eq_norm]
  exact (h1 x hx).trans_lt h2

end QSeries.Analytic
