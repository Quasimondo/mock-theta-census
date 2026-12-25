module

public import Mathlib.Topology.Algebra.Module.Cardinality
public import Mathlib.Analysis.Complex.Basic
import Mathlib.Tactic

/-!
# A continuous function that is locally constant off a countable set

`eq_of_eventually_countable_compl`: if `f : ℂ → ℂ` is continuous at `c` and equals `b` at the
points near `c` outside a countable set, then `f c = b`.
-/

@[expose] public section

open Set Filter Topology

namespace QSeries.Analytic

theorem eq_of_eventually_countable_compl {f : ℂ → ℂ} {c b : ℂ} (hf : ContinuousAt f c)
    {C : Set ℂ} (hC : C.Countable) (h : ∀ᶠ z in 𝓝 c, z ∉ C → f z = b) : f c = b := by
  have hd := Set.Countable.dense_compl ℂ hC
  have hne : (𝓝[Cᶜ] c).NeBot :=
    mem_closure_iff_nhdsWithin_neBot.1 (hd.closure_eq ▸ mem_univ c)
  have h1 : Tendsto f (𝓝[Cᶜ] c) (𝓝 (f c)) := hf.tendsto.mono_left nhdsWithin_le_nhds
  have h2 : f =ᶠ[𝓝[Cᶜ] c] fun _ ↦ b := by
    filter_upwards [nhdsWithin_le_nhds h, self_mem_nhdsWithin] with z hz hzC using hz hzC
  exact tendsto_nhds_unique h1 (tendsto_const_nhds.congr' h2.symm)

end QSeries.Analytic
