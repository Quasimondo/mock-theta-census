module

public import MockTheta.K158T152b
import Mathlib.Tactic
import RogersRamanujan.Topology.Algebra.Nonarchimedean.Strong
import RogersRamanujan.NumberTheory.QTheory.StrongNonarchimedean
import Mathlib.RingTheory.MvPowerSeries.LinearTopology
import Mathlib.RingTheory.PowerSeries.PiTopology

/-!
# v156: coefficients of series in `K[z, z⁻¹][[s]]`

`km_co F d = CT[F·z^{−d}]`, the coefficient of `z^d`; it tends to `0` (local finiteness). The
forward telescoping sum for a quotient by `1 − q·z^e`.
-/

@[expose] public section

open PowerSeries Finset Filter Topology
open scoped QTheory PowerSeries.DiscreteTopology

namespace MockTheta.KM

open MockTheta.ZS MockTheta.RS

variable {K : Type*} [Field K]

/-- The coefficient of `z^d` in `F`. -/
noncomputable def km_co (F : ZR K) (d : ℤ) : K⟦X⟧ := CT (F * z (-d))

lemma km_coeff_co (F : ZR K) (d : ℤ) (n : ℕ) : coeff n (km_co F d) = (coeff n F).coeff d :=
  coeff_CT_mul_z F d n

lemma km_co_add (F G : ZR K) (d : ℤ) : km_co (F + G) d = km_co F d + km_co G d := by
  rw [km_co, km_co, km_co, add_mul, map_add]

lemma km_co_sub (F G : ZR K) (d : ℤ) : km_co (F - G) d = km_co F d - km_co G d := by
  rw [km_co, km_co, km_co, sub_mul, map_sub]

lemma km_co_ι_mul (c : K⟦X⟧) (F : ZR K) (d : ℤ) : km_co (ι c * F) d = c * km_co F d := by
  rw [km_co, km_co, mul_assoc, CT_ι_mul]

lemma km_co_z_mul (e : ℤ) (F : ZR K) (d : ℤ) : km_co (z e * F) d = km_co F (d - e) := by
  rw [km_co, km_co, mul_comm (z e), mul_assoc, ← z_add]; congr 3; ring

lemma km_co_ext {F G : ZR K} (h : ∀ d, km_co F d = km_co G d) : F = G := ext_CT h

/-- Local finiteness: `km_co F d → 0` as `|d| → ∞`. -/
lemma km_co_tendsto (F : ZR K) : Tendsto (km_co F) cofinite (𝓝 0) := by
  rw [PowerSeries.DiscreteTopology.tendsto_iff_coeff_eventually_const]
  intro n
  have hfin : {d : ℤ | (coeff n F).coeff d ≠ 0}.Finite :=
    (coeff n F).coeff.support.finite_toSet.subset fun d hd ↦ by simpa using hd
  refine hfin.eventually_cofinite_notMem.mono fun d hd ↦ ?_
  rw [km_coeff_co, map_zero]
  simpa using hd

lemma km_tendsto_mul_left {α : Type*} {l : Filter α} {f : α → K⟦X⟧} (c : α → K⟦X⟧)
    (h : Tendsto f l (𝓝 0)) : Tendsto (fun a ↦ c a * f a) l (𝓝 0) := by
  rw [PowerSeries.DiscreteTopology.tendsto_iff_coeff_eventually_const] at h ⊢
  intro n
  filter_upwards [(eventually_all_finset (range (n + 1))).2 fun m _ ↦ h m] with a ha
  rw [coeff_mul, map_zero]
  refine sum_eq_zero fun p hp ↦ ?_
  have := HasAntidiagonal.mem_antidiagonal.1 hp
  rw [ha p.2 (mem_range.2 (by omega)), map_zero, mul_zero]

/-- Forward telescoping: if `B_d − q·B_{d−e} = A_d` for all `d` and `q^M·B_{d−eM} → 0`, then
`B_d = Σ_{n≥0} qⁿ·A_{d−en}`. -/
lemma km_fwd {A B : ℤ → K⟦X⟧} (q : K⟦X⟧) (e : ℤ) (h : ∀ d, B d - q * B (d - e) = A d) (d : ℤ)
    (hlim : Tendsto (fun M : ℕ ↦ q ^ M * B (d - e * M)) atTop (𝓝 0))
    (hs : Summable (fun n : ℕ ↦ q ^ n * A (d - e * n))) :
    HasSum (fun n : ℕ ↦ q ^ n * A (d - e * n)) (B d) := by
  have hp : ∀ M : ℕ, ∑ n ∈ range M, q ^ n * A (d - e * n) = B d - q ^ M * B (d - e * M) := by
    intro M
    induction M with
    | zero => simp
    | succ M ih =>
      rw [sum_range_succ, ih, ← h (d - e * M)]
      push_cast
      rw [show d - e * M - e = d - e * (M + 1) by ring]
      ring
  have h1 := hs.hasSum.tendsto_sum_nat
  simp_rw [hp] at h1
  have h2 : Tendsto (fun M : ℕ ↦ B d - q ^ M * B (d - e * M)) atTop (𝓝 (B d)) := by
    simpa using hlim.const_sub (B d)
  rw [← tendsto_nhds_unique h1 h2]
  exact hs.hasSum

end MockTheta.KM
