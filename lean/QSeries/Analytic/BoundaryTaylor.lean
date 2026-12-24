module

public import Mathlib.Analysis.Complex.Liouville
public import Mathlib.Analysis.Complex.LocallyUniformLimit
public import Mathlib.Topology.Algebra.InfiniteSum.TsumUniformlyOn
public import Mathlib.RingTheory.PowerSeries.Basic
import Mathlib.Tactic

/-!
# Derivatives of a series of holomorphic functions up to the boundary

Let `τ n` be holomorphic on an open set `W`, and let `K` be a set (not necessarily open) such that
for every `x ∈ K` the closed disc of radius `ρ n` about `x` lies in `W` and `|τ n| ≤ M n` there.
If `Σ M n/ρ nᵏ` converges for every `k`, then by Cauchy's estimate on these discs:

* `norm_iteratedDeriv_le_of_closedBall`: Cauchy's estimate `|f⁽ᵏ⁾(c)| ≤ k!·M/ρᵏ` on a closed disc
  inside an open set of holomorphy;
* `continuousOn_tsum_iteratedDeriv_of_bound`: `Σ τ n⁽ᵏ⁾` is continuous on `K`;
* `iteratedDeriv_tsum_of_bound`: on an open `V ⊆ K`, `(Σ τ n)⁽ᵏ⁾ = Σ τ n⁽ᵏ⁾`;
* `differentiableOn_tsum_of_bound`: `Σ τ n` is holomorphic on an open `V ⊆ K`;
* `tendsto_iteratedDeriv_tsum_of_bound`: hence `(Σ τ n)⁽ᵏ⁾(x) → Σ τ n⁽ᵏ⁾(x₀)` as `x → x₀ ∈ K`
  within `V`;
* `powerSeries_eq_of_boundary_limits`: if `L = O₀ + F₁·O₁ + F₂·O₂` on an open `V` with `x₀` in its
  closure, the `Oᵢ` holomorphic at `x₀` and `L⁽ᵏ⁾`, `F₁⁽ᵏ⁾`, `F₂⁽ᵏ⁾` with limits `ℓₖ`, `aₖ`, `bₖ`
  at `x₀` within `V`, then `Σ ℓₖ/k!·Xᵏ = T(O₀) + (Σ aₖ/k!·Xᵏ)·T(O₁) + (Σ bₖ/k!·Xᵏ)·T(O₂)` as formal
  power series, `T(O)` the Taylor series at `x₀` (Leibniz's rule and uniqueness of limits).

Typical use: `K` a closed half-disc on whose boundary the series `Σ τ n` diverges just outside
(`τ n` growing like `e^{c·n²·dist}`), with discs of radius `ρ n ~ 1/n²`.
-/

@[expose] public section

namespace QSeries.Analytic

open Metric Set Filter Topology

/-- Cauchy's estimate on a closed disc contained in an open set where `f` is holomorphic. -/
theorem norm_iteratedDeriv_le_of_closedBall {f : ℂ → ℂ} {W : Set ℂ}
    (hf : DifferentiableOn ℂ f W) {c : ℂ} {ρ M : ℝ} (hρ : 0 < ρ) (hsub : closedBall c ρ ⊆ W)
    (hM : ∀ y ∈ closedBall c ρ, ‖f y‖ ≤ M) (k : ℕ) :
    ‖iteratedDeriv k f c‖ ≤ k.factorial * M / ρ ^ k := by
  refine Complex.norm_iteratedDeriv_le_of_forall_mem_sphere_norm_le k hρ ?_
    (fun y hy ↦ hM y (sphere_subset_closedBall hy))
  refine DifferentiableOn.diffContOnCl ?_
  rw [closure_ball c hρ.ne']
  exact hf.mono hsub

variable {τ : ℕ → ℂ → ℂ} {W K : Set ℂ} {ρ M : ℕ → ℝ}

lemma analyticOnNhd_iteratedDeriv_of_open (hW : IsOpen W) {f : ℂ → ℂ}
    (hf : DifferentiableOn ℂ f W) (k : ℕ) : AnalyticOnNhd ℂ (iteratedDeriv k f) W := by
  rw [iteratedDeriv_eq_iterate]
  exact (hf.analyticOnNhd hW).iterated_deriv k

/-- The termwise Cauchy bound on `K`. -/
theorem norm_iteratedDeriv_term_le_of_bound (hτ : ∀ n, DifferentiableOn ℂ (τ n) W)
    (hρ : ∀ n, 0 < ρ n) (hK : ∀ n, ∀ x ∈ K, closedBall x (ρ n) ⊆ W)
    (hM : ∀ n, ∀ x ∈ K, ∀ y ∈ closedBall x (ρ n), ‖τ n y‖ ≤ M n) (k n : ℕ) {x : ℂ}
    (hx : x ∈ K) : ‖iteratedDeriv k (τ n) x‖ ≤ k.factorial * (M n / ρ n ^ k) := by
  rw [← mul_div_assoc]
  exact norm_iteratedDeriv_le_of_closedBall (hτ n) (hρ n) (hK n x hx) (hM n x hx) k

/-- `Σ τ n⁽ᵏ⁾` is continuous on `K`. -/
theorem continuousOn_tsum_iteratedDeriv_of_bound (hW : IsOpen W)
    (hτ : ∀ n, DifferentiableOn ℂ (τ n) W)
    (hρ : ∀ n, 0 < ρ n) (hK : ∀ n, ∀ x ∈ K, closedBall x (ρ n) ⊆ W)
    (hM : ∀ n, ∀ x ∈ K, ∀ y ∈ closedBall x (ρ n), ‖τ n y‖ ≤ M n) (k : ℕ)
    (hs : Summable fun n ↦ M n / ρ n ^ k) :
    ContinuousOn (fun x ↦ ∑' n, iteratedDeriv k (τ n) x) K := by
  have hKW : K ⊆ W := fun x hx ↦ hK 0 x hx (mem_closedBall_self (hρ 0).le)
  refine continuousOn_tsum (fun n ↦ ?_) (hs.mul_left (k.factorial : ℝ)) (fun n x hx ↦
    norm_iteratedDeriv_term_le_of_bound hτ hρ hK hM k n hx)
  exact ((analyticOnNhd_iteratedDeriv_of_open hW (hτ n) k).continuousOn).mono hKW

/-- `Σ τ n` is holomorphic on every open `V ⊆ K`. -/
theorem differentiableOn_tsum_of_bound (hτ : ∀ n, DifferentiableOn ℂ (τ n) W)
    (hρ : ∀ n, 0 < ρ n) (hK : ∀ n, ∀ x ∈ K, closedBall x (ρ n) ⊆ W)
    (hM : ∀ n, ∀ x ∈ K, ∀ y ∈ closedBall x (ρ n), ‖τ n y‖ ≤ M n) (hs : Summable M)
    {V : Set ℂ} (hV : IsOpen V) (hVK : V ⊆ K) :
    DifferentiableOn ℂ (fun y ↦ ∑' n, τ n y) V := by
  have hKW : K ⊆ W := fun x hx ↦ hK 0 x hx (mem_closedBall_self (hρ 0).le)
  exact Complex.differentiableOn_tsum_of_summable_norm hs (fun n ↦ (hτ n).mono (hVK.trans hKW)) hV
    (fun n y hy ↦ hM n y (hVK hy) y (mem_closedBall_self (hρ n).le))

/-- On an open `V ⊆ K` the series may be differentiated termwise, any number of times. -/
theorem iteratedDeriv_tsum_of_bound (hW : IsOpen W) (hτ : ∀ n, DifferentiableOn ℂ (τ n) W)
    (hρ : ∀ n, 0 < ρ n) (hK : ∀ n, ∀ x ∈ K, closedBall x (ρ n) ⊆ W)
    (hM : ∀ n, ∀ x ∈ K, ∀ y ∈ closedBall x (ρ n), ‖τ n y‖ ≤ M n)
    (hs : ∀ k, Summable fun n ↦ M n / ρ n ^ k) {V : Set ℂ} (hV : IsOpen V) (hVK : V ⊆ K)
    (k : ℕ) {x : ℂ} (hx : x ∈ V) :
    iteratedDeriv k (fun y ↦ ∑' n, τ n y) x = ∑' n, iteratedDeriv k (τ n) x := by
  have hKW : K ⊆ W := fun x hx ↦ hK 0 x hx (mem_closedBall_self (hρ 0).le)
  have hM0 : Summable M := by simpa using hs 0
  rw [← iteratedDerivWithin_of_isOpen hV hx]
  rw [iteratedDerivWithin_tsum k hV hx]
  · exact tsum_congr fun n ↦ iteratedDerivWithin_of_isOpen hV hx
  · intro t ht
    exact Summable.of_norm_bounded hM0 fun n ↦ hM n t (hVK ht) t (mem_closedBall_self (hρ n).le)
  · intro j _ _
    refine SummableLocallyUniformlyOn_of_locally_bounded hV fun L hL _ ↦
      ⟨fun n ↦ j.factorial * (M n / ρ n ^ j), (hs j).mul_left _, fun n y hy ↦ ?_⟩
    rw [iteratedDerivWithin_of_isOpen hV (hL hy)]
    exact norm_iteratedDeriv_term_le_of_bound hτ hρ hK hM j n (hVK (hL hy))
  · intro n j r _ hr
    have he : iteratedDeriv j (τ n) =ᶠ[𝓝 r] iteratedDerivWithin j (fun z ↦ τ n z) V := by
      filter_upwards [hV.mem_nhds hr] with y hy
      exact (iteratedDerivWithin_of_isOpen hV hy).symm
    exact ((analyticOnNhd_iteratedDeriv_of_open hW (hτ n) j) r
      (hKW (hVK hr))).differentiableAt.congr_of_eventuallyEq he.symm

/-- **Boundary values of the derivatives**: for `x₀ ∈ K` and an open `V ⊆ K`,
`(Σ τ n)⁽ᵏ⁾(x) → Σ τ n⁽ᵏ⁾(x₀)` as `x → x₀` within `V`. -/
theorem tendsto_iteratedDeriv_tsum_of_bound (hW : IsOpen W)
    (hτ : ∀ n, DifferentiableOn ℂ (τ n) W)
    (hρ : ∀ n, 0 < ρ n) (hK : ∀ n, ∀ x ∈ K, closedBall x (ρ n) ⊆ W)
    (hM : ∀ n, ∀ x ∈ K, ∀ y ∈ closedBall x (ρ n), ‖τ n y‖ ≤ M n)
    (hs : ∀ k, Summable fun n ↦ M n / ρ n ^ k) {V : Set ℂ} (hV : IsOpen V) (hVK : V ⊆ K)
    (k : ℕ) {x₀ : ℂ} (hx₀ : x₀ ∈ K) :
    Tendsto (iteratedDeriv k (fun y ↦ ∑' n, τ n y)) (𝓝[V] x₀)
      (𝓝 (∑' n, iteratedDeriv k (τ n) x₀)) := by
  have hc := (continuousOn_tsum_iteratedDeriv_of_bound hW hτ hρ hK hM k (hs k)) x₀ hx₀
  refine (hc.tendsto.mono_left (nhdsWithin_mono _ hVK)).congr' ?_
  filter_upwards [self_mem_nhdsWithin] with x hx
  exact (iteratedDeriv_tsum_of_bound hW hτ hρ hK hM hs hV hVK k hx).symm

/-! ### Comparing Taylor series through boundary limits -/

lemma contDiffAt_of_differentiableOn {f : ℂ → ℂ} {U : Set ℂ} (hU : IsOpen U)
    (hf : DifferentiableOn ℂ f U) {x : ℂ} (hx : x ∈ U) (k : ℕ) : ContDiffAt ℂ k f x :=
  ((hf.analyticOnNhd hU) x hx).contDiffAt

/-- The coefficient form of `powerSeries_eq_of_boundary_limits` (unnormalised). -/
theorem iteratedDeriv_eq_of_boundary_limits {L F₁ F₂ O₀ O₁ O₂ : ℂ → ℂ} {V U : Set ℂ} {x₀ : ℂ}
    (hV : IsOpen V) (hU : IsOpen U) (hVU : V ⊆ U) (hx₀ : x₀ ∈ U) [(𝓝[V] x₀).NeBot]
    (hid : ∀ x ∈ V, L x = O₀ x + F₁ x * O₁ x + F₂ x * O₂ x)
    (hF₁ : DifferentiableOn ℂ F₁ V) (hF₂ : DifferentiableOn ℂ F₂ V)
    (hO₀ : DifferentiableOn ℂ O₀ U) (hO₁ : DifferentiableOn ℂ O₁ U)
    (hO₂ : DifferentiableOn ℂ O₂ U) {ℓ a b : ℕ → ℂ}
    (hL : ∀ k, Tendsto (iteratedDeriv k L) (𝓝[V] x₀) (𝓝 (ℓ k)))
    (ha : ∀ k, Tendsto (iteratedDeriv k F₁) (𝓝[V] x₀) (𝓝 (a k)))
    (hb : ∀ k, Tendsto (iteratedDeriv k F₂) (𝓝[V] x₀) (𝓝 (b k))) (k : ℕ) :
    ℓ k = iteratedDeriv k O₀ x₀ +
      ∑ i ∈ Finset.range (k + 1), (k.choose i : ℂ) * a i * iteratedDeriv (k - i) O₁ x₀ +
      ∑ i ∈ Finset.range (k + 1), (k.choose i : ℂ) * b i * iteratedDeriv (k - i) O₂ x₀ := by
  have hOt : ∀ {O : ℂ → ℂ}, DifferentiableOn ℂ O U → ∀ j,
      Tendsto (iteratedDeriv j O) (𝓝[V] x₀) (𝓝 (iteratedDeriv j O x₀)) := fun hO j ↦
    ((analyticOnNhd_iteratedDeriv_of_open hU hO j) x₀ hx₀).continuousAt.tendsto.mono_left
      nhdsWithin_le_nhds
  have hR : Tendsto (fun x ↦ iteratedDeriv k O₀ x +
      ∑ i ∈ Finset.range (k + 1), (k.choose i : ℂ) * iteratedDeriv i F₁ x *
        iteratedDeriv (k - i) O₁ x +
      ∑ i ∈ Finset.range (k + 1), (k.choose i : ℂ) * iteratedDeriv i F₂ x *
        iteratedDeriv (k - i) O₂ x) (𝓝[V] x₀) (𝓝 (iteratedDeriv k O₀ x₀ +
      ∑ i ∈ Finset.range (k + 1), (k.choose i : ℂ) * a i * iteratedDeriv (k - i) O₁ x₀ +
      ∑ i ∈ Finset.range (k + 1), (k.choose i : ℂ) * b i * iteratedDeriv (k - i) O₂ x₀)) := by
    refine ((hOt hO₀ k).add (tendsto_finsetSum _ fun i _ ↦ ?_)).add
      (tendsto_finsetSum _ fun i _ ↦ ?_)
    · exact (tendsto_const_nhds.mul (ha i)).mul (hOt hO₁ _)
    · exact (tendsto_const_nhds.mul (hb i)).mul (hOt hO₂ _)
  refine tendsto_nhds_unique (hL k) (hR.congr' ?_)
  filter_upwards [self_mem_nhdsWithin] with x hx
  have hxU := hVU hx
  have he : L =ᶠ[𝓝 x] fun y ↦ O₀ y + F₁ y * O₁ y + F₂ y * O₂ y := by
    filter_upwards [hV.mem_nhds hx] with y hy using hid y hy
  have c₀ := contDiffAt_of_differentiableOn hU hO₀ hxU k
  have c₁ := contDiffAt_of_differentiableOn hU hO₁ hxU k
  have c₂ := contDiffAt_of_differentiableOn hU hO₂ hxU k
  have d₁ := contDiffAt_of_differentiableOn hV hF₁ hx k
  have d₂ := contDiffAt_of_differentiableOn hV hF₂ hx k
  rw [(he.iteratedDeriv k).eq_of_nhds, iteratedDeriv_fun_add (c₀.add (d₁.mul c₁)) (d₂.mul c₂),
    iteratedDeriv_fun_add c₀ (d₁.mul c₁), iteratedDeriv_fun_mul d₁ c₁,
    iteratedDeriv_fun_mul d₂ c₂]

lemma coeff_mk_mul_taylor (a c : ℕ → ℂ) (k : ℕ) :
    PowerSeries.coeff k (PowerSeries.mk (fun i ↦ a i / i.factorial) *
      PowerSeries.mk (fun i ↦ c i / i.factorial)) =
    (∑ i ∈ Finset.range (k + 1), (k.choose i : ℂ) * a i * c (k - i)) / k.factorial := by
  rw [PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ
    (fun i j ↦ PowerSeries.coeff i (PowerSeries.mk (fun i ↦ a i / i.factorial)) *
      PowerSeries.coeff j (PowerSeries.mk (fun i ↦ c i / i.factorial))), Finset.sum_div]
  refine Finset.sum_congr rfl fun i hi ↦ ?_
  have hik : i ≤ k := Nat.lt_succ_iff.1 (Finset.mem_range.1 hi)
  simp only [PowerSeries.coeff_mk]
  have h := Nat.choose_mul_factorial_mul_factorial hik
  have h' : (k.choose i : ℂ) * i.factorial * (k - i).factorial = k.factorial := by
    exact_mod_cast h
  have h1 : (i.factorial : ℂ) ≠ 0 := by exact_mod_cast i.factorial_ne_zero
  have h2 : ((k - i).factorial : ℂ) ≠ 0 := by exact_mod_cast (k - i).factorial_ne_zero
  have h3 : (k.choose i : ℂ) ≠ 0 := by exact_mod_cast (Nat.choose_pos hik).ne'
  rw [← h']
  field_simp

/-- **Comparison of Taylor series through boundary limits.** Let `L = O₀ + F₁·O₁ + F₂·O₂` on an
open set `V`, with `O₀, O₁, O₂` holomorphic on an open `U ⊇ V` containing `x₀`, `x₀` adherent to
`V`, and `L⁽ᵏ⁾ → ℓₖ`, `F₁⁽ᵏ⁾ → aₖ`, `F₂⁽ᵏ⁾ → bₖ` as `x → x₀` within `V`, for every `k`. Then
`Σ ℓₖ/k!·Xᵏ = T(O₀) + (Σ aₖ/k!·Xᵏ)·T(O₁) + (Σ bₖ/k!·Xᵏ)·T(O₂)`, `T(O) = Σ O⁽ᵏ⁾(x₀)/k!·Xᵏ`. -/
theorem powerSeries_eq_of_boundary_limits {L F₁ F₂ O₀ O₁ O₂ : ℂ → ℂ} {V U : Set ℂ} {x₀ : ℂ}
    (hV : IsOpen V) (hU : IsOpen U) (hVU : V ⊆ U) (hx₀ : x₀ ∈ U) [(𝓝[V] x₀).NeBot]
    (hid : ∀ x ∈ V, L x = O₀ x + F₁ x * O₁ x + F₂ x * O₂ x)
    (hF₁ : DifferentiableOn ℂ F₁ V) (hF₂ : DifferentiableOn ℂ F₂ V)
    (hO₀ : DifferentiableOn ℂ O₀ U) (hO₁ : DifferentiableOn ℂ O₁ U)
    (hO₂ : DifferentiableOn ℂ O₂ U) {ℓ a b : ℕ → ℂ}
    (hL : ∀ k, Tendsto (iteratedDeriv k L) (𝓝[V] x₀) (𝓝 (ℓ k)))
    (ha : ∀ k, Tendsto (iteratedDeriv k F₁) (𝓝[V] x₀) (𝓝 (a k)))
    (hb : ∀ k, Tendsto (iteratedDeriv k F₂) (𝓝[V] x₀) (𝓝 (b k))) :
    PowerSeries.mk (fun k ↦ ℓ k / k.factorial) =
      PowerSeries.mk (fun k ↦ iteratedDeriv k O₀ x₀ / k.factorial) +
      PowerSeries.mk (fun k ↦ a k / k.factorial) *
        PowerSeries.mk (fun k ↦ iteratedDeriv k O₁ x₀ / k.factorial) +
      PowerSeries.mk (fun k ↦ b k / k.factorial) *
        PowerSeries.mk (fun k ↦ iteratedDeriv k O₂ x₀ / k.factorial) := by
  ext k
  rw [map_add, map_add, coeff_mk_mul_taylor, coeff_mk_mul_taylor, PowerSeries.coeff_mk,
    PowerSeries.coeff_mk, iteratedDeriv_eq_of_boundary_limits hV hU hVU hx₀ hid hF₁ hF₂ hO₀ hO₁
      hO₂ hL ha hb k]
  ring

end QSeries.Analytic
