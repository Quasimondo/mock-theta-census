module

public import MockTheta.N23T87
public import Mathlib.Analysis.Meromorphic.Order
import Mathlib.Tactic

/-!
# Theorem 87 (v86) over `ℂ`: `Ĝ_d` is meromorphic, and the theorem

Notation of `MockTheta.N23Defs`, `MockTheta.N23T87`.

* `n23_SimplePoleAt f x`: `f` is meromorphic at `x` with `meromorphicOrderAt f x ≥ −1`;
* `n23_analyticAt_appellLerch`, `n23_simplePoleAt_appellLerch`: for a base `q` and `a, z ≠ 0`,
  `ζ ↦ m(aζ, q, z)` is analytic at `ζ₀ ≠ 0` with `aζ₀z ∉ q^ℤ` and has at most a simple pole at
  every `ζ₀ ≠ 0`;
* `n23_analyticAt_Ghat`, `n23_meromorphicAt_Ghat`, `n23_meromorphicOrderAt_Ghat`: the same for
  `Ĝ_d` as a function of `ζ`, off and on the set `d²s²ζ² ∈ Q^ℤ`;
* `n23_theorem87_a`, `n23_theorem87_b`, `n23_theorem87_c`, `n23_theorem87`: Theorem 87.
-/

@[expose] public section

namespace MockTheta.N23

open Finset Filter Topology QSeries.AppellLerch QSeries.Identities QSeries.Analytic

variable {s q : ℂ}

/-! ### Functions with at most a simple pole -/

/-- `f` is meromorphic at `x` with at most a simple pole. -/
def n23_SimplePoleAt (f : ℂ → ℂ) (x : ℂ) : Prop :=
  MeromorphicAt f x ∧ -1 ≤ meromorphicOrderAt f x

theorem n23_simplePoleAt_of_analyticAt {f : ℂ → ℂ} {x : ℂ} (hf : AnalyticAt ℂ f x) :
    n23_SimplePoleAt f x :=
  ⟨hf.meromorphicAt, le_trans (by decide) hf.meromorphicOrderAt_nonneg⟩

theorem n23_SimplePoleAt.add {f g : ℂ → ℂ} {x : ℂ} (hf : n23_SimplePoleAt f x)
    (hg : n23_SimplePoleAt g x) : n23_SimplePoleAt (fun z ↦ f z + g z) x :=
  ⟨hf.1.fun_add hg.1, (le_min hf.2 hg.2).trans (meromorphicOrderAt_add hf.1 hg.1)⟩

theorem n23_SimplePoleAt.analytic_mul {f g : ℂ → ℂ} {x : ℂ} (hf : n23_SimplePoleAt f x)
    (hg : AnalyticAt ℂ g x) : n23_SimplePoleAt (fun z ↦ g z * f z) x := by
  refine ⟨hg.meromorphicAt.fun_mul hf.1, ?_⟩
  rw [fun_meromorphicOrderAt_mul hg.meromorphicAt hf.1]
  have h := add_le_add hg.meromorphicOrderAt_nonneg hf.2
  rwa [zero_add] at h

theorem n23_SimplePoleAt.congr {f g : ℂ → ℂ} {x : ℂ} (hf : n23_SimplePoleAt f x)
    (h : f =ᶠ[𝓝[≠] x] g) : n23_SimplePoleAt g x :=
  ⟨hf.1.congr h, by
    rw [← meromorphicOrderAt_congr h]
    exact hf.2⟩

/-! ### `ζ ↦ m(aζ, q, z)` -/

/-- `m(x, q, z) = Ŝ(xz)/(j(xz)·j(z))` for `xz ∉ q^ℤ`, with `Ŝ = alHat q z`. -/
theorem n23_appellLerch_eq_alHat (hq0 : q ≠ 0) (hq : ‖q‖ < 1) {x z : ℂ} (hx0 : x ≠ 0)
    (hz0 : z ≠ 0) (h : jTheta q (x * z) ≠ 0) :
    appellLerch x q z = alHat q z (x * z) / jTheta q (x * z) * (jTheta q z)⁻¹ := by
  have hxz : ∀ k : ℤ, x * z ≠ q ^ k := fun k hk ↦ h (by
    rw [hk]
    exact jTheta_zpow hq0 hq k)
  rw [alHat_eq hq0 hq hx0 hz0 hxz, mul_div_cancel_right₀ _ h, appellLerch, div_eq_mul_inv]

/-- `ζ ↦ Ŝ(aζz)` is analytic at `ζ₀ ≠ 0`. -/
theorem n23_analyticAt_alHat_mul (hq0 : q ≠ 0) (hq : ‖q‖ < 1) {a z ζ₀ : ℂ} (ha : a ≠ 0)
    (hz0 : z ≠ 0) (hζ₀ : ζ₀ ≠ 0) : AnalyticAt ℂ (fun ζ ↦ alHat q z (a * ζ * z)) ζ₀ := by
  have hd : DifferentiableOn ℂ (fun ζ ↦ alHat q z (a * ζ * z)) {0}ᶜ :=
    (differentiableOn_alHat hq0 hq hz0).comp
      ((differentiable_id.const_mul a).mul_const z).differentiableOn
      fun ζ hζ ↦ mul_ne_zero (mul_ne_zero ha hζ) hz0
  exact hd.analyticAt (isOpen_compl_singleton.mem_nhds hζ₀)

/-- `ζ ↦ j(aζz; q)` is analytic at `ζ₀ ≠ 0`. -/
theorem n23_analyticAt_jTheta_mul (hq : ‖q‖ < 1) {a z ζ₀ : ℂ} (ha : a ≠ 0)
    (hz0 : z ≠ 0) (hζ₀ : ζ₀ ≠ 0) : AnalyticAt ℂ (fun ζ ↦ jTheta q (a * ζ * z)) ζ₀ := by
  have hd : DifferentiableOn ℂ (fun ζ ↦ jTheta q (a * ζ * z)) {0}ᶜ :=
    (differentiableOn_jTheta hq).comp
      ((differentiable_id.const_mul a).mul_const z).differentiableOn
      fun ζ hζ ↦ mul_ne_zero (mul_ne_zero ha hζ) hz0
  exact hd.analyticAt (isOpen_compl_singleton.mem_nhds hζ₀)

/-- `ζ ↦ j(aζz; q)` has order `0` or `1` at `ζ₀ ≠ 0`. -/
theorem n23_meromorphicOrderAt_jTheta_mul (hq0 : q ≠ 0) (hq : ‖q‖ < 1) {a z ζ₀ : ℂ}
    (ha : a ≠ 0) (hz0 : z ≠ 0) (hζ₀ : ζ₀ ≠ 0) :
    meromorphicOrderAt (fun ζ ↦ jTheta q (a * ζ * z)) ζ₀ = 0 ∨
      meromorphicOrderAt (fun ζ ↦ jTheta q (a * ζ * z)) ζ₀ = 1 := by
  have hD := n23_analyticAt_jTheta_mul hq ha hz0 hζ₀
  have hu0 : a * ζ₀ * z ≠ 0 := mul_ne_zero (mul_ne_zero ha hζ₀) hz0
  rw [hD.meromorphicOrderAt_eq]
  by_cases h0 : jTheta q (a * ζ₀ * z) = 0
  · right
    obtain ⟨k, hk⟩ := (jTheta_eq_zero_iff hq0 hq hu0).mp h0
    have hlin : HasDerivAt (fun ζ : ℂ ↦ a * ζ * z) (a * 1 * z) ζ₀ :=
      ((hasDerivAt_id ζ₀).const_mul a).mul_const z
    have hder := HasDerivAt.comp (h₂ := jTheta q) ζ₀ (differentiableAt_jTheta hq hu0).hasDerivAt
      hlin
    have h1 : deriv (fun ζ ↦ jTheta q (a * ζ * z)) ζ₀ ≠ 0 := by
      have e : deriv (fun ζ ↦ jTheta q (a * ζ * z)) ζ₀ =
          deriv (jTheta q) (a * ζ₀ * z) * (a * 1 * z) := hder.deriv
      rw [e, hk]
      exact mul_ne_zero (deriv_jTheta_zpow_ne_zero hq0 hq k)
        (mul_ne_zero (mul_ne_zero ha one_ne_zero) hz0)
    rw [hD.analyticOrderAt_eq_one_of_zero_deriv_ne_zero h0 h1]
    rfl
  · left
    rw [hD.analyticOrderAt_eq_zero.mpr h0]
    rfl

/-- `ζ ↦ m(aζ, q, z)` is analytic at `ζ₀ ≠ 0` with `aζ₀z ∉ q^ℤ`. -/
theorem n23_analyticAt_appellLerch (hq0 : q ≠ 0) (hq : ‖q‖ < 1) {a z ζ₀ : ℂ} (ha : a ≠ 0)
    (hz0 : z ≠ 0) (hζ₀ : ζ₀ ≠ 0) (h : jTheta q (a * ζ₀ * z) ≠ 0) :
    AnalyticAt ℂ (fun ζ ↦ appellLerch (a * ζ) q z) ζ₀ := by
  have hN := n23_analyticAt_alHat_mul hq0 hq ha hz0 hζ₀
  have hD := n23_analyticAt_jTheta_mul hq ha hz0 hζ₀
  have hg : AnalyticAt ℂ (fun ζ ↦ alHat q z (a * ζ * z) / jTheta q (a * ζ * z) *
      (jTheta q z)⁻¹) ζ₀ := (hN.fun_div hD h).fun_mul analyticAt_const
  refine hg.congr ?_
  filter_upwards [hD.continuousAt.eventually_ne h, isOpen_compl_singleton.mem_nhds hζ₀]
    with ζ h1 h2
  exact (n23_appellLerch_eq_alHat hq0 hq (mul_ne_zero ha h2) hz0 h1).symm

/-- `ζ ↦ m(aζ, q, z)` has at most a simple pole at every `ζ₀ ≠ 0`. -/
theorem n23_simplePoleAt_appellLerch (hq0 : q ≠ 0) (hq : ‖q‖ < 1) {a z ζ₀ : ℂ} (ha : a ≠ 0)
    (hz0 : z ≠ 0) (hζ₀ : ζ₀ ≠ 0) :
    n23_SimplePoleAt (fun ζ ↦ appellLerch (a * ζ) q z) ζ₀ := by
  have hN := n23_analyticAt_alHat_mul hq0 hq ha hz0 hζ₀
  have hD := n23_analyticAt_jTheta_mul hq ha hz0 hζ₀
  have hDo := n23_meromorphicOrderAt_jTheta_mul hq0 hq ha hz0 hζ₀
  have hne : ∀ᶠ ζ in 𝓝[≠] ζ₀, jTheta q (a * ζ * z) ≠ 0 := by
    refine (meromorphicOrderAt_ne_top_iff_eventually_ne_zero hD.meromorphicAt).mp ?_
    rcases hDo with h | h
    · rw [h]
      decide
    · rw [h]
      decide
  have hinv : n23_SimplePoleAt (fun ζ ↦ (jTheta q (a * ζ * z))⁻¹) ζ₀ := by
    refine ⟨hD.meromorphicAt.fun_inv, ?_⟩
    rw [fun_meromorphicOrderAt_inv]
    rcases hDo with h | h
    · rw [h]
      decide
    · rw [h]
  refine (hinv.analytic_mul (hN.fun_mul (analyticAt_const (v := (jTheta q z)⁻¹)))).congr ?_
  filter_upwards [hne, (isOpen_compl_singleton.eventually_mem hζ₀).filter_mono nhdsWithin_le_nhds]
    with ζ h1 h2
  rw [n23_appellLerch_eq_alHat hq0 hq (mul_ne_zero ha h2) hz0 h1]
  ring

/-! ### `Ĝ` -/

/-- `Ĝ` is analytic where `Θr(ζ)` and `Θr(−ζ)` are. -/
theorem n23_analyticAt_GhatOf (hs0 : s ≠ 0) (hs : ‖s‖ < 1) {Θr : ℂ → ℂ} {ζ₀ : ℂ}
    (h1 : AnalyticAt ℂ Θr ζ₀) (h2 : AnalyticAt ℂ (fun ζ ↦ Θr (-ζ)) ζ₀) :
    AnalyticAt ℂ (n23_GhatOf s Θr) ζ₀ := by
  have hH : AnalyticAt ℂ (n23_Hi s) ζ₀ := (n23_differentiable_Hi hs0 hs).analyticAt ζ₀
  have hHn : AnalyticAt ℂ (fun ζ ↦ n23_Hi s (-ζ)) ζ₀ :=
    ((n23_differentiable_Hi hs0 hs).comp differentiable_neg).analyticAt ζ₀
  have hT : AnalyticAt ℂ (n23_Tt s) ζ₀ := (n23_differentiable_Tt hs0 hs).analyticAt ζ₀
  have hTn : AnalyticAt ℂ (fun ζ ↦ n23_Tt s (-ζ)) ζ₀ :=
    ((n23_differentiable_Tt hs0 hs).comp differentiable_neg).analyticAt ζ₀
  exact analyticAt_const.fun_mul ((hHn.fun_mul ((analyticAt_const.fun_mul h1).fun_sub hT)).fun_add
    (hH.fun_mul ((analyticAt_const.fun_mul h2).fun_sub hTn)))

/-- `Ĝ` has at most a simple pole where `Θr(ζ)` and `Θr(−ζ)` have. -/
theorem n23_simplePoleAt_GhatOf (hs0 : s ≠ 0) (hs : ‖s‖ < 1) {Θr : ℂ → ℂ} {ζ₀ : ℂ}
    (h1 : n23_SimplePoleAt Θr ζ₀) (h2 : n23_SimplePoleAt (fun ζ ↦ Θr (-ζ)) ζ₀) :
    n23_SimplePoleAt (n23_GhatOf s Θr) ζ₀ := by
  have hH : AnalyticAt ℂ (n23_Hi s) ζ₀ := (n23_differentiable_Hi hs0 hs).analyticAt ζ₀
  have hHn : AnalyticAt ℂ (fun ζ ↦ n23_Hi s (-ζ)) ζ₀ :=
    ((n23_differentiable_Hi hs0 hs).comp differentiable_neg).analyticAt ζ₀
  have hT : AnalyticAt ℂ (n23_Tt s) ζ₀ := (n23_differentiable_Tt hs0 hs).analyticAt ζ₀
  have hTn : AnalyticAt ℂ (fun ζ ↦ n23_Tt s (-ζ)) ζ₀ :=
    ((n23_differentiable_Tt hs0 hs).comp differentiable_neg).analyticAt ζ₀
  have t1 : n23_SimplePoleAt
      (fun ζ ↦ qPochhammerInf (s ^ 4) (s ^ 4) * Θr ζ + -n23_Tt s ζ) ζ₀ :=
    (h1.analytic_mul analyticAt_const).add (n23_simplePoleAt_of_analyticAt hT.fun_neg)
  have t2 : n23_SimplePoleAt
      (fun ζ ↦ qPochhammerInf (s ^ 4) (s ^ 4) * Θr (-ζ) + -n23_Tt s (-ζ)) ζ₀ :=
    (h2.analytic_mul analyticAt_const).add (n23_simplePoleAt_of_analyticAt hTn.fun_neg)
  have g1 := t1.analytic_mul ((analyticAt_const (v := (1 / 2 : ℂ))).fun_mul hHn)
  have g2 := t2.analytic_mul ((analyticAt_const (v := (1 / 2 : ℂ))).fun_mul hH)
  refine (g1.add g2).congr (Eventually.of_forall fun ζ ↦ ?_)
  simp only [n23_GhatOf, n23_ThatOf]
  ring

/-- `Θ_d(ζ) = m(aζ, r, d)` with `a = −1/s`. -/
theorem n23_Theta_eq_mul (s d : ℂ) :
    n23_Theta s d = fun ζ ↦ appellLerch (-s⁻¹ * ζ) (s ^ 2) d := by
  funext ζ
  rw [n23_Theta]
  congr 1
  ring

/-- `Θ_d(−ζ) = m(aζ, r, d)` with `a = 1/s`. -/
theorem n23_Theta_neg_eq_mul (s d : ℂ) :
    (fun ζ ↦ n23_Theta s d (-ζ)) = fun ζ ↦ appellLerch (s⁻¹ * ζ) (s ^ 2) d := by
  funext ζ
  rw [n23_Theta]
  congr 1
  ring

/-- `Θ_d` is analytic at `ζ₀ ≠ 0` with `−ζ₀d/s ∉ r^ℤ`. -/
theorem n23_analyticAt_Theta (hs0 : s ≠ 0) (hs : ‖s‖ < 1) {d ζ₀ : ℂ} (hd0 : d ≠ 0)
    (hζ₀ : ζ₀ ≠ 0) (hp : ∀ k : ℤ, -ζ₀ / s * d ≠ (s ^ 2) ^ k) :
    AnalyticAt ℂ (n23_Theta s d) ζ₀ := by
  have hr0 : s ^ 2 ≠ 0 := pow_ne_zero 2 hs0
  rw [n23_Theta_eq_mul]
  refine n23_analyticAt_appellLerch hr0 (n23_norm_r_lt hs) (neg_ne_zero.mpr (inv_ne_zero hs0))
    hd0 hζ₀ ?_
  rw [show -s⁻¹ * ζ₀ * d = -ζ₀ / s * d by ring]
  exact jTheta_ne_zero hr0 (n23_norm_r_lt hs)
    (mul_ne_zero (div_ne_zero (neg_ne_zero.mpr hζ₀) hs0) hd0) hp

/-- `ζ ↦ Θ_d(−ζ)` is analytic at `ζ₀ ≠ 0` with `ζ₀d/s ∉ r^ℤ`. -/
theorem n23_analyticAt_Theta_neg (hs0 : s ≠ 0) (hs : ‖s‖ < 1) {d ζ₀ : ℂ} (hd0 : d ≠ 0)
    (hζ₀ : ζ₀ ≠ 0) (hp : ∀ k : ℤ, ζ₀ / s * d ≠ (s ^ 2) ^ k) :
    AnalyticAt ℂ (fun ζ ↦ n23_Theta s d (-ζ)) ζ₀ := by
  have hr0 : s ^ 2 ≠ 0 := pow_ne_zero 2 hs0
  rw [n23_Theta_neg_eq_mul]
  refine n23_analyticAt_appellLerch hr0 (n23_norm_r_lt hs) (inv_ne_zero hs0) hd0 hζ₀ ?_
  rw [show s⁻¹ * ζ₀ * d = ζ₀ / s * d by ring]
  exact jTheta_ne_zero hr0 (n23_norm_r_lt hs) (mul_ne_zero (div_ne_zero hζ₀ hs0) hd0) hp

/-- `Θ_d` has at most a simple pole at every `ζ₀ ≠ 0`. -/
theorem n23_simplePoleAt_Theta (hs0 : s ≠ 0) (hs : ‖s‖ < 1) {d ζ₀ : ℂ} (hd0 : d ≠ 0)
    (hζ₀ : ζ₀ ≠ 0) : n23_SimplePoleAt (n23_Theta s d) ζ₀ := by
  rw [n23_Theta_eq_mul]
  exact n23_simplePoleAt_appellLerch (pow_ne_zero 2 hs0) (n23_norm_r_lt hs)
    (neg_ne_zero.mpr (inv_ne_zero hs0)) hd0 hζ₀

/-- `ζ ↦ Θ_d(−ζ)` has at most a simple pole at every `ζ₀ ≠ 0`. -/
theorem n23_simplePoleAt_Theta_neg (hs0 : s ≠ 0) (hs : ‖s‖ < 1) {d ζ₀ : ℂ} (hd0 : d ≠ 0)
    (hζ₀ : ζ₀ ≠ 0) : n23_SimplePoleAt (fun ζ ↦ n23_Theta s d (-ζ)) ζ₀ := by
  rw [n23_Theta_neg_eq_mul]
  exact n23_simplePoleAt_appellLerch (pow_ne_zero 2 hs0) (n23_norm_r_lt hs) (inv_ne_zero hs0)
    hd0 hζ₀

/-- **Theorem 87 (a)** (v86), analyticity: `Ĝ_d`, as a function of `ζ`, is analytic at every
`ζ₀ ≠ 0` off the pole set `d²s²ζ² ∈ Q^ℤ` (`z = −ζ² ∈ −d^{−2}Q^{ℤ+1/2}`). -/
theorem n23_analyticAt_Ghat (hs0 : s ≠ 0) (hs : ‖s‖ < 1) {d ζ₀ : ℂ} (hd0 : d ≠ 0)
    (hζ₀ : ζ₀ ≠ 0) (hθ : jTheta (s ^ 4) (d ^ 2 * s ^ 2 * ζ₀ ^ 2) ≠ 0) :
    AnalyticAt ℂ (n23_Ghat s d) ζ₀ := by
  obtain ⟨h1, h2⟩ := (n23_pole_iff hs0 hs hd0 hζ₀).mp hθ
  exact n23_analyticAt_GhatOf hs0 hs (n23_analyticAt_Theta hs0 hs hd0 hζ₀ h1)
    (n23_analyticAt_Theta_neg hs0 hs hd0 hζ₀ h2)

/-- `Ĝ_d` has at most a simple pole at every `ζ₀ ≠ 0`. -/
theorem n23_simplePoleAt_Ghat (hs0 : s ≠ 0) (hs : ‖s‖ < 1) {d ζ₀ : ℂ} (hd0 : d ≠ 0)
    (hζ₀ : ζ₀ ≠ 0) : n23_SimplePoleAt (n23_Ghat s d) ζ₀ :=
  n23_simplePoleAt_GhatOf hs0 hs (n23_simplePoleAt_Theta hs0 hs hd0 hζ₀)
    (n23_simplePoleAt_Theta_neg hs0 hs hd0 hζ₀)

/-- **Theorem 87 (a)** (v86), meromorphy: `Ĝ_d`, as a function of `ζ`, is meromorphic at
every `ζ₀ ≠ 0`. -/
theorem n23_meromorphicAt_Ghat (hs0 : s ≠ 0) (hs : ‖s‖ < 1) {d ζ₀ : ℂ} (hd0 : d ≠ 0)
    (hζ₀ : ζ₀ ≠ 0) : MeromorphicAt (n23_Ghat s d) ζ₀ :=
  (n23_simplePoleAt_Ghat hs0 hs hd0 hζ₀).1

/-- The poles of `Ĝ_d` at `ζ₀ ≠ 0` are at most simple. -/
theorem n23_meromorphicOrderAt_Ghat (hs0 : s ≠ 0) (hs : ‖s‖ < 1) {d ζ₀ : ℂ} (hd0 : d ≠ 0)
    (hζ₀ : ζ₀ ≠ 0) : -1 ≤ meromorphicOrderAt (n23_Ghat s d) ζ₀ :=
  (n23_simplePoleAt_Ghat hs0 hs hd0 hζ₀).2

/-! ### Theorem 87 -/

/-- **Theorem 87 (a)** (v86) over `ℂ`: for a direction `d ∉ B^ℤ`, `B = Q^{1/2}`,
`Θ_d(ζ) − ζQ^{−3/4}·Θ_d(ζQ^{−1/2}) = 1`; so `Ĝ_d` is a meromorphic solution of the equation of
`𝒢` at `1/q`, `Ĝ(z) = 1 + (z/Q)·Ĝ(z/Q) − (z/Q²)·Ĝ(z/Q²)`, with poles at most on
`z ∈ −d^{−2}Q^{ℤ+1/2}`.

Scope: `Q = s⁴`, `B = r = s²`, `0 < |s| < 1`, `d ≠ 0`, `d ∉ r^ℤ`. The five clauses:
(1) the relation of `Θ_d = n23_Theta s d` at every `ζ ≠ 0` that is not a pole of `Θ_d`
(`−ζd/s ∉ r^ℤ`; the text does not write this condition); (2) `Ĝ_d = n23_Ghat s d` is a
function of `ζ` and is even, so it is a function of `z = −ζ²`; `Ĝ(z/Q)`, `Ĝ(z/Q²)` are its
values at `ζ/s²`, `ζ/s⁴`; (3) the equation at every `ζ ≠ 0` with `j(d²s²ζ²; Q) ≠ 0`, which
says `z ∉ −d^{−2}Q^{ℤ+1/2}` (`n23_pole_iff`); (4) `Ĝ_d` is analytic at these `ζ`; (5) at every
`ζ ≠ 0` it is meromorphic, with at most a simple pole (the order is not in the text).
"For all `z`" is `z ≠ 0` here: `z = 0` is a limit of the pole set, and at the points of the
pole set the equation is not asserted (the values of `n23_Ghat` there are junk values).

[formalises: v86 Theorem 87 (a)] -/
theorem n23_theorem87_a (hs0 : s ≠ 0) (hs : ‖s‖ < 1) {d : ℂ} (hd0 : d ≠ 0)
    (hd : ∀ k : ℤ, d ≠ (s ^ 2) ^ k) :
    (∀ ζ : ℂ, ζ ≠ 0 → (∀ k : ℤ, -ζ / s * d ≠ (s ^ 2) ^ k) →
      n23_Theta s d ζ - ζ / s ^ 3 * n23_Theta s d (ζ / s ^ 2) = 1) ∧
    (∀ ζ : ℂ, n23_Ghat s d (-ζ) = n23_Ghat s d ζ) ∧
    (∀ ζ : ℂ, ζ ≠ 0 → jTheta (s ^ 4) (d ^ 2 * s ^ 2 * ζ ^ 2) ≠ 0 →
      n23_Ghat s d ζ = 1 + -ζ ^ 2 / s ^ 4 * n23_Ghat s d (ζ / s ^ 2) -
        -ζ ^ 2 / (s ^ 4) ^ 2 * n23_Ghat s d (ζ / s ^ 4)) ∧
    (∀ ζ : ℂ, ζ ≠ 0 → jTheta (s ^ 4) (d ^ 2 * s ^ 2 * ζ ^ 2) ≠ 0 →
      AnalyticAt ℂ (n23_Ghat s d) ζ) ∧
    ∀ ζ : ℂ, ζ ≠ 0 →
      MeromorphicAt (n23_Ghat s d) ζ ∧ -1 ≤ meromorphicOrderAt (n23_Ghat s d) ζ :=
  ⟨fun _ hζ hp ↦ n23_Theta_rel hs0 hs hd0 hd hζ hp, fun ζ ↦ n23_Ghat_neg s d ζ,
    fun ζ hζ hθ ↦ by linear_combination n23_L_Ghat hs0 hs hd0 hd hζ hθ,
    fun _ hζ hθ ↦ n23_analyticAt_Ghat hs0 hs hd0 hζ hθ,
    fun _ hζ ↦ n23_simplePoleAt_Ghat hs0 hs hd0 hζ⟩

/-- **Theorem 87 (b)** (v86) over `ℂ`: for a direction `d ∉ B^ℤ`,
`Θ_d(ζ) + ζ⁻¹Q^{1/4} + ζ⁻²·Θ_{1/d}(1/ζ) = 0`; so the mean over `d` and `1/d` satisfies "the
bilateral theta series is `0`" for every `ζ`, and at `ζ = ±1` it has the values `∓½Q^{1/4}`.

Scope: `Q = s⁴`, `Q^{1/4} = s`, `B = r = s²`, `0 < |s| < 1`, `d ≠ 0`, `d ∉ r^ℤ`. The four
clauses: (1) the relation at every `ζ ≠ 0` that is not a pole of `Θ_d` (`−ζd/s ∉ r^ℤ`);
(2) with `M = ½(Θ_d + Θ_{1/d})`: `M(ζ) + ζ⁻¹Q^{1/4} + ζ⁻²·M(1/ζ) = 0` at every `ζ ≠ 0` that is
not a pole of `Θ_d` or of `Θ_{1/d}` (this is the bilateral series
`Θ(ζ) + ζ⁻¹Q^{1/4} + ζ⁻²Θ(1/ζ)` of v85 with both halves summed by `M`); (3) `M(1) = −½Q^{1/4}`
for `−d/s ∉ r^ℤ`; (4) `M(−1) = +½Q^{1/4}` for `d/s ∉ r^ℤ`. The conditions off the poles are
not written in the text ("whatever `d` is" excludes `d ∈ ∓Q^{1/4}B^ℤ` at `ζ = ±1`).

[formalises: v86 Theorem 87 (b)] -/
theorem n23_theorem87_b (hs0 : s ≠ 0) (hs : ‖s‖ < 1) {d : ℂ} (hd0 : d ≠ 0)
    (hd : ∀ k : ℤ, d ≠ (s ^ 2) ^ k) :
    (∀ ζ : ℂ, ζ ≠ 0 → (∀ k : ℤ, -ζ / s * d ≠ (s ^ 2) ^ k) →
      n23_Theta s d ζ + s / ζ + (ζ ^ 2)⁻¹ * n23_Theta s d⁻¹ ζ⁻¹ = 0) ∧
    (∀ ζ : ℂ, ζ ≠ 0 → (∀ k : ℤ, -ζ / s * d ≠ (s ^ 2) ^ k) →
      (∀ k : ℤ, -ζ / s * d⁻¹ ≠ (s ^ 2) ^ k) →
      (n23_Theta s d ζ + n23_Theta s d⁻¹ ζ) / 2 + s / ζ +
        (ζ ^ 2)⁻¹ * ((n23_Theta s d ζ⁻¹ + n23_Theta s d⁻¹ ζ⁻¹) / 2) = 0) ∧
    ((∀ k : ℤ, -d / s ≠ (s ^ 2) ^ k) →
      (n23_Theta s d 1 + n23_Theta s d⁻¹ 1) / 2 = -s / 2) ∧
    ((∀ k : ℤ, d / s ≠ (s ^ 2) ^ k) →
      (n23_Theta s d (-1) + n23_Theta s d⁻¹ (-1)) / 2 = s / 2) :=
  ⟨fun _ hζ hp ↦ n23_Theta_inv hs0 hs hd0 hd hζ hp,
    fun _ hζ hp hp' ↦ n23_Theta_mean hs0 hs hd0 hd hζ hp hp',
    fun hp ↦ n23_Theta_mean_one hs0 hs hd0 hd hp,
    fun hp ↦ n23_Theta_mean_neg_one hs0 hs hd0 hd hp⟩

/-- **Theorem 87 (c)** (v86) over `ℂ`: for a direction `d ∉ B^ℤ`,
`𝒯̂_d(ζ) = Σ_{j≥0} [(−ζ)ʲQ^{j²/4}/(Q; Q)_j]·m(−ζQ^{−(2j+1)/4}, Q^{1/2}, d)`.

Scope: `Q = s⁴`, `B = r = s²`, `0 < |s| < 1`, `d ≠ 0`, `d ∉ r^ℤ`, so `Q^{j²/4} = s^{j²}` and
`Q^{−(2j+1)/4} = s^{−(2j+1)}`; `m = appellLerch`, `𝒯̂_d = n23_That s d`. The series converges
to `𝒯̂_d(ζ)` (`HasSum`) at every `ζ ≠ 0` that is not a pole of `Θ_d` (`−ζd/s ∉ r^ℤ`; then no
term has a pole).

[formalises: v86 Theorem 87 (c)] -/
theorem n23_theorem87_c (hs0 : s ≠ 0) (hs : ‖s‖ < 1) {d ζ : ℂ} (hd0 : d ≠ 0)
    (hd : ∀ k : ℤ, d ≠ (s ^ 2) ^ k) (hζ : ζ ≠ 0) (hp : ∀ k : ℤ, -ζ / s * d ≠ (s ^ 2) ^ k) :
    HasSum (fun j : ℕ ↦ (-ζ) ^ j * s ^ (j ^ 2) / qPochhammer (s ^ 4) (s ^ 4) j *
        appellLerch (-ζ / s ^ (2 * j + 1)) (s ^ 2) d) (n23_That s d ζ) :=
  n23_hasSum_That hs0 hs hd0 hd hζ hp

/-- **Theorem 87** (v86) over `ℂ`, all three parts: (a) `n23_theorem87_a`,
(b) `n23_theorem87_b`, (c) `n23_theorem87_c`.

Scope: as in the parts. `Q = s⁴`, `B = r = s²`, `0 < |s| < 1`; the direction is `d ≠ 0`,
`d ∉ r^ℤ`; `Θ_d = n23_Theta s d`, `𝒯̂_d = n23_That s d`, `Ĝ_d = n23_Ghat s d` are functions of
`ζ` (`z = −ζ²`). The identities are stated at the `ζ ≠ 0` that are not poles (`−ζd/s ∉ r^ℤ`
for `Θ_d`; `j(d²s²ζ²; Q) ≠ 0`, that is `z ∉ −d^{−2}Q^{ℤ+1/2}`, for `Ĝ_d`), "meromorphic for
all `z`" is at every `ζ ≠ 0`, and the three properties (m1)–(m3) of `m` that the text quotes
as classical are proved (`appellLerch_q_mul`, `appellLerch_inv`; (m3) is not needed).

[formalises: v86 Theorem 87] -/
theorem n23_theorem87 (hs0 : s ≠ 0) (hs : ‖s‖ < 1) {d : ℂ} (hd0 : d ≠ 0)
    (hd : ∀ k : ℤ, d ≠ (s ^ 2) ^ k) :
    ((∀ ζ : ℂ, ζ ≠ 0 → (∀ k : ℤ, -ζ / s * d ≠ (s ^ 2) ^ k) →
        n23_Theta s d ζ - ζ / s ^ 3 * n23_Theta s d (ζ / s ^ 2) = 1) ∧
      (∀ ζ : ℂ, n23_Ghat s d (-ζ) = n23_Ghat s d ζ) ∧
      (∀ ζ : ℂ, ζ ≠ 0 → jTheta (s ^ 4) (d ^ 2 * s ^ 2 * ζ ^ 2) ≠ 0 →
        n23_Ghat s d ζ = 1 + -ζ ^ 2 / s ^ 4 * n23_Ghat s d (ζ / s ^ 2) -
          -ζ ^ 2 / (s ^ 4) ^ 2 * n23_Ghat s d (ζ / s ^ 4)) ∧
      (∀ ζ : ℂ, ζ ≠ 0 → jTheta (s ^ 4) (d ^ 2 * s ^ 2 * ζ ^ 2) ≠ 0 →
        AnalyticAt ℂ (n23_Ghat s d) ζ) ∧
      ∀ ζ : ℂ, ζ ≠ 0 →
        MeromorphicAt (n23_Ghat s d) ζ ∧ -1 ≤ meromorphicOrderAt (n23_Ghat s d) ζ) ∧
    ((∀ ζ : ℂ, ζ ≠ 0 → (∀ k : ℤ, -ζ / s * d ≠ (s ^ 2) ^ k) →
        n23_Theta s d ζ + s / ζ + (ζ ^ 2)⁻¹ * n23_Theta s d⁻¹ ζ⁻¹ = 0) ∧
      (∀ ζ : ℂ, ζ ≠ 0 → (∀ k : ℤ, -ζ / s * d ≠ (s ^ 2) ^ k) →
        (∀ k : ℤ, -ζ / s * d⁻¹ ≠ (s ^ 2) ^ k) →
        (n23_Theta s d ζ + n23_Theta s d⁻¹ ζ) / 2 + s / ζ +
          (ζ ^ 2)⁻¹ * ((n23_Theta s d ζ⁻¹ + n23_Theta s d⁻¹ ζ⁻¹) / 2) = 0) ∧
      ((∀ k : ℤ, -d / s ≠ (s ^ 2) ^ k) →
        (n23_Theta s d 1 + n23_Theta s d⁻¹ 1) / 2 = -s / 2) ∧
      ((∀ k : ℤ, d / s ≠ (s ^ 2) ^ k) →
        (n23_Theta s d (-1) + n23_Theta s d⁻¹ (-1)) / 2 = s / 2)) ∧
    ∀ ζ : ℂ, ζ ≠ 0 → (∀ k : ℤ, -ζ / s * d ≠ (s ^ 2) ^ k) →
      HasSum (fun j : ℕ ↦ (-ζ) ^ j * s ^ (j ^ 2) / qPochhammer (s ^ 4) (s ^ 4) j *
        appellLerch (-ζ / s ^ (2 * j + 1)) (s ^ 2) d) (n23_That s d ζ) :=
  ⟨n23_theorem87_a hs0 hs hd0 hd, n23_theorem87_b hs0 hs hd0 hd,
    fun _ hζ hp ↦ n23_theorem87_c hs0 hs hd0 hd hζ hp⟩

end MockTheta.N23
