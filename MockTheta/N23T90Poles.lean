module

public import MockTheta.N23Hol
public import Mathlib.Analysis.Complex.RemovableSingularity
import Mathlib.Tactic

/-!
# Theorem 90 (c), (d) (v89): the poles of `𝒢̃_μ` and `𝒰_μ`

Notation of `MockTheta.N20T90`, `MockTheta.N23Hol`. The lattice is `−B^ℤ` (the zeros of
`θ₁(z) = j(−z)`), the spiral of the direction `μ` is `S_μ = −μ⁻¹B^ℤ` (the zeros of `θ₁(μz)`).
The functions `𝒢̃_μ`, `𝒰_μ` (`n20_Gt`, `n20_U`) are defined with `deriv` and with
`λ(t) = t·j′(t)/j(t)`, so their values at the poles (and, for `𝒢̃_μ`, on the spiral) are junk;
the statements on the poles are formulated for the germs on punctured neighbourhoods.

* `n23_theta_mul_simple_zero`, `n23_lam_neg_mul_simple_pole`: at a zero `z₀` of `θ₁(cz)`,
  `θ₁(cz) = (z − z₀)·D(z)` with `D(z₀) ≠ 0` and `λ(−cz) = ℓ(z)/(z − z₀)` with `ℓ(z₀) = z₀`;
* `n23_analyticAt_Gt`: `𝒢̃_μ` is analytic off the spiral and off the lattice;
* `n23_Gt_removable`: off the lattice `𝒢̃_μ` agrees near `z₀` with an analytic function (no
  poles on `S_μ`);
* `n23_Gt_simple_pole`: at a point `z₀` of the lattice `𝒢̃_μ = g/(z − z₀)` with `g` analytic,
  `g(z₀) = −z₀·R_μ(z₀)`;
* `n23_U_simple_pole`: at a point `z₀` of the spiral `𝒰_μ = g/(z − z₀)` with `g` analytic;
* `n23_theorem90_c_poles`, `n23_theorem90_d_poles`: the statements of Theorem 90 (c), (d) on
  the poles.
-/

@[expose] public section

namespace MockTheta.N23

open Filter Topology QSeries.AppellLerch QSeries.Identities QSeries.Analytic MockTheta.N20
  MockTheta.V89

variable {B μ : ℂ}

/-! ### General lemmas -/

/-- The difference quotient of a function analytic at `c` is analytic at `c`. -/
theorem n23_analyticAt_dslope {f : ℂ → ℂ} {c : ℂ} (hf : AnalyticAt ℂ f c) :
    AnalyticAt ℂ (dslope f c) c := by
  obtain ⟨s, hs, hfs⟩ := hf.exists_mem_nhds_analyticOnNhd
  exact ((Complex.differentiableOn_dslope hs).mpr hfs.differentiableOn).analyticAt hs

/-- `f(z) = f(c) + (z − c)·dslope f c z`. -/
theorem n23_eq_add_mul_dslope (f : ℂ → ℂ) (c z : ℂ) :
    f z = f c + (z - c) * dslope f c z := by
  have h := sub_smul_dslope f c z
  rw [smul_eq_mul] at h
  linear_combination -h

/-- A function that agrees near `z₀` (off `z₀`) with an analytic function is meromorphic at
`z₀` of order at least `0`. -/
theorem n23_meromorphicAt_of_removable {f g : ℂ → ℂ} {z₀ : ℂ} (hg : AnalyticAt ℂ g z₀)
    (h : f =ᶠ[𝓝[≠] z₀] g) : MeromorphicAt f z₀ ∧ 0 ≤ meromorphicOrderAt f z₀ :=
  ⟨hg.meromorphicAt.congr h.symm, by
    rw [meromorphicOrderAt_congr h]; exact hg.meromorphicOrderAt_nonneg⟩

/-- A function that is `g(z)/(z − z₀)` near `z₀`, `g` analytic, is meromorphic at `z₀` of
order at least `−1`. -/
theorem n23_meromorphicAt_of_simple {f g : ℂ → ℂ} {z₀ : ℂ} (hg : AnalyticAt ℂ g z₀)
    (h : ∀ᶠ z in 𝓝[≠] z₀, f z = g z / (z - z₀)) :
    MeromorphicAt f z₀ ∧ ((-1 : ℤ) : WithTop ℤ) ≤ meromorphicOrderAt f z₀ := by
  have hs : AnalyticAt ℂ (fun z : ℂ ↦ z - z₀) z₀ := analyticAt_id.fun_sub analyticAt_const
  refine neg_le_meromorphicOrderAt_of_eq_div (n := 1) hg hs ?_ h
  rw [meromorphicOrderAt_id_sub_const]
  rfl

/-- A function that is `g(z)/(z − z₀)` near `z₀`, `g` analytic with `g(z₀) ≠ 0`, has order
`−1` at `z₀`. -/
theorem n23_meromorphicOrderAt_of_simple {f g : ℂ → ℂ} {z₀ : ℂ} (hg : AnalyticAt ℂ g z₀)
    (hg0 : g z₀ ≠ 0) (h : ∀ᶠ z in 𝓝[≠] z₀, f z = g z / (z - z₀)) :
    meromorphicOrderAt f z₀ = ((-1 : ℤ) : WithTop ℤ) := by
  have hs : AnalyticAt ℂ (fun z : ℂ ↦ z - z₀) z₀ := analyticAt_id.fun_sub analyticAt_const
  have h' : f =ᶠ[𝓝[≠] z₀] g / fun z : ℂ ↦ z - z₀ := h
  rw [meromorphicOrderAt_congr h', meromorphicOrderAt_div hg.meromorphicAt hs.meromorphicAt,
    meromorphicOrderAt_eq_zero_of_ne hg hg0, meromorphicOrderAt_id_sub_const]
  rfl

/-! ### The simple zeros of `θ₁(cz)` and the simple poles of `λ(−cz)` -/

/-- At a zero `z₀ ≠ 0` of `θ₁(cz)`: `θ₁(cz) = (z − z₀)·D(z)` with `D` analytic at `z₀`,
`D(z₀) = −c·j′(−cz₀) ≠ 0`. -/
theorem n23_theta_mul_simple_zero (hB0 : B ≠ 0) (hB : ‖B‖ < 1) {c z₀ : ℂ} (hc : c ≠ 0)
    (hz₀ : z₀ ≠ 0) (h : n20_theta B (c * z₀) = 0) :
    ∃ D : ℂ → ℂ, AnalyticAt ℂ D z₀ ∧ D z₀ = -(c * deriv (jTheta B) (-(c * z₀))) ∧
      deriv (jTheta B) (-(c * z₀)) ≠ 0 ∧ ∀ z, n20_theta B (c * z) = (z - z₀) * D z := by
  have h0 : -(c * z₀) ≠ 0 := neg_ne_zero.mpr (mul_ne_zero hc hz₀)
  have hj : deriv (jTheta B) (-(c * z₀)) ≠ 0 := by
    obtain ⟨k, hk⟩ := (jTheta_eq_zero_iff hB0 hB h0).mp h
    rw [hk]
    exact deriv_jTheta_zpow_ne_zero hB0 hB k
  have hd : HasDerivAt (fun w ↦ n20_theta B (c * w))
      (deriv (jTheta B) (-(c * z₀)) * -(c * 1)) z₀ :=
    HasDerivAt.comp (h := fun w : ℂ ↦ -(c * w)) z₀
      (differentiableAt_jTheta hB h0).hasDerivAt ((hasDerivAt_id' z₀).const_mul c).fun_neg
  refine ⟨dslope (fun w ↦ n20_theta B (c * w)) z₀,
    n23_analyticAt_dslope (n23_analyticAt_theta_mul hB hc hz₀), ?_, hj, fun z ↦ ?_⟩
  · rw [dslope_same, hd.deriv]
    ring
  · have e := n23_eq_add_mul_dslope (fun w ↦ n20_theta B (c * w)) z₀ z
    simp only [h, zero_add] at e
    exact e

/-- At a zero `z₀ ≠ 0` of `θ₁(cz)`: `λ(−cz) = ℓ(z)/(z − z₀)` with `ℓ` analytic at `z₀`,
`ℓ(z₀) = z₀` (a simple pole with residue `z₀`). -/
theorem n23_lam_neg_mul_simple_pole (hB0 : B ≠ 0) (hB : ‖B‖ < 1) {c z₀ : ℂ} (hc : c ≠ 0)
    (hz₀ : z₀ ≠ 0) (h : n20_theta B (c * z₀) = 0) :
    ∃ ℓ : ℂ → ℂ, AnalyticAt ℂ ℓ z₀ ∧ ℓ z₀ = z₀ ∧
      ∀ z, n20_lam B (-(c * z)) = ℓ z / (z - z₀) := by
  obtain ⟨D, hD, hD0, hj, hDeq⟩ := n23_theta_mul_simple_zero hB0 hB hc hz₀ h
  have h0 : -(c * z₀) ≠ 0 := neg_ne_zero.mpr (mul_ne_zero hc hz₀)
  have hDne : D z₀ ≠ 0 := by
    rw [hD0]; exact neg_ne_zero.mpr (mul_ne_zero hc hj)
  have hlin : AnalyticAt ℂ (fun w : ℂ ↦ -(c * w)) z₀ := (analyticAt_const.mul analyticAt_id).neg
  have hj' : AnalyticAt ℂ (fun w ↦ deriv (jTheta B) (-(c * w))) z₀ :=
    AnalyticAt.comp (g := deriv (jTheta B)) (f := fun w : ℂ ↦ -(c * w))
      (analyticAt_jTheta hB h0).deriv hlin
  refine ⟨fun z ↦ -(c * z) * deriv (jTheta B) (-(c * z)) / D z,
    (hlin.fun_mul hj').fun_div hD hDne, ?_, fun z ↦ ?_⟩
  · simp only [hD0]
    field_simp
  · have e : jTheta B (-(c * z)) = (z - z₀) * D z := hDeq z
    rw [n20_lam, e]
    generalize z - z₀ = w
    ring

/-! ### `𝒢̃_μ` off the lattice -/

/-- `z ↦ ρ(1/z)` is analytic at every `z ≠ 0`. -/
theorem n23_analyticAt_rho_inv (hB0 : B ≠ 0) (hB : ‖B‖ < 1) {z : ℂ} (hz : z ≠ 0) :
    AnalyticAt ℂ (fun w ↦ n20_rho B (1 / w)) z :=
  AnalyticAt.comp (g := n20_rho B) (f := fun w : ℂ ↦ 1 / w) (n23_analyticAt_rho hB0 hB _)
    (analyticAt_const.fun_div analyticAt_id hz)

/-- The flat solution `n` is analytic at every `z ≠ 0` off the lattice. -/
theorem n23_analyticAt_flat (hB0 : B ≠ 0) (hB : ‖B‖ < 1) {z : ℂ} (hz : z ≠ 0)
    (hz1 : n20_theta B z ≠ 0) : AnalyticAt ℂ (n20_flat B) z :=
  (n23_analyticAt_rho_inv hB0 hB hz).fun_div
    (AnalyticAt.comp (g := jTheta B) (f := fun w : ℂ ↦ -w)
      (analyticAt_jTheta hB (neg_ne_zero.mpr hz)) analyticAt_id.neg) hz1

/-- `z ↦ ∂_μR_μ(z)` is analytic at every `z ≠ 0` off the spiral. -/
theorem n23_analyticAt_dR_dir (hB0 : B ≠ 0) (hB : ‖B‖ < 1) (hμ0 : μ ≠ 0)
    (hμ : ∀ k : ℤ, μ ≠ B ^ k) {z : ℂ} (hz : z ≠ 0) (hθ : n20_theta B (μ * z) ≠ 0) :
    AnalyticAt ℂ (fun w ↦ deriv (fun m ↦ n20_R B m w) μ) z := by
  have h1 : AnalyticAt ℂ (fun w ↦ jTheta B (-(μ * μ * w))) z :=
    n23_analyticAt_theta_mul hB (mul_ne_zero hμ0 hμ0) hz
  have h2 : AnalyticAt ℂ (fun w ↦ jTheta B (-(μ * w))) z := n23_analyticAt_theta_mul hB hμ0 hz
  have hθ' : jTheta B (-(μ * z)) ≠ 0 := hθ
  have hj3 := jTheta_ne_zero hB0 hB hμ0 hμ
  have h : AnalyticAt ℂ (fun w ↦ -(qPochhammerInf B B ^ 5 * jTheta B (-(μ * μ * w)) *
      n20_rho B (1 / w) / (jTheta B (-(μ * w)) ^ 2 * jTheta B μ ^ 2))) z :=
    (((analyticAt_const.fun_mul h1).fun_mul (n23_analyticAt_rho_inv hB0 hB hz)).fun_div
      ((h2.fun_pow 2).fun_mul analyticAt_const)
      (mul_ne_zero (pow_ne_zero 2 hθ') (pow_ne_zero 2 hj3))).fun_neg
  refine h.congr ?_
  filter_upwards [eventually_ne_nhds hz, h2.continuousAt.eventually_ne hθ'] with w hw hwθ
  exact (n20c_hasDerivAt_R_dir hB0 hB hμ0 hμ hw hwθ).deriv.symm

/-- The part `K₁ − (z∂_z − μ∂_μ)R_μ` of `𝒢̃_μ` is analytic at every `z ≠ 0` off the spiral. -/
theorem n23_analyticAt_GtReg (hB0 : B ≠ 0) (hB : ‖B‖ < 1) (hμ0 : μ ≠ 0)
    (hμ : ∀ k : ℤ, μ ≠ B ^ k) {z : ℂ} (hz : z ≠ 0) (hθ : n20_theta B (μ * z) ≠ 0) :
    AnalyticAt ℂ (fun w ↦ n20_K1 B μ w -
      (w * deriv (n20_R B μ) w - μ * deriv (fun m ↦ n20_R B m w) μ)) z :=
  (n23_analyticAt_K1 hB0 hB hμ0 hμ hz hθ).fun_sub
    ((analyticAt_id.fun_mul (n23_analyticAt_deriv_R hB0 hB hμ0 hμ hz hθ)).fun_sub
      (analyticAt_const.fun_mul (n23_analyticAt_dR_dir hB0 hB hμ0 hμ hz hθ)))

/-- `𝒢̃_μ` is analytic at every `z ≠ 0` off the spiral and off the lattice. -/
theorem n23_analyticAt_Gt (hB0 : B ≠ 0) (hB : ‖B‖ < 1) (hμ0 : μ ≠ 0)
    (hμ : ∀ k : ℤ, μ ≠ B ^ k) {z : ℂ} (hz : z ≠ 0) (hθ : n20_theta B (μ * z) ≠ 0)
    (hz1 : n20_theta B z ≠ 0) : AnalyticAt ℂ (n20_Gt B μ) z := by
  have hlam : AnalyticAt ℂ (fun w ↦ n20_lam B (-w)) z :=
    AnalyticAt.comp (g := n20_lam B) (f := fun w : ℂ ↦ -w)
      (n23_analyticAt_lam hB (neg_ne_zero.mpr hz) hz1) analyticAt_id.neg
  have h := (n23_analyticAt_GtReg hB0 hB hμ0 hμ hz hθ).fun_sub
    (hlam.fun_mul (n23_analyticAt_R hB0 hB hμ0 hμ hz hθ))
  refine h.congr (Eventually.of_forall fun w ↦ ?_)
  simp only [n20_Gt]
  ring

/-- Near `z₀ ≠ 0`, the points `z ≠ z₀` are off the spiral of `c`: `θ₁(cz) ≠ 0`. -/
theorem n23_eventually_theta_mul_ne (hB0 : B ≠ 0) (hB : ‖B‖ < 1) {c z₀ : ℂ} (hc : c ≠ 0)
    (hz₀ : z₀ ≠ 0) : ∀ᶠ z in 𝓝[≠] z₀, z ≠ 0 ∧ n20_theta B (c * z) ≠ 0 := by
  filter_upwards [eventually_mul_ne_zpow hB0 hB (neg_ne_zero.mpr hc) hz₀,
    eventually_ne_zpow hB0 hB hz₀] with z hz hz0
  refine ⟨hz0.1, ?_⟩
  rw [n20_theta, ← neg_mul]
  exact jTheta_ne_zero hB0 hB (mul_ne_zero (neg_ne_zero.mpr hc) hz0.1) hz

/-- **`𝒢̃_μ` has no poles off the lattice**, in particular none on the spiral `S_μ`: near every
`z₀ ≠ 0` with `θ₁(z₀) ≠ 0` it agrees, off `z₀`, with a function analytic at `z₀`. -/
theorem n23_Gt_removable (hB0 : B ≠ 0) (hB : ‖B‖ < 1) (hμ0 : μ ≠ 0)
    (hμ : ∀ k : ℤ, μ ≠ B ^ k) {z₀ : ℂ} (hz₀ : z₀ ≠ 0) (hz1 : n20_theta B z₀ ≠ 0) :
    ∃ g : ℂ → ℂ, AnalyticAt ℂ g z₀ ∧ n20_Gt B μ =ᶠ[𝓝[≠] z₀] g := by
  obtain ⟨m, hm0, hm1, hm2, -, -⟩ := n20c_exists_dir B (-1 / z₀) 0 0
  have hmz : n20_theta B (m * z₀) ≠ 0 :=
    jTheta_ne_zero hB0 hB (neg_ne_zero.mpr (mul_ne_zero hm0 hz₀)) fun k h ↦ hm2 k (by
      rw [← h]; field_simp)
  have hGm := n23_analyticAt_Gt hB0 hB hm0 hm1 hz₀ hmz hz1
  refine ⟨fun z ↦ n20_Gt B m z +
    (n20_SB B m - n20_SB B μ) * n20_flat B z / qPochhammerInf B B,
    hGm.fun_add ((analyticAt_const.fun_mul (n23_analyticAt_flat hB0 hB hz₀ hz1)).fun_div
      analyticAt_const (qPochhammerInf_self_ne_zero hB)), ?_⟩
  have c1 : ∀ᶠ z in 𝓝[≠] z₀, n20_theta B (m * z) ≠ 0 :=
    ((n23_analyticAt_theta_mul hB hm0 hz₀).continuousAt.eventually_ne hmz).filter_mono
      nhdsWithin_le_nhds
  have c2 : ∀ᶠ z in 𝓝[≠] z₀, n20_theta B (1 * z) ≠ 0 :=
    ((n23_analyticAt_theta_mul hB one_ne_zero hz₀).continuousAt.eventually_ne
      (by rwa [one_mul])).filter_mono nhdsWithin_le_nhds
  filter_upwards [n23_eventually_theta_mul_ne hB0 hB hμ0 hz₀, c1, c2] with z hz hzm hz1'
  rw [one_mul] at hz1'
  have h := n20_Gt_sub hB0 hB hμ0 hμ hm0 hm1 hz.1 hz.2 hzm hz1'
  linear_combination h

/-! ### `𝒢̃_μ` on the lattice -/

/-- A point of the lattice is not on the spiral of a direction `μ ∉ B^ℤ`. -/
theorem n23_theta_mul_ne_of_lattice (hB0 : B ≠ 0) (hB : ‖B‖ < 1) (hμ0 : μ ≠ 0)
    (hμ : ∀ k : ℤ, μ ≠ B ^ k) {z₀ : ℂ} (hz₀ : z₀ ≠ 0) (hz1 : n20_theta B z₀ = 0) :
    n20_theta B (μ * z₀) ≠ 0 := by
  obtain ⟨k, hk⟩ := (jTheta_eq_zero_iff hB0 hB (neg_ne_zero.mpr hz₀)).mp hz1
  refine jTheta_ne_zero hB0 hB (neg_ne_zero.mpr (mul_ne_zero hμ0 hz₀)) fun n hn ↦ hμ (n - k) ?_
  rw [zpow_sub₀ hB0, ← hn, ← hk]
  field_simp

/-- **The poles of `𝒢̃_μ` on the lattice are at most simple**: at `z₀ ≠ 0` with `θ₁(z₀) = 0`,
`𝒢̃_μ(z) = g(z)/(z − z₀)` for `z ≠ z₀`, with `g` analytic at `z₀` and
`g(z₀) = −z₀·R_μ(z₀)`. -/
theorem n23_Gt_simple_pole (hB0 : B ≠ 0) (hB : ‖B‖ < 1) (hμ0 : μ ≠ 0)
    (hμ : ∀ k : ℤ, μ ≠ B ^ k) {z₀ : ℂ} (hz₀ : z₀ ≠ 0) (hz1 : n20_theta B z₀ = 0) :
    ∃ g : ℂ → ℂ, AnalyticAt ℂ g z₀ ∧ g z₀ = -(z₀ * n20_R B μ z₀) ∧
      ∀ z, z ≠ z₀ → n20_Gt B μ z = g z / (z - z₀) := by
  have hθ := n23_theta_mul_ne_of_lattice hB0 hB hμ0 hμ hz₀ hz1
  obtain ⟨ℓ, hℓ, hℓ0, hℓeq⟩ := n23_lam_neg_mul_simple_pole hB0 hB one_ne_zero hz₀
    (by rwa [one_mul])
  simp only [one_mul] at hℓeq
  refine ⟨fun z ↦ (z - z₀) * (n20_K1 B μ z -
      (z * deriv (n20_R B μ) z - μ * deriv (fun m ↦ n20_R B m z) μ)) - ℓ z * n20_R B μ z,
    ((analyticAt_id.fun_sub analyticAt_const).fun_mul
      (n23_analyticAt_GtReg hB0 hB hμ0 hμ hz₀ hθ)).fun_sub
      (hℓ.fun_mul (n23_analyticAt_R hB0 hB hμ0 hμ hz₀ hθ)), ?_, fun z hz ↦ ?_⟩
  · simp only [hℓ0, sub_self, zero_mul, zero_sub]
  · have hne : z - z₀ ≠ 0 := sub_ne_zero.mpr hz
    simp only [n20_Gt]
    rw [hℓeq z]
    field_simp
    ring

/-! ### `𝒰_μ` on the spiral -/

/-- **The poles of `𝒰_μ` on the spiral are at most simple**: at `z₀ ≠ 0` with `θ₁(μz₀) = 0`,
`𝒰_μ(z) = g(z)/(z − z₀)` near `z₀`, `z ≠ z₀`, with `g` analytic at `z₀`. -/
theorem n23_U_simple_pole (hB0 : B ≠ 0) (hB : ‖B‖ < 1) (hμ0 : μ ≠ 0)
    (hμ : ∀ k : ℤ, μ ≠ B ^ k) {z₀ : ℂ} (hz₀ : z₀ ≠ 0) (hθ : n20_theta B (μ * z₀) = 0) :
    ∃ g : ℂ → ℂ, AnalyticAt ℂ g z₀ ∧ ∀ᶠ z in 𝓝[≠] z₀, n20_U B μ z = g z / (z - z₀) := by
  have hJ := qPochhammerInf_self_ne_zero hB
  obtain ⟨D, hD, hD0, hj, hDeq⟩ := n23_theta_mul_simple_zero hB0 hB hμ0 hz₀ hθ
  have hDne : D z₀ ≠ 0 := by
    rw [hD0]; exact neg_ne_zero.mpr (mul_ne_zero hμ0 hj)
  obtain ⟨ℓ, hℓ, hℓ0, hℓeq⟩ := n23_lam_neg_mul_simple_pole hB0 hB hμ0 hz₀ hθ
  have hzD : AnalyticAt ℂ (fun z ↦ z * D z) z₀ := analyticAt_id.fun_mul hD
  obtain ⟨h, hhdef⟩ : ∃ h : ℂ → ℂ, h = fun z ↦ n20c_KNum B (-1) μ z / (z * D z) /
      qPochhammerInf B B := ⟨_, rfl⟩
  obtain ⟨k, hkdef⟩ : ∃ k : ℂ → ℂ, k = fun z ↦ n23_K1Num B μ z / (z * D z) /
      qPochhammerInf B B := ⟨_, rfl⟩
  obtain ⟨m, hmdef⟩ : ∃ m : ℂ → ℂ, m = dslope (fun z ↦ z - ℓ z) z₀ := ⟨_, rfl⟩
  have hh : AnalyticAt ℂ h z₀ := by
    rw [hhdef]
    exact ((n23_analyticAt_KNum hB0 hB (-1) hμ0 hμ hz₀).fun_div hzD
      (mul_ne_zero hz₀ hDne)).fun_div analyticAt_const hJ
  have hk : AnalyticAt ℂ k z₀ := by
    rw [hkdef]
    exact ((n23_analyticAt_K1Num hB0 hB hμ0 hμ hz₀).fun_div hzD
      (mul_ne_zero hz₀ hDne)).fun_div analyticAt_const hJ
  have hm : AnalyticAt ℂ m z₀ := by
    rw [hmdef]
    exact n23_analyticAt_dslope (analyticAt_id.fun_sub hℓ)
  have hmeq : ∀ z, z - ℓ z = (z - z₀) * m z := fun z ↦ by
    have e := n23_eq_add_mul_dslope (fun z ↦ z - ℓ z) z₀ z
    simp only [hℓ0, sub_self, zero_add] at e
    rw [hmdef]
    exact e
  have hR : ∀ z, z ≠ 0 → n20_R B μ z = h z / (z - z₀) := fun z hz ↦ by
    rw [n23_R_eq_div hB0 hB hμ0 hz, hDeq z, hhdef]
    generalize z - z₀ = w
    ring
  have hK : ∀ z, z ≠ 0 → n20_K1 B μ z = k z / (z - z₀) := fun z hz ↦ by
    rw [n23_K1_eq_div hB0 hB hμ0 hμ hz, hDeq z, hkdef]
    generalize z - z₀ = w
    ring
  refine ⟨fun z ↦ k z - z * deriv h z + (n20_lam B μ - 1 / 2) * h z + m z * h z,
    ((hk.fun_sub (analyticAt_id.fun_mul hh.deriv)).fun_add
      (analyticAt_const.fun_mul hh)).fun_add (hm.fun_mul hh), ?_⟩
  have e0 : ∀ᶠ z in 𝓝[≠] z₀, z ≠ 0 :=
    (continuousAt_id.eventually_ne hz₀).filter_mono nhdsWithin_le_nhds
  filter_upwards [e0, hh.eventually_analyticAt.filter_mono nhdsWithin_le_nhds,
    self_mem_nhdsWithin] with z hz0 hhz hz
  have hne : z - z₀ ≠ 0 := sub_ne_zero.mpr hz
  have hev : n20_R B μ =ᶠ[𝓝 z] fun w ↦ h w / (w - z₀) := by
    filter_upwards [eventually_ne_nhds hz0] with w hw
    exact hR w hw
  have hd : deriv (n20_R B μ) z = (deriv h z * (z - z₀) - h z * 1) / (z - z₀) ^ 2 := by
    rw [hev.deriv_eq]
    exact (hhz.differentiableAt.hasDerivAt.fun_div ((hasDerivAt_id' z).sub_const z₀) hne).deriv
  have hmz := hmeq z
  simp only [n20_U]
  rw [hK z hz0, hR z hz0, hd, hℓeq z]
  generalize deriv h z = h' at *
  generalize h z = hv at *
  generalize k z = kv at *
  generalize ℓ z = lv at *
  generalize m z = mv at *
  generalize n20_lam B μ = L at *
  field_simp
  linear_combination 2 * hv * hmz

/-! ### The statements of Theorem 90 on the poles -/

/-- **Theorem 90 (c)** (v89), the poles of `𝒢̃_μ`: `𝒢̃_μ` has no poles on `S_μ`; its poles are
simple and lie on the lattice.

Scope: `B, μ ∈ ℂ`, `0 < |B| < 1`, `μ ≠ 0`, `μ ∉ B^ℤ`, at a point `z₀ ≠ 0`. `𝒢̃_μ` is `n20_Gt`,
which is defined with `deriv` (in `z`, `μ`, `E`) and with `λ(−z) = −z·j′(−z)/j(−z)` and so has
junk values at the points of the lattice `−B^ℤ` (`θ₁(z₀) = 0`) and of the spiral `S_μ`
(`θ₁(μz₀) = 0`); the statement is therefore about the germ on a punctured neighbourhood
`𝓝[≠] z₀`. Off the lattice (in particular on `S_μ`): `𝒢̃_μ` agrees near `z₀` with a function
`g` analytic at `z₀` (a removable singularity: no pole), so it is `MeromorphicAt` of order
`≥ 0`; off the lattice and off the spiral `n20_Gt B μ` itself is analytic at `z₀`. On the
lattice: `𝒢̃_μ = g/(z − z₀)` near `z₀` with `g` analytic at `z₀`, so the order is `≥ −1` (at
most a simple pole); in addition to the text, `g(z₀) = −z₀·R_μ(z₀)` (the residue), and the
order is exactly `−1` if `R_μ(z₀) ≠ 0`. "Its poles lie on the lattice" is the first part
(analytic continuation to all points off the lattice).
[formalises: v89 Theorem 90 (c, the statements on the poles)] -/
theorem n23_theorem90_c_poles (hB0 : B ≠ 0) (hB : ‖B‖ < 1) (hμ0 : μ ≠ 0)
    (hμ : ∀ k : ℤ, μ ≠ B ^ k) {z₀ : ℂ} (hz₀ : z₀ ≠ 0) :
    (n20_theta B z₀ ≠ 0 →
      (∃ g : ℂ → ℂ, AnalyticAt ℂ g z₀ ∧ n20_Gt B μ =ᶠ[𝓝[≠] z₀] g) ∧
      MeromorphicAt (n20_Gt B μ) z₀ ∧ 0 ≤ meromorphicOrderAt (n20_Gt B μ) z₀ ∧
      (n20_theta B (μ * z₀) ≠ 0 → AnalyticAt ℂ (n20_Gt B μ) z₀)) ∧
    (n20_theta B z₀ = 0 →
      (∃ g : ℂ → ℂ, AnalyticAt ℂ g z₀ ∧ g z₀ = -(z₀ * n20_R B μ z₀) ∧
        ∀ᶠ z in 𝓝[≠] z₀, n20_Gt B μ z = g z / (z - z₀)) ∧
      MeromorphicAt (n20_Gt B μ) z₀ ∧
      ((-1 : ℤ) : WithTop ℤ) ≤ meromorphicOrderAt (n20_Gt B μ) z₀ ∧
      (n20_R B μ z₀ ≠ 0 → meromorphicOrderAt (n20_Gt B μ) z₀ = ((-1 : ℤ) : WithTop ℤ))) := by
  refine ⟨fun hz1 ↦ ?_, fun hz1 ↦ ?_⟩
  · obtain ⟨g, hg, hgeq⟩ := n23_Gt_removable hB0 hB hμ0 hμ hz₀ hz1
    obtain ⟨hm, ho⟩ := n23_meromorphicAt_of_removable hg hgeq
    exact ⟨⟨g, hg, hgeq⟩, hm, ho, fun hθ ↦ n23_analyticAt_Gt hB0 hB hμ0 hμ hz₀ hθ hz1⟩
  · obtain ⟨g, hg, hg0, hgeq⟩ := n23_Gt_simple_pole hB0 hB hμ0 hμ hz₀ hz1
    have hev : ∀ᶠ z in 𝓝[≠] z₀, n20_Gt B μ z = g z / (z - z₀) := by
      filter_upwards [self_mem_nhdsWithin] with z hz
      exact hgeq z hz
    obtain ⟨hm, ho⟩ := n23_meromorphicAt_of_simple hg hev
    refine ⟨⟨g, hg, hg0, hev⟩, hm, ho, fun hR ↦ n23_meromorphicOrderAt_of_simple hg ?_ hev⟩
    rw [hg0]
    exact neg_ne_zero.mpr (mul_ne_zero hz₀ hR)

/-- **Theorem 90 (d)** (v89), the poles of `𝒰_μ`: `𝒰_μ` has at most simple poles, on `S_μ`
only.

Scope: `B, μ ∈ ℂ`, `0 < |B| < 1`, `μ ≠ 0`, `μ ∉ B^ℤ`, at a point `z₀ ≠ 0`. `𝒰_μ` is `n20_U`
(defined with `deriv` in `z` and `E` and with `λ(−μz)`, so with junk values on the spiral
`S_μ`, `θ₁(μz₀) = 0`). Off the spiral `n20_U B μ` is analytic at `z₀` ("on `S_μ` only"). On the
spiral the statement is about the germ on a punctured neighbourhood: `𝒰_μ = g/(z − z₀)` near
`z₀` with `g` analytic at `z₀`, so `𝒰_μ` is `MeromorphicAt` of order `≥ −1` ("at most
simple"). The proof is direct (`R_μ = h/(z − z₀)`, `λ(−μz) = ℓ/(z − z₀)` with `ℓ(z₀) = z₀`: the
double poles of `z∂_zR_μ` and `λ(−μz)R_μ` cancel), not through `𝒢̃_μ` as in the text.
[formalises: v89 Theorem 90 (d, the statement on the poles)] -/
theorem n23_theorem90_d_poles (hB0 : B ≠ 0) (hB : ‖B‖ < 1) (hμ0 : μ ≠ 0)
    (hμ : ∀ k : ℤ, μ ≠ B ^ k) {z₀ : ℂ} (hz₀ : z₀ ≠ 0) :
    (n20_theta B (μ * z₀) ≠ 0 → AnalyticAt ℂ (n20_U B μ) z₀) ∧
    (n20_theta B (μ * z₀) = 0 →
      (∃ g : ℂ → ℂ, AnalyticAt ℂ g z₀ ∧ ∀ᶠ z in 𝓝[≠] z₀, n20_U B μ z = g z / (z - z₀)) ∧
      MeromorphicAt (n20_U B μ) z₀ ∧
      ((-1 : ℤ) : WithTop ℤ) ≤ meromorphicOrderAt (n20_U B μ) z₀) := by
  refine ⟨fun hθ ↦ n23_analyticAt_U hB0 hB hμ0 hμ hz₀ hθ, fun hθ ↦ ?_⟩
  obtain ⟨g, hg, hgeq⟩ := n23_U_simple_pole hB0 hB hμ0 hμ hz₀ hθ
  obtain ⟨hm, ho⟩ := n23_meromorphicAt_of_simple hg hgeq
  exact ⟨⟨g, hg, hgeq⟩, hm, ho⟩

end MockTheta.N23
