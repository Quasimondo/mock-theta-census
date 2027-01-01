module

public import QSeries.Modular.Weber
public import QSeries.Modular.ThetaGroupDomain
public import QSeries.Modular.HauptmodulCount
public import QSeries.Modular.ThetaBounds
public import QSeries.Analytic.FactorThrough
public import QSeries.Analytic.QPochhammerJointHolo
public import QSeries.Analytic.QPochhammerParam
public import QSeries.AppellLerch.PhiDissection
public import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Tactic

/-!
# `𝔣²⁴` is a Hauptmodul for the theta group

Let `X = 𝔣²⁴` (Weber's function, `QSeries.Modular.weberF`) and `Z = 1/X`
(`weberZ`). With `r = e^{πiu}`, `Z(u) = r/(−r; r²)²⁴_∞` (`weberZ_eq_weberZR`), a holomorphic
function of `r` in the unit disc with `Z = r + O(r²)` (`hasDerivAt_weberZR_zero`).

* `weberZ_smul_thetaGroup`: `Z` is invariant under the theta group `Γ_θ = ⟨S, T²⟩`;
* `weberF_I_pow`: `X(i) = 64`; `weberF_cusp_one_pow`: `X(1 − 1/w) = −𝔣₂(w)²⁴` (cusp `1`);
* `weberZ_fiber`: `Z u = Z v` iff `u`, `v` are `Γ_θ`-equivalent;
* `weberZ_surjective`: `Z` takes every value `c ≠ 0`;
* `exists_comp_weberZ`: a holomorphic `Γ_θ`-invariant `F` on the upper half-plane is `E ∘ Z` with
  `E` holomorphic on `ℂ ∖ {0}`; `exists_entire_comp_weberZ`: if `F` is moreover a holomorphic
  function of `r` near `r = 0`, `E` is entire.

The proof uses the degree-one criterion `QSeries.Modular.fiber_eq_orbit_of_proper`: properness
comes from the reduction to `|Re u| ≤ 1`, `|u| ≥ 1` (`exists_smul_mem_thetaDomain`) and the
bounds `|Z| ≤ e⁴⁸|r|` near `i∞`, `|X| ≤ 2¹²e²⁴e^{−π/Im u}` near the cusps `±1`; one sheet near
`Z = 0` comes from `Z'(0) = 1` in the variable `r`.
-/

@[expose] public section

open Complex Filter Topology Set Metric
open scoped Real QTheory MatrixGroups UpperHalfPlane

noncomputable section

namespace QSeries.Modular

open QSeries.Analytic QSeries.AppellLerch

/-- `Z = 𝔣^{−24}`. -/
def weberZ (u : ℂ) : ℂ := (weberF u ^ 24)⁻¹

/-- `Z` as a function of `r = e^{πiu}`: `r/(−r; r²)²⁴_∞`. -/
def weberZR (r : ℂ) : ℂ := r / qPochhammerInf (-r) (r ^ 2) ^ 24

lemma qOf_neg_div_48_pow (u : ℂ) : qOf (-u / 48) ^ 24 * qOf (u / 2) = 1 := by
  rw [qOf_pow, ← qOf_add, qOf, ← Complex.exp_zero]
  congr 1; push_cast; ring

/-- `Z(u) = r/(−r; r²)²⁴_∞`, `r = e^{πiu}`. -/
theorem weberZ_eq_weberZR (u : ℂ) : weberZ u = weberZR (qOf (u / 2)) := by
  rw [weberZ, weberZR, weberF, qOf_half_sq, mul_pow, mul_inv, div_eq_mul_inv]
  congr 1
  exact inv_eq_of_mul_eq_one_right (by simpa [div_eq_mul_inv] using qOf_neg_div_48_pow u)

lemma differentiableAt_qPochhammerInf_neg_sq {r : ℂ} (hr : ‖r‖ < 1) :
    DifferentiableAt ℂ (fun r : ℂ ↦ qPochhammerInf (-r) (r ^ 2)) r := by
  have hr2 : ‖r ^ 2‖ < 1 := by rw [norm_pow]; nlinarith [norm_nonneg r]
  have h := differentiableAt_qPochhammerInf_prod (a₀ := -r) hr2
  exact h.comp (f := fun r : ℂ ↦ (-r, r ^ 2)) r (by fun_prop)

/-- `r ↦ r/(−r; r²)²⁴_∞` is holomorphic in the unit disc. -/
theorem differentiableAt_weberZR {r : ℂ} (hr : ‖r‖ < 1) : DifferentiableAt ℂ weberZR r :=
  differentiableAt_id.div ((differentiableAt_qPochhammerInf_neg_sq hr).pow 24)
    (pow_ne_zero _ (qPochhammerInf_neg_sq_ne_zero hr))

/-- `Z = r + O(r²)`: the derivative of `r ↦ r/(−r; r²)²⁴_∞` at `0` is `1`. -/
theorem hasDerivAt_weberZR_zero : HasDerivAt weberZR 1 0 := by
  have h0 : ‖(0 : ℂ)‖ < 1 := by simp
  have hP : qPochhammerInf (0 : ℂ) 0 = 1 := qPochhammerInf_zero_eq_one (by simp)
  have hd := differentiableAt_qPochhammerInf_neg_sq h0
  have h := (hasDerivAt_id (0 : ℂ)).div (hd.hasDerivAt.pow 24)
    (pow_ne_zero _ (qPochhammerInf_neg_sq_ne_zero h0))
  convert h using 1
  · funext r; simp [weberZR]
  · simp [hP]

lemma norm_qOf_half (u : ℂ) : ‖qOf (u / 2)‖ = Real.exp (-(π * u.im)) := by
  rw [norm_qOf]; congr 1; simp; ring

/-- `Z` is holomorphic on the upper half-plane. -/
theorem analyticOnNhd_weberZ : AnalyticOnNhd ℂ weberZ {u : ℂ | 0 < u.im} := by
  refine DifferentiableOn.analyticOnNhd (fun u hu ↦ ?_) isOpen_upperHalfPlaneSet
  have he : weberZ = weberZR ∘ fun u ↦ qOf (u / 2) := funext weberZ_eq_weberZR
  rw [he]
  refine (DifferentiableAt.comp u (differentiableAt_weberZR (r := qOf (u / 2))
    (norm_qOf_lt_one (im_half_pos hu))) ?_).differentiableWithinAt
  unfold qOf; fun_prop

/-- `Z(u) ≠ 0`. -/
lemma weberZ_ne_zero {u : ℂ} (hu : 0 < u.im) : weberZ u ≠ 0 :=
  inv_ne_zero (pow_ne_zero _ (weberF_ne_zero hu))

/-- `𝔣(u + 2)²⁴ = 𝔣(u)²⁴`. -/
lemma weberF_add_two_pow (u : ℂ) : weberF (u + 2) ^ 24 = weberF u ^ 24 := by
  rw [show u + 2 = u + 1 + 1 by ring, weberF_add_one, weberF1_add_one]
  have hc : cexp (-(π * I / 24)) ^ 48 = 1 := by
    rw [← Complex.exp_nat_mul]
    have : ((48 : ℕ) : ℂ) * -(π * I / 24) = -(2 * π * I) := by push_cast; ring
    rw [this, Complex.exp_neg, Complex.exp_two_pi_mul_I, inv_one]
  linear_combination weberF u ^ 24 * hc

lemma weberZ_add_two (u : ℂ) : weberZ (u + 2) = weberZ u := by
  rw [weberZ, weberZ, weberF_add_two_pow]

lemma weberZ_neg_inv {u : ℂ} (hu : 0 < u.im) : weberZ (-1 / u) = weberZ u := by
  rw [weberZ, weberZ, weberF_neg_inv hu]

lemma coe_S_smul (z : ℍ) : ((ModularGroup.S • z : ℍ) : ℂ) = -1 / (z : ℂ) := by
  rw [UpperHalfPlane.modular_S_smul, UpperHalfPlane.coe_mk, inv_neg, neg_div, one_div]

lemma coe_T_sq_smul (z : ℍ) : ((ModularGroup.T ^ 2 • z : ℍ) : ℂ) = (z : ℂ) + 2 := by
  have := ModularGroup.coe_T_zpow_smul_eq (z := z) (n := 2)
  rw [show ModularGroup.T ^ (2 : ℤ) = ModularGroup.T ^ 2 from zpow_natCast _ 2] at this
  rw [this]; push_cast; ring

/-- A function of `u ∈ ℂ` invariant under `u ↦ u + 2` and `u ↦ −1/u` on the upper half-plane
is invariant under `Γ_θ`. -/
lemma smul_thetaGroup_of {β : Type*} {F : ℂ → β}
    (h2 : ∀ u : ℂ, 0 < u.im → F (u + 2) = F u) (hS : ∀ u : ℂ, 0 < u.im → F (-1 / u) = F u) :
    ∀ γ ∈ thetaGroup, ∀ z : ℍ, F ((γ • z : ℍ) : ℂ) = F z :=
  thetaGroup_smul_invariant (f := fun z : ℍ ↦ F z)
    (fun z ↦ show F ((ModularGroup.S • z : ℍ) : ℂ) = F z by rw [coe_S_smul]; exact hS z z.2)
    (fun z ↦ show F ((ModularGroup.T ^ 2 • z : ℍ) : ℂ) = F z by
      rw [coe_T_sq_smul]; exact h2 z z.2)

/-- `Z` is `Γ_θ`-invariant. -/
theorem weberZ_smul_thetaGroup : ∀ γ ∈ thetaGroup, ∀ z : ℍ, weberZ ((γ • z : ℍ) : ℂ) = weberZ z :=
  smul_thetaGroup_of (fun u _ ↦ weberZ_add_two u) (fun _ hu ↦ weberZ_neg_inv hu)

/-- `X(i) = 𝔣(i)²⁴ = 64`. -/
theorem weberF_I_pow : weberF I ^ 24 = 64 := by
  have hI : 0 < I.im := by simp
  have h12 : weberF1 I = weberF2 I := by
    have := weberF1_neg_inv hI
    rwa [show -1 / I = I by rw [div_I]; simp] at this
  have h8 := weberF_pow_eight hI
  have hp := weberF_mul_weberF1_mul_weberF2 hI
  rw [← h12] at h8 hp
  have hs := sqrt_two_sq
  have hp2 : weberF I ^ 2 * weberF1 I ^ 4 = 2 := by
    rw [← hs, ← hp]; ring
  have h16 : weberF I ^ 8 * weberF1 I ^ 16 = 16 := by
    have : (weberF I ^ 2 * weberF1 I ^ 4) ^ 4 = 16 := by rw [hp2]; norm_num
    rw [← this]; ring
  have e : weberF1 I ^ 16 = (weberF I ^ 8) ^ 2 / 4 := by
    rw [h8]; ring
  rw [e] at h16
  linear_combination (4 : ℂ) * h16

/-- At the cusp `1`: `X(1 − 1/w) = −𝔣₂(w)²⁴`. -/
theorem weberF_cusp_one_pow {w : ℂ} (hw : 0 < w.im) :
    weberF (1 - 1 / w) ^ 24 = -weberF2 w ^ 24 := by
  rw [weberF_cusp_one hw, mul_pow, ← Complex.exp_nat_mul]
  have : ((24 : ℕ) : ℂ) * -(π * I / 24) = -(π * I) := by push_cast; ring
  rw [this, Complex.exp_neg, Complex.exp_pi_mul_I]; ring

/-! ### Bounds -/

lemma exp_neg_pi_le_half : Real.exp (-π) ≤ 1 / 2 := by
  have h2 : 2 < Real.exp 1 := by linarith [Real.add_one_lt_exp (x := 1) one_ne_zero]
  have hπ := Real.pi_gt_three
  calc Real.exp (-π) ≤ Real.exp (-1) := Real.exp_le_exp.2 (by linarith)
    _ = (Real.exp 1)⁻¹ := Real.exp_neg 1
    _ ≤ 1 / 2 := by rw [inv_le_iff_one_le_mul₀ (Real.exp_pos 1)]; linarith

/-- `e^{−t} ≤ 1/t` for `t > 0`. -/
lemma exp_neg_le_inv {t : ℝ} (ht : 0 < t) : Real.exp (-t) ≤ t⁻¹ := by
  rw [Real.exp_neg]
  exact inv_anti₀ ht (by linarith [Real.add_one_le_exp t])

/-- Near `i∞`: `|Z(u)| ≤ e⁴⁸·e^{−π Im u}` for `Im u ≥ 1`. -/
theorem norm_weberZ_le {u : ℂ} (hu : 1 ≤ u.im) :
    ‖weberZ u‖ ≤ Real.exp 48 * Real.exp (-(π * u.im)) := by
  have hπ := Real.pi_pos
  rw [weberZ_eq_weberZR, weberZR, norm_div, norm_pow, norm_qOf_half]
  set r := qOf (u / 2)
  have hr : ‖r‖ ≤ 1 / 2 := by
    rw [norm_qOf_half]
    exact (Real.exp_le_exp.2 (by nlinarith)).trans exp_neg_pi_le_half
  have hr2 : ‖r ^ 2‖ ≤ 1 / 2 := by rw [norm_pow]; nlinarith [norm_nonneg r]
  have hP := exp_neg_two_le_norm_qPochhammerInf hr2 (show ‖-r‖ ≤ 1 / 2 by rwa [norm_neg])
  have hP24 : Real.exp (-48) ≤ ‖qPochhammerInf (-r) (r ^ 2)‖ ^ 24 := by
    calc Real.exp (-48) = Real.exp (-2) ^ 24 := by rw [← Real.exp_nat_mul]; norm_num
      _ ≤ _ := pow_le_pow_left₀ (Real.exp_pos _).le hP 24
  rw [div_le_iff₀ ((Real.exp_pos _).trans_le hP24), mul_comm (Real.exp 48), mul_assoc]
  refine le_mul_of_one_le_right (Real.exp_pos _).le ?_
  calc (1 : ℝ) = Real.exp 48 * Real.exp (-48) := by rw [← Real.exp_add]; norm_num
    _ ≤ _ := mul_le_mul_of_nonneg_left hP24 (Real.exp_pos _).le

/-- Away from the real axis: `|Z(u)| ≥ e^{−π Im u}·e^{−24/(1 − e^{−2πδ})}` for `Im u ≥ δ > 0`. -/
theorem norm_weberZ_ge {u : ℂ} {δ : ℝ} (hδ : 0 < δ) (hu : δ ≤ u.im) :
    Real.exp (-(π * u.im)) * Real.exp (-(24 / (1 - Real.exp (-(2 * π * δ))))) ≤
      ‖weberZ u‖ := by
  have hπ := Real.pi_pos
  have hu0 : 0 < u.im := hδ.trans_le hu
  rw [weberZ_eq_weberZR, weberZR, norm_div, norm_pow, norm_qOf_half]
  set r := qOf (u / 2)
  have hr : ‖r‖ = Real.exp (-(π * u.im)) := norm_qOf_half u
  have hr1 : ‖r‖ ≤ 1 := by rw [hr]; exact Real.exp_le_one_iff.2 (by nlinarith)
  have hq : ‖r ^ 2‖ ≤ Real.exp (-(2 * π * δ)) := by
    rw [norm_pow, hr, ← Real.exp_nat_mul]
    exact Real.exp_le_exp.2 (by push_cast; nlinarith)
  have hq1 : Real.exp (-(2 * π * δ)) < 1 := Real.exp_lt_one_iff.2 (by nlinarith)
  have hP := norm_qPochhammerInf_le (-r) (hq.trans_lt hq1)
  have hP' : ‖qPochhammerInf (-r) (r ^ 2)‖ ≤ Real.exp (1 / (1 - Real.exp (-(2 * π * δ)))) := by
    refine hP.trans (Real.exp_le_exp.2 ?_)
    rw [norm_neg]
    exact div_le_div₀ zero_le_one hr1 (by linarith) (by linarith)
  have hPpos : 0 < ‖qPochhammerInf (-r) (r ^ 2)‖ :=
    norm_pos_iff.2 (qPochhammerInf_neg_sq_ne_zero (norm_qOf_lt_one (im_half_pos hu0)))
  rw [le_div_iff₀ (pow_pos hPpos 24), mul_assoc]
  refine mul_le_of_le_one_right (Real.exp_pos _).le ?_
  calc Real.exp (-(24 / (1 - Real.exp (-(2 * π * δ))))) * ‖qPochhammerInf (-r) (r ^ 2)‖ ^ 24
      ≤ Real.exp (-(24 / (1 - Real.exp (-(2 * π * δ))))) *
          Real.exp (1 / (1 - Real.exp (-(2 * π * δ)))) ^ 24 := by gcongr
    _ = 1 := by
        rw [← Real.exp_nat_mul, ← Real.exp_add]; push_cast
        rw [show -(24 / (1 - Real.exp (-(2 * π * δ)))) + 24 * (1 / (1 - Real.exp (-(2 * π * δ))))
          = 0 by ring, Real.exp_zero]

/-- At the cusp `1`: `|𝔣₂(w)|²⁴ ≤ 2¹²e²⁴·e^{−2π Im w}` for `Im w ≥ 1`. -/
theorem norm_weberF2_pow_le {w : ℂ} (hw : 1 ≤ w.im) :
    ‖weberF2 w‖ ^ 24 ≤ 2 ^ 12 * Real.exp 24 * Real.exp (-(2 * π * w.im)) := by
  have hq := norm_qOf_le_half hw
  have hP : ‖qPochhammerInf (-qOf w) (qOf w)‖ ≤ Real.exp 1 := by
    refine (norm_qPochhammerInf_le _ (by linarith)).trans (Real.exp_le_exp.2 ?_)
    rw [norm_neg, div_le_one (by linarith)]; linarith
  have h24 : ‖qOf (w / 24)‖ ^ 24 = Real.exp (-(2 * π * w.im)) := by
    rw [← norm_pow, qOf_pow, norm_qOf]; congr 1; simp; ring
  have hs : ‖((√2 : ℝ) : ℂ)‖ ^ 24 = 2 ^ 12 := by
    rw [Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg 2),
      show (24 : ℕ) = 2 * 12 by norm_num, pow_mul, Real.sq_sqrt (by norm_num)]
  rw [weberF2, norm_mul, norm_mul, mul_pow, mul_pow, hs, h24]
  have : ‖qPochhammerInf (-qOf w) (qOf w)‖ ^ 24 ≤ Real.exp 24 := by
    calc _ ≤ Real.exp 1 ^ 24 := pow_le_pow_left₀ (norm_nonneg _) hP 24
      _ = Real.exp 24 := by rw [← Real.exp_nat_mul]; norm_num
  nlinarith [Real.exp_pos (-(2 * π * w.im)), Real.exp_pos 24]

lemma im_one_div_one_sub (u : ℂ) :
    (1 / (1 - u)).im = u.im / ((1 - u.re) ^ 2 + u.im ^ 2) := by
  rw [Complex.div_im, Complex.normSq_apply]; simp; ring

lemma im_neg_one_div_add_one (u : ℂ) :
    (-1 / (u + 1)).im = u.im / ((1 + u.re) ^ 2 + u.im ^ 2) := by
  rw [Complex.div_im, Complex.normSq_apply]; simp; ring_nf

/-- Near the cusps `±1`: for `|Re u| ≤ 1`, `|u| ≥ 1`, `Im u ≤ 1/2`,
`|X(u)| ≤ 2¹²e²⁴·Im u`. -/
theorem norm_weberF_pow_le_cusp {u : ℂ} (hre : |u.re| ≤ 1) (hn : 1 ≤ ‖u‖) (h0 : 0 < u.im)
    (hy : u.im ≤ 1 / 2) : ‖weberF u ^ 24‖ ≤ 2 ^ 12 * Real.exp 24 * u.im := by
  have hπ := Real.pi_gt_three
  set y := u.im
  set x := u.re
  have hn2 : 1 ≤ x ^ 2 + y ^ 2 := by
    have := Complex.sq_norm u
    rw [Complex.normSq_apply] at this
    nlinarith [norm_nonneg u]
  -- the translate `u' ∈ {u, u + 2}` with `0 ≤ Re u' − 1 + ...`; set `s = ±1`
  obtain ⟨w, hw, hwu, hwim⟩ : ∃ w : ℂ, 0 < w.im ∧ weberF u ^ 24 = -weberF2 w ^ 24 ∧
      1 / (2 * y) ≤ w.im := by
    rcases le_total 0 x with hx | hx
    · -- cusp `1`: `w = 1/(1 − u)`
      have hne : (1 : ℂ) - u ≠ 0 := fun h ↦ by
        have := congrArg Complex.im h; simp at this; linarith
      have hpos : 0 < (1 - x) ^ 2 + y ^ 2 := by positivity
      have hwim : 0 < (1 / (1 - u)).im := by rw [im_one_div_one_sub]; positivity
      refine ⟨1 / (1 - u), hwim, ?_, ?_⟩
      · rw [← weberF_cusp_one_pow hwim]
        congr 2; field_simp; ring
      · rw [im_one_div_one_sub]
        have h1 : 1 - x ≤ y ^ 2 := by nlinarith
        have h2 : 0 ≤ 1 - x := by linarith [abs_le.1 hre]
        rw [div_le_div_iff₀ (by positivity) (by positivity)]
        nlinarith
    · -- cusp `−1`: `w = −1/(u + 1)`, `u + 2 = 1 − 1/w`
      have hne : u + 1 ≠ 0 := fun h ↦ by
        have := congrArg Complex.im h; simp at this; linarith
      have hpos : 0 < (1 + x) ^ 2 + y ^ 2 := by positivity
      have hwim : 0 < (-1 / (u + 1)).im := by rw [im_neg_one_div_add_one]; positivity
      refine ⟨-1 / (u + 1), hwim, ?_, ?_⟩
      · rw [← weberF_cusp_one_pow hwim, ← weberF_add_two_pow]
        congr 2; field_simp; ring
      · rw [im_neg_one_div_add_one]
        have h1 : 1 + x ≤ y ^ 2 := by nlinarith
        have h2 : 0 ≤ 1 + x := by linarith [abs_le.1 hre]
        rw [div_le_div_iff₀ (by positivity) (by positivity)]
        nlinarith
  have hw1 : 1 ≤ w.im := le_trans (by rw [le_div_iff₀ (by positivity)]; linarith) hwim
  rw [hwu, norm_neg, norm_pow]
  refine (norm_weberF2_pow_le hw1).trans ?_
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  calc Real.exp (-(2 * π * w.im)) ≤ Real.exp (-(π / y)) := by
        refine Real.exp_le_exp.2 (neg_le_neg ?_)
        calc π / y = 2 * π * (1 / (2 * y)) := by field_simp
          _ ≤ 2 * π * w.im := by gcongr
    _ ≤ (π / y)⁻¹ := exp_neg_le_inv (by positivity)
    _ ≤ y := by rw [inv_div]; exact div_le_self h0.le (by linarith)

/-! ### Properness and one sheet near `Z = 0` -/

/-- In the domain `|Re z| ≤ 1`, `|z| ≥ 1`: small `|Z|` forces large `Im z`. -/
theorem exists_im_gt_of_norm_weberZ_lt (T : ℝ) : ∃ ε > 0, ∀ z : ℂ, 0 < z.im → |z.re| ≤ 1 →
    1 ≤ ‖z‖ → ‖weberZ z‖ < ε → T < z.im := by
  have hπ := Real.pi_pos
  set K₀ : ℝ := 2 ^ 12 * Real.exp 24
  have hK₀ : 0 < K₀ := by positivity
  set δ₀ : ℝ := min (1 / 2) (1 / (2 * K₀))
  have hδ₀ : 0 < δ₀ := lt_min (by norm_num) (by positivity)
  set T₀ : ℝ := max T δ₀
  set c : ℝ := Real.exp (-(π * T₀)) * Real.exp (-(24 / (1 - Real.exp (-(2 * π * δ₀)))))
  have hc : 0 < c := by positivity
  refine ⟨min 1 c, lt_min one_pos hc, fun z hz hre hn hZ ↦ ?_⟩
  by_contra hT
  push Not at hT
  rcases lt_or_ge z.im δ₀ with hlt | hge
  · -- near the cusps `±1`: `|X| ≤ K₀ Im z < 1`
    have hX := norm_weberF_pow_le_cusp hre hn hz (hlt.le.trans (min_le_left _ _))
    have hX1 : ‖weberF z ^ 24‖ < 1 := by
      refine hX.trans_lt ?_
      calc K₀ * z.im < K₀ * δ₀ := mul_lt_mul_of_pos_left hlt hK₀
        _ ≤ K₀ * (1 / (2 * K₀)) := mul_le_mul_of_nonneg_left (min_le_right _ _) hK₀.le
        _ < 1 := by field_simp; norm_num
    have hX0 : 0 < ‖weberF z ^ 24‖ := norm_pos_iff.2 (pow_ne_zero _ (weberF_ne_zero hz))
    have : 1 < ‖weberZ z‖ := by
      rw [weberZ, norm_inv]; exact (one_lt_inv₀ hX0).2 hX1
    linarith [min_le_left 1 c]
  · have h := norm_weberZ_ge hδ₀ hge
    have : c ≤ ‖weberZ z‖ := by
      refine le_trans ?_ h
      change Real.exp (-(π * T₀)) * _ ≤ _
      gcongr
      exact hT.trans (le_max_left _ _)
    linarith [min_le_right 1 c]

/-- **Properness**: points with `m ≤ |Z| ≤ M` are `Γ_θ`-equivalent to points of a compact set. -/
theorem weberZ_proper : ∀ m M : ℝ, 0 < m → ∃ C : Set ℍ, IsCompact C ∧
    ∀ u : ℍ, m ≤ ‖weberZ u‖ → ‖weberZ u‖ ≤ M → ∃ γ ∈ thetaGroup, γ • u ∈ C := by
  intro m M hm
  have hπ := Real.pi_pos
  set K₀ : ℝ := 2 ^ 12 * Real.exp 24
  have hK₀ : 0 < K₀ := by positivity
  set M' : ℝ := max M 1
  have hM' : 0 < M' := lt_of_lt_of_le one_pos (le_max_right _ _)
  set δ : ℝ := min (1 / 2) (1 / (2 * K₀ * M'))
  have hδ : 0 < δ := lt_min (by norm_num) (by positivity)
  set T : ℝ := max 1 (Real.exp 48 / m)
  set C : Set ℍ := {z : ℍ | |z.re| ≤ 1 ∧ δ ≤ z.im ∧ z.im ≤ T}
  refine ⟨C, ?_, fun u hum huM ↦ ?_⟩
  · rw [UpperHalfPlane.isOpenEmbedding_coe.isEmbedding.isCompact_iff]
    have : ((↑) : ℍ → ℂ) '' C = Set.Icc (-1) 1 ×ℂ Set.Icc δ T := by
      ext z
      rw [Complex.mem_reProdIm, Set.mem_Icc, Set.mem_Icc]
      constructor
      · rintro ⟨w, ⟨h1, h2, h3⟩, rfl⟩
        exact ⟨abs_le.1 h1, h2, h3⟩
      · rintro ⟨h1, h2, h3⟩
        exact ⟨⟨z, hδ.trans_le h2⟩, ⟨abs_le.2 h1, h2, h3⟩, rfl⟩
    rw [this]
    exact isCompact_Icc.reProdIm isCompact_Icc
  obtain ⟨γ, hγ, hre, hn⟩ := exists_smul_mem_thetaDomain u
  refine ⟨γ, hγ, hre, ?_, ?_⟩
  · set z := γ • u
    have hzZ : weberZ (z : ℂ) = weberZ u := weberZ_smul_thetaGroup γ hγ u
    by_contra hlt
    push Not at hlt
    have hX := norm_weberF_pow_le_cusp hre hn z.2 (hlt.le.trans (min_le_left _ _))
    have hX0 : 0 < ‖weberF z ^ 24‖ := norm_pos_iff.2 (pow_ne_zero _ (weberF_ne_zero z.2))
    have hX1 : ‖weberF z ^ 24‖ < 1 / M' := by
      refine hX.trans_lt ?_
      calc K₀ * z.im < K₀ * δ := mul_lt_mul_of_pos_left hlt hK₀
        _ ≤ K₀ * (1 / (2 * K₀ * M')) := mul_le_mul_of_nonneg_left (min_le_right _ _) hK₀.le
        _ < 1 / M' := by field_simp; norm_num
    have : M' < ‖weberZ z‖ := by
      rw [weberZ, norm_inv, lt_inv_comm₀ hM' hX0]; rwa [one_div] at hX1
    rw [hzZ] at this
    linarith [le_max_left M 1]
  · set z := γ • u
    have hzZ : weberZ (z : ℂ) = weberZ u := weberZ_smul_thetaGroup γ hγ u
    by_contra hgt
    push Not at hgt
    have h1 : 1 ≤ z.im := (le_max_left _ _).trans hgt.le
    have h := norm_weberZ_le (u := (z : ℂ)) h1
    rw [hzZ] at h
    have h2 : Real.exp (-(π * z.im)) ≤ (π * z.im)⁻¹ := exp_neg_le_inv (by positivity)
    have h3 : (π * z.im)⁻¹ ≤ (z.im)⁻¹ := by
      gcongr; nlinarith [Real.pi_gt_three]
    have h4 : Real.exp 48 / m < z.im := (le_max_right _ _).trans_lt hgt
    have h5 : Real.exp 48 * (z.im)⁻¹ < m := by
      rw [div_lt_iff₀ hm] at h4
      rw [← div_eq_mul_inv, div_lt_iff₀ (by linarith)]; linarith
    have : ‖weberZ u‖ < m := by
      calc ‖weberZ u‖ ≤ Real.exp 48 * Real.exp (-(π * z.im)) := h
        _ ≤ Real.exp 48 * (z.im)⁻¹ := by gcongr; exact h2.trans h3
        _ < m := h5
    linarith

/-- `r ↦ r/(−r; r²)²⁴_∞` is injective near `0`. -/
theorem exists_injOn_weberZR : ∃ ρ > 0, Set.InjOn weberZR (ball 0 ρ) := by
  have h0 : ‖(0 : ℂ)‖ < 1 := by simp
  have han : AnalyticAt ℂ weberZR 0 := by
    refine DifferentiableOn.analyticAt (s := ball 0 1) (fun r hr ↦ ?_) (ball_mem_nhds 0 one_pos)
    exact (differentiableAt_weberZR (by simpa using hr)).differentiableWithinAt
  have hs : HasStrictDerivAt weberZR 1 0 := by
    have := han.hasStrictDerivAt
    rwa [hasDerivAt_weberZR_zero.deriv] at this
  set e := (hs.hasStrictFDerivAt_equiv one_ne_zero).toOpenPartialHomeomorph weberZR
  have hmem : (0 : ℂ) ∈ e.source :=
    (hs.hasStrictFDerivAt_equiv one_ne_zero).mem_toOpenPartialHomeomorph_source
  obtain ⟨ρ, hρ, hsub⟩ := Metric.isOpen_iff.1 e.open_source 0 hmem
  exact ⟨ρ, hρ, e.injOn.mono hsub⟩

/-- **One sheet near `Z = 0`**. -/
theorem weberZ_small : ∃ ε > 0, ∀ u v : ℍ, ‖weberZ u‖ < ε → weberZ u = weberZ v →
    ∃ γ ∈ thetaGroup, γ • u = v := by
  have hπ := Real.pi_gt_three
  obtain ⟨ρ, hρ, hinj⟩ := exists_injOn_weberZR
  set T₀ : ℝ := 1 + 1 / ρ
  obtain ⟨ε, hε, hT⟩ := exists_im_gt_of_norm_weberZ_lt T₀
  refine ⟨ε, hε, fun u v hu huv ↦ ?_⟩
  obtain ⟨γ₁, hγ₁, hre₁, hn₁⟩ := exists_smul_mem_thetaDomain u
  obtain ⟨γ₂, hγ₂, hre₂, hn₂⟩ := exists_smul_mem_thetaDomain v
  set u' := γ₁ • u
  set v' := γ₂ • v
  have hu' : weberZ (u' : ℂ) = weberZ u := weberZ_smul_thetaGroup γ₁ hγ₁ u
  have hv' : weberZ (v' : ℂ) = weberZ v := weberZ_smul_thetaGroup γ₂ hγ₂ v
  have hTu := hT u' u'.2 hre₁ hn₁ (by rwa [hu'])
  have hTv := hT v' v'.2 hre₂ hn₂ (by rwa [hv', ← huv])
  have hball : ∀ z : ℂ, T₀ < z.im → qOf (z / 2) ∈ ball (0 : ℂ) ρ := fun z hz ↦ by
    rw [mem_ball_zero_iff, norm_qOf_half]
    have hz0 : 0 < z.im := by have : 0 < T₀ := by positivity
                              linarith
    calc Real.exp (-(π * z.im)) ≤ (π * z.im)⁻¹ := exp_neg_le_inv (by positivity)
      _ < ρ := by
          rw [inv_lt_comm₀ (by positivity) hρ]
          have : 1 / ρ < z.im := by linarith
          rw [one_div] at this
          nlinarith
  have heq : qOf ((u' : ℂ) / 2) = qOf ((v' : ℂ) / 2) := by
    refine hinj (hball _ hTu) (hball _ hTv) ?_
    rw [← weberZ_eq_weberZR, ← weberZ_eq_weberZR, hu', hv', huv]
  obtain ⟨n, hn⟩ : ∃ n : ℤ, ((u' : ℂ) - v') / 2 = n := by
    refine exists_int_of_qOf_eq_one ?_
    have h1 := qOf_add (((u' : ℂ) - v') / 2) ((v' : ℂ) / 2)
    rw [show ((u' : ℂ) - v') / 2 + (v' : ℂ) / 2 = (u' : ℂ) / 2 by ring, heq] at h1
    have h2 := qOf_ne_zero ((v' : ℂ) / 2)
    exact (mul_eq_right₀ h2).1 h1.symm
  have hT2 : ModularGroup.T ^ (2 * (-n)) • u' = v' := by
    apply UpperHalfPlane.ext
    rw [ModularGroup.coe_T_zpow_smul_eq]
    push_cast
    linear_combination (2 : ℂ) * hn
  refine ⟨γ₂⁻¹ * (ModularGroup.T ^ (2 * (-n)) * γ₁),
    thetaGroup.mul_mem (thetaGroup.inv_mem hγ₂)
      (thetaGroup.mul_mem (T_zpow_two_mul_mem_thetaGroup _) hγ₁), ?_⟩
  rw [mul_smul, mul_smul, hT2, inv_smul_smul]

/-- `Z` is not constant. -/
lemma weberZ_nonconst : ∃ u v : ℍ, weberZ u ≠ weberZ v := by
  have hπ := Real.pi_gt_three
  refine ⟨UpperHalfPlane.I, ⟨100 * Complex.I, by simp⟩, fun h ↦ ?_⟩
  have hI : weberZ ((UpperHalfPlane.I : ℍ) : ℂ) = 1 / 64 := by
    rw [UpperHalfPlane.coe_I, weberZ, weberF_I_pow, one_div]
  have hb := norm_weberZ_le (u := 100 * Complex.I) (by simp)
  rw [UpperHalfPlane.coe_mk] at h
  rw [← h, hI] at hb
  have h1 : Real.exp 48 * Real.exp (-(π * (100 * Complex.I).im)) ≤ (100 * π - 48)⁻¹ := by
    rw [← Real.exp_add]
    refine le_trans (le_of_eq ?_) (exp_neg_le_inv (by linarith))
    congr 1; simp; ring
  have h2 : (100 * π - 48)⁻¹ < ‖(1 / 64 : ℂ)‖ := by
    rw [show ‖(1 / 64 : ℂ)‖ = 1 / 64 by norm_num, inv_lt_comm₀ (by linarith) (by norm_num)]
    linarith
  linarith

/-! ### The Hauptmodul property -/

/-- **Fibres of `Z`**: `Z u = Z v` iff `u`, `v` are `Γ_θ`-equivalent. -/
theorem weberZ_fiber (u v : ℍ) :
    weberZ u = weberZ v ↔ ∃ γ ∈ thetaGroup, γ • u = v := by
  constructor
  · exact fiber_eq_orbit_of_proper analyticOnNhd_weberZ weberZ_smul_thetaGroup weberZ_nonconst
      weberZ_proper weberZ_small u v
  · rintro ⟨γ, hγ, rfl⟩
    exact (weberZ_smul_thetaGroup γ hγ u).symm

/-- **`Z` takes every value `c ≠ 0`.** -/
theorem weberZ_surjective {c : ℂ} (hc : c ≠ 0) : ∃ u : ℍ, weberZ u = c :=
  surjective_of_proper analyticOnNhd_weberZ (fun u ↦ weberZ_ne_zero u.2)
    weberZ_smul_thetaGroup weberZ_nonconst weberZ_proper c hc

lemma image_weberZ : weberZ '' {u : ℂ | 0 < u.im} = {0}ᶜ := by
  ext c
  constructor
  · rintro ⟨u, hu, rfl⟩; exact weberZ_ne_zero hu
  · intro hc
    obtain ⟨u, hu⟩ := weberZ_surjective hc
    exact ⟨u, u.2, hu⟩

/-- **Invariant functions are functions of `Z`**: a holomorphic `F` on the upper half-plane with
`F(u + 2) = F(u)` and `F(−1/u) = F(u)` is `E ∘ Z` with `E` holomorphic on `ℂ ∖ {0}`. -/
theorem exists_comp_weberZ {F : ℂ → ℂ} (hF : DifferentiableOn ℂ F {u : ℂ | 0 < u.im})
    (h2 : ∀ u : ℂ, 0 < u.im → F (u + 2) = F u) (hS : ∀ u : ℂ, 0 < u.im → F (-1 / u) = F u) :
    ∃ E : ℂ → ℂ, DifferentiableOn ℂ E {0}ᶜ ∧ ∀ u : ℂ, 0 < u.im → F u = E (weberZ u) := by
  obtain ⟨a, b, hab⟩ := weberZ_nonconst
  obtain ⟨E, hE, hFE⟩ := exists_differentiableOn_comp_of_fiber isOpen_upperHalfPlaneSet
    isPreconnected_upperHalfPlaneSet analyticOnNhd_weberZ hF ⟨a, a.2, b, b.2, hab⟩
    (fun x hx y hy hxy ↦ by
      obtain ⟨γ, hγ, hγxy⟩ := (weberZ_fiber ⟨x, hx⟩ ⟨y, hy⟩).1 hxy
      have := smul_thetaGroup_of h2 hS γ hγ ⟨x, hx⟩
      rw [hγxy] at this
      exact this.symm)
  rw [image_weberZ] at hE
  exact ⟨E, hE, hFE⟩

/-- **With a power series at `i∞`, `E` is entire**: if moreover `F(u) = f(e^{πiu})` for
`Im u > T`, with `f` holomorphic on a disc `|r| < ρ`, then `F = E ∘ Z` with `E` entire. -/
theorem exists_entire_comp_weberZ {F : ℂ → ℂ} (hF : DifferentiableOn ℂ F {u : ℂ | 0 < u.im})
    (h2 : ∀ u : ℂ, 0 < u.im → F (u + 2) = F u) (hS : ∀ u : ℂ, 0 < u.im → F (-1 / u) = F u)
    {f : ℂ → ℂ} {ρ T : ℝ} (hρ : 0 < ρ) (hf : DifferentiableOn ℂ f (ball 0 ρ))
    (hFf : ∀ u : ℂ, T < u.im → F u = f (cexp (π * I * u))) :
    ∃ E : ℂ → ℂ, Differentiable ℂ E ∧ ∀ u : ℂ, 0 < u.im → F u = E (weberZ u) := by
  have hπ := Real.pi_gt_three
  obtain ⟨E₀, hE₀, hFE₀⟩ := exists_comp_weberZ hF h2 hS
  set E := Function.update E₀ 0 (f 0)
  have hEE : ∀ c, c ≠ 0 → E c = E₀ c := fun c hc ↦ Function.update_of_ne hc _ _
  have hFE : ∀ u : ℂ, 0 < u.im → F u = E (weberZ u) := fun u hu ↦ by
    rw [hEE _ (weberZ_ne_zero hu)]; exact hFE₀ u hu
  refine ⟨E, ?_, hFE⟩
  have hoff : DifferentiableOn ℂ E (univ \ {0}) := by
    intro c hc
    have hc0 : c ≠ 0 := hc.2
    have : E =ᶠ[𝓝 c] E₀ := by
      filter_upwards [isOpen_compl_singleton.mem_nhds hc0] with c' hc' using hEE c' hc'
    exact ((hE₀.differentiableAt (isOpen_compl_singleton.mem_nhds hc0)).congr_of_eventuallyEq
      this).differentiableWithinAt
  have hcont : ContinuousAt E 0 := by
    have hE0 : E 0 = f 0 := Function.update_self _ _ _
    intro W hW
    rw [hE0] at hW
    have hfc : ContinuousAt f 0 := (hf.differentiableAt (ball_mem_nhds 0 hρ)).continuousAt
    obtain ⟨η, hη, hηW⟩ := Metric.mem_nhds_iff.1 (hfc hW)
    set T' : ℝ := max T 0 + 1 + 1 / η with hT'
    obtain ⟨ε, hε, hTε⟩ := exists_im_gt_of_norm_weberZ_lt T'
    change E ⁻¹' W ∈ 𝓝 0
    refine mem_of_superset (ball_mem_nhds 0 hε) fun c hc ↦ ?_
    rcases eq_or_ne c 0 with rfl | hc0
    · change E 0 ∈ W
      rw [hE0]; exact mem_of_mem_nhds hW
    obtain ⟨u, rfl⟩ := weberZ_surjective hc0
    obtain ⟨γ, hγ, hre, hn⟩ := exists_smul_mem_thetaDomain u
    set z := γ • u
    have hzZ : weberZ (z : ℂ) = weberZ u := weberZ_smul_thetaGroup γ hγ u
    have hzT : T' < z.im := hTε z z.2 hre hn (by rw [hzZ]; simpa using hc)
    change E (weberZ u) ∈ W
    rw [← hzZ, ← hFE z z.2, hFf z (by
      have : T' ≥ T + 1 := by
        have := le_max_left T 0; have : 0 ≤ 1 / η := by positivity
        rw [hT']; linarith
      exact (show T < z.im by linarith))]
    apply hηW
    rw [mem_ball_zero_iff, Complex.norm_exp]
    have hz0 : 0 < z.im := z.2
    have hre' : (π * I * (z : ℂ)).re = -(π * z.im) := by simp
    rw [hre']
    calc Real.exp (-(π * z.im)) ≤ (π * z.im)⁻¹ := exp_neg_le_inv (by positivity)
      _ < η := by
          rw [inv_lt_comm₀ (by positivity) hη]
          have h1 : 1 / η < z.im := by
            have := le_max_right T 0; rw [hT'] at hzT; linarith
          rw [one_div] at h1
          nlinarith
  have := (Complex.differentiableOn_compl_singleton_and_continuousAt_iff
    (Filter.univ_mem (f := 𝓝 (0 : ℂ)))).1 ⟨hoff, hcont⟩
  exact fun c ↦ this.differentiableAt Filter.univ_mem

end QSeries.Modular
