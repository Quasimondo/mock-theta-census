module

public import MockTheta.N76IP289a
public import MockTheta.N76JP292b
public import MockTheta.N76GP293
import Mathlib.Tactic

/-!
# v228 Lemma P294, part 1: bounds for `𝔐` near `H` and on `𝔏`

Setting: `τ = ρe^{iφ}`, `0 < ρ ≤ 1/2`, `π/12 ≤ φ < π/2`, `θ = π/12`, `e = e^{iθ}`
(`n76_gp_eth`); `𝔏 = {−π/6 + λe}` in the variable `u` (`û = u + π/2 = π/3 + λe`), `H` the line
`Im u = Re τ/2`, `P = −π/6 + λ_P·e` their crossing point (`n76_lp_P`).

* `n76_lp_Mt_diffOn`: the filled-in `𝔐` (`n76_Mt`) is holomorphic on `{A_θ(û) < 2π}`
  (the poles have `A_θ(û) ≥ 2π`, `n76_lp_A_ge`).
* `n76_lp_MG`: on `S^θ`, `n76_Mt` is the product of Lemma P292 (b) (`n76_lp_G`).
* `n76_lp_Lbound`: on `𝔏`, `‖G‖ ≤ K·e^{−0.05|λ|/ρ}` (Lemmas P292 (c), P293).
* `n76_lp_S1`: on `Σ₁ = P + ℝ₊ + ℝ₊e`, `‖𝔐(P + a + ce)‖ ≤ C·e^{−(a+c)}` (the Gaussian factor).
* `n76_lp_Hleft`: on the left half of `H`, `‖𝔐(P − r)‖ ≤ C·e^{−r}` (the bound of
  `n76_gc_Hleft` without the factor `1/|z̃₀|`).
-/

@[expose] public section

open Complex MeasureTheory Set Filter Topology
open scoped Real

noncomputable section

namespace MockTheta.N76

open MockTheta.V210 MockTheta.N48 MockTheta.N52 MockTheta.N69 MockTheta.V189 QSeries.Analytic

/-! ### Definitions -/

/-- `λ_P = ρcos φ/(2 sin θ)`, `θ = π/12`: the parameter of the crossing point of `H` and `𝔏`. -/
def n76_lp_lP (ρ φ : ℝ) : ℝ := ρ * Real.cos φ / (2 * Real.sin (π / 12))

/-- The crossing point `P = −π/6 + λ_P·e^{iθ}` of `H` and `𝔏`. -/
def n76_lp_P (ρ φ : ℝ) : ℂ := -(π / 6 : ℂ) + (n76_lp_lP ρ φ : ℂ) * n76_gp_eth

/-- The product of Lemma P292 (b) for `θ = π/12`: `e^{iu/2}(1 − z)^{−1/2}𝔅_θ(û)e^{Φ(u)/τ}`. -/
def n76_lp_G (ρ φ : ℝ) (u : ℂ) : ℂ :=
  cexp (I * u / 2) * n76_sq (u + π / 2) * n48_fB (ρ * cexp (φ * I)) (π / 12) (u + π / 2) *
    cexp (n76_gp_Phi u / (ρ * cexp (φ * I)))

lemma n76_lp_eth : n76_gp_eth = cexp (((π / 12 : ℝ) : ℂ) * I) := rfl

lemma n76_lp_sin12 : 0 < Real.sin (π / 12) := n76_gp_sin_pos

lemma n76_lp_cos12 : 0 < Real.cos (π / 12) :=
  Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩

lemma n76_lp_lP_sin (ρ φ : ℝ) : n76_lp_lP ρ φ * Real.sin (π / 12) = ρ * Real.cos φ / 2 := by
  rw [n76_lp_lP]; field_simp [n76_lp_sin12.ne']

lemma n76_lp_lP_nonneg {ρ φ : ℝ} (hρ : 0 < ρ) (hc : 0 < Real.cos φ) : 0 ≤ n76_lp_lP ρ φ := by
  rw [n76_lp_lP]; have := n76_lp_sin12; positivity

lemma n76_lp_lP_le {ρ φ : ℝ} (hρ : 0 < ρ) (hρ2 : ρ ≤ 1 / 2) : n76_lp_lP ρ φ ≤ 1 := by
  rw [n76_lp_lP, div_le_one (by have := n76_lp_sin12; positivity)]
  have := n76_gp_sin12_ge
  have := Real.cos_le_one φ
  nlinarith

lemma n76_lp_P_eq (ρ φ : ℝ) :
    n76_lp_P ρ φ = ((-(π / 6) : ℝ) : ℂ) + (n76_lp_lP ρ φ : ℂ) * cexp (((π / 12 : ℝ) : ℂ) * I) := by
  rw [n76_lp_P, n76_lp_eth]; push_cast; ring

lemma n76_lp_P_im (ρ φ : ℝ) : (n76_lp_P ρ φ).im = ρ * Real.cos φ / 2 := by
  rw [n76_lp_P_eq, n76_gc_xy_im, n76_lp_lP_sin]

/-- `A_ψ(x + re^{iϑ}) = A_ψ(x) + r·sin(ψ − ϑ)/sin ψ`. -/
lemma n76_lp_A_polar {ψ : ℝ} (hs : 0 < Real.sin ψ) (x : ℂ) (r ϑ : ℝ) :
    n52_rot_A ψ (x + r * cexp (ϑ * I)) = n52_rot_A ψ x + r * (Real.sin (ψ - ϑ) / Real.sin ψ) := by
  rw [n52_rot_A, n52_rot_A]
  simp only [add_re, add_im, re_ofReal_mul, im_ofReal_mul, exp_ofReal_mul_I_re,
    exp_ofReal_mul_I_im]
  rw [Real.sin_sub]; field_simp; ring

/-! ### Holomorphy of `n76_Mt` -/

/-- The poles `û = 2πk − 2jτi`, `k ≥ 1`, satisfy `A_θ(û) ≥ 2π` for `0 < θ ≤ π/2`. -/
lemma n76_lp_A_ge {ρ φ θ : ℝ} (hρ : 0 < ρ) (hc : 0 < Real.cos φ) (hsφ : 0 ≤ Real.sin φ)
    (hθ0 : 0 < θ) (hθ1 : θ ≤ π / 2) {u : ℂ} (hu : n76_ia_pole (ρ * cexp (φ * I)) u) :
    2 * π ≤ n52_rot_A θ (u + π / 2) := by
  obtain ⟨k, j, hk, hku⟩ := hu
  have hs : 0 < Real.sin θ := Real.sin_pos_of_pos_of_lt_pi hθ0 (by linarith [Real.pi_pos])
  have hcθ : 0 ≤ Real.cos θ := Real.cos_nonneg_of_mem_Icc ⟨by linarith, hθ1⟩
  rw [hku, n52_rot_A]
  have hre : (2 * π * (k : ℂ) - 2 * (j : ℂ) * (ρ * cexp (φ * I)) * I).re =
      2 * π * k + 2 * j * ρ * Real.sin φ := by
    rw [n76_gc_eexp]
    simp only [mul_re, mul_im, ofReal_re, ofReal_im, I_re, I_im, sub_re, sub_im, add_re, add_im,
      re_ofNat, im_ofNat, natCast_re, natCast_im, intCast_re, intCast_im]
    ring
  have him : (2 * π * (k : ℂ) - 2 * (j : ℂ) * (ρ * cexp (φ * I)) * I).im =
      -(2 * j * ρ * Real.cos φ) := by
    rw [n76_gc_eexp]
    simp only [mul_re, mul_im, ofReal_re, ofReal_im, I_re, I_im, sub_re, sub_im, add_re, add_im,
      re_ofNat, im_ofNat, natCast_re, natCast_im, intCast_re, intCast_im]
    ring
  rw [hre, him]
  have hk' : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have h1 : 0 ≤ 2 * (j : ℝ) * ρ * Real.sin φ := by positivity
  have h2 : 0 ≤ 2 * (j : ℝ) * ρ * Real.cos φ * Real.cos θ / Real.sin θ := by positivity
  have hpi := Real.pi_pos
  have e : -(2 * (j : ℝ) * ρ * Real.cos φ) * Real.cos θ / Real.sin θ =
    -(2 * (j : ℝ) * ρ * Real.cos φ * Real.cos θ / Real.sin θ) := by ring
  rw [e]
  nlinarith

lemma n76_lp_isOpen : IsOpen {u : ℂ | n52_rot_A (π / 12) (u + π / 2) < 2 * π} :=
  isOpen_lt (by unfold n52_rot_A; fun_prop) continuous_const

/-- `n76_Mt τ` is holomorphic on `{A_θ(û) < 2π}`, `θ = π/12`. -/
lemma n76_lp_Mt_diffOn {ρ φ : ℝ} (hρ : 0 < ρ) (hφ1 : π / 12 ≤ φ) (hφ2 : φ < π / 2) :
    DifferentiableOn ℂ (n76_Mt (ρ * cexp (φ * I)))
      {u : ℂ | n52_rot_A (π / 12) (u + π / 2) < 2 * π} := by
  have hpi := Real.pi_pos
  have hc : 0 < Real.cos φ := Real.cos_pos_of_mem_Ioo ⟨by linarith, hφ2⟩
  have hs : 0 ≤ Real.sin φ := Real.sin_nonneg_of_nonneg_of_le_pi (by linarith) (by linarith)
  have hτr : 0 < (ρ * cexp (φ * I) : ℂ).re := by rw [n76_gc_tau_re rfl]; positivity
  intro u hu
  refine ((n76_P289a hτr).2.2.1 u fun hp ↦ ?_).2.1.differentiableAt.differentiableWithinAt
  have := n76_lp_A_ge (θ := π / 12) hρ hc hs (by positivity) (by linarith) hp
  simp only [mem_ofPred_eq] at hu
  linarith

lemma n76_lp_Mt_eq {ρ φ : ℝ} (hρ : 0 < ρ) (hc : 0 < Real.cos φ) {u : ℂ}
    (hz : qPochhammerInf (I * cexp (I * u)) (cexp (-2 * (ρ * cexp (φ * I)))) ≠ 0) :
    n76_Mt (ρ * cexp (φ * I)) u = n76_M (ρ * cexp (φ * I)) u := by
  have hτr : 0 < (ρ * cexp (φ * I) : ℂ).re := by rw [n76_gc_tau_re rfl]; positivity
  exact ((n76_P289a hτr).2.2.2 u hz).2

/-- `𝔐` is holomorphic on `Im u > 0`. -/
lemma n76_lp_M_diff {ρ φ : ℝ} (hρ : 0 < ρ) (hc : 0 < Real.cos φ) {u : ℂ} (hu : 0 < u.im) :
    DifferentiableAt ℂ (n76_M (ρ * cexp (φ * I))) u := by
  rw [n76_ia_M_eq]
  exact ((n76_ia_zt_diff _).differentiableAt).mul (n76_gc_N_diff hρ hc rfl hu)

/-! ### `n76_Mt = G` on `S^θ` -/

/-- The identity theorem: `n76_Mt τ` is the product `G` of Lemma P292 (b) on `S^θ`. -/
theorem n76_lp_MG {ρ φ : ℝ} (hρ : 0 < ρ) (hφ1 : π / 12 ≤ φ) (hφ2 : φ < π / 2) :
    ∀ u : ℂ, u + π / 2 ∈ n76_Sphi (π / 12) → n76_Mt (ρ * cexp (φ * I)) u = n76_lp_G ρ φ u := by
  have hpi := Real.pi_pos
  have hs : 0 < Real.sin (π / 12) := n76_lp_sin12
  have hc : 0 < Real.cos φ := Real.cos_pos_of_mem_Ioo ⟨by linarith, hφ2⟩
  have h292 := n76_jb_P292b hρ (by positivity : (0 : ℝ) < π / 12) hφ1 hφ2
  set S : Set ℂ := (fun u : ℂ ↦ u + π / 2) ⁻¹' n76_Sphi (π / 12)
  have hSo : IsOpen S := n76_S_open_convex.1.preimage (by fun_prop)
  have hSc : Convex ℝ S := n76_S_open_convex.2.translate_preimage_left _
  have hGd : DifferentiableOn ℂ (n76_lp_G ρ φ) S := fun u hu ↦ by
    have hu' : u + π / 2 ∈ n76_Sphi (π / 12) := hu
    have hnh := n76_S_open_convex.1.mem_nhds hu'
    have h1 : DifferentiableAt ℂ (fun v : ℂ ↦ n76_sq (v + π / 2)) u :=
      (n76_sq_diff.differentiableAt hnh).comp (f := fun v : ℂ ↦ v + π / 2) u (by fun_prop)
    have h2 : DifferentiableAt ℂ
        (fun v : ℂ ↦ n48_fB (ρ * cexp (φ * I)) (π / 12) (v + π / 2)) u :=
      (h292.1.differentiableAt hnh).comp (f := fun v : ℂ ↦ v + π / 2) u (by fun_prop)
    have h3 : DifferentiableAt ℂ n76_gp_Phi u := by
      have hL : DifferentiableAt ℂ (fun v : ℂ ↦ n69_f_L (v + π / 2)) u :=
        (n76_L_diff.differentiableAt hnh).comp (f := fun v : ℂ ↦ v + π / 2) u (by fun_prop)
      unfold n76_gp_Phi
      exact ((by fun_prop : DifferentiableAt ℂ (fun v : ℂ ↦ -v ^ 2 / 2) u).add
        (hL.div_const 2))
    unfold n76_lp_G
    exact (((by fun_prop : DifferentiableAt ℂ (fun v : ℂ ↦ cexp (I * v / 2)) u).mul h1).mul
      h2 |>.mul (h3.div_const _).cexp).differentiableWithinAt
  have hFd : DifferentiableOn ℂ (n76_Mt (ρ * cexp (φ * I))) S := by
    refine (n76_lp_Mt_diffOn hρ hφ1 hφ2).mono fun u hu ↦ ?_
    have : u + π / 2 ∈ n76_Sphi (π / 12) := hu
    exact this.2
  set u₀ : ℂ := ((-(π / 6)) : ℝ) + (1 : ℝ) * cexp (((π / 12 : ℝ) : ℂ) * I)
  have hu₀ : u₀ + π / 2 = ((π / 3 : ℝ) : ℂ) + (1 : ℝ) * cexp (((π / 12 : ℝ) : ℂ) * I) := by
    simp only [u₀]; push_cast; ring
  have hu₀S : u₀ ∈ S := by
    change u₀ + π / 2 ∈ n76_Sphi (π / 12)
    rw [hu₀]
    refine ⟨?_, ?_⟩ <;> rw [n76_gc_A_xy hs] <;> linarith
  have hu₀im : 0 < u₀.im := by
    simp only [u₀]; rw [n76_gc_xy_im]; linarith
  have hev : n76_Mt (ρ * cexp (φ * I)) =ᶠ[𝓝 u₀] n76_lp_G ρ φ := by
    have hU : S ∩ {u : ℂ | 0 < u.im} ∈ 𝓝 u₀ :=
      (hSo.inter (isOpen_lt continuous_const continuous_im)).mem_nhds ⟨hu₀S, hu₀im⟩
    filter_upwards [hU] with u hu
    have hz := n76_gc_zQ_pos hρ hc rfl hu.2
    rw [n76_lp_Mt_eq hρ hc hz]
    exact h292.2.2.2.2.2.2 u hu.1 hz
  have := (hFd.analyticOnNhd hSo).eqOn_of_preconnected_of_eventuallyEq
    (hGd.analyticOnNhd hSo) hSc.isPreconnected hu₀S hev
  exact fun u hu ↦ this hu

/-! ### The line `𝔏` -/

/-- The line `𝔏̂ = π/3 + e^{iθ}ℝ` keeps the distance `(π/3)·sin θ` from `2πℤ`. -/
lemma n76_lp_line {ℓ : ℝ} (hℓ : ℓ ≤ π / 3 * Real.sin (π / 12)) (l : ℝ) :
    n48_fLine ℓ (π / 12) (π / 3 + l * cexp (((π / 12 : ℝ) : ℂ) * I)) := by
  intro x k
  have hpi := Real.pi_pos
  have hs := n76_lp_sin12
  have h := n52_rot_dist hs (π / 3 + l * cexp (((π / 12 : ℝ) : ℂ) * I) +
    x * cexp (((π / 12 : ℝ) : ℂ) * I)) k
  have hA : n52_rot_A (π / 12) (π / 3 + l * cexp (((π / 12 : ℝ) : ℂ) * I) +
      x * cexp (((π / 12 : ℝ) : ℂ) * I)) = π / 3 := by
    have := n52_rot_A_add hs.ne' (π / 3 : ℂ) 0 (l + x)
    simp only [ofReal_zero, add_zero] at this
    rw [show (π / 3 + l * cexp (((π / 12 : ℝ) : ℂ) * I) + x * cexp (((π / 12 : ℝ) : ℂ) * I) : ℂ) =
      π / 3 + ((l + x : ℝ) : ℂ) * cexp (((π / 12 : ℝ) : ℂ) * I) by push_cast; ring, this]
    simp [n52_rot_A]
  rw [hA] at h
  have hk : π / 3 ≤ |π / 3 - 2 * π * k| := by
    rcases le_or_gt k 0 with hk | hk
    · have : (k : ℝ) ≤ 0 := by exact_mod_cast hk
      rw [abs_of_nonneg (by nlinarith)]; nlinarith
    · have : (1 : ℝ) ≤ k := by exact_mod_cast hk
      rw [abs_of_nonpos (by nlinarith)]; nlinarith
  calc ℓ ≤ π / 3 * Real.sin (π / 12) := hℓ
    _ ≤ Real.sin (π / 12) * |π / 3 - 2 * π * k| := by nlinarith
    _ ≤ _ := h

/-- The constant `ℓ₀ = (π/3)·sin(π/12)`. -/
def n76_lp_l0 : ℝ := π / 3 * Real.sin (π / 12)

lemma n76_lp_l0_pos : 0 < n76_lp_l0 := by
  have := n76_lp_sin12; have := Real.pi_pos; unfold n76_lp_l0; positivity

/-- On `𝔏`: `|𝔞| ≤ m_ℓ^{−1/2}` and `|𝔅_θ − 1| ≤ (2c_ℓ/a)e^{2c_ℓ/a}`, `a = cos(φ − θ)/ρ`. -/
theorem n76_lp_amp {ρ φ : ℝ} (hρ : 0 < ρ) (hφ1 : π / 12 ≤ φ) (hφ2 : φ < π / 2) (l : ℝ) :
    ‖cexp (I * ((π / 3 + l * n76_gp_eth) - π / 2) / 2) * n76_sq (π / 3 + l * n76_gp_eth)‖ ≤
      n48_fm n76_lp_l0 ^ (-1 / 2 : ℝ) ∧
    ‖n48_fB (ρ * cexp (φ * I)) (π / 12) (π / 3 + l * n76_gp_eth) - 1‖ ≤
      2 * n48_fcl n76_lp_l0 / (Real.cos (φ - π / 12) / ρ) *
        Real.exp (2 * n48_fcl n76_lp_l0 / (Real.cos (φ - π / 12) / ρ)) := by
  have hpi := Real.pi_pos
  have hL := n76_lp_line (le_refl n76_lp_l0) l
  rw [← n76_lp_eth] at hL
  have ha : (cexp (((π / 12 : ℝ) : ℂ) * I) / (ρ * cexp (φ * I))).re =
      Real.cos (φ - π / 12) / ρ := n76_re_exp_div hρ φ (π / 12)
  have ha0 : 0 < Real.cos (φ - π / 12) / ρ :=
    div_pos (Real.cos_pos_of_mem_Ioo ⟨by linarith, by linarith⟩) hρ
  refine ⟨n76_amp_le n76_lp_l0_pos fun k ↦ by simpa using hL 0 k, ?_⟩
  have h := (n76_P292c n76_lp_l0_pos (τ := ρ * cexp (φ * I)) (θ := π / 12) (by rw [ha]; exact ha0)
    hL).2
  rw [ha] at h
  exact h

lemma n76_lp_min_ge (l : ℝ) : 0.05 * |l| - 0.0125 ≤ 0.05 * min (l ^ 2) |l| := by
  have := n76_gc_min_ge l; linarith

/-- **`𝔏`**: `‖G(−π/6 + λe)‖ ≤ K·e^{−0.05|λ|/ρ}` (Lemmas P292 (c), P293). -/
theorem n76_lp_Lbound {ρ φ : ℝ} (hρ : 0 < ρ) (hφ1 : π / 12 ≤ φ) (hφ2 : φ < π / 2) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ l : ℝ,
      ‖n76_lp_G ρ φ (-(π / 6) + l * n76_gp_eth)‖ ≤ K * Real.exp (-(0.05 / ρ * |l|)) := by
  have hpi := Real.pi_pos
  set Ca := n48_fm n76_lp_l0 ^ (-1 / 2 : ℝ)
  set a := Real.cos (φ - π / 12) / ρ
  set Cb := 2 * n48_fcl n76_lp_l0 / a * Real.exp (2 * n48_fcl n76_lp_l0 / a)
  set R₀ := (cexp (-(φ * I)) * n76_gp_Phi (-(π / 6))).re
  have hCa : 0 ≤ Ca := Real.rpow_nonneg (n48_fm_pos n76_lp_l0_pos).le _
  have hCb : 0 ≤ Cb := (norm_nonneg _).trans (n76_lp_amp hρ hφ1 hφ2 0).2
  refine ⟨Ca * (1 + Cb) * Real.exp ((R₀ + 0.0125) / ρ), by positivity, fun l ↦ ?_⟩
  obtain ⟨hA, hB⟩ := n76_lp_amp hρ hφ1 hφ2 l
  have hh := n76_gp_P293 hφ1 hφ2.le l
  set w := π / 3 + l * n76_gp_eth
  have e1 : (-(π / 6) + l * n76_gp_eth : ℂ) + π / 2 = w := by simp only [w]; ring
  have e2 : I * (-(π / 6) + l * n76_gp_eth : ℂ) / 2 = I * (w - π / 2) / 2 := by
    simp only [w]; ring
  rw [n76_lp_G, e1, e2]
  have hB' : ‖n48_fB (ρ * cexp (φ * I)) (π / 12) w - 1‖ ≤ Cb := hB
  have hBn : ‖n48_fB (ρ * cexp (φ * I)) (π / 12) w‖ ≤ 1 + Cb := by
    have := norm_sub_norm_le (n48_fB (ρ * cexp (φ * I)) (π / 12) w) 1
    rw [norm_one] at this; linarith
  have hE : ‖cexp (n76_gp_Phi (-(π / 6) + l * n76_gp_eth) / (ρ * cexp (φ * I)))‖ ≤
      Real.exp ((R₀ + 0.0125) / ρ) * Real.exp (-(0.05 / ρ * |l|)) := by
    rw [norm_exp, ← Real.exp_add]
    refine Real.exp_le_exp.2 ?_
    have e3 : n76_gp_Phi (-(π / 6) + l * n76_gp_eth) / (ρ * cexp (φ * I)) =
        ((1 / ρ : ℝ) : ℂ) * (cexp (-(φ * I)) * n76_gp_Phi (-(π / 6) + l * n76_gp_eth)) := by
      rw [Complex.exp_neg]; push_cast; field_simp
    have e4 : (cexp (-(φ * I)) * n76_gp_Phi (-(π / 6) + l * n76_gp_eth)).re =
        R₀ - n76_gp_h φ l := by
      rw [n76_gp_h, n76_gp_f, mul_sub, sub_re]; ring
    rw [e3, re_ofReal_mul, e4]
    have := n76_lp_min_ge l
    have h5 : 0.05 * |l| - 0.0125 ≤ n76_gp_h φ l := by linarith
    rw [show 1 / ρ * (R₀ - n76_gp_h φ l) = (R₀ - n76_gp_h φ l) / ρ by ring,
      show (R₀ + 0.0125) / ρ + -(0.05 / ρ * |l|) = (R₀ + 0.0125 - 0.05 * |l|) / ρ by ring]
    exact div_le_div_of_nonneg_right (by linarith) hρ.le
  calc ‖cexp (I * (w - π / 2) / 2) * n76_sq w * n48_fB (ρ * cexp (φ * I)) (π / 12) w *
        cexp (n76_gp_Phi (-(π / 6) + l * n76_gp_eth) / (ρ * cexp (φ * I)))‖
      = ‖cexp (I * (w - π / 2) / 2) * n76_sq w‖ * ‖n48_fB (ρ * cexp (φ * I)) (π / 12) w‖ *
        ‖cexp (n76_gp_Phi (-(π / 6) + l * n76_gp_eth) / (ρ * cexp (φ * I)))‖ := by
        rw [norm_mul, norm_mul]
    _ ≤ Ca * (1 + Cb) * (Real.exp ((R₀ + 0.0125) / ρ) * Real.exp (-(0.05 / ρ * |l|))) := by
        gcongr
    _ = _ := by ring

/-! ### The factorwise bound for `𝔐` -/

/-- **The factorwise bound** for `𝔐`. -/
lemma n76_lp_master {τ : ℂ} (hτr : 0 < τ.re) (u : ℂ) :
    ‖n76_M τ u‖ ≤ ‖cexp (-u ^ 2 / (2 * τ))‖ * ‖cexp (I * u / 2)‖ /
      ‖qPochhammerInf (I * cexp (I * u)) (cexp (-2 * τ))‖ *
      n76_gc_Bp τ (Real.log ‖n76_zt τ u‖) := by
  unfold n76_M n76_ic
  rw [norm_mul, norm_div, norm_mul]
  have hp := norm_qPochhammerInf_le_logPos (v := n76_zt τ u) (n76_gc_p2_ne τ)
    (n76_norm_p2_lt hτr)
  gcongr
  exact hp

/-! ### The sector `Σ₁` -/

/-- `Re(v²/τ)·ρ` for `v = a + ce^{iθ}`. -/
lemma n76_lp_sq_re {ρ φ : ℝ} (hρ : 0 < ρ) (a c : ℝ) :
    ((((a : ℂ) + c * cexp (((π / 12 : ℝ) : ℂ) * I)) ^ 2) / (ρ * cexp (φ * I))).re =
      (a ^ 2 * Real.cos φ + 2 * a * c * Real.cos (φ - π / 12) +
        c ^ 2 * Real.cos (φ - 2 * (π / 12))) / ρ := by
  rw [n76_gc_re_div hρ rfl, pow_two, mul_re, mul_im, n76_gc_xy_re, n76_gc_xy_im]
  congr 1
  rw [Real.cos_sub, Real.cos_sub, Real.cos_two_mul, Real.sin_two_mul]
  linear_combination (-(c ^ 2 * Real.cos φ)) * Real.sin_sq_add_cos_sq (π / 12)

/-- **`Σ₁`**: `‖𝔐(P + a + ce)‖ ≤ C·e^{−(a+c)}` for `a, c ≥ 0`. -/
theorem n76_lp_S1 {ρ φ : ℝ} (hρ : 0 < ρ) (hφ1 : π / 12 ≤ φ) (hφ2 : φ < π / 2) :
    ∃ C : ℝ, ∀ a c : ℝ, 0 ≤ a → 0 ≤ c →
      ‖n76_M (ρ * cexp (φ * I)) (n76_lp_P ρ φ + a * 1 + c * n76_gp_eth)‖ ≤
        C * Real.exp (-(a + c)) := by
  set τ : ℂ := ρ * cexp (φ * I) with hτ
  have hpi := Real.pi_pos
  have hc : 0 < Real.cos φ := Real.cos_pos_of_mem_Ioo ⟨by linarith, hφ2⟩
  have hτr : 0 < τ.re := by rw [n76_gc_tau_re hτ]; positivity
  have hc1 : 0 < Real.cos (φ - π / 12) := Real.cos_pos_of_mem_Ioo ⟨by linarith, by linarith⟩
  have hc2 : 0 < Real.cos (φ - 2 * (π / 12)) :=
    Real.cos_pos_of_mem_Ioo ⟨by linarith, by linarith⟩
  set m := min (Real.cos φ) (Real.cos (φ - 2 * (π / 12)))
  have hm : 0 < m := lt_min hc hc2
  set P := n76_lp_P ρ φ
  set lP := n76_lp_lP ρ φ
  have hlP := n76_lp_lP_nonneg hρ hc
  set m1 := n76_gc_m1 ρ φ
  have hm1 : 0 < m1 := Real.exp_pos _
  set Lg := Real.log ‖n76_p2 τ‖⁻¹
  set Bc := 2 * Real.exp (1 / (1 - ‖n76_p2 τ‖)) * Real.exp (Lg / 8)
  set κ := m / (4 * ρ)
  have hκ : 0 < κ := by positivity
  set L := ‖P‖ / ρ
  refine ⟨Bc / m1 * Real.exp (‖P‖ ^ 2 / (2 * ρ)) * Real.exp ((L + 1) ^ 2 / (4 * κ)),
    fun a c ha hc0 ↦ ?_⟩
  set e := cexp (((π / 12 : ℝ) : ℂ) * I)
  set v : ℂ := (a : ℂ) + c * e
  set u := P + a * 1 + c * n76_gp_eth
  have hu : u = P + v := by simp only [u, v, e, n76_lp_eth]; ring
  have hu2 : u = ((-(π / 6) + a : ℝ) : ℂ) + ((lP + c : ℝ) : ℂ) * e := by
    simp only [u, P, n76_lp_P_eq, lP, e, n76_lp_eth]; push_cast; ring
  have him : u.im = (lP + c) * Real.sin (π / 12) := by rw [hu2, n76_gc_xy_im]
  have hy : ρ * Real.cos φ / 2 ≤ u.im := by
    rw [him, ← n76_lp_lP_sin ρ φ]; have := n76_lp_sin12; nlinarith
  refine (n76_lp_master hτr u).trans ?_
  -- the Gaussian
  have hnv : ‖v‖ ≤ a + c := by
    refine (norm_add_le _ _).trans ?_
    rw [norm_mul, Complex.norm_real, Complex.norm_real, norm_exp_ofReal_mul_I,
      Real.norm_of_nonneg ha, Real.norm_of_nonneg hc0, mul_one]
  have h1 : ‖cexp (-u ^ 2 / (2 * τ))‖ ≤
      Real.exp (‖P‖ ^ 2 / (2 * ρ) + (-(κ * (a + c) ^ 2) + L * (a + c))) := by
    rw [n76_gc_norm_gauss]
    refine Real.exp_le_exp.2 ?_
    have esp : u ^ 2 / τ = P ^ 2 / τ + 2 * P * v / τ + v ^ 2 / τ := by rw [hu]; ring
    have hv2 := n76_lp_sq_re (φ := φ) hρ a c
    have hv2' : (v ^ 2 / τ).re * ρ ≥ m * (a ^ 2 + c ^ 2) := by
      rw [hv2]
      have h3 : 0 ≤ 2 * a * c * Real.cos (φ - π / 12) := by positivity
      have h4 : m * a ^ 2 ≤ a ^ 2 * Real.cos φ := by
        have := min_le_left (Real.cos φ) (Real.cos (φ - 2 * (π / 12)))
        nlinarith [sq_nonneg a]
      have h5 : m * c ^ 2 ≤ c ^ 2 * Real.cos (φ - 2 * (π / 12)) := by
        have := min_le_right (Real.cos φ) (Real.cos (φ - 2 * (π / 12)))
        nlinarith [sq_nonneg c]
      rw [div_mul_cancel₀ _ hρ.ne']
      linarith
    have hP2 := n76_gc_abs_re_div hρ hτ (P ^ 2)
    have hPv := n76_gc_abs_re_div hρ hτ (2 * P * v)
    rw [norm_pow] at hP2
    have hPv' : ‖2 * P * v‖ ≤ 2 * ‖P‖ * (a + c) := by
      rw [norm_mul, norm_mul, Complex.norm_ofNat]; gcongr
    rw [esp, add_re, add_re]
    have hsq : (a + c) ^ 2 ≤ 2 * (a ^ 2 + c ^ 2) := by nlinarith [sq_nonneg (a - c)]
    have hv3 : m * (a + c) ^ 2 / (2 * ρ) ≤ (v ^ 2 / τ).re := by
      rw [div_le_iff₀ (by positivity)]; nlinarith
    have e5 : κ * (a + c) ^ 2 = m * (a + c) ^ 2 / (2 * ρ) / 2 := by simp only [κ]; field_simp; ring
    have e6 : L * (a + c) = 2 * ‖P‖ * (a + c) / ρ / 2 := by simp only [L]; field_simp
    have h7 : -(P ^ 2 / τ).re ≤ ‖P‖ ^ 2 / ρ := by linarith [neg_abs_le (P ^ 2 / τ).re]
    have h8 : -(2 * P * v / τ).re ≤ 2 * ‖P‖ * (a + c) / ρ := by
      have : ‖2 * P * v‖ / ρ ≤ 2 * ‖P‖ * (a + c) / ρ := by gcongr
      linarith [neg_abs_le (2 * P * v / τ).re]
    rw [e5, e6, show ‖P‖ ^ 2 / (2 * ρ) = ‖P‖ ^ 2 / ρ / 2 by ring]
    linarith
  have h2 : ‖cexp (I * u / 2)‖ ≤ 1 := by
    rw [n76_gc_norm_half]; exact Real.exp_le_one_iff.2 (by nlinarith)
  have h3 := n76_gc_zQ_low hρ hc hτ hy
  have hlx0 : Real.log ‖n76_zt τ u‖ ≤ 0 := by
    rw [n76_gc_log_zt, n76_gc_re_div hρ hτ]
    have e7 : u + π / 2 = ((π / 3 + a : ℝ) : ℂ) + ((lP + c : ℝ) : ℂ) * e := by
      rw [hu2]; push_cast; ring
    rw [e7, n76_gc_xy_re, n76_gc_xy_im]
    have hs := n76_lp_sin12
    have h9 : (π / 3 + a + (lP + c) * Real.cos (π / 12)) * Real.cos φ +
        (lP + c) * Real.sin (π / 12) * Real.sin φ =
        (π / 3 + a) * Real.cos φ + (lP + c) * Real.cos (φ - π / 12) := by
      rw [Real.cos_sub]; ring
    rw [h9]
    have : 0 ≤ ((π / 3 + a) * Real.cos φ + (lP + c) * Real.cos (φ - π / 12)) / ρ := by
      positivity
    nlinarith
  have h4 : n76_gc_Bp τ (Real.log ‖n76_zt τ u‖) = Bc := by
    rw [n76_gc_Bp, max_eq_right hlx0]; simp [Bc, Lg]
  rw [h4]
  have hq := n76_gc_quad (L := L) (s := a + c) hκ
  have hBc : 0 ≤ Bc := by positivity
  calc ‖cexp (-u ^ 2 / (2 * τ))‖ * ‖cexp (I * u / 2)‖ /
        ‖qPochhammerInf (I * cexp (I * u)) (cexp (-2 * τ))‖ * Bc
      ≤ Real.exp (‖P‖ ^ 2 / (2 * ρ) + (-(κ * (a + c) ^ 2) + L * (a + c))) * 1 / m1 * Bc := by
        gcongr
        exact h3
    _ ≤ Real.exp (‖P‖ ^ 2 / (2 * ρ) + ((L + 1) ^ 2 / (4 * κ) - (a + c))) * 1 / m1 * Bc := by
        gcongr
    _ = _ := by
        rw [sub_eq_add_neg, Real.exp_add, Real.exp_add]; field_simp

/-! ### The left half of `H` -/

/-- **The left half of `H`** at the point `P_φ` of `MockTheta.N76.n76_gc_P`:
`‖𝔐(P_φ − r)‖ ≤ C·e^{−r}` for `r ≥ 0`. -/
theorem n76_lp_Hleft0 {ρ φ : ℝ} (hρ : 0 < ρ) (hc : 0 < Real.cos φ) (hs : 0 < Real.sin φ) {τ : ℂ}
    (hτ : τ = ρ * cexp (φ * I)) :
    ∃ C : ℝ, ∀ r : ℝ, 0 ≤ r → ‖n76_M τ (n76_gc_P ρ φ + r * (-1))‖ ≤ C * Real.exp (-r) := by
  have hτr : 0 < τ.re := by rw [n76_gc_tau_re hτ]; positivity
  set C₀ := Real.cos φ
  set lP := n76_gc_lP ρ φ
  have hlP := n76_gc_lP_nonneg hρ hc hs
  set m1 := n76_gc_m1 ρ φ
  have hm1 : 0 < m1 := Real.exp_pos _
  set Lg := Real.log ‖n76_p2 τ‖⁻¹
  have hLg : Lg = 2 * π ^ 2 * C₀ / ρ := n76_gc_logp2 hρ hτ hc
  have hLg0 : 0 < Lg := by rw [hLg]; positivity
  set c' := 1 / 2 + Real.log 2 / Lg
  have hc' : 0 ≤ c' := by
    have := Real.log_nonneg (by norm_num : (1 : ℝ) ≤ 2); simp only [c']; positivity
  obtain ⟨D, hD⟩ := n76_gc_Hexp (C := C₀) (l := lP) (c' := c' + 1) hc hρ hlP (by linarith)
  set Bc := 2 * Real.exp (1 / (1 - ‖n76_p2 τ‖))
  refine ⟨1 / m1 * Bc * Real.exp (Lg / 8 + D + 7 * π / 6), fun r hr ↦ ?_⟩
  set x := 7 * π / 6 - r
  have hu : n76_gc_P ρ φ + r * (-1) = (x : ℂ) + lP * cexp (φ * I) := by
    simp only [n76_gc_P, x, lP]; push_cast; ring
  rw [hu]
  set u := (x : ℂ) + lP * cexp (φ * I)
  have him : u.im = ρ * C₀ / 2 := by rw [n76_gc_xy_im, n76_gc_lP_sin hs]
  refine (n76_lp_master hτr u).trans ?_
  have h1 : ‖cexp (-u ^ 2 / (2 * τ))‖ =
      Real.exp (-((C₀ * x ^ 2 + 2 * x * lP + C₀ * lP ^ 2) / ρ) / 2) := by
    rw [n76_gc_norm_gauss, n76_gc_sq_re hρ hτ]
  have h2 : ‖cexp (I * u / 2)‖ ≤ 1 := by
    rw [n76_gc_norm_half]
    exact Real.exp_le_one_iff.2 (by rw [him]; have : 0 < ρ * C₀ := (by positivity); linarith)
  have h3 := n76_gc_zQ_low hρ hc hτ (u := u) (by rw [him])
  set w := (x + π / 2) * C₀ + lP
  have hlx : Real.log ‖n76_zt τ u‖ = -(π * w / ρ) := by
    rw [n76_gc_log_zt, n76_gc_hat_re hρ hτ]; ring
  have hmax2 : max (Real.log ‖n76_zt τ u‖) 0 ^ 2 / (2 * Lg) ≤ w ^ 2 / (4 * ρ * C₀) := by
    have : max (Real.log ‖n76_zt τ u‖) 0 ^ 2 ≤ Real.log ‖n76_zt τ u‖ ^ 2 := by
      rcases le_total (Real.log ‖n76_zt τ u‖) 0 with h | h
      · rw [max_eq_right h]; nlinarith [sq_nonneg (Real.log ‖n76_zt τ u‖)]
      · rw [max_eq_left h]
    calc max (Real.log ‖n76_zt τ u‖) 0 ^ 2 / (2 * Lg) ≤ Real.log ‖n76_zt τ u‖ ^ 2 / (2 * Lg) := by
          gcongr
      _ = w ^ 2 / (4 * ρ * C₀) := by rw [hlx, hLg]; field_simp; ring
  have hmax1 : max (Real.log ‖n76_zt τ u‖) 0 ≤ π * |w| / ρ := by
    refine max_le ?_ (by positivity)
    rw [hlx]
    have : -(π * w / ρ) = π * (-w) / ρ := by ring
    rw [this]; gcongr; linarith [neg_abs_le w]
  have h4 : n76_gc_Bp τ (Real.log ‖n76_zt τ u‖) ≤
      Bc * Real.exp (Lg / 8 + w ^ 2 / (4 * ρ * C₀) + c' * (π * |w| / ρ)) := by
    rw [n76_gc_Bp]
    gcongr
  have hDx := hD x
  have hx : r - 7 * π / 6 ≤ |x| := by
    have := neg_abs_le x; simp only [x] at this; linarith
  have hww : 0 ≤ π * |w| / ρ + π * w / ρ := by
    rw [← add_div, ← mul_add]
    have : 0 ≤ |w| + w := by linarith [neg_abs_le w]
    positivity
  rw [h1]
  have hBc : 0 ≤ Bc := by positivity
  calc Real.exp (-((C₀ * x ^ 2 + 2 * x * lP + C₀ * lP ^ 2) / ρ) / 2) * ‖cexp (I * u / 2)‖ /
        ‖qPochhammerInf (I * cexp (I * u)) (cexp (-2 * τ))‖ *
        n76_gc_Bp τ (Real.log ‖n76_zt τ u‖)
      ≤ Real.exp (-((C₀ * x ^ 2 + 2 * x * lP + C₀ * lP ^ 2) / ρ) / 2) * 1 / m1 *
        (Bc * Real.exp (Lg / 8 + w ^ 2 / (4 * ρ * C₀) + c' * (π * |w| / ρ))) := by
        gcongr
        all_goals first | exact h3 | exact n76_gc_Bp_nonneg _ _
    _ = 1 / m1 * Bc * Real.exp (Lg / 8 + (-((C₀ * x ^ 2 + 2 * x * lP + C₀ * lP ^ 2) / ρ) / 2 +
        w ^ 2 / (4 * ρ * C₀) + c' * (π * |w| / ρ))) := by
        simp only [Real.exp_add]; ring
    _ ≤ 1 / m1 * Bc * Real.exp (Lg / 8 + (D - |x|)) := by
        gcongr
        nlinarith
    _ ≤ 1 / m1 * Bc * Real.exp (Lg / 8 + D + 7 * π / 6 + -r) := by
        gcongr _ * Real.exp ?_; linarith
    _ = _ := by rw [Real.exp_add (Lg / 8 + D + 7 * π / 6)]; ring

/-- **The left half of `H`**: `‖𝔐(P − r)‖ ≤ C·e^{−r}` for `r ≥ 0`. -/
theorem n76_lp_Hleft {ρ φ : ℝ} (hρ : 0 < ρ) (hρ2 : ρ ≤ 1 / 2) (hφ1 : π / 12 ≤ φ)
    (hφ2 : φ < π / 2) :
    ∃ C : ℝ, ∀ r : ℝ, 0 ≤ r →
      ‖n76_M (ρ * cexp (φ * I)) (n76_lp_P ρ φ + r * (-1))‖ ≤ C * Real.exp (-r) := by
  have hpi := Real.pi_pos
  have hc : 0 < Real.cos φ := Real.cos_pos_of_mem_Ioo ⟨by linarith, hφ2⟩
  have hs : 0 < Real.sin φ := Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)
  obtain ⟨C, hC⟩ := n76_lp_Hleft0 hρ hc hs rfl
  set d := (n76_gc_P ρ φ).re - (n76_lp_P ρ φ).re
  have hd : 0 ≤ d := by
    simp only [d]
    rw [n76_gc_P, n76_lp_P_eq, show (7 * π / 6 : ℂ) = ((7 * π / 6 : ℝ) : ℂ) by push_cast; ring,
      n76_gc_xy_re, n76_gc_xy_re]
    have h1 := n76_gc_lP_nonneg hρ hc hs
    have h2 := n76_lp_lP_le (φ := φ) hρ hρ2
    have h3 := Real.cos_le_one (π / 12)
    have h5 : n76_lp_lP ρ φ * Real.cos (π / 12) ≤ 1 := mul_le_one₀ h2 n76_lp_cos12.le h3
    have h6 : 0 ≤ n76_gc_lP ρ φ * Real.cos φ := by positivity
    linarith [Real.pi_gt_three]
  refine ⟨C * Real.exp (-d), fun r hr ↦ ?_⟩
  have e : n76_lp_P ρ φ + r * (-1) = n76_gc_P ρ φ + ((r + d : ℝ) : ℂ) * (-1) := by
    apply Complex.ext
    · simp only [add_re, mul_re, ofReal_re, ofReal_im, neg_re, one_re, neg_im, one_im,
        mul_zero, sub_zero, d]; ring
    · simp only [add_im, mul_im, ofReal_re, ofReal_im, neg_re, one_re, neg_im, one_im,
        mul_zero, zero_mul, add_zero, n76_lp_P_im, n76_gc_P_im hs]
      ring
  rw [e]
  refine (hC (r + d) (by linarith)).trans (le_of_eq ?_)
  rw [show -(r + d) = -d + -r by ring, Real.exp_add]; ring

end MockTheta.N76
