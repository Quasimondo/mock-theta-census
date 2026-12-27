module

public import MockTheta.N77S11B
public import MockTheta.N74FCl
public import MockTheta.N77DP102iii
public import MockTheta.N77S10Cr
public import MockTheta.Z8U
import Mathlib.Tactic

/-!
# v281 Lemma P389 (2a), (2b): the contours `L''` and `Λ_L` for `N_c`

Notation: `E_ε(Z) = sin ε·Re Z − cos ε·Im Z` (`n77_s11_E`), `V(v) = −v²/4 − Li₂(−e^v)`
(`n74_f_V`), `v₋ = −2πi/3`, `ξ² = e^{2π²/t}e^{−2πiv/t} = e^{(v + iπ)/x}` (`t = −2πix`).

* `n77_s11_Cl2_bd`: `Cl₂(θ) − Cl₂(π/3) ≤ −0.04·min((θ − π/3)², |θ − π/3|)` on `[0, 5π/3]`;
* `n77_s11_P389_2a` (tagged): the descent on `L''` (imaginary axis `[−iπ, 2πi/3]` and the
  horizontal ray `Im v = 2π/3`, `Re v ≤ 0`), with `ℓ` the arclength from `v₋` along `L''`;
* `n77_s11_P389_2b` (tagged): on `Λ_L = {−i(π + s) : 0 ≤ s ≤ π} ∪ {−r − 2πi : r ≥ 0}`:
  `|1 + ξ²| ≥ ½`, `|Φ_b(v)| ≤ C|exp(−Li₂(−e^v)/t)|` (one shift and v279 Lemma P382 (2)), and the
  identity / bound for `E_tot = E_ε(V) + |t|·log|ξ²|`.
-/

@[expose] public section

open Complex Set Filter Topology QSeries.Analytic
open scoped Real

noncomputable section

namespace MockTheta.N77

open MockTheta.V189 MockTheta.N47 MockTheta.N49 MockTheta.N63 MockTheta.Z9 MockTheta.Z7
  MockTheta.V118C MockTheta.N74

variable {x : ℂ}

/-! ### Clausen -/

lemma n77_s11_Cl2_two_pi_sub (s : ℝ) : Cl2 (2 * π - s) = -Cl2 s := by
  rw [show 2 * π - s = -s + 2 * π by ring, Cl2_periodic, Cl2_neg]

/-- On `[2π/3, π]`: `Cl₂(θ) + θ/2` is antitone. -/
lemma n77_s11_Cl2_right {θ : ℝ} (h0 : 2 * π / 3 ≤ θ) (h1 : θ ≤ π) :
    Cl2 θ ≤ Cl2 (2 * π / 3) - (θ - 2 * π / 3) / 2 := by
  have hpi := Real.pi_pos
  set g : ℝ → ℝ := fun y ↦ Cl2 y + y / 2
  have hanti : AntitoneOn g (Icc (2 * π / 3) π) := by
    have hd : ∀ y ∈ Ioo (2 * π / 3) π, HasDerivAt g
        (-Real.log (2 * Real.sin (y / 2)) + 1 / 2) y := fun y hy ↦
      (hasDerivAt_Cl2 (x := y) (by linarith [hy.1]) (by linarith [hy.2])).add
        ((hasDerivAt_id y).div_const 2)
    refine antitoneOn_of_deriv_nonpos (convex_Icc _ _)
      (continuous_Cl2.continuousOn.add (by fun_prop)) (fun y hy ↦ ?_) (fun y hy ↦ ?_) <;>
      rw [interior_Icc] at hy
    · exact (hd y hy).differentiableAt.differentiableWithinAt
    · rw [(hd y hy).deriv]
      have hs : Real.sin (π / 3) ≤ Real.sin (y / 2) :=
        Real.sin_le_sin_of_le_of_le_pi_div_two (by linarith) (by linarith [hy.2])
          (by linarith [hy.1])
      rw [Real.sin_pi_div_three] at hs
      have h3 := n77_s11_sqrt3
      have he : Real.exp (1 / 2) ≤ 1.7 := by
        have := Real.exp_one_lt_d9
        have h2 : Real.exp (1 / 2) ^ 2 = Real.exp 1 := by
          rw [← Real.exp_nat_mul]; norm_num
        nlinarith [Real.exp_pos (1 / 2)]
      have hl : 1 / 2 ≤ Real.log (2 * Real.sin (y / 2)) := by
        rw [Real.le_log_iff_exp_le (by linarith)]; linarith
      linarith
  have := hanti ⟨le_rfl, by linarith⟩ ⟨h0, h1⟩ h0
  simp only [g] at this
  linarith

/-- **`Cl₂(θ) − Cl₂(π/3) ≤ −0.04·min((θ − π/3)², |θ − π/3|)` on `[0, 5π/3]`.** -/
theorem n77_s11_Cl2_bd {θ : ℝ} (h0 : 0 ≤ θ) (h1 : θ ≤ 5 * π / 3) :
    Cl2 θ - Cl2 (π / 3) ≤ -(0.04 * min ((θ - π / 3) ^ 2) |θ - π / 3|) := by
  have hpi := Real.pi_pos
  have hp3 := Real.pi_gt_three
  have hp4 := Real.pi_lt_four
  have hmin := min_le_left ((θ - π / 3) ^ 2) |θ - π / 3|
  have hmin2 := min_le_right ((θ - π / 3) ^ 2) |θ - π / 3|
  have hsq := sq_nonneg (θ - π / 3)
  rcases le_total θ (π / 3) with h | h
  · have := n74_f_Cl2_quad_left h0 h; nlinarith
  rcases le_total θ (2 * π / 3) with h' | h'
  · have := n74_f_Cl2_quad_mid h h'; nlinarith
  have hab : |θ - π / 3| = θ - π / 3 := abs_of_nonneg (by linarith)
  rw [hab] at hmin2
  rcases le_total θ π with h'' | h''
  · have h1 := n77_s11_Cl2_right h' h''
    have h2 := n74_f_Cl2_quad_mid (θ := 2 * π / 3) (by linarith) le_rfl
    have : (2 * π / 3 - π / 3) ^ 2 = (π / 3) ^ 2 := by ring
    rw [this] at h2
    nlinarith
  · have hc : Cl2 θ ≤ 0 := by
      have := (Cl2_Icc (x := 2 * π - θ) (by linarith) (by linarith)).1
      rw [n77_s11_Cl2_two_pi_sub] at this; linarith
    have := n74_d_Cl2_ge
    rw [hab]
    linarith

/-! ### Values of `V` -/

lemma n77_s11_I2_nonneg {r : ℝ} (hr : 0 ≤ r) : 0 ≤ n77_s10_I2 r := by
  have hm : Monotone n77_s10_I2 := monotone_of_deriv_nonneg
    (fun y ↦ (n77_s10_I2_deriv y).differentiableAt)
    (fun y ↦ by rw [(n77_s10_I2_deriv y).deriv]; linarith [n77_s10_al_nonneg y])
  have := hm hr; rwa [n77_s10_I2_zero] at this

lemma n77_s11_V_vm : n74_f_V (-n74_f_ws) = (π : ℂ) ^ 2 / 12 - Cl2 (π / 3) * I := by
  have hpi := Real.pi_pos
  have e : -n74_f_ws = (((-(2 * π / 3)) : ℝ) : ℂ) * I := by
    rw [n74_f_ws]; push_cast; ring
  rw [e, n74_f_V_axis (by linarith) (by linarith)]
  congr 3; ring

lemma n77_s11_V_ws : n74_f_V n74_f_ws = (π : ℂ) ^ 2 / 12 + Cl2 (π / 3) * I := by
  have hpi := Real.pi_pos
  have e : n74_f_ws = (((2 * π / 3) : ℝ) : ℂ) * I := by
    rw [n74_f_ws]; push_cast; ring
  rw [e, n74_f_V_axis (by linarith) (by linarith),
    show π + 2 * π / 3 = 2 * π - π / 3 by ring, n77_s11_Cl2_two_pi_sub]
  push_cast; ring

lemma n77_s11_E_vm (ε : ℝ) :
    n77_s11_E ε (n74_f_V (-n74_f_ws)) = Real.sin ε * (π ^ 2 / 12) + Real.cos ε * Cl2 (π / 3) := by
  rw [n77_s11_V_vm, n77_s11_E]
  simp only [sub_re, sub_im, mul_re, mul_im, ofReal_re, ofReal_im, I_re, I_im, div_re, div_im]
  norm_num
  ring_nf
  simp [pow_two]

lemma n77_s11_E_ws (ε : ℝ) :
    n77_s11_E ε (n74_f_V n74_f_ws) = Real.sin ε * (π ^ 2 / 12) - Real.cos ε * Cl2 (π / 3) := by
  rw [n77_s11_V_ws, n77_s11_E]
  simp only [add_re, add_im, mul_re, mul_im, ofReal_re, ofReal_im, I_re, I_im, div_re, div_im]
  norm_num
  ring_nf
  simp [pow_two]

/-- **v281 Lemma P389 (2a)**: on `L''`, `E_ε(v) − E_ε(v₋) ≤ −0.04 cos ε·min(ℓ², ℓ)`, `ℓ` the
arclength from `v₋ = −2πi/3` along `L''`: on the imaginary axis `v = iη`, `−π ≤ η ≤ 2π/3`,
`ℓ = |η + 2π/3|`; on the ray `v = r + 2πi/3`, `r ≤ 0`, `ℓ = 4π/3 + |r|`.

Scope: all `0 ≤ ε ≤ 90°` (the text: `25° ≤ ε ≤ ε_max`).
[formalises: v281 Lemma P389 (2a)] -/
theorem n77_s11_P389_2a :
    ∀ ε : ℝ, 0 ≤ ε → ε ≤ π / 2 →
      (∀ η : ℝ, -π ≤ η → η ≤ 2 * π / 3 →
        n77_s11_E ε (n74_f_V ((η : ℂ) * I)) - n77_s11_E ε (n74_f_V (-n74_f_ws)) ≤
          -(0.04 * Real.cos ε * min (|η + 2 * π / 3| ^ 2) |η + 2 * π / 3|)) ∧
      (∀ r : ℝ, r ≤ 0 →
        n77_s11_E ε (n74_f_V (r + n74_f_ws)) - n77_s11_E ε (n74_f_V (-n74_f_ws)) ≤
          -(0.04 * Real.cos ε * min ((4 * π / 3 + |r|) ^ 2) (4 * π / 3 + |r|))) := by
  intro ε h0 h1
  have hpi := Real.pi_pos
  have hp3 := Real.pi_gt_three
  have hp4 := Real.pi_lt_four
  have hc : 0 ≤ Real.cos ε := Real.cos_nonneg_of_mem_Icc ⟨by linarith, h1⟩
  have hs : 0 ≤ Real.sin ε := Real.sin_nonneg_of_nonneg_of_le_pi h0 (by linarith)
  refine ⟨fun η hη0 hη1 ↦ ?_, fun r hr ↦ ?_⟩
  · have hV : n77_s11_E ε (n74_f_V ((η : ℂ) * I)) =
        Real.sin ε * (π ^ 2 / 12) + Real.cos ε * Cl2 (π + η) := by
      rw [n74_f_V_axis hη0 (by linarith), n77_s11_E]
      simp only [sub_re, sub_im, mul_re, mul_im, ofReal_re, ofReal_im, I_re, I_im, div_re,
        div_im]
      norm_num
      ring_nf
      simp [pow_two]
    rw [hV, n77_s11_E_vm]
    have hb := n77_s11_Cl2_bd (θ := π + η) (by linarith) (by linarith)
    rw [show π + η - π / 3 = η + 2 * π / 3 by ring] at hb
    rw [sq_abs]
    have := mul_le_mul_of_nonneg_left hb hc
    nlinarith
  · have h1a := n77_s11_P389_1a.2 ε h0 h1 r hr
    have hI := n77_s11_I2_nonneg (abs_nonneg r)
    have hE : n77_s11_E ε (n74_f_V n74_f_ws) - n77_s11_E ε (n74_f_V (-n74_f_ws)) =
        -(2 * Real.cos ε * Cl2 (π / 3)) := by
      rw [n77_s11_E_ws, n77_s11_E_vm]; ring
    have hCl := n74_d_Cl2_ge
    have hℓ : 1 ≤ 4 * π / 3 + |r| := by linarith [abs_nonneg r]
    have hm : min ((4 * π / 3 + |r|) ^ 2) (4 * π / 3 + |r|) = 4 * π / 3 + |r| :=
      min_eq_right (by nlinarith)
    rw [hm]
    have key : 0.04 * (4 * π / 3 + |r|) ≤ 2 * Cl2 (π / 3) + 0.3374 * min (r ^ 2) |r| := by
      rcases le_total |r| 1 with h | h
      · have := le_min (sq_nonneg r) (abs_nonneg r)
        nlinarith
      · have hr2 : |r| ≤ r ^ 2 := by rw [← sq_abs]; nlinarith
        rw [min_eq_right hr2]; nlinarith
    have := mul_le_mul_of_nonneg_left key hc
    have := mul_nonneg hs hI
    nlinarith

/-! ### `Λ_L` -/

lemma n77_s11_one_add_exp {z : ℂ} (h : 0 ≤ Real.cos z.im ∨ Real.exp z.re ≤ 1 / 2) :
    1 / 2 ≤ ‖1 + cexp z‖ := by
  rcases h with h | h
  · have hre : (1 + cexp z).re = 1 + Real.exp z.re * Real.cos z.im := by
      simp [Complex.exp_re]
    have := Complex.abs_re_le_norm (1 + cexp z)
    rw [hre, abs_of_nonneg (by positivity)] at this
    nlinarith [Real.exp_pos z.re]
  · have := norm_sub_norm_le (1 : ℂ) (-cexp z)
    rw [sub_neg_eq_add, norm_neg, norm_one, Complex.norm_exp] at this
    linarith

lemma n77_s11_sin_cos_25 :
    0.42 ≤ Real.sin (5 * π / 36) ∧ Real.cos (5 * π / 36) ≤ 0.907 := by
  have hp1 := Real.pi_gt_d6
  have hp2 := Real.pi_lt_d6
  have hx : |5 * π / 36| ≤ 1 := by rw [abs_le]; constructor <;> linarith
  have hs := Real.sin_bound hx
  have hc := Real.cos_bound hx
  rw [abs_le] at hs hc
  rw [abs_of_nonneg (by positivity)] at hs hc
  have h0 : 0.43633 ≤ 5 * π / 36 := by linarith
  have h1 : 5 * π / 36 ≤ 0.43634 := by linarith
  constructor
  · nlinarith [hs.1, pow_le_pow_left₀ (by positivity) h1 3, pow_le_pow_left₀ (by positivity) h1 5]
  · nlinarith [hc.2, pow_le_pow_left₀ (by norm_num) h0 2, pow_le_pow_left₀ (by positivity) h1 4]

lemma n77_s11_sec25 (hx0 : x ≠ 0) (h0 : 5 * π / 36 ≤ arg x) (h1 : arg x ≤ π / 2) :
    0.42 * ‖x‖ ≤ x.im ∧ x.re ≤ 0.907 * ‖x‖ ∧ 0 ≤ x.re := by
  have hpi := Real.pi_pos
  have hn := norm_pos_iff.2 hx0
  obtain ⟨hs, hc⟩ := n77_s11_sin_cos_25
  have hs' : Real.sin (5 * π / 36) ≤ Real.sin (arg x) :=
    Real.sin_le_sin_of_le_of_le_pi_div_two (by linarith) h1 h0
  have hc' : Real.cos (arg x) ≤ Real.cos (5 * π / 36) :=
    Real.cos_le_cos_of_nonneg_of_le_pi (by linarith) (by linarith) h0
  have hc0 : 0 ≤ Real.cos (arg x) := Real.cos_nonneg_of_mem_Icc ⟨by linarith, h1⟩
  rw [← Complex.norm_mul_sin_arg, ← Complex.norm_mul_cos_arg]
  refine ⟨by nlinarith, by nlinarith, by positivity⟩

/-- `|1 + ξ²| ≥ ½` on Piece 1 of `Λ_L`. -/
lemma n77_s11_xi_piece1 (hx0 : x ≠ 0) (h0 : 5 * π / 36 ≤ arg x) (h1 : arg x ≤ π / 2)
    {s : ℝ} (hs : 0 ≤ s) :
    1 / 2 ≤ ‖1 + cexp ((-(((π + s : ℝ) : ℂ) * I) + π * I) / x)‖ := by
  have hpi := Real.pi_pos
  have hn := norm_pos_iff.2 hx0
  obtain ⟨hi, hr, hr0⟩ := n77_s11_sec25 hx0 h0 h1
  apply n77_s11_one_add_exp
  have e : (-(((π + s : ℝ) : ℂ) * I) + π * I) = -(s * I) := by push_cast; ring
  rw [e]
  have hre : (-((s : ℂ) * I) / x).re = -(s * x.im) / ‖x‖ ^ 2 := by
    rw [n74_f_div_re]; simp
  have him : (-((s : ℂ) * I) / x).im = -(s * x.re) / ‖x‖ ^ 2 := by
    rw [div_im, ← Complex.normSq_eq_norm_sq]; simp
  rw [hre, him]
  by_cases hc : s * x.re / ‖x‖ ^ 2 ≤ π / 2
  · left
    apply Real.cos_nonneg_of_mem_Icc
    have : 0 ≤ s * x.re / ‖x‖ ^ 2 := by positivity
    constructor <;> rw [neg_div] <;> linarith
  · right
    push_neg at hc
    rw [lt_div_iff₀ (by positivity)] at hc
    have hl := Real.log_two_lt_d9
    rw [← Real.le_log_iff_exp_le (by norm_num), one_div, Real.log_inv, div_le_iff₀ (by positivity)]
    have hp := Real.pi_gt_three
    -- `s·Re x > (π/2)|x|²`, `Re x ≤ 0.907|x|`, `Im x ≥ 0.42|x|`
    have h2 : π / 2 * ‖x‖ ^ 2 < s * (0.907 * ‖x‖) := lt_of_lt_of_le hc
      (mul_le_mul_of_nonneg_left hr hs)
    have h3 : π / 2 * ‖x‖ < s * 0.907 := by nlinarith
    have h4 : s * (0.42 * ‖x‖) ≤ s * x.im := mul_le_mul_of_nonneg_left hi hs
    nlinarith

/-- `|1 + ξ²| ≥ ½` on Piece 2 of `Λ_L`. -/
lemma n77_s11_xi_piece2 (hx0 : x ≠ 0) (h0 : 5 * π / 36 ≤ arg x) (h1 : arg x ≤ π / 2)
    (hx : ‖x‖ ≤ 1 / 4) {r : ℝ} (hr : 0 ≤ r) :
    1 / 2 ≤ ‖1 + cexp ((-(r : ℂ) - 2 * π * I + π * I) / x)‖ := by
  have hpi := Real.pi_pos
  have hn := norm_pos_iff.2 hx0
  obtain ⟨hi, hre, hr0⟩ := n77_s11_sec25 hx0 h0 h1
  apply n77_s11_one_add_exp
  right
  have e : ((-(r : ℂ) - 2 * π * I + π * I) / x).re = (-r * x.re - π * x.im) / ‖x‖ ^ 2 := by
    rw [n74_f_div_re]; simp; ring
  rw [e]
  have hl := Real.log_two_lt_d9
  rw [← Real.le_log_iff_exp_le (by norm_num), one_div, Real.log_inv, div_le_iff₀ (by positivity)]
  have hp := Real.pi_gt_three
  have : 0 ≤ r * x.re := mul_nonneg hr hr0
  have h2 : π * (0.42 * ‖x‖) ≤ π * x.im := mul_le_mul_of_nonneg_left hi hpi.le
  nlinarith

/-- `|Φ_b(v)| ≤ 2e^{(10κ+1)π}|exp(−Li₂(−e^v)/t)|` on `Re v ≤ 0`, `−2π ≤ Im v ≤ −π`. -/
lemma n77_s11_P_left {εm : ℝ} (hεm : εm < π / 2) (hx0 : x ≠ 0) (h0 : 0 < arg x)
    (h1 : arg x ≤ εm) (hx : ‖x‖ ≤ min (1 / 4) (Real.cos εm / 2)) {v : ℂ} (hre : v.re ≤ 0)
    (him0 : -(2 * π) ≤ v.im) (him1 : v.im ≤ -π) :
    ‖n74_f_P x v‖ ≤ 2 * Real.exp ((10 * n77_p9_kap εm + 1) * π) *
      ‖cexp (-V210.Li2 (-cexp v) / (-2 * π * I * x))‖ := by
  have hpi := Real.pi_pos
  obtain ⟨hxi, hxr, hx2, harg⟩ := n77_s11_sec hεm hx0 h0 h1 hx
  have hn := norm_pos_iff.2 hx0
  set v₀ := v + 2 * π * I with hv₀
  have hv0re : v₀.re = v.re := by simp [hv₀]
  have hv0im : v₀.im = v.im + 2 * π := by simp [hv₀]
  have hD : fadD x v₀ ≠ 0 := n77_s11_fadD_ne hxi hxr (by linarith) (by linarith)
  have hsh := n74_f_P_shift hxi hD
  rw [show v₀ - 2 * π * I = v by rw [hv₀]; ring] at hsh
  have hP0 := n77_s11_P_eq_exp hxi hxr (n77_s11_half_lt_inv_re hx0 hx2)
    (w := v₀) (by rw [abs_le, hv0im]; constructor <;> linarith) hD
  have hF := (n77_p9_lemmaP382 hεm).2.1 x hx0 harg hx v₀ (by linarith)
    (by rw [abs_le, hv0im]; constructor <;> linarith)
  have hexp : cexp v₀ = cexp v := by
    rw [hv₀, Complex.exp_add, Complex.exp_two_pi_mul_I, mul_one]
  rw [hexp] at hF
  -- `|1 − aD(v₀)| ≤ 2`
  have haD : ‖n74_f_aD x v₀‖ ≤ 1 := by
    rw [n74_f_norm_aD, n74_f_div_re, Real.exp_le_one_iff]
    apply div_nonpos_of_nonpos_of_nonneg _ (by positivity)
    simp only [sub_re, sub_im, mul_re, mul_im, ofReal_re, ofReal_im, I_re, I_im, mul_zero,
      sub_zero, mul_one, add_zero, hv0re, hv0im]
    have : (v.im + 2 * π - π) * x.im ≤ 0 := mul_nonpos_of_nonpos_of_nonneg (by linarith) hxi.le
    have : v.re * x.re ≤ 0 := mul_nonpos_of_nonpos_of_nonneg hre hxr.le
    linarith
  have h1a : ‖1 - n74_f_aD x v₀‖ ≤ 2 := by
    calc ‖1 - n74_f_aD x v₀‖ ≤ ‖(1 : ℂ)‖ + ‖n74_f_aD x v₀‖ := norm_sub_le _ _
      _ ≤ 2 := by rw [norm_one]; linarith
  -- `|e^{Λ(v₀)}| ≤ e^{C₁}|exp(−Li₂/t)|`
  set L := -V210.Li2 (-cexp v) / (-2 * π * I * x)
  have hΛ : fadInt x v₀ (1 / 2) = L + (fadInt x v₀ (1 / 2) + V210.Li2 (-cexp v) /
      (-2 * π * I * x)) := by simp only [L]; ring
  have hE : Real.exp (v₀.re / 2) ≤ 1 := Real.exp_le_one_iff.2 (by rw [hv0re]; linarith)
  have hκ : 0 ≤ (10 * n77_p9_kap εm + 1) * π := by
    have := n77_p9_kap_ge εm; positivity
  have hP : ‖n74_f_P x v₀‖ ≤ Real.exp ((10 * n77_p9_kap εm + 1) * π) * ‖cexp L‖ := by
    rw [hP0, hΛ, Complex.exp_add, norm_mul, mul_comm]
    gcongr
    calc ‖cexp _‖ ≤ Real.exp ‖fadInt x v₀ (1 / 2) + V210.Li2 (-cexp v) /
          (-2 * π * I * x)‖ := by
          rw [Complex.norm_exp]; exact Real.exp_le_exp.2 (Complex.re_le_norm _)
      _ ≤ _ := Real.exp_le_exp.2 (by nlinarith)
  rw [hsh, norm_mul]
  calc ‖n74_f_P x v₀‖ * ‖1 - n74_f_aD x v₀‖ ≤
      (Real.exp ((10 * n77_p9_kap εm + 1) * π) * ‖cexp L‖) * 2 :=
        mul_le_mul hP h1a (norm_nonneg _) (by positivity)
    _ = _ := by ring

/-- `log|ξ²|·|t|` in terms of `Re`, `Im` of `(v + iπ)`. -/
lemma n77_s11_log_xi (hx0 : x ≠ 0) (v : ℂ) :
    ‖-2 * π * I * x‖ * Real.log ‖cexp ((v + π * I) / x)‖ =
      2 * π * ((v.re * Real.cos (arg x)) + (v.im + π) * Real.sin (arg x)) := by
  have hn := norm_pos_iff.2 hx0
  rw [Complex.norm_exp, Real.log_exp, n74_f_div_re]
  have ht : ‖-2 * π * I * x‖ = 2 * π * ‖x‖ := by
    simp [abs_of_pos Real.pi_pos]
  rw [ht]
  have hc := Complex.norm_mul_cos_arg x
  have hs := Complex.norm_mul_sin_arg x
  simp only [add_re, add_im, mul_re, mul_im, ofReal_re, ofReal_im, I_re, I_im, mul_zero,
    sub_zero, mul_one, add_zero, zero_add]
  rw [← hc, ← hs]
  field_simp

lemma n77_s11_V_shift (w : ℂ) : n74_f_V (w - 2 * π * I) = n74_f_V w + π * I * w + π ^ 2 := by
  rw [n74_f_V, n74_f_V, Complex.exp_sub, Complex.exp_two_pi_mul_I, div_one]
  ring_nf
  rw [I_sq]
  ring

lemma n77_s11_V_piece1 {s : ℝ} (h0 : 0 ≤ s) (h1 : s ≤ π) :
    n74_f_V (-(((π + s : ℝ) : ℂ) * I)) = (π : ℂ) ^ 2 / 12 + π * s + Cl2 s * I := by
  have e : -(((π + s : ℝ) : ℂ) * I) = (((π - s : ℝ) : ℂ) * I) - 2 * π * I := by
    push_cast; ring
  rw [e, n77_s11_V_shift, n74_f_V_axis (by linarith) (by linarith),
    show π + (π - s) = 2 * π - s by ring, n77_s11_Cl2_two_pi_sub]
  push_cast
  ring_nf
  rw [I_sq]
  ring

lemma n77_s11_Li2_neg_exp {r : ℝ} (hr : 0 ≤ r) :
    Li2c (-cexp (-(r : ℂ))) = ((Li2R (-Real.exp (-r)) : ℝ) : ℂ) := by
  have e : -cexp (-(r : ℂ)) = ((-Real.exp (-r) : ℝ) : ℂ) := by push_cast; rfl
  have hn : ‖((-Real.exp (-r) : ℝ) : ℂ)‖ ≤ 1 := by
    rw [Complex.norm_real, Real.norm_eq_abs, abs_neg, abs_of_pos (Real.exp_pos _)]
    exact Real.exp_le_one_iff.2 (by linarith)
  rw [e, n49_Li2c_eq_Li2_disc hn, MockTheta.Z8.z8_Li2_ofReal]

lemma n77_s11_V_piece2 {r : ℝ} (hr : 0 ≤ r) :
    n74_f_V (-(r : ℂ) - 2 * π * I) =
      ((π ^ 2 - r ^ 2 / 4 - Li2R (-Real.exp (-r)) : ℝ) : ℂ) - π * r * I := by
  rw [n77_s11_V_shift, n74_f_V, n77_s11_Li2_neg_exp hr]
  push_cast
  ring

/-- **v281 Lemma P389 (2b)**: for `25° ≤ arg x ≤ ε_max < 90°`, `0 < |x| ≤ r₀`, on
`Λ_L = {−i(π + s) : 0 ≤ s ≤ π} ∪ {−r − 2πi : r ≥ 0}`, with `ξ² = e^{(v + iπ)/x}`,
`t = −2πix`, `ε = arg x`, `E_tot(v) = E_ε(V(v)) + |t|·log|ξ²|`: `|1 + ξ²| ≥ ½` on both pieces;
`|Φ_b(v)| ≤ C|exp(−Li₂(−e^v)/t)|` (on all of `Re v ≤ 0`, `−2π ≤ Im v ≤ −π`);
`E_tot(−i(π + s)) = (π²/12)sin ε − πs·sin ε − Cl₂(s)cos ε ≤ E_ε(v₋) − Cl₂(π/3)cos ε −
πs·sin ε`; `E_tot(−r − 2πi) ≤ −πr·cos ε − (11π²/12)sin ε − (r²/4)sin ε`.

Scope: `Φ_b(v) = n74_f_P x v`, `Li₂ = V210.Li2` (the series); `r₀ = min(¼, ½cos ε_max)`.
The deformation of `v120`'s `Λ` itself (no pole crossed, vanishing arcs) is not included.
[formalises: v281 Lemma P389 (2b)] -/
theorem n77_s11_P389_2b {εm : ℝ} (hεm0 : 0 < εm) (hεm : εm < π / 2) :
    ∃ C r₀ : ℝ, 0 < r₀ ∧ ∀ x : ℂ, x ≠ 0 → 5 * π / 36 ≤ arg x → arg x ≤ εm → ‖x‖ ≤ r₀ →
      (∀ s : ℝ, 0 ≤ s → s ≤ π →
        1 / 2 ≤ ‖1 + cexp ((-(((π + s : ℝ) : ℂ) * I) + π * I) / x)‖) ∧
      (∀ r : ℝ, 0 ≤ r → 1 / 2 ≤ ‖1 + cexp ((-(r : ℂ) - 2 * π * I + π * I) / x)‖) ∧
      (∀ v : ℂ, v.re ≤ 0 → -(2 * π) ≤ v.im → v.im ≤ -π →
        ‖n74_f_P x v‖ ≤ C * ‖cexp (-V210.Li2 (-cexp v) / (-2 * π * I * x))‖) ∧
      (∀ s : ℝ, 0 ≤ s → s ≤ π → ∀ v : ℂ, v = -(((π + s : ℝ) : ℂ) * I) →
        n77_s11_E (arg x) (n74_f_V v) +
            ‖-2 * π * I * x‖ * Real.log ‖cexp ((v + π * I) / x)‖ =
          π ^ 2 / 12 * Real.sin (arg x) - π * s * Real.sin (arg x) -
            Cl2 s * Real.cos (arg x) ∧
        π ^ 2 / 12 * Real.sin (arg x) - π * s * Real.sin (arg x) - Cl2 s * Real.cos (arg x) ≤
          n77_s11_E (arg x) (n74_f_V (-n74_f_ws)) - Cl2 (π / 3) * Real.cos (arg x) -
            π * s * Real.sin (arg x)) ∧
      (∀ r : ℝ, 0 ≤ r → ∀ v : ℂ, v = -(r : ℂ) - 2 * π * I →
        n77_s11_E (arg x) (n74_f_V v) +
            ‖-2 * π * I * x‖ * Real.log ‖cexp ((v + π * I) / x)‖ ≤
          -(π * r * Real.cos (arg x)) - 11 * π ^ 2 / 12 * Real.sin (arg x) -
            r ^ 2 / 4 * Real.sin (arg x)) := by
  have hpi := Real.pi_pos
  have hc : 0 < Real.cos εm := Real.cos_pos_of_mem_Ioo ⟨by linarith, hεm⟩
  refine ⟨2 * Real.exp ((10 * n77_p9_kap εm + 1) * π), min (1 / 4) (Real.cos εm / 2),
    lt_min (by norm_num) (by positivity), fun x hx0 h0 h1 hx ↦ ?_⟩
  have h1' : arg x ≤ π / 2 := by linarith
  have h0' : 0 < arg x := by linarith
  have hcs : 0 ≤ Real.cos (arg x) := Real.cos_nonneg_of_mem_Icc ⟨by linarith, h1'⟩
  have hsn : 0 ≤ Real.sin (arg x) := Real.sin_nonneg_of_nonneg_of_le_pi h0'.le (by linarith)
  have hx4 : ‖x‖ ≤ 1 / 4 := hx.trans (min_le_left _ _)
  refine ⟨fun s hs _ ↦ n77_s11_xi_piece1 hx0 h0 h1' hs,
    fun r hr ↦ n77_s11_xi_piece2 hx0 h0 h1' hx4 hr,
    fun v hre him0 him1 ↦ n77_s11_P_left hεm hx0 h0' h1 hx hre him0 him1,
    fun s hs0 hs1 v hv ↦ ?_, fun r hr v hv ↦ ?_⟩
  · have hid : n77_s11_E (arg x) (n74_f_V v) +
        ‖-2 * π * I * x‖ * Real.log ‖cexp ((v + π * I) / x)‖ =
          π ^ 2 / 12 * Real.sin (arg x) - π * s * Real.sin (arg x) -
            Cl2 s * Real.cos (arg x) := by
      rw [n77_s11_log_xi hx0, hv, n77_s11_V_piece1 hs0 hs1, n77_s11_E]
      simp only [add_re, add_im, neg_re, neg_im, mul_re, mul_im, ofReal_re, ofReal_im, I_re,
        I_im, div_re, div_im]
      norm_num
      ring_nf
      simp [pow_two]
      ring
    refine ⟨hid, ?_⟩
    rw [n77_s11_E_vm]
    have := mul_nonneg (Cl2_Icc hs0 hs1).1 hcs
    linarith
  · have hL : -(π ^ 2 / 12) ≤ Li2R (-Real.exp (-r)) := by
      have := n77_s10_Fmono (le_refl 0) hr
      rwa [neg_zero, Real.exp_zero, n77_Li2_neg_one] at this
    rw [n77_s11_log_xi hx0, hv, n77_s11_V_piece2 hr, n77_s11_E]
    simp only [add_re, add_im, sub_re, sub_im, neg_re, neg_im, mul_re, mul_im, ofReal_re,
      ofReal_im, I_re, I_im]
    norm_num
    have := mul_le_mul_of_nonneg_left hL hsn
    nlinarith

end MockTheta.N77
