module

public import MockTheta.N77Q14PhiL
public import MockTheta.N77Q12RemC
import Mathlib.Tactic

/-!
# The remainder `∫ H_a·D_N` on a contour with a one-bend left half (v280 Lemma P386 (2))

Notation: `t = −2πix`, `ε = arg x ∈ (90°, 180°)`, `w = 2πxs = its`, `E(θ) = e^{iθ}`. The
one-bend left contour is `L₁: w = −ρE(α₁)` (`0 ≤ ρ ≤ r_c`), `L₂: w = −r_cE(α₁) − uE(α₂)`
(`u ≥ 0`), `0 ≤ α₂ ≤ α₁ < 90°`; the region swept when the straight ray `−uE(α₂)` is translated to
`L₂` is `W_L = {−c r_cE(α₁) − uE(α₂) : c ∈ [0, 1], u ≥ 0}`.

* `n77_q14_dist`: points of `W_L` are at distance `≥ π cos α₁` from `iπ(2ℤ + 1)`;
* `n77_q14_cone`: the cone condition of v15 Lemma 1′ on `W_L` (`μ sin α_i ≤ cos α_i`);
* `n77_q14_D_W`: `D_N` on `W_L` (v17 Lemma G with distance `π cos α₁ − c₁`) and its holomorphy;
* `n77_q14_H_W`: `|H_a(s)| ≤ K_B e^{ψ_L(ε, a, w)/|t|}` on `W_L` (v15 Lemmas 1′, 2′, kernel bound);
* `n77_q14_farL`: `ψ_L(ε, a, w₀ − uE(α₂)) ≤ ½ sin(2α₂ − ε)u² + O(u)`;
* `n77_q14_rem_bentL` (tagged): `|∫_{Γ_γ} H_a·D_N| ≤ (2C/κ + 4K_B/κ)e^{−(log 2 − L(d)c₁)N}`
  when the right half of `Γ_{γ_R}` carries `|H_a| ≤ Ce^{−κ|s|}` and `L₁ ∪ L₂` carries the descent
  inequalities of Lemma P387.
-/

@[expose] public section

open Complex Set Filter Topology MeasureTheory QSeries.Analytic
open scoped Real

noncomputable section

namespace MockTheta.N77

open MockTheta.V189 MockTheta.Z9 MockTheta.N29 MockTheta.N43 MockTheta.N46 MockTheta.N49
  MockTheta.N62 MockTheta.N66

/-! ### Geometry of the swept region -/

/-- **Distance from the poles**: `−pE(α₁) − qE(α₂)` (`p, q ≥ 0`, `0 ≤ α₂ ≤ α₁ ≤ π/2`) is at
distance `≥ π cos α₁` from `iπ(2m + 1)`. -/
theorem n77_q14_dist {α1 α2 p q : ℝ} (hp : 0 ≤ p) (hq : 0 ≤ q) (h0 : 0 ≤ α2) (h12 : α2 ≤ α1)
    (h1 : α1 ≤ π / 2) (m : ℤ) :
    π * Real.cos α1 ≤ ‖((-p : ℝ) : ℂ) * n77_q12_E α1 + ((-q : ℝ) : ℂ) * n77_q12_E α2 -
      I * π * (2 * m + 1)‖ := by
  have hpi := Real.pi_pos
  set v := ((-p : ℝ) : ℂ) * n77_q12_E α1 + ((-q : ℝ) : ℂ) * n77_q12_E α2
  have hs1 : 0 ≤ Real.sin α1 := Real.sin_nonneg_of_nonneg_of_le_pi (by linarith) (by linarith)
  have hs2 : 0 ≤ Real.sin α2 := Real.sin_nonneg_of_nonneg_of_le_pi h0 (by linarith)
  have hc1 : 0 ≤ Real.cos α1 := Real.cos_nonneg_of_mem_Icc ⟨by linarith, h1⟩
  have hc1' := Real.cos_le_one α1
  rcases le_or_gt 0 m with hm | hm
  · have him : (v - I * π * (2 * m + 1)).im = -p * Real.sin α1 + -q * Real.sin α2 -
        π * (2 * m + 1) := by
      rw [sub_im, n77_q12_lin_im]; simp
    have hm' : (0 : ℝ) ≤ m := by exact_mod_cast hm
    have h := Complex.abs_im_le_norm (v - I * π * (2 * m + 1))
    rw [him] at h
    have : π ≤ |-p * Real.sin α1 + -q * Real.sin α2 - π * (2 * ↑m + 1)| := by
      rw [abs_of_neg (by nlinarith)]; nlinarith
    nlinarith
  · have hm' : (m : ℝ) ≤ -1 := by exact_mod_cast (show m ≤ -1 by omega)
    have hrot : ((v - I * π * (2 * m + 1)) * n77_q12_E (-α1)).im =
        -q * Real.sin (α2 - α1) - π * (2 * m + 1) * Real.cos α1 := by
      rw [sub_mul, sub_im, n77_q12_rot_im]
      have : (I * π * (2 * m + 1) * n77_q12_E (-α1)).im = π * (2 * m + 1) * Real.cos α1 := by
        simp [Complex.mul_im, Complex.mul_re, Real.cos_neg]
      rw [this]; simp
    have hsin : Real.sin (α2 - α1) ≤ 0 := by
      have := Real.sin_nonneg_of_nonneg_of_le_pi (x := α1 - α2) (by linarith) (by linarith)
      rw [show α2 - α1 = -(α1 - α2) by ring, Real.sin_neg]; linarith
    have h := Complex.abs_im_le_norm ((v - I * π * (2 * m + 1)) * n77_q12_E (-α1))
    rw [hrot, norm_mul, n77_q12_E_norm, mul_one] at h
    have : π * Real.cos α1 ≤ |-q * Real.sin (α2 - α1) - π * (2 * ↑m + 1) * Real.cos α1| := by
      refine le_trans ?_ (le_abs_self _)
      nlinarith [mul_nonneg hq (neg_nonneg.2 hsin), mul_nonneg hpi.le hc1]
    linarith

/-- **The cone condition** of v15 Lemma 1′ at `−pE(α₁) − qE(α₂)`. -/
theorem n77_q14_cone {α1 α2 p q μ : ℝ} (hp : 0 ≤ p) (hq : 0 ≤ q) (h0 : 0 ≤ α2)
    (h12 : α2 ≤ α1) (h1 : α1 ≤ π / 2) (hμ : 0 ≤ μ) (hμ1 : μ * Real.sin α1 ≤ Real.cos α1)
    (hμ2 : μ * Real.sin α2 ≤ Real.cos α2) {t : ℂ} (ht : μ * |t.im| ≤ t.re) :
    n66_cone μ t (((-p : ℝ) : ℂ) * n77_q12_E α1 + ((-q : ℝ) : ℂ) * n77_q12_E α2) := by
  intro y hy
  have hpi := Real.pi_pos
  have hs1 : 0 ≤ Real.sin α1 := Real.sin_nonneg_of_nonneg_of_le_pi (by linarith) (by linarith)
  have hs2 : 0 ≤ Real.sin α2 := Real.sin_nonneg_of_nonneg_of_le_pi h0 (by linarith)
  have hre : (((-p : ℝ) : ℂ) * n77_q12_E α1 + ((-q : ℝ) : ℂ) * n77_q12_E α2 - t * y).re =
      -p * Real.cos α1 + -q * Real.cos α2 - t.re * y := by
    rw [sub_re, n77_q12_lin_re]; simp
  have him : (((-p : ℝ) : ℂ) * n77_q12_E α1 + ((-q : ℝ) : ℂ) * n77_q12_E α2 - t * y).im =
      -p * Real.sin α1 + -q * Real.sin α2 - t.im * y := by
    rw [sub_im, n77_q12_lin_im]; simp
  rw [hre, him]
  have hab : |-p * Real.sin α1 + -q * Real.sin α2 - t.im * y| ≤
      p * Real.sin α1 + q * Real.sin α2 + |t.im| * y := by
    have := abs_le.1 (le_refl |t.im|)
    rw [abs_le]; constructor <;> nlinarith [neg_abs_le t.im, le_abs_self t.im]
  have k1 := mul_le_mul_of_nonneg_left hμ1 hp
  have k2 := mul_le_mul_of_nonneg_left hμ2 hq
  have k3 := mul_le_mul_of_nonneg_right ht hy
  nlinarith [mul_le_mul_of_nonneg_left hab hμ]

/-- `μ|Im t| ≤ Re t` on `n77_q14_Xh s₀ x` for `μ ≤ s₀`. -/
lemma n77_q14_t_cone {s0 μ : ℝ} {x : ℂ} (hx : n77_q14_Xh s0 x) (hμ : 0 ≤ μ) (hμs : μ ≤ s0) :
    μ * |(n62_s_t x).im| ≤ (n62_s_t x).re := by
  have hpi := Real.pi_pos
  have him : (n62_s_t x).im = -(2 * π * x.re) := by simp [n62_s_t]
  rw [him, n66_t_re, abs_neg, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 2 * π)]
  have h1 : |x.re| ≤ ‖x‖ := Complex.abs_re_le_norm x
  have h2 := hx.2.2.2.2
  have : μ * |x.re| ≤ x.im := by nlinarith [norm_nonneg x, abs_nonneg x.re]
  nlinarith

/-- **The cone bound for `−s`**: if `2πxs = −pE(α₁) − qE(α₂)`, `p, q ≥ 0`,
`|α_i − ε| ≤ θ_m ≤ π/2`, then `|s| cos θ_m ≤ −Re s`. -/
lemma n77_q14_cone_s {x : ℂ} (hx0 : x ≠ 0) {α1 α2 θm p q : ℝ} (hp : 0 ≤ p) (hq : 0 ≤ q)
    (h1 : |α1 - arg x| ≤ θm) (h2 : |α2 - arg x| ≤ θm) (hθ : θm ≤ π / 2) {s : ℂ}
    (hs : 2 * π * x * s = ((-p : ℝ) : ℂ) * n77_q12_E α1 + ((-q : ℝ) : ℂ) * n77_q12_E α2) :
    ‖s‖ * Real.cos θm ≤ -s.re := by
  have htn : 0 < ‖n62_s_t x‖ := norm_pos_iff.2 (n62_s_t_ne hx0)
  have hE : n77_q12_E (arg x) * n77_q12_E (-arg x) = 1 := by
    rw [n77_q12_E_mul, add_neg_cancel]; simp [n77_q12_E]
  have hs' : -s = ((‖n62_s_t x‖)⁻¹ : ℝ) * ((p : ℂ) * n77_q12_E (α1 - arg x) +
      (q : ℂ) * n77_q12_E (α2 - arg x)) := by
    have e1 := n77_q12_E_mul α1 (-arg x)
    have e2 := n77_q12_E_mul α2 (-arg x)
    rw [show α1 + -arg x = α1 - arg x by ring] at e1
    rw [show α2 + -arg x = α2 - arg x by ring] at e2
    rw [← e1, ← e2]
    have : s = ((‖n62_s_t x‖)⁻¹ : ℝ) * ((2 * π * x * s) * n77_q12_E (-arg x)) := by
      have hn : (‖n62_s_t x‖ : ℂ) ≠ 0 := by exact_mod_cast htn.ne'
      rw [n77_q12_two_pi_x]; push_cast
      rw [show (‖n62_s_t x‖ : ℂ)⁻¹ * ((‖n62_s_t x‖ : ℂ) * n77_q12_E (arg x) * s *
        n77_q12_E (-arg x)) = ((‖n62_s_t x‖ : ℂ)⁻¹ * ‖n62_s_t x‖) *
          (n77_q12_E (arg x) * n77_q12_E (-arg x)) * s by ring, hE, inv_mul_cancel₀ hn]
      ring
    rw [this, hs]; push_cast; ring
  have hc := n77_q12_cone hp hq (a := α1 - arg x) (b := α2 - arg x) h1 h2 hθ
  have hn : ‖s‖ = ‖-s‖ := (norm_neg s).symm
  rw [hn, hs', norm_mul, Complex.norm_real, Real.norm_of_nonneg (by positivity),
    show -s.re = (-s).re from (neg_re s).symm, hs', re_ofReal_mul]
  have := inv_pos.2 htn
  nlinarith

/-! ### `D_N` and `H_a` on the swept region -/

/-- **`D_N` on the swept region**: bound and holomorphy. -/
theorem n77_q14_D_W {α1 α2 rc : ℝ} (h0 : 0 ≤ α2) (h12 : α2 ≤ α1) (h1 : α1 ≤ π / 2)
    (hrc : 0 ≤ rc) {x : ℂ} (hx0 : x ≠ 0) {d : ℝ} (hd0 : 0 < d) (hd1 : d ≤ 1) {N : ℕ} {c₁ : ℝ}
    (hN : N * ‖n62_s_t x‖ ≤ c₁) (hdX : d ≤ π * Real.cos α1 - c₁) {c u : ℝ} (hc0 : 0 ≤ c)
    (hu : 0 ≤ u) {s : ℂ}
    (hs : 2 * π * x * s = ((-(c * rc) : ℝ) : ℂ) * n77_q12_E α1 + ((-u : ℝ) : ℂ) * n77_q12_E α2) :
    ‖n43_D (n62_s_t x) (I * n62_s_t x * s) N‖ ≤
      Real.exp (-((Real.log 2 - n77_m9_L d * c₁) * N) +
        n77_m9_L d * c₁ * ((c * rc + u) / ‖n62_s_t x‖)) ∧
    DifferentiableAt ℂ (fun s ↦ n43_D (n62_s_t x) (I * n62_s_t x * s) N) s := by
  have ht := n62_s_t_ne hx0
  have htn : 0 < ‖n62_s_t x‖ := norm_pos_iff.2 ht
  have hc₁ : 0 ≤ c₁ := le_trans (by positivity) hN
  have hcr : 0 ≤ c * rc := mul_nonneg hc0 hrc
  set w := I * n62_s_t x * s with hw
  have hw' : w = ((-(c * rc) : ℝ) : ℂ) * n77_q12_E α1 + ((-u : ℝ) : ℂ) * n77_q12_E α2 := by
    rw [hw, n62_s_its, hs]
  have hτ : ∀ j < N, ‖n62_s_t x * ((j : ℂ) + 1 - 1 / 2)‖ ≤ c₁ := by
    intro j hj
    rw [norm_mul, show (j : ℂ) + 1 - 1 / 2 = ((j + 1 / 2 : ℝ) : ℂ) by push_cast; ring,
      Complex.norm_real, Real.norm_of_nonneg (by positivity)]
    have : (j : ℝ) + 1 ≤ N := by exact_mod_cast hj
    nlinarith
  have hseg : ∀ j < N, ∀ σ ∈ Icc (0 : ℝ) 1, ∀ m : ℤ,
      d ≤ ‖(σ : ℂ) * (w + n62_s_t x * ((j : ℂ) + 1 - 1 / 2)) - I * π * (2 * m + 1)‖ := by
    intro j hj σ hσ m
    have hdist := n77_q14_dist (p := σ * (c * rc)) (q := σ * u) (mul_nonneg hσ.1 hcr)
      (mul_nonneg hσ.1 hu) h0 h12 h1 m
    have e : (σ : ℂ) * (w + n62_s_t x * ((j : ℂ) + 1 - 1 / 2)) - I * π * (2 * m + 1) =
        ((((-(σ * (c * rc))) : ℝ) : ℂ) * n77_q12_E α1 + ((-(σ * u) : ℝ) : ℂ) * n77_q12_E α2 -
          I * π * (2 * m + 1)) + (σ : ℂ) * (n62_s_t x * ((j : ℂ) + 1 - 1 / 2)) := by
      rw [hw']; push_cast; ring
    rw [e]
    have h2 : ‖(σ : ℂ) * (n62_s_t x * ((j : ℂ) + 1 - 1 / 2))‖ ≤ c₁ := by
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hσ.1]
      have := hτ j hj
      nlinarith [hσ.2, norm_nonneg (n62_s_t x * ((j : ℂ) + 1 - 1 / 2))]
    have := norm_sub_norm_le (((((-(σ * (c * rc))) : ℝ) : ℂ) * n77_q12_E α1 +
      ((-(σ * u) : ℝ) : ℂ) * n77_q12_E α2 - I * π * (2 * m + 1)))
      (-((σ : ℂ) * (n62_s_t x * ((j : ℂ) + 1 - 1 / 2))))
    rw [sub_neg_eq_add, norm_neg] at this
    linarith
  have hwn : ‖w‖ ≤ c * rc + u := by
    rw [hw']
    refine (norm_add_le _ _).trans ?_
    rw [norm_mul, norm_mul, n77_q12_E_norm, n77_q12_E_norm, Complex.norm_real,
      Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs, abs_neg, abs_neg,
      abs_of_nonneg hcr, abs_of_nonneg hu]
    simp
  refine ⟨(n77_q11_D_le hd0 hd1 ht hN hseg).trans (Real.exp_le_exp.2 ?_), ?_⟩
  · have hL := (n77_m9_L_pos hd0 hd1).le
    have : ‖w‖ / ‖n62_s_t x‖ ≤ (c * rc + u) / ‖n62_s_t x‖ :=
      div_le_div_of_nonneg_right hwn htn.le
    nlinarith [mul_nonneg hL hc₁]
  · have hD := n77_q11_D_diff (t := n62_s_t x) (w₀ := w) (N := N) hd0 fun j hj m ↦ by
      have := hseg j hj 1 ⟨zero_le_one, le_rfl⟩ m
      simpa using this
    exact hD.comp s (differentiableAt_id.const_mul (I * n62_s_t x))

/-- The geometric hypotheses of the one-bend left contour at `x` (`μ = 1/20`, `s₀ = 1/4`). -/
def n77_q14_GL (x : ℂ) (α1 α2 rc θm : ℝ) : Prop :=
  n77_q14_Xh (1 / 4) x ∧ 0 ≤ α2 ∧ α2 ≤ α1 ∧ α1 < π / 2 ∧ 0 < rc ∧ |α1 - arg x| ≤ θm ∧
    |α2 - arg x| ≤ θm ∧ θm < π / 2 ∧ Real.sin (2 * α2 - arg x) < 0 ∧
    1 / 20 * Real.sin α1 ≤ Real.cos α1 ∧ 1 / 20 * Real.sin α2 ≤ Real.cos α2

/-- The constant `K_B = K_W c_K(θ_m)`. -/
def n77_q14_KB (θm : ℝ) : ℝ := n77_m9_WK (1 / 20) (1 / 4) * n77_m9_cK θm

lemma n77_q14_KB_pos {θm : ℝ} (hθ : 0 < Real.cos θm) : 0 < n77_q14_KB θm := by
  unfold n77_q14_KB n77_m9_WK; have := n77_m9_cK_pos hθ; positivity

lemma n77_q14_GL_cos {x : ℂ} {α1 α2 rc θm : ℝ} (hg : n77_q14_GL x α1 α2 rc θm) :
    0 < Real.cos θm := by
  obtain ⟨-, -, -, -, -, h1, -, hθ, -⟩ := hg
  exact Real.cos_pos_of_mem_Ioo ⟨by linarith [(abs_nonneg _).trans h1, Real.pi_pos], hθ⟩

/-- **`H_a` on the swept region**: `|H_a(s)| ≤ K_B e^{ψ_L(ε, a, w)/|t|}`. -/
theorem n77_q14_H_W {x : ℂ} {α1 α2 rc θm : ℝ} (hg : n77_q14_GL x α1 α2 rc θm) {c u : ℝ}
    (hc0 : 0 ≤ c) (hu : 0 ≤ u) {s : ℂ}
    (hs : 2 * π * x * s = ((-(c * rc) : ℝ) : ℂ) * n77_q12_E α1 + ((-u : ℝ) : ℂ) * n77_q12_E α2)
    (a : ℝ) :
    ‖n77_m9_H x a s‖ ≤
      n77_q14_KB θm * Real.exp (n77_q9_psiL (arg x) a (2 * π * x * s) / ‖n62_s_t x‖) := by
  have hθc := n77_q14_GL_cos hg
  obtain ⟨hx, h0, h12, h1, hrc, hθ1, hθ2, hθ, -, hμ1, hμ2⟩ := hg
  have hpi := Real.pi_pos
  have hcr : 0 ≤ c * rc := mul_nonneg hc0 hrc.le
  have hcone := n77_q14_cone_s hx.1 hcr hu hθ1 hθ2 hθ.le hs
  have hc := n77_q14_cone hcr hu h0 h12 h1.le (by norm_num) hμ1 hμ2
    (n77_q14_t_cone hx (by norm_num) (by norm_num))
  rw [← hs] at hc
  have hre : (2 * π * x * s).re ≤ 0 := by
    rw [hs, n77_q12_lin_re]
    have := Real.cos_nonneg_of_mem_Icc (x := α1) ⟨by linarith, h1.le⟩
    have := Real.cos_nonneg_of_mem_Icc (x := α2) ⟨by linarith, by linarith⟩
    nlinarith
  have h := n77_q14_H_pt hx (by norm_num : (0 : ℝ) < 1 / 20) hθc hcone hc hre a
  rw [n77_q14_psiL_eq hre] at h
  exact h

/-- **The exponent on the far part of `W_L`**: for `w = w₀ − uE(α₂)`, `|w₀| ≤ r_c`, `Re w ≤ 0`,
`ψ_L(ε, a, w) ≤ ½ sin(2α₂ − ε)u² + (r_c + 2π|a|)u + r_c²/2 + 2π|a|r_c + π²/4`. -/
theorem n77_q14_farL {ε α2 a rc u : ℝ} (hu : 0 ≤ u) {w0 : ℂ} (hw0 : ‖w0‖ ≤ rc)
    (hre : (w0 - u * n77_q12_E α2).re ≤ 0) :
    n77_q9_psiL ε a (w0 - u * n77_q12_E α2) ≤
      Real.sin (2 * α2 - ε) / 2 * u ^ 2 + (rc + 2 * π * |a|) * u + rc ^ 2 / 2 +
        2 * π * |a| * rc + π ^ 2 / 4 := by
  have hpi := Real.pi_pos
  set w := w0 - u * n77_q12_E α2 with hw
  have hrc : 0 ≤ rc := (norm_nonneg _).trans hw0
  have hE : ‖cexp (-((ε : ℂ) * I))‖ = 1 := by
    rw [show -((ε : ℂ) * I) = ((-ε : ℝ) : ℂ) * I by push_cast; ring]
    exact Complex.norm_exp_ofReal_mul_I _
  have hLi : ‖Li2c (-cexp w)‖ ≤ π ^ 2 / 6 := by
    rw [n66_Li2_eq hre]
    refine n46_norm_Li2_le ?_
    rw [norm_neg, Complex.norm_exp]
    exact Real.exp_le_one_iff.2 hre
  have hwn : ‖w‖ ≤ rc + u := by
    rw [hw]; refine (norm_sub_le _ _).trans ?_
    rw [norm_mul, n77_q12_E_norm, Complex.norm_real, Real.norm_of_nonneg hu]; linarith
  have hsq : -(w ^ 2 / 2) = -((u ^ 2 / 2 : ℝ) : ℂ) * n77_q12_E (2 * α2) -
      (w0 ^ 2 / 2 - u * w0 * n77_q12_E α2) := by
    rw [hw, show n77_q12_E (2 * α2) = n77_q12_E α2 * n77_q12_E α2 by
      rw [n77_q12_E_mul]; ring_nf]
    push_cast; ring
  have hmain : (I * cexp (-((ε : ℂ) * I)) * (-((u ^ 2 / 2 : ℝ) : ℂ) * n77_q12_E (2 * α2))).re =
      Real.sin (2 * α2 - ε) / 2 * u ^ 2 := by
    have e : I * cexp (-((ε : ℂ) * I)) * (-((u ^ 2 / 2 : ℝ) : ℂ) * n77_q12_E (2 * α2)) =
        ((u ^ 2 / 2 : ℝ) : ℂ) * (-I * n77_q12_E (2 * α2 - ε)) := by
      rw [show n77_q12_E (2 * α2 - ε) = n77_q12_E (2 * α2) * cexp (-((ε : ℂ) * I)) by
        unfold n77_q12_E; rw [← Complex.exp_add]; push_cast; ring_nf]
      ring
    rw [e, re_ofReal_mul]
    simp only [neg_mul, Complex.neg_re, Complex.mul_re, Complex.I_re, Complex.I_im,
      n77_q12_E_re, n77_q12_E_im]
    ring
  have hrest : ‖I * cexp (-((ε : ℂ) * I)) * (w0 ^ 2 / 2 - u * w0 * n77_q12_E α2)‖ ≤
      rc ^ 2 / 2 + rc * u := by
    rw [norm_mul, norm_mul, norm_I, hE, one_mul, one_mul]
    refine (norm_sub_le _ _).trans ?_
    rw [norm_mul, norm_mul, n77_q12_E_norm, norm_div, norm_pow, Complex.norm_real,
      Real.norm_of_nonneg hu]
    simp only [Complex.norm_ofNat, mul_one]
    have := pow_le_pow_left₀ (norm_nonneg _) hw0 2
    nlinarith [norm_nonneg w0]
  unfold n77_q9_psiL
  rw [hsq]
  have h1 : (I * cexp (-((ε : ℂ) * I)) * (-((u ^ 2 / 2 : ℝ) : ℂ) * n77_q12_E (2 * α2) -
      (w0 ^ 2 / 2 - u * w0 * n77_q12_E α2) + Li2c (-cexp w) + (π : ℂ) ^ 2 / 12)).re =
      (I * cexp (-((ε : ℂ) * I)) * (-((u ^ 2 / 2 : ℝ) : ℂ) * n77_q12_E (2 * α2))).re -
      (I * cexp (-((ε : ℂ) * I)) * (w0 ^ 2 / 2 - u * w0 * n77_q12_E α2)).re +
      (I * cexp (-((ε : ℂ) * I)) * Li2c (-cexp w)).re +
      (I * cexp (-((ε : ℂ) * I)) * ((π : ℂ) ^ 2 / 12)).re := by
    simp only [mul_add, mul_sub, Complex.add_re, Complex.sub_re]
  rw [h1, hmain]
  have b1' := Complex.abs_re_le_norm (I * cexp (-((ε : ℂ) * I)) *
    (w0 ^ 2 / 2 - u * w0 * n77_q12_E α2))
  have b2 := Complex.abs_re_le_norm (I * cexp (-((ε : ℂ) * I)) * Li2c (-cexp w))
  rw [norm_mul, norm_mul, norm_I, hE, one_mul, one_mul] at b2
  have b3 := Complex.abs_re_le_norm (I * cexp (-((ε : ℂ) * I)) * ((π : ℂ) ^ 2 / 12))
  rw [norm_mul, norm_mul, norm_I, hE, one_mul, one_mul] at b3
  have hp2 : ‖(π : ℂ) ^ 2 / 12‖ = π ^ 2 / 12 := by
    rw [norm_div, norm_pow, Complex.norm_real, Real.norm_of_nonneg hpi.le]; norm_num
  rw [hp2] at b3
  have b4 := Complex.abs_re_le_norm (w * cexp (-((ε : ℂ) * I)))
  rw [norm_mul, hE, mul_one] at b4
  have b5 : 2 * π * a * (w * cexp (-((ε : ℂ) * I))).re ≤ 2 * π * |a| * (rc + u) := by
    have h6 : a * (w * cexp (-((ε : ℂ) * I))).re ≤ |a| * (rc + u) := by
      calc _ ≤ |a * (w * cexp (-((ε : ℂ) * I))).re| := le_abs_self _
        _ = |a| * |(w * cexp (-((ε : ℂ) * I))).re| := abs_mul _ _
        _ ≤ |a| * (rc + u) := mul_le_mul_of_nonneg_left (b4.trans hwn) (abs_nonneg _)
    nlinarith
  have := abs_le.1 (b1'.trans hrest); have := abs_le.1 (b2.trans hLi); have := abs_le.1 b3
  nlinarith

/-- The hypotheses of the one-bend left contour at `x`: geometry and the descent inequalities of
Lemma P387 for the parameter `a` on `L₁` and `L₂`. -/
def n77_q14_BHL (x : ℂ) (a κ α1 α2 rc θm : ℝ) : Prop :=
  n77_q14_GL x α1 α2 rc θm ∧
    (∀ ρ : ℝ, 0 ≤ ρ → ρ ≤ rc →
      n77_q9_psiL (arg x) a (-(ρ : ℂ) * n77_q12_E α1) ≤ -(κ * ρ)) ∧
    (∀ u : ℝ, 0 ≤ u → n77_q9_psiL (arg x) a (-(rc : ℂ) * n77_q12_E α1 -
      u * n77_q12_E α2) ≤ -(κ * (u + rc)))

/-- **The integrand bound on `L₁ ∪ L₂`** (Lemma P386 (2)(c)). -/
theorem n77_q14_contour_bd {x : ℂ} {a κ α1 α2 rc θm : ℝ} (hB : n77_q14_BHL x a κ α1 α2 rc θm)
    {c u : ℝ} (hc0 : 0 ≤ c) (hc1 : c ≤ 1) (hu : 0 ≤ u) (hcu : u = 0 ∨ c = 1) {s : ℂ}
    (hs : 2 * π * x * s = ((-(c * rc) : ℝ) : ℂ) * n77_q12_E α1 + ((-u : ℝ) : ℂ) * n77_q12_E α2) :
    ‖n77_m9_H x a s‖ ≤ n77_q14_KB θm * Real.exp (-(κ * (c * rc + u)) / ‖n62_s_t x‖) := by
  obtain ⟨hg, hD1, hD2⟩ := hB
  have hθc := n77_q14_GL_cos hg
  have htn : 0 < ‖n62_s_t x‖ := norm_pos_iff.2 (n62_s_t_ne hg.1.1)
  have h := n77_q14_H_W hg hc0 hu hs a
  refine h.trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.2
    (div_le_div_of_nonneg_right ?_ htn.le)) (n77_q14_KB_pos hθc).le)
  have hrc := hg.2.2.2.2.1
  rcases hcu with rfl | rfl
  · have e : 2 * π * x * s = -((c * rc : ℝ) : ℂ) * n77_q12_E α1 := by rw [hs]; push_cast; ring
    rw [e, add_zero]
    exact hD1 _ (mul_nonneg hc0 hrc.le) (by nlinarith)
  · have e : 2 * π * x * s = -(rc : ℂ) * n77_q12_E α1 - u * n77_q12_E α2 := by
      rw [hs]; push_cast; ring
    rw [e]; linarith [hD2 u hu]

/-- **`H_a·D_N` is holomorphic on the swept region.** -/
theorem n77_q14_f_diff {x : ℂ} {α1 α2 rc θm : ℝ} (hg : n77_q14_GL x α1 α2 rc θm) {d : ℝ}
    (hd0 : 0 < d) (hd1 : d ≤ 1) {N : ℕ} {c₁ : ℝ} (hN : N * ‖n62_s_t x‖ ≤ c₁)
    (hdX : d ≤ π * Real.cos α1 - c₁) {c u : ℝ} (hc0 : 0 ≤ c) (hu : 0 ≤ u) {s : ℂ}
    (hs : 2 * π * x * s = ((-(c * rc) : ℝ) : ℂ) * n77_q12_E α1 + ((-u : ℝ) : ℂ) * n77_q12_E α2)
    (a : ℝ) :
    DifferentiableAt ℂ (fun s ↦ n77_m9_H x a s * n43_D (n62_s_t x) (I * n62_s_t x * s) N) s := by
  obtain ⟨hx, h0, h12, h1, hrc, hθ1, hθ2, hθ, -⟩ := hg
  have hpi := Real.pi_pos
  have hcr : 0 ≤ c * rc := mul_nonneg hc0 hrc.le
  have hθc : 0 < Real.cos θm := Real.cos_pos_of_mem_Ioo
    ⟨by linarith [(abs_nonneg _).trans hθ1], hθ⟩
  have hcone := n77_q14_cone_s hx.1 hcr hu hθ1 hθ2 hθ.le hs
  have hre : (2 * π * x * s).re ≤ 0 := by
    rw [hs, n77_q12_lin_re]
    have := Real.cos_nonneg_of_mem_Icc (x := α1) ⟨by linarith, h1.le⟩
    have := Real.cos_nonneg_of_mem_Icc (x := α2) ⟨by linarith, by linarith⟩
    nlinarith
  have hres : s.re ≠ 0 ∨ s = 0 := by
    rcases eq_or_ne s 0 with h | h
    · exact Or.inr h
    · left; have := norm_pos_iff.2 h; nlinarith
  exact (n77_q14_H_diff hx.1 (n77_q14_Xh_im hx) hre hres a).mul
    (n77_q14_D_W h0 h12 h1.le hrc.le hx.1 hd0 hd1 hN hdX hc0 hu hs).2

/-- **The integrand on `L₁ ∪ L₂`**: `|H_a·D_N| ≤ K_B e^{−νN}e^{−(κ/2)|w|/|t|}`. -/
theorem n77_q14_f_bd {x : ℂ} {a κ α1 α2 rc θm : ℝ} (hB : n77_q14_BHL x a κ α1 α2 rc θm) {d : ℝ}
    (hd0 : 0 < d) (hd1 : d ≤ 1) {N : ℕ} {c₁ : ℝ} (hN : N * ‖n62_s_t x‖ ≤ c₁)
    (hdX : d ≤ π * Real.cos α1 - c₁) (hLc : n77_m9_L d * c₁ ≤ κ / 2) {c u : ℝ} (hc0 : 0 ≤ c)
    (hc1 : c ≤ 1) (hu : 0 ≤ u) (hcu : u = 0 ∨ c = 1) {s : ℂ}
    (hs : 2 * π * x * s = ((-(c * rc) : ℝ) : ℂ) * n77_q12_E α1 + ((-u : ℝ) : ℂ) * n77_q12_E α2) :
    ‖n77_m9_H x a s * n43_D (n62_s_t x) (I * n62_s_t x * s) N‖ ≤
      n77_q14_KB θm * Real.exp (-((Real.log 2 - n77_m9_L d * c₁) * N)) *
        Real.exp (-(κ / 2 * ((c * rc + u) / ‖n62_s_t x‖))) := by
  have hg := hB.1
  obtain ⟨hx, h0, h12, h1, hrc, -⟩ := hB.1
  have hH := n77_q14_contour_bd hB hc0 hc1 hu hcu hs
  have hD := (n77_q14_D_W h0 h12 h1.le hrc.le hx.1 hd0 hd1 hN hdX hc0 hu hs).1
  have htn : 0 < ‖n62_s_t x‖ := norm_pos_iff.2 (n62_s_t_ne hx.1)
  have hq : 0 ≤ (c * rc + u) / ‖n62_s_t x‖ := by
    have := mul_nonneg hc0 hrc.le; positivity
  have hKB := (n77_q14_KB_pos (n77_q14_GL_cos hg)).le
  rw [norm_mul]
  calc _ ≤ n77_q14_KB θm * Real.exp (-(κ * (c * rc + u)) / ‖n62_s_t x‖) *
        Real.exp (-((Real.log 2 - n77_m9_L d * c₁) * N) +
          n77_m9_L d * c₁ * ((c * rc + u) / ‖n62_s_t x‖)) :=
        mul_le_mul hH hD (norm_nonneg _) (by positivity)
    _ ≤ _ := by
        set q := (c * rc + u) / ‖n62_s_t x‖
        have key : -(κ * (c * rc + u)) / ‖n62_s_t x‖ +
            (-((Real.log 2 - n77_m9_L d * c₁) * N) + n77_m9_L d * c₁ * q) ≤
            -((Real.log 2 - n77_m9_L d * c₁) * N) + -(κ / 2 * q) := by
          have e : -(κ * (c * rc + u)) / ‖n62_s_t x‖ = -(κ * q) := by
            simp only [q]; ring
          rw [e]; nlinarith
        rw [mul_assoc, ← Real.exp_add, mul_assoc (n77_q14_KB θm), ← Real.exp_add]
        exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 key) hKB

/-- The quadratic exponent on the far part of the swept region. -/
def n77_q14_Q (ε α2 a rc κ u : ℝ) : ℝ :=
  Real.sin (2 * α2 - ε) / 2 * u ^ 2 + (rc + 2 * π * |a|) * u + rc ^ 2 / 2 + 2 * π * |a| * rc +
    π ^ 2 / 4 + κ / 2 * (rc + u)

/-- **`H_a·D_N` on the far part of the swept region.** -/
theorem n77_q14_f_far {x : ℂ} {α1 α2 rc θm : ℝ} (hg : n77_q14_GL x α1 α2 rc θm) {a κ d : ℝ}
    (hd0 : 0 < d) (hd1 : d ≤ 1) {N : ℕ} {c₁ : ℝ} (hN : N * ‖n62_s_t x‖ ≤ c₁)
    (hdX : d ≤ π * Real.cos α1 - c₁) (hLc : n77_m9_L d * c₁ ≤ κ / 2) {c u : ℝ} (hc0 : 0 ≤ c)
    (hc1 : c ≤ 1) (hu : 0 ≤ u) {s : ℂ}
    (hs : 2 * π * x * s = ((-(c * rc) : ℝ) : ℂ) * n77_q12_E α1 + ((-u : ℝ) : ℂ) * n77_q12_E α2) :
    ‖n77_m9_H x a s * n43_D (n62_s_t x) (I * n62_s_t x * s) N‖ ≤
      n77_q14_KB θm * Real.exp (-((Real.log 2 - n77_m9_L d * c₁) * N)) *
        Real.exp (n77_q14_Q (arg x) α2 a rc κ u / ‖n62_s_t x‖) := by
  have hg0 := hg
  obtain ⟨hx, h0, h12, h1, hrc, -⟩ := hg0
  have hpi := Real.pi_pos
  have htn : 0 < ‖n62_s_t x‖ := norm_pos_iff.2 (n62_s_t_ne hx.1)
  have hcr : 0 ≤ c * rc := mul_nonneg hc0 hrc.le
  have hcr1 : c * rc ≤ rc := by have := mul_le_mul_of_nonneg_right hc1 hrc.le; linarith
  have hH := n77_q14_H_W hg hc0 hu hs a
  have hre : (2 * π * x * s).re ≤ 0 := by
    rw [hs, n77_q12_lin_re]
    have := Real.cos_nonneg_of_mem_Icc (x := α1) ⟨by linarith, h1.le⟩
    have := Real.cos_nonneg_of_mem_Icc (x := α2) ⟨by linarith, by linarith⟩
    nlinarith
  have hw0 : ‖((-(c * rc) : ℝ) : ℂ) * n77_q12_E α1‖ ≤ rc := by
    rw [norm_mul, n77_q12_E_norm, Complex.norm_real, Real.norm_eq_abs, abs_neg,
      abs_of_nonneg hcr]; linarith
  have hsw : 2 * π * x * s = ((-(c * rc) : ℝ) : ℂ) * n77_q12_E α1 - (u : ℂ) * n77_q12_E α2 := by
    rw [hs]; push_cast; ring
  have hfar := n77_q14_farL (ε := arg x) (a := a) hu hw0 (by rw [← hsw]; exact hre)
  rw [← hsw] at hfar
  have hD := (n77_q14_D_W h0 h12 h1.le hrc.le hx.1 hd0 hd1 hN hdX hc0 hu hs).1
  have hc₁ : 0 ≤ c₁ := le_trans (by positivity) hN
  have hL := (n77_m9_L_pos hd0 hd1).le
  have hKB := (n77_q14_KB_pos (n77_q14_GL_cos hg)).le
  rw [norm_mul]
  calc _ ≤ n77_q14_KB θm * Real.exp ((Real.sin (2 * α2 - arg x) / 2 * u ^ 2 +
        (rc + 2 * π * |a|) * u + rc ^ 2 / 2 + 2 * π * |a| * rc + π ^ 2 / 4) / ‖n62_s_t x‖) *
        Real.exp (-((Real.log 2 - n77_m9_L d * c₁) * N) +
          n77_m9_L d * c₁ * ((c * rc + u) / ‖n62_s_t x‖)) := by
        refine mul_le_mul (hH.trans ?_) hD (norm_nonneg _) (by positivity)
        exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.2
          (div_le_div_of_nonneg_right hfar htn.le)) hKB
    _ ≤ _ := by
        rw [mul_assoc, ← Real.exp_add, mul_assoc (n77_q14_KB θm), ← Real.exp_add]
        refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_) hKB
        unfold n77_q14_Q
        have h1 : n77_m9_L d * c₁ * ((c * rc + u) / ‖n62_s_t x‖) ≤
            κ / 2 * ((rc + u) / ‖n62_s_t x‖) := by
          have : (c * rc + u) / ‖n62_s_t x‖ ≤ (rc + u) / ‖n62_s_t x‖ :=
            div_le_div_of_nonneg_right (by linarith) htn.le
          have h0 : 0 ≤ (c * rc + u) / ‖n62_s_t x‖ := by positivity
          have hk : 0 ≤ κ / 2 := by linarith [mul_nonneg hL hc₁]
          calc n77_m9_L d * c₁ * ((c * rc + u) / ‖n62_s_t x‖)
              ≤ κ / 2 * ((c * rc + u) / ‖n62_s_t x‖) := mul_le_mul_of_nonneg_right hLc h0
            _ ≤ _ := mul_le_mul_of_nonneg_left this hk
        have e : (Real.sin (2 * α2 - arg x) / 2 * u ^ 2 + (rc + 2 * π * |a|) * u + rc ^ 2 / 2 +
            2 * π * |a| * rc + π ^ 2 / 4 + κ / 2 * (rc + u)) / ‖n62_s_t x‖ =
            (Real.sin (2 * α2 - arg x) / 2 * u ^ 2 + (rc + 2 * π * |a|) * u + rc ^ 2 / 2 +
            2 * π * |a| * rc + π ^ 2 / 4) / ‖n62_s_t x‖ + κ / 2 * ((rc + u) / ‖n62_s_t x‖) := by
          ring
        rw [e]; linarith

/-- A threshold beyond which the far exponent is `≤ −u`. -/
def n77_q14_Uth (a rc κ q : ℝ) : ℝ :=
  ((rc + 2 * π * |a|) + κ / 2 + 1 + |rc ^ 2 / 2 + 2 * π * |a| * rc + π ^ 2 / 4 + κ / 2 * rc|) /
    (-q) + 1

lemma n77_q14_U_props {ε α2 a rc κ : ℝ} (hq : Real.sin (2 * α2 - ε) < 0) (hrc : 0 ≤ rc)
    (hκ : 0 ≤ κ) {u : ℝ}
    (hu : n77_q14_Uth a rc κ (Real.sin (2 * α2 - ε) / 2) ≤ u) :
    0 < u ∧ n77_q14_Q ε α2 a rc κ u ≤ -u := by
  have hpi := Real.pi_pos
  set q := Real.sin (2 * α2 - ε) / 2
  have hq0 : 0 < -q := by simp only [q]; linarith
  set B1 := (rc + 2 * π * |a|) + κ / 2
  set B0 := rc ^ 2 / 2 + 2 * π * |a| * rc + π ^ 2 / 4 + κ / 2 * rc
  have hB3 : 0 ≤ (B1 + 1 + |B0|) / (-q) := by
    have : 0 ≤ B1 + 1 + |B0| := by
      have := abs_nonneg B0; have := abs_nonneg a
      simp only [B1]; positivity
    positivity
  have hUe : n77_q14_Uth a rc κ q = (B1 + 1 + |B0|) / (-q) + 1 := rfl
  rw [hUe] at hu
  refine ⟨by linarith, ?_⟩
  have h4 : (B1 + 1 + |B0|) / (-q) ≤ u := by linarith
  rw [div_le_iff₀ hq0] at h4
  have h5 : 1 ≤ u := by linarith
  have h7 : B0 ≤ |B0| * u := by
    have := le_abs_self B0; have := abs_nonneg B0; nlinarith
  have e : n77_q14_Q ε α2 a rc κ u = q * u ^ 2 + B1 * u + B0 := by
    unfold n77_q14_Q; simp only [q, B1, B0]; ring
  rw [e]
  have h6 : q * u ^ 2 ≤ -((B1 + 1 + |B0|) * u) := by nlinarith
  nlinarith

end MockTheta.N77
