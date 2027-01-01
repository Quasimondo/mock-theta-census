module

public import MockTheta.N63FLemmaS
public import MockTheta.N77P9F
import Mathlib.Tactic

/-!
# v279 Lemma P382 (1): v16 Lemma S on every sector `|arg x| ≤ ε_max < 90°`

Notation of `N63FLemmaS`: `Λ(w) = fadInt x w (1/2)`, `t = −2πix`,
`Li_{2−2j}(−e^w) = n63_f_Li j w`, the main term `n63_f_S K t w`. The proof of `N63FLemmaS` with the
cone `‖x‖ ≤ 2·Re x`, `‖x‖ ≤ ¼` replaced by `‖x‖ ≤ κ·Re x`, `2κ‖x‖ ≤ 1`, `κ ≥ 2`: the point
`u = πxσ` (`0 ≤ Im σ ≤ ½`) has `‖u‖ ≤ 1` or `‖u‖ ≤ 10κ·|Re u|` (`n77_p9_cone_u`), and the
expansion of `1/sinh u` (`QSeries.Analytic.n63_f_inv_sinh` with `L = 10κ`) is used as there.

* `n77_p9_lemmaS_sector`: Lemma S on the sector `κ`;
* `n77_p9_lemmaP382_1` (tagged): on `|arg x| ≤ ε_max`, `|x| ≤ min(¼, ½cos ε_max)`.
-/

@[expose] public section

open Complex Set Filter Topology MeasureTheory QSeries.Analytic Finset
open scoped Real Nat Interval

noncomputable section

namespace MockTheta.N77

open MockTheta.V189 MockTheta.N49 MockTheta.N63

/-- On the sector `‖x‖ ≤ κ·Re x`, `2κ‖x‖ ≤ 1` (`κ ≥ 2`), the point `u = πxσ`, `σ = τ + is`,
`0 ≤ s ≤ ½`, satisfies `‖u‖ ≤ 1` or `‖u‖ ≤ 10κ·|Re u|`. -/
lemma n77_p9_cone_u {x : ℂ} {κ : ℝ} (hκ : 2 ≤ κ) (hx : 2 * κ * ‖x‖ ≤ 1)
    (hcone : ‖x‖ ≤ κ * x.re) {τ s : ℝ} (hs0 : 0 ≤ s) (hs : s ≤ 1 / 2) :
    ‖(π : ℂ) * x * ((τ : ℂ) + s * I)‖ ≤ 1 ∨
      ‖(π : ℂ) * x * ((τ : ℂ) + s * I)‖ ≤ 10 * κ * |((π : ℂ) * x * ((τ : ℂ) + s * I)).re| := by
  have hpi0 := Real.pi_pos
  have hpi := Real.pi_lt_d2
  set σ : ℂ := (τ : ℂ) + s * I with hσ
  set u := (π : ℂ) * x * σ
  rcases le_or_gt ‖u‖ 1 with h | h
  · exact Or.inl h
  right
  have hnu : ‖u‖ = π * ‖x‖ * ‖σ‖ := by
    simp only [u, norm_mul, Complex.norm_real, Real.norm_of_nonneg hpi0.le]
  have hre : u.re = π * (x.re * τ - x.im * s) := by
    simp only [u, σ, mul_re, mul_im, ofReal_re, ofReal_im, add_re, add_im, I_re, I_im]
    ring
  have h4 : ‖σ‖ ^ 2 = τ ^ 2 + s ^ 2 := by rw [Complex.sq_norm, normSq_add_mul_I]
  have hsq : 1 < π ^ 2 * ‖x‖ ^ 2 * (τ ^ 2 + s ^ 2) := by
    have : 1 < ‖u‖ ^ 2 := by nlinarith
    rwa [hnu, mul_pow, mul_pow, h4] at this
  have hxn := norm_nonneg x
  have hx2 : 4 * κ ^ 2 * ‖x‖ ^ 2 ≤ 1 := by
    have := pow_le_one₀ (by positivity) hx (n := 2)
    nlinarith
  have hpi2 : π ^ 2 ≤ 3.15 ^ 2 := pow_le_pow_left₀ hpi0.le hpi.le 2
  have hs2 : s ^ 2 ≤ 1 / 4 := by nlinarith
  have hsq2 : 1 < 3.15 ^ 2 * ‖x‖ ^ 2 * (τ ^ 2 + 1 / 4) := by
    have : π ^ 2 * ‖x‖ ^ 2 * (τ ^ 2 + s ^ 2) ≤ 3.15 ^ 2 * ‖x‖ ^ 2 * (τ ^ 2 + 1 / 4) := by
      gcongr
    linarith
  have hκ2 : 4 * κ ^ 2 < 3.15 ^ 2 * (τ ^ 2 + 1 / 4) := by
    have h5 : 4 * κ ^ 2 * 1 < 4 * κ ^ 2 * (3.15 ^ 2 * ‖x‖ ^ 2 * (τ ^ 2 + 1 / 4)) := by
      have : 0 < 4 * κ ^ 2 := by positivity
      exact mul_lt_mul_of_pos_left hsq2 this
    have h6 : 4 * κ ^ 2 * (3.15 ^ 2 * ‖x‖ ^ 2 * (τ ^ 2 + 1 / 4)) =
        (4 * κ ^ 2 * ‖x‖ ^ 2) * (3.15 ^ 2 * (τ ^ 2 + 1 / 4)) := by ring
    have h7 : (4 * κ ^ 2 * ‖x‖ ^ 2) * (3.15 ^ 2 * (τ ^ 2 + 1 / 4)) ≤
        3.15 ^ 2 * (τ ^ 2 + 1 / 4) := by
      have : 0 ≤ 3.15 ^ 2 * (τ ^ 2 + 1 / 4) := by positivity
      nlinarith
    linarith
  have ht : 0.34 * κ ^ 2 ≤ τ ^ 2 := by nlinarith
  have hta : 0.58 * κ ≤ |τ| := by
    have h0 : (0.58 * κ) ^ 2 ≤ |τ| ^ 2 := by rw [sq_abs]; nlinarith
    exact (pow_le_pow_iff_left₀ (by positivity) (abs_nonneg τ) two_ne_zero).1 h0
  have hxi : |x.im| ≤ ‖x‖ := abs_im_le_norm x
  have hxr : 0 ≤ x.re := by nlinarith
  have hκ0 : 0 < κ := by linarith
  have hlow : ‖x‖ * (2 * |τ| - κ) / (2 * κ) ≤ |x.re * τ - x.im * s| := by
    have h1 : x.re * |τ| - |x.im| * s ≤ |x.re * τ - x.im * s| := by
      have := abs_sub_abs_le_abs_sub (x.re * τ) (x.im * s)
      rwa [abs_mul, abs_mul, abs_of_nonneg hxr, abs_of_nonneg hs0] at this
    have h2 : ‖x‖ * |τ| ≤ κ * x.re * |τ| := by gcongr
    have h3 : |x.im| * s ≤ ‖x‖ / 2 := by nlinarith [abs_nonneg x.im]
    rw [div_le_iff₀ (by positivity)]
    nlinarith [abs_nonneg τ]
  have hσb : ‖σ‖ ≤ 5 * (2 * |τ| - κ) := by
    have hA : 1.3 * |τ| ≤ 5 * (2 * |τ| - κ) := by linarith
    have hB : (1.3 * |τ|) ^ 2 ≤ (5 * (2 * |τ| - κ)) ^ 2 :=
      pow_le_pow_left₀ (by positivity) hA 2
    have hC : τ ^ 2 + s ^ 2 ≤ (1.3 * |τ|) ^ 2 := by
      rw [mul_pow, sq_abs]; nlinarith
    have h5 : ‖σ‖ ^ 2 ≤ (5 * (2 * |τ| - κ)) ^ 2 := by rw [h4]; linarith
    exact (pow_le_pow_iff_left₀ (norm_nonneg _) (by linarith) (by norm_num)).1 h5
  rw [hnu, hre, abs_mul, abs_of_pos hpi0]
  calc π * ‖x‖ * ‖σ‖ ≤ π * ‖x‖ * (5 * (2 * |τ| - κ)) := by gcongr
    _ = 10 * κ * (π * (‖x‖ * (2 * |τ| - κ) / (2 * κ))) := by field_simp; ring
    _ ≤ 10 * κ * (π * |x.re * τ - x.im * s|) := by gcongr

/-- **The remainder integrand on the line `Im σ = s`**, `0 < s ≤ ½`:
`|e^{−iwσ}r_K(πxσ)/(4σ sinh πσ)| ≤ e^{s Re w}·A·|x|^{2K−1}·e^{−ε|τ|/2}`. -/
lemma n77_p9_norm_F_le {κ : ℝ} {K : ℕ} (hK : 2 ≤ K) {C : ℝ} (hC0 : 0 ≤ C)
    (hC : ∀ u : ℂ, u ≠ 0 → (‖u‖ ≤ 1 ∨ ‖u‖ ≤ 10 * κ * |u.re|) →
      Complex.sinh u ≠ 0 ∧ ‖n63_f_r K u‖ ≤ C * ‖u‖ ^ (2 * K - 1))
    {x : ℂ} (hx0 : x ≠ 0) (hκ : 2 ≤ κ) (hx : 2 * κ * ‖x‖ ≤ 1)
    (hcone : ‖x‖ ≤ κ * x.re) {w : ℂ} {ε : ℝ}
    (hε : 0 < ε) (hw : |w.im| ≤ π - ε)
    {s : ℝ} (hs0 : 0 < s) (hs : s ≤ 1 / 2) (τ : ℝ) :
    ‖n63_f_F K x w ((τ : ℂ) + s * I)‖ ≤ Real.exp (s * w.re) *
      (C * π ^ (2 * K - 1) * Real.exp π / 4 *
        ((2 * K - 2)! * (2 / ε) ^ (2 * K - 2) * Real.exp (ε / 2))) *
      ‖x‖ ^ (2 * K - 1) * Real.exp (-(ε / 2 * |τ|)) := by
  have hpi := Real.pi_pos
  have hxn : 0 < ‖x‖ := norm_pos_iff.2 hx0
  have hcu := n77_p9_cone_u hκ hx hcone (τ := τ) hs0.le hs
  set σ : ℂ := (τ : ℂ) + s * I with hσ
  have hσn : s ≤ ‖σ‖ := by
    have := abs_im_le_norm σ; simpa [σ, abs_of_pos hs0] using this
  have hσ0 : 0 < ‖σ‖ := hs0.trans_le hσn
  have h2 := n63_f_two_norm_le_sinh (τ := τ) hs0.le hs
  set S := ‖Complex.sinh (π * σ)‖ with hSdef
  have hS0 : 0 < S := by linarith
  set u : ℂ := π * x * σ with hu
  have hun : ‖u‖ = π * ‖x‖ * ‖σ‖ := by
    rw [hu, norm_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hpi]
  have hu0 : u ≠ 0 := by
    intro h; rw [h, norm_zero] at hun
    have : 0 < π * ‖x‖ * ‖σ‖ := by positivity
    linarith
  obtain ⟨-, hr⟩ := hC u hu0 hcu
  set m := 2 * K - 2 with hm
  have hm1 : 2 * K - 1 = m + 1 := by omega
  set P : ℝ := m ! * (2 / ε) ^ m * Real.exp (ε / 2) with hP
  -- the norm of `F`
  have hnorm : ‖n63_f_F K x w σ‖ =
      Real.exp (w.im * τ) * Real.exp (s * w.re) * ‖n63_f_r K u‖ / (4 * ‖σ‖ * S) := by
    rw [n63_f_F, norm_div, norm_mul, norm_mul, norm_mul, Complex.norm_ofNat, hσ,
      norm_cexp_fad w s τ, Real.exp_add]
  rw [hnorm, div_le_iff₀ (by positivity)]
  -- `e^{τ Im w}|σ|^m ≤ e^π·S·P·e^{−ε|τ|/2}`
  have hE : Real.exp (w.im * τ) ≤ Real.exp (-(ε * |τ|)) * Real.exp (π * |τ|) := by
    rw [← Real.exp_add]; refine Real.exp_le_exp.2 ?_
    have : w.im * τ ≤ (π - ε) * |τ| := by
      calc w.im * τ ≤ |w.im| * |τ| := by rw [← abs_mul]; exact le_abs_self _
        _ ≤ (π - ε) * |τ| := mul_le_mul_of_nonneg_right hw (abs_nonneg _)
    linarith
  have hG := n63_f_G_le hK hs0 hs (τ := τ)
  rw [← hσ, ← hSdef, ← hm] at hG
  have hpe := n63_f_pow_exp_le hε m τ
  rw [← hP] at hpe
  have hkey : Real.exp (w.im * τ) * ‖σ‖ ^ m ≤
      Real.exp π * S * (P * Real.exp (-(ε / 2 * |τ|))) := by
    calc Real.exp (w.im * τ) * ‖σ‖ ^ m ≤
          Real.exp (-(ε * |τ|)) * (‖σ‖ ^ m * Real.exp (π * |τ|)) := by
          rw [mul_comm (‖σ‖ ^ m), ← mul_assoc]; gcongr
      _ ≤ Real.exp (-(ε * |τ|)) * (Real.exp π * (|τ| + 1) ^ m * S) := by gcongr
      _ = Real.exp π * S * ((|τ| + 1) ^ m * Real.exp (-(ε * |τ|))) := by ring
      _ ≤ _ := by gcongr
  have hru : ‖n63_f_r K u‖ ≤ C * (π ^ (2 * K - 1) * ‖x‖ ^ (2 * K - 1)) * (‖σ‖ ^ m * ‖σ‖) := by
    refine hr.trans (le_of_eq ?_)
    rw [hun, mul_pow, mul_pow, hm1, pow_succ]
    ring
  calc Real.exp (w.im * τ) * Real.exp (s * w.re) * ‖n63_f_r K u‖
      ≤ Real.exp (w.im * τ) * Real.exp (s * w.re) *
          (C * (π ^ (2 * K - 1) * ‖x‖ ^ (2 * K - 1)) * (‖σ‖ ^ m * ‖σ‖)) := by gcongr
    _ = Real.exp (s * w.re) * C * π ^ (2 * K - 1) * ‖x‖ ^ (2 * K - 1) * ‖σ‖ *
          (Real.exp (w.im * τ) * ‖σ‖ ^ m) := by ring
    _ ≤ Real.exp (s * w.re) * C * π ^ (2 * K - 1) * ‖x‖ ^ (2 * K - 1) * ‖σ‖ *
          (Real.exp π * S * (P * Real.exp (-(ε / 2 * |τ|)))) := by gcongr
    _ = _ := by ring

/-- `F` is holomorphic on `0 < Im σ ≤ ½`. -/
lemma n77_p9_differentiableAt_F {κ : ℝ} {K : ℕ}
    (hKs : ∀ u : ℂ, u ≠ 0 → (‖u‖ ≤ 1 ∨ ‖u‖ ≤ 10 * κ * |u.re|) → Complex.sinh u ≠ 0)
    {x : ℂ} (hx0 : x ≠ 0) (hκ : 2 ≤ κ) (hx : 2 * κ * ‖x‖ ≤ 1)
    (hcone : ‖x‖ ≤ κ * x.re) (w : ℂ) {z : ℂ}
    (hz0 : 0 < z.im) (hz : z.im ≤ 1 / 2) :
    DifferentiableAt ℂ (n63_f_F K x w) z := by
  have hpi := Real.pi_pos
  have hz' : z = (z.re : ℂ) + z.im * I := (Complex.re_add_im z).symm
  have h2 := n63_f_two_norm_le_sinh (τ := z.re) hz0.le hz
  rw [← hz'] at h2
  have hzn : 0 < ‖z‖ := by
    have := abs_im_le_norm z; rw [abs_of_pos hz0] at this; linarith
  have hz0' : z ≠ 0 := norm_pos_iff.1 hzn
  have hS : Complex.sinh (π * z) ≠ 0 := by
    intro h; rw [h, norm_zero] at h2; linarith
  have hu0 : (π : ℂ) * x * z ≠ 0 :=
    mul_ne_zero (mul_ne_zero (by exact_mod_cast hpi.ne') hx0) hz0'
  have hcu := n77_p9_cone_u hκ hx hcone (τ := z.re) hz0.le hz
  rw [← hz'] at hcu
  have hSx := hKs _ hu0 hcu
  have hden : 4 * z * Complex.sinh (π * z) ≠ 0 := mul_ne_zero (mul_ne_zero (by norm_num) hz0') hS
  have hr : DifferentiableAt ℂ (n63_f_r K) ((π : ℂ) * x * z) := by
    unfold n63_f_r
    refine (differentiableAt_const _ |>.div Complex.differentiableAt_sinh hSx).sub ?_
    refine DifferentiableAt.fun_sum fun j _ ↦ ?_
    exact ((differentiableAt_const _).mul (differentiableAt_id.pow _)).div differentiableAt_id hu0
  have hr' : DifferentiableAt ℂ (fun σ : ℂ ↦ n63_f_r K (π * x * σ)) z :=
    hr.comp z (by fun_prop)
  unfold n63_f_F
  refine DifferentiableAt.div ?_ (by fun_prop) hden
  exact (by fun_prop : DifferentiableAt ℂ (fun σ : ℂ ↦ cexp (-(I * w * σ))) z).mul hr'

/-- **v16 Lemma S on the sector `‖x‖ ≤ κ·Re x`, `2κ‖x‖ ≤ 1`** (`κ ≥ 2`): for every `K ≥ 2`
and `ε₁ > 0` there is `C > 0` with
`‖−Λ(w) − Σ_{j<K} B_{2j}(½)/(2j)!·t^{2j}/t·Li_{2−2j}(−e^w)‖ ≤ C‖t‖^{2K−1}` for `|Im w| ≤ π − ε₁`. -/
theorem n77_p9_lemmaS_sector {κ : ℝ} (hκ : 2 ≤ κ) {K : ℕ} (hK : 2 ≤ K) {ε : ℝ} (hε : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∀ x : ℂ, x ≠ 0 → 2 * κ * ‖x‖ ≤ 1 → ‖x‖ ≤ κ * x.re →
      ∀ w : ℂ, |w.im| ≤ π - ε →
        ‖-fadInt x w (1 / 2) - n63_f_S K (-2 * π * I * x) w‖ ≤
          C * ‖-2 * π * I * x‖ ^ (2 * K - 1) := by
  obtain ⟨C0, hC00, hC0⟩ := n63_f_inv_sinh (K := K) (by omega) (L := 10 * κ) (by positivity)
  have hpi := Real.pi_pos
  set A : ℝ := C0 * π ^ (2 * K - 1) * Real.exp π / 4 *
    ((2 * K - 2)! * (2 / ε) ^ (2 * K - 2) * Real.exp (ε / 2)) with hA
  have hA0 : 0 ≤ A := by positivity
  refine ⟨Real.exp 1 * A * (4 / ε) + 1, by positivity, fun x hx0 hx hcone w hw ↦ ?_⟩
  have hxn : 0 < ‖x‖ := norm_pos_iff.2 hx0
  have hwπ : |w.im| < π := by linarith
  have hr : ∀ u : ℂ, u ≠ 0 → (‖u‖ ≤ 1 ∨ ‖u‖ ≤ 10 * κ * |u.re|) →
      Complex.sinh u ≠ 0 ∧ ‖n63_f_r K u‖ ≤ C0 * ‖u‖ ^ (2 * K - 1) := hC0
  have hKs : ∀ u : ℂ, u ≠ 0 → (‖u‖ ≤ 1 ∨ ‖u‖ ≤ 10 * κ * |u.re|) → Complex.sinh u ≠ 0 :=
    fun u h1 h2 ↦ (hr u h1 h2).1
  set c : ℝ := 1 / (2 * (1 + |w.re|)) with hc
  have hc0 : 0 < c := by positivity
  have hc2 : c ≤ 1 / 2 := by
    rw [hc]; gcongr; linarith [abs_nonneg w.re]
  have hcw : c * w.re ≤ 1 := by
    have h1 : c * w.re ≤ c * |w.re| := mul_le_mul_of_nonneg_left (le_abs_self _) hc0.le
    have h2 : c * |w.re| ≤ 1 := by
      rw [hc, div_mul_eq_mul_div, one_mul, div_le_one (by positivity)]
      linarith [abs_nonneg w.re]
    linarith
  set F := n63_f_F K x w
  -- the line bounds
  have hFb : ∀ s : ℝ, 0 < s → s ≤ 1 / 2 → ∀ τ : ℝ,
      ‖F ((τ : ℂ) + s * I)‖ ≤ Real.exp (s * w.re) * A * ‖x‖ ^ (2 * K - 1) *
        Real.exp (-(ε / 2 * |τ|)) :=
    fun s hs0 hs τ ↦ n77_p9_norm_F_le hK hC00 hr hx0 hκ hx hcone hε hw hs0 hs τ
  have hdF : ∀ z : ℂ, 0 < z.im → z.im ≤ 1 / 2 → DifferentiableAt ℂ F z :=
    fun z h1 h2 ↦ n77_p9_differentiableAt_F hKs hx0 hκ hx hcone w h1 h2
  have hε2 : 0 < ε / 2 := half_pos hε
  -- the shift from `Im σ = ½` to `Im σ = c`
  have hshift : ∫ τ : ℝ, F (τ + c * I) = ∫ τ : ℝ, F (halfPt τ) := by
    refine integral_horizontal_eq (C := Real.exp |w.re| * A * ‖x‖ ^ (2 * K - 1)) ?_ hε2 ?_
    · intro z hz
      rw [uIcc_of_le hc2] at hz
      exact hdF z (hc0.trans_le hz.1) hz.2
    · intro τ s hs
      rw [uIcc_of_le hc2] at hs
      refine (hFb s (hc0.trans_le hs.1) hs.2 τ).trans ?_
      have : Real.exp (s * w.re) ≤ Real.exp |w.re| := by
        refine Real.exp_le_exp.2 ?_
        have h1 : s * w.re ≤ s * |w.re| :=
          mul_le_mul_of_nonneg_left (le_abs_self _) (hc0.le.trans hs.1)
        have h2 : s * |w.re| ≤ |w.re| := by
          have := abs_nonneg w.re; nlinarith [hs.2]
        linarith
      gcongr
  have hcont : ∀ s : ℝ, 0 < s → s ≤ 1 / 2 → Continuous fun τ : ℝ ↦ F (τ + s * I) := by
    intro s hs0 hs
    refine continuous_iff_continuousAt.2 fun τ ↦ ?_
    have hd := hdF ((τ : ℂ) + s * I) (by simpa using hs0) (by simpa using hs)
    exact hd.continuousAt.comp (f := fun τ : ℝ ↦ (τ : ℂ) + s * I) (by fun_prop)
  have hFint : Integrable fun τ : ℝ ↦ F (halfPt τ) :=
    integrable_horizontal_of_bound (C := Real.exp (1 / 2 * w.re) * A * ‖x‖ ^ (2 * K - 1)) hε2
      (hcont (1 / 2) (by norm_num) le_rfl) fun τ ↦ hFb (1 / 2) (by norm_num) le_rfl τ
  -- the decomposition
  have hdec : fadInt x w (1 / 2) =
      ∑ j ∈ range K, (sb_ch j : ℂ) * (π * x) ^ (2 * j) / (π * x) * (∫ τ : ℝ, n63_f_m j w τ) +
        ∫ τ : ℝ, F (halfPt τ) := by
    have hpt : ∀ τ : ℝ, cexp (-(I * w * (τ + (1 / 2 : ℝ) * I))) / fadDen x (1 / 2) τ =
        ∑ j ∈ range K, (sb_ch j : ℂ) * (π * x) ^ (2 * j) / (π * x) * n63_f_m j w τ +
          F (halfPt τ) :=
      fun τ ↦ n63_f_split hx0 w τ
    rw [fadInt, integral_congr_ae (Eventually.of_forall hpt), integral_add _ hFint,
      integral_finsetSum]
    · simp only [integral_const_mul]
    · exact fun j _ ↦ (n63_f_integrable_m hwπ j).const_mul _
    · exact integrable_finsetSum _ fun j _ ↦ (n63_f_integrable_m hwπ j).const_mul _
  -- the main terms cancel
  set t : ℂ := -2 * π * I * x with ht
  have hP : (π : ℂ) * x ≠ 0 := mul_ne_zero (by exact_mod_cast hpi.ne') hx0
  have htP : t = -2 * I * (π * x) := by rw [ht]; ring
  have hmain : ∑ j ∈ range K, (sb_ch j : ℂ) * (π * x) ^ (2 * j) / (π * x) *
      (∫ τ : ℝ, n63_f_m j w τ) = -n63_f_S K t w := by
    rw [n63_f_S, ← sum_neg_distrib]
    refine sum_congr rfl fun j _ ↦ ?_
    rw [n63_f_integral_m hwπ j, n63_f_coef_alg j hP, htP]
  have hR : -fadInt x w (1 / 2) - n63_f_S K t w = -∫ τ : ℝ, F (τ + c * I) := by
    rw [hdec, hshift]
    linear_combination (-1 : ℂ) * hmain
  rw [hR, norm_neg]
  -- the bound on `Im σ = c`
  have hbd : ‖∫ τ : ℝ, F (τ + c * I)‖ ≤
      ∫ τ : ℝ, Real.exp (c * w.re) * A * ‖x‖ ^ (2 * K - 1) * Real.exp (-(ε / 2 * |τ|)) :=
    norm_integral_le_of_norm_le ((integrable_exp_neg_mul_abs hε2).const_mul _)
      (Eventually.of_forall (hFb c hc0 hc2))
  rw [integral_const_mul, integral_exp_neg_mul_abs hε2] at hbd
  have htn : ‖t‖ = 2 * π * ‖x‖ := by
    rw [ht, norm_mul, norm_mul, norm_mul, norm_neg, Complex.norm_two, norm_I, Complex.norm_real,
      Real.norm_eq_abs, abs_of_pos hpi]
    ring
  have hxt : ‖x‖ ^ (2 * K - 1) ≤ ‖t‖ ^ (2 * K - 1) := by
    rw [htn]
    exact pow_le_pow_left₀ hxn.le (le_mul_of_one_le_left hxn.le (by linarith [Real.pi_gt_three]))
      _
  have he : Real.exp (c * w.re) ≤ Real.exp 1 := Real.exp_le_exp.2 hcw
  have htk : 0 ≤ ‖t‖ ^ (2 * K - 1) := by positivity
  calc ‖∫ τ : ℝ, F (τ + c * I)‖
      ≤ Real.exp (c * w.re) * A * ‖x‖ ^ (2 * K - 1) * (2 / (ε / 2)) := hbd
    _ ≤ Real.exp 1 * A * ‖t‖ ^ (2 * K - 1) * (2 / (ε / 2)) := by gcongr
    _ = Real.exp 1 * A * (4 / ε) * ‖t‖ ^ (2 * K - 1) := by field_simp; ring
    _ ≤ (Real.exp 1 * A * (4 / ε) + 1) * ‖t‖ ^ (2 * K - 1) := by nlinarith


/-- **v279 Lemma P382 (1)** (v16 Lemma S on `|arg x| ≤ ε_max`): for `0 ≤ ε_max < 90°`, every
`K ≥ 2` and `ε₁ > 0` there is `C > 0` such that for all `x ≠ 0` with `|arg x| ≤ ε_max`,
`|x| ≤ min(¼, ½cos ε_max)`, `t = −2πix`, and every `w` with `|Im w| ≤ π − ε₁` (any `Re w`),
`‖−Λ(w) − Σ_{j<K} B_{2j}(½)/(2j)!·t^{2j}/t·Li_{2−2j}(−e^w)‖ ≤ C‖t‖^{2K−1}`.

Scope: as `N63.n63_f_lemmaS` (`Λ(w) = fadInt x w (1/2)`, `Li_{2−2j}(−e^w) = n63_f_Li j w`); the
range of `|x|` is `min(¼, ½cos ε_max)` (the text: `½cos ε_max`).
[formalises: v279 Lemma P382 (1)] -/
theorem n77_p9_lemmaP382_1 {εm : ℝ} (hεm : εm < π / 2) {K : ℕ} (hK : 2 ≤ K) {ε : ℝ}
    (hε : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∀ x : ℂ, x ≠ 0 → |arg x| ≤ εm → ‖x‖ ≤ min (1 / 4) (Real.cos εm / 2) →
      ∀ w : ℂ, |w.im| ≤ π - ε →
        ‖-fadInt x w (1 / 2) - n63_f_S K (-2 * π * I * x) w‖ ≤
          C * ‖-2 * π * I * x‖ ^ (2 * K - 1) := by
  obtain ⟨C, hC, h⟩ := n77_p9_lemmaS_sector (n77_p9_kap_ge εm) hK hε
  refine ⟨C, hC, fun x hx0 harg hx w hw ↦ ?_⟩
  obtain ⟨h1, h2⟩ := n77_p9_sector hεm harg hx
  exact h x hx0 h1 h2 w hw

end MockTheta.N77
