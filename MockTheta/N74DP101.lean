module

public import QSeries.Analytic.SectorPL
import Mathlib.Tactic

/-!
# v121 Lemma P101: one ray is enough (Phragmén–Lindelöf)

Notation of v121: `Im x > 0`, `ε = arg x`, `t = −2πix`, `|t| = 2π|x|`.

* `n74_d_modGrowth f`: modular growth at the cusp in the local variable `x` (v28 §1, as in
  v121 §2): one `D` such that in every cone `δ ≤ arg x ≤ π − δ`,
  `|f(x)| ≤ C·|x|^{−B}·exp(4πD·sin ε/|t|)` for small `|x|` (`4πD·sin ε/|t| = 2D·Im x/|x|²`);
* `n74_d_lemmaP101` (tagged): a holomorphic `f` with modular growth and
  `|f| ≤ C·|x|^{−B}·e^{K/|t|}` on the radius `arg x = π/2` satisfies
  `limsup_{x→0, arg x = ε₁} |t|·log|f(x)| ≤ K·sin ε₁`, in the form: for every `η > 0`,
  eventually `|f(ρe^{iε₁})| ≤ exp((K·sin ε₁ + η)/(2πρ))`.

Proof of the text in the variable `ζ = 1/t = i/(2πx)`: the function
`g = f·exp(−(K + η′ − iμ)ζ)` is bounded on the two rays `arg ζ = 0`, `π/2 − ε₀` and on an arc,
hence in the truncated sector (`QSeries.Analytic.truncSector_bound`); the factor `|ζ|^B` of the
text is absorbed into `e^{η′|ζ|}`.
-/

@[expose] public section

open Complex Set Filter Topology QSeries.Analytic
open scoped Real

noncomputable section

namespace MockTheta.N74

/-- **Modular growth at the cusp** in the local variable `x` (v28 §1, v121 §2): there is a `D`
such that in every cone `δ ≤ arg x ≤ π − δ` there are `C`, `B`, `r > 0` with
`|f(x)| ≤ C·|x|^{−B}·exp(2D·Im x/|x|²)` for `0 < |x| ≤ r` (`2D·Im x/|x|² = 4πD·sin ε/|t|`). -/
def n74_d_modGrowth (f : ℂ → ℂ) : Prop :=
  ∃ D : ℝ, ∀ δ : ℝ, 0 < δ → ∃ C B r : ℝ, 0 < r ∧ ∀ x : ℂ, x ≠ 0 → δ ≤ arg x → arg x ≤ π - δ →
    ‖x‖ ≤ r → ‖f x‖ ≤ C * ‖x‖ ^ (-B) * Real.exp (2 * D * x.im / ‖x‖ ^ 2)

/-- A point with `Im x ≥ sin δ·|x|` (`0 < δ ≤ π/2`) lies in the cone `δ ≤ arg x ≤ π − δ`. -/
lemma n74_d_arg_cone {x : ℂ} {δ : ℝ} (hx : x ≠ 0) (hδ : 0 < δ) (hδ2 : δ ≤ π / 2)
    (h : Real.sin δ * ‖x‖ ≤ x.im) : δ ≤ arg x ∧ arg x ≤ π - δ := by
  have hn : 0 < ‖x‖ := norm_pos_iff.2 hx
  have hs : Real.sin δ ≤ Real.sin (arg x) := by
    rw [sin_arg, le_div_iff₀ hn]; exact h
  have him : 0 < x.im := lt_of_lt_of_le (mul_pos (Real.sin_pos_of_pos_of_lt_pi hδ
    (by linarith [Real.pi_pos])) hn) h
  have ha0 : 0 ≤ arg x := arg_nonneg_iff.2 him.le
  have haπ := arg_le_pi x
  constructor
  · by_contra hlt
    push Not at hlt
    have := Real.sin_lt_sin_of_lt_of_le_pi_div_two (by linarith) hδ2 hlt
    linarith
  · by_contra hlt
    push Not at hlt
    have h1 := Real.sin_lt_sin_of_lt_of_le_pi_div_two (x := π - arg x) (y := δ)
      (by linarith) hδ2 (by linarith)
    rw [Real.sin_pi_sub] at h1
    linarith

lemma n74_d_xz_im (ζ : ℂ) : (I / (2 * π * ζ)).im = ζ.re / (2 * π * ‖ζ‖ ^ 2) := by
  rcases eq_or_ne ζ 0 with rfl | hζ
  · simp
  rw [Complex.div_im, ← Complex.normSq_eq_norm_sq]
  simp only [Complex.I_im, Complex.I_re, Complex.normSq_mul, Complex.mul_re, Complex.mul_im,
    Complex.ofReal_re, Complex.ofReal_im, Complex.re_ofNat, Complex.im_ofNat]
  rw [Complex.normSq_ofReal, Complex.normSq_ofNat]
  have hn : Complex.normSq ζ ≠ 0 := by simpa using hζ
  have := Real.pi_pos
  field_simp
  ring

lemma n74_d_xz_norm (ζ : ℂ) : ‖I / (2 * π * ζ)‖ = 1 / (2 * π * ‖ζ‖) := by
  rw [norm_div, norm_I, norm_mul, norm_mul, Complex.norm_real, Complex.norm_ofNat,
    Real.norm_of_nonneg Real.pi_pos.le]

/-- In the sector `{Im ζ ≥ 0, Im ζ·sin ε₀ ≤ Re ζ·cos ε₀}`: `Re ζ ≥ sin ε₀·|ζ|`. -/
lemma n74_d_re_ge {ζ : ℂ} {s c : ℝ} (hs : 0 ≤ s) (hc : 0 < c) (hsc : s ^ 2 + c ^ 2 = 1)
    (h1 : 0 ≤ ζ.im) (h2 : ζ.im * s ≤ ζ.re * c) : s * ‖ζ‖ ≤ ζ.re := by
  have hu : 0 ≤ ζ.re := by
    by_contra h; push Not at h; nlinarith [mul_nonneg h1 hs]
  have hsq : (s * ‖ζ‖) ^ 2 ≤ ζ.re ^ 2 := by
    rw [mul_pow, norm_sq_eq_re_im]
    have : (ζ.im * s) ^ 2 ≤ (ζ.re * c) ^ 2 :=
      pow_le_pow_left₀ (mul_nonneg h1 hs) h2 2
    nlinarith
  exact (pow_le_pow_iff_left₀ (by positivity) hu (by norm_num)).1 hsq

/-- On the ray `Im ζ·s = Re ζ·c` of the sector: `Re ζ = s·|ζ|` and `Im ζ = c·|ζ|`. -/
lemma n74_d_on_ray {ζ : ℂ} {s c : ℝ} (hs : 0 < s) (hc : 0 < c) (hsc : s ^ 2 + c ^ 2 = 1)
    (h1 : 0 ≤ ζ.im) (h2 : ζ.im * s = ζ.re * c) : ζ.re = s * ‖ζ‖ ∧ ζ.im = c * ‖ζ‖ := by
  have hge := n74_d_re_ge hs.le hc hsc h1 h2.le
  have hu : 0 ≤ ζ.re := le_trans (by positivity) hge
  have hn := norm_sq_eq_re_im ζ
  have hsq : ζ.re ^ 2 = (s * ‖ζ‖) ^ 2 := by
    rw [mul_pow, hn]
    have : (ζ.im * s) ^ 2 = (ζ.re * c) ^ 2 := by rw [h2]
    nlinarith
  have hre : ζ.re = s * ‖ζ‖ :=
    (pow_left_inj₀ hu (by positivity) (by norm_num : (2 : ℕ) ≠ 0)).1 hsq
  refine ⟨hre, ?_⟩
  rw [hre] at h2
  have : (ζ.im - c * ‖ζ‖) * s = 0 := by linarith
  rcases mul_eq_zero.1 this with h | h
  · linarith
  · linarith

lemma n74_d_norm_exp_lin (K μ : ℝ) (ζ : ℂ) :
    ‖cexp (-(((K : ℂ) - μ * I) * ζ))‖ = Real.exp (-(K * ζ.re + μ * ζ.im)) := by
  rw [Complex.norm_exp]; congr 1
  simp [Complex.mul_re]

/-- The point `ζ = (sin ε₁ + i·cos ε₁)/(2πρ) = 1/t` at `x = ρe^{iε₁}`. -/
def n74_d_zeta (ρ ε₁ : ℝ) : ℂ := ⟨Real.sin ε₁ / (2 * π * ρ), Real.cos ε₁ / (2 * π * ρ)⟩

lemma n74_d_zeta_norm {ρ : ℝ} (hρ : 0 < ρ) (ε₁ : ℝ) : ‖n74_d_zeta ρ ε₁‖ = 1 / (2 * π * ρ) := by
  have h := norm_sq_eq_re_im (n74_d_zeta ρ ε₁)
  have h2 : ‖n74_d_zeta ρ ε₁‖ ^ 2 = (1 / (2 * π * ρ)) ^ 2 := by
    rw [h]; simp only [n74_d_zeta]
    have := Real.sin_sq_add_cos_sq ε₁
    field_simp; linarith
  have := Real.pi_pos
  exact (pow_left_inj₀ (norm_nonneg _) (by positivity) (by norm_num : (2 : ℕ) ≠ 0)).1 h2

lemma n74_d_zeta_x {ρ : ℝ} (hρ : 0 < ρ) (ε₁ : ℝ) :
    I / (2 * π * n74_d_zeta ρ ε₁) = ρ * cexp (ε₁ * I) := by
  have hpi := Real.pi_pos
  have hne : (2 * π * n74_d_zeta ρ ε₁ : ℂ) ≠ 0 := by
    intro h0
    have h1 := congrArg (fun z ↦ ‖z‖) h0
    simp only [norm_mul, n74_d_zeta_norm hρ, norm_zero, Complex.norm_real,
      Complex.norm_ofNat, Real.norm_of_nonneg hpi.le] at h1
    field_simp at h1
    simp at h1
  rw [div_eq_iff hne]
  apply Complex.ext
  · simp only [n74_d_zeta, Complex.I_re, Complex.mul_re, Complex.mul_im, Complex.ofReal_re,
      Complex.ofReal_im, Complex.re_ofNat, Complex.im_ofNat, Complex.exp_ofReal_mul_I_re,
      Complex.exp_ofReal_mul_I_im]
    field_simp; ring
  · simp only [n74_d_zeta, Complex.I_im, Complex.mul_re, Complex.mul_im, Complex.ofReal_re,
      Complex.ofReal_im, Complex.re_ofNat, Complex.im_ofNat, Complex.exp_ofReal_mul_I_re,
      Complex.exp_ofReal_mul_I_im]
    have := Real.sin_sq_add_cos_sq ε₁
    field_simp
    linear_combination (-(2 * π * ρ)) * this

lemma n74_d_tail {A M a b c d : ℝ} (h : A * Real.exp (-a) ≤ M) (ha : a ≤ b)
    (hM1 : M ≤ Real.exp c) (hd : c + b = d) : A ≤ Real.exp d := by
  have h5 : Real.exp (-a) * Real.exp a = 1 := by rw [← Real.exp_add]; simp
  calc A = A * Real.exp (-a) * Real.exp a := by rw [mul_assoc, h5, mul_one]
    _ ≤ Real.exp c * Real.exp b := by gcongr; exact h.trans hM1
    _ = Real.exp d := by rw [← Real.exp_add, hd]

/-- **v121 Lemma P101.** Let `f` be holomorphic for `Im x > 0`, `|x| < r₀`, with modular growth
at the cusp, and let `|f(x)| ≤ C·|x|^{−B}·exp(K/|t|)` on the ray `arg x = π/2`. Then for every
`ε₁ ∈ (0, π/2)`: `limsup_{x→0, arg x = ε₁} |t|·log|f(x)| ≤ K·sin ε₁`.

Scope: `t = −2πix`, so `|t| = 2π|x|`; the limsup statement is written as: for every `η > 0`,
eventually as `ρ → 0⁺`, `|f(ρe^{iε₁})| ≤ exp((K·sin ε₁ + η)/(2πρ))`; modular growth is
`n74_d_modGrowth` (v121 §2); the bound on the radius is required for `0 < Im x ≤ r₁`.
[formalises: v121 Lemma P101] -/
theorem n74_d_lemmaP101 {f : ℂ → ℂ} {r₀ K : ℝ} (hr₀ : 0 < r₀)
    (hf : ∀ x : ℂ, 0 < x.im → ‖x‖ < r₀ → DifferentiableAt ℂ f x)
    (hmg : n74_d_modGrowth f)
    (hrad : ∃ C₁ B₁ r₁ : ℝ, 0 < r₁ ∧ ∀ y : ℝ, 0 < y → y ≤ r₁ →
      ‖f (y * I)‖ ≤ C₁ * y ^ (-B₁) * Real.exp (K / (2 * π * y)))
    {ε₁ : ℝ} (hε₁ : 0 < ε₁) (hε₁' : ε₁ < π / 2) {η : ℝ} (hη : 0 < η) :
    ∀ᶠ ρ : ℝ in 𝓝[>] (0 : ℝ), ‖f ((ρ : ℂ) * cexp (ε₁ * I))‖ ≤
      Real.exp ((K * Real.sin ε₁ + η) / (2 * π * ρ)) := by
  have hpi := Real.pi_pos
  obtain ⟨D, hD⟩ := hmg
  obtain ⟨C₁, B₁, r₁, hr₁, hC₁⟩ := hrad
  set η' := η / 8 with hη'
  have hη'0 : 0 < η' := by positivity
  set K' := K + η'
  -- the angle `ε₀`
  set μf : ℝ → ℝ := fun e ↦ ((4 * π * D - K') * Real.sin e + η') / Real.cos e
  have hμc : ContinuousAt μf 0 := by
    apply ContinuousAt.div (by fun_prop) (by fun_prop); simp
  have hμ0 : μf 0 = η' := by simp [μf]
  have hev1 : ∀ᶠ e in 𝓝[>] (0 : ℝ), μf e < 2 * η' :=
    nhdsWithin_le_nhds (hμc.eventually (gt_mem_nhds (by rw [hμ0]; linarith)))
  have hev2 : ∀ᶠ e in 𝓝[>] (0 : ℝ), e < ε₁ := nhdsWithin_le_nhds (gt_mem_nhds hε₁)
  obtain ⟨ε₀, ⟨hμε, hε₀1⟩, hε₀⟩ := ((hev1.and hev2).and self_mem_nhdsWithin).exists
  have hε₀ : 0 < ε₀ := hε₀
  set μ := μf ε₀
  set s₀ := Real.sin ε₀
  set c₀ := Real.cos ε₀
  have hs₀ : 0 < s₀ := Real.sin_pos_of_pos_of_lt_pi hε₀ (by linarith)
  have hc₀ : 0 < c₀ := Real.cos_pos_of_mem_Ioo ⟨by linarith, by linarith⟩
  have hsc : s₀ ^ 2 + c₀ ^ 2 = 1 := Real.sin_sq_add_cos_sq ε₀
  have hμdef : μ * c₀ = (4 * π * D - K') * s₀ + η' := by
    simp only [μ, μf]; exact div_mul_cancel₀ _ hc₀.ne'
  -- modular growth in the cone `δ = ε₀`
  obtain ⟨C, B, r, hr, hC⟩ := hD ε₀ hε₀
  set R₀ := max (max (1 / (2 * π * r)) (1 / (π * r₀))) (max (1 / (2 * π * r₁)) 1)
  have hR₀1 : 1 ≤ R₀ := (le_max_right _ _).trans (le_max_right _ _)
  have hR₀0 : 0 < R₀ := by linarith
  set S := truncSector R₀ s₀ c₀
  -- facts on `S`
  have hSne : ∀ ζ ∈ S, ζ ≠ 0 := fun ζ hζ h ↦ by
    have := hζ.1; rw [h, norm_zero] at this; linarith
  have hSre : ∀ ζ ∈ S, s₀ * ‖ζ‖ ≤ ζ.re := fun ζ hζ ↦ n74_d_re_ge hs₀.le hc₀ hsc hζ.2.1 hζ.2.2
  have hSn : ∀ ζ ∈ S, 0 < ‖ζ‖ := fun ζ hζ ↦ norm_pos_iff.2 (hSne ζ hζ)
  have hSim : ∀ ζ ∈ S, 0 < (I / (2 * π * ζ)).im := fun ζ hζ ↦ by
    rw [n74_d_xz_im]
    have := hSre ζ hζ; have := hSn ζ hζ
    have : 0 < ζ.re := by nlinarith
    positivity
  have hSx : ∀ ζ ∈ S, ‖I / (2 * π * ζ)‖ ≤ 1 / (2 * π * R₀) := fun ζ hζ ↦ by
    rw [n74_d_xz_norm]
    gcongr; exact hζ.1
  have hSr : ∀ ζ ∈ S, ‖I / (2 * π * ζ)‖ ≤ r := fun ζ hζ ↦ by
    refine (hSx ζ hζ).trans ?_
    have h1 : 1 / (2 * π * r) ≤ R₀ := (le_max_left _ _).trans (le_max_left _ _)
    rw [div_le_iff₀ (by positivity)] at h1 ⊢
    linarith [show r * (2 * π * R₀) = R₀ * (2 * π * r) by ring]
  have hSr₀ : ∀ ζ ∈ S, ‖I / (2 * π * ζ)‖ < r₀ := fun ζ hζ ↦ by
    refine lt_of_le_of_lt (hSx ζ hζ) ?_
    have h1 : 1 / (π * r₀) ≤ R₀ := (le_max_right _ _).trans (le_max_left _ _)
    rw [div_le_iff₀ (by positivity)] at h1
    rw [div_lt_iff₀ (by positivity)]
    nlinarith [show r₀ * (2 * π * R₀) = 2 * (R₀ * (π * r₀)) by ring]
  have hScone : ∀ ζ ∈ S, ε₀ ≤ arg (I / (2 * π * ζ)) ∧ arg (I / (2 * π * ζ)) ≤ π - ε₀ :=
    fun ζ hζ ↦ by
      apply n74_d_arg_cone (by simpa using hSne ζ hζ) hε₀ (by linarith)
      rw [n74_d_xz_im, n74_d_xz_norm]
      have := hSre ζ hζ; have := hSn ζ hζ
      rw [show ζ.re / (2 * π * ‖ζ‖ ^ 2) = (ζ.re / ‖ζ‖) * (1 / (2 * π * ‖ζ‖)) by
        field_simp]
      gcongr
      rw [le_div_iff₀ (hSn ζ hζ)]; exact hSre ζ hζ
  -- the function in `ζ`
  set F : ℂ → ℂ := fun ζ ↦ f (I / (2 * π * ζ))
  have hFd : ∀ ζ ∈ S, DifferentiableAt ℂ F ζ := fun ζ hζ ↦ by
    have h1 : DifferentiableAt ℂ (fun ζ : ℂ ↦ I / (2 * π * ζ)) ζ := by
      apply DifferentiableAt.div (by fun_prop) (by fun_prop)
      simpa [Real.pi_pos.ne'] using hSne ζ hζ
    exact (hf _ (hSim ζ hζ) (hSr₀ ζ hζ)).comp ζ h1
  have hFC : ∀ ζ ∈ S, ‖F ζ‖ ≤ C * (2 * π * ‖ζ‖) ^ B * Real.exp (4 * π * D * ζ.re) :=
    fun ζ hζ ↦ by
      have h := hC _ (by simpa using hSne ζ hζ) (hScone ζ hζ).1 (hScone ζ hζ).2 (hSr ζ hζ)
      have hn := hSn ζ hζ
      rw [n74_d_xz_norm, n74_d_xz_im] at h
      convert h using 2
      · rw [Real.rpow_neg (by positivity), one_div, Real.inv_rpow (by positivity), inv_inv]
      · congr 1; field_simp; ring
  -- `g`
  set g : ℂ → ℂ := fun ζ ↦ F ζ * cexp (-(((K' : ℂ) - μ * I) * ζ))
  have hgd : ∀ ζ ∈ S, DifferentiableAt ℂ g ζ := fun ζ hζ ↦ (hFd ζ hζ).mul (by fun_prop)
  have hgn : ∀ ζ, ‖g ζ‖ = ‖F ζ‖ * Real.exp (-(K' * ζ.re + μ * ζ.im)) := fun ζ ↦ by
    simp only [g, norm_mul, n74_d_norm_exp_lin]
  have hS2π : ∀ ζ ∈ S, 1 ≤ 2 * π * ‖ζ‖ := fun ζ hζ ↦ by
    have := hζ.1; nlinarith [Real.two_le_pi]
  -- growth
  obtain ⟨MB, hMB, hMBb⟩ := rpow_le_mul_exp_eta B one_pos
  have hgrow : ∀ ζ ∈ S, ‖g ζ‖ ≤ (|C| * MB) * Real.exp
      ((2 * π + 4 * π * |D| + |K'| + |μ|) * ‖ζ‖) := fun ζ hζ ↦ by
    rw [hgn]
    have hb := hMBb _ (hS2π ζ hζ)
    have hre : |ζ.re| ≤ ‖ζ‖ := Complex.abs_re_le_norm ζ
    have him : |ζ.im| ≤ ‖ζ‖ := Complex.abs_im_le_norm ζ
    have e1 : 4 * π * D * ζ.re ≤ 4 * π * |D| * ‖ζ‖ := by
      have := abs_mul D ζ.re
      nlinarith [neg_abs_le (D * ζ.re), le_abs_self (D * ζ.re), abs_nonneg D,
        mul_le_mul_of_nonneg_left hre (abs_nonneg D)]
    have e2 : -(K' * ζ.re + μ * ζ.im) ≤ (|K'| + |μ|) * ‖ζ‖ := by
      have h1 := mul_le_mul_of_nonneg_left hre (abs_nonneg K')
      have h2 := mul_le_mul_of_nonneg_left him (abs_nonneg μ)
      nlinarith [neg_abs_le (K' * ζ.re), neg_abs_le (μ * ζ.im), abs_mul K' ζ.re,
        abs_mul μ ζ.im]
    calc ‖F ζ‖ * Real.exp (-(K' * ζ.re + μ * ζ.im))
        ≤ (|C| * (MB * Real.exp (1 * (2 * π * ‖ζ‖))) * Real.exp (4 * π * |D| * ‖ζ‖)) *
          Real.exp ((|K'| + |μ|) * ‖ζ‖) := by
          gcongr
          refine (hFC ζ hζ).trans ?_
          gcongr
          · exact le_abs_self C
      _ = (|C| * MB) * Real.exp ((2 * π + 4 * π * |D| + |K'| + |μ|) * ‖ζ‖) := by
          rw [show (2 * π + 4 * π * |D| + |K'| + |μ|) * ‖ζ‖ = 1 * (2 * π * ‖ζ‖) +
            4 * π * |D| * ‖ζ‖ + (|K'| + |μ|) * ‖ζ‖ by ring, Real.exp_add, Real.exp_add]
          ring
  -- the bounds on the boundary
  obtain ⟨M₁, hM₁, hM₁b⟩ := rpow_le_mul_exp_eta B₁ (by positivity : 0 < η' / (4 * π))
  obtain ⟨M₂, hM₂, hM₂b⟩ := rpow_le_mul_exp_eta B (by positivity : 0 < η' / (4 * π))
  have harc : ∃ Ma, ∀ ζ ∈ S, ‖ζ‖ = R₀ → ‖g ζ‖ ≤ Ma := by
    have hcpt : IsCompact (S ∩ Metric.sphere 0 R₀) := by
      refine (isCompact_sphere 0 R₀).inter_left ?_
      simp only [S, truncSector, Set.ofPred_and]
      exact (isClosed_le continuous_const continuous_norm).inter
        ((isClosed_le continuous_const Complex.continuous_im).inter
        (isClosed_le (Complex.continuous_im.mul continuous_const)
          (Complex.continuous_re.mul continuous_const)))
    obtain ⟨Ma, hMa⟩ := hcpt.exists_bound_of_continuousOn (f := g)
      (fun ζ hζ ↦ (hgd ζ hζ.1).continuousAt.continuousWithinAt)
    exact ⟨Ma, fun ζ hζ hn ↦ hMa ζ ⟨hζ, by simpa using hn⟩⟩
  obtain ⟨Ma, hMa⟩ := harc
  set M := max Ma (max (|C₁| * M₁) (|C| * M₂))
  have hbd : ∀ ζ ∈ S, (‖ζ‖ = R₀ ∨ ζ.im = 0 ∨ ζ.im * s₀ = ζ.re * c₀) → ‖g ζ‖ ≤ M := by
    intro ζ hζ hcase
    rcases hcase with h | h | h
    · exact (hMa ζ hζ h).trans (le_max_left _ _)
    · -- the radius: `ζ = u > 0`, `x = i/(2πu)`
      refine le_trans ?_ ((le_max_left _ _).trans (le_max_right _ _))
      have hn := hSn ζ hζ
      have hre := hSre ζ hζ
      have hu : 0 < ζ.re := by nlinarith
      have hζu : ζ = (ζ.re : ℂ) := Complex.ext (by simp) (by simpa using h)
      have hnu : ‖ζ‖ = ζ.re := by
        conv_lhs => rw [hζu]
        rw [Complex.norm_real, Real.norm_of_nonneg hu.le]
      set y := 1 / (2 * π * ζ.re)
      have hy : 0 < y := by positivity
      have hyr : y ≤ r₁ := by
        have h1 : 1 / (2 * π * r₁) ≤ R₀ := (le_max_left _ _).trans (le_max_right _ _)
        have h2 : R₀ ≤ ζ.re := hnu ▸ hζ.1
        simp only [y]
        rw [div_le_iff₀ (by positivity)] at h1 ⊢
        nlinarith [show r₁ * (2 * π * ζ.re) = ζ.re * (2 * π * r₁) by ring]
      have hxy : I / (2 * π * ζ) = (y : ℂ) * I := by
        rw [hζu]; simp only [y]; push_cast; field_simp
      have hF := hC₁ y hy hyr
      rw [← hxy] at hF
      rw [hgn, h, mul_zero, add_zero]
      have hyB : y ^ (-B₁) = (2 * π * ζ.re) ^ B₁ := by
        simp only [y]
        rw [Real.rpow_neg (by positivity), one_div, Real.inv_rpow (by positivity), inv_inv]
      have hKy : K / (2 * π * y) = K * ζ.re := by simp only [y]; field_simp
      rw [hyB, hKy] at hF
      have hb := hM₁b _ (by simpa [hnu] using hS2π ζ hζ)
      calc ‖F ζ‖ * Real.exp (-(K' * ζ.re))
          ≤ (|C₁| * (M₁ * Real.exp (η' / (4 * π) * (2 * π * ζ.re))) *
            Real.exp (K * ζ.re)) * Real.exp (-(K' * ζ.re)) := by
            gcongr
            refine hF.trans ?_
            gcongr
            · exact le_abs_self C₁
        _ = |C₁| * M₁ * Real.exp (-(η' / 2 * ζ.re)) := by
            rw [show -(η' / 2 * ζ.re) = η' / (4 * π) * (2 * π * ζ.re) + K * ζ.re +
              -(K' * ζ.re) by simp only [K']; field_simp; ring, Real.exp_add, Real.exp_add]
            ring
        _ ≤ |C₁| * M₁ * 1 := by
            have h1 : Real.exp (-(η' / 2 * ζ.re)) ≤ 1 :=
              Real.exp_le_one_iff.2 (neg_nonpos.2 (by positivity))
            exact mul_le_mul_of_nonneg_left h1 (by positivity)
        _ = |C₁| * M₁ := mul_one _
    · -- the ray `arg ζ = π/2 − ε₀`
      refine le_trans ?_ ((le_max_right _ _).trans (le_max_right _ _))
      obtain ⟨hre, him⟩ := n74_d_on_ray hs₀ hc₀ hsc hζ.2.1 h
      rw [hgn]
      have hb := hM₂b _ (hS2π ζ hζ)
      calc ‖F ζ‖ * Real.exp (-(K' * ζ.re + μ * ζ.im))
          ≤ (|C| * (M₂ * Real.exp (η' / (4 * π) * (2 * π * ‖ζ‖))) *
            Real.exp (4 * π * D * ζ.re)) * Real.exp (-(K' * ζ.re + μ * ζ.im)) := by
            gcongr
            refine (hFC ζ hζ).trans ?_
            gcongr
            · exact le_abs_self C
        _ = |C| * M₂ * Real.exp (-(η' / 2 * ‖ζ‖)) := by
            have hx : η' / (4 * π) * (2 * π * ‖ζ‖) + 4 * π * D * ζ.re +
                -(K' * ζ.re + μ * ζ.im) = -(η' / 2 * ‖ζ‖) := by
              rw [hre, him, show μ * (c₀ * ‖ζ‖) = ((4 * π * D - K') * s₀ + η') * ‖ζ‖ by
                rw [← hμdef]; ring]
              field_simp; ring
            rw [← hx, Real.exp_add, Real.exp_add]
            ring
        _ ≤ |C| * M₂ * 1 := by
            have h1 : Real.exp (-(η' / 2 * ‖ζ‖)) ≤ 1 :=
              Real.exp_le_one_iff.2 (neg_nonpos.2 (by positivity))
            exact mul_le_mul_of_nonneg_left h1 (by positivity)
        _ = |C| * M₂ := mul_one _
  -- Phragmén–Lindelöf
  have hPL := truncSector_bound hR₀0 hs₀ hc₀.le hgd hgrow hbd
  have hM0 : 0 ≤ M := le_trans (by positivity) ((le_max_left _ _).trans (le_max_right _ _))
  -- the ray `arg x = ε₁`
  have hs₁ : 0 < Real.sin ε₁ := Real.sin_pos_of_pos_of_lt_pi hε₁ (by linarith)
  have hc₁ : 0 < Real.cos ε₁ := Real.cos_pos_of_mem_Ioo ⟨by linarith, by linarith⟩
  have hsub : 0 ≤ Real.sin ε₁ * c₀ - Real.cos ε₁ * s₀ := by
    have := Real.sin_sub ε₁ ε₀
    have h2 : 0 ≤ Real.sin (ε₁ - ε₀) :=
      Real.sin_nonneg_of_nonneg_of_le_pi (by linarith) (by linarith)
    linarith
  have hev3 : ∀ᶠ ρ in 𝓝[>] (0 : ℝ), Real.log (max M 1) ≤ (η - 3 * η') / (2 * π * ρ) := by
    have ht : Tendsto (fun ρ : ℝ ↦ (η - 3 * η') / (2 * π) * ρ⁻¹) (𝓝[>] 0) atTop :=
      tendsto_inv_nhdsGT_zero.const_mul_atTop
        (div_pos (by simp only [η']; linarith) (by positivity))
    filter_upwards [ht.eventually_ge_atTop (Real.log (max M 1))] with ρ hρ
    convert hρ using 1; field_simp
  have hev4 : ∀ᶠ ρ in 𝓝[>] (0 : ℝ), ρ ≤ 1 / (2 * π * R₀) :=
    nhdsWithin_le_nhds (eventually_le_nhds (by positivity))
  filter_upwards [hev3, hev4, self_mem_nhdsWithin] with ρ hρ3 hρ4 hρ0
  have hρ0 : 0 < ρ := hρ0
  set ζ₁ : ℂ := n74_d_zeta ρ ε₁
  have hζ₁re : ζ₁.re = Real.sin ε₁ / (2 * π * ρ) := rfl
  have hζ₁im : ζ₁.im = Real.cos ε₁ / (2 * π * ρ) := rfl
  have hζ₁n : ‖ζ₁‖ = 1 / (2 * π * ρ) := n74_d_zeta_norm hρ0 ε₁
  have hζ₁S : ζ₁ ∈ S := by
    refine ⟨?_, ?_, ?_⟩
    · rw [hζ₁n]
      rw [le_div_iff₀ (by positivity)] at hρ4 ⊢
      linarith
    · rw [hζ₁im]; positivity
    · rw [hζ₁re, hζ₁im]
      rw [div_mul_eq_mul_div, div_mul_eq_mul_div, div_le_div_iff_of_pos_right (by positivity)]
      linarith
  have hxζ : I / (2 * π * ζ₁) = ρ * cexp (ε₁ * I) := n74_d_zeta_x hρ0 ε₁
  have hg1 := hPL ζ₁ hζ₁S
  rw [hgn] at hg1
  have hFeq : F ζ₁ = f (ρ * cexp (ε₁ * I)) := congrArg f hxζ
  rw [hFeq, hζ₁re, hζ₁im] at hg1
  have he : K' * (Real.sin ε₁ / (2 * π * ρ)) + μ * (Real.cos ε₁ / (2 * π * ρ)) ≤
      (K * Real.sin ε₁ + 3 * η') / (2 * π * ρ) := by
    have hμc1 : μ * Real.cos ε₁ ≤ 2 * η' := by
      rcases le_or_gt μ 0 with h | h
      · have := mul_nonpos_of_nonpos_of_nonneg h hc₁.le; linarith
      · have := mul_le_of_le_one_right h.le (Real.cos_le_one ε₁); linarith
    have hs1 : η' * Real.sin ε₁ ≤ η' := mul_le_of_le_one_right hη'0.le (Real.sin_le_one ε₁)
    have hnum : K' * Real.sin ε₁ + μ * Real.cos ε₁ ≤ K * Real.sin ε₁ + 3 * η' := by
      simp only [K']; linarith
    rw [mul_div_assoc', mul_div_assoc', ← add_div]
    exact div_le_div_of_nonneg_right hnum (by positivity)
  have hM1 : M ≤ Real.exp ((η - 3 * η') / (2 * π * ρ)) := by
    calc M ≤ max M 1 := le_max_left _ _
      _ = Real.exp (Real.log (max M 1)) := (Real.exp_log (by positivity)).symm
      _ ≤ _ := Real.exp_le_exp.2 hρ3
  exact n74_d_tail hg1 he hM1 (by field_simp; ring)

end MockTheta.N74
