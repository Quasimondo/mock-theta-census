module

public import MockTheta.N77AA2Rev
import Mathlib.Tactic

/-!
# v284 Lemma P399 (b) for `s < −2T`

Notation of v231 Lemma P300 (`z8_f`, `z8_a`, `z8_U`, `X = m²tx`, `T = m²t`):

* `n77_aa2_slit`: `1 + pe^{−X/m}` is in the slit plane for `p^m = 1` (`m` odd), `|Im X| < π`;
* `n77_aa2_sum_Li2c`: `Σ_ρ Li₂(−ζ^ρe^{−X/m}) = Li₂(−e^{−X})/m` on the whole strip `|Im X| < π`
  (the identity theorem from `Re X > 0`);
* `n77_aa2_delta_all`: `|1 + pe^{−W/m}| ≥ δ > 0` for all `W` with `|Im W| ≤ y₁ < π`;
* `n77_aa2_P300b_far`: `f_r(x) = e^{U(X)/T}𝔞_r(X)e^{E}`, `|E| ≤ Ct`, for `Re X < −2T`,
  `|Im X| ≤ y₁` (each factor by `n77_aa2_qpoch_big`, i.e. the finite-product reversal).
-/

@[expose] public section

open Complex Finset Set Filter Topology
open scoped Real

noncomputable section

namespace MockTheta.N77

open MockTheta.V231 MockTheta.V189 MockTheta.Z8 MockTheta.Z10 MockTheta.N76 MockTheta.N49
  QSeries.Analytic

/-- `1 + pe^{−X/m} ∉ (−∞, 0]` for `p^m = 1`, `m` odd, `|Im X| < π`. -/
lemma n77_aa2_slit {m : ℕ} (hodd : Odd m) {p : ℂ} (hp : p ^ m = 1) {X : ℂ} (hX : |X.im| < π) :
    1 + p * cexp (-X / m) ∈ slitPlane := by
  have hm := hodd.pos
  rw [Complex.mem_slitPlane_iff]
  by_contra h
  push_neg at h
  obtain ⟨hre, him⟩ := h
  set w := p * cexp (-X / m) with hwd
  simp only [add_re, one_re, add_im, one_im, zero_add] at hre him
  set c := -w.re with hcd
  have hc : 1 ≤ c := by linarith
  have hw : w = -(c : ℂ) := Complex.ext (by simp; linarith) (by simp [him])
  have hpow : w ^ m = cexp (-X) := by
    rw [hwd, mul_pow, hp, one_mul, ← Complex.exp_nat_mul]
    congr 1
    have : (m : ℂ) ≠ 0 := by exact_mod_cast hm.ne'
    field_simp
  rw [hw, neg_pow, hodd.neg_one_pow] at hpow
  have hcm : 0 < c ^ m := by positivity
  have h1 : cexp (-X - ((Real.log (c ^ m) : ℝ) : ℂ)) = -1 := by
    rw [Complex.exp_sub, ← hpow, ← Complex.ofReal_exp, Real.exp_log hcm]
    push_cast
    have : (c : ℂ) ^ m ≠ 0 := by exact_mod_cast hcm.ne'
    rw [neg_one_mul, neg_div, div_self this]
  have := n76_pi_le_of_exp_eq_neg_one h1
  simp at this
  linarith

/-- **The distribution relation on the strip**: `Σ_{ρ<m} Li₂(−ζ^{ρ+1}e^{−X/m}) = Li₂(−e^{−X})/m`
for `|Im X| < π` (`Li₂ = Li2c`, `m` odd, `ζ` a primitive `m`-th root of unity). -/
theorem n77_aa2_sum_Li2c {m : ℕ} (hodd : Odd m) {ζ : ℂ} (hζ : IsPrimitiveRoot ζ m) {X : ℂ}
    (hX : |X.im| < π) :
    ∑ ρ ∈ range m, Li2c (-ζ ^ (ρ + 1) * cexp (-X / m)) = Li2c (-cexp (-X)) / m := by
  have hm := hodd.pos
  have hm' : (0 : ℝ) < m := by exact_mod_cast hm
  have hπ := Real.pi_pos
  set S : Set ℂ := Complex.im ⁻¹' Ioo (-π) π with hSd
  have hSo : IsOpen S := isOpen_Ioo.preimage continuous_im
  have hSc : IsPreconnected S :=
    ((convex_Ioo (-π) π).linear_preimage Complex.imLm).isPreconnected
  have hmem : ∀ z : ℂ, z ∈ S ↔ |z.im| < π := fun z ↦ by simp [S, abs_lt]
  have hpow : ∀ ρ : ℕ, (ζ ^ (ρ + 1)) ^ m = 1 := fun ρ ↦ by
    rw [← pow_mul, mul_comm, pow_mul, hζ.pow_eq_one, one_pow]
  have hU : ∀ ρ : ℕ, ∀ X : ℂ, |X.im| < π → -ζ ^ (ρ + 1) * cexp (-X / m) ∈ Uslit := by
    intro ρ X hX
    change 1 - -ζ ^ (ρ + 1) * cexp (-X / m) ∈ slitPlane
    rw [neg_mul, sub_neg_eq_add]; exact n77_aa2_slit hodd (hpow ρ) hX
  set F : ℂ → ℂ := fun X ↦ ∑ ρ ∈ range m, Li2c (-ζ ^ (ρ + 1) * cexp (-X / m)) -
    Li2c (-cexp (-X)) / m with hFd
  have hF : DifferentiableOn ℂ F S := by
    intro X hX
    have hXs := (hmem X).1 hX
    refine DifferentiableAt.differentiableWithinAt ?_
    refine DifferentiableAt.sub ?_ ?_
    · refine DifferentiableAt.fun_sum fun ρ _ ↦ ?_
      exact ((hasDerivAt_Li2c (hU ρ X hXs)).differentiableAt).comp
        (f := fun X : ℂ ↦ -ζ ^ (ρ + 1) * cexp (-X / m)) X (by fun_prop)
    · exact (((hasDerivAt_Li2c (z10_mem_Uslit hXs)).differentiableAt).comp
        (f := fun X : ℂ ↦ -cexp (-X)) X (by fun_prop)).div_const _
  have hA : AnalyticOnNhd ℂ F S := hF.analyticOnNhd hSo
  have h1 : (1 : ℂ) ∈ S := (hmem 1).2 (by simp [hπ])
  have hev : F =ᶠ[𝓝 1] 0 := by
    have hO : IsOpen {X : ℂ | 0 < X.re ∧ |X.im| < π} :=
      (isOpen_lt continuous_const continuous_re).inter
        (isOpen_lt (continuous_abs.comp continuous_im) continuous_const)
    filter_upwards [hO.mem_nhds ⟨by norm_num, by simp [hπ]⟩] with X hX
    obtain ⟨hX1, hX2⟩ := hX
    simp only [hFd, Pi.zero_apply, sub_eq_zero]
    set Y := cexp (-X / m) with hYd
    have hY : ‖Y‖ ≤ 1 := by
      rw [hYd, Complex.norm_exp, Real.exp_le_one_iff]
      have : (-X / (m : ℂ)).re = -(X.re / m) := by
        rw [show (m : ℂ) = ((m : ℝ) : ℂ) by norm_cast, div_ofReal_re]; simp [neg_div]
      rw [this, neg_nonpos]; positivity
    have each : ∀ ρ ∈ range m, Li2c (-ζ ^ (ρ + 1) * Y) = V210.Li2 (-ζ ^ (ρ + 1) * Y) :=
      fun ρ _ ↦ by
        refine Li2c_eq_Li2 ?_ fun h ↦ ?_
        · rw [norm_mul, norm_neg, norm_pow, hζ.norm'_eq_one hm.ne', one_pow, one_mul]; exact hY
        · have := hU ρ X hX2
          rw [← hYd, h] at this
          simp [Uslit, slitPlane] at this
    have hYm : Y ^ m = cexp (-X) := by
      rw [hYd, ← Complex.exp_nat_mul]; congr 1
      have : (m : ℂ) ≠ 0 := by exact_mod_cast hm.ne'
      field_simp
    rw [sum_congr rfl each, z8_sum_Li2 hodd hζ hY, hYm, Li2c_eq_Li2]
    · rw [norm_neg, Complex.norm_exp, Real.exp_le_one_iff]; simp; linarith
    · intro h; exact z10_one_add_ne hX2 (by linear_combination -h)
  have := hA.eqOn_zero_of_preconnected_of_eventuallyEq_zero hSc h1 hev ((hmem X).2 hX)
  simpa [hFd, sub_eq_zero] using this

/-- `|1 + Rw| ≥ |1 + w|` for `|w| = 1`, `R ≥ 1`. -/
lemma n77_aa2_norm_one_add_mul {w : ℂ} (hw : ‖w‖ = 1) {R : ℝ} (hR : 1 ≤ R) :
    ‖1 + w‖ ≤ ‖1 + (R : ℂ) * w‖ := by
  have h1 : w.re ^ 2 + w.im ^ 2 = 1 := by
    have := Complex.sq_norm w; rw [hw, Complex.normSq_apply] at this; nlinarith
  have hre : -1 ≤ w.re := by nlinarith [sq_nonneg w.im]
  rw [← sq_le_sq₀ (norm_nonneg _) (norm_nonneg _), Complex.sq_norm, Complex.sq_norm,
    Complex.normSq_apply, Complex.normSq_apply]
  simp only [add_re, one_re, add_im, one_im, zero_add, mul_re, ofReal_re, ofReal_im, zero_mul,
    sub_zero, mul_im, add_zero]
  have e : (1 + R * w.re) * (1 + R * w.re) + R * w.im * (R * w.im) -
      ((1 + w.re) * (1 + w.re) + w.im * w.im) = (R - 1) * (R + 1 + 2 * w.re) := by
    linear_combination (R ^ 2 - 1) * h1
  nlinarith [mul_nonneg (sub_nonneg.2 hR) (show 0 ≤ R + 1 + 2 * w.re by linarith)]

/-- `|1 + pe^{−W/m}| ≥ δ > 0` for `p^m = 1`, all `W` with `|Im W| ≤ y₁ < π` (`m` odd). -/
lemma n77_aa2_delta_all {m : ℕ} (hodd : Odd m) {y₁ : ℝ} (hy₀ : 0 ≤ y₁) (hy₁ : y₁ < π) :
    ∃ δ > 0, ∀ p : ℂ, p ^ m = 1 → ∀ W : ℂ, |W.im| ≤ y₁ → δ ≤ ‖1 + p * cexp (-W / m)‖ := by
  have hm := hodd.pos
  have hm' : (0 : ℝ) < m := by exact_mod_cast hm
  obtain ⟨δ, hδ, h⟩ := n76_delta_y hodd hy₀ hy₁
  refine ⟨δ, hδ, fun p hp W hW ↦ ?_⟩
  rcases le_or_gt 0 W.re with h0 | h0
  · exact h p hp W h0 hW
  set W' : ℂ := (W.im : ℂ) * I with hW'
  have h' := h p hp W' (by simp [hW']) (by simpa [hW'] using hW)
  have hp1 : ‖p‖ = 1 := by
    have := congrArg norm hp
    rwa [norm_pow, norm_one, pow_eq_one_iff_of_nonneg (norm_nonneg _) hm.ne'] at this
  have hw : ‖p * cexp (-W' / m)‖ = 1 := by
    rw [norm_mul, hp1, one_mul, Complex.norm_exp]
    have : (-W' / (m : ℂ)).re = 0 := by
      rw [show (m : ℂ) = ((m : ℝ) : ℂ) by norm_cast, div_ofReal_re]; simp [hW']
    rw [this, Real.exp_zero]
  have e : p * cexp (-W / m) = ((Real.exp (-W.re / m) : ℝ) : ℂ) * (p * cexp (-W' / m)) := by
    rw [Complex.ofReal_exp, mul_left_comm, ← Complex.exp_add]
    congr 2
    have : (m : ℂ) ≠ 0 := by exact_mod_cast hm.ne'
    conv_lhs => rw [← Complex.re_add_im W]
    push_cast [hW']
    field_simp
    ring
  rw [e]
  refine h'.trans (n77_aa2_norm_one_add_mul hw ?_)
  rw [Real.one_le_exp_iff, neg_div]
  have : W.re / m < 0 := div_neg_of_neg_of_pos h0 hm'
  linarith

/-- **Lemma P300 (b) for `Re X < −2T`**: `f_r(x) = e^{U(X)/T}·𝔞_r(X)·e^{E}`, `|E| ≤ Ct`,
`X = m²tx`, `|Im X| ≤ y₁ < π`, with `U = z8_U` (the continuation, `Li₂ = Li2c`). -/
theorem n77_aa2_P300b_far {m : ℕ} (hodd : Odd m) {ζ : ℂ} (hζ : IsPrimitiveRoot ζ m) {y₁ : ℝ}
    (hy₀ : 0 ≤ y₁) (hy₁ : y₁ < π) :
    ∃ C, ∀ t : ℝ, 0 < t → ∀ r, r < m → ∀ x : ℂ,
      ((m : ℂ) ^ 2 * t * x).re < -(2 * (m : ℝ) ^ 2 * t) →
      |((m : ℂ) ^ 2 * t * x).im| ≤ y₁ → ∃ E : ℂ, ‖E‖ ≤ C * t ∧
        z8_f m ζ t r x = cexp (z8_U ((m : ℂ) ^ 2 * t * x) / ((m : ℂ) ^ 2 * t)) *
          z8_a m ζ r ((m : ℂ) ^ 2 * t * x) * cexp E := by
  have hm := hodd.pos
  have hm' : (0 : ℝ) < m := by exact_mod_cast hm
  have hm0 : (m : ℂ) ≠ 0 := by exact_mod_cast hm.ne'
  obtain ⟨C₅, hC₅⟩ := n76_sum_L_y hodd hζ hy₀ hy₁
  obtain ⟨δ, hδ0, hδ⟩ := n76_delta_y hodd hy₀ hy₁
  set K := 30 * m / δ + 4 * m with hK
  refine ⟨m * K + C₅ + m ^ 2, fun t ht r hr x hXre hXim ↦ ?_⟩
  have ht0 : (t : ℂ) ≠ 0 := by exact_mod_cast ht.ne'
  set X := (m : ℂ) ^ 2 * t * x with hX
  have hXm : cexp (-X / m) = cexp (-((m : ℂ) * t * x)) := by
    congr 1; rw [hX]; field_simp
  have hpow : ∀ ρ : ℕ, (ζ ^ (ρ + 1)) ^ m = 1 := fun ρ ↦ by
    rw [← pow_mul, mul_comm, pow_mul, hζ.pow_eq_one, one_pow]
  have hζ1 : ‖ζ‖ = 1 := hζ.norm'_eq_one hm.ne'
  set th : ℕ → ℝ := fun ρ ↦ z8_th m r (ρ + 1) with hth
  set th0 : ℕ → ℝ := fun ρ ↦ ((ρ + 1 : ℕ) : ℝ) with hth0
  have hu : ∀ ρ, z8_u m ζ t r (ρ + 1) x =
      -ζ ^ (ρ + 1) * cexp (-X / m) * cexp (-((th ρ : ℂ) * t)) := fun ρ ↦ by
    rw [z8_u, hXm]; ring
  have hu0 : ∀ ρ, z8_u0 ζ t (ρ + 1) =
      -ζ ^ (ρ + 1) * cexp (-0 / m) * cexp (-((th0 ρ : ℂ) * t)) := fun ρ ↦ by
    simp [z8_u0, hth0]
  have hthp : ∀ ρ ∈ range m, 0 ≤ th ρ ∧ th ρ ≤ 2 * m := fun ρ hρ ↦
    ⟨z8_th_nonneg _ _ _, z8_th_le (by have := mem_range.1 hρ; omega)⟩
  have hth0p : ∀ ρ ∈ range m, 0 ≤ th0 ρ ∧ th0 ρ ≤ 2 * m := fun ρ hρ ↦ by
    have := mem_range.1 hρ
    refine ⟨by positivity, ?_⟩
    have : ((ρ + 1 : ℕ) : ℝ) ≤ m := by exact_mod_cast this
    simp only [hth0]; linarith
  -- the factors `(u_ρ(x); Q)_∞`
  set a := -X.re / m with had
  have hsplit : ∀ ρ, -ζ ^ (ρ + 1) * cexp (-X / m) =
      (-ζ ^ (ρ + 1) * cexp (-((X.im : ℂ) * I) / m)) * cexp (a : ℂ) := fun ρ ↦ by
    rw [mul_assoc, ← Complex.exp_add, had]
    congr 2
    conv_lhs => rw [← Complex.re_add_im X]
    push_cast; field_simp; ring
  have hfac : ∀ ρ ∈ range m, ∃ E : ℂ, ‖E‖ ≤ K * t ∧
      qPochhammerInf (z8_u m ζ t r (ρ + 1) x) (z8_Q m t) =
        cexp (-(Li2c (-ζ ^ (ρ + 1) * cexp (-X / m)) / ((m : ℂ) * t) +
          ((th ρ : ℂ) / m - 1 / 2) * Complex.log (1 - -ζ ^ (ρ + 1) * cexp (-X / m))) + E) := by
    intro ρ hρ
    have hv₁ : ‖-ζ ^ (ρ + 1) * cexp (-((X.im : ℂ) * I) / m)‖ = 1 := by
      rw [norm_mul, norm_neg, norm_pow, hζ1, one_pow, one_mul, Complex.norm_exp]
      have : (-((X.im : ℂ) * I) / (m : ℂ)).re = 0 := by
        rw [show (m : ℂ) = ((m : ℝ) : ℂ) by norm_cast, div_ofReal_re]; simp
      rw [this, Real.exp_zero]
    have hvδ : ∀ s : ℝ, 0 ≤ s →
        δ ≤ ‖1 - -ζ ^ (ρ + 1) * cexp (-((X.im : ℂ) * I) / m) * cexp (-(s : ℂ))‖ := by
      intro s hs
      have e : 1 - -ζ ^ (ρ + 1) * cexp (-((X.im : ℂ) * I) / m) * cexp (-(s : ℂ)) =
          1 + ζ ^ (ρ + 1) * cexp (-((m * s : ℝ) + (X.im : ℂ) * I) / m) := by
        rw [neg_mul, neg_mul, sub_neg_eq_add, mul_assoc, ← Complex.exp_add]
        congr 3; push_cast; field_simp; ring
      rw [e]
      exact hδ _ (hpow ρ) _ (by simp; positivity) (by simpa using hXim)
    have ha : th ρ * t < a := by
      have h1 := (hthp ρ hρ).2
      have h2 : th ρ * t ≤ 2 * m * t := mul_le_mul_of_nonneg_right h1 ht.le
      have h3 : 2 * m * t < a := by
        rw [had, lt_div_iff₀ hm']
        have : X.re < -(2 * (m : ℝ) ^ 2 * t) := hXre
        nlinarith
      linarith
    obtain ⟨E, hE, hq⟩ := n77_aa2_qpoch_big hm ht hδ0 hv₁ hvδ (hthp ρ hρ).1 (hthp ρ hρ).2 ha
    refine ⟨E, hE, ?_⟩
    rw [hu, hsplit, hq]
  choose! Ef hEf hqf using hfac
  have hq0 : ∀ ρ, qPochhammerInf (z8_u0 ζ t (ρ + 1)) (z8_Q m t) =
      cexp (-z8_L m t (-ζ ^ (ρ + 1) * cexp (-0 / m) * cexp (-((th0 ρ : ℂ) * t)))) := fun ρ ↦ by
    have hs : (0 : ℝ) ≤ th0 ρ * t := by positivity
    obtain ⟨h1, h2⟩ := n76_v_props_y hm hδ (hpow ρ) (W := 0) (by simp) (by simpa using hy₀) _ hs
    push_cast at h1 h2
    rw [hu0]
    exact z8_qpi_eq hm ht h1 (z8_mem_Uslit_of hδ0 h1 h2).2
  set Ax : ℕ → ℂ := fun ρ ↦ Li2c (-ζ ^ (ρ + 1) * cexp (-X / m)) / ((m : ℂ) * t) +
    ((th ρ : ℂ) / m - 1 / 2) * Complex.log (1 - -ζ ^ (ρ + 1) * cexp (-X / m)) with hAx
  set Sx := ∑ ρ ∈ range m, (Ax ρ - Ef ρ)
  set S0 := ∑ ρ ∈ range m,
    z8_L m t (-ζ ^ (ρ + 1) * cexp (-0 / m) * cexp (-((th0 ρ : ℂ) * t)))
  have hprod : ∏ ρ ∈ range m, qPochhammerInf (z8_u0 ζ t (ρ + 1)) (z8_Q m t) /
      qPochhammerInf (z8_u m ζ t r (ρ + 1) x) (z8_Q m t) = cexp (Sx - S0) := by
    rw [← sum_sub_distrib, Complex.exp_sum]
    refine prod_congr rfl fun ρ hρ ↦ ?_
    rw [hqf ρ hρ, hq0, ← Complex.exp_sub]; congr 1; simp only [hAx]; ring
  set q := -((t : ℂ) * ((m * x + r) * (m * x + r + 1))) / 2
  set E := q + (Sx - S0) - z8_U X / ((m : ℂ) ^ 2 * t) - z8_B m ζ r X with hE
  refine ⟨E, ?_, ?_⟩
  swap
  · rw [z8_f, hprod, z8_a]
    have : q + (Sx - S0) = z8_U X / ((m : ℂ) ^ 2 * t) + z8_B m ζ r X + E := by rw [hE]; ring
    rw [mul_assoc, ← Complex.exp_add, this, Complex.exp_add, Complex.exp_add]
    ring
  -- the bound
  set Sgx := ∑ ρ ∈ range m, ((th ρ / m - 1 / 2 : ℝ) : ℂ) *
    Complex.log (1 + ζ ^ (ρ + 1) * cexp (-X / m))
  set Sg0 := ∑ ρ ∈ range m, ((th0 ρ / m - 1 / 2 : ℝ) : ℂ) *
    Complex.log (1 + ζ ^ (ρ + 1) * cexp (-0 / m))
  have hB : z8_B m ζ r X = ((-((r : ℝ) + 1 / 2) / m : ℝ) : ℂ) * X + Sgx - Sg0 := rfl
  have hD0 : ‖S0 - V210.Li2 (-cexp (-0)) / ((m : ℂ) ^ 2 * t) - Sg0‖ ≤ C₅ * t :=
    hC₅ t ht 0 (by simp) (by simpa using hy₀) th0 hth0p
  have hXπ : |X.im| < π := lt_of_le_of_lt hXim hy₁
  have hSx : Sx = Li2c (-cexp (-X)) / ((m : ℂ) ^ 2 * t) + Sgx - ∑ ρ ∈ range m, Ef ρ := by
    simp only [Sx, sum_sub_distrib, hAx, sum_add_distrib, ← sum_div]
    rw [n77_aa2_sum_Li2c hodd hζ hXπ]
    congr 1; congr 1
    · field_simp
    · refine sum_congr rfl fun ρ _ ↦ ?_
      rw [neg_mul, sub_neg_eq_add]; push_cast; ring
  have hrr : E = -(∑ ρ ∈ range m, Ef ρ) -
      (S0 - V210.Li2 (-cexp (-0)) / ((m : ℂ) ^ 2 * t) - Sg0) -
      (((t * (r * (r + 1)) / 2 : ℝ)) : ℂ) := by
    rw [hE, hB, hSx, z8_U, neg_zero, Complex.exp_zero, z8_Li2_neg_one, hX]
    push_cast
    field_simp
    ring
  rw [hrr]
  have hsum : ‖∑ ρ ∈ range m, Ef ρ‖ ≤ m * K * t := by
    refine (norm_sum_le _ _).trans ?_
    refine (sum_le_sum fun ρ hρ ↦ hEf ρ hρ).trans_eq ?_
    rw [sum_const, card_range, nsmul_eq_mul]; ring
  refine (norm_sub_le _ _).trans ?_
  refine (add_le_add (norm_sub_le _ _) le_rfl).trans ?_
  rw [norm_neg, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
  have hr' : (r : ℝ) * (r + 1) ≤ m ^ 2 := by
    have : (r : ℝ) + 1 ≤ m := by exact_mod_cast hr
    have : (0 : ℝ) ≤ r := by positivity
    nlinarith
  have : t * (r * (r + 1)) / 2 ≤ m ^ 2 * t := by nlinarith
  nlinarith

end MockTheta.N77
