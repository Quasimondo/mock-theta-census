module

public import MockTheta.N76BP300y
public import MockTheta.N76BP300
public import MockTheta.N49Li2
public import QSeries.Analytic.QPochReverse
import Mathlib.Tactic

/-!
# v284 Lemma P399 (b), the factor estimate outside the unit disc

For `Q = e^{−mt}` and `|u| > 1` (`u = v₁e^{a}e^{−θt}`, `|v₁| = 1`, `a > θt`), the finite-product
reversal `(u; Q)_∞(Q/u; Q)_∞ = (−u)^k Q^{k(k−1)/2}(uQ^k; Q)_∞(Q/(uQ^k); Q)_∞`
(`QSeries.Analytic.qPochhammerInf_reverse`) and Lemma P185 (b) of v189 (`z8_L_approx`) for the
three products with arguments in the unit disc give the case 2 of (†) in the proof of v284
Lemma P399 (2):

* `n77_aa2_log_one_add_exp`: `log(1 + e^ψ) = ψ + log(1 + e^{−ψ})` for `|Im ψ| < π`;
* `n77_aa2_log_lip`: `|log(1 − we^{−s₂}) − log(1 − we^{−s₁})| ≤ (M/δ)(s₂ − s₁)`;
* `n77_aa2_L_shift`: Lemma P185 (b) at `ve^{−a}e^{−θt}` for `−m ≤ θ ≤ m` (two applications at
  `θ = 0` and one at `|θ|` when `θ < 0`);
* `n77_aa2_qpoch_big`: `(v₁e^{a}e^{−θt}; Q)_∞ = exp(−Li₂(v)/(mt) − (θ/m − ½)log(1 − v) + E)`,
  `v = v₁e^{a}`, `|E| ≤ (30m/δ + 4m)t`, with the continued dilogarithm `Li₂ = Li2c`;
* `n77_aa2_sum_Li2c`: `Σ_ρ Li₂(−ζ^ρe^{−X/m}) = Li₂(−e^{−X})/m` on the whole strip `|Im X| < π`.
-/

@[expose] public section

open Complex Finset Set Filter Topology
open scoped Real ComplexConjugate

noncomputable section

namespace MockTheta.N77

open MockTheta.V231 MockTheta.V189 MockTheta.Z8 MockTheta.Z10 MockTheta.N76 MockTheta.N49
  QSeries.Analytic

/-- `log(1 + e^ψ) = ψ + log(1 + e^{−ψ})` for `|Im ψ| < π`. -/
lemma n77_aa2_log_one_add_exp {ψ : ℂ} (hψ : |ψ.im| < π) :
    Complex.log (1 + cexp ψ) = ψ + Complex.log (1 + cexp (-ψ)) := by
  have hπ := Real.pi_pos
  set y := 1 + cexp (-ψ) with hyd
  have hy0 : y ≠ 0 := by
    intro h
    have h1 : cexp (-ψ) = -1 := by linear_combination h
    have := n76_pi_le_of_exp_eq_neg_one h1
    rw [neg_im, abs_neg] at this; linarith
  have hprod : 1 + cexp ψ = cexp (ψ + Complex.log y) := by
    rw [Complex.exp_add, Complex.exp_log hy0, hyd, mul_add, mul_one, ← Complex.exp_add,
      add_neg_cancel, Complex.exp_zero]; ring
  have hyim : y.im = -(Real.exp (-ψ.re) * Real.sin ψ.im) := by
    rw [hyd, add_im, one_im, zero_add, Complex.exp_im, neg_re, neg_im, Real.sin_neg]; ring
  have him : (ψ + Complex.log y).im = ψ.im + arg y := by rw [add_im, Complex.log_im]
  have hb := abs_lt.1 hψ
  rw [hprod, Complex.log_exp] <;> rw [him]
  · rcases le_or_gt 0 ψ.im with h | h
    · linarith [Complex.neg_pi_lt_arg y]
    · have hs : Real.sin ψ.im < 0 := Real.sin_neg_of_neg_of_neg_pi_lt h hb.1
      have : 0 ≤ y.im := by rw [hyim]; nlinarith [Real.exp_pos (-ψ.re)]
      linarith [Complex.arg_nonneg_iff.2 this]
  · rcases le_or_gt 0 ψ.im with h | h
    · have hs : 0 ≤ Real.sin ψ.im := Real.sin_nonneg_of_nonneg_of_le_pi h hb.2.le
      have harg : arg y ≤ 0 := by
        rcases (show y.im ≤ 0 by rw [hyim]; nlinarith [Real.exp_pos (-ψ.re)]).lt_or_eq with
          h1 | h1
        · exact (Complex.arg_neg_iff.2 h1).le
        · have hs0 : Real.sin ψ.im = 0 := by
            rw [hyim] at h1
            have := Real.exp_pos (-ψ.re)
            have : Real.exp (-ψ.re) * Real.sin ψ.im = 0 := by linarith
            rcases mul_eq_zero.1 this with h2 | h2
            · linarith
            · exact h2
          have hψ0 : ψ.im = 0 :=
            (Real.sin_eq_zero_iff_of_lt_of_lt (by linarith) hb.2).1 hs0
          have hre : 0 ≤ y.re := by
            rw [hyd, add_re, one_re, Complex.exp_re, neg_im, hψ0, neg_zero, Real.cos_zero,
              mul_one]
            positivity
          rw [Complex.arg_eq_zero_iff.2 ⟨hre, h1⟩]
      linarith
    · linarith [Complex.arg_le_pi y]

/-- The derivative of `s ↦ log(1 − we^{−s})` where `1 − we^{−s}` is in the slit plane. -/
lemma n77_aa2_hasDerivAt_log {w : ℂ} {s : ℝ} (hs : 1 - w * cexp (-(s : ℂ)) ∈ slitPlane) :
    HasDerivAt (fun s : ℝ ↦ Complex.log (1 - w * cexp (-(s : ℂ))))
      (w * cexp (-(s : ℂ)) / (1 - w * cexp (-(s : ℂ)))) s := by
  have hwd : HasDerivAt (fun z : ℂ ↦ w * cexp (-z)) (-(w * cexp (-(s : ℂ)))) s := by
    have := ((hasDerivAt_id (s : ℂ)).fun_neg.cexp).const_mul w
    simpa [mul_comm, mul_left_comm] using this
  have h1 : HasDerivAt (fun z : ℂ ↦ 1 - w * cexp (-z)) (w * cexp (-(s : ℂ))) s := by
    have := hwd.const_sub 1
    simpa using this
  have := (h1.clog hs).comp_ofReal
  simpa [div_eq_mul_inv, mul_comm] using this

/-- `|log(1 − we^{−s₂}) − log(1 − we^{−s₁})| ≤ (M/δ)(s₂ − s₁)` when along `[s₁, s₂]`:
`1 − we^{−s}` is in the slit plane, `|we^{−s}| ≤ M` and `|1 − we^{−s}| ≥ δ`. -/
lemma n77_aa2_log_lip {w : ℂ} {M δ s₁ s₂ : ℝ} (hδ : 0 < δ) (hs : s₁ ≤ s₂)
    (h : ∀ s ∈ Icc s₁ s₂, 1 - w * cexp (-(s : ℂ)) ∈ slitPlane ∧ ‖w * cexp (-(s : ℂ))‖ ≤ M ∧
      δ ≤ ‖1 - w * cexp (-(s : ℂ))‖) :
    ‖Complex.log (1 - w * cexp (-(s₂ : ℂ))) - Complex.log (1 - w * cexp (-(s₁ : ℂ)))‖ ≤
      M / δ * (s₂ - s₁) := by
  refine norm_image_sub_le_of_norm_deriv_le_segment'
    (f := fun s : ℝ ↦ Complex.log (1 - w * cexp (-(s : ℂ))))
    (f' := fun s ↦ w * cexp (-(s : ℂ)) / (1 - w * cexp (-(s : ℂ))))
    (fun s hs' ↦ (n77_aa2_hasDerivAt_log (h s hs').1).hasDerivWithinAt)
    (fun s hs' ↦ ?_) s₂ ⟨hs, le_rfl⟩
  obtain ⟨-, h2, h3⟩ := h s (Set.Ico_subset_Icc_self hs')
  rw [norm_div, div_le_div_iff₀ (by linarith) hδ]
  have hM : 0 ≤ M := (norm_nonneg _).trans h2
  nlinarith [norm_nonneg (w * cexp (-(s : ℂ)))]

/-- `z8_L_approx` with `θ = 0`. -/
lemma n77_aa2_L_zero {m : ℕ} (hm : 0 < m) {t δ : ℝ} (ht : 0 < t) (hδ : 0 < δ) {v : ℂ}
    (hv : ∀ s : ℝ, 0 ≤ s → ‖v * cexp (-(s : ℂ))‖ ≤ 1 ∧ δ ≤ ‖1 - v * cexp (-(s : ℂ))‖) :
    ‖z8_L m t v - (V210.Li2 v / ((m : ℂ) * t) - Complex.log (1 - v) / 2)‖ ≤
      8 * m * t / (3 * δ) := by
  have h := z8_L_approx hm ht le_rfl hδ hv
  simp only [ofReal_zero, zero_mul, neg_zero, Complex.exp_zero, mul_one, zero_div, add_zero,
    ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, zero_mul] at h
  simpa using h

/-- The bound of `z8_L_approx` for `0 ≤ θ ≤ m`. -/
lemma n77_aa2_approx_le {m : ℕ} (hm : 0 < m) {t θ δ : ℝ} (ht : 0 < t) (hθ : 0 ≤ θ)
    (hθm : θ ≤ m) (hδ : 0 < δ) :
    θ ^ 2 * t / (m * δ) + θ * t / (2 * δ) + 8 * m * t / (3 * δ) ≤ 5 * m / δ * t := by
  have hm' : (0 : ℝ) < m := by exact_mod_cast hm
  have h1 : θ ^ 2 * t / (m * δ) ≤ m / δ * t := by
    rw [div_le_iff₀ (by positivity)]
    have : θ ^ 2 ≤ m ^ 2 := pow_le_pow_left₀ hθ hθm 2
    calc θ ^ 2 * t ≤ m ^ 2 * t := by gcongr
      _ = m / δ * t * (m * δ) := by field_simp
  have h2 : θ * t / (2 * δ) ≤ m / δ * t / 2 := by
    rw [div_le_iff₀ (by positivity)]
    calc θ * t ≤ m * t := by gcongr
      _ = m / δ * t / 2 * (2 * δ) := by field_simp
  have h3 : 8 * m * t / (3 * δ) = 8 / 3 * (m / δ * t) := by field_simp
  have : 0 ≤ m / δ * t := by positivity
  have h4 : 5 * m / δ * t = 5 * (m / δ * t) := by ring
  linarith

/-- Lemma P185 (b) of v189 at `ve^{−a}e^{−θt}` for `−m ≤ θ ≤ m`, `a ≥ 0`, `a + θt ≥ 0`:
`L(ve^{−a}e^{−θt}) = Li₂(ve^{−a})/(mt) + (θ/m − ½)log(1 − ve^{−a}) + O(t)`. -/
theorem n77_aa2_L_shift {m : ℕ} (hm : 0 < m) {t δ : ℝ} (ht : 0 < t) (hδ : 0 < δ) {v : ℂ}
    (hv : ∀ s : ℝ, 0 ≤ s → ‖v * cexp (-(s : ℂ))‖ ≤ 1 ∧ δ ≤ ‖1 - v * cexp (-(s : ℂ))‖)
    {θ a : ℝ} (ha : 0 ≤ a) (hθ1 : -(m : ℝ) ≤ θ) (hθ2 : θ ≤ m) (hθa : 0 ≤ a + θ * t) :
    ‖z8_L m t (v * cexp (-(a : ℂ)) * cexp (-((θ : ℂ) * t))) -
        (V210.Li2 (v * cexp (-(a : ℂ))) / ((m : ℂ) * t) +
          θ / m * Complex.log (1 - v * cexp (-(a : ℂ))) -
          Complex.log (1 - v * cexp (-(a : ℂ))) / 2)‖ ≤ 16 * m / δ * t := by
  have hm' : (0 : ℝ) < m := by exact_mod_cast hm
  have hshift : ∀ c : ℝ, 0 ≤ c → ∀ s : ℝ, 0 ≤ s →
      ‖v * cexp (-(c : ℂ)) * cexp (-(s : ℂ))‖ ≤ 1 ∧
        δ ≤ ‖1 - v * cexp (-(c : ℂ)) * cexp (-(s : ℂ))‖ := fun c hc s hs ↦ by
    have e : v * cexp (-(c : ℂ)) * cexp (-(s : ℂ)) = v * cexp (-((c + s : ℝ) : ℂ)) := by
      rw [mul_assoc, ← Complex.exp_add]; push_cast; ring_nf
    rw [e]; exact hv _ (by linarith)
  have hpos : 0 ≤ m / δ * t := by positivity
  rcases le_or_gt 0 θ with hθ | hθ
  · exact (z8_L_approx hm ht hθ hδ (hshift a ha)).trans
      ((n77_aa2_approx_le hm ht hθ hθ2 hδ).trans (by
        have : 16 * m / δ * t = 5 * m / δ * t + 11 * (m / δ * t) := by ring
        linarith))
  -- `θ < 0`: three applications
  set c := a + θ * t with hc
  set w := v * cexp (-(c : ℂ)) with hw
  set w₀ := v * cexp (-(a : ℂ)) with hw₀
  have hθ' : 0 ≤ -θ := by linarith
  have e1 : w * cexp (-(((-θ : ℝ) : ℂ) * t)) = w₀ := by
    rw [hw, hw₀, mul_assoc, ← Complex.exp_add, hc]; push_cast; ring_nf
  have e2 : w₀ * cexp (-((θ : ℂ) * t)) = w := by
    rw [hw, hw₀, mul_assoc, ← Complex.exp_add, hc]; push_cast; ring_nf
  have hA := z8_L_approx hm ht hθ' hδ (hshift c hθa)
  rw [e1] at hA
  have hA' := (n77_aa2_approx_le hm ht hθ' (by linarith) hδ)
  have hB := n77_aa2_L_zero hm ht hδ (hshift c hθa)
  have hC := n77_aa2_L_zero hm ht hδ (hshift a ha)
  have hD := n77_aa2_log_lip (w := v) (M := 1) (s₁ := c) (s₂ := a) hδ (by rw [hc]; nlinarith)
    (fun s hs ↦ by
      have h := hv s (by rw [hc] at hs; linarith [hs.1])
      exact ⟨(z8_mem_Uslit_of hδ h.1 h.2).1, h.1, h.2⟩)
  rw [e2]
  have hm0 : (m : ℂ) ≠ 0 := by exact_mod_cast hm.ne'
  set LA := z8_L m t w₀
  set LB := z8_L m t w
  set lw := Complex.log (1 - w)
  set lw₀ := Complex.log (1 - w₀)
  have key : LB - (V210.Li2 w₀ / ((m : ℂ) * t) + θ / m * lw₀ - lw₀ / 2) =
      (LB - (V210.Li2 w / ((m : ℂ) * t) - lw / 2)) -
      (LA - (V210.Li2 w / ((m : ℂ) * t) + ((-θ : ℝ) : ℂ) / m * lw - lw / 2)) +
      (LA - (V210.Li2 w₀ / ((m : ℂ) * t) - lw₀ / 2)) - (θ / m) * (lw₀ - lw) := by
    push_cast; ring
  rw [key]
  have hθm : ‖(θ : ℂ) / m‖ ≤ 1 := by
    rw [norm_div, Complex.norm_real, Complex.norm_natCast, Real.norm_eq_abs,
      div_le_one hm', abs_of_neg hθ]; linarith
  have hDn : ‖(θ / m : ℂ) * (lw₀ - lw)‖ ≤ m / δ * t := by
    rw [norm_mul]
    have : 1 / δ * (a - c) ≤ m / δ * t := by
      rw [hc, show a - (a + θ * t) = -θ * t by ring, div_mul_eq_mul_div, div_mul_eq_mul_div,
        div_le_div_iff_of_pos_right hδ]
      nlinarith
    calc ‖(θ / m : ℂ)‖ * ‖lw₀ - lw‖ ≤ 1 * (1 / δ * (a - c)) :=
          mul_le_mul hθm hD (norm_nonneg _) zero_le_one
      _ ≤ m / δ * t := by linarith
  have h8 : 8 * m * t / (3 * δ) ≤ 5 * m / δ * t := by
    rw [div_le_iff₀ (by positivity)]; field_simp; nlinarith
  calc _ ≤ ‖LB - (V210.Li2 w / ((m : ℂ) * t) - lw / 2) -
        (LA - (V210.Li2 w / ((m : ℂ) * t) + ((-θ : ℝ) : ℂ) / m * lw - lw / 2)) +
        (LA - (V210.Li2 w₀ / ((m : ℂ) * t) - lw₀ / 2))‖ + ‖(θ / m : ℂ) * (lw₀ - lw)‖ :=
        norm_sub_le _ _
    _ ≤ ‖LB - (V210.Li2 w / ((m : ℂ) * t) - lw / 2)‖ +
        ‖LA - (V210.Li2 w / ((m : ℂ) * t) + ((-θ : ℝ) : ℂ) / m * lw - lw / 2)‖ +
        ‖LA - (V210.Li2 w₀ / ((m : ℂ) * t) - lw₀ / 2)‖ + ‖(θ / m : ℂ) * (lw₀ - lw)‖ := by
        gcongr
        exact (norm_add_le _ _).trans (add_le_add (norm_sub_le _ _) le_rfl)
    _ ≤ 16 * m / δ * t := by
        have : 16 * m / δ * t = 5 * m / δ * t + 5 * m / δ * t + 5 * m / δ * t + m / δ * t := by
          ring
        linarith

/-- `|ψ.im| < π` for `ψ = log(−v)`, `|v| = 1`, `v ≠ 1`. -/
lemma n77_aa2_im_log_neg {v : ℂ} (hv : ‖v‖ = 1) (hv1 : v ≠ 1) :
    |(Complex.log (-v)).im| < π := by
  rw [Complex.log_im, abs_lt]
  refine ⟨Complex.neg_pi_lt_arg _, (Complex.arg_le_pi _).lt_of_ne fun h ↦ hv1 ?_⟩
  obtain ⟨hre, him⟩ := Complex.arg_eq_pi_iff.1 h
  have hn : ‖-v‖ = 1 := by rw [norm_neg, hv]
  have h1 : (-v).re = -1 := by
    have := Complex.sq_norm (-v)
    rw [hn, Complex.normSq_apply, him] at this
    nlinarith
  have : -v = -1 := Complex.ext (by simp [h1]) (by simp [him])
  linear_combination -this

lemma n77_aa2_inv_mul_exp {v : ℂ} (hv : v ≠ 0) (X Y : ℂ) :
    v⁻¹ * cexp X * (v * cexp Y) = cexp (X + Y) := by
  rw [Complex.exp_add]; field_simp

lemma n77_aa2_R_bound {m t θ σ τ : ℝ} (hm : 0 < m) (ht : 0 < t) (hθ0 : 0 ≤ θ) (hθ : θ ≤ 2 * m)
    (hσ0 : 0 ≤ σ) (hστ : σ ≤ τ) (hτ : τ = m * t) :
    |θ ^ 2 * t / (2 * m) - θ * t / 2 + σ / 2 - σ ^ 2 / (2 * τ)| ≤ 4 * m * t := by
  have hτ0 : 0 < τ := by rw [hτ]; positivity
  have e1 : θ ^ 2 * t / (2 * m) ≤ 2 * m * t := by
    rw [div_le_iff₀ (by positivity)]
    have : θ ^ 2 ≤ (2 * m) ^ 2 := pow_le_pow_left₀ hθ0 hθ 2
    have := mul_le_mul_of_nonneg_right this ht.le
    nlinarith
  have e2 : 0 ≤ θ ^ 2 * t / (2 * m) := by positivity
  have e3 : σ ^ 2 / (2 * τ) ≤ σ / 2 := by
    rw [div_le_iff₀ (by positivity)]; nlinarith
  have e4 : 0 ≤ σ ^ 2 / (2 * τ) := by positivity
  have e5 : θ * t ≤ 2 * m * t := mul_le_mul_of_nonneg_right hθ ht.le
  have e6 : 0 ≤ θ * t := mul_nonneg hθ0 ht.le
  have e7 : σ ≤ m * t := hτ ▸ hστ
  rw [abs_le]; constructor <;> linarith

/-- **The factor estimate outside the unit disc** (case 2 of (†) in v284 Lemma P399 (2)).
For `|v₁| = 1` with `|1 − v₁e^{−s}| ≥ δ` (`s ≥ 0`), `0 ≤ θ ≤ 2m`, `a > θt` and `v = v₁e^{a}`:
`(ve^{−θt}; e^{−mt})_∞ = exp(−Li₂(v)/(mt) − (θ/m − ½)log(1 − v) + E)`, `|E| ≤ (30m/δ + 4m)t`. -/
theorem n77_aa2_qpoch_big {m : ℕ} (hm : 0 < m) {t δ : ℝ} (ht : 0 < t) (hδ : 0 < δ) {v₁ : ℂ}
    (hv₁ : ‖v₁‖ = 1) (hvδ : ∀ s : ℝ, 0 ≤ s → δ ≤ ‖1 - v₁ * cexp (-(s : ℂ))‖) {θ a : ℝ}
    (hθ0 : 0 ≤ θ) (hθ : θ ≤ 2 * m) (ha : θ * t < a) :
    ∃ E : ℂ, ‖E‖ ≤ (30 * m / δ + 4 * m) * t ∧
      qPochhammerInf (v₁ * cexp (a : ℂ) * cexp (-((θ : ℂ) * t))) (z8_Q m t) =
        cexp (-(Li2c (v₁ * cexp (a : ℂ)) / ((m : ℂ) * t) +
          (θ / m - 1 / 2) * Complex.log (1 - v₁ * cexp (a : ℂ))) + E) := by
  have hm' : (0 : ℝ) < m := by exact_mod_cast hm
  have hm0 : (m : ℂ) ≠ 0 := by exact_mod_cast hm.ne'
  have ht0 : (t : ℂ) ≠ 0 := by exact_mod_cast ht.ne'
  set τ : ℝ := m * t with hτd
  have hτ : 0 < τ := by positivity
  have hv0 : v₁ ≠ 0 := by intro h; rw [h, norm_zero] at hv₁; exact zero_ne_one hv₁
  have hv1 : v₁ ≠ 1 := by
    intro h; have := hvδ 0 le_rfl; rw [h] at this; simp at this; linarith
  -- the conjugate point `v₂ = v₁⁻¹`
  set v₂ := v₁⁻¹ with hv₂d
  have hv₂n : ‖v₂‖ = 1 := by rw [hv₂d, norm_inv, hv₁, inv_one]
  have hv₂δ : ∀ s : ℝ, 0 ≤ s → δ ≤ ‖1 - v₂ * cexp (-(s : ℂ))‖ := by
    intro s hs
    have e : ‖1 - v₂ * cexp (-(s : ℂ))‖ = ‖1 - v₁ * cexp (-(s : ℂ))‖ := by
      rw [hv₂d, Complex.inv_eq_conj hv₁, ← Complex.norm_conj (1 - v₁ * cexp (-(s : ℂ)))]
      congr 1
      rw [map_sub, map_one, map_mul, ← Complex.exp_conj, map_neg, Complex.conj_ofReal]
    rw [e]; exact hvδ s hs
  have hvU : ∀ w : ℂ, ‖w‖ = 1 → (∀ s : ℝ, 0 ≤ s → δ ≤ ‖1 - w * cexp (-(s : ℂ))‖) →
      ∀ s : ℝ, 0 ≤ s → ‖w * cexp (-(s : ℂ))‖ ≤ 1 ∧ δ ≤ ‖1 - w * cexp (-(s : ℂ))‖ :=
    fun w hw hwδ s hs ↦ ⟨by
      rw [norm_mul, hw, one_mul, Complex.norm_exp, Real.exp_le_one_iff]; simp; linarith,
      hwδ s hs⟩
  have hU1 := hvU v₁ hv₁ hvδ
  have hU2 := hvU v₂ hv₂n hv₂δ
  have hne1 : ∀ w : ℂ, δ ≤ ‖1 - w‖ → w ≠ 1 := fun w hw h ↦ by
    rw [h, sub_self, norm_zero] at hw; linarith
  -- `k` and `σ`
  set b := a - θ * t with hbd
  have hb : 0 < b := by linarith
  have hθt : 0 ≤ θ * t := mul_nonneg hθ0 ht.le
  set k := ⌈b / τ⌉₊ with hkd
  have hk1 : b / τ ≤ k := Nat.le_ceil _
  have hk2 : (k : ℝ) < b / τ + 1 := Nat.ceil_lt_add_one (by positivity)
  have hkpos : 0 < k := Nat.lt_ceil.2 (by simpa using div_pos hb hτ)
  set σ := k * τ - b with hσd
  have hσ0 : 0 ≤ σ := by
    rw [div_le_iff₀ hτ] at hk1; linarith
  have hστ : σ < τ := by
    have := mul_lt_mul_of_pos_right hk2 hτ
    rw [add_mul, div_mul_cancel₀ _ hτ.ne', one_mul] at this
    linarith
  -- the points
  have hQ := z8_norm_Q hm ht
  have hQ0 : z8_Q m t ≠ 0 := Complex.exp_ne_zero _
  set u := v₁ * cexp (a : ℂ) * cexp (-((θ : ℂ) * t)) with hud
  have hu : u = v₁ * cexp (b : ℂ) := by
    rw [hud, mul_assoc, ← Complex.exp_add, hbd]; push_cast; ring_nf
  have hu0 : u ≠ 0 := by rw [hu]; exact mul_ne_zero hv0 (Complex.exp_ne_zero _)
  have hQk : z8_Q m t ^ k = cexp (-((k : ℂ) * τ)) := by
    rw [z8_Q, ← Complex.exp_nat_mul]; congr 1; rw [hτd]; push_cast; ring
  have hu' : u * z8_Q m t ^ k = v₁ * cexp (-(σ : ℂ)) := by
    rw [hu, hQk, mul_assoc, ← Complex.exp_add, hσd]; push_cast; ring_nf
  have hQu' : z8_Q m t / (u * z8_Q m t ^ k) = v₂ * cexp (-((τ - σ : ℝ) : ℂ)) := by
    rw [hu', div_eq_iff (mul_ne_zero hv0 (Complex.exp_ne_zero _)), hv₂d,
      n77_aa2_inv_mul_exp hv0, z8_Q, hτd]
    push_cast; ring_nf
  have hQu : z8_Q m t / u = v₂ * cexp (-(a : ℂ)) * cexp (-((((m : ℝ) - θ : ℝ) : ℂ) * t)) := by
    rw [hu, div_eq_iff (mul_ne_zero hv0 (Complex.exp_ne_zero _)), hv₂d,
      show ∀ A B C : ℂ, v₁⁻¹ * cexp A * cexp B * (v₁ * cexp C) = cexp (A + B + C) from
        fun A B C ↦ by rw [Complex.exp_add, Complex.exp_add]; field_simp, z8_Q, hbd]
    push_cast; ring_nf
  have hQu2 : v₂ * cexp (-(a : ℂ)) * cexp (-((((m : ℝ) - θ : ℝ) : ℂ) * t)) =
      v₂ * cexp (-((τ + b : ℝ) : ℂ)) := by
    rw [mul_assoc, ← Complex.exp_add, hτd, hbd]; push_cast; ring_nf
  have hτb : 0 ≤ τ + b := by linarith
  have hw₀ := hU2 a (by linarith)
  -- the three products as exponentials
  have P1 := z8_qpi_eq hm ht (hU1 σ hσ0).1 (hne1 (v₁ * cexp (-(σ : ℂ))) (hU1 σ hσ0).2)
  have P2 := z8_qpi_eq hm ht (hU2 (τ - σ) (by linarith)).1
    (hne1 (v₂ * cexp (-((τ - σ : ℝ) : ℂ))) (hU2 (τ - σ) (by linarith)).2)
  have P3 : qPochhammerInf (z8_Q m t / u) (z8_Q m t) = cexp (-z8_L m t
      (v₂ * cexp (-(a : ℂ)) * cexp (-((((m : ℝ) - θ : ℝ) : ℂ) * t)))) := by
    rw [hQu]; rw [hQu2] at ⊢
    exact z8_qpi_eq hm ht (hU2 _ hτb).1 (hne1 _ (hU2 _ hτb).2)
  have R := qPochhammerInf_reverse hQ hQ0 hu0 k
  rw [hQu', hu', P1, P2, P3] at R
  -- `ψ = log(−v₁)`
  set ψ := Complex.log (-v₁) with hψd
  have hψ : cexp ψ = -v₁ := Complex.exp_log (neg_ne_zero.2 hv0)
  have hψim : |ψ.im| < π := n77_aa2_im_log_neg hv₁ hv1
  have hv₁e : v₁ = -cexp ψ := by rw [hψ]; ring
  have hv₂e : v₂ = -cexp (-ψ) := by rw [hv₂d, hv₁e, Complex.exp_neg]; field_simp
  set n := k * (k - 1) / 2 with hnd
  have hn2 : (n : ℂ) * 2 = k * (k - 1) := by
    have h := Nat.div_two_mul_two_of_even (Nat.even_mul_pred_self k)
    rw [← hnd] at h
    have : ((n * 2 : ℕ) : ℂ) = ((k * (k - 1) : ℕ) : ℂ) := by rw [h]
    push_cast [Nat.cast_sub hkpos] at this; exact this
  have hpow : (-u) ^ k = cexp (k * (ψ + b)) := by
    rw [hu, show -(v₁ * cexp (b : ℂ)) = cexp (ψ + b) by rw [Complex.exp_add, hψ]; ring,
      ← Complex.exp_nat_mul]
  have hQn : z8_Q m t ^ n = cexp (n * -((m : ℂ) * t)) := by
    rw [z8_Q, ← Complex.exp_nat_mul]
  set L1 := z8_L m t (v₁ * cexp (-(σ : ℂ)))
  set L2 := z8_L m t (v₂ * cexp (-((τ - σ : ℝ) : ℂ)))
  set L3 := z8_L m t (v₂ * cexp (-(a : ℂ)) * cexp (-((((m : ℝ) - θ : ℝ) : ℂ) * t)))
  have hmain : qPochhammerInf u (z8_Q m t) =
      cexp (k * (ψ + b) + n * -((m : ℂ) * t) - L1 - L2 + L3) := by
    rw [hpow, hQn] at R
    have h3 : cexp (-L3) ≠ 0 := Complex.exp_ne_zero _
    have : qPochhammerInf u (z8_Q m t) = qPochhammerInf u (z8_Q m t) * cexp (-L3) * cexp L3 := by
      rw [mul_assoc, ← Complex.exp_add, neg_add_cancel, Complex.exp_zero, mul_one]
    rw [this, R]
    simp only [← Complex.exp_add]
    congr 1; ring
  set v := v₁ * cexp (a : ℂ) with hvd
  set E := k * (ψ + b) + n * -((m : ℂ) * t) - L1 - L2 + L3 +
    (Li2c v / ((m : ℂ) * t) + (θ / m - 1 / 2) * Complex.log (1 - v)) with hEd
  refine ⟨E, ?_, by rw [hmain, hEd]; congr 1; ring⟩
  -- the approximations
  have A1 := z8_L_approx hm ht (θ := σ / t) (by positivity) hδ hU1
  rw [show ((σ / t : ℝ) : ℂ) * t = (σ : ℂ) by push_cast; field_simp] at A1
  have A1' := n77_aa2_approx_le hm ht (θ := σ / t) (by positivity)
    (by rw [div_le_iff₀ ht]; linarith) hδ
  have A2 := z8_L_approx hm ht (θ := (τ - σ) / t) (by
    have : 0 ≤ τ - σ := by linarith
    positivity) hδ hU2
  rw [show (((τ - σ) / t : ℝ) : ℂ) * t = ((τ - σ : ℝ) : ℂ) by push_cast; field_simp] at A2
  have A2' := n77_aa2_approx_le hm ht (θ := (τ - σ) / t) (by
    have : 0 ≤ τ - σ := by linarith
    positivity) (by rw [div_le_iff₀ ht]; linarith) hδ
  have A3 := n77_aa2_L_shift hm ht hδ hU2 (a := a) (θ := (m : ℝ) - θ) (by linarith)
    (by linarith) (by linarith) (by rw [hτd] at hτb; rw [hbd] at hτb; nlinarith)
  -- the identities
  set w₀ := v₂ * cexp (-(a : ℂ)) with hw₀d
  have hw₀n := hw₀.1
  have hw₀1 := hne1 _ hw₀.2
  have hw₀e : w₀ = -cexp (-(ψ + a)) := by
    rw [hw₀d, hv₂e, neg_add, Complex.exp_add]; ring
  have hve : v = -cexp (ψ + a) := by rw [hvd, hv₁e, Complex.exp_add]; ring
  have hνim : |(ψ + (a : ℂ)).im| < π := by simpa using hψim
  have I1 : V210.Li2 v₁ + V210.Li2 v₂ = -((π : ℂ) ^ 2 / 6) - ψ ^ 2 / 2 := by
    have hv21 : v₂ ≠ 1 := hne1 _ (by simpa using hv₂δ 0 le_rfl)
    rw [← Li2c_eq_Li2 hv₁.le hv1, ← Li2c_eq_Li2 hv₂n.le hv21, hv₁e, hv₂e]
    exact n49_Li2c_reflect hψim
  have I2 : Complex.log (1 - v₁) = ψ + Complex.log (1 - v₂) := by
    rw [hv₁e, hv₂e, sub_neg_eq_add, sub_neg_eq_add]; exact n77_aa2_log_one_add_exp hψim
  have I3 : Li2c v = -((π : ℂ) ^ 2 / 6) - (ψ + a) ^ 2 / 2 - V210.Li2 w₀ := by
    rw [← Li2c_eq_Li2 hw₀n hw₀1, hve, hw₀e]
    have := n49_Li2c_reflect hνim
    linear_combination this
  have I4 : Complex.log (1 - v) = (ψ + a) + Complex.log (1 - w₀) := by
    rw [hve, hw₀e, sub_neg_eq_add, sub_neg_eq_add]; exact n77_aa2_log_one_add_exp hνim
  -- the main part
  set M1 := V210.Li2 v₁ / ((m : ℂ) * t) + ((σ / t : ℝ) : ℂ) / m * Complex.log (1 - v₁) -
    Complex.log (1 - v₁) / 2
  set M2 := V210.Li2 v₂ / ((m : ℂ) * t) + (((τ - σ) / t : ℝ) : ℂ) / m * Complex.log (1 - v₂) -
    Complex.log (1 - v₂) / 2
  set M3 := V210.Li2 w₀ / ((m : ℂ) * t) + (((m : ℝ) - θ : ℝ) : ℂ) / m * Complex.log (1 - w₀) -
    Complex.log (1 - w₀) / 2
  have hmainE : k * (ψ + b) + n * -((m : ℂ) * t) - M1 - M2 + M3 +
      (Li2c v / ((m : ℂ) * t) + (θ / m - 1 / 2) * Complex.log (1 - v)) =
      ((θ ^ 2 * t / (2 * m) - θ * t / 2 + σ / 2 - σ ^ 2 / (2 * τ) : ℝ) : ℂ) := by
    have hn : (n : ℂ) = k * (k - 1) / 2 := by linear_combination hn2 / 2
    simp only [M1, M2, M3]
    rw [I3, I4, I2, hn, hσd, hbd, hτd]
    have I1' : V210.Li2 v₁ = -((π : ℂ) ^ 2 / 6) - ψ ^ 2 / 2 - V210.Li2 v₂ := by
      linear_combination I1
    rw [I1']
    push_cast
    field_simp
    ring
  have hEeq : E = ((θ ^ 2 * t / (2 * m) - θ * t / 2 + σ / 2 - σ ^ 2 / (2 * τ) : ℝ) : ℂ) +
      (M1 - L1) + (M2 - L2) + (L3 - M3) := by
    rw [← hmainE, hEd]; ring
  rw [hEeq]
  have hR := n77_aa2_R_bound hm' ht hθ0 hθ hσ0 hστ.le hτd
  have n1 : ‖M1 - L1‖ ≤ 5 * m / δ * t := by rw [norm_sub_rev]; exact A1.trans A1'
  have n2 : ‖M2 - L2‖ ≤ 5 * m / δ * t := by rw [norm_sub_rev]; exact A2.trans A2'
  have n3 : ‖L3 - M3‖ ≤ 16 * m / δ * t := A3
  calc _ ≤ ‖((θ ^ 2 * t / (2 * m) - θ * t / 2 + σ / 2 - σ ^ 2 / (2 * τ) : ℝ) : ℂ)‖ +
        ‖M1 - L1‖ + ‖M2 - L2‖ + ‖L3 - M3‖ := by
        refine (norm_add_le _ _).trans (add_le_add ((norm_add_le _ _).trans
          (add_le_add (norm_add_le _ _) le_rfl)) le_rfl)
    _ ≤ (30 * m / δ + 4 * m) * t := by
        rw [Complex.norm_real, Real.norm_eq_abs]
        have : (30 * m / δ + 4 * m) * t =
            4 * m * t + 5 * m / δ * t + 5 * m / δ * t + 16 * m / δ * t + 4 * (m / δ * t) := by
          ring
        have : 0 ≤ m / δ * t := by positivity
        linarith

end MockTheta.N77
