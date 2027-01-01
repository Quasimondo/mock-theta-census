module

public import MockTheta.N59B
import Mathlib.Tactic

/-!
# v257 Theorem 286 (2): the majorant and the limit of the horizontal integral through `κ₊`

Notation of `N59A.lean`, `N59B.lean`, `0 ≤ θ < π`.

* `n59_g_bound`: `|g_τ(w)| ≤ e^C(e^{−0.0325w²} + e^{−|w|/2})` for all `w`, `τ` small in `𝒯_K`.
  With `r = Re u°` the real part of the real-scaled point: for `r ≤ R₀` by (3.1)
  (`n53_h_cmp`), the Lipschitz bound `n59_lip` (from `Im u° = v* + O(t)` to `v*`) and the
  quadratic decay `n59_rho_quad`; for `r > R₀` by (3.2) (`n53_h_tail`);
* `n59_gauss_lim`: `∫ g_τ → (π/b)^{1/2}`;
* `n59_B_lim`: `B(τ)/𝔖(θ, c; τ) → 1`.
-/

@[expose] public section

open Complex Set Filter Topology MeasureTheory
open scoped Real

noncomputable section

namespace MockTheta.N59

open MockTheta.V189 MockTheta.N45 MockTheta.N50 MockTheta.N53 QSeries.Analytic

/-- The majorant `e^C(e^{−0.0325w²} + e^{−|w|/2})`. -/
def n59_bd (C : ℝ) (w : ℝ) : ℝ :=
  Real.exp C * (Real.exp (-(0.0325 * w ^ 2)) + Real.exp (-(1 / 2 * |w|)))

lemma n59_bd_int (C : ℝ) : Integrable (n59_bd C) := by
  have h1 : Integrable fun w : ℝ ↦ Real.exp (-(0.0325 * w ^ 2)) := by
    have := integrable_exp_neg_mul_sq (b := 0.0325) (by norm_num)
    simpa [neg_mul] using this
  exact (h1.add (integrable_exp_neg_mul_abs (by norm_num : (0 : ℝ) < 1 / 2))).const_mul _

/-- `(a + e)² ≥ a²/2 − e²`. -/
lemma n59_sq_ge (a e : ℝ) : a ^ 2 / 2 - e ^ 2 ≤ (a + e) ^ 2 := by nlinarith [sq_nonneg (a + 2 * e)]

/-- The arithmetic of the region `Re u° ≤ R₀` in `n59_g_bound`. -/
lemma n59_arith1 {X ρv σ q Lc D₀ T w C₁ KA Re cu M : ℝ} (hT : 0 < T) (hT1 : T ≤ 1)
    (hLc : 0 ≤ Lc) (hX : X ≤ ρv + Lc * (D₀ * T)) (hρ : ρv ≤ σ - 0.065 * q)
    (hq : T * w ^ 2 / 2 - ((D₀ + 1) * T) ^ 2 ≤ q) (hRe : σ / T - KA ≤ Re)
    (hM : C₁ + 0.065 * (D₀ + 1) ^ 2 + Lc * D₀ + KA + cu ≤ M) :
    X / T + C₁ ≤ M + (-(0.0325 * w ^ 2)) + (Re - cu) := by
  have h1 : X ≤ σ - 0.0325 * w ^ 2 * T + 0.065 * ((D₀ + 1) * T) ^ 2 + Lc * D₀ * T := by
    nlinarith
  have h2 : 0.065 * ((D₀ + 1) * T) ^ 2 ≤ 0.065 * (D₀ + 1) ^ 2 * T := by
    have h3 : T ^ 2 ≤ T := by nlinarith
    have h4 : 0 ≤ (D₀ + 1) ^ 2 := sq_nonneg _
    have := mul_le_mul_of_nonneg_left h3 h4
    nlinarith
  have h5 : X / T ≤ σ / T - 0.0325 * w ^ 2 + 0.065 * (D₀ + 1) ^ 2 + Lc * D₀ := by
    rw [div_le_iff₀ hT]
    have e : (σ / T - 0.0325 * w ^ 2 + 0.065 * (D₀ + 1) ^ 2 + Lc * D₀) * T =
        σ - 0.0325 * w ^ 2 * T + 0.065 * (D₀ + 1) ^ 2 * T + Lc * D₀ * T := by
      field_simp
    rw [e]; linarith
  linarith

/-- The arithmetic of the region `Re u° > R₀` in `n59_g_bound`. -/
lemma n59_arith2 {r rs A T s w Re cu M : ℝ} (hT : 0 < T) (hT20 : T ≤ 1 / 20) (hs0 : 0 < s)
    (hsq : s * s = T) (hr : 8 + 2 * rs + 4 * A < r) (hrs : 0 ≤ rs) (hA : 0 ≤ A)
    (hws : |w| * s ≤ r + rs + 1) (hRe : -(A / T) ≤ Re) (hcu : cu ≤ M) :
    -((r - T / 2) ^ 2 / (4 * T)) ≤ M + (-(1 / 2 * |w|)) + (Re - cu) := by
  have hq : (r + rs + 1) / 2 + A ≤ (r - T / 2) ^ 2 / 4 := by
    have hq1 : r - 1 / 40 ≤ r - T / 2 := by linarith
    have hq2 : (r - 1 / 40) ^ 2 ≤ (r - T / 2) ^ 2 := pow_le_pow_left₀ (by linarith) hq1 2
    have hq3 : 4 * (r + 1 / 2) ≤ (r - 1 / 40) ^ 2 := by nlinarith
    linarith
  have h15 : -((r - T / 2) ^ 2 / (4 * T)) ≤ -(((r + rs + 1) / 2 + A) / T) := by
    rw [show (r - T / 2) ^ 2 / (4 * T) = ((r - T / 2) ^ 2 / 4) / T by field_simp]
    exact neg_le_neg (div_le_div_of_nonneg_right hq hT.le)
  have e : ((r + rs + 1) / 2 + A) / T = (r + rs + 1) / (2 * T) + A / T := by field_simp
  have h16 : 1 / 2 * |w| ≤ (r + rs + 1) / (2 * T) := by
    rw [le_div_iff₀ (by positivity)]
    have hTs : T ≤ s := by rw [← hsq]; nlinarith
    have : |w| * T ≤ |w| * s := mul_le_mul_of_nonneg_left hTs (abs_nonneg w)
    linarith
  linarith

set_option maxHeartbeats 3200000 in
-- a long case analysis with many local facts
/-- **The majorant** of `g_τ`, for `τ` small in `𝒯_K`. -/
theorem n59_g_bound {K : ℝ} (hK : 0 ≤ K) (c : ℂ) {θ : ℝ} (h0 : 0 ≤ θ) (hπ : θ < π) :
    ∃ C : ℝ, ∀ᶠ τ in 𝓝[n53_h_T K] (0 : ℂ), ∀ w : ℝ, ‖n59_g θ c τ w‖ ≤ n59_bd C w := by
  have hpi := Real.pi_pos
  have hθ : |θ| ≤ π := abs_le.2 ⟨by linarith, hπ.le⟩
  set u := n50_p347_up θ with hu
  obtain ⟨hr0, hv0, -, hv3⟩ := n50_p347_up_bounds h0 hπ.le
  set rs := u.re with hrs
  set vs := u.im with hvs
  set σ := n50_p347_sigma θ with hσ
  set A := ‖n50_p348_S θ u‖ with hA
  set D₀ := 2 * K * ‖u‖ with hD₀
  set R₀ := 8 + 2 * rs + 4 * A with hR₀
  have hA0 : 0 ≤ A := norm_nonneg _
  have hR₀8 : 8 ≤ R₀ := by rw [hR₀]; linarith
  set Lc := 2 * (R₀ + 3) + 2 * π + 2 with hLc
  have hLc0 : 0 ≤ Lc := by rw [hLc]; positivity
  have hσA : |σ| ≤ A := abs_re_le_norm _
  obtain ⟨C₁, hC₁⟩ := n53_h_cmp hK (R := R₀ + 2) (by linarith) hθ c
  set C₂ := C₁ + 0.065 * (D₀ + 1) ^ 2 + Lc * D₀ + 2 * K * A + ‖c * u‖ with hC₂
  refine ⟨max C₂ ‖c * u‖, ?_⟩
  have hε : (0 : ℝ) < 1 / (20 * (D₀ + 1)) := by positivity
  filter_upwards [hC₁, n53_h_tail hK hθ c, n53_h_ev_good hK, n53_h_ev_small K hε] with τ hcmp
    htail ⟨hτ, hIm, h1, h2⟩ hsm w
  have hT : τ ∈ n53_h_T K := ⟨hτ, hIm⟩
  have ht := n53_h_norm_pos hT
  have hτ0 := n53_h_T_ne hT
  set T := ‖τ‖ with hTdef
  set s := Real.sqrt T with hs
  have hs0 : 0 < s := Real.sqrt_pos.2 ht
  have hsq : s * s = T := Real.mul_self_sqrt ht.le
  have hs1 : s ≤ 1 := by rw [hs, Real.sqrt_le_one]; linarith
  have hTws : T * (w / s) = s * w := by rw [← hsq]; field_simp
  have hD₀T : (D₀ + 1) * T ≤ 1 / 20 := by
    rw [lt_div_iff₀ (by positivity)] at hsm; nlinarith
  -- the point `p = t·u/τ`, within `D₀t` of `u`
  set p : ℂ := (T : ℂ) * (u / τ) with hp
  have hpu : ‖p - u‖ ≤ D₀ * T := by
    rw [hp, show (T : ℂ) * (u / τ) - u = u * ((T : ℂ) / τ - 1) by ring, norm_mul, hD₀]
    have := n59_ratio hT
    calc ‖u‖ * ‖(T : ℂ) / τ - 1‖ ≤ ‖u‖ * (2 * K * T) := by gcongr
      _ = 2 * K * ‖u‖ * T := by ring
  have hpre : |p.re - rs| ≤ D₀ * T := by
    have := abs_re_le_norm (p - u); rw [sub_re] at this; linarith
  have hpim : |p.im - vs| ≤ D₀ * T := by
    have := abs_im_le_norm (p - u); rw [sub_im] at this; linarith
  have hpre' : p.re = T * (u / τ).re := by rw [hp, re_ofReal_mul]
  have hpim' : p.im = T * (u / τ).im := by rw [hp, im_ofReal_mul]
  -- `Re(S(u₊)/τ) ≥ σ/t − 2KA`
  have hSre : σ / T - 2 * K * A ≤ (n50_p348_S θ u / τ).re := by
    have e : n50_p348_S θ u / τ = (n50_p348_S θ u + n50_p348_S θ u * ((T : ℂ) / τ - 1)) / T := by
      have hT0 : (T : ℂ) ≠ 0 := ofReal_ne_zero.2 ht.ne'
      field_simp; ring
    rw [e, div_ofReal_re, add_re]
    have h3 : |(n50_p348_S θ u * ((T : ℂ) / τ - 1)).re| ≤ A * (2 * K * T) := by
      refine (abs_re_le_norm _).trans ?_
      rw [norm_mul]; exact mul_le_mul_of_nonneg_left (n59_ratio hT) (norm_nonneg _)
    rw [le_div_iff₀ ht]
    have e4 : (σ / T - 2 * K * A) * T = σ - A * (2 * K * T) := by
      rw [sub_mul, div_mul_cancel₀ _ ht.ne']; ring
    rw [e4]
    have : σ = (n50_p348_S θ u).re := rfl
    linarith [neg_abs_le (n50_p348_S θ u * ((T : ℂ) / τ - 1)).re]
  have hNre : ‖n59_N θ c τ‖ = Real.exp ((n50_p348_S θ u / τ).re - (c * u).re) := by
    rw [n59_norm_N, sub_re]
  have hcu : |(c * u).re| ≤ ‖c * u‖ := abs_re_le_norm _
  -- the trivial case
  by_cases hw : w ∈ Ioi (-(((u / τ).re + 1 / 2) * s))
  swap
  · rw [n59_g, indicator_of_notMem hw, zero_div, norm_zero]
    unfold n59_bd; positivity
  rw [n59_g, indicator_of_mem hw, norm_div, hNre]
  simp only [mem_Ioi] at hw
  set κ : ℂ := u / τ + ((w / s : ℝ) : ℂ) with hκ
  -- the real-scaled point `u° = t(κ + ½) = r + i·Im p`
  set r : ℝ := p.re + T / 2 + s * w with hr
  have hu0 : (T : ℂ) * (κ + 1 / 2) = (r : ℂ) + (p.im : ℂ) * I := by
    apply Complex.ext
    · simp only [hκ, hr, mul_re, ofReal_re, ofReal_im, add_re, add_im, zero_mul, sub_zero,
        I_re, I_im, mul_zero, mul_one]
      rw [hpre']
      simp; rw [← hTws]; ring
    · simp only [hκ, hr, mul_im, ofReal_re, ofReal_im, add_im, zero_mul, add_zero, I_re, I_im,
        mul_one, add_re, mul_zero]
      rw [hpim']; simp
  have hr_pos : 0 < r := by
    have : 0 < (u / τ).re + 1 / 2 + w / s := by
      have : -((u / τ).re + 1 / 2) < w / s := by rw [lt_div_iff₀ hs0]; linarith
      linarith
    have e : r = T * ((u / τ).re + 1 / 2 + w / s) := by
      rw [hr, hpre', mul_add, mul_add, hTws]; ring
    rw [e]; positivity
  have hpimb : |p.im| ≤ 1.2 := by
    have : |p.im| ≤ |vs| + |p.im - vs| := by
      have := abs_add_le vs (p.im - vs); simpa using this
    rw [abs_of_nonneg (by linarith : 0 ≤ vs)] at this
    nlinarith [Real.pi_lt_d2]
  have hsw : s * w = (r - rs) - (p.re - rs + T / 2) := by rw [hr]; ring
  have hd : |p.re - rs + T / 2| ≤ (D₀ + 1) * T := by
    refine (abs_add_le _ _).trans ?_
    rw [abs_of_pos (by positivity : 0 < T / 2)]; nlinarith
  by_cases hrR : r ≤ R₀
  · -- the region `r ≤ R₀`: (3.1), Lipschitz, quadratic decay
    have hnu0 : ‖(T : ℂ) * (κ + 1 / 2)‖ ≤ R₀ + 2 := by
      rw [hu0]
      refine (Complex.norm_le_abs_re_add_abs_im _).trans ?_
      simp only [add_re, ofReal_re, mul_re, I_re, mul_zero, ofReal_im, I_im, mul_one, sub_self,
        add_zero, add_im, mul_im, zero_add]
      rw [abs_of_pos hr_pos]; linarith
    have hf := hcmp κ (by rw [hu0]; simp; exact hr_pos.le) (by rw [hu0]; simpa using hpimb)
      hnu0
    rw [hu0] at hf
    -- Lipschitz from `r + i·Im p` to `r + iv*`
    have hlip := n59_lip hθ (R := R₀ + 3) (a := (r : ℂ) + (p.im : ℂ) * I)
      (b := (r : ℂ) + (vs : ℂ) * I) (by simp; linarith) (by simpa using hpimb.trans (by norm_num))
      (by
        refine (Complex.norm_le_abs_re_add_abs_im _).trans ?_
        simp only [add_re, ofReal_re, mul_re, I_re, mul_zero, ofReal_im, I_im, mul_one, sub_self,
          add_zero, add_im, mul_im, zero_add]
        rw [abs_of_pos hr_pos]; linarith)
      (by simp; linarith)
      (by simp; rw [abs_of_nonneg (by linarith)]; linarith [Real.pi_lt_d2])
      (by
        refine (Complex.norm_le_abs_re_add_abs_im _).trans ?_
        simp only [add_re, ofReal_re, mul_re, I_re, mul_zero, ofReal_im, I_im, mul_one, sub_self,
          add_zero, add_im, mul_im, zero_add]
        rw [abs_of_pos hr_pos, abs_of_nonneg (by linarith)]; linarith [Real.pi_lt_d2])
    have hab : ‖((r : ℂ) + (p.im : ℂ) * I) - ((r : ℂ) + (vs : ℂ) * I)‖ = |p.im - vs| := by
      rw [show ((r : ℂ) + (p.im : ℂ) * I) - ((r : ℂ) + (vs : ℂ) * I) = ((p.im - vs : ℝ) : ℂ) * I
        by push_cast; ring, norm_mul, norm_I, mul_one, Complex.norm_real, Real.norm_eq_abs]
    rw [hab, show (2 * (R₀ + 3) + 2 * π + 2) = Lc from rfl] at hlip
    have hre1 : (n50_p348_S θ ((r : ℂ) + (p.im : ℂ) * I)).re ≤
        n50_p347_rho θ vs r + Lc * (D₀ * T) := by
      have := (abs_re_le_norm _).trans hlip
      rw [sub_re] at this
      have h4 : Lc * |p.im - vs| ≤ Lc * (D₀ * T) := mul_le_mul_of_nonneg_left hpim hLc0
      rw [n50_p347_rho]
      linarith [le_abs_self ((n50_p348_S θ ((r : ℂ) + (p.im : ℂ) * I)).re -
        (n50_p348_S θ ((r : ℂ) + (vs : ℂ) * I)).re)]
    have hquad := n59_rho_quad h0 hπ.le hr_pos.le
    have hsq2 : T * w ^ 2 / 2 - ((D₀ + 1) * T) ^ 2 ≤ (r - rs) ^ 2 := by
      have e1 : (r - rs) = s * w + (p.re - rs + T / 2) := by rw [hsw]; ring
      have e2 : (s * w) ^ 2 = T * w ^ 2 := by rw [mul_pow, sq s, hsq]
      have := n59_sq_ge (s * w) (p.re - rs + T / 2)
      rw [← e1, e2] at this
      have h5 : (p.re - rs + T / 2) ^ 2 ≤ ((D₀ + 1) * T) ^ 2 := by
        rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) hd 2
      linarith
    -- assemble
    rw [div_le_iff₀ (Real.exp_pos _)]
    refine hf.trans ?_
    have key : (n50_p348_S θ ((r : ℂ) + (p.im : ℂ) * I)).re / T + C₁ ≤
        max C₂ ‖c * u‖ + (-(0.0325 * w ^ 2)) + ((n50_p348_S θ u / τ).re - (c * u).re) := by
      have h9 : C₂ ≤ max C₂ ‖c * u‖ := le_max_left _ _
      have h10 : C₂ = C₁ + 0.065 * (D₀ + 1) ^ 2 + Lc * D₀ + 2 * K * A + ‖c * u‖ := rfl
      exact n59_arith1 ht (by linarith) hLc0 hre1 hquad hsq2 hSre
        (by linarith [le_abs_self (c * u).re])
    calc Real.exp ((n50_p348_S θ ((r : ℂ) + (p.im : ℂ) * I)).re / T + C₁)
        ≤ Real.exp (max C₂ ‖c * u‖ + (-(0.0325 * w ^ 2)) +
          ((n50_p348_S θ u / τ).re - (c * u).re)) := Real.exp_le_exp.2 key
      _ = Real.exp (max C₂ ‖c * u‖) * Real.exp (-(0.0325 * w ^ 2)) *
          Real.exp ((n50_p348_S θ u / τ).re - (c * u).re) := by rw [Real.exp_add, Real.exp_add]
      _ ≤ _ := by
          unfold n59_bd
          refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left ?_ (Real.exp_pos _).le)
            (Real.exp_pos _).le
          linarith [Real.exp_pos (-(1 / 2 * |w|))]
  · -- the region `r > R₀`: (3.2)
    push Not at hrR
    have hreκ : 5 / T ≤ κ.re := by
      have e : κ.re = r / T - 1 / 2 := by
        rw [hκ, add_re, ofReal_re, hr, hpre']
        have : s * w / T = w / s := by rw [← hTws]; field_simp
        rw [← this]; field_simp; ring
      rw [e, div_le_iff₀ ht]
      rw [show (r / T - 1 / 2) * T = r - T / 2 by field_simp]
      linarith
    have himκ : |κ.im| ≤ 1.2 / T := by
      have e : κ.im = p.im / T := by
        rw [hκ, add_im, ofReal_im, add_zero, hpim']; field_simp
      rw [e, abs_div, abs_of_pos ht]; exact div_le_div_of_nonneg_right hpimb ht.le
    have hf := htail κ hreκ himκ
    have e : T * κ.re ^ 2 / 4 = (r - T / 2) ^ 2 / (4 * T) := by
      have e1 : κ.re = (r - T / 2) / T := by
        rw [hκ, add_re, ofReal_re, hr, hpre']
        have : s * w / T = w / s := by rw [← hTws]; field_simp
        rw [← this]; field_simp; ring
      rw [e1]; field_simp
    rw [e] at hf
    rw [div_le_iff₀ (Real.exp_pos _)]
    refine hf.trans ?_
    -- `|w|·√t ≤ r + r* + 1`
    have hws : |w| * s ≤ r + rs + 1 := by
      have h11 : |s * w| ≤ |r - rs| + |p.re - rs + T / 2| := by
        rw [hsw]; exact abs_sub _ _
      rw [abs_mul, abs_of_pos hs0] at h11
      have h12 : |r - rs| ≤ r + rs := by
        rw [abs_le]; constructor <;> linarith
      have : (D₀ + 1) * T ≤ 1 := by linarith
      rw [mul_comm]; linarith
    have key : -((r - T / 2) ^ 2 / (4 * T)) ≤
        max C₂ ‖c * u‖ + (-(1 / 2 * |w|)) + ((n50_p348_S θ u / τ).re - (c * u).re) := by
      have h13 : -(A / T) ≤ (n50_p348_S θ u / τ).re := by
        have := neg_abs_le (n50_p348_S θ u / τ).re
        have h14 : |(n50_p348_S θ u / τ).re| ≤ A / T := by
          refine (abs_re_le_norm _).trans (le_of_eq ?_)
          rw [norm_div]
        linarith
      have h18 : ‖c * u‖ ≤ max C₂ ‖c * u‖ := le_max_right _ _
      exact n59_arith2 ht (by linarith) hs0 hsq (by linarith) hr0 hA0 hws h13
        (by linarith [le_abs_self (c * u).re])
    calc Real.exp (-((r - T / 2) ^ 2 / (4 * T)))
        ≤ Real.exp (max C₂ ‖c * u‖ + (-(1 / 2 * |w|)) +
          ((n50_p348_S θ u / τ).re - (c * u).re)) := Real.exp_le_exp.2 key
      _ = Real.exp (max C₂ ‖c * u‖) * Real.exp (-(1 / 2 * |w|)) *
          Real.exp ((n50_p348_S θ u / τ).re - (c * u).re) := by rw [Real.exp_add, Real.exp_add]
      _ ≤ _ := by
          unfold n59_bd
          refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left ?_ (Real.exp_pos _).le)
            (Real.exp_pos _).le
          linarith [Real.exp_pos (-(0.0325 * w ^ 2))]

end MockTheta.N59
