module

public import MockTheta.N77EGNear
import Mathlib.Tactic

/-!
# v225 Lemma P286, step 6: the whole piece (generic form)

A copy of `N71E2Piece` (v218) for the hypothesis `n77_e_gG` of `N77EGNear`.

Data as in `N71E2Near` (`a, P`, the direction `ω`, `|ω| = 1`, real `0 < T ≤ 1/2`). With the
Laplace integral along the whole ray `L(y) = ∫₀^∞ e^{−x/T}E(P(y), xω) dx` (`n77_e_gLap`, so that
`1 + ωL(y)` is `𝔅_φ(û(y))` when `τ = Tω`):

* `n77_e_gpiece_eq`: `∫_{−r}^{r} e^{−y²/(2T)}a(y)(1 + ωL(y)) dy =
  ∫₀^{r²/2} e^{−x/T}x^{−1/2}𝔟(x) dx + ω∫₀^r e^{−W²/(2T)}F(W) dW`, where `F(W)` is the part
  `x > r²/2 − W²/2` of the folded Laplace integral (fold `y ↦ ±y`, split at
  `x = r²/2 − W²/2`, `N71E2Near` for the part `x ≤ r²/2 − W²/2`);
* `n77_e_ggeneric`: if `|a| ≤ M_a` and `|E(P(y), xω)| ≤ c·e^{2(cx)^{1/2}}` (Lemma P268 (c)),
  the remainder is at most `r·2M_a·c·e^c·e^{r²/2}·e^{−(r²/2)/T}`.
-/

@[expose] public section

open Complex Set Filter Topology MeasureTheory Metric
open scoped Interval

noncomputable section

namespace MockTheta.N77

open MockTheta.N71

open V210 (Econv Omega Sset)

/-- `L(y) = ∫₀^∞ e^{−x/T}E(P(y), xω) dx`. -/
def n77_e_gLap (P : ℝ → ℂ) (ω : ℂ) (T : ℝ) (y : ℝ) : ℂ :=
  ∫ x in Ioi (0 : ℝ), cexp (-(x : ℂ) / (T : ℂ)) * Econv (P y, (x : ℂ) * ω)

/-- The part `x > r²/2 − W²/2` of the folded Laplace integral at `W`. -/
def n77_e_gFar (a P : ℝ → ℂ) (ω : ℂ) (T r W : ℝ) : ℂ :=
  ∫ x : ℝ in Ioi (r ^ 2 / 2 - W ^ 2 / 2), cexp (-(x : ℂ) / (T : ℂ)) * n77_e_gmS a P ω W x

/-- The integrand of the piece: `e^{−y²/(2T)}a(y)(1 + ωL(y))`. -/
def n77_e_gK (a P : ℝ → ℂ) (ω : ℂ) (T : ℝ) (y : ℝ) : ℂ :=
  cexp (-(y : ℂ) ^ 2 / (2 * (T : ℂ))) * (a y * (1 + ω * n77_e_gLap P ω T y))

variable {a P : ℝ → ℂ} {ω : ℂ} {r : ℝ}

lemma n77_e_gfold {k : ℝ → ℂ} {b : ℝ} (hb : 0 ≤ b) (hk : IntervalIntegrable k volume (-b) b) :
    IntervalIntegrable (fun s ↦ k s + k (-s)) volume 0 b ∧
      ∫ s in (-b)..b, k s = ∫ s in (0 : ℝ)..b, (k s + k (-s)) := by
  have h1 : IntervalIntegrable k volume (-b) 0 :=
    hk.mono_set (by rw [uIcc_of_le (by linarith), uIcc_of_le (by linarith)]
                    exact Icc_subset_Icc le_rfl hb)
  have h2 : IntervalIntegrable k volume 0 b :=
    hk.mono_set (by rw [uIcc_of_le hb, uIcc_of_le (by linarith)]
                    exact Icc_subset_Icc (by linarith) le_rfl)
  have h3 : IntervalIntegrable (fun s ↦ k (-s)) volume 0 b := by
    have := (IntervalIntegrable.iff_comp_neg (f := k) (a := -b) (b := 0)).1 h1
    rw [neg_neg, neg_zero] at this
    exact this.symm
  refine ⟨h2.add h3, ?_⟩
  rw [← intervalIntegral.integral_add_adjacent_intervals h1 h2,
    intervalIntegral.integral_add h2 h3, add_comm]
  congr 1
  rw [intervalIntegral.integral_comp_neg]; simp

/-! ### The piece -/

lemma n77_e_gpointwise (T : ℝ)
    (hL : ∀ y ∈ Icc (-r) r, IntegrableOn
      (fun x : ℝ ↦ cexp (-(x : ℂ) / (T : ℂ)) * Econv (P y, (x : ℂ) * ω)) (Ioi 0))
    {W : ℝ} (hW : W ∈ Icc 0 r) :
    a W * n77_e_gLap P ω T W + a (-W) * n77_e_gLap P ω T (-W) =
      n77_e_gNf a P ω T r W + n77_e_gFar a P ω T r W := by
  set X := r ^ 2 / 2 - W ^ 2 / 2
  have hX0 : 0 ≤ X := by have := V211.W_sq_le' hW.1 hW.2; simp only [X]; linarith
  set f : ℝ → ℝ → ℂ := fun y x ↦ cexp (-(x : ℂ) / (T : ℂ)) * Econv (P y, (x : ℂ) * ω)
  have hW1 : W ∈ Icc (-r) r := ⟨by linarith [hW.1, hW.2], hW.2⟩
  have hW2 : -W ∈ Icc (-r) r := ⟨by linarith [hW.2], by linarith [hW.1, hW.2]⟩
  have i1 := hL W hW1
  have i2 := hL (-W) hW2
  have j1 : IntervalIntegrable (f W) volume 0 X :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le hX0).2 (i1.mono_set Ioc_subset_Ioi_self)
  have j2 : IntervalIntegrable (f (-W)) volume 0 X :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le hX0).2 (i2.mono_set Ioc_subset_Ioi_self)
  have k1 : IntegrableOn (f W) (Ioi X) := i1.mono_set (Ioi_subset_Ioi hX0)
  have k2 : IntegrableOn (f (-W)) (Ioi X) := i2.mono_set (Ioi_subset_Ioi hX0)
  have s1 : n77_e_gLap P ω T W = (∫ x in (0 : ℝ)..X, f W x) + ∫ x in Ioi X, f W x :=
    (intervalIntegral.integral_interval_add_Ioi i1 k1).symm
  have s2 : n77_e_gLap P ω T (-W) = (∫ x in (0 : ℝ)..X, f (-W) x) + ∫ x in Ioi X, f (-W) x :=
    (intervalIntegral.integral_interval_add_Ioi i2 k2).symm
  have hN : n77_e_gNf a P ω T r W =
      a W * (∫ x in (0 : ℝ)..X, f W x) + a (-W) * ∫ x in (0 : ℝ)..X, f (-W) x := by
    rw [← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_const_mul,
      ← intervalIntegral.integral_add (j1.const_mul _) (j2.const_mul _), n77_e_gNf]
    refine intervalIntegral.integral_congr fun x _ ↦ ?_
    simp only [f, n77_e_gmS]; ring
  have hF : n77_e_gFar a P ω T r W =
      a W * (∫ x in Ioi X, f W x) + a (-W) * ∫ x in Ioi X, f (-W) x := by
    rw [← integral_const_mul, ← integral_const_mul,
      ← integral_add (k1.const_mul _) (k2.const_mul _), n77_e_gFar]
    refine integral_congr_ae (ae_of_all _ fun x ↦ ?_)
    simp only [f, n77_e_gmS]; ring
  rw [hN, hF, s1, s2]; ring

/-- The piece: main term plus `ω∫₀^r e^{−W²/(2T)}F(W) dW`. -/
lemma n77_e_gpiece_eq (hG : n77_e_gG a P ω r) (T : ℝ)
    (hL : ∀ y ∈ Icc (-r) r, IntegrableOn
      (fun x : ℝ ↦ cexp (-(x : ℂ) / (T : ℂ)) * Econv (P y, (x : ℂ) * ω)) (Ioi 0))
    (hk : IntervalIntegrable (n77_e_gK a P ω T) volume (-r) r) :
    ∫ y in (-r)..r, n77_e_gK a P ω T y =
      (∫ x in (0 : ℝ)..(r ^ 2 / 2), cexp (-(x : ℂ) / (T : ℂ)) * (((√x)⁻¹ : ℝ) : ℂ) *
        n77_e_gBg a P ω (√(2 * x))) +
      ω * ∫ W in (0 : ℝ)..r, cexp (-(W : ℂ) ^ 2 / (2 * (T : ℂ))) * n77_e_gFar a P ω T r W := by
  have hr := hG.pos
  set g : ℝ → ℂ := fun W ↦ cexp (-(W : ℂ) ^ 2 / (2 * (T : ℂ)))
  have hgc : Continuous g := by fun_prop
  obtain ⟨htot, hfold⟩ := n77_e_gfold hr.le hk
  rw [hfold, n77_e_gmain_eq hr]
  have hT : ∀ W ∈ [[(0 : ℝ), r]], n77_e_gK a P ω T W + n77_e_gK a P ω T (-W) =
      g W * (a W + a (-W)) + ω * (g W * n77_e_gNf a P ω T r W) +
        ω * (g W * n77_e_gFar a P ω T r W) := by
    intro W hW
    rw [uIcc_of_le hr.le] at hW
    have hp := n77_e_gpointwise (a := a) T hL hW
    simp only [n77_e_gK, g]
    rw [show ((-W : ℝ) : ℂ) = -(W : ℂ) by push_cast; rfl, neg_sq]
    linear_combination (cexp (-(W : ℂ) ^ 2 / (2 * (T : ℂ)))) * ω * hp
  obtain ⟨hN, hJ, hNJ⟩ := n77_e_gnear_eq_J hG T
  have hA : IntervalIntegrable (fun W ↦ g W * (a W + a (-W))) volume 0 r :=
    (hgc.mul (hG.ca.add (hG.ca.comp continuous_neg))).intervalIntegrable _ _
  have hF : IntervalIntegrable (fun W ↦ ω * (g W * n77_e_gFar a P ω T r W)) volume 0 r := by
    have h := (htot.sub hA).sub (hN.const_mul ω)
    refine h.congr fun W hW ↦ ?_
    have := hT W (uIoc_subset_uIcc hW)
    change _ - _ - _ = _
    rw [this]; ring
  rw [intervalIntegral.integral_congr hT,
    intervalIntegral.integral_add (hA.add (hN.const_mul ω)) hF,
    intervalIntegral.integral_add hA (hN.const_mul ω), intervalIntegral.integral_const_mul,
    intervalIntegral.integral_const_mul, hNJ, ← intervalIntegral.integral_const_mul,
    ← intervalIntegral.integral_add hA (hJ.const_mul ω)]
  congr 1
  refine intervalIntegral.integral_congr fun W _ ↦ ?_
  simp only [g]; ring

/-! ### Bounds -/

lemma n77_e_gnorm_cexp_div (x T : ℝ) :
    ‖cexp (-(x : ℂ) / (T : ℂ))‖ = Real.exp (-x / T) := by
  rw [show -(x : ℂ) / (T : ℂ) = ((-x / T : ℝ) : ℂ) by push_cast; ring, Complex.norm_exp_ofReal]

lemma n77_e_glap_pt {c T x : ℝ} (hc : 0 ≤ c) (hx : 0 ≤ x) {E : ℂ}
    (hE : ‖E‖ ≤ c * Real.exp (2 * √(c * x))) :
    ‖cexp (-(x : ℂ) / (T : ℂ)) * E‖ ≤ c * Real.exp c * Real.exp (-(1 / T - 1) * x) := by
  rw [norm_mul, n77_e_gnorm_cexp_div]
  have h2 : 2 * √(c * x) ≤ 1 * x + c / 1 := V210.two_sqrt_le hc hx one_pos
  calc Real.exp (-x / T) * ‖E‖ ≤ Real.exp (-x / T) * (c * Real.exp (1 * x + c / 1)) := by
        gcongr; exact hE.trans (by gcongr)
    _ = c * Real.exp c * Real.exp (-(1 / T - 1) * x) := by
        rw [mul_left_comm, mul_assoc, ← Real.exp_add, ← Real.exp_add]
        congr 2; ring

lemma n77_e_gintegral_exp_Ioi {b : ℝ} (hb : 0 < b) (X : ℝ) :
    ∫ x in Ioi X, Real.exp (-b * x) = Real.exp (-b * X) / b := by
  rw [integral_exp_mul_Ioi (by linarith) X]; field_simp

lemma n77_e_gmeasurable_F (hP : Continuous P) (T : ℝ) :
    Measurable fun q : ℝ × ℝ ↦ cexp (-(q.2 : ℂ) / (T : ℂ)) * Econv (P q.1, (q.2 : ℂ) * ω) := by
  refine (by fun_prop : Continuous fun q : ℝ × ℝ ↦ cexp (-(q.2 : ℂ) / (T : ℂ))).measurable.mul
    (n71_e2_measurable_Econv.comp ?_)
  exact (by fun_prop : Continuous fun q : ℝ × ℝ ↦ ((P q.1, (q.2 : ℂ) * ω) : ℂ × ℂ)).measurable

lemma n77_e_gintegrableOn_lap (hP : Continuous P) {c T : ℝ} (hc : 0 ≤ c) (hT : 0 < T)
    (hT1 : T ≤ 1 / 2) {y : ℝ}
    (hE : ∀ x : ℝ, 0 ≤ x → ‖Econv (P y, (x : ℂ) * ω)‖ ≤ c * Real.exp (2 * √(c * x))) :
    IntegrableOn (fun x : ℝ ↦ cexp (-(x : ℂ) / (T : ℂ)) * Econv (P y, (x : ℂ) * ω)) (Ioi 0) := by
  have hb : 0 < 1 / T - 1 := by rw [lt_sub_iff_add_lt, zero_add, lt_div_iff₀ hT]; linarith
  have hm : Measurable fun x : ℝ ↦ cexp (-(x : ℂ) / (T : ℂ)) * Econv (P y, (x : ℂ) * ω) :=
    (n77_e_gmeasurable_F hP T).comp (by fun_prop : Measurable fun x : ℝ ↦ ((y, x) : ℝ × ℝ))
  refine ((exp_neg_integrableOn_Ioi 0 hb).const_mul (c * Real.exp c)).mono' hm.aestronglyMeasurable
    ?_
  refine (ae_restrict_iff' measurableSet_Ioi).2 (ae_of_all _ fun x hx ↦ ?_)
  exact n77_e_glap_pt hc (le_of_lt hx) (hE x (le_of_lt hx))

lemma n77_e_gnorm_Lap_le {c T : ℝ} (hc : 0 ≤ c) (hT : 0 < T)
    (hT1 : T ≤ 1 / 2) {y : ℝ}
    (hE : ∀ x : ℝ, 0 ≤ x → ‖Econv (P y, (x : ℂ) * ω)‖ ≤ c * Real.exp (2 * √(c * x))) :
    ‖n77_e_gLap P ω T y‖ ≤ c * Real.exp c := by
  have hb1 : 1 ≤ 1 / T - 1 := by rw [le_sub_iff_add_le, le_div_iff₀ hT]; linarith
  have hb : 0 < 1 / T - 1 := by linarith
  have h := norm_integral_le_of_norm_le
    ((exp_neg_integrableOn_Ioi 0 hb).const_mul (c * Real.exp c))
    ((ae_restrict_iff' measurableSet_Ioi).2 (ae_of_all _ fun x (hx : 0 < x) ↦
      n77_e_glap_pt (T := T) hc (le_of_lt hx) (hE x (le_of_lt hx))))
  refine h.trans ?_
  rw [integral_const_mul, n77_e_gintegral_exp_Ioi hb, mul_zero, Real.exp_zero]
  have : 1 / (1 / T - 1) ≤ 1 := by rw [div_le_one hb]; exact hb1
  have h0 : 0 ≤ c * Real.exp c := by positivity
  calc c * Real.exp c * (1 / (1 / T - 1)) ≤ c * Real.exp c * 1 := by gcongr
    _ = _ := mul_one _

lemma n77_e_gintervalIntegrable_K (hG : n77_e_gG a P ω r) (hω : ‖ω‖ = 1) {c Ma T : ℝ}
    (hc : 0 ≤ c) (hMa : ∀ y ∈ Icc (-r) r, ‖a y‖ ≤ Ma)
    (hE : ∀ y ∈ Icc (-r) r, ∀ x : ℝ, 0 ≤ x →
      ‖Econv (P y, (x : ℂ) * ω)‖ ≤ c * Real.exp (2 * √(c * x)))
    (hT : 0 < T) (hT1 : T ≤ 1 / 2) :
    IntervalIntegrable (n77_e_gK a P ω T) volume (-r) r := by
  have hr := hG.pos
  rw [intervalIntegrable_iff_integrableOn_Ioc_of_le (by linarith)]
  have hLm : StronglyMeasurable (n77_e_gLap P ω T) :=
    (n77_e_gmeasurable_F hG.cP T).stronglyMeasurable.integral_prod_right'
      (ν := volume.restrict (Ioi (0 : ℝ)))
  have hm : AEStronglyMeasurable (n77_e_gK a P ω T) (volume.restrict (Ioc (-r) r)) := by
    exact (by fun_prop : Continuous fun y : ℝ ↦ cexp (-(y : ℂ) ^ 2 / (2 * (T : ℂ))))
      |>.aestronglyMeasurable.mul (hG.ca.aestronglyMeasurable.mul
        (aestronglyMeasurable_const.add (aestronglyMeasurable_const.mul hLm.aestronglyMeasurable)))
  refine IntegrableOn.of_bound measure_Ioc_lt_top hm (Ma * (1 + c * Real.exp c)) ?_
  refine ae_restrict_of_forall_mem measurableSet_Ioc fun y hy ↦ ?_
  have hy' : y ∈ Icc (-r) r := Ioc_subset_Icc_self hy
  have hg : ‖cexp (-(y : ℂ) ^ 2 / (2 * (T : ℂ)))‖ ≤ 1 := by
    rw [show -(y : ℂ) ^ 2 / (2 * (T : ℂ)) = ((-y ^ 2 / (2 * T) : ℝ) : ℂ) by push_cast; ring,
      Complex.norm_exp_ofReal, Real.exp_le_one_iff]
    have : 0 ≤ y ^ 2 / (2 * T) := by positivity
    rw [neg_div]; linarith
  have hl := n77_e_gnorm_Lap_le hc hT hT1 (hE y hy')
  have h1 : ‖1 + ω * n77_e_gLap P ω T y‖ ≤ 1 + c * Real.exp c := by
    refine (norm_add_le _ _).trans ?_
    rw [norm_one, norm_mul, hω, one_mul]; linarith
  have hMa0 : 0 ≤ Ma := (norm_nonneg _).trans (hMa y hy')
  rw [n77_e_gK, norm_mul, norm_mul]
  calc ‖cexp (-(y : ℂ) ^ 2 / (2 * (T : ℂ)))‖ * (‖a y‖ * ‖1 + ω * n77_e_gLap P ω T y‖)
      ≤ 1 * (Ma * (1 + c * Real.exp c)) := by
        gcongr
        exact hMa y hy'
    _ = _ := one_mul _

lemma n77_e_gnorm_Far_le {c Ma T : ℝ} (hc : 0 ≤ c) (hMa : ∀ y ∈ Icc (-r) r, ‖a y‖ ≤ Ma)
    (hE : ∀ y ∈ Icc (-r) r, ∀ x : ℝ, 0 ≤ x →
      ‖Econv (P y, (x : ℂ) * ω)‖ ≤ c * Real.exp (2 * √(c * x)))
    (hT : 0 < T) (hT1 : T ≤ 1 / 2) {W : ℝ} (hW : W ∈ Icc 0 r) :
    ‖n77_e_gFar a P ω T r W‖ ≤
      2 * Ma * (c * Real.exp c) * Real.exp (-(1 / T - 1) * (r ^ 2 / 2 - W ^ 2 / 2)) := by
  set X := r ^ 2 / 2 - W ^ 2 / 2
  have hX0 : 0 ≤ X := by have := V211.W_sq_le' hW.1 hW.2; simp only [X]; linarith
  have hb1 : 1 ≤ 1 / T - 1 := by rw [le_sub_iff_add_le, le_div_iff₀ hT]; linarith
  have hb : 0 < 1 / T - 1 := by linarith
  have hW1 : W ∈ Icc (-r) r := ⟨by linarith [hW.1, hW.2], hW.2⟩
  have hW2 : -W ∈ Icc (-r) r := ⟨by linarith [hW.2], by linarith [hW.1, hW.2]⟩
  have hMa0 : 0 ≤ Ma := (norm_nonneg _).trans (hMa W hW1)
  rw [n77_e_gFar]
  have h := norm_integral_le_of_norm_le
    (f := fun x : ℝ ↦ cexp (-(x : ℂ) / (T : ℂ)) * n77_e_gmS a P ω W x)
    ((exp_neg_integrableOn_Ioi X hb).const_mul (2 * Ma * (c * Real.exp c)))
    ((ae_restrict_iff' measurableSet_Ioi).2 (ae_of_all _ fun x (hx : X < x) ↦ by
      have hx0 : 0 ≤ x := hX0.trans hx.le
      have e1 := n77_e_glap_pt (T := T) hc hx0 (hE W hW1 x hx0)
      have e2 := n77_e_glap_pt (T := T) hc hx0 (hE (-W) hW2 x hx0)
      have e : cexp (-(x : ℂ) / (T : ℂ)) * n77_e_gmS a P ω W x =
          a W * (cexp (-(x : ℂ) / (T : ℂ)) * Econv (P W, (x : ℂ) * ω)) +
            a (-W) * (cexp (-(x : ℂ) / (T : ℂ)) * Econv (P (-W), (x : ℂ) * ω)) := by
        rw [n77_e_gmS]; ring
      rw [e]
      refine (norm_add_le _ _).trans ?_
      rw [norm_mul (a W), norm_mul (a (-W))]
      have h1 := hMa W hW1
      have h2 := hMa (-W) hW2
      calc ‖a W‖ * ‖cexp (-(x : ℂ) / (T : ℂ)) * Econv (P W, (x : ℂ) * ω)‖ +
            ‖a (-W)‖ * ‖cexp (-(x : ℂ) / (T : ℂ)) * Econv (P (-W), (x : ℂ) * ω)‖
          ≤ Ma * (c * Real.exp c * Real.exp (-(1 / T - 1) * x)) +
            Ma * (c * Real.exp c * Real.exp (-(1 / T - 1) * x)) := by gcongr
        _ = 2 * Ma * (c * Real.exp c) * Real.exp (-(1 / T - 1) * x) := by ring))
  refine h.trans ?_
  rw [integral_const_mul, n77_e_gintegral_exp_Ioi hb]
  have h0 : 0 ≤ 2 * Ma * (c * Real.exp c) * Real.exp (-(1 / T - 1) * X) := by positivity
  have : Real.exp (-(1 / T - 1) * X) / (1 / T - 1) ≤ Real.exp (-(1 / T - 1) * X) := by
    rw [div_le_iff₀ hb]; nlinarith [Real.exp_pos (-(1 / T - 1) * X)]
  calc 2 * Ma * (c * Real.exp c) * (Real.exp (-(1 / T - 1) * X) / (1 / T - 1))
      ≤ 2 * Ma * (c * Real.exp c) * Real.exp (-(1 / T - 1) * X) := by gcongr
    _ = _ := rfl

/-- The generic step 6: the piece minus the main term is `O(e^{−(r²/2)/T})`. -/
theorem n77_e_ggeneric (hG : n77_e_gG a P ω r) (hω : ‖ω‖ = 1) {c Ma T : ℝ} (hc : 0 ≤ c)
    (hMa : ∀ y ∈ Icc (-r) r, ‖a y‖ ≤ Ma)
    (hE : ∀ y ∈ Icc (-r) r, ∀ x : ℝ, 0 ≤ x →
      ‖Econv (P y, (x : ℂ) * ω)‖ ≤ c * Real.exp (2 * √(c * x)))
    (hT : 0 < T) (hT1 : T ≤ 1 / 2) :
    ‖(∫ y in (-r)..r, n77_e_gK a P ω T y) -
        ∫ x in (0 : ℝ)..(r ^ 2 / 2), cexp (-(x : ℂ) / (T : ℂ)) * (((√x)⁻¹ : ℝ) : ℂ) *
          n77_e_gBg a P ω (√(2 * x))‖ ≤
      r * (2 * Ma * (c * Real.exp c) * Real.exp (r ^ 2 / 2)) * Real.exp (-(r ^ 2 / 2 / T)) := by
  have hr := hG.pos
  have hL : ∀ y ∈ Icc (-r) r, IntegrableOn
      (fun x : ℝ ↦ cexp (-(x : ℂ) / (T : ℂ)) * Econv (P y, (x : ℂ) * ω)) (Ioi 0) :=
    fun y hy ↦ n77_e_gintegrableOn_lap hG.cP hc hT hT1 (hE y hy)
  rw [n77_e_gpiece_eq hG T hL (n77_e_gintervalIntegrable_K hG hω hc hMa hE hT hT1),
    add_sub_cancel_left, norm_mul, hω, one_mul]
  have hb : ∀ W ∈ Ι (0 : ℝ) r, ‖cexp (-(W : ℂ) ^ 2 / (2 * (T : ℂ))) * n77_e_gFar a P ω T r W‖ ≤
      2 * Ma * (c * Real.exp c) * Real.exp (r ^ 2 / 2) * Real.exp (-(r ^ 2 / 2 / T)) := by
    intro W hW
    rw [uIoc_of_le hr.le] at hW
    have hW' : W ∈ Icc 0 r := ⟨hW.1.le, hW.2⟩
    have hF := n77_e_gnorm_Far_le hc hMa hE hT hT1 hW'
    have hMa0 : 0 ≤ Ma := (norm_nonneg _).trans (hMa 0 ⟨by linarith, hr.le⟩)
    rw [norm_mul, show -(W : ℂ) ^ 2 / (2 * (T : ℂ)) = ((-(W ^ 2 / 2) / T : ℝ) : ℂ) by
      push_cast; ring, Complex.norm_exp_ofReal]
    have hX : r ^ 2 / 2 - W ^ 2 / 2 ≤ r ^ 2 / 2 := by nlinarith [sq_nonneg W]
    calc Real.exp (-(W ^ 2 / 2) / T) * ‖n77_e_gFar a P ω T r W‖
        ≤ Real.exp (-(W ^ 2 / 2) / T) * (2 * Ma * (c * Real.exp c) *
            Real.exp (-(1 / T - 1) * (r ^ 2 / 2 - W ^ 2 / 2))) := by gcongr
      _ = 2 * Ma * (c * Real.exp c) * Real.exp (r ^ 2 / 2 - W ^ 2 / 2) *
            Real.exp (-(r ^ 2 / 2 / T)) := by
          have key : Real.exp (-(W ^ 2 / 2) / T) *
              Real.exp (-(1 / T - 1) * (r ^ 2 / 2 - W ^ 2 / 2)) =
              Real.exp (r ^ 2 / 2 - W ^ 2 / 2) * Real.exp (-(r ^ 2 / 2 / T)) := by
            rw [← Real.exp_add, ← Real.exp_add]; congr 1; field_simp; ring
          calc _ = 2 * Ma * (c * Real.exp c) * (Real.exp (-(W ^ 2 / 2) / T) *
                Real.exp (-(1 / T - 1) * (r ^ 2 / 2 - W ^ 2 / 2))) := by ring
            _ = _ := by rw [key]; ring
      _ ≤ _ := by gcongr
  refine (intervalIntegral.norm_integral_le_of_norm_le_const hb).trans (le_of_eq ?_)
  rw [sub_zero, abs_of_pos hr]; ring

end MockTheta.N77
