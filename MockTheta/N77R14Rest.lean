module

public import MockTheta.N77R14Ray
import Mathlib.Tactic

/-!
# v281 Lemma P391: `Σ_j F_r(j)` up to the main ray

With `t' = 2k²t`, `Σ_{j≥0} F_r(j) = F_r(0) + Σ_{j≥0} F_r(j + 1)` and the ray-contour formula
`hasSum_eq_ray_contour` (`η = 1/8`, `m = 1/3`; Gaussian bound from `n77_r13_F_le`,
`n77_r13_geom`): the main line `∫_{(1/2,∞)} F_r = ∫_{(0,∞)} F_r − ∫_{(0,1/2]} F_r`, and
`∫_{(0,∞)} F_r(x)dx = ∫_{(0,∞)} F_r(u/t')du/t'` (rotation onto the real `w`-axis,
`n77_r14_rot`). All pieces except `∫_{(ε,∞)} F_r(u/t')du/t'` are `O(|t||(q; q)_∞||e^X|)`:

  `|Σ_j F_r(j) − ∫_{(ε,∞)} F_r(u/t')du/t'| ≤ C|t||(q; q)_∞||e^X|`   (`n77_r14_rest`),

uniformly in `n`, by the near bound (`F_r(0)`, `∫_{(0,1/2]}`, `∫_{(0,ε]}`, the segments
`Re z = 1/2`) and `n77_r14_rays`.
-/

open Complex Finset Set Filter Topology MeasureTheory QSeries.Modular QSeries.Analytic
open MockTheta.N74
open scoped QTheory Real

@[expose] public section

noncomputable section

namespace MockTheta.N77

/-- **Rotation onto the real `w`-axis**: `∫_{(0,∞)} F_r(x)dx = ∫_{(0,∞)} F_r(u/t')du/t'`. -/
lemma n77_r14_rot (h : ℤ) (k n r : ℕ) (hk : k ≠ 0) {t : ℂ} (ht : n77_r10_Sec t) :
    IntegrableOn (fun x : ℝ ↦ n77_r12_F h k n r t x) (Ioi 0) ∧
      IntegrableOn (fun u : ℝ ↦ n77_r12_F h k n r t (u / (2 * k ^ 2 * t)) / (2 * k ^ 2 * t))
        (Ioi 0) ∧
      ∫ x in Ioi (0 : ℝ), n77_r12_F h k n r t x =
        ∫ u in Ioi (0 : ℝ), n77_r12_F h k n r t (u / (2 * k ^ 2 * t)) / (2 * k ^ 2 * t) := by
  have htre := n77_r10_Sec_re ht
  have ht0 := ht.1
  have hkr : (0 : ℝ) < k := by exact_mod_cast Nat.pos_of_ne_zero hk
  set w : ℂ := 1 / (2 * k ^ 2 * t) with hw
  have hinv : 0 < (1 / t).re := by
    rw [one_div, inv_re]; exact div_pos htre (Complex.normSq_pos.2 ht0)
  set m := min t.re ((1 / t).re / (4 * k ^ 4)) with hm
  have hm0 : 0 < m := lt_min htre (by positivity)
  have hF := n77_r12_F_differentiable h k n r htre
  have hbnd : ∀ a c : ℝ, 0 ≤ a → 0 ≤ c →
      ‖n77_r12_F h k n r t (0 + a * 1 + c * w)‖ ≤
        Real.exp (1 / (1 - ‖n77_r12_q h k t‖)) *
          Real.exp (-(k ^ 2 * m / 4 * (a + c) ^ 2) + 0 * (a + c)) := by
    intro a c ha hc
    have htw : t * w = ((1 / (2 * k ^ 2) : ℝ) : ℂ) := by
      rw [hw]; push_cast; field_simp
    have hz1 : 0 ≤ (t * (0 + a * 1 + c * w)).re := by
      rw [zero_add, mul_one, mul_add, mul_comm t (c * w), mul_assoc, mul_comm w t, htw,
        show t * (a : ℂ) = (a : ℂ) * t by ring, add_re, re_ofReal_mul, ← ofReal_mul, ofReal_re]
      positivity
    have hz2 : m * (a + c) ^ 2 / 2 ≤ (t * (0 + a * 1 + c * w) ^ 2).re := by
      have e : t * (0 + a * 1 + c * w) ^ 2 = ((a ^ 2 : ℝ) : ℂ) * t +
          ((2 * a * c / (2 * k ^ 2) : ℝ) : ℂ) + ((c ^ 2 / (4 * k ^ 4) : ℝ) : ℂ) * (1 / t) := by
        rw [hw]; push_cast; field_simp; ring
      rw [e, add_re, add_re, re_ofReal_mul, re_ofReal_mul, ofReal_re]
      have h1 : m ≤ t.re := min_le_left _ _
      have h2 : m ≤ (1 / t).re / (4 * k ^ 4) := min_le_right _ _
      have h2' : c ^ 2 / (4 * k ^ 4) * (1 / t).re = c ^ 2 * ((1 / t).re / (4 * k ^ 4)) := by
        field_simp
      rw [h2']
      have h3 : 0 ≤ 2 * a * c / (2 * k ^ 2) := by positivity
      nlinarith [sq_nonneg (a - c), sq_nonneg a, sq_nonneg c]
    refine (n77_r13_F_le h k n r htre hz1).trans ?_
    rw [zero_mul, add_zero]
    gcongr
    have hk2 : (0 : ℝ) ≤ k ^ 2 := by positivity
    nlinarith [sq_nonneg (a + c)]
  obtain ⟨hi1, hi2, he⟩ := ray_rotate_of_sector_bound (f := n77_r12_F h k n r t) (g := 0) (v := 1)
    (w := w) (fun a _ c _ ↦ hF _) (C := Real.exp (1 / (1 - ‖n77_r12_q h k t‖)))
    (κ := k ^ 2 * m / 4) (L := 0) (R₀ := 0) (by positivity) (fun a c ha hc _ ↦ hbnd a c ha hc)
  have e1 : (fun s : ℝ ↦ n77_r12_F h k n r t (0 + s * 1) * 1) =
      fun x : ℝ ↦ n77_r12_F h k n r t x := by funext x; simp
  have e2 : (fun s : ℝ ↦ n77_r12_F h k n r t (0 + s * w) * w) =
      fun u : ℝ ↦ n77_r12_F h k n r t (u / (2 * k ^ 2 * t)) / (2 * k ^ 2 * t) := by
    funext u; rw [hw]; simp only [zero_add]; field_simp
  refine ⟨?_, ?_, ?_⟩
  · rw [← e1]; exact hi1
  · rw [← e2]; exact hi2
  · rw [← e1, ← e2]; exact he

/-- The near pieces: `F_r(0)`, `∫_{(0,1/2]} F_r`, `∫_{(0,ε]} F_r(u/t')du/t'` and the two
segments on `Re z = 1/2` are `O(|t||(q; q)_∞||e^X|)`. -/
theorem n77_r14_near_pieces {h : ℤ} {k : ℕ} (hk : Odd k) {c ε : ℝ} (hc0 : 0 < c)
    (hε : 0 < ε) (hεk : ε ≤ 1 / (1000 * k ^ 3)) (hN : n77_r14_NearP h k c ε) :
    ∃ C : ℝ, ∃ δ > 0, ∀ t : ℂ, n77_r10_Sec t → ‖t‖ < δ → ∀ n r : ℕ, r < k →
      ‖n77_r12_F h k n r t 0‖ ≤ C * ‖t‖ *
          ‖qPochhammerInf (n77_r12_q h k t) (n77_r12_q h k t)‖ * ‖cexp (n77_r10_X k t)‖ ∧
      ‖∫ x in Ioc (0 : ℝ) (1 / 2), n77_r12_F h k n r t x‖ ≤ C * ‖t‖ *
          ‖qPochhammerInf (n77_r12_q h k t) (n77_r12_q h k t)‖ * ‖cexp (n77_r10_X k t)‖ ∧
      ‖∫ u in Ioc (0 : ℝ) ε, n77_r12_F h k n r t (u / (2 * k ^ 2 * t)) / (2 * k ^ 2 * t)‖ ≤
          C * ‖t‖ * ‖qPochhammerInf (n77_r12_q h k t) (n77_r12_q h k t)‖ *
            ‖cexp (n77_r10_X k t)‖ ∧
      ‖∫ y : ℝ in (-(1 / 8 : ℝ))..0, n77_r12_F h k n r t (((1 / 2 : ℝ) : ℂ) + y * I) *
          sumKer (((1 / 2 : ℝ) : ℂ) + y * I)‖ ≤ C * ‖t‖ *
          ‖qPochhammerInf (n77_r12_q h k t) (n77_r12_q h k t)‖ * ‖cexp (n77_r10_X k t)‖ ∧
      ‖∫ y : ℝ in (0 : ℝ)..(1 / 8 : ℝ), n77_r12_F h k n r t (((1 / 2 : ℝ) : ℂ) + y * I) *
          (sumKer (((1 / 2 : ℝ) : ℂ) + y * I) + 1)‖ ≤ C * ‖t‖ *
          ‖qPochhammerInf (n77_r12_q h k t) (n77_r12_q h k t)‖ * ‖cexp (n77_r10_X k t)‖ := by
  have hk0 : k ≠ 0 := by obtain ⟨m, rfl⟩ := hk; omega
  have hk1 : (1 : ℝ) ≤ k := by exact_mod_cast Nat.one_le_iff_ne_zero.2 hk0
  have hkr : (0 : ℝ) < k := by linarith
  set C0 : ℝ := (2 / c) ^ k * (2 * k ^ 4 / (0.34 - 0.14) ^ 2) with hC0
  have hC0n : 0 ≤ C0 := by positivity
  have hε1 : ε ≤ 1 := hεk.trans (by
    rw [div_le_one (by positivity)]; nlinarith [pow_le_pow_left₀ (by norm_num) hk1 3])
  refine ⟨C0, min (min (c / (8 * k)) (ε / (2 * k ^ 2))) 1,
    lt_min (lt_min (by positivity) (by positivity)) one_pos, fun t ht htd n r hr ↦ ?_⟩
  have hT : 0 < ‖t‖ := norm_pos_iff.2 ht.1
  have htc : ‖t‖ ≤ c / (8 * k) := htd.le.trans ((min_le_left _ _).trans (min_le_left _ _))
  have htε : ‖t‖ ≤ ε / (2 * k ^ 2) :=
    htd.le.trans ((min_le_left _ _).trans (min_le_right _ _))
  have hT1 : ‖t‖ ≤ 1 := htd.le.trans (min_le_right _ _)
  have htre := n77_r10_Sec_re ht
  set Q := qPochhammerInf (n77_r12_q h k t) (n77_r12_q h k t)
  set EX := ‖cexp (n77_r10_X k t)‖
  -- the common bound
  have hB : (2 / c) ^ k * ‖Q‖ * Real.exp (0.14 / (k ^ 2 * ‖t‖)) ≤ C0 * ‖t‖ ^ 2 * ‖Q‖ * EX := by
    have := n77_r14_absorb hk0 ht (β := 0.14) (by norm_num)
    calc (2 / c) ^ k * ‖Q‖ * Real.exp (0.14 / (k ^ 2 * ‖t‖)) ≤ (2 / c) ^ k * ‖Q‖ *
        (2 * k ^ 4 / (0.34 - 0.14) ^ 2 * ‖t‖ ^ 2 * EX) := by gcongr
      _ = C0 * ‖t‖ ^ 2 * ‖Q‖ * EX := by rw [hC0]; ring
  have hB1 : C0 * ‖t‖ ^ 2 * ‖Q‖ * EX ≤ C0 * ‖t‖ * ‖Q‖ * EX := by
    have : ‖t‖ ^ 2 ≤ ‖t‖ := by nlinarith
    gcongr
  have h1 : 1 ≤ ε / (2 * k ^ 2 * ‖t‖) := by
    rw [le_div_iff₀ (by positivity)]; rw [le_div_iff₀ (by positivity)] at htε; linarith
  -- the near bound on `|z| ≤ 1`, `Re(tz) ≥ 0`
  have hnz : ∀ z : ℂ, 0 ≤ (t * z).re → ‖z‖ ≤ 1 →
      ‖n77_r12_F h k n r t z‖ ≤ C0 * ‖t‖ ^ 2 * ‖Q‖ * EX := fun z hz hz1 ↦
    (hN t ht htc n r hr z hz (hz1.trans h1)).trans hB
  -- the segment `Re z = 1/2`
  have hseg : ∀ y : ℝ, |y| ≤ 1 / 8 →
      ‖n77_r12_F h k n r t (((1 / 2 : ℝ) : ℂ) + y * I)‖ ≤ C0 * ‖t‖ ^ 2 * ‖Q‖ * EX := by
    intro y hy
    refine hnz _ ?_ ?_
    · have e : (t * (((1 / 2 : ℝ) : ℂ) + y * I)).re = t.re / 2 - y * t.im := by
        simp [mul_re]; ring
      rw [e]
      have h1 : |y * t.im| ≤ t.re / 8 := by
        rw [abs_mul]; have := ht.2; nlinarith [abs_nonneg y, abs_nonneg t.im]
      have := neg_abs_le (y * t.im)
      nlinarith [le_abs_self (y * t.im)]
    · refine (norm_add_le _ _).trans ?_
      rw [Complex.norm_real, norm_mul, Complex.norm_real, Complex.norm_I, mul_one,
        Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
      linarith
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · exact (hnz 0 (by simp) (by simp)).trans hB1
  · refine (norm_setIntegral_le_of_norm_le_const (C := C0 * ‖t‖ ^ 2 * ‖Q‖ * EX) (by simp)
      fun x hx ↦ ?_).trans ?_
    · refine hnz _ ?_ ?_
      · rw [mul_comm, re_ofReal_mul]; exact mul_nonneg hx.1.le htre.le
      · rw [Complex.norm_real, Real.norm_of_nonneg hx.1.le]; linarith [hx.2]
    · rw [Real.volume_real_Ioc_of_le (by norm_num)]
      calc C0 * ‖t‖ ^ 2 * ‖Q‖ * EX * (1 / 2 - 0) ≤ C0 * ‖t‖ ^ 2 * ‖Q‖ * EX := by
            have : 0 ≤ C0 * ‖t‖ ^ 2 * ‖Q‖ * EX := by positivity
            nlinarith
        _ ≤ _ := hB1
  · refine (norm_setIntegral_le_of_norm_le_const
      (C := C0 * ‖t‖ ^ 2 * ‖Q‖ * EX / (2 * k ^ 2 * ‖t‖)) (by simp) fun u hu ↦ ?_).trans ?_
    · have hu0 : 0 < u := hu.1
      have hn : ‖(2 * k ^ 2 * t : ℂ)‖ = 2 * k ^ 2 * ‖t‖ := by
        rw [norm_mul, norm_mul, norm_pow, Complex.norm_natCast, Complex.norm_two]
      rw [norm_div, hn, div_le_div_iff_of_pos_right (by positivity)]
      refine (hN t ht htc n r hr _ ?_ ?_).trans hB
      · have ht0 : t ≠ 0 := ht.1
        have e : t * ((u : ℂ) / (2 * k ^ 2 * t)) = ((u / (2 * k ^ 2) : ℝ) : ℂ) := by
          push_cast; field_simp
        rw [e, ofReal_re]; positivity
      · rw [norm_div, Complex.norm_real, Real.norm_of_nonneg hu0.le, hn]
        gcongr; exact hu.2
    · rw [Real.volume_real_Ioc_of_le hε.le, sub_zero]
      have e : C0 * ‖t‖ ^ 2 * ‖Q‖ * EX / (2 * k ^ 2 * ‖t‖) * ε =
          C0 * ‖t‖ * ‖Q‖ * EX * (ε / (2 * k ^ 2)) := by field_simp
      rw [e]
      have : ε / (2 * k ^ 2) ≤ 1 := by
        rw [div_le_one (by positivity)]; nlinarith
      have : 0 ≤ C0 * ‖t‖ * ‖Q‖ * EX := by positivity
      nlinarith
  · refine (intervalIntegral.norm_integral_le_of_norm_le_const (C := C0 * ‖t‖ ^ 2 * ‖Q‖ * EX)
      fun y hy ↦ ?_).trans ?_
    · rw [Set.uIoc_of_le (by norm_num)] at hy
      have hy' : |y| ≤ 1 / 8 := by rw [abs_le]; constructor <;> linarith [hy.1, hy.2]
      rw [norm_mul]
      calc _ ≤ C0 * ‖t‖ ^ 2 * ‖Q‖ * EX * 1 := mul_le_mul (hseg y hy') (n77_r14_ker_vert y).1
            (norm_nonneg _) (by positivity)
        _ = _ := mul_one _
    · rw [show |(0 : ℝ) - -(1 / 8)| = 1 / 8 by norm_num]
      have : 0 ≤ C0 * ‖t‖ ^ 2 * ‖Q‖ * EX := by positivity
      nlinarith
  · refine (intervalIntegral.norm_integral_le_of_norm_le_const (C := C0 * ‖t‖ ^ 2 * ‖Q‖ * EX)
      fun y hy ↦ ?_).trans ?_
    · rw [Set.uIoc_of_le (by norm_num)] at hy
      have hy' : |y| ≤ 1 / 8 := by rw [abs_le]; constructor <;> linarith [hy.1, hy.2]
      rw [norm_mul]
      calc _ ≤ C0 * ‖t‖ ^ 2 * ‖Q‖ * EX * 1 := mul_le_mul (hseg y hy') (n77_r14_ker_vert y).2
            (norm_nonneg _) (by positivity)
        _ = _ := mul_one _
    · rw [show |(1 / 8 : ℝ) - 0| = 1 / 8 by norm_num]
      have : 0 ≤ C0 * ‖t‖ ^ 2 * ‖Q‖ * EX := by positivity
      nlinarith

/-- The Gaussian bound of `F_r` on the region of `hasSum_eq_ray_contour` (`η = 1/8`, `m = 1/3`). -/
lemma n77_r14_region (h : ℤ) (k n r : ℕ) {t : ℂ} (ht : n77_r10_Sec t) (z : ℂ)
    (hz : raySumRegion (1 / 8) (1 / 3) z) :
    ‖n77_r12_F h k n r t z‖ ≤ Real.exp (1 / (1 - ‖n77_r12_q h k t‖)) *
      Real.exp (-(k ^ 2 * (0.1414 * ‖t‖) / 2 * (z.re - 1 / 2) ^ 2)) := by
  obtain ⟨hz1, hz2⟩ := hz
  have hzi : |z.im| ≤ z.re / 3 := by linarith
  obtain ⟨hg1, -, hg3⟩ := n77_r13_geom ht hzi
  have htz : 0 ≤ (t * z).re := le_trans (by positivity) hg1
  refine (n77_r13_F_le h k n r (n77_r10_Sec_re ht) htz).trans ?_
  gcongr
  have h1 : z.re - 1 / 2 ≤ ‖z‖ := by linarith [re_le_norm z]
  have h2 : (z.re - 1 / 2) ^ 2 ≤ ‖z‖ ^ 2 := pow_le_pow_left₀ (by linarith) h1 2
  have h3 : 0.1414 * ‖t‖ * (z.re - 1 / 2) ^ 2 ≤ (t * z ^ 2).re := by nlinarith [norm_nonneg t]
  have hk2 : (0 : ℝ) ≤ k ^ 2 := by positivity
  nlinarith

/-- **Everything but the main ray**: `|Σ_j F_r(j) − ∫_{(ε,∞)} F_r(u/t')du/t'| ≤
C|t||(q; q)_∞||e^X|`, uniformly in `n`, for some `0 < ε ≤ 1/1000`. -/
theorem n77_r14_rest {h : ℤ} {k : ℕ} (hk : Odd k) (hc : Int.gcd h k = 1) :
    ∃ ε : ℝ, 0 < ε ∧ ε ≤ 1 / 1000 ∧ ∃ C : ℝ, ∃ δ > 0, ∀ t : ℂ, n77_r10_Sec t → ‖t‖ < δ →
      ∀ n r : ℕ, r < k →
        ‖(∑' j : ℕ, n77_r12_F h k n r t j) -
            ∫ u : ℝ in Ioi ε, n77_r12_F h k n r t (u / (2 * k ^ 2 * t)) / (2 * k ^ 2 * t)‖ ≤
          C * ‖t‖ * ‖qPochhammerInf (n77_r12_q h k t) (n77_r12_q h k t)‖ *
            ‖cexp (n77_r10_X k t)‖ := by
  have hk0 : k ≠ 0 := by obtain ⟨m, rfl⟩ := hk; omega
  have hk1 : (1 : ℝ) ≤ k := by exact_mod_cast Nat.one_le_iff_ne_zero.2 hk0
  have hkr : (0 : ℝ) < k := by linarith
  obtain ⟨c, hc0, -, hNall⟩ := n77_r14_nearB hk hc
  set ε : ℝ := min (c * k / 4) (1 / (1000 * k ^ 3)) with hεdef
  have hε : 0 < ε := lt_min (by positivity) (by positivity)
  have hεk : ε ≤ 1 / (1000 * k ^ 3) := min_le_right _ _
  have hN : n77_r14_NearP h k c ε := hNall ε hε (min_le_left _ _) hεk
  have hε1 : ε ≤ 1 / 1000 := hεk.trans (by
    rw [div_le_div_iff₀ (by positivity) (by norm_num)]
    nlinarith [pow_le_pow_left₀ (by norm_num) hk1 3])
  obtain ⟨C1, δ1, hδ1, hray⟩ := n77_r14_rays hk hc hc0 hε hεk hN
  obtain ⟨C2, δ2, hδ2, hnp⟩ := n77_r14_near_pieces hk hc0 hε hεk hN
  refine ⟨ε, hε, hε1, 5 * C2 + 2 * C1, min δ1 δ2, lt_min hδ1 hδ2,
    fun t ht htd n r hr ↦ ?_⟩
  have htre := n77_r10_Sec_re ht
  obtain ⟨hR1, hR2⟩ := hray t ht (htd.trans_le (min_le_left _ _)) n r hr
  obtain ⟨hP0, hP1, hP2, hP3, hP4⟩ := hnp t ht (htd.trans_le (min_le_right _ _)) n r hr
  set F := n77_r12_F h k n r t with hFdef
  have hFd : Differentiable ℂ F := n77_r12_F_differentiable h k n r htre
  -- the sum
  have hsumm := n77_r12_F_summable (h := h) hk htre n r
  have hS := hasSum_eq_ray_contour hFd (η := 1 / 8) (m := 1 / 3) (by norm_num) (by norm_num)
    (by have := norm_pos_iff.2 ht.1; positivity) (n77_r14_region h k n r ht)
  have hsplit : ∑' j : ℕ, F j = F 0 + ∑' j : ℕ, F ((j : ℂ) + 1) := by
    rw [hsumm.tsum_eq_zero_add]; push_cast; rfl
  rw [hsplit, hS.tsum_eq]
  -- the main line
  obtain ⟨hi1, hi2, hrot⟩ := n77_r14_rot h k n r hk0 ht
  have hmain : ∫ x in Ioi (0 : ℝ), F (((1 / 2 : ℝ) : ℂ) + x) =
      ∫ x in Ioi (1 / 2 : ℝ), F x := by
    rw [← n77_r14_Ioi_shift (fun x : ℝ ↦ F x) (1 / 2)]; push_cast; rfl
  have hu1 : ∫ x in Ioi (0 : ℝ), F x =
      (∫ x in Ioc (0 : ℝ) (1 / 2), F x) + ∫ x in Ioi (1 / 2 : ℝ), F x := by
    rw [← setIntegral_union (Ioc_disjoint_Ioi le_rfl) measurableSet_Ioi
      (hi1.mono_set Ioc_subset_Ioi_self) (hi1.mono_set (Ioi_subset_Ioi (by norm_num))),
      Ioc_union_Ioi_eq_Ioi (by norm_num)]
  have hu2 : ∫ u in Ioi (0 : ℝ), F (u / (2 * k ^ 2 * t)) / (2 * k ^ 2 * t) =
      (∫ u in Ioc (0 : ℝ) ε, F (u / (2 * k ^ 2 * t)) / (2 * k ^ 2 * t)) +
        ∫ u in Ioi ε, F (u / (2 * k ^ 2 * t)) / (2 * k ^ 2 * t) := by
    rw [← setIntegral_union (Ioc_disjoint_Ioi le_rfl) measurableSet_Ioi
      (hi2.mono_set Ioc_subset_Ioi_self) (hi2.mono_set (Ioi_subset_Ioi hε.le)),
      Ioc_union_Ioi_eq_Ioi hε.le]
  rw [hmain]
  have hm2 : ∫ x in Ioi (1 / 2 : ℝ), F x = (∫ u in Ioc (0 : ℝ) ε, F (u / (2 * k ^ 2 * t)) /
      (2 * k ^ 2 * t)) + (∫ u in Ioi ε, F (u / (2 * k ^ 2 * t)) / (2 * k ^ 2 * t)) -
        ∫ x in Ioc (0 : ℝ) (1 / 2), F x := by
    rw [← hu2, ← hrot, hu1]; ring
  rw [hm2]
  set A0 := F 0
  set A1 := ∫ u in Ioc (0 : ℝ) ε, F (u / (2 * k ^ 2 * t)) / (2 * k ^ 2 * t)
  set A2 := ∫ x in Ioc (0 : ℝ) (1 / 2), F x
  set Rm := ∫ ρ in Ioi (0 : ℝ), F ((((1 / 2 : ℝ) : ℂ) + ((-(1 / 8 : ℝ) : ℝ) : ℂ) * I) +
    ρ * (1 - ((1 / 3 : ℝ) : ℂ) * I)) * sumKer ((((1 / 2 : ℝ) : ℂ) +
      ((-(1 / 8 : ℝ) : ℝ) : ℂ) * I) + ρ * (1 - ((1 / 3 : ℝ) : ℂ) * I)) *
        (1 - ((1 / 3 : ℝ) : ℂ) * I)
  set Rp := ∫ ρ in Ioi (0 : ℝ), F ((((1 / 2 : ℝ) : ℂ) + ((1 / 8 : ℝ) : ℂ) * I) +
    ρ * (1 + ((1 / 3 : ℝ) : ℂ) * I)) * (sumKer ((((1 / 2 : ℝ) : ℂ) +
      ((1 / 8 : ℝ) : ℂ) * I) + ρ * (1 + ((1 / 3 : ℝ) : ℂ) * I)) + 1) *
        (1 + ((1 / 3 : ℝ) : ℂ) * I)
  set V1 := ∫ y : ℝ in (-(1 / 8 : ℝ))..0, F (((1 / 2 : ℝ) : ℂ) + y * I) *
    sumKer (((1 / 2 : ℝ) : ℂ) + y * I)
  set V2 := ∫ y : ℝ in (0 : ℝ)..(1 / 8 : ℝ), F (((1 / 2 : ℝ) : ℂ) + y * I) *
    (sumKer (((1 / 2 : ℝ) : ℂ) + y * I) + 1)
  set B := ∫ u in Ioi ε, F (u / (2 * k ^ 2 * t)) / (2 * k ^ 2 * t)
  have e : A0 + (A1 + B - A2 + Rm - Rp - I * V1 - I * V2) - B =
      A0 + A1 - A2 + Rm - Rp - I * V1 - I * V2 := by ring
  rw [e]
  have hI : ∀ v : ℂ, ‖I * v‖ = ‖v‖ := fun v ↦ by rw [norm_mul, Complex.norm_I, one_mul]
  set D := ‖t‖ * ‖qPochhammerInf (n77_r12_q h k t) (n77_r12_q h k t)‖ * ‖cexp (n77_r10_X k t)‖
  have e2 : ∀ C' : ℝ, C' * ‖t‖ * ‖qPochhammerInf (n77_r12_q h k t) (n77_r12_q h k t)‖ *
      ‖cexp (n77_r10_X k t)‖ = C' * D := fun C' ↦ by simp only [D]; ring
  rw [e2] at hP0 hP1 hP2 hP3 hP4 hR1 hR2 ⊢
  have t1 := norm_sub_le (A0 + A1 - A2 + Rm - Rp - I * V1) (I * V2)
  have t2 := norm_sub_le (A0 + A1 - A2 + Rm - Rp) (I * V1)
  have t3 := norm_sub_le (A0 + A1 - A2 + Rm) Rp
  have t4 := norm_add_le (A0 + A1 - A2) Rm
  have t5 := norm_sub_le (A0 + A1) A2
  have t6 := norm_add_le A0 A1
  rw [hI] at t1 t2
  linarith

end MockTheta.N77
