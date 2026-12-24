module

public import MockTheta.N76MLocal
public import MockTheta.N76KP299
public import QSeries.Analytic.StarPrimitive
import Mathlib.Tactic

/-!
# The local integral at the conjugate saddle along the steepest path `û^σ + v`

For the inverse `u = n76_kk_U` of `𝗌 = σ(w)` at `û^σ` (Lemma P299 (b) of v230), the local
integral `∫_{−𝗌₁}^{𝗌₁} H(t, 𝗌) d𝗌` of `n76_m_mainI_eq` is, up to `O(e^{−m/t})`, the integral
over `v ∈ [−δ, δ]` of
`A(û^σ + v)e^{−f̃(û^σ+v)/t}(1 + ∫_{[0, σ₁ − f̃(û^σ+v)]}e^{−s/t}E(û^σ + v, s) ds)`
(`n76_mGl`): `H(t, ·)` has a primitive on `|𝗌| < 1` (Cauchy), the path `𝗌 = σ(û^σ + v)` turns
`H(t, 𝗌) d𝗌` into that integrand (as `u(σ(w)) = w` and `σ²/2 = f̃`), and on the two segments from
`σ(û^σ ± δ)` to `±𝗌₁` one has `Re 𝗌² ≥ m > 0`.
-/

@[expose] public section

open Complex Real Set Filter Topology MeasureTheory Metric
open scoped Interval

noncomputable section

namespace MockTheta.N76

open MockTheta.V210

/-- `√β`, `β = 1 − 1/(2φ) = f̃″(û^σ)`. -/
def n76_mcr : ℝ := √(1 - 1 / (2 * goldenRatio))

lemma n76_m_kk_c_eq : n76_kk_c = (n76_mcr : ℂ) := rfl

lemma n76_m_cr_pos : 0 < n76_mcr := Real.sqrt_pos.2 (by linarith [n76_kk_c2_ge])

lemma n76_m_cr_sq : n76_mcr ^ 2 = 1 - 1 / (2 * goldenRatio) :=
  Real.sq_sqrt (by linarith [n76_kk_c2_ge])

lemma n76_m_cr_le : n76_mcr ≤ 1 := by
  rw [n76_mcr, Real.sqrt_le_one]
  have : 0 < 1 / (2 * goldenRatio) := by have := goldenRatio_pos; positivity
  linarith

lemma n76_m_hyp : n76_HypSad n76_kk_U 2 n76_fR :=
  n76_hypSad_of_Gt n76_kk_U_diff fun _ h ↦ n76_kk_U_Gt h

lemma n76_m_fR : (5 / 4 : ℝ) ≤ n76_fR := by norm_num [n76_fR]

lemma n76_m_s1_le : s1 ≤ 1 := by rw [s1, Real.sqrt_le_one]; norm_num [sig1]

lemma n76_m_s1_sq : s1 ^ 2 = 1 / 2 := by rw [s1_sq]; norm_num [sig1]

/-! ### The choice of `δ` -/

/-- A `δ ∈ (0, 4/9]` such that for `|v| ≤ δ`: `û^σ + v ∈ E` and
`|σ(û^σ + v) − √β·v| ≤ √β|v|/8`. -/
lemma n76_m_delta : ∃ δ : ℝ, 0 < δ ∧ δ ≤ 4 / 9 ∧ ∀ v : ℝ, |v| ≤ δ →
    n76_kk_u + v ∈ n76_kk_E ∧
      ‖n76_kk_sg (n76_kk_u + v) - n76_mcr * v‖ ≤ n76_mcr / 8 * |v| := by
  have hd := hasDerivAt_iff_isLittleO_nhds_zero.1 n76_kk_sg_d0
  have hε : 0 < n76_mcr / 8 := by linarith [n76_m_cr_pos]
  obtain ⟨δ₁, hδ₁, h1⟩ := Metric.eventually_nhds_iff.1 (hd.def hε)
  obtain ⟨δ₂, hδ₂, h2⟩ := Metric.isOpen_iff.1 n76_kk_isOpen_E _ n76_kk_u_E
  refine ⟨min (4 / 9) (min (δ₁ / 2) (δ₂ / 2)), by positivity, min_le_left _ _, fun v hv ↦ ?_⟩
  have hv1 : |v| < δ₁ := lt_of_le_of_lt (hv.trans ((min_le_right _ _).trans (min_le_left _ _)))
    (by linarith)
  have hv2 : |v| < δ₂ := lt_of_le_of_lt (hv.trans ((min_le_right _ _).trans (min_le_right _ _)))
    (by linarith)
  refine ⟨h2 ?_, ?_⟩
  · rw [mem_ball, dist_eq_norm, add_sub_cancel_left, Complex.norm_real, Real.norm_eq_abs]
    exact hv2
  · have h := h1 (y := (v : ℂ)) (by
      rw [dist_zero_right, Complex.norm_real, Real.norm_eq_abs]; exact hv1)
    rw [n76_kk_sg_u, sub_zero, smul_eq_mul, n76_m_kk_c_eq, Complex.norm_real,
      Real.norm_eq_abs] at h
    rw [mul_comm]; exact h

/-- `Re 𝗌² ≥ (3/4)β v²` and the size bounds at `𝗌 = σ(û^σ + v)`. -/
lemma n76_m_sg_facts {v : ℝ} {p : ℂ} (hp : ‖p - n76_mcr * v‖ ≤ n76_mcr / 8 * |v|)
    (hv : |v| ≤ 4 / 9) :
    3 / 4 * n76_mcr ^ 2 * v ^ 2 ≤ (p ^ 2).re ∧ ‖p‖ ≤ 1 / 2 ∧
      7 / 8 * n76_mcr * |v| ≤ p.re * (if 0 ≤ v then 1 else -1) ∧
      |p.im| ≤ n76_mcr / 8 * |v| := by
  have hc := n76_m_cr_pos
  have hc1 := n76_m_cr_le
  set e := p - n76_mcr * v
  have hre : |e.re| ≤ n76_mcr / 8 * |v| := (abs_re_le_norm e).trans hp
  have him : |e.im| ≤ n76_mcr / 8 * |v| := (abs_im_le_norm e).trans hp
  have hpre : p.re = n76_mcr * v + e.re := by simp [e]
  have hpim : p.im = e.im := by simp [e]
  have hv0 : 0 ≤ |v| := abs_nonneg v
  refine ⟨?_, ?_, ?_, by rw [hpim]; exact him⟩
  · have hsq : (p ^ 2).re = p.re ^ 2 - p.im ^ 2 := by rw [sq, mul_re]; ring
    rw [hsq, hpre, hpim]
    have h1 : e.im ^ 2 ≤ (n76_mcr / 8 * |v|) ^ 2 := by
      rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) him 2
    have h2 : n76_mcr * |v| - n76_mcr / 8 * |v| ≤ |n76_mcr * v + e.re| := by
      have := abs_sub_abs_le_abs_sub (n76_mcr * v) (-e.re)
      rw [abs_mul, abs_of_pos hc, abs_neg, sub_neg_eq_add] at this
      linarith
    have h3 : (n76_mcr * |v| - n76_mcr / 8 * |v|) ^ 2 ≤ (n76_mcr * v + e.re) ^ 2 := by
      rw [← sq_abs (n76_mcr * v + e.re)]
      exact pow_le_pow_left₀ (by nlinarith) h2 2
    have hv2 : v ^ 2 = |v| ^ 2 := (sq_abs v).symm
    nlinarith
  · have h1 : ‖p‖ ≤ ‖(n76_mcr * v : ℂ)‖ + ‖e‖ := by
      have := norm_add_le (n76_mcr * v : ℂ) e
      simpa [e] using this
    rw [show ((n76_mcr : ℂ) * v) = ((n76_mcr * v : ℝ) : ℂ) by push_cast; ring,
      Complex.norm_real, Real.norm_eq_abs, abs_mul, abs_of_pos hc] at h1
    nlinarith
  · split_ifs with h0
    · rw [hpre, mul_one, abs_of_nonneg h0]; have := neg_abs_le e.re
      rw [abs_of_nonneg h0] at hre; nlinarith
    · push Not at h0
      rw [hpre, abs_of_neg h0]; have := le_abs_self e.re
      rw [abs_of_neg h0] at hre; nlinarith

/-! ### The segments from `σ(û^σ ± δ)` to `±𝗌₁` -/

lemma n76_m_seg_re {q : ℂ} (hq : 0 < q.re) (hqi : 7 * |q.im| ≤ q.re) {l : ℝ}
    (hl : l ∈ Icc (0 : ℝ) 1) :
    48 / 49 * min q.re s1 ^ 2 ≤ ((q + l * (s1 - q)) ^ 2).re := by
  set p := q + l * (s1 - q)
  have hre : p.re = (1 - l) * q.re + l * s1 := by simp [p]; ring
  have him : p.im = (1 - l) * q.im := by simp [p]; ring
  have hm : min q.re s1 ≤ p.re := by
    rw [hre]
    have h1 := min_le_left q.re s1
    have h2 := min_le_right q.re s1
    nlinarith [hl.1, hl.2]
  have hm0 : 0 ≤ min q.re s1 := le_min hq.le s1_pos.le
  have hi : 7 * |p.im| ≤ p.re := by
    rw [him, abs_mul, abs_of_nonneg (by linarith [hl.2]), hre]
    nlinarith [hl.1, hl.2, s1_pos, abs_nonneg q.im]
  have hsq : (p ^ 2).re = p.re ^ 2 - p.im ^ 2 := by rw [sq, mul_re]; ring
  rw [hsq]
  have h1 : 49 * p.im ^ 2 ≤ p.re ^ 2 := by
    rw [← sq_abs p.im]; nlinarith [abs_nonneg p.im]
  nlinarith

lemma n76_m_seg_norm {q : ℂ} (hq : ‖q‖ ≤ s1) {l : ℝ} (hl : l ∈ Icc (0 : ℝ) 1) :
    ‖q + l * (s1 - q)‖ ≤ s1 := by
  have e : q + l * (s1 - q) = ((1 - l : ℝ) : ℂ) * q + ((l : ℝ) : ℂ) * (s1 : ℂ) := by
    push_cast; ring
  rw [e]
  refine (norm_add_le _ _).trans ?_
  rw [norm_mul, norm_mul, Complex.norm_real, Complex.norm_real, Complex.norm_real,
    Real.norm_of_nonneg (by linarith [hl.2]), Real.norm_of_nonneg hl.1,
    Real.norm_of_nonneg s1_pos.le]
  nlinarith [hl.1, hl.2]

/-! ### The bound on `H` for `|𝗌| ≤ 𝗌₁` -/

lemma n76_m_H_bound : ∃ M : ℝ, 0 ≤ M ∧ ∀ t : ℝ, 0 < t → ∀ p : ℂ, ‖p‖ ≤ s1 →
    ‖n76_mH n76_kk_U t p‖ ≤ M * Real.exp (-((p ^ 2).re / (2 * t))) := by
  have h := n76_m_hyp
  have hR := n76_m_fR
  have hs1 := n76_m_s1_le
  obtain ⟨A, hA⟩ := (isCompact_closedBall (0 : ℂ) 1).exists_bound_of_continuousOn
    (n76_m_cont_aS h hR)
  set K := closedBall (0 : ℂ) s1 ×ˢ closedBall (0 : ℂ) (1 / 2)
  have hKc : ContinuousOn (fun q : ℂ × ℂ ↦ Econv (n76_kk_U q.1, q.2)) K := by
    intro q hq
    have hq1 : ‖q.1‖ ≤ s1 := mem_closedBall_zero_iff.1 hq.1
    have hq2 : ‖q.2‖ ≤ 1 / 2 := mem_closedBall_zero_iff.1 hq.2
    have hq12 : ‖q.1‖ ^ 2 ≤ 1 / 2 := by
      have := pow_le_pow_left₀ (norm_nonneg _) hq1 2; rw [n76_m_s1_sq] at this; exact this
    have hb := n76_m_ball_Rs h hR (hq1.trans hs1)
    have hO : ((n76_kk_U q.1, q.2) : ℂ × ℂ) ∈ Omega :=
      n76_hs_omega h (by norm_num [n76_fR]; linarith) (by norm_num [n76_fR]; linarith)
    refine ContinuousAt.continuousWithinAt ?_
    exact ContinuousAt.comp (g := Econv) (f := fun q : ℂ × ℂ ↦ ((n76_kk_U q.1, q.2) : ℂ × ℂ))
      (continuousAt_Econv hO) ((ContinuousAt.comp (g := n76_kk_U) (f := Prod.fst)
        (h.diff.differentiableAt (isOpen_ball.mem_nhds hb)).continuousAt
        continuous_fst.continuousAt).prodMk continuous_snd.continuousAt)
  obtain ⟨B, hB⟩ := ((isCompact_closedBall _ _).prod
    (isCompact_closedBall _ _)).exists_bound_of_continuousOn hKc
  have hA0 : 0 ≤ A := (norm_nonneg _).trans (hA 0 (by simp))
  have hB0 : 0 ≤ B := (norm_nonneg _).trans (hB (0, 0) ⟨by simp [s1_pos.le], by simp⟩)
  refine ⟨A * (1 + B / 2), by positivity, fun t ht p hp ↦ ?_⟩
  have hp2 : ‖p‖ ^ 2 ≤ 1 / 2 := by
    have := pow_le_pow_left₀ (norm_nonneg _) hp 2; rw [n76_m_s1_sq] at this; exact this
  set c : ℂ := sig1 - p ^ 2 / 2
  have hcn : ‖c‖ ≤ 1 / 2 := n76_m_norm_c_le.trans (by linarith)
  have hcre : 0 ≤ c.re := by
    have h1 : (p ^ 2).re ≤ ‖p‖ ^ 2 := by rw [← norm_pow]; exact re_le_norm _
    have : c.re = 1 / 4 - (p ^ 2).re / 2 := by simp [c, sig1]
    rw [this]; linarith
  have hseg : ‖n76_mSeg (fun z ↦ Econv (n76_kk_U p, z)) t c‖ ≤ 1 / 2 * B := by
    rw [n76_mSeg, norm_mul]
    have hpt : ∀ x ∈ Ι (0 : ℝ) 1, ‖cexp (-(c * x) / t) * Econv (n76_kk_U p, c * x)‖ ≤ B := by
      intro x hx
      have hx' := uIoc_subset_uIcc hx
      rw [uIcc_of_le zero_le_one] at hx'
      rw [norm_mul, Complex.norm_exp]
      have hre : (-(c * (x : ℂ)) / t).re = -(c.re * x / t) := by
        rw [show -(c * (x : ℂ)) / t = c * ((-(x / t) : ℝ) : ℂ) by push_cast; ring, re_mul_ofReal]
        ring
      rw [hre]
      have h1 : Real.exp (-(c.re * x / t)) ≤ 1 := Real.exp_le_one_iff.2 (by
        have : 0 ≤ c.re * x / t := by have := hx'.1; positivity
        linarith)
      have hcx : ‖c * (x : ℂ)‖ ≤ 1 / 2 := by
        rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hx'.1]
        nlinarith [hx'.2, norm_nonneg c]
      have h2 := hB (p, c * x) ⟨mem_closedBall_zero_iff.2 hp, mem_closedBall_zero_iff.2 hcx⟩
      calc Real.exp (-(c.re * x / t)) * ‖Econv (n76_kk_U p, c * x)‖ ≤ 1 * B := by gcongr
        _ = B := one_mul B
    have h := intervalIntegral.norm_integral_le_of_norm_le_const hpt
    simp only [sub_zero, abs_one, mul_one] at h
    exact mul_le_mul hcn h (norm_nonneg _) (by norm_num)
  have hap : ‖aS n76_kk_U p‖ ≤ A := hA p (mem_closedBall_zero_iff.2 (hp.trans hs1))
  rw [n76_mH, norm_mul, norm_mul, Complex.norm_exp]
  have hre : (-p ^ 2 / (2 * (t : ℂ))).re = -((p ^ 2).re / (2 * t)) := by
    rw [show -p ^ 2 / (2 * (t : ℂ)) = -(p ^ 2) * ((1 / (2 * t) : ℝ) : ℂ) by push_cast; ring,
      re_mul_ofReal, neg_re]; ring
  rw [hre]
  have h1 : ‖1 + n76_mSeg (fun z ↦ Econv (n76_kk_U p, z)) t c‖ ≤ 1 + B / 2 := by
    refine (norm_add_le _ _).trans ?_; rw [norm_one]; linarith
  calc Real.exp (-((p ^ 2).re / (2 * t))) * (‖aS n76_kk_U p‖ *
        ‖1 + n76_mSeg (fun z ↦ Econv (n76_kk_U p, z)) t c‖)
      ≤ Real.exp (-((p ^ 2).re / (2 * t))) * (A * (1 + B / 2)) := by gcongr
    _ = A * (1 + B / 2) * Real.exp (-((p ^ 2).re / (2 * t))) := by ring

/-- The primitive of `H(t, ·)` on `|𝗌| < 1`. -/
lemma n76_m_prim (t : ℝ) : ∃ P : ℂ → ℂ, ∀ z ∈ ball (0 : ℂ) 1,
    HasDerivAt P (n76_mH n76_kk_U t z) z :=
  QSeries.Analytic.exists_primitive_of_convex isOpen_ball (convex_ball 0 1)
    (n76_m_H_diff n76_m_hyp n76_m_fR t)

lemma n76_m_ball1 {p : ℂ} (hp : ‖p‖ ≤ s1) : p ∈ ball (0 : ℂ) 1 := by
  rw [mem_ball_zero_iff]
  have : s1 < 1 := by rw [s1, Real.sqrt_lt' one_pos]; norm_num [sig1]
  linarith

/-- The connecting segment from `e·q` to `e·𝗌₁`, `e = ±1`. -/
lemma n76_m_conn {M : ℝ} (hM : 0 ≤ M) (hH : ∀ t : ℝ, 0 < t → ∀ p : ℂ, ‖p‖ ≤ s1 →
      ‖n76_mH n76_kk_U t p‖ ≤ M * Real.exp (-((p ^ 2).re / (2 * t))))
    {q : ℂ} (hq : 0 < q.re) (hqi : 7 * |q.im| ≤ q.re) (hqn : ‖q‖ ≤ s1) {e : ℂ}
    (he : e = 1 ∨ e = -1) {t : ℝ} (ht : 0 < t) {P : ℂ → ℂ}
    (hP : ∀ z ∈ ball (0 : ℂ) 1, HasDerivAt P (n76_mH n76_kk_U t z) z) :
    ‖P (e * s1) - P (e * q)‖ ≤
      M * 2 * Real.exp (-(48 / 49 * min q.re s1 ^ 2 / (2 * t))) := by
  have he1 : ‖e‖ = 1 := by rcases he with rfl | rfl <;> simp
  have he2 : e ^ 2 = 1 := by rcases he with rfl | rfl <;> norm_num
  set z : ℝ → ℂ := fun l ↦ e * (q + l * (s1 - q))
  have hz : ∀ l ∈ Icc (0 : ℝ) 1, HasDerivAt z (e * (s1 - q)) l := fun l _ ↦ by
    have := (((hasDerivAt_id (l : ℂ)).mul_const ((s1 : ℂ) - q)).const_add q).const_mul e
    simpa using this.comp_ofReal
  have hzn : ∀ l ∈ Icc (0 : ℝ) 1, ‖z l‖ ≤ s1 := fun l hl ↦ by
    simp only [z]; rw [norm_mul, he1, one_mul]; exact n76_m_seg_norm hqn hl
  have hqs : ‖(s1 : ℂ) - q‖ ≤ 2 := by
    refine (norm_sub_le _ _).trans ?_
    rw [Complex.norm_real, Real.norm_of_nonneg s1_pos.le]; linarith [n76_m_s1_le]
  have hB : ∀ l ∈ Icc (0 : ℝ) 1, ‖n76_mH n76_kk_U t (z l) * (e * (s1 - q))‖ ≤
      M * 2 * Real.exp (-(48 / 49 * min q.re s1 ^ 2 / (2 * t))) := fun l hl ↦ by
    rw [norm_mul, norm_mul, he1, one_mul]
    have h1 := hH t ht (z l) (hzn l hl)
    have hzz : (z l ^ 2).re = ((q + l * (s1 - q)) ^ 2).re := by
      simp only [z]; rw [mul_pow, he2, one_mul]
    rw [hzz] at h1
    have h2 : Real.exp (-(((q + l * (s1 - q)) ^ 2).re / (2 * t))) ≤
        Real.exp (-(48 / 49 * min q.re s1 ^ 2 / (2 * t))) := Real.exp_le_exp.2 (by
      rw [neg_le_neg_iff]
      exact div_le_div_of_nonneg_right (n76_m_seg_re hq hqi hl) (by positivity))
    calc ‖n76_mH n76_kk_U t (z l)‖ * ‖(s1 : ℂ) - q‖
        ≤ (M * Real.exp (-(48 / 49 * min q.re s1 ^ 2 / (2 * t)))) * 2 := by
          gcongr; exact h1.trans (by gcongr)
      _ = _ := by ring
  have h := QSeries.Analytic.norm_prim_sub_le_of_path hP zero_le_one hz
    (fun l hl ↦ n76_m_ball1 (hzn l hl)) hB
  simp only [z, ofReal_one, one_mul, ofReal_zero, zero_mul, add_zero, sub_zero, mul_one] at h
  convert h using 3
  ring_nf

/-! ### The path `𝗌 = σ(û^σ + v)` -/

/-- `A(w)e^{−f̃(w)/t}(1 + ∫_{[0, σ₁ − f̃(w)]}e^{−s/t}E(w, s) ds)` at `w = û^σ + v`. -/
def n76_mGl (t : ℝ) (v : ℂ) : ℂ :=
  cexp (-n76_kk_F (n76_kk_u + v) / t) * (Aamp (n76_kk_u + v) *
    (1 + n76_mSeg (fun z ↦ Econv (n76_kk_u + v, z)) t (sig1 - n76_kk_F (n76_kk_u + v))))

lemma n76_m_deriv_inv {w : ℂ} (hw : w ∈ n76_kk_E) :
    deriv n76_kk_U (n76_kk_sg w) * deriv n76_kk_sg w = 1 := by
  have hb : n76_kk_sg w ∈ ball (0 : ℂ) 2 := n76_kk_sg_maps hw
  have hU : HasDerivAt n76_kk_U (deriv n76_kk_U (n76_kk_sg w)) (n76_kk_sg w) :=
    (n76_kk_U_diff.differentiableAt (isOpen_ball.mem_nhds hb)).hasDerivAt
  have hs : HasDerivAt n76_kk_sg (deriv n76_kk_sg w) w :=
    (n76_kk_sg_diff.differentiableAt (n76_kk_isOpen_Gt.mem_nhds hw.1)).hasDerivAt
  have h1 := hU.comp w hs
  have h2 : HasDerivAt (n76_kk_U ∘ n76_kk_sg) 1 w := by
    refine (hasDerivAt_id w).congr_of_eventuallyEq ?_
    filter_upwards [n76_kk_isOpen_E.mem_nhds hw] with x hx using n76_kk_U_sg hx
  exact h1.unique h2

lemma n76_m_path_eq {w : ℂ} (hw : w ∈ n76_kk_E) (t : ℝ) :
    n76_mH n76_kk_U t (n76_kk_sg w) * deriv n76_kk_sg w =
      cexp (-n76_kk_F w / t) * (Aamp w *
        (1 + n76_mSeg (fun z ↦ Econv (w, z)) t (sig1 - n76_kk_F w))) := by
  have hU := n76_kk_U_sg hw
  have hsq := n76_kk_sg_sq w
  have hd := n76_m_deriv_inv hw
  have e1 : -n76_kk_sg w ^ 2 / (2 * (t : ℂ)) = -n76_kk_F w / t := by
    rw [hsq]; ring
  have e2 : (sig1 : ℂ) - n76_kk_sg w ^ 2 / 2 = sig1 - n76_kk_F w := by rw [hsq]; ring
  rw [n76_mH, aS, hU, e1, e2]
  linear_combination (cexp (-n76_kk_F w / t) * Aamp w *
    (1 + n76_mSeg (fun z ↦ Econv (w, z)) t (sig1 - n76_kk_F w))) * hd

/-- **The contour step**: with `δ` as in `n76_m_delta`,
`|∫₀^{σ₁}e^{−σ/t}σ^{−1/2}𝔟^σ(σ) dσ − ∫_{−δ}^{δ} n76_mGl t v dv| ≤ M e^{−m/t}`. -/
theorem n76_m_contour {δ : ℝ} (hδ : 0 < δ) (hδ4 : δ ≤ 4 / 9)
    (hv : ∀ v : ℝ, |v| ≤ δ → n76_kk_u + v ∈ n76_kk_E ∧
      ‖n76_kk_sg (n76_kk_u + v) - n76_mcr * v‖ ≤ n76_mcr / 8 * |v|) :
    ∃ m M : ℝ, 0 < m ∧ ∀ t : ℝ, 0 < t →
      ‖mainI n76_kk_U t - ∫ v in (-δ)..δ, n76_mGl t v‖ ≤ M * Real.exp (-(m / t)) := by
  obtain ⟨M, hM0, hM⟩ := n76_m_H_bound
  have hc := n76_m_cr_pos
  have hs12 : (1 / 2 : ℝ) ≤ s1 := by
    rw [s1, Real.le_sqrt (by norm_num) (by norm_num [sig1])]; norm_num [sig1]
  set μ := min (7 / 8 * n76_mcr * δ) s1
  have hμ : 0 < μ := lt_min (by positivity) s1_pos
  refine ⟨24 / 49 * μ ^ 2, M * 2 + M * 2, by positivity, fun t ht ↦ ?_⟩
  obtain ⟨P, hP⟩ := n76_m_prim t
  -- the endpoints
  have hδa : |δ| ≤ δ := (abs_of_pos hδ).le
  have hδb : |-δ| ≤ δ := by rw [abs_neg, abs_of_pos hδ]
  obtain ⟨hE1, hp1⟩ := hv δ hδa
  obtain ⟨hE2, hp2⟩ := hv (-δ) hδb
  obtain ⟨-, hn1, hr1, hi1⟩ := n76_m_sg_facts hp1 (hδa.trans hδ4)
  obtain ⟨-, hn2, hr2, hi2⟩ := n76_m_sg_facts hp2 (hδb.trans hδ4)
  rw [if_pos hδ.le, mul_one, abs_of_pos hδ] at hr1
  rw [if_neg (by linarith), abs_neg, abs_of_pos hδ] at hr2
  rw [abs_neg] at hi2
  rw [abs_of_pos hδ] at hi1 hi2
  set q := n76_kk_sg (n76_kk_u + δ)
  set q' := -n76_kk_sg (n76_kk_u + ((-δ : ℝ) : ℂ))
  have hq' : n76_kk_sg (n76_kk_u + ((-δ : ℝ) : ℂ)) = -1 * q' := by simp [q']
  have hqr : 7 / 8 * n76_mcr * δ ≤ q.re := hr1
  have hq'r : 7 / 8 * n76_mcr * δ ≤ q'.re := by
    have : q'.re = -(n76_kk_sg (n76_kk_u + ((-δ : ℝ) : ℂ))).re := neg_re _
    rw [this]; linarith
  have hqi : |q.im| ≤ n76_mcr / 8 * δ := hi1
  have hq'i : |q'.im| ≤ n76_mcr / 8 * δ := by simp only [q', neg_im, abs_neg]; exact hi2
  have hqn : ‖q‖ ≤ s1 := hn1.trans hs12
  have hq'n : ‖q'‖ ≤ s1 := by simp only [q', norm_neg]; exact hn2.trans hs12
  have hpos : 0 < 7 / 8 * n76_mcr * δ := by positivity
  have c1 := n76_m_conn hM0 hM (by linarith) (by linarith) hqn (Or.inl rfl) ht hP
  have c2 := n76_m_conn hM0 hM (by linarith) (by linarith) hq'n (Or.inr rfl) ht hP
  have hmono : ∀ x : ℝ, 7 / 8 * n76_mcr * δ ≤ x →
      Real.exp (-(48 / 49 * min x s1 ^ 2 / (2 * t))) ≤ Real.exp (-(24 / 49 * μ ^ 2 / t)) := by
    intro x hx
    refine Real.exp_le_exp.2 ?_
    have h1 : μ ≤ min x s1 := min_le_min_right _ hx
    have h2 : μ ^ 2 ≤ min x s1 ^ 2 := pow_le_pow_left₀ hμ.le h1 2
    rw [neg_le_neg_iff, show 24 / 49 * μ ^ 2 / t = 48 / 49 * μ ^ 2 / (2 * t) by ring]
    gcongr
  -- the two integrals through the primitive
  have hreal : mainI n76_kk_U t = P s1 - P (-s1) := by
    rw [n76_m_mainI_eq n76_m_hyp n76_m_fR t]
    have h := QSeries.Analytic.integral_eq_prim_sub (f := n76_mH n76_kk_U t) hP
      (z := fun s : ℝ ↦ (s : ℂ)) (z' := fun _ ↦ 1) (a := -s1) (b := s1)
      (fun s _ ↦ (hasDerivAt_id (s : ℂ)).comp_ofReal)
      (fun s hs ↦ n76_m_ball1 (by
        rw [uIcc_of_le (by linarith [s1_pos])] at hs
        rw [Complex.norm_real, Real.norm_eq_abs]; exact abs_le.2 hs))
      (by
        refine ContinuousOn.mul ?_ continuousOn_const
        refine (n76_m_H_diff n76_m_hyp n76_m_fR t).continuousOn.comp (by fun_prop) fun s hs ↦ ?_
        rw [uIcc_of_le (by linarith [s1_pos])] at hs
        exact n76_m_ball1 (by rw [Complex.norm_real, Real.norm_eq_abs]; exact abs_le.2 hs))
    simp only [mul_one] at h
    rw [h]; push_cast; ring_nf
  have hpath : ∫ v in (-δ)..δ, n76_mGl t v =
      P (n76_kk_sg (n76_kk_u + δ)) - P (n76_kk_sg (n76_kk_u + ((-δ : ℝ) : ℂ))) := by
    have hmem : ∀ v ∈ [[-δ, δ]], |v| ≤ δ := fun v hw ↦ by
      rw [uIcc_of_le (by linarith)] at hw; exact abs_le.2 hw
    have hsgb : ∀ v ∈ [[-δ, δ]], n76_kk_sg (n76_kk_u + v) ∈ ball (0 : ℂ) 1 := fun v hw ↦ by
      obtain ⟨-, hp⟩ := hv v (hmem v hw)
      exact n76_m_ball1 ((n76_m_sg_facts hp ((hmem v hw).trans hδ4)).2.1.trans hs12)
    have hG : ∀ v ∈ [[-δ, δ]], n76_kk_u + v ∈ n76_Gt := fun v hw ↦ (hv v (hmem v hw)).1.1
    have hder : ∀ v ∈ [[-δ, δ]], HasDerivAt (fun v : ℝ ↦ n76_kk_sg (n76_kk_u + v))
        (deriv n76_kk_sg (n76_kk_u + v)) v := fun v hv ↦ by
      have h1 := (n76_kk_sg_diff.differentiableAt
        (n76_kk_isOpen_Gt.mem_nhds (hG v hv))).hasDerivAt
      have h2 := h1.comp (v : ℂ) ((hasDerivAt_id (v : ℂ)).const_add n76_kk_u)
      rw [mul_one] at h2
      exact h2.comp_ofReal
    have hcont : ContinuousOn (fun v : ℝ ↦ n76_mH n76_kk_U t (n76_kk_sg (n76_kk_u + v)) *
        deriv n76_kk_sg (n76_kk_u + v)) [[-δ, δ]] := by
      intro v hv
      refine ContinuousAt.continuousWithinAt ?_
      have hsd := n76_kk_sg_diff.deriv n76_kk_isOpen_Gt
      have a1 : ContinuousAt (fun v : ℝ ↦ n76_kk_sg (n76_kk_u + v)) v :=
        (hder v hv).continuousAt
      have a2 : ContinuousAt (n76_mH n76_kk_U t) (n76_kk_sg (n76_kk_u + v)) :=
        ((n76_m_H_diff n76_m_hyp n76_m_fR t).differentiableAt
          (isOpen_ball.mem_nhds (hsgb v hv))).continuousAt
      have a3 : ContinuousAt (deriv n76_kk_sg) (n76_kk_u + v) :=
        ((hsd _ (hG v hv)).differentiableAt
          (n76_kk_isOpen_Gt.mem_nhds (hG v hv))).continuousAt
      exact (ContinuousAt.comp (g := n76_mH n76_kk_U t)
        (f := fun v : ℝ ↦ n76_kk_sg (n76_kk_u + v)) a2 a1).mul
        (ContinuousAt.comp (g := deriv n76_kk_sg) (f := fun v : ℝ ↦ n76_kk_u + v) a3
          (by fun_prop))
    have h := QSeries.Analytic.integral_eq_prim_sub (f := n76_mH n76_kk_U t) hP hder
      (fun v hv ↦ hsgb v hv) hcont
    rw [← h]
    refine intervalIntegral.integral_congr fun v hw ↦ ?_
    rw [n76_m_path_eq (hv v (hmem v hw)).1 t, n76_mGl]
  rw [hreal, hpath, hq']
  have e : P s1 - P (-s1) - (P q - P (-1 * q')) =
      (P (1 * s1) - P (1 * q)) - (P (-1 * s1) - P (-1 * q')) := by
    simp only [one_mul, neg_one_mul]; ring
  rw [e]
  refine (norm_sub_le _ _).trans ?_
  have b1 := c1.trans (mul_le_mul_of_nonneg_left (hmono _ hqr) (by positivity))
  have b2 := c2.trans (mul_le_mul_of_nonneg_left (hmono _ hq'r) (by positivity))
  rw [show -(24 / 49 * μ ^ 2 / t) = -(24 / 49 * μ ^ 2 / t) from rfl] at b1
  calc _ ≤ M * 2 * Real.exp (-(24 / 49 * μ ^ 2 / t)) +
        M * 2 * Real.exp (-(24 / 49 * μ ^ 2 / t)) := add_le_add b1 b2
    _ = _ := by ring

end MockTheta.N76
