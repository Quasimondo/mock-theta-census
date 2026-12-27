module

public import MockTheta.N77Q10Rot
public import MockTheta.N77M9T307
import Mathlib.Tactic

/-!
# Straight blocks with `|α|, |γ| ≤ 88°`, `|ε| ≤ 170°` (for v280 Lemma P387, Theorem 316)

Copies of `MockTheta.N77M9PatchG`, `MockTheta.N77M9Holo` and `MockTheta.N77M9Glue` for blocks in
half degrees: a block `(g, lo, hi)` is the contour `Γ_γ`, `γ = g/2 °`, for
`α = arg x − γ ∈ [lo/2 °, hi/2 °]`; it is good (`n77_q10_blkOK`) if
`−176 ≤ lo ≤ hi < g ≤ 176`, `g ≥ −176` and `|α + γ| ≤ 170°` on the block.

* `n77_q10_patch_bound`: the integrand bound on a good block from the descent inequalities;
* `n77_q10_blk_holo`: the block integral is holomorphic in `x` on the open block;
* `n77_q10_Fp`: the patch function `F(a; x) = e^{t/8}∫_{Γ_γ} H_a` (any block of the list
  containing `x`), with `n77_q10_Fp_eq` (independence of the block), `n77_q10_Fp_holo`,
  `n77_q10_Fp_real` (`F = iPe^{−πia}J(a/b)` at small real `x > 0`).
-/

@[expose] public section

open Complex Set Filter Topology Metric MeasureTheory QSeries.Analytic
open scoped Real

noncomputable section

namespace MockTheta.N77

open MockTheta.Z9 MockTheta.N29 MockTheta.N33 MockTheta.N34 MockTheta.N39 MockTheta.N49
  MockTheta.N54 MockTheta.N62 MockTheta.N63

/-- `α_max = γ_max = 88°`. -/
abbrev n77_q10_A : ℝ := n77_q10_hd 176

/-- `ε_max = 170°`. -/
abbrev n77_q10_E : ℝ := n77_q10_hd 340

lemma n77_q10_hd_pos {k : ℤ} (h : 0 < k) : 0 < n77_q10_hd k := by
  have := n77_q10_hd_lt h; rwa [n77_q10_hd_zero] at this

lemma n77_q10_A_lt : n77_q10_A < π / 2 := by
  have := n77_q10_hd_lt (show (176 : ℤ) < 180 by norm_num); rwa [n77_q10_hd_180] at this

lemma n77_q10_E_lt : n77_q10_E < π := by
  have := n77_q10_hd_lt (show (340 : ℤ) < 360 by norm_num); rwa [n77_q10_hd_360] at this

lemma n77_q10_par : n77_q10_Par n77_q10_A n77_q10_A n77_q10_E :=
  ⟨n77_q10_hd_pos (by norm_num), n77_q10_A_lt, n77_q10_hd_pos (by norm_num), n77_q10_A_lt,
    n77_q10_hd_pos (by norm_num), n77_q10_E_lt⟩

/-- The Lemma P377 (2) bound with the constants `88°, 88°, 170°`. -/
abbrev n77_q10_Phi (C0 x0 : ℝ) : Prop := n77_q10_PhiProp n77_q10_A n77_q10_A n77_q10_E C0 x0

lemma n77_q10_Phi_ex : ∃ C0 x0 : ℝ, 0 < C0 ∧ 0 < x0 ∧ n77_q10_Phi C0 x0 :=
  n77_q10_PhiProp_ex n77_q10_par

/-- A good block `(g, lo, hi)` (half degrees). -/
def n77_q10_blkOK (b : ℤ × ℤ × ℤ) : Prop :=
  -176 ≤ b.2.1 ∧ b.2.1 ≤ b.2.2 ∧ b.2.2 < b.1 ∧ b.1 ≤ 176 ∧ -176 ≤ b.1 ∧
    -340 ≤ b.2.1 + b.1 ∧ b.2.2 + b.1 ≤ 340

instance (b : ℤ × ℤ × ℤ) : Decidable (n77_q10_blkOK b) := by
  unfold n77_q10_blkOK; infer_instance

/-- The contour data of a good block. -/
lemma n77_q10_blk_geom {g lo hi : ℤ} (hb : n77_q10_blkOK (g, lo, hi)) {x : ℂ}
    (h1 : n77_q10_hd lo ≤ arg x - n77_q10_hd g) (h2 : arg x - n77_q10_hd g ≤ n77_q10_hd hi) :
    n49_adm (arg x / 2) (n77_q10_hd g - arg x / 2) ∧ |arg x| ≤ n77_q10_E ∧
      |arg x / 2 - (n77_q10_hd g - arg x / 2)| ≤ n77_q10_A ∧
      |arg x / 2 + (n77_q10_hd g - arg x / 2)| ≤ n77_q10_A ∧
      0 < Real.cos (arg x / 2 + (n77_q10_hd g - arg x / 2)) := by
  obtain ⟨b1, b2, b3, b4, b5, b6, b7⟩ := hb
  simp only at b1 b2 b3 b4 b5 b6 b7
  have hpi := Real.pi_pos
  have l1 := n77_q10_hd_le b1; have l3 := n77_q10_hd_lt b3; have l4 := n77_q10_hd_le b4
  have l5 := n77_q10_hd_le b5; have l6 := n77_q10_hd_le b6; have l7 := n77_q10_hd_le b7
  have l2 := n77_q10_hd_le (show hi ≤ 176 by omega)
  rw [n77_q10_hd_neg] at l1 l5 l6
  rw [n77_q10_hd_add] at l6 l7
  have h84 := n77_q10_A_lt
  have e1 : arg x / 2 - (n77_q10_hd g - arg x / 2) = arg x - n77_q10_hd g := by ring
  have e2 : arg x / 2 + (n77_q10_hd g - arg x / 2) = n77_q10_hd g := by ring
  rw [e1, e2]
  refine ⟨⟨by linarith, ?_⟩, abs_le.2 ⟨by linarith, by linarith⟩,
    abs_le.2 ⟨by linarith, by linarith⟩, abs_le.2 ⟨by linarith, by linarith⟩,
    Real.cos_pos_of_mem_Ioo ⟨by linarith, by linarith⟩⟩
  rcases abs_cases (arg x / 2) with ⟨h, -⟩ | ⟨h, -⟩ <;> rw [h] <;> linarith

/-- **The integrand bound on a good block** from the descent inequalities. -/
theorem n77_q10_patch_bound {C0 x0 : ℝ} (hC0 : 0 < C0) (hΦ : n77_q10_Phi C0 x0)
    {g lo hi : ℤ} (hb : n77_q10_blkOK (g, lo, hi)) {a κ : ℝ}
    (hL : ∀ β δ : ℝ, n49_adm β δ → β + δ = n77_q10_hd g → n77_q10_hd lo ≤ β - δ →
      β - δ ≤ n77_q10_hd hi → ∀ ρ : ℝ, 0 ≤ ρ → n77_m9_EL β δ ρ a ≤ -(κ * ρ))
    (hR : ∀ β δ : ℝ, n49_adm β δ → β + δ = n77_q10_hd g → n77_q10_hd lo ≤ β - δ →
      β - δ ≤ n77_q10_hd hi → ∀ ρ : ℝ, 0 ≤ ρ → n77_m9_ER β δ ρ (1 - a) ≤ -(κ * ρ))
    {x : ℂ} (hx0 : x ≠ 0) (hxs : ‖x‖ ≤ x0) (h1 : n77_q10_hd lo ≤ arg x - n77_q10_hd g)
    (h2 : arg x - n77_q10_hd g ≤ n77_q10_hd hi) (r : ℝ) :
    ‖n77_m9_H x a ((r : ℂ) * n62_s_eg x (n77_q10_hd g - arg x / 2))‖ ≤
      C0 * n77_m9_cK n77_q10_A * Real.exp (-(κ * |r|)) := by
  obtain ⟨hadm, hε, hα, hγ, hcos⟩ := n77_q10_blk_geom hb h1 h2
  set δ := n77_q10_hd g - arg x / 2 with hδ
  have e2 : arg x / 2 + δ = n77_q10_hd g := by rw [hδ]; ring
  have e1 : arg x / 2 - δ = arg x - n77_q10_hd g := by rw [hδ]; ring
  have hPhi : ∀ r : ℝ, ‖n77_m9_PhiS x δ r‖ ≤
      C0 * Real.exp ((n77_m9_Gs x δ r / n62_s_t x).re) := fun r ↦ by
    have := hΦ x hx0 hxs hε δ hadm.1 hα hγ r
    rw [n62_s_re_div_t hx0, show 2 * (arg x / 2) = arg x by ring]
    rwa [n62_s_norm_t] at this
  have hb' := n77_m9_H_of_desc hx0 hcos hC0.le hPhi
    (fun ρ hρ ↦ hL _ _ hadm e2 (by rw [e1]; exact h1) (by rw [e1]; exact h2) ρ hρ)
    (fun ρ hρ ↦ hR _ _ hadm e2 (by rw [e1]; exact h1) (by rw [e1]; exact h2) ρ hρ) r
  refine hb'.trans ?_
  have hK : n77_m9_cK (arg x / 2 + δ) ≤ n77_m9_cK n77_q10_A := by
    have h84 := n77_q10_A_lt
    have hpi := Real.pi_pos
    refine n77_m9_cK_le (Real.cos_pos_of_mem_Ioo ⟨by linarith [n77_q10_par.1], h84⟩) ?_
    rw [← Real.cos_abs (arg x / 2 + δ)]
    exact Real.cos_le_cos_of_nonneg_of_le_pi (abs_nonneg _) (by linarith) hγ
  gcongr

/-! ### Holomorphy of the block integrals -/

/-- The open block `(g, lo, hi)` with `|x| < x₀`. -/
def n77_q10_blkU (x0 : ℝ) (g lo hi : ℤ) : Set ℂ :=
  {x : ℂ | x ∈ slitPlane ∧ ‖x‖ < x0 ∧ n77_q10_hd lo < arg x - n77_q10_hd g ∧
    arg x - n77_q10_hd g < n77_q10_hd hi}

lemma n77_q10_blkU_open (x0 : ℝ) (g lo hi : ℤ) : IsOpen (n77_q10_blkU x0 g lo hi) := by
  have hc : ContinuousOn (fun x : ℂ ↦ (arg x, ‖x‖)) slitPlane :=
    continuousOn_arg.prodMk continuous_norm.continuousOn
  have ht : IsOpen {p : ℝ × ℝ | p.2 < x0 ∧ n77_q10_hd lo < p.1 - n77_q10_hd g ∧
      p.1 - n77_q10_hd g < n77_q10_hd hi} :=
    (isOpen_lt continuous_snd continuous_const).inter
      ((isOpen_lt continuous_const (continuous_fst.sub continuous_const)).inter
        (isOpen_lt (continuous_fst.sub continuous_const) continuous_const))
  have := hc.isOpen_inter_preimage isOpen_slitPlane ht
  convert this using 1
  ext x; simp only [n77_q10_blkU, mem_setOf_eq, mem_inter_iff, mem_preimage]; try tauto

/-- **Holomorphy of the block integral** on the open block. -/
theorem n77_q10_blk_holo {C0 x0 : ℝ} (hC0 : 0 < C0) (hΦ : n77_q10_Phi C0 x0) {g lo hi : ℤ}
    (hb : n77_q10_blkOK (g, lo, hi)) (a : ℝ) :
    DifferentiableOn ℂ (fun x ↦ ∫ r : ℝ, n77_m9_H x a ((r : ℂ) * cexp (-(n77_q10_hd g * I))) *
      cexp (-(n77_q10_hd g * I))) (n77_q10_blkU x0 g lo hi) := by
  have hpi := Real.pi_pos
  set E := cexp (-(n77_q10_hd g * I)) with hE
  have heg : ∀ x : ℂ, n62_s_eg x (n77_q10_hd g - arg x / 2) = E := fun x ↦ by
    rw [n77_m9_eg_eq, hE]; congr 3; push_cast; ring
  obtain ⟨b1, b2, b3, b4, b5, b6, b7⟩ := hb
  simp only at b1 b2 b3 b4 b5 b6 b7
  have hgeo : ∀ x ∈ n77_q10_blkU x0 g lo hi, x ≠ 0 ∧ ‖x‖ ≤ x0 ∧
      n49_adm (arg x / 2) (n77_q10_hd g - arg x / 2) ∧ |arg x| ≤ n77_q10_E ∧
      |arg x / 2 - (n77_q10_hd g - arg x / 2)| ≤ n77_q10_A ∧
      |arg x / 2 + (n77_q10_hd g - arg x / 2)| ≤ n77_q10_A ∧
      min (Real.sin (n77_q10_hd (g - hi))) (Real.sin (n77_q10_hd (g - lo))) ≤
        Real.sin (2 * (n77_q10_hd g - arg x / 2)) := by
    intro x ⟨hx, hxs, h1, h2⟩
    obtain ⟨hadm, hε, hα, hγ, -⟩ := n77_q10_blk_geom ⟨b1, b2, b3, b4, b5, b6, b7⟩ h1.le h2.le
    refine ⟨slitPlane_ne_zero hx, hxs.le, hadm, hε, hα, hγ, ?_⟩
    have l1 := n77_q10_hd_le (show (0 : ℤ) ≤ g - hi by omega)
    rw [n77_q10_hd_zero] at l1
    have l2 := n77_q10_hd_le (show g - lo ≤ 360 by omega)
    rw [n77_q10_hd_360] at l2
    have e1 := n77_q10_hd_sub g hi
    have e2 := n77_q10_hd_sub g lo
    exact n77_m9_sin_ge_min l1 l2 (by linarith) (by linarith)
  have hdiff : ∀ x ∈ n77_q10_blkU x0 g lo hi, ∀ r : ℝ,
      DifferentiableAt ℂ (n77_m9_H x a) ((r : ℂ) * E) ∧
      DifferentiableAt ℂ (fun y ↦ n77_m9_H y a ((r : ℂ) * E)) x := by
    intro x hx r
    obtain ⟨hx0, -, ⟨hδ, hδ'⟩, -⟩ := hgeo x hx
    have hδ'' : n77_q10_hd g - arg x / 2 < π / 2 - |arg x / 2| := by linarith
    have h1 := n77_m9_H_diffAt hx.1 hδ hδ'' a r
    rw [heg] at h1
    refine ⟨h1, n77_m9_H_diff_x hx.1 ?_ a⟩
    rw [← heg x, show z9_b x * ((r : ℂ) * n62_s_eg x (n77_q10_hd g - arg x / 2)) =
          r * (z9_b x * n62_s_eg x (n77_q10_hd g - arg x / 2)) by ring, n77_m9_b_eg hx0,
        ← mul_assoc, ← ofReal_mul]
    exact n77_m9_good_slit hx.1 hδ (by rw [n54_s_arg_b hx0]; exact hδ'') _
  refine differentiableOn_integral_of_locally_bounded_complex (n77_q10_blkU_open x0 g lo hi)
    (fun x hx ↦ ?_) (fun r x hx ↦ ?_) (fun x hx ↦ ?_)
  · refine Continuous.aestronglyMeasurable (continuous_iff_continuousAt.2 fun r ↦ ?_)
    exact ((hdiff x hx r).1.continuousAt.comp (f := fun r : ℝ ↦ (r : ℂ) * E)
      (by fun_prop)).mul continuousAt_const
  · exact ((hdiff x hx r).2.mul_const E).differentiableWithinAt
  · obtain ⟨ε, hε, hεU⟩ := Metric.isOpen_iff.1 (n77_q10_blkU_open x0 g lo hi) x hx
    obtain ⟨hx0, -⟩ := hgeo x hx
    have hn := norm_pos_iff.2 hx0
    set m := min (Real.sin (n77_q10_hd (g - hi))) (Real.sin (n77_q10_hd (g - lo)))
    have hm : 0 < m := by
      have l1 := n77_q10_hd_lt (show 0 < g - hi by omega)
      have l2 := n77_q10_hd_lt (show g - lo < 360 by omega)
      have l3 := n77_q10_hd_lt (show 0 < g - lo by omega)
      have l4 := n77_q10_hd_lt (show g - hi < 360 by omega)
      rw [n77_q10_hd_zero] at l1 l3; rw [n77_q10_hd_360] at l2 l4
      exact lt_min (Real.sin_pos_of_pos_of_lt_pi l1 l4) (Real.sin_pos_of_pos_of_lt_pi l3 l2)
    set q := π * (‖x‖ / 2) * m
    have hq : 0 < q := by positivity
    set L := 2 * π * n77_m9_cm a
    have hK83 := n77_m9_cK_pos (γ := n77_q10_A) (Real.cos_pos_of_mem_Ioo ⟨by
      linarith [n77_q10_par.1], n77_q10_A_lt⟩)
    set K := C0 * n77_m9_cK n77_q10_A * Real.exp (n77_m9_Ac n77_q10_A /
      (π * (‖x‖ / 2))) * Real.exp ((L + 1) ^ 2 / (4 * q))
    refine ⟨min ε (‖x‖ / 2), lt_min hε (by positivity),
      fun r ↦ K * Real.exp (-(1 * |r|)), (integrable_exp_neg_mul_abs one_pos).const_mul K,
      fun y hy r ↦ ?_⟩
    have hyU : y ∈ n77_q10_blkU x0 g lo hi := hεU (ball_subset_ball (min_le_left _ _) hy)
    have hyn : ‖x‖ / 2 ≤ ‖y‖ := by
      have := mem_ball.1 (ball_subset_ball (min_le_right _ _) hy)
      rw [dist_eq_norm] at this
      have := norm_sub_norm_le x y
      rw [norm_sub_rev] at this; linarith
    obtain ⟨hy0, hys, hadm, hε', hα, hγ, hs⟩ := hgeo y hyU
    have hb := n77_q10_H_gauss n77_q10_par hC0 hΦ hy0 hys hε' hadm.1 hα hγ a r
    rw [heg] at hb
    rw [norm_mul, show ‖E‖ = 1 by rw [hE, show -((n77_q10_hd g : ℂ) * I) =
      ((-n77_q10_hd g : ℝ) : ℂ) * I by push_cast; ring]; exact Complex.norm_exp_ofReal_mul_I _,
      mul_one]
    refine hb.trans ?_
    have e1 : Real.exp (n77_m9_Ac n77_q10_A / (π * ‖y‖)) ≤
        Real.exp (n77_m9_Ac n77_q10_A / (π * (‖x‖ / 2))) := by
      have hA : 0 ≤ n77_m9_Ac n77_q10_A := by
        unfold n77_m9_Ac n77_m9_Gc
        have := n77_m9_MA_nonneg n77_q10_A; have := Real.log_pos one_lt_two
        have hc : 0 < Real.cos n77_q10_A := Real.cos_pos_of_mem_Ioo ⟨by
          linarith [n77_q10_par.1], n77_q10_A_lt⟩
        positivity
      exact Real.exp_le_exp.2 (div_le_div_of_nonneg_left hA (by positivity)
        (by nlinarith))
    have e2 : -(π * ‖y‖ * Real.sin (2 * (n77_q10_hd g - arg y / 2))) * r ^ 2 +
        2 * π * n77_m9_cm a * |r| ≤ -q * r ^ 2 + L * |r| := by
      have : q ≤ π * ‖y‖ * Real.sin (2 * (n77_q10_hd g - arg y / 2)) := by
        simp only [q]
        have := mul_le_mul hyn hs hm.le (norm_nonneg _)
        nlinarith
      nlinarith [sq_nonneg r]
    have e3 := Real.exp_le_exp.2 (e2.trans (n77_m9_gauss_lin (L := L) (r := r) hq))
    have e4 : Real.exp ((L + 1) ^ 2 / (4 * q) - |r|) =
        Real.exp ((L + 1) ^ 2 / (4 * q)) * Real.exp (-|r|) := by
      rw [← Real.exp_add]; ring_nf
    rw [e4] at e3
    calc _ ≤ C0 * n77_m9_cK n77_q10_A *
          Real.exp (n77_m9_Ac n77_q10_A / (π * (‖x‖ / 2))) *
          (Real.exp ((L + 1) ^ 2 / (4 * q)) * Real.exp (-|r|)) := by
          gcongr
      _ = _ := by simp only [K, one_mul]; ring

/-! ### The patch function -/

lemma n77_q10_heg (x : ℂ) (γ : ℝ) : n62_s_eg x (γ - arg x / 2) = cexp (-(γ * I)) := by
  rw [n77_m9_eg_eq]; congr 3; push_cast; ring

/-- `x` lies in the closed block `b`. -/
def n77_q10_inBlk (b : ℤ × ℤ × ℤ) (x : ℂ) : Prop :=
  n77_q10_hd b.2.1 ≤ arg x - n77_q10_hd b.1 ∧ arg x - n77_q10_hd b.1 ≤ n77_q10_hd b.2.2

open Classical in
/-- The patch function `F(a; x) = e^{t/8}∫_{Γ_γ} H_a` for a block of `P` containing `x`. -/
def n77_q10_Fp (P : List (ℤ × ℤ × ℤ)) (a : ℝ) (x : ℂ) : ℂ :=
  if h : ∃ b ∈ P, n77_q10_inBlk b x then
    cexp (n62_s_t x / 8) * ∫ r : ℝ, n77_m9_H x a ((r : ℂ) * cexp (-(n77_q10_hd h.choose.1 * I))) *
      cexp (-(n77_q10_hd h.choose.1 * I))
  else 0

/-- The union of the open blocks of `P`, `|x| < x₀`. -/
def n77_q10_Usig (x0 : ℝ) (P : List (ℤ × ℤ × ℤ)) : Set ℂ :=
  {x | ∃ b ∈ P, x ∈ n77_q10_blkU x0 b.1 b.2.1 b.2.2}

/-- **Independence of the block**. -/
theorem n77_q10_Fp_eq {C0 x0 : ℝ} (hC0 : 0 < C0) (hΦ : n77_q10_Phi C0 x0)
    {P : List (ℤ × ℤ × ℤ)} (hok : ∀ b ∈ P, n77_q10_blkOK b) {g lo hi : ℤ} (hb : (g, lo, hi) ∈ P)
    {x : ℂ} (hx0 : x ≠ 0) (hxs : ‖x‖ ≤ x0) (h1 : n77_q10_hd lo ≤ arg x - n77_q10_hd g)
    (h2 : arg x - n77_q10_hd g ≤ n77_q10_hd hi) (a : ℝ) :
    n77_q10_Fp P a x = cexp (n62_s_t x / 8) *
      ∫ r : ℝ, n77_m9_H x a ((r : ℂ) * cexp (-(n77_q10_hd g * I))) *
        cexp (-(n77_q10_hd g * I)) := by
  have hex : ∃ b ∈ P, n77_q10_inBlk b x := ⟨(g, lo, hi), hb, h1, h2⟩
  rw [n77_q10_Fp, dite_cond_eq_true (eq_true hex)]
  obtain ⟨hb', h1', h2'⟩ := hex.choose_spec
  congr 1
  obtain ⟨⟨hδ, -⟩, hε, hα, hγ, -⟩ := n77_q10_blk_geom (hok _ hb) h1 h2
  obtain ⟨⟨hδ', -⟩, -, hα', hγ', -⟩ := n77_q10_blk_geom (hok _ hb') h1' h2'
  have := n77_q10_rotate_any n77_q10_par hC0 hΦ hx0 hxs hε hδ' hδ hα' hα hγ' hγ a
  rw [n77_q10_heg, n77_q10_heg] at this
  exact this

/-- **Holomorphy of `F`** on the union of the open blocks. -/
theorem n77_q10_Fp_holo {C0 x0 : ℝ} (hC0 : 0 < C0) (hΦ : n77_q10_Phi C0 x0)
    {P : List (ℤ × ℤ × ℤ)} (hok : ∀ b ∈ P, n77_q10_blkOK b) (a : ℝ) :
    DifferentiableOn ℂ (n77_q10_Fp P a) (n77_q10_Usig x0 P) := by
  rintro x ⟨⟨g, lo, hi⟩, hb, hx⟩
  have hU := n77_q10_blkU_open x0 g lo hi
  have hD := (n77_q10_blk_holo hC0 hΦ (hok _ hb) a).differentiableAt (hU.mem_nhds hx)
  have hE : DifferentiableAt ℂ (fun y : ℂ ↦ cexp (n62_s_t y / 8)) x := by
    unfold n62_s_t; fun_prop
  refine ((hE.mul hD).congr_of_eventuallyEq ?_).differentiableWithinAt
  filter_upwards [hU.mem_nhds hx] with y hy
  exact n77_q10_Fp_eq hC0 hΦ hok hb (slitPlane_ne_zero hy.1) hy.2.1.le hy.2.2.1.le hy.2.2.2.le a

/-- **`F = iPe^{−πia}J(a/b)` at small real `x > 0`**, if a block of `P` contains `ε = 0`. -/
theorem n77_q10_Fp_real {C0 x0 : ℝ} (hC0 : 0 < C0) (hΦ : n77_q10_Phi C0 x0)
    {P : List (ℤ × ℤ × ℤ)} (hok : ∀ b ∈ P, n77_q10_blkOK b) {g lo hi : ℤ} (hb : (g, lo, hi) ∈ P)
    (hlo : lo ≤ -g) (hhi : -g ≤ hi) (a : ℝ) {x : ℝ} (hx : 0 < x) (hxs : x ≤ x0)
    (hx4 : x ≤ 1 / 4) :
    n77_q10_Fp P a x =
      I * n33_P x * cexp (-(π * I * a)) * n29_FJ (π / 18) x ((a : ℂ) / z9_b x) := by
  have hpi := Real.pi_pos
  have harg : arg (x : ℂ) = 0 := Complex.arg_ofReal_of_nonneg hx.le
  have hx0 : (x : ℂ) ≠ 0 := by exact_mod_cast hx.ne'
  have hxn : ‖(x : ℂ)‖ = x := by rw [Complex.norm_real, Real.norm_of_nonneg hx.le]
  have l1 := n77_q10_hd_le hlo; have l2 := n77_q10_hd_le hhi
  rw [n77_q10_hd_neg] at l1 l2
  rw [n77_q10_Fp_eq hC0 hΦ hok hb hx0 (by rw [hxn]; exact hxs) (by rw [harg]; linarith)
    (by rw [harg]; linarith) a]
  obtain ⟨⟨hδ, -⟩, hε, hα, hγ, -⟩ :=
    n77_q10_blk_geom (hok _ hb) (x := x) (by rw [harg]; linarith) (by rw [harg]; linarith)
  have h10 : n77_q10_hd 20 = π / 18 := by unfold n77_q10_hd; push_cast; ring
  have e10 : 0 < n77_q10_hd 20 := n77_q10_hd_pos (by norm_num)
  have h1084 := n77_q10_hd_le (show (20 : ℤ) ≤ 176 by norm_num)
  have hrot := n77_q10_rotate_any n77_q10_par hC0 hΦ hx0 (by rw [hxn]; exact hxs) hε hδ
    (δ₂ := n77_q10_hd 20) e10 hα
    (by rw [harg, zero_div, zero_sub, abs_neg, abs_of_pos e10]; exact h1084) hγ
    (by rw [harg, zero_div, zero_add, abs_of_pos e10]; exact h1084) a
  rw [n77_q10_heg] at hrot
  rw [hrot, h10]
  have hadm : n62_s_adm x (π / 18) := by
    refine ⟨by simpa using hx, ?_, by rw [hxn]; exact hx4, by positivity, ?_, ?_⟩
    · rw [← ofReal_inv, ofReal_re]
      rw [lt_inv_comm₀ (by norm_num) hx]; linarith
    · rw [harg]; simp; linarith
    · rw [harg, zero_div, zero_sub, abs_neg, abs_of_pos (by positivity)]
      linarith
  exact n77_m9_H_FJ_r hadm a

end MockTheta.N77
