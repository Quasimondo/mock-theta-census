module

public import MockTheta.N34LPsi
public import MockTheta.N34LGeom
import Mathlib.Tactic

/-!
# v35 Lemma L (iii): `J_k` does not depend on the admissible line

For `Im x > 0` and two lines `e^{−iδ}(ih₀ + ℝ)` admissible for the strip `k`:

* same direction: the strip between them contains no pole; the line is shifted across it
  (`integral_line_eq_strip`, `n34_l_J_shift`);
* different directions `δ₁ < δ₂`: both lines are first moved parallel to the lines through a
  point `P₀ = s_k − εib` just below `s_k` on the line of kernel poles, which are admissible for
  both directions; then the two halves of the line through `P₀` are rotated
  (`ray_rotate_of_sector_bound`). The right sector `P₀ + ℝ₊e^{−iδ₁} + ℝ₊e^{−iδ₂}` lies above
  `P₀` for the height `h_{δ₂}` and below it for `h_{δ₁}`, the left sector the other way round, so
  neither contains a pole (`n34_l_f_diff_two`).

The Gaussian bounds far out are `n34_l_far`.
-/

@[expose] public section

open Complex Set Filter Topology MeasureTheory Metric
open scoped Real

noncomputable section

namespace MockTheta.N34

open MockTheta.Z9 MockTheta.N21 MockTheta.N28 MockTheta.N33 QSeries.Analytic

variable {x : ℂ}

/-! ### Holomorphy between admissible heights -/

/-- `f` is holomorphic at `y` if `P₀` is at admissible heights for two directions `δ, δ′` and
`y` lies above `P₀` for `h_δ` and below it for `h_{δ′}`. -/
lemma n34_l_f_diff_two (hx : 0 < x.im) {c₀ v P₀ y : ℂ} {k : ℤ} {δ δ' : ℝ}
    (ha : n34_l_adm x c₀ k δ (n28_ht δ P₀)) (ha' : n34_l_adm x c₀ k δ' (n28_ht δ' P₀))
    (h1 : n28_ht δ P₀ ≤ n28_ht δ y) (h2 : n28_ht δ' y ≤ n28_ht δ' P₀) :
    DifferentiableAt ℂ (n34_l_f x c₀ v) y := by
  refine n34_l_f_diff hx c₀ v (n34_l_coord_of_ht hx ha.1 ha.2.1 (ha.2.2.2.1.trans_le h1))
    fun n hn ↦ ?_
  have s1 := n34_l_g_ht_s_side hx ha n
  have s2 := n34_l_g_ht_s_side hx ha' n
  rw [← hn] at s1 s2
  rcases le_or_gt n (k - 1) with h | h
  · linarith [s1.1 h]
  · linarith [s2.2 (by omega)]

lemma n34_l_f_diff_adm (hx : 0 < x.im) {c₀ v y : ℂ} {k : ℤ} {δ : ℝ}
    (ha : n34_l_adm x c₀ k δ (n28_ht δ y)) : DifferentiableAt ℂ (n34_l_f x c₀ v) y :=
  n34_l_f_diff_two hx ha ha le_rfl le_rfl

/-! ### Directions -/

lemma n34_l_e_im (θ : ℝ) : (cexp (-(θ * I))).im = -Real.sin θ := by
  rw [show -((θ : ℂ) * I) = ((-θ : ℝ) : ℂ) * I by push_cast; ring, exp_ofReal_mul_I_im,
    Real.sin_neg]

lemma n34_l_e_mul (θ φ : ℝ) : cexp (-(θ * I)) * cexp (-(φ * I)) = cexp (-((θ + φ : ℝ) * I)) := by
  rw [← Complex.exp_add]; push_cast; ring_nf

lemma n34_l_ht_e (δ θ : ℝ) : n28_ht δ (cexp (-(θ * I))) = Real.sin (δ - θ) := by
  rw [n28_ht, ← Complex.exp_add, show -((θ : ℂ) * I) + δ * I = ((δ - θ : ℝ) : ℂ) * I by
    push_cast; ring, exp_ofReal_mul_I_im]

lemma n34_l_ht_Ie (δ : ℝ) : n28_ht δ (I * cexp (-(δ * I))) = 1 := by
  rw [n28_ht, mul_assoc, ← Complex.exp_add, neg_add_cancel, Complex.exp_zero, mul_one, I_im]

lemma n34_l_dir (hx : 0 < x.im) {δ : ℝ} (hδ : 0 < δ) (hδ' : δ < π / 2 - |arg (z9_b x)|) :
    z9_cM x (cexp (-(δ * I))) < 0 ∧ 0 < z9_cN x (cexp (-(δ * I))) := by
  obtain ⟨h1, h2⟩ := n33_dir_pos (z9_b_ne_zero hx) hδ hδ'
  have hn := normSq_pos.2 (z9_ne_zero hx)
  refine ⟨?_, ?_⟩
  · rw [z9_cM, neg_div]; exact neg_neg_of_pos (div_pos h1 hx)
  · rw [z9_cN]; exact div_pos (mul_pos h2 hn) hx

lemma n34_l_C_nonneg {z : ℂ} {C t : ℝ} (h : ‖z‖ ≤ C * Real.exp t) : 0 ≤ C :=
  le_of_mul_le_mul_right (by rw [zero_mul]; exact (norm_nonneg z).trans h) (Real.exp_pos t)

lemma n34_l_norm_e (θ : ℝ) : ‖cexp (-(θ * I))‖ = 1 := norm_cexp_neg_mul_I θ

/-- The Gaussian bound on a strip `g + ℝe + [0, T]w` along an admissible direction, uniform in
`w̃` and `v` on bounded sets. -/
lemma n34_l_strip_bound_unif (hx : 0 < x.im) {δ : ℝ} (hδ : 0 < δ)
    (hδ' : δ < π / 2 - |arg (z9_b x)|) (g w : ℂ) {T W₁ W₂ V : ℝ} (hT : 0 ≤ T) (hW₁ : 0 < W₁)
    (hW : W₁ ≤ W₂) :
    ∃ C κ L R₀ : ℝ, 0 < κ ∧ ∀ c₀ : ℂ, W₁ ≤ ‖cexp (2 * π * I * c₀ / x)‖ →
      ‖cexp (2 * π * I * c₀ / x)‖ ≤ W₂ → ∀ v : ℂ, ‖v‖ ≤ V → ∀ r : ℝ, R₀ ≤ |r| → ∀ t ∈ Icc 0 T,
      ‖n34_l_f x c₀ v (g + r * cexp (-(δ * I)) + t * w)‖ ≤
        C * Real.exp (-(κ * r ^ 2) + L * |r|) := by
  set e := cexp (-(δ * I))
  have hδ2 : δ < π / 2 := by linarith [abs_nonneg (arg (z9_b x))]
  have hs : 0 < Real.sin (2 * δ) := Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)
  obtain ⟨hM, hN⟩ := n34_l_dir hx hδ hδ'
  set m := min (-z9_cM x e) (z9_cN x e)
  have hm : 0 < m := lt_min (by linarith) hN
  have hee : (e * e).im = -Real.sin (2 * δ) := by
    rw [n34_l_e_mul, n34_l_e_im]; ring_nf
  have he2 : (e ^ 2).im = -Real.sin (2 * δ) := by rw [sq, hee]
  have hne : ((-e) * (-e)).im = -Real.sin (2 * δ) := by rw [neg_mul_neg, hee]
  have hne2 : ((-e) ^ 2).im = -Real.sin (2 * δ) := by rw [neg_sq, he2]
  set G := ‖g‖ + T * ‖w‖
  have hG : 0 ≤ G := by positivity
  have hen : ‖-e‖ = 1 := by rw [norm_neg, n34_l_norm_e]
  obtain ⟨C₁, L₁, R₁, hb1⟩ := n34_l_far_unif hx (v₁ := e) (v₂ := e) hs hm hG hW₁ hW
    (n34_l_norm_e δ)
    (n34_l_norm_e δ) he2.le he2.le hee.le
    (Or.inr ⟨by linarith [min_le_left (-z9_cM x e) (z9_cN x e)], min_le_right _ _,
      by linarith [min_le_left (-z9_cM x e) (z9_cN x e)], min_le_right _ _⟩)
  obtain ⟨C₂, L₂, R₂, hb2⟩ := n34_l_far_unif hx (v₁ := -e) (v₂ := -e) hs hm hG hW₁ hW hen hen
    hne2.le hne2.le hne.le
    (Or.inl ⟨by rw [n34_l_cM_neg]; exact min_le_left _ _, by
      rw [n34_l_cN_neg]; linarith [min_le_right (-z9_cM x e) (z9_cN x e)], by
      rw [n34_l_cM_neg]; exact min_le_left _ _, by
      rw [n34_l_cN_neg]; linarith [min_le_right (-z9_cM x e) (z9_cN x e)]⟩)
  refine ⟨max C₁ C₂, π * Real.sin (2 * δ), max L₁ L₂, max (max R₁ R₂) 0, by positivity,
    fun c₀ hc1 hc2 v hv r hr t ht ↦ ?_⟩
  have hgt : ‖g + t * w‖ ≤ G := by
    calc ‖g + t * w‖ ≤ ‖g‖ + ‖(t : ℂ) * w‖ := norm_add_le _ _
      _ = ‖g‖ + t * ‖w‖ := by rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg ht.1]
      _ ≤ G := by have := mul_le_mul_of_nonneg_right ht.2 (norm_nonneg w); simp only [G]; linarith
  have hR1 : R₁ ≤ |r| := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hr
  have hR2 : R₂ ≤ |r| := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hr
  have hr0 : 0 ≤ |r| := abs_nonneg r
  rcases le_or_gt 0 r with h | h
  · have e1 : g + r * e + t * w = (g + t * w) + r * e + ((0 : ℝ) : ℂ) * e := by push_cast; ring
    have hb := hb1 c₀ hc1 hc2 v hv (g + t * w) hgt r 0 h le_rfl
      (by rw [add_zero, abs_of_nonneg h] at *; exact hR1)
    rw [add_zero] at hb
    rw [e1]
    refine hb.trans ?_
    rw [abs_of_nonneg h]
    have hx1 : -(π * Real.sin (2 * δ) * r ^ 2) + L₁ * r ≤
        -(π * Real.sin (2 * δ) * r ^ 2) + max L₁ L₂ * r := by
      have := mul_le_mul_of_nonneg_right (le_max_left L₁ L₂) h; linarith
    calc C₁ * Real.exp (-(π * Real.sin (2 * δ) * r ^ 2) + L₁ * r) ≤
        max C₁ C₂ * Real.exp (-(π * Real.sin (2 * δ) * r ^ 2) + max L₁ L₂ * r) :=
          mul_le_mul (le_max_left _ _) (Real.exp_le_exp.2 hx1) (Real.exp_pos _).le
            ((n34_l_C_nonneg hb).trans (le_max_left _ _))
      _ = _ := by ring_nf
  · have h' : 0 ≤ -r := by linarith
    have e1 : g + r * e + t * w = (g + t * w) + ((-r : ℝ) : ℂ) * (-e) + ((0 : ℝ) : ℂ) * (-e) := by
      push_cast; ring
    have hb := hb2 c₀ hc1 hc2 v hv (g + t * w) hgt (-r) 0 h' le_rfl
      (by rw [add_zero]; rw [abs_of_neg h] at hR2; exact hR2)
    rw [add_zero] at hb
    rw [e1]
    refine hb.trans ?_
    rw [abs_of_neg h]
    have hx1 : -(π * Real.sin (2 * δ) * (-r) ^ 2) + L₂ * (-r) ≤
        -(π * Real.sin (2 * δ) * r ^ 2) + max L₁ L₂ * (-r) := by
      have := mul_le_mul_of_nonneg_right (le_max_right L₁ L₂) h'; rw [neg_sq]; linarith
    have hC2 : 0 ≤ C₂ := n34_l_C_nonneg hb
    calc C₂ * Real.exp (-(π * Real.sin (2 * δ) * (-r) ^ 2) + L₂ * (-r)) ≤
        max C₁ C₂ * Real.exp (-(π * Real.sin (2 * δ) * r ^ 2) + max L₁ L₂ * (-r)) :=
          mul_le_mul (le_max_right _ _) (Real.exp_le_exp.2 hx1) (Real.exp_pos _).le
            (hC2.trans (le_max_right _ _))
      _ = _ := by ring_nf

/-- The Gaussian bound on a strip `g + ℝe + [0, T]w` along an admissible direction. -/
lemma n34_l_strip_bound (hx : 0 < x.im) (c₀ v : ℂ) {δ : ℝ} (hδ : 0 < δ)
    (hδ' : δ < π / 2 - |arg (z9_b x)|) (g w : ℂ) {T : ℝ} (hT : 0 ≤ T) :
    ∃ C κ L R₀ : ℝ, 0 < κ ∧ ∀ r : ℝ, R₀ ≤ |r| → ∀ t ∈ Icc 0 T,
      ‖n34_l_f x c₀ v (g + r * cexp (-(δ * I)) + t * w)‖ ≤
        C * Real.exp (-(κ * r ^ 2) + L * |r|) := by
  have hW : 0 < ‖cexp (2 * π * I * c₀ / x)‖ := norm_pos_iff.2 (Complex.exp_ne_zero _)
  obtain ⟨C, κ, L, R₀, hκ, h⟩ := n34_l_strip_bound_unif (V := ‖v‖) hx hδ hδ' g w hT hW le_rfl
  exact ⟨C, κ, L, R₀, hκ, h c₀ le_rfl le_rfl v le_rfl⟩

/-! ### Lines and heights -/

lemma n34_l_pt_line (δ : ℝ) (P : ℂ) :
    P = n33_m_y0 δ (n28_ht δ P) + ((P * cexp (δ * I)).re : ℂ) * cexp (-(δ * I)) := by
  have h1 : cexp (δ * I) * cexp (-(δ * I)) = 1 := by rw [← Complex.exp_add]; simp
  rw [n33_m_y0, n28_ht]
  set z := P * cexp (δ * I) with hz
  have h2 := Complex.re_add_im z
  calc P = (z.re + z.im * I) * cexp (-(δ * I)) := by rw [h2, hz, mul_assoc, h1, mul_one]
    _ = _ := by ring

lemma n34_l_y0_add (δ h₁ h₂ : ℝ) :
    n33_m_y0 δ h₂ = n33_m_y0 δ h₁ + ((h₂ - h₁ : ℝ) : ℂ) * (I * cexp (-(δ * I))) := by
  simp only [n33_m_y0]; push_cast; ring

lemma n34_l_ht_strip (δ h₁ r t : ℝ) :
    n28_ht δ (n33_m_y0 δ h₁ + r * cexp (-(δ * I)) + t * (I * cexp (-(δ * I)))) = h₁ + t := by
  rw [n33_m_ht_add, n33_m_ht_add, n33_m_ht_smul, n33_m_ht_smul, n33_m_y0, n28_ht_line,
    n28_ht_dir, n34_l_ht_Ie]; ring

lemma n34_l_ht_neg (δ : ℝ) (z : ℂ) : n28_ht δ (-z) = -n28_ht δ z := by
  simp [n28_ht, neg_mul]

lemma n34_l_adm_between {c₀ : ℂ} {k : ℤ} {δ h₁ h₂ h : ℝ} (h1 : n34_l_adm x c₀ k δ h₁)
    (h2 : n34_l_adm x c₀ k δ h₂) (ha : h₁ ≤ h) (hb : h ≤ h₂) : n34_l_adm x c₀ k δ h :=
  ⟨h1.1, h1.2.1, h1.2.2.1.trans_le ha, h1.2.2.2.1.trans_le ha, hb.trans_lt h2.2.2.2.2⟩

/-- The integrand is integrable on every line through a point at an admissible height. -/
lemma n34_l_integrable_pt (hx : 0 < x.im) (c₀ v : ℂ) {k : ℤ} {δ : ℝ} {P : ℂ}
    (ha : n34_l_adm x c₀ k δ (n28_ht δ P)) :
    Integrable (fun r : ℝ ↦ n34_l_f x c₀ v (P + r * cexp (-(δ * I))) * cexp (-(δ * I))) := by
  obtain ⟨C, κ, L, R₀, hκ, hb⟩ := n34_l_strip_bound hx c₀ v ha.1 ha.2.1 P 0 le_rfl
  refine integrable_line_of_bound (C := C) (L := L) (R₀ := R₀) hκ (fun r ↦ ?_) fun r hr ↦ ?_
  · refine (n34_l_f_diff_adm hx (k := k) (δ := δ) (y := P + r * cexp (-(δ * I))) ?_).continuousAt
    rwa [n33_m_ht_add, n33_m_ht_smul, n28_ht_dir, mul_zero, add_zero]
  · have := hb r hr 0 ⟨le_rfl, le_rfl⟩
    simpa using this

lemma n34_l_integrable (hx : 0 < x.im) (c₀ v : ℂ) {k : ℤ} {δ h₀ : ℝ}
    (ha : n34_l_adm x c₀ k δ h₀) :
    Integrable (fun r : ℝ ↦ n34_l_f x c₀ v (n33_m_y0 δ h₀ + r * cexp (-(δ * I))) *
      cexp (-(δ * I))) :=
  n34_l_integrable_pt hx c₀ v (by rwa [n33_m_y0, n28_ht_line])

/-- `J` along the line of direction `δ` through a point `P` at height `h₀`. -/
lemma n34_l_J_pt (x c₀ v : ℂ) (δ : ℝ) (P : ℂ) :
    n34_l_J x c₀ δ (n28_ht δ P) v =
      ∫ r : ℝ, n34_l_f x c₀ v (P + r * cexp (-(δ * I))) * cexp (-(δ * I)) := by
  rw [n34_l_J, ← integral_line_base (n34_l_f x c₀ v) _ _ ((P * cexp (δ * I)).re),
    ← n34_l_pt_line]

/-! ### The same direction -/

lemma n34_l_J_shift_le (hx : 0 < x.im) (c₀ v : ℂ) {k : ℤ} {δ h₁ h₂ : ℝ}
    (h1 : n34_l_adm x c₀ k δ h₁) (h2 : n34_l_adm x c₀ k δ h₂) (h12 : h₁ ≤ h₂) :
    n34_l_J x c₀ δ h₁ v = n34_l_J x c₀ δ h₂ v := by
  obtain ⟨C, κ, L, R₀, hκ, hb⟩ := n34_l_strip_bound hx c₀ v h1.1 h1.2.1 (n33_m_y0 δ h₁)
    (I * cexp (-(δ * I))) (sub_nonneg.2 h12)
  obtain ⟨-, -, h⟩ := integral_line_eq_strip (sub_nonneg.2 h12) hκ (fun r t ht ↦ by
    refine n34_l_f_diff_adm hx (k := k) (δ := δ) ?_
    rw [n34_l_ht_strip]
    exact n34_l_adm_between h1 h2 (by linarith [ht.1]) (by linarith [ht.2])) hb
  rw [n34_l_J, n34_l_J, h, n34_l_y0_add δ h₁ h₂]

/-- Two lines of the same direction admissible for the strip `k` give the same `J`. -/
theorem n34_l_J_shift (hx : 0 < x.im) (c₀ v : ℂ) {k : ℤ} {δ h₁ h₂ : ℝ}
    (h1 : n34_l_adm x c₀ k δ h₁) (h2 : n34_l_adm x c₀ k δ h₂) :
    n34_l_J x c₀ δ h₁ v = n34_l_J x c₀ δ h₂ v := by
  rcases le_total h₁ h₂ with h | h
  · exact n34_l_J_shift_le hx c₀ v h1 h2 h
  · exact (n34_l_J_shift_le hx c₀ v h2 h1 h).symm

/-! ### Different directions -/

lemma n34_l_J_rot_lt (hx : 0 < x.im) (c₀ v : ℂ) {k : ℤ} {δ₁ h₁ δ₂ h₂ : ℝ}
    (h1 : n34_l_adm x c₀ k δ₁ h₁) (h2 : n34_l_adm x c₀ k δ₂ h₂) (h12 : δ₁ < δ₂) :
    n34_l_J x c₀ δ₁ h₁ v = n34_l_J x c₀ δ₂ h₂ v := by
  have hb0 := z9_b_ne_zero hx
  set s := n34_l_s x c₀ k
  set A₁ := n28_ht δ₁ (I * z9_b x)
  set A₂ := n28_ht δ₂ (I * z9_b x)
  have hA₁ : 0 < A₁ := (n33_m_ht_pos hb0 h1.1 h1.2.1).1
  have hA₂ : 0 < A₂ := (n33_m_ht_pos hb0 h2.1 h2.2.1).1
  set d₁ := n28_ht δ₁ s - n28_ht δ₁ (-n34_l_cb x)
  set d₂ := n28_ht δ₂ s - n28_ht δ₂ (-n34_l_cb x)
  have hd₁ : 0 < d₁ := by simp only [d₁]; linarith [h1.2.2.2.1, h1.2.2.2.2]
  have hd₂ : 0 < d₂ := by simp only [d₂]; linarith [h2.2.2.2.1, h2.2.2.2.2]
  set ε := min (1 / 2) (min (d₁ / (2 * A₁)) (d₂ / (2 * A₂)))
  have hε : 0 < ε := lt_min (by norm_num) (lt_min (by positivity) (by positivity))
  have hε1 : ε ≤ 1 / 2 := min_le_left _ _
  have hε2 : ε * A₁ ≤ d₁ / 2 := by
    have : ε ≤ d₁ / (2 * A₁) := (min_le_right _ _).trans (min_le_left _ _)
    rw [le_div_iff₀ (by positivity)] at this; linarith
  have hε3 : ε * A₂ ≤ d₂ / 2 := by
    have : ε ≤ d₂ / (2 * A₂) := (min_le_right _ _).trans (min_le_right _ _)
    rw [le_div_iff₀ (by positivity)] at this; linarith
  obtain ⟨P₀, hP₀⟩ : ∃ P : ℂ, P = s + ((-ε : ℝ) : ℂ) * (I * z9_b x) := ⟨_, rfl⟩
  have hP : ∀ δ : ℝ, n28_ht δ P₀ = n28_ht δ s - ε * n28_ht δ (I * z9_b x) := fun δ ↦ by
    rw [hP₀, n33_m_ht_add, n33_m_ht_smul]; ring
  have hsk1 : ∀ δ : ℝ, n28_ht δ (n34_l_s x c₀ (k - 1)) = n28_ht δ s - n28_ht δ (I * z9_b x) :=
    fun δ ↦ by rw [n34_l_g_ht_s_sub δ x c₀ (k - 1) k]; push_cast; ring
  have a1 : n34_l_adm x c₀ k δ₁ (n28_ht δ₁ P₀) := by
    refine ⟨h1.1, h1.2.1, ?_, ?_, ?_⟩ <;> rw [hP]
    · rw [hsk1]; nlinarith
    · simp only [d₁] at hε2; linarith
    · nlinarith
  have a2 : n34_l_adm x c₀ k δ₂ (n28_ht δ₂ P₀) := by
    refine ⟨h2.1, h2.2.1, ?_, ?_, ?_⟩ <;> rw [hP]
    · rw [hsk1]; nlinarith
    · simp only [d₂] at hε3; linarith
    · nlinarith
  rw [n34_l_J_shift hx c₀ v h1 a1, n34_l_J_shift hx c₀ v h2 a2, n34_l_J_pt, n34_l_J_pt]
  set e₁ := cexp (-(δ₁ * I))
  set e₂ := cexp (-(δ₂ * I))
  set f := n34_l_f x c₀ v
  have hδ1 : δ₁ < π / 2 := by linarith [h1.2.1, abs_nonneg (arg (z9_b x))]
  have hδ2 : δ₂ < π / 2 := by linarith [h2.2.1, abs_nonneg (arg (z9_b x))]
  have sd : 0 < Real.sin (δ₂ - δ₁) := Real.sin_pos_of_pos_of_lt_pi (by linarith)
    (by linarith [h1.1])
  have sd' : Real.sin (δ₁ - δ₂) = -Real.sin (δ₂ - δ₁) := by rw [← Real.sin_neg]; ring_nf
  have hr1 : n28_ht δ₁ e₁ = 0 := n28_ht_dir δ₁
  have hr2 : n28_ht δ₂ e₂ = 0 := n28_ht_dir δ₂
  have hr12 : n28_ht δ₁ e₂ = Real.sin (δ₁ - δ₂) := n34_l_ht_e δ₁ δ₂
  have hr21 : n28_ht δ₂ e₁ = Real.sin (δ₂ - δ₁) := n34_l_ht_e δ₂ δ₁
  -- holomorphy on the two sectors
  have hdR : ∀ a : ℝ, 0 ≤ a → ∀ c : ℝ, 0 ≤ c → DifferentiableAt ℂ f (P₀ + a * e₁ + c * e₂) := by
    intro a ha c hc
    refine n34_l_f_diff_two hx a2 a1 ?_ ?_ <;>
      rw [n33_m_ht_add, n33_m_ht_add, n33_m_ht_smul, n33_m_ht_smul]
    · rw [hr21, hr2]; nlinarith
    · rw [hr1, hr12, sd']; nlinarith
  have hdL : ∀ a : ℝ, 0 ≤ a → ∀ c : ℝ, 0 ≤ c →
      DifferentiableAt ℂ f (P₀ + a * (-e₁) + c * (-e₂)) := by
    intro a ha c hc
    refine n34_l_f_diff_two hx a1 a2 ?_ ?_ <;>
      rw [mul_neg, mul_neg, n33_m_ht_add, n33_m_ht_add, n34_l_ht_neg, n34_l_ht_neg,
        n33_m_ht_smul, n33_m_ht_smul]
    · rw [hr1, hr12, sd']; nlinarith
    · rw [hr21, hr2]; nlinarith
  -- the Gaussian bounds on the sectors
  have s1 : 0 < Real.sin (2 * δ₁) := Real.sin_pos_of_pos_of_lt_pi (by linarith [h1.1])
    (by linarith)
  have s2 : 0 < Real.sin (2 * δ₂) := Real.sin_pos_of_pos_of_lt_pi (by linarith [h2.1])
    (by linarith)
  have s12 : 0 < Real.sin (δ₁ + δ₂) := Real.sin_pos_of_pos_of_lt_pi (by linarith [h1.1, h2.1])
    (by linarith)
  set σ := min (Real.sin (2 * δ₁)) (min (Real.sin (2 * δ₂)) (Real.sin (δ₁ + δ₂)))
  have hσ : 0 < σ := lt_min s1 (lt_min s2 s12)
  have hσ1 : σ ≤ Real.sin (2 * δ₁) := min_le_left _ _
  have hσ2 : σ ≤ Real.sin (2 * δ₂) := (min_le_right _ _).trans (min_le_left _ _)
  have hσ3 : σ ≤ Real.sin (δ₁ + δ₂) := (min_le_right _ _).trans (min_le_right _ _)
  have i11 : (e₁ ^ 2).im ≤ -σ := by
    rw [sq, n34_l_e_mul, n34_l_e_im, show δ₁ + δ₁ = 2 * δ₁ by ring]; linarith
  have i22 : (e₂ ^ 2).im ≤ -σ := by
    rw [sq, n34_l_e_mul, n34_l_e_im, show δ₂ + δ₂ = 2 * δ₂ by ring]; linarith
  have i12 : (e₁ * e₂).im ≤ -σ := by
    rw [n34_l_e_mul, n34_l_e_im]; linarith
  obtain ⟨M₁, N₁⟩ := n34_l_dir hx h1.1 h1.2.1
  obtain ⟨M₂, N₂⟩ := n34_l_dir hx h2.1 h2.2.1
  set m := min (min (-z9_cM x e₁) (z9_cN x e₁)) (min (-z9_cM x e₂) (z9_cN x e₂))
  have hm : 0 < m := lt_min (lt_min (by linarith) N₁) (lt_min (by linarith) N₂)
  have m1 : m ≤ -z9_cM x e₁ := (min_le_left _ _).trans (min_le_left _ _)
  have m2 : m ≤ z9_cN x e₁ := (min_le_left _ _).trans (min_le_right _ _)
  have m3 : m ≤ -z9_cM x e₂ := (min_le_right _ _).trans (min_le_left _ _)
  have m4 : m ≤ z9_cN x e₂ := (min_le_right _ _).trans (min_le_right _ _)
  have hn1 : ‖-e₁‖ = 1 := by rw [norm_neg, n34_l_norm_e]
  have hn2 : ‖-e₂‖ = 1 := by rw [norm_neg, n34_l_norm_e]
  obtain ⟨CR, LR, RR, hbR⟩ := n34_l_far hx c₀ v hσ hm (norm_nonneg P₀) (n34_l_norm_e δ₁)
    (n34_l_norm_e δ₂) i11 i22 i12 (Or.inr ⟨by linarith, m2, by linarith, m4⟩)
  obtain ⟨CL, LL, RL, hbL⟩ := n34_l_far hx c₀ v hσ hm (norm_nonneg P₀) hn1 hn2
    (by rwa [neg_sq]) (by rwa [neg_sq]) (by rwa [neg_mul_neg])
    (Or.inl ⟨by rw [n34_l_cM_neg]; exact m1, by rw [n34_l_cN_neg]; linarith,
      by rw [n34_l_cM_neg]; exact m3, by rw [n34_l_cN_neg]; linarith⟩)
  have hπσ : 0 < π * σ := mul_pos Real.pi_pos hσ
  obtain ⟨-, -, eR⟩ := ray_rotate_of_sector_bound (f := f) (g := P₀) (v := e₁) (w := e₂) hdR
    hπσ fun a c ha hc hac ↦ hbR P₀ le_rfl a c ha hc hac
  obtain ⟨-, -, eL⟩ := ray_rotate_of_sector_bound (f := f) (g := P₀) (v := -e₁) (w := -e₂) hdL
    hπσ fun a c ha hc hac ↦ hbL P₀ le_rfl a c ha hc hac
  rw [integral_line_eq_rays (n34_l_integrable_pt hx c₀ v a1),
    integral_line_eq_rays (n34_l_integrable_pt hx c₀ v a2), eR, eL]

/-- **Lemma L (iii) of v35.** For `Im x > 0`, any two lines `e^{−iδ}(ih₀ + ℝ)` admissible for
the strip `k` (same or different directions) give the same kernel integral `J_k(v)`.

Scope: `J_k` is `n33_m_Jup x c₀ δ h₀ v`, the integral along `e^{−iδ}(ih₀ + ℝ)` with `Φ_b` by its
product formula at the modulus `x` and `w̃ = e^{2πic₀/x}` (`κ = c₀ + x/2`); `Im x > 0` only (the
continuation in `x`, Proposition M (iii), is not covered here). The proof is the one of the
text: a parallel shift across a strip without poles for the same direction, and for different
directions a rotation about a point `s_k − εib` just below `s_k` after shifting both lines
through it. The bounds far out are the product-formula bounds of Lemma E′ for `Im x > 0`
(`n34_l_far`).
[formalises: v35 Lemma L (iii)] -/
theorem n34_l_lemmaL_iii (hx : 0 < x.im) (c₀ v : ℂ) {k : ℤ} {δ₁ h₁ δ₂ h₂ : ℝ}
    (h1 : n34_l_adm x c₀ k δ₁ h₁) (h2 : n34_l_adm x c₀ k δ₂ h₂) :
    n33_m_Jup x c₀ δ₁ h₁ v = n33_m_Jup x c₀ δ₂ h₂ v := by
  rw [n34_l_Jup_eq hx, n34_l_Jup_eq hx]
  rcases lt_trichotomy δ₁ δ₂ with h | h | h
  · exact n34_l_J_rot_lt hx c₀ v h1 h2 h
  · subst h; exact n34_l_J_shift hx c₀ v h1 h2
  · exact (n34_l_J_rot_lt hx c₀ v h2 h1 h).symm

end MockTheta.N34
