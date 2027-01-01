module

public import MockTheta.N76OGeo
import Mathlib.Tactic

/-!
# v229 Lemma P297, step 2: moving the contour from `𝔏` to `ℭ`

For `τ = ρe^{iφ}`, `ψ₀ ≤ φ < π/2`, given the location of `P_±` (Lemma P296 (b)) and exponential
decay `|𝔐| ≤ C₁e^{−κr}` on `Γ_±` (`κ = 0.01/ρ`, from `n76_o_ray`):

  `∫_ℝ 𝔐(x₀ + λe)e dλ = ∫_{−r₀}^{r₀} 𝔐(u(yε))u′(yε)ε dy + ∫_{Γ₊} 𝔐 − ∫₀^∞ 𝔐(P₋ − rω)(−ω) dr`

(`n76_o_move`). Proof: the primitive of `𝔐` on `n76_o_U` turns the lift integral into
`F(P₊) − F(P₋)`; the upper half of `𝔏` is moved to `Γ₊` through the sector with vertex
`v = P₊ − b₊ω ∈ 𝔏` between the directions `e` and `ω`, the lower half to `Γ₋` through the sector
with vertex `w = P₋ − b₋ω ∈ 𝔏` between `−e` and `−ω` (Phragmén–Lindelöf,
`ray_rotate_of_rays`), and the segments `[x₀, v]`, `[v, P₊]`, `[x₀, w]`, `[w, P₋]` are
differences of the primitive.
-/

@[expose] public section

open Complex Set Filter Topology MeasureTheory Metric
open scoped Real Interval

noncomputable section

namespace MockTheta.N76

open MockTheta.V210 MockTheta.N48 MockTheta.N52 MockTheta.N69 MockTheta.V189
  MockTheta.N71 MockTheta.N75 QSeries.Analytic

/-- A bound `Ce^{−κ(r − b)}` beyond `b` and continuity on `[0, b]` give `C′e^{−κr}` on `[0, ∞)`. -/
lemma n76_o_shiftb {b C κ : ℝ} {q : ℝ → ℂ} (hc : ContinuousOn q (Icc 0 b)) (hκ : 0 ≤ κ)
    (h1 : ∀ r : ℝ, 0 ≤ r → ‖q (b + r)‖ ≤ C * Real.exp (-(κ * r))) :
    ∃ C' : ℝ, ∀ r : ℝ, 0 ≤ r → ‖q r‖ ≤ C' * Real.exp (-(κ * r)) := by
  obtain ⟨M, hM⟩ := (isCompact_Icc (a := 0) (b := b)).exists_bound_of_continuousOn hc
  refine ⟨(max M 0 + max C 0) * Real.exp (κ * b), fun r hr ↦ ?_⟩
  rcases le_total r b with h | h
  · calc ‖q r‖ ≤ max M 0 := (hM r ⟨hr, h⟩).trans (le_max_left _ _)
      _ ≤ max M 0 * Real.exp (κ * (b - r)) :=
          le_mul_of_one_le_right (le_max_right _ _) (Real.one_le_exp (by nlinarith))
      _ ≤ (max M 0 + max C 0) * Real.exp (κ * (b - r)) := by
          gcongr; exact le_add_of_nonneg_right (le_max_right _ _)
      _ = _ := by rw [mul_assoc, ← Real.exp_add]; congr 2; ring
  · have := h1 (r - b) (by linarith)
    rw [add_sub_cancel] at this
    calc ‖q r‖ ≤ C * Real.exp (-(κ * (r - b))) := this
      _ ≤ max C 0 * Real.exp (-(κ * (r - b))) := by gcongr; exact le_max_left _ _
      _ ≤ (max M 0 + max C 0) * Real.exp (-(κ * (r - b))) := by
          gcongr; exact le_add_of_nonneg_left (le_max_right _ _)
      _ = _ := by rw [mul_assoc, ← Real.exp_add]; congr 2; ring

/-- Segments on a line in `n76_o_U`. -/
lemma n76_o_segLine {f F : ℂ → ℂ} (hF : ∀ z ∈ n76_o_U, HasDerivAt F (f z) z)
    (hf : ∀ z ∈ n76_o_U, ContinuousAt f z) {g v : ℂ} (hl : ∀ r : ℝ, g + r * v ∈ n76_o_U)
    (t : ℝ) : segInt f g (g + t * v) = F (g + t * v) - F g :=
  n76_o_segInt hF hf fun s _ ↦ by
    rw [show g + (s : ℂ) * (g + t * v - g) = g + ((s * t : ℝ) : ℂ) * v by push_cast; ring]
    exact hl _

lemma n76_o_lineL {d : ℂ} (hd : d = n76_gp_eth ∨ d = -n76_gp_eth) (r : ℝ) :
    -(π / 6 : ℂ) + r * d ∈ n76_o_U := by
  have hpi := Real.pi_pos
  obtain ⟨c1, -, s1, -⟩ := n76_o_trig12
  have hre : 0 ≤ d.re / d.im := by
    rcases hd with rfl | rfl
    · rw [n76_o_e_re, n76_o_e_im]; positivity
    · rw [neg_re, neg_im, neg_div_neg_eq, n76_o_e_re, n76_o_e_im]; positivity
  have him : d.im ≠ 0 := by
    rcases hd with rfl | rfl
    · rw [n76_o_e_im]; linarith
    · rw [neg_im, n76_o_e_im]; linarith
  exact n76_o_line_U him hre (by simp; linarith) r

lemma n76_o_inv (p : ℂ) (s : ℝ) :
    (p + s * n76_nl_om).re - (p + s * n76_nl_om).im * (2 / 5) = p.re - p.im * (2 / 5) := by
  have h : n76_nl_om.re = 2 / 5 * n76_nl_om.im := by
    have := n76_o_om_k
    have hs : n76_nl_om.im ≠ 0 := by rw [n76_o_om_im]; linarith [n76_o_sin_pos]
    field_simp at this; linarith
  simp only [add_re, add_im, re_ofReal_mul, im_ofReal_mul, h]
  ring

lemma n76_o_lineO {d p : ℂ} (hd : d = n76_nl_om ∨ d = -n76_nl_om)
    (hX : p.re - p.im * (2 / 5) < 3 * π / 2) (r : ℝ) : p + r * d ∈ n76_o_U := by
  have hs : n76_nl_om.im ≠ 0 := by rw [n76_o_om_im]; linarith [n76_o_sin_pos]
  rcases hd with rfl | rfl
  · exact n76_o_line_U hs (by rw [n76_o_om_k]; norm_num) (by rw [n76_o_om_k]; exact hX) r
  · exact n76_o_line_U (by rw [neg_im]; exact neg_ne_zero.2 hs)
      (by rw [neg_re, neg_im, neg_div_neg_eq, n76_o_om_k]; norm_num)
      (by rw [neg_re, neg_im, neg_div_neg_eq, n76_o_om_k]; exact hX) r

/-- `P_± = x₀ + a_±e + b_±ω`. -/
lemma n76_o_PQ (hb : ‖n76_o_Pp + π / 2 - (1.929986432176 + 0.374690687491 * I)‖ ≤ 1e-6 ∧
      ‖n76_o_Pm + π / 2 - (0.151106926803 - 0.168042783355 * I)‖ ≤ 1e-6) :
    ∃ a₁ b₁ a₂ b₂ : ℝ, 0 < a₁ ∧ a₁ ≤ 1.2 ∧ 0 < b₁ ∧ a₂ < 0 ∧ -1.2 ≤ a₂ ∧ 0 < b₂ ∧
      n76_o_Pp = -(π / 6 : ℂ) + a₁ * n76_gp_eth + b₁ * n76_nl_om ∧
      n76_o_Pm = -(π / 6 : ℂ) + a₂ * n76_gp_eth + b₂ * n76_nl_om ∧
      (n76_o_Pp.re - n76_o_Pp.im * (2 / 5) < 3 * π / 2) ∧
      (n76_o_Pm.re - n76_o_Pm.im * (2 / 5) < 3 * π / 2) := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8⟩ := n76_o_coef hb
  refine ⟨_, _, _, _, h1, h2, h3, h4, h5, h6, ?_, ?_, h7, h8⟩
  · have := n76_o_decomp (n76_o_Pp + π / 6); linear_combination this
  · have := n76_o_decomp (n76_o_Pm + π / 6); linear_combination this

/-- `A_φ(ŵ) ≤ π/3 + 0.35` at the lower vertex `ŵ = π/3 + a₋e`. -/
lemma n76_o_AW {φ a : ℝ} (hsφ : 0.92847 ≤ Real.sin φ) (hcφ : 0 ≤ Real.cos φ) (ha : a < 0)
    (ha' : -1.2 ≤ a) :
    n52_rot_A φ (-(π / 6 : ℂ) + ((-a : ℝ) : ℂ) * (-n76_gp_eth) + π / 2) ≤ π / 3 + 0.35 := by
  obtain ⟨c1, -, s1, s2⟩ := n76_o_trig12
  have hre : (-(π / 6 : ℂ) + ((-a : ℝ) : ℂ) * (-n76_gp_eth) + π / 2).re =
      π / 3 + a * Real.cos (π / 12) := by
    simp only [add_re, neg_re, div_ofNat_re, ofReal_re, re_ofReal_mul, n76_o_e_re]; ring
  have him : (-(π / 6 : ℂ) + ((-a : ℝ) : ℂ) * (-n76_gp_eth) + π / 2).im =
      a * Real.sin (π / 12) := by
    simp only [add_im, neg_im, div_ofNat_im, ofReal_im, im_ofReal_mul, n76_o_e_im]; ring
  rw [n52_rot_A, hre, him]
  have hs : 0 < Real.sin φ := by linarith
  have h1 : a * Real.cos (π / 12) ≤ 0 :=
    mul_nonpos_of_nonpos_of_nonneg ha.le (by linarith)
  have h2 : -(a * Real.sin (π / 12)) ≤ 0.3143 := by nlinarith
  have h3 : 0 ≤ -(a * Real.sin (π / 12)) := by
    have := mul_nonpos_of_nonpos_of_nonneg ha.le (show 0 ≤ Real.sin (π / 12) by linarith)
    linarith
  have h4 : -(a * Real.sin (π / 12)) * Real.cos φ ≤ 0.3143 * 1 :=
    mul_le_mul h2 (Real.cos_le_one φ) hcφ (by norm_num)
  have h5 : -(a * Real.sin (π / 12) * Real.cos φ / Real.sin φ) ≤ 0.35 := by
    rw [← neg_div, div_le_iff₀ hs]; nlinarith
  linarith

/-- **Step 2 of the proof of Lemma P297**: moving `𝔏` to `ℭ`. -/
theorem n76_o_move (hb : ‖n76_o_Pp + π / 2 - (1.929986432176 + 0.374690687491 * I)‖ ≤ 1e-6 ∧
      ‖n76_o_Pm + π / 2 - (0.151106926803 - 0.168042783355 * I)‖ ≤ 1e-6)
    {ρ φ C₁ : ℝ} (hρ : 0 < ρ) (hφ1 : n76_nl_psi ≤ φ) (hφ2 : φ < π / 2)
    (hp : ∀ r : ℝ, 0 ≤ r → ‖n76_Mt (ρ * cexp (φ * I)) (n76_o_Pp + r * n76_nl_om)‖ ≤
      C₁ * Real.exp (-(0.01 / ρ * r)))
    (hm : ∀ r : ℝ, 0 ≤ r → ‖n76_Mt (ρ * cexp (φ * I)) (n76_o_Pm + r * (-n76_nl_om))‖ ≤
      C₁ * Real.exp (-(0.01 / ρ * r))) :
    ∫ l : ℝ, n76_M (ρ * cexp (φ * I)) (-(π / 6) + l * n76_gp_eth) * n76_gp_eth =
      (∫ y in (-n76_o_r0)..n76_o_r0, n76_Mt (ρ * cexp (φ * I)) (n76_o_lift y) *
          (deriv n75_c2_U ((y : ℂ) * n76_o_eps) * n76_o_eps)) +
        (∫ r in Ioi (0 : ℝ), n76_Mt (ρ * cexp (φ * I)) (n76_o_Pp + r * n76_nl_om) * n76_nl_om) -
        ∫ r in Ioi (0 : ℝ), n76_Mt (ρ * cexp (φ * I)) (n76_o_Pm + r * (-n76_nl_om)) *
          (-n76_nl_om) := by
  have hpi := Real.pi_pos
  have hψ := n76_nl_psi_ge
  have hψ2 := n76_nl_psi_lt
  have hψs : π / 4 < n76_nl_psi := by
    have h1 : Real.arctan 1 < Real.arctan (5 / 2) := Real.arctan_strictMono (by norm_num)
    rwa [Real.arctan_one] at h1
  have hφ0 : π / 12 ≤ φ := le_trans hψ hφ1
  have hc : 0 < Real.cos φ := Real.cos_pos_of_mem_Ioo ⟨by linarith, hφ2⟩
  have hsφ : 0 < Real.sin φ := Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)
  set τ : ℂ := ρ * cexp (φ * I) with hτ
  set f : ℂ → ℂ := n76_Mt τ with hfdef
  have hdf : ∀ z ∈ n76_o_U, DifferentiableAt ℂ f z := fun z hz ↦ n76_o_Mt_an hρ hφ0 hφ2 hz
  have hcf : ∀ z ∈ n76_o_U, ContinuousAt f z := fun z hz ↦ (hdf z hz).continuousAt
  obtain ⟨F, hF⟩ := n76_o_prim hρ hφ0 hφ2
  have hseg := fun {g v : ℂ} (hl : ∀ r : ℝ, g + r * v ∈ n76_o_U) (t : ℝ) ↦
    n76_o_segLine hF hcf hl t
  obtain ⟨a₁, b₁, a₂, b₂, ha1, ha1', hb1, ha2, ha2', hb2, hPp, hPm, hX1, hX2⟩ := n76_o_PQ hb
  obtain ⟨c1, -, s1, s2⟩ := n76_o_trig12
  have hκ : (0 : ℝ) < 0.01 / ρ := by positivity
  have hC1 : 0 ≤ C₁ := by
    have := (norm_nonneg _).trans (hp 0 le_rfl); simpa using this
  obtain ⟨K, hK, hL⟩ := n76_o_Lbd hρ hφ0 hφ2
  have hLb : ∀ l : ℝ, ‖f (-(π / 6) + l * n76_gp_eth)‖ ≤ K * Real.exp (-(0.01 / ρ * |l|)) := by
    intro l
    refine (hL l).trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_) hK)
    have : 0.01 / ρ * |l| ≤ 0.05 / ρ * |l| := by
      gcongr; norm_num
    linarith
  have hne : ‖n76_gp_eth‖ = 1 := norm_exp_ofReal_mul_I _
  have hno : ‖n76_nl_om‖ = 1 := n76_nl_norm_om
  have hlE := n76_o_lineL (d := n76_gp_eth) (Or.inl rfl)
  have hlmE := n76_o_lineL (d := -n76_gp_eth) (Or.inr rfl)
  have hlP := n76_o_lineO (d := n76_nl_om) (Or.inl rfl) hX1
  have hlM := n76_o_lineO (d := -n76_nl_om) (Or.inr rfl) hX2
  -- the vertices
  have hVP : -(π / 6 : ℂ) + (a₁ : ℂ) * n76_gp_eth + (b₁ : ℂ) * n76_nl_om = n76_o_Pp := hPp.symm
  have hX1' : (-(π / 6 : ℂ) + (a₁ : ℂ) * n76_gp_eth).re -
      (-(π / 6 : ℂ) + (a₁ : ℂ) * n76_gp_eth).im * (2 / 5) <
      3 * π / 2 := by
    have := n76_o_inv (-(π / 6 : ℂ) + (a₁ : ℂ) * n76_gp_eth) b₁
    rw [hVP] at this; linarith
  have hlV := n76_o_lineO (d := n76_nl_om) (Or.inl rfl) hX1'
  have hWP : n76_o_Pm + (b₂ : ℂ) * (-n76_nl_om) =
      -(π / 6 : ℂ) + ((-a₂ : ℝ) : ℂ) * (-n76_gp_eth) := by
    rw [hPm]; push_cast; ring
  -- ### the lifts
  have hlift : (∫ y in (-n76_o_r0)..n76_o_r0, f (n76_o_lift y) *
      (deriv n75_c2_U ((y : ℂ) * n76_o_eps) * n76_o_eps)) = F n76_o_Pp - F n76_o_Pm := by
    have hmem : ∀ y ∈ [[-n76_o_r0, n76_o_r0]], |y| ≤ n76_o_r0 := fun y hy ↦ by
      rw [uIcc_of_le (by linarith [n76_o_r0_pos])] at hy; exact abs_le.2 hy
    have hU : ∀ y ∈ [[-n76_o_r0, n76_o_r0]], n76_o_lift y ∈ n76_o_U := fun y hy ↦ by
      have hW := n76_o_lift_W (hmem y hy)
      left
      have := (abs_lt.1 (show |(n76_o_lift y + π / 2).re - π| < π from hW)).2
      simp only [add_re, div_ofNat_re, ofReal_re] at this
      linarith
    have hd : ∀ y ∈ [[-n76_o_r0, n76_o_r0]], HasDerivAt (fun y : ℝ ↦ n76_o_lift y)
        (deriv n75_c2_U ((y : ℂ) * n76_o_eps) * n76_o_eps) y := fun y hy ↦ by
      have hb' := n76_o_mem_ball (hmem y hy)
      have hu := (n75_c2_U_diff.differentiableAt (isOpen_ball.mem_nhds hb')).hasDerivAt
      have h2 : HasDerivAt (fun s : ℂ ↦ s * n76_o_eps) n76_o_eps (y : ℂ) := by
        simpa using (hasDerivAt_id (y : ℂ)).mul_const n76_o_eps
      exact (hu.comp (y : ℂ) h2).comp_ofReal
    have hdc : ∀ y ∈ [[-n76_o_r0, n76_o_r0]],
        ContinuousAt (fun y : ℝ ↦ deriv n75_c2_U ((y : ℂ) * n76_o_eps)) y := fun y hy ↦ by
      have hb' := n76_o_mem_ball (hmem y hy)
      have := ((n75_c2_U_diff.deriv isOpen_ball).differentiableAt
        (isOpen_ball.mem_nhds hb')).continuousAt
      exact this.comp (f := fun y : ℝ ↦ (y : ℂ) * n76_o_eps) (by fun_prop)
    have := integral_eq_prim_sub hF (z := fun y : ℝ ↦ n76_o_lift y) hd hU
      (fun y hy ↦ (((hcf _ (hU y hy)).comp (x := y) (f := fun y : ℝ ↦ n76_o_lift y)
        (hd y hy).continuousAt).mul ((hdc y hy).mul continuousAt_const)).continuousWithinAt)
    simpa [n76_o_Pp, n76_o_Pm] using this
  -- ### the upper half of `𝔏`
  have hiU : IntegrableOn (fun r : ℝ ↦ f (-(π / 6 : ℂ) + r * n76_gp_eth) * n76_gp_eth) (Ioi 0) :=
    integrableOn_ray_of_bound_exp (r₀ := 0) (fun r _ ↦ hcf _ (hlE r)) hκ fun r hr ↦ by
      have := hLb r; rwa [abs_of_nonneg hr] at this
  obtain ⟨-, hsU⟩ := ray_integral_shift (g := -(π / 6 : ℂ)) (v := n76_gp_eth) a₁
    (fun r ↦ hcf _ (hlE r)) hiU
  -- the sector at `v`
  have hvim : 0 < (-(π / 6 : ℂ) + (a₁ : ℂ) * n76_gp_eth).im := by
    simp only [add_im, neg_im, div_ofNat_im, ofReal_im, im_ofReal_mul, n76_o_e_im]
    simp only [neg_zero, zero_div, zero_add]; exact mul_pos ha1 (by linarith)
  obtain ⟨A₁, B₁, -, hB₁, hgr₁⟩ := n76_o_growth_up hρ hφ0 hφ2 hvim
  have hsecU : ∀ r : ℝ, 0 ≤ r → ∀ θ ∈ Icc (π / 12) (π / 12 + (n76_nl_psi - π / 12)),
      (-(π / 6 : ℂ) + (a₁ : ℂ) * n76_gp_eth).im ≤
        (-(π / 6 : ℂ) + (a₁ : ℂ) * n76_gp_eth + r * cexp (θ * I)).im := by
    intro r hr θ hθ
    simp only [add_im, im_ofReal_mul, exp_ofReal_mul_I_im]
    have : 0 ≤ Real.sin θ := Real.sin_nonneg_of_nonneg_of_le_pi (by linarith [hθ.1])
      (by linarith [hθ.2])
    have := mul_nonneg hr this
    linarith
  obtain ⟨C₂, hC₂⟩ := n76_o_shiftb (b := b₁) (q := fun r : ℝ ↦
      f (-(π / 6 : ℂ) + (a₁ : ℂ) * n76_gp_eth + r * n76_nl_om)) (C := C₁) (κ := 0.01 / ρ)
    (fun r _ ↦ ((hcf _ (hlV r)).comp (x := r)
      (f := fun r : ℝ ↦ -(π / 6 : ℂ) + (a₁ : ℂ) * n76_gp_eth + r * n76_nl_om)
      (by fun_prop)).continuousWithinAt) hκ.le
    (fun r hr ↦ by
      rw [show -(π / 6 : ℂ) + (a₁ : ℂ) * n76_gp_eth + ((b₁ + r : ℝ) : ℂ) * n76_nl_om =
        -(π / 6 : ℂ) + (a₁ : ℂ) * n76_gp_eth + (b₁ : ℂ) * n76_nl_om + r * n76_nl_om by
          push_cast; ring, hVP]
      exact hp r hr)
  have heα : cexp (((π / 12 : ℝ) : ℂ) * I) = n76_gp_eth := rfl
  have heβ : cexp (((π / 12 + (n76_nl_psi - π / 12) : ℝ) : ℂ) * I) = n76_nl_om := by
    rw [n76_nl_om]; congr 2; push_cast; ring
  obtain ⟨-, hiV, hrU⟩ := ray_rotate_of_rays (f := f) (g := -(π / 6 : ℂ) + (a₁ : ℂ) * n76_gp_eth)
    (α := π / 12) (β := n76_nl_psi - π / 12) (C := max (max K C₂) 0) (κ := 0.01 / ρ)
    (by linarith) (by linarith) hκ hB₁
    (fun r hr θ hθ ↦ hdf _ (Or.inr (hvim.trans_le (hsecU r hr θ hθ))))
    (fun r hr θ hθ ↦ hgr₁ _ (hsecU r hr θ hθ))
    (fun r hr ↦ by
      rw [heα, add_assoc, ← add_mul, ← ofReal_add]
      refine (hLb _).trans (mul_le_mul (le_trans (le_max_left _ _) (le_max_left _ _))
        (Real.exp_le_exp.2 ?_) (Real.exp_pos _).le (le_max_right _ _))
      rw [abs_of_nonneg (by linarith)]
      have : 0.01 / ρ * r ≤ 0.01 / ρ * (a₁ + r) := by gcongr; linarith
      linarith)
    (fun r hr ↦ by
      rw [heβ]
      exact (hC₂ r hr).trans (mul_le_mul_of_nonneg_right
        (le_trans (le_max_right _ _) (le_max_left _ _)) (Real.exp_pos _).le))
  rw [heα, heβ] at hrU
  rw [heβ] at hiV
  obtain ⟨-, hsV⟩ := ray_integral_shift (g := -(π / 6 : ℂ) + (a₁ : ℂ) * n76_gp_eth)
    (v := n76_nl_om) b₁
    (fun r ↦ hcf _ (hlV r)) hiV
  rw [hVP] at hsV
  -- ### the lower half of `𝔏`
  have hiL : IntegrableOn (fun r : ℝ ↦ f (-(π / 6 : ℂ) + r * (-n76_gp_eth)) * (-n76_gp_eth))
      (Ioi 0) :=
    integrableOn_ray_of_bound_exp (r₀ := 0) (fun r _ ↦ hcf _ (hlmE r)) hκ fun r hr ↦ by
      have := hLb (-r)
      rw [abs_neg, abs_of_nonneg hr] at this
      rwa [show -(π / 6 : ℂ) + (r : ℂ) * (-n76_gp_eth) =
          -(π / 6 : ℂ) + ((-r : ℝ) : ℂ) * n76_gp_eth by
        push_cast; ring]
  obtain ⟨-, hsL⟩ := ray_integral_shift (g := -(π / 6 : ℂ)) (v := -n76_gp_eth) (-a₂)
    (fun r ↦ hcf _ (hlmE r)) hiL
  have hiM : IntegrableOn (fun r : ℝ ↦ f (n76_o_Pm + r * (-n76_nl_om)) * (-n76_nl_om)) (Ioi 0) :=
    integrableOn_ray_of_bound_exp (r₀ := 0) (fun r _ ↦ hcf _ (hlM r)) hκ fun r hr ↦ hm r hr
  obtain ⟨-, hsM⟩ := ray_integral_shift (g := n76_o_Pm) (v := -n76_nl_om) b₂
    (fun r ↦ hcf _ (hlM r)) hiM
  rw [hWP] at hsM
  -- the sector at `w`
  set W : ℂ := -(π / 6 : ℂ) + ((-a₂ : ℝ) : ℂ) * (-n76_gp_eth) with hWdef
  have hWre : W.re = -(π / 6) + a₂ * Real.cos (π / 12) := by
    simp only [W, add_re, neg_re, div_ofNat_re, ofReal_re, re_ofReal_mul, n76_o_e_re]; ring
  have hWim : W.im = a₂ * Real.sin (π / 12) := by
    simp only [W, add_im, neg_im, div_ofNat_im, ofReal_im, im_ofReal_mul, n76_o_e_im]; ring
  have hcosθ : ∀ θ ∈ Icc (π + π / 12) (π + π / 12 + (n76_nl_psi - π / 12)),
      Real.cos θ ≤ 0 := fun θ hθ ↦
    Real.cos_nonpos_of_pi_div_two_le_of_le (by linarith [hθ.1]) (by linarith [hθ.2])
  have hsecL : ∀ r : ℝ, 0 ≤ r → ∀ θ ∈ Icc (π + π / 12) (π + π / 12 + (n76_nl_psi - π / 12)),
      (W + r * cexp (θ * I)).re ≤ W.re := by
    intro r hr θ hθ
    rw [add_re, re_ofReal_mul, exp_ofReal_mul_I_re]
    have := mul_nonpos_of_nonneg_of_nonpos hr (hcosθ θ hθ)
    linarith
  have hWU : W.re < 3 * π / 2 := by
    rw [hWre]
    have := mul_nonpos_of_nonpos_of_nonneg ha2.le (show 0 ≤ Real.cos (π / 12) by linarith)
    linarith
  obtain ⟨A₂, B₂, -, hB₂, hgr₂⟩ := n76_lp_growth hρ hφ0 hφ2
  have hsψ : 0.92847 ≤ Real.sin φ := le_trans n76_nl_sin_psi
    (Real.sin_le_sin_of_le_of_le_pi_div_two (by linarith) hφ2.le hφ1)
  have hAW : ∀ r : ℝ, 0 ≤ r → ∀ θ ∈ Icc (π + π / 12) (π + π / 12 + (n76_nl_psi - π / 12)),
      n52_rot_A φ (W + r * cexp (θ * I) + π / 2) ≤ 5 * π / 3 := by
    intro r hr θ hθ
    rw [show W + r * cexp (θ * I) + π / 2 = (W + π / 2) + r * cexp (θ * I) by ring,
      n76_lp_A_polar hsφ]
    have hs1 : 0 ≤ Real.sin (θ - φ) := Real.sin_nonneg_of_nonneg_of_le_pi
      (by linarith [hθ.1]) (by linarith [hθ.2])
    have hs2 : Real.sin (φ - θ) / Real.sin φ ≤ 0 := by
      rw [show φ - θ = -(θ - φ) by ring, Real.sin_neg]
      exact div_nonpos_of_nonpos_of_nonneg (by linarith) hsφ.le
    have h3 : r * (Real.sin (φ - θ) / Real.sin φ) ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hr hs2
    have h4 : n52_rot_A φ (W + π / 2) ≤ π / 3 + 0.35 := n76_o_AW hsψ hc.le ha2 ha2'
    linarith [Real.pi_gt_three]
  have hmeα : cexp (((π + π / 12 : ℝ) : ℂ) * I) = -n76_gp_eth := by
    rw [show ((π + π / 12 : ℝ) : ℂ) * I = ((π / 12 : ℝ) : ℂ) * I + π * I by push_cast; ring,
      Complex.exp_add, Complex.exp_pi_mul_I]; simp [n76_gp_eth]
  have hmeβ : cexp (((π + π / 12 + (n76_nl_psi - π / 12) : ℝ) : ℂ) * I) = -n76_nl_om := by
    rw [show ((π + π / 12 + (n76_nl_psi - π / 12) : ℝ) : ℂ) * I = (n76_nl_psi : ℂ) * I + π * I by
      push_cast; ring, Complex.exp_add, Complex.exp_pi_mul_I]; simp [n76_nl_om]
  obtain ⟨-, -, hrL⟩ := ray_rotate_of_rays (f := f) (g := W)
    (α := π + π / 12) (β := n76_nl_psi - π / 12) (C := max K C₁) (κ := 0.01 / ρ)
    (by linarith) (by linarith) hκ hB₂
    (fun r hr θ hθ ↦ hdf _ (Or.inl ((hsecL r hr θ hθ).trans_lt hWU)))
    (fun r hr θ hθ ↦ hgr₂ _ (hAW r hr θ hθ))
    (fun r hr ↦ by
      rw [hmeα, show W + (r : ℂ) * (-n76_gp_eth) = -(π / 6 : ℂ) + ((a₂ - r : ℝ) : ℂ) * n76_gp_eth by
        simp only [W]; push_cast; ring]
      refine (hLb _).trans (mul_le_mul (le_max_left _ _) (Real.exp_le_exp.2 ?_)
        (Real.exp_pos _).le (le_max_of_le_left hK))
      rw [abs_of_neg (by linarith)]
      have : 0.01 / ρ * r ≤ 0.01 / ρ * (-(a₂ - r)) := by gcongr; linarith
      linarith)
    (fun r hr ↦ by
      rw [hmeβ, ← hWP, add_assoc, ← add_mul, ← ofReal_add]
      refine (hm _ (by linarith)).trans (mul_le_mul (le_max_right _ _) (Real.exp_le_exp.2 ?_)
        (Real.exp_pos _).le (le_max_of_le_left hK))
      have : 0.01 / ρ * r ≤ 0.01 / ρ * (b₂ + r) := by gcongr; linarith
      linarith)
  rw [hmeα, hmeβ] at hrL
  -- ### the whole line
  have hint : Integrable (fun l : ℝ ↦ f (-(π / 6 : ℂ) + l * n76_gp_eth) * n76_gp_eth) := by
    refine integrable_of_bound_exp_abs (continuous_iff_continuousAt.2 fun l ↦
      ((hcf _ (hlE l)).comp (x := l) (f := fun l : ℝ ↦ -(π / 6 : ℂ) + l * n76_gp_eth)
        (by fun_prop)).mul
        continuousAt_const) hκ (C := K) (R₀ := 0) fun l _ ↦ ?_
    rw [norm_mul, hne, mul_one]; exact hLb l
  have hae : (fun l : ℝ ↦ n76_M τ (-(π / 6) + l * n76_gp_eth) * n76_gp_eth) =ᵐ[volume]
      fun l : ℝ ↦ f (-(π / 6 : ℂ) + l * n76_gp_eth) * n76_gp_eth := by
    filter_upwards [(n76_lp_count hρ hc).ae_notMem volume] with l hl
    rw [← n76_lp_Mt_eq hρ hc hl]
  rw [integral_congr_ae hae,
    ← intervalIntegral.integral_Iic_add_Ioi (b := 0) hint.integrableOn hint.integrableOn,
    setIntegral_Iic_eq_comp_sub]
  have hneg : ∫ r in Ioi (0 : ℝ), f (-(π / 6 : ℂ) + ((0 - r : ℝ) : ℂ) * n76_gp_eth) * n76_gp_eth =
      -∫ r in Ioi (0 : ℝ), f (-(π / 6 : ℂ) + r * (-n76_gp_eth)) * (-n76_gp_eth) := by
    rw [← integral_neg]
    refine integral_congr_ae (ae_of_all _ fun r ↦ ?_)
    simp only
    rw [show -(π / 6 : ℂ) + ((0 - r : ℝ) : ℂ) * n76_gp_eth = -(π / 6 : ℂ) + r * (-n76_gp_eth) by
      push_cast; ring]
    ring
  have sV : segInt f (-(π / 6 : ℂ) + (a₁ : ℂ) * n76_gp_eth) n76_o_Pp =
      F n76_o_Pp - F (-(π / 6 : ℂ) + (a₁ : ℂ) * n76_gp_eth) := by
    have := hseg hlV b₁; rwa [hVP] at this
  have sM : segInt f n76_o_Pm W = F W - F n76_o_Pm := by
    have := hseg hlM b₂; rwa [hWP] at this
  rw [hneg, hsL, hrL, hsU, hrU, hsV, hlift, hseg hlE, hseg hlmE, sV, hsM, sM]
  simp only [hWdef]
  ring

end MockTheta.N76
