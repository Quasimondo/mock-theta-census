module

public import MockTheta.N76LP294a
public import MockTheta.N76GP291
import Mathlib.Tactic

/-!
# v228 Lemma P294: from `H` to `𝔏`

Setting of `MockTheta.N76LP294a`: `τ = ρe^{iφ}`, `0 < ρ ≤ 1/2`, `π/12 ≤ φ < π/2`, `θ = π/12`,
`e = e^{iθ}`, `𝔏 = {−π/6 + λe}`, `P` the crossing point of `H` and `𝔏`.

* `n76_lp_growth`: `‖n76_Mt(u)‖ ≤ A·e^{B(1+‖u‖)²}` where `A_φ(û) ≤ 5π/3` (`n76_gc_Fgrowth` for
  the filled-in `𝔑` times `|z̃₀| ≤ e^{π|û|/ρ}`).
* `n76_lp_S2`: Phragmén–Lindelöf (`QSeries.Analytic.sector_phragmen`, opening `θ = π/12`, order
  `2 < 12`) for `n76_Mt(u)·exp(κ(P − u)e^{−iθ/2})` on `Σ₂ = P − ℝ₊ − ℝ₊e`, with the boundary
  bounds `n76_lp_Hleft` (left half of `H`) and `n76_lp_Lbound` (lower half of `𝔏`).
* `n76_P294`: the two sectors are crossed with `QSeries.Analytic.ray_rotate_of_sector_bound_exp`.
-/

@[expose] public section

open Complex MeasureTheory Set Filter Topology
open scoped Real

noncomputable section

namespace MockTheta.N76

open MockTheta.V210 MockTheta.N48 MockTheta.N52 MockTheta.N69 MockTheta.V189 QSeries.Analytic

/-! ### Growth of `n76_Mt` -/

/-- **Growth of `n76_Mt`**: `‖n76_Mt(u)‖ ≤ A·e^{B(1+‖u‖)²}` where `A_φ(û) ≤ 5π/3`. -/
theorem n76_lp_growth {ρ φ : ℝ} (hρ : 0 < ρ) (hφ1 : π / 12 ≤ φ) (hφ2 : φ < π / 2) :
    ∃ A B : ℝ, 0 ≤ A ∧ 0 ≤ B ∧ ∀ u : ℂ, n52_rot_A φ (u + π / 2) ≤ 5 * π / 3 →
      ‖n76_Mt (ρ * cexp (φ * I)) u‖ ≤ A * Real.exp (B * (1 + ‖u‖) ^ 2) := by
  have hpi := Real.pi_pos
  have hc : 0 < Real.cos φ := Real.cos_pos_of_mem_Ioo ⟨by linarith, hφ2⟩
  have hs : 0 < Real.sin φ := Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)
  obtain ⟨A, B, hA, hB, hg⟩ := n76_gc_Fgrowth hρ hc hs rfl (n76_ia_hyp hρ hφ2 hφ1).1
    (n76_ia_hyp hρ hφ2 hφ1).2
  refine ⟨A, B + 2 * π / ρ, hA, by positivity, fun u hu ↦ ?_⟩
  have hz : ‖n76_zt (ρ * cexp (φ * I)) u‖ ≤ Real.exp (2 * π / ρ * (1 + ‖u‖) ^ 2) := by
    rw [n76_zt, norm_exp]
    refine Real.exp_le_exp.2 ?_
    rw [show -(↑π * (u + ↑π / 2)) / (ρ * cexp (φ * I)) =
      ((-π : ℝ) : ℂ) * ((u + π / 2) / (ρ * cexp (φ * I))) by push_cast; ring, re_ofReal_mul]
    have h1 := n76_gc_abs_re_div hρ (φ := φ) rfl (u + π / 2)
    have h2 : ‖u + π / 2‖ ≤ 2 * (1 + ‖u‖) := by
      refine (norm_add_le _ _).trans ?_
      rw [norm_div, Complex.norm_real, Real.norm_of_nonneg hpi.le]
      simp only [Complex.norm_ofNat]; linarith [Real.pi_lt_four, norm_nonneg u]
    have h3 : 1 + ‖u‖ ≤ (1 + ‖u‖) ^ 2 := by nlinarith [norm_nonneg u]
    have h4 : ‖u + π / 2‖ / ρ ≤ 2 * (1 + ‖u‖) ^ 2 / ρ := by gcongr; linarith
    have h5 : -π * ((u + ↑π / 2) / (ρ * cexp (φ * I))).re ≤ π * (‖u + π / 2‖ / ρ) := by
      nlinarith [neg_abs_le ((u + ↑π / 2) / (ρ * cexp (φ * I))).re]
    calc -π * ((u + ↑π / 2) / (ρ * cexp (φ * I))).re ≤ π * (‖u + π / 2‖ / ρ) := h5
      _ ≤ π * (2 * (1 + ‖u‖) ^ 2 / ρ) := by gcongr
      _ = _ := by ring
  rw [n76_Mt, norm_mul]
  calc ‖n76_zt (ρ * cexp (φ * I)) u‖ * ‖n76_Nt (ρ * cexp (φ * I)) u‖
      ≤ Real.exp (2 * π / ρ * (1 + ‖u‖) ^ 2) * (A * Real.exp (B * (1 + ‖u‖) ^ 2)) := by
        gcongr; exact hg u hu
    _ = _ := by rw [add_mul, Real.exp_add]; ring

/-! ### Points of the two sectors -/

lemma n76_lp_pt (ρ φ a c : ℝ) : n76_lp_P ρ φ + a * 1 + c * n76_gp_eth =
    ((-(π / 6) + a : ℝ) : ℂ) + ((n76_lp_lP ρ φ + c : ℝ) : ℂ) * cexp (((π / 12 : ℝ) : ℂ) * I) := by
  rw [n76_lp_P, n76_lp_eth]; push_cast; ring

lemma n76_lp_pt_im (ρ φ a c : ℝ) : (n76_lp_P ρ φ + a * 1 + c * n76_gp_eth).im =
    (n76_lp_lP ρ φ + c) * Real.sin (π / 12) := by
  rw [n76_lp_pt, n76_gc_xy_im]

lemma n76_lp_pt_pos {ρ φ : ℝ} (hρ : 0 < ρ) (hc : 0 < Real.cos φ) (a : ℝ) {c : ℝ} (hc0 : 0 ≤ c) :
    0 < (n76_lp_P ρ φ + a * 1 + c * n76_gp_eth).im := by
  rw [n76_lp_pt_im]
  have := n76_lp_sin12
  have h1 := n76_lp_lP_sin ρ φ
  have h2 : 0 < n76_lp_lP ρ φ := by rw [n76_lp_lP]; positivity
  positivity

lemma n76_lp_pt2 (ρ φ a c : ℝ) : n76_lp_P ρ φ + a * (-1) + c * (-n76_gp_eth) + π / 2 =
    ((π / 3 - a : ℝ) : ℂ) + ((n76_lp_lP ρ φ - c : ℝ) : ℂ) * cexp (((π / 12 : ℝ) : ℂ) * I) := by
  rw [n76_lp_P, n76_lp_eth]; push_cast; ring

lemma n76_lp_A_pt2 (ρ φ a c : ℝ) :
    n52_rot_A (π / 12) (n76_lp_P ρ φ + a * (-1) + c * (-n76_gp_eth) + π / 2) = π / 3 - a := by
  rw [n76_lp_pt2, n76_gc_A_xy n76_lp_sin12]

/-- The zeros of `(z; Q)_∞` on `𝔏` form a countable set. -/
lemma n76_lp_count {ρ φ : ℝ} (hρ : 0 < ρ) (hc : 0 < Real.cos φ) :
    {l : ℝ | qPochhammerInf (I * cexp (I * (-(π / 6) + l * n76_gp_eth)))
      (cexp (-2 * (ρ * cexp (φ * I)))) = 0}.Countable := by
  set τ : ℂ := ρ * cexp (φ * I) with hτ
  have hτr : 0 < τ.re := by rw [n76_gc_tau_re hτ]; positivity
  refine (Set.countable_range (fun p : ℤ × ℕ ↦
    ((2 * π * p.1 - 2 * p.2 * τ * I - π / 3) / n76_gp_eth).re)).mono ?_
  intro l hl
  obtain ⟨i, hi⟩ := (qPochhammerInf_eq_zero_iff _ (n76_norm_Q hτr)).1 hl
  rw [n76_gc_zQn] at hi
  obtain ⟨n, hn⟩ := Complex.exp_eq_one_iff.1 hi
  refine ⟨(n, i), ?_⟩
  have he : n76_gp_eth ≠ 0 := Complex.exp_ne_zero _
  have h1 : (l : ℂ) = (2 * π * n - 2 * i * τ * I - π / 3) / n76_gp_eth := by
    rw [eq_div_iff he]
    apply mul_left_cancel₀ I_ne_zero
    linear_combination hn
  simp only
  rw [← h1, ofReal_re]

/-! ### Phragmén–Lindelöf on `Σ₂` -/

-- the proof is long (many local bounds); the default limit is exceeded
set_option maxHeartbeats 400000 in
/-- **`Σ₂`**: `‖n76_Mt(P − a − ce)‖ ≤ C·e^{−κ(a+c)}` for `a, c ≥ 0` (Phragmén–Lindelöf). -/
theorem n76_lp_S2 {ρ φ : ℝ} (hρ : 0 < ρ) (hρ2 : ρ ≤ 1 / 2) (hφ1 : π / 12 ≤ φ)
    (hφ2 : φ < π / 2) :
    ∃ C κ : ℝ, 0 < κ ∧ ∀ a c : ℝ, 0 ≤ a → 0 ≤ c →
      ‖n76_Mt (ρ * cexp (φ * I)) (n76_lp_P ρ φ + a * (-1) + c * (-n76_gp_eth))‖ ≤
        C * Real.exp (-(κ * (a + c))) := by
  set τ : ℂ := ρ * cexp (φ * I) with hτ
  have hpi := Real.pi_pos
  have hφ0 : 0 < φ := by linarith
  have hs : 0 < Real.sin φ := Real.sin_pos_of_pos_of_lt_pi hφ0 (by linarith)
  have hc : 0 < Real.cos φ := Real.cos_pos_of_mem_Ioo ⟨by linarith, hφ2⟩
  have hs12 := n76_lp_sin12
  have hc12 := n76_lp_cos12
  set θ : ℝ := π / 12 with hθ
  have hθ0 : 0 < θ := by positivity
  set P := n76_lp_P ρ φ
  set e := cexp ((θ : ℂ) * I)
  have he : n76_gp_eth = e := rfl
  set lP := n76_lp_lP ρ φ
  have hlP1 := n76_lp_lP_le (φ := φ) hρ hρ2
  have hlP0 := n76_lp_lP_nonneg hρ hc
  obtain ⟨CH, hCH⟩ := n76_lp_Hleft hρ hρ2 hφ1 hφ2
  have hCH0 : 0 ≤ CH := by
    have := (norm_nonneg _).trans (hCH 0 le_rfl); simpa using this
  obtain ⟨KL, hKL0, hKL⟩ := n76_lp_Lbound hρ hφ1 hφ2
  obtain ⟨A, B, hA, hB, hgr⟩ := n76_lp_growth hρ hφ1 hφ2
  have hMG := n76_lp_MG hρ hφ1 hφ2
  set κ := min 1 (0.05 / ρ)
  have hκ : 0 < κ := lt_min one_pos (by positivity)
  have hκ1 : κ ≤ 1 := min_le_left _ _
  have hκ2 : κ ≤ 0.05 / ρ := min_le_right _ _
  set Cb := max (max CH (KL * Real.exp (0.05 / ρ * lP))) 0
  set F := n76_Mt τ
  set fac : ℂ → ℂ := fun u ↦ cexp (κ * ((P - u) * cexp (-(((θ / 2 : ℝ) : ℂ) * I))))
  set g : ℂ → ℂ := fun u ↦ F u * fac u
  have hfac : ∀ r ϑ : ℝ, ‖fac (P + r * cexp (ϑ * I))‖ =
      Real.exp (-(κ * (r * Real.cos (ϑ - θ / 2)))) := by
    intro r ϑ; simp only [fac]; rw [norm_exp, re_ofReal_mul, n76_gc_fac_re]; ring_nf
  have hPhat : P + π / 2 = ((π / 3 : ℝ) : ℂ) + (lP : ℂ) * e := by
    simp only [P, n76_lp_P, he, lP]; push_cast; ring
  have hApol : ∀ ψ : ℝ, 0 < Real.sin ψ → ∀ r ϑ : ℝ,
      n52_rot_A ψ (P + r * cexp (ϑ * I) + π / 2) =
        π / 3 + lP * (Real.sin (ψ - θ) / Real.sin ψ) + r * (Real.sin (ψ - ϑ) / Real.sin ψ) := by
    intro ψ hψ r ϑ
    rw [show P + r * cexp (ϑ * I) + π / 2 = ((π / 3 : ℝ) : ℂ) + (lP : ℂ) * e + r * cexp (ϑ * I) by
      rw [← hPhat]; ring, n76_lp_A_polar hψ, n76_lp_A_polar hψ]
    simp [n52_rot_A]
  have hsin : ∀ ψ ϑ : ℝ, ψ ≤ π → 0 ≤ ψ - θ → ϑ ∈ Icc π (π + θ) → Real.sin (ψ - ϑ) ≤ 0 :=
    fun ψ ϑ h1 h2 hϑ ↦ Real.sin_nonpos_of_nonpos_of_neg_pi_le (by linarith [hϑ.1])
      (by linarith [hϑ.2])
  have hAle : ∀ r : ℝ, 0 ≤ r → ∀ ϑ ∈ Icc π (π + θ),
      n52_rot_A φ (P + r * cexp (ϑ * I) + π / 2) ≤ 5 * π / 3 := by
    intro r hr ϑ hϑ
    rw [hApol φ hs]
    have h1 : r * (Real.sin (φ - ϑ) / Real.sin φ) ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos hr
        (div_nonpos_of_nonpos_of_nonneg (hsin φ ϑ (by linarith) (by linarith) hϑ) hs.le)
    have h2 : Real.sin (φ - θ) / Real.sin φ ≤ 1 := by
      rw [div_le_one hs]
      exact Real.sin_le_sin_of_le_of_le_pi_div_two (by linarith) (by linarith) (by linarith)
    have h3 : lP * (Real.sin (φ - θ) / Real.sin φ) ≤ 1 := by
      calc lP * (Real.sin (φ - θ) / Real.sin φ) ≤ 1 * 1 := by
            refine mul_le_mul hlP1 h2 (div_nonneg (Real.sin_nonneg_of_nonneg_of_le_pi
              (by linarith) (by linarith)) hs.le) zero_le_one
        _ = 1 := one_mul 1
    linarith [Real.pi_gt_three]
  have hAθ : ∀ r : ℝ, 0 ≤ r → ∀ ϑ ∈ Icc π (π + θ),
      n52_rot_A θ (P + r * cexp (ϑ * I) + π / 2) < 2 * π := by
    intro r hr ϑ hϑ
    rw [hApol θ hs12, sub_self, Real.sin_zero, zero_div, mul_zero, add_zero]
    have h1 : r * (Real.sin (θ - ϑ) / Real.sin θ) ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos hr
        (div_nonpos_of_nonpos_of_nonneg (hsin θ ϑ (by linarith) (by linarith) hϑ) hs12.le)
    linarith
  have hdiff : ∀ r : ℝ, 0 ≤ r → ∀ ϑ ∈ Icc π (π + θ),
      DifferentiableAt ℂ g (P + r * cexp (ϑ * I)) := by
    intro r hr ϑ hϑ
    have h1 : DifferentiableAt ℂ F (P + r * cexp (ϑ * I)) :=
      (n76_lp_Mt_diffOn hρ hφ1 hφ2).differentiableAt (n76_lp_isOpen.mem_nhds (hAθ r hr ϑ hϑ))
    exact h1.mul (by simp only [fac]; fun_prop)
  have hgrow : ∀ r : ℝ, 0 < r → ∀ ϑ ∈ Icc π (π + θ),
      ‖g (P + r * cexp (ϑ * I))‖ ≤ A * Real.exp (2 * B * (1 + ‖P‖) ^ 2 + κ) *
        Real.exp ((2 * B + κ) * r ^ (2 : ℝ)) := by
    intro r hr ϑ hϑ
    rw [Real.rpow_two]
    simp only [g]
    rw [norm_mul, hfac]
    have hnu : ‖P + r * cexp (ϑ * I)‖ ≤ ‖P‖ + r := by
      refine (norm_add_le _ _).trans ?_
      rw [norm_mul, norm_exp_ofReal_mul_I, Complex.norm_real, Real.norm_of_nonneg hr.le, mul_one]
    have h1 := hgr _ (hAle r hr.le ϑ hϑ)
    have h2 : (1 + ‖P + r * cexp (ϑ * I)‖) ^ 2 ≤ 2 * (1 + ‖P‖) ^ 2 + 2 * r ^ 2 := by
      have : 1 + ‖P + r * cexp (ϑ * I)‖ ≤ (1 + ‖P‖) + r := by linarith
      nlinarith [sq_nonneg (1 + ‖P‖ - r), norm_nonneg (P + r * cexp (ϑ * I))]
    have h3 : -(κ * (r * Real.cos (ϑ - θ / 2))) ≤ κ + κ * r ^ 2 := by
      have h4 : -(r * Real.cos (ϑ - θ / 2)) ≤ r := by
        nlinarith [Real.neg_one_le_cos (ϑ - θ / 2)]
      have h5 : r ≤ 1 + r ^ 2 := by nlinarith [sq_nonneg (r - 1 / 2)]
      calc -(κ * (r * Real.cos (ϑ - θ / 2))) = κ * (-(r * Real.cos (ϑ - θ / 2))) := by ring
        _ ≤ κ * (1 + r ^ 2) := mul_le_mul_of_nonneg_left (h4.trans h5) hκ.le
        _ = κ + κ * r ^ 2 := by ring
    calc ‖F (P + r * cexp (ϑ * I))‖ * Real.exp (-(κ * (r * Real.cos (ϑ - θ / 2))))
        ≤ A * Real.exp (B * (1 + ‖P + r * cexp (ϑ * I)‖) ^ 2) * Real.exp (κ + κ * r ^ 2) := by
          gcongr
      _ ≤ A * Real.exp (B * (2 * (1 + ‖P‖) ^ 2 + 2 * r ^ 2)) * Real.exp (κ + κ * r ^ 2) := by
          gcongr
      _ = A * Real.exp (B * (2 * (1 + ‖P‖) ^ 2 + 2 * r ^ 2) + (κ + κ * r ^ 2)) := by
          rw [mul_assoc, ← Real.exp_add]
      _ = A * (Real.exp (2 * B * (1 + ‖P‖) ^ 2 + κ) * Real.exp ((2 * B + κ) * r ^ 2)) := by
          rw [← Real.exp_add]; congr 2; ring
      _ = _ := by ring
  have hbα : ∀ r : ℝ, 0 ≤ r → ‖g (P + r * cexp (π * I))‖ ≤ Cb := by
    intro r hr
    simp only [g]
    rw [norm_mul, hfac, Complex.exp_pi_mul_I]
    have him : 0 < (P + r * (-1)).im := by
      have := n76_lp_pt_pos hρ hc (-r) (le_refl 0)
      convert this using 2; push_cast; ring
    rw [show F (P + r * (-1)) = n76_M τ (P + r * (-1)) from
      n76_lp_Mt_eq hρ hc (n76_gc_zQ_pos hρ hc hτ him)]
    have h1 := hCH r hr
    have h2 : -(κ * (r * Real.cos (π - θ / 2))) ≤ r := by
      rw [Real.cos_pi_sub]
      have hk : κ * Real.cos (θ / 2) ≤ 1 := by
        nlinarith [mul_nonneg hκ.le (sub_nonneg.2 (Real.cos_le_one (θ / 2)))]
      nlinarith [mul_le_mul_of_nonneg_left hk hr]
    calc ‖n76_M τ (P + r * (-1))‖ * Real.exp (-(κ * (r * Real.cos (π - θ / 2))))
        ≤ CH * Real.exp (-r) * Real.exp r := by gcongr
      _ = CH := by rw [mul_assoc, ← Real.exp_add]; simp
      _ ≤ Cb := (le_max_left _ _).trans (le_max_left _ _)
  have hbβ : ∀ r : ℝ, 0 ≤ r → ‖g (P + r * cexp ((π + θ : ℝ) * I))‖ ≤ Cb := by
    intro r hr
    simp only [g]
    rw [norm_mul, hfac]
    have e1 : P + r * cexp ((π + θ : ℝ) * I) = -(π / 6) + ((lP - r : ℝ) : ℂ) * n76_gp_eth := by
      rw [show ((π + θ : ℝ) : ℂ) * I = π * I + θ * I by push_cast; ring, Complex.exp_add,
        Complex.exp_pi_mul_I]
      simp only [P, n76_lp_P, lP, he, e]; push_cast; ring
    have hS : P + r * cexp ((π + θ : ℝ) * I) + π / 2 ∈ n76_Sphi (π / 12) := by
      rw [e1, show -(π / 6 : ℂ) + ((lP - r : ℝ) : ℂ) * n76_gp_eth + π / 2 =
        ((π / 3 : ℝ) : ℂ) + ((lP - r : ℝ) : ℂ) * cexp (((π / 12 : ℝ) : ℂ) * I) by
        rw [n76_lp_eth]; push_cast; ring]
      refine ⟨?_, ?_⟩ <;> rw [n76_gc_A_xy hs12] <;> linarith
    rw [show F (P + r * cexp ((π + θ : ℝ) * I)) = n76_lp_G ρ φ (P + r * cexp ((π + θ : ℝ) * I))
      from hMG _ hS, e1]
    have h1 := hKL (lP - r)
    have h2 : -(κ * (r * Real.cos (π + θ - θ / 2))) ≤ 0.05 / ρ * r := by
      rw [show π + θ - θ / 2 = θ / 2 + π by ring, Real.cos_add_pi]
      have := Real.cos_le_one (θ / 2)
      have : κ * r ≤ 0.05 / ρ * r := mul_le_mul_of_nonneg_right hκ2 hr
      nlinarith [mul_nonneg hκ.le hr]
    have h3 : -(0.05 / ρ * |lP - r|) + 0.05 / ρ * r ≤ 0.05 / ρ * lP := by
      have := neg_abs_le (lP - r)
      have : 0 ≤ 0.05 / ρ := by positivity
      nlinarith
    calc ‖n76_lp_G ρ φ (-(π / 6) + ((lP - r : ℝ) : ℂ) * n76_gp_eth)‖ *
          Real.exp (-(κ * (r * Real.cos (π + θ - θ / 2))))
        ≤ KL * Real.exp (-(0.05 / ρ * |lP - r|)) * Real.exp (0.05 / ρ * r) := by gcongr
      _ = KL * Real.exp (-(0.05 / ρ * |lP - r|) + 0.05 / ρ * r) := by rw [Real.exp_add]; ring
      _ ≤ KL * Real.exp (0.05 / ρ * lP) := by gcongr
      _ ≤ Cb := (le_max_right _ _).trans (le_max_left _ _)
  have hPL := sector_phragmen (f := g) (z₀ := P) (α := π) (β := π + θ) (c := 2)
    (by linarith) (by norm_num)
    (by rw [show π + θ - π = θ by ring, lt_div_iff₀ hθ0]; simp only [hθ]; linarith) hdiff
    hgrow hbα hbβ
  refine ⟨Cb, κ / 4, by positivity, fun a c ha hc0 ↦ ?_⟩
  set x : ℂ := (a : ℂ) + c * e
  have hxre : x.re = a + c * Real.cos θ := n76_gc_xy_re θ a c
  have hxim : x.im = c * Real.sin θ := n76_gc_xy_im θ a c
  have hnx : ‖x‖ ^ 2 = x.re ^ 2 + x.im ^ 2 := by
    rw [Complex.sq_norm, Complex.normSq_apply]; ring
  have hsc := Real.sin_sq_add_cos_sq θ
  have hψ0 : 0 ≤ Complex.arg x := Complex.arg_nonneg_iff.2 (by rw [hxim]; positivity)
  have hψφ : Complex.arg x ≤ θ := by
    by_cases hx0 : x = 0
    · rw [hx0, Complex.arg_zero]; exact hθ0.le
    rw [Complex.arg_of_im_nonneg_of_ne_zero (by rw [hxim]; positivity) hx0]
    have hxp : 0 < ‖x‖ := norm_pos_iff.2 hx0
    have h1 : Real.cos θ ≤ x.re / ‖x‖ := by
      rw [le_div_iff₀ hxp]
      have hre0 : 0 ≤ x.re := by rw [hxre]; positivity
      refine (pow_le_pow_iff_left₀ (by positivity) hre0 (by norm_num : 2 ≠ 0)).1 ?_
      rw [mul_pow, hnx, hxre, hxim]
      have key : (a + c * Real.cos θ) ^ 2 - Real.cos θ ^ 2 * ((a + c * Real.cos θ) ^ 2 +
          (c * Real.sin θ) ^ 2) = Real.sin θ ^ 2 * (a ^ 2 + 2 * a * c * Real.cos θ) := by
        linear_combination (-(a + c * Real.cos θ) ^ 2) * hsc
      have : 0 ≤ Real.sin θ ^ 2 * (a ^ 2 + 2 * a * c * Real.cos θ) := by positivity
      linarith
    calc Real.arccos (x.re / ‖x‖) ≤ Real.arccos (Real.cos θ) := Real.arccos_le_arccos h1
      _ = θ := Real.arccos_cos hθ0.le (by linarith)
  have hr : (a + c) / 2 ≤ ‖x‖ := by
    refine (pow_le_pow_iff_left₀ (by positivity) (norm_nonneg _) (by norm_num : 2 ≠ 0)).1 ?_
    rw [hnx, hxre, hxim]
    have e2 : (a + c * Real.cos θ) ^ 2 + (c * Real.sin θ) ^ 2 =
        a ^ 2 + 2 * a * c * Real.cos θ + c ^ 2 := by linear_combination c ^ 2 * hsc
    rw [e2]
    nlinarith [mul_nonneg (mul_nonneg ha hc0) hc12.le, sq_nonneg (a - c)]
  set ϑ := π + Complex.arg x
  have hϑ : ϑ ∈ Icc π (π + θ) := ⟨by simp only [ϑ]; linarith, by simp only [ϑ]; linarith⟩
  have hu : P + a * (-1) + c * (-n76_gp_eth) = P + (‖x‖ : ℝ) * cexp (ϑ * I) := by
    have h1 : cexp ((ϑ : ℂ) * I) = -cexp ((Complex.arg x : ℂ) * I) := by
      simp only [ϑ]; push_cast
      rw [add_mul, Complex.exp_add, Complex.exp_pi_mul_I]; ring
    rw [h1, mul_neg ((‖x‖ : ℝ) : ℂ), Complex.norm_mul_exp_arg_mul_I, he]
    simp only [x]; ring
  rw [hu]
  have hg := hPL ‖x‖ (norm_nonneg _) ϑ hϑ
  simp only [g] at hg
  rw [norm_mul, hfac] at hg
  have hcos : Real.cos (ϑ - θ / 2) ≤ -(1 / 2) := by
    rw [show ϑ - θ / 2 = (Complex.arg x - θ / 2) + π by simp only [ϑ]; ring, Real.cos_add_pi]
    have h1 : Real.cos (π / 3) ≤ Real.cos |Complex.arg x - θ / 2| :=
      Real.cos_le_cos_of_nonneg_of_le_pi (abs_nonneg _) (by linarith only [hpi])
        (abs_le.2 ⟨by linarith only [hψ0, hθ, hpi], by linarith only [hψφ, hθ, hpi]⟩)
    rw [Real.cos_abs, Real.cos_pi_div_three] at h1
    linarith only [h1]
  have hpos := Real.exp_pos (-(κ * (‖x‖ * Real.cos (ϑ - θ / 2))))
  have hF1 : ‖F (P + (‖x‖ : ℝ) * cexp (ϑ * I))‖ ≤
      Cb * Real.exp (κ * (‖x‖ * Real.cos (ϑ - θ / 2))) := by
    rw [← le_div_iff₀ hpos] at hg
    rw [Real.exp_neg, div_inv_eq_mul] at hg
    exact hg
  have hCb : 0 ≤ Cb := le_max_right _ _
  refine hF1.trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_) hCb)
  have : κ * (‖x‖ * Real.cos (ϑ - θ / 2)) ≤ κ * (‖x‖ * (-(1 / 2))) :=
    mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hcos (norm_nonneg _)) hκ.le
  nlinarith

/-! ### The contour shift -/

/-- **Lemma P294** of v228 (from `H` to `𝔏`): for `τ = ρe^{iφ}`, `0 < ρ ≤ 1/2`,
`π/12 ≤ φ < π/2`, `𝔐` is integrable on `𝔏` and `∫_H 𝔐 du = ∫_𝔏 𝔐 du`.

Scope: `𝔐 = n76_M τ` (the quotient, `0` in Lean at the zeros of `(z; Q)_∞`; these are countably
many on `𝔏`, so the integral does not see them), `∫_H = n76_intH τ`,
`∫_𝔏 𝔐 du = ∫_ℝ 𝔐(−π/6 + λe^{iθ})e^{iθ} dλ`, `θ = π/12`. The proof follows the text:
Phragmén–Lindelöf on `Σ₂` for the filled-in `𝔐` (`n76_Mt`, Lemma P289 (a)) with the factor
`e^{κ(P−u)e^{−iθ/2}}`, the boundary bounds from Lemmas P292 (b), (c), P293 on `𝔏` and the
Gaussian bound on the left half of `H`; the Gaussian bound on `Σ₁`; nothing is left out.

[formalises: v228 Lemma P294] -/
theorem n76_P294 {ρ φ : ℝ} (hρ : 0 < ρ) (hρ2 : ρ ≤ 1 / 2) (hφ1 : π / 12 ≤ φ) (hφ2 : φ < π / 2) :
    Integrable (fun l : ℝ ↦ n76_M (ρ * cexp (φ * I)) (-(π / 6) + l * n76_gp_eth) * n76_gp_eth) ∧
    n76_intH (ρ * cexp (φ * I)) (n76_M (ρ * cexp (φ * I))) =
      ∫ l : ℝ, n76_M (ρ * cexp (φ * I)) (-(π / 6) + l * n76_gp_eth) * n76_gp_eth := by
  set τ : ℂ := ρ * cexp (φ * I) with hτ
  have hpi := Real.pi_pos
  have hc : 0 < Real.cos φ := Real.cos_pos_of_mem_Ioo ⟨by linarith, hφ2⟩
  set P := n76_lp_P ρ φ
  set e := n76_gp_eth
  set lP := n76_lp_lP ρ φ
  set F := n76_Mt τ
  obtain ⟨C1, hC1⟩ := n76_lp_S1 hρ hφ1 hφ2
  obtain ⟨CH, hCH⟩ := n76_lp_Hleft hρ hρ2 hφ1 hφ2
  obtain ⟨C2, κ2, hκ2, hC2⟩ := n76_lp_S2 hρ hρ2 hφ1 hφ2
  have hFdiff : ∀ u : ℂ, n52_rot_A (π / 12) (u + π / 2) < 2 * π → DifferentiableAt ℂ F u :=
    fun u hu ↦ (n76_lp_Mt_diffOn hρ hφ1 hφ2).differentiableAt (n76_lp_isOpen.mem_nhds hu)
  have hFNpos : ∀ u : ℂ, 0 < u.im → F u = n76_M τ u := fun u hu ↦
    n76_lp_Mt_eq hρ hc (n76_gc_zQ_pos hρ hc hτ hu)
  -- crossing `Σ₁`
  have hd1 : ∀ a : ℝ, 0 ≤ a → ∀ c : ℝ, 0 ≤ c →
      DifferentiableAt ℂ (n76_M τ) (P + a * 1 + c * e) :=
    fun a _ c hc0 ↦ n76_lp_M_diff hρ hc (n76_lp_pt_pos hρ hc a hc0)
  obtain ⟨-, -, R1⟩ := ray_rotate_of_sector_bound_exp (f := n76_M τ) (g := P) (v := 1) (w := e)
    hd1 (C := C1) (R₀ := 0) one_pos fun a c ha hc0 _ ↦ by rw [one_mul]; exact hC1 a c ha hc0
  -- crossing `Σ₂`
  have hd2 : ∀ a : ℝ, 0 ≤ a → ∀ c : ℝ, 0 ≤ c → DifferentiableAt ℂ F (P + a * (-1) + c * (-e)) :=
    fun a ha c _ ↦ hFdiff _ (by rw [n76_lp_A_pt2]; linarith)
  obtain ⟨-, -, R2⟩ := ray_rotate_of_sector_bound_exp (f := F) (g := P) (v := -1) (w := -e)
    hd2 (C := C2) (R₀ := 0) hκ2 fun a c ha hc0 _ ↦ hC2 a c ha hc0
  -- integrability on `H`
  have hiH : Integrable (fun r : ℝ ↦ n76_M τ (P + r * 1) * 1) := by
    refine integrable_line_of_bound_exp (C := max C1 CH) (κ := 1) (R₀ := 0) one_pos
      (fun r ↦ ?_) fun r _ ↦ ?_
    · have := n76_lp_pt_pos hρ hc r (le_refl 0)
      simp only [ofReal_zero, zero_mul, add_zero] at this
      exact (n76_lp_M_diff hρ hc this).continuousAt
    · rcases le_total 0 r with hr | hr
      · have := hC1 r 0 hr le_rfl
        simp only [ofReal_zero, zero_mul, add_zero] at this
        rw [abs_of_nonneg hr, one_mul]
        exact this.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.exp_pos _).le)
      · have := hCH (-r) (by linarith)
        rw [show P + ((-r : ℝ) : ℂ) * (-1) = P + r * 1 by push_cast; ring] at this
        rw [abs_of_nonpos hr, one_mul]
        exact this.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (Real.exp_pos _).le)
  -- integrability of `F` on `𝔏`
  have hC10 : 0 ≤ C1 := by
    have h := (norm_nonneg _).trans (hC1 0 0 le_rfl le_rfl); simpa using h
  have hiL : Integrable (fun r : ℝ ↦ F (P + r * e) * e) := by
    refine integrable_line_of_bound_exp (C := max C1 C2) (κ := min 1 κ2) (R₀ := 0)
      (lt_min one_pos hκ2) (fun r ↦ ?_) fun r _ ↦ ?_
    · refine (hFdiff _ ?_).continuousAt
      have := n76_lp_A_pt2 ρ φ 0 (-r)
      rw [show P + ((0 : ℝ) : ℂ) * (-1) + ((-r : ℝ) : ℂ) * (-n76_gp_eth) = P + r * e by
        simp only [e]; push_cast; ring] at this
      rw [this]; linarith
    · rcases le_total 0 r with hr | hr
      · have h1 := n76_lp_pt_pos hρ hc 0 hr
        simp only [ofReal_zero, zero_mul, add_zero] at h1
        rw [hFNpos _ h1]
        have := hC1 0 r le_rfl hr
        simp only [ofReal_zero, zero_mul, add_zero, zero_add] at this
        rw [abs_of_nonneg hr]
        refine this.trans (mul_le_mul (le_max_left _ _) (Real.exp_le_exp.2 ?_)
          (Real.exp_pos _).le (hC10.trans (le_max_left _ _)))
        have := min_le_left 1 κ2; nlinarith
      · have := hC2 0 (-r) le_rfl (by linarith)
        rw [show P + ((0 : ℝ) : ℂ) * (-1) + ((-r : ℝ) : ℂ) * (-n76_gp_eth) = P + r * e by
          simp only [e]; push_cast; ring] at this
        rw [abs_of_nonpos hr]
        have hC20 : 0 ≤ C2 := by
          have h2 := (norm_nonneg _).trans this
          exact le_of_mul_le_mul_right (by simpa using h2) (Real.exp_pos _)
        refine this.trans (mul_le_mul (le_max_right _ _) (Real.exp_le_exp.2 ?_)
          (Real.exp_pos _).le (hC20.trans (le_max_right _ _)))
        have := min_le_right 1 κ2; nlinarith
  -- the chain of equalities
  have hH : n76_intH τ (n76_M τ) = ∫ r : ℝ, n76_M τ (P + r * 1) * 1 := by
    have hP : I * (τ.re / 2 : ℝ) + (P.re : ℂ) * 1 = P := by
      apply Complex.ext
      · simp
      · simp only [add_im, mul_im, I_re, I_im, ofReal_re, ofReal_im, one_im, zero_mul,
          one_mul, mul_zero, mul_one, add_zero, zero_add, sub_zero]
        rw [n76_lp_P_im, n76_gc_tau_re hτ]
    have := integral_line_base (n76_M τ) (I * (τ.re / 2 : ℝ)) 1 P.re
    rw [hP] at this
    rw [this, n76_intH]
    refine integral_congr_ae (Eventually.of_forall fun x ↦ ?_)
    simp only; push_cast; ring_nf
  have hL : ∫ r : ℝ, F (P + r * e) * e = ∫ l : ℝ, F (-(π / 6) + l * e) * e := by
    have := integral_line_base F (-(π / 6)) e lP
    simpa only [P, n76_lp_P] using this
  have hae : (fun l : ℝ ↦ F (-(π / 6) + l * e) * e) =ᵐ[volume]
      fun l : ℝ ↦ n76_M τ (-(π / 6) + l * e) * e := by
    filter_upwards [(n76_lp_count hρ hc).ae_notMem volume] with l hl
    exact congrArg (· * e) (n76_lp_Mt_eq hρ hc hl)
  have hiL2 : Integrable (fun l : ℝ ↦ F (-(π / 6) + l * e) * e) := by
    have := hiL.comp_sub_right lP
    refine this.congr (Eventually.of_forall fun l ↦ ?_)
    simp only [P, n76_lp_P, lP, e]; push_cast; ring_nf
  refine ⟨hiL2.congr hae, ?_⟩
  rw [← integral_congr_ae hae, ← hL, hH, integral_line_eq_rays hiH, integral_line_eq_rays hiL,
    R1]
  have h1 : ∫ r in Ioi (0 : ℝ), n76_M τ (P + r * e) * e =
      ∫ r in Ioi (0 : ℝ), F (P + r * e) * e := by
    refine setIntegral_congr_fun measurableSet_Ioi fun r hr ↦ ?_
    have := n76_lp_pt_pos hρ hc 0 (le_of_lt hr)
    simp only [ofReal_zero, zero_mul, add_zero] at this
    rw [hFNpos _ this]
  have h2 : ∫ r in Ioi (0 : ℝ), n76_M τ (P + r * (-1)) * (-1) =
      ∫ r in Ioi (0 : ℝ), F (P + r * (-1)) * (-1) := by
    refine setIntegral_congr_fun measurableSet_Ioi fun r _ ↦ ?_
    have : 0 < (P + r * (-1)).im := by
      have := n76_lp_pt_pos hρ hc (-r) (le_refl 0)
      convert this using 2; push_cast; ring
    rw [hFNpos _ this]
  rw [h1, h2, R2]

end MockTheta.N76
