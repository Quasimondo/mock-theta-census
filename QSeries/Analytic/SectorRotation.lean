module

public import QSeries.Analytic.RaySectorExp
import Mathlib.Tactic

/-!
# Rotating a ray across a sector with poles

For `f : ℂ → ℂ` and directions `v`, `w`, the parallelograms `g + [0, R]v + [0, R]w` exhaust the
sector `g + ℝ₊v + ℝ₊w`. Their boundary integrals (`pgramInt`, `QSeries.Analytic.QuadCauchy`) are
`2πi` times the residues inside (`pgramInt_div_eq_sum_residues`), so a sequence of radii `R_m → ∞`
whose far sides avoid the poles gives the rotation of a Laplace contour across infinitely many
poles:

* `segInt_add`, `pgramInt_add`, `pgramInt_const_mul`: linearity of segment and parallelogram
  integrals (for functions continuous on the boundary);
* `integral_ray_sub_ray_of_pgram`: if the boundary integrals of the parallelograms with sides
  `R_m` tend to `K`, the integrals over their far sides tend to `0`, and both ray integrals
  converge absolutely, then `∫₀^∞ f(g + rv)v dr − ∫₀^∞ f(g + rw)w dr = K`;
* `integral_ray_sub_ray_of_pgram_exp`: the same with the far sides controlled by a bound
  `‖f‖ ≤ Ce^{−κR_m}` on them (`κ > 0`).
-/

@[expose] public section

open Complex Set Filter Topology MeasureTheory

noncomputable section

namespace QSeries.Analytic

/-- Additivity of `segInt` for functions continuous along the segment. -/
lemma segInt_add {f₁ f₂ : ℂ → ℂ} {a c : ℂ}
    (h₁ : ∀ t ∈ Icc (0 : ℝ) 1, ContinuousAt f₁ (a + t * (c - a)))
    (h₂ : ∀ t ∈ Icc (0 : ℝ) 1, ContinuousAt f₂ (a + t * (c - a))) :
    segInt (fun y ↦ f₁ y + f₂ y) a c = segInt f₁ a c + segInt f₂ a c := by
  have hl : ∀ t : ℝ, ContinuousAt (fun t : ℝ ↦ a + t * (c - a)) t := fun t ↦ by fun_prop
  have hi : ∀ (u : ℂ → ℂ), (∀ t ∈ Icc (0 : ℝ) 1, ContinuousAt u (a + t * (c - a))) →
      IntervalIntegrable (fun t : ℝ ↦ u (a + t * (c - a)) * (c - a)) volume 0 1 := by
    intro u hu
    refine ContinuousOn.intervalIntegrable fun t ht ↦ ?_
    rw [uIcc_of_le zero_le_one] at ht
    exact ((ContinuousAt.comp (g := u) (f := fun t : ℝ ↦ a + t * (c - a)) (hu t ht)
      (hl t)).mul continuousAt_const).continuousWithinAt
  simp only [segInt, add_mul]
  exact intervalIntegral.integral_add (hi f₁ h₁) (hi f₂ h₂)

/-- `segInt` is linear in constant factors. -/
lemma segInt_const_mul (b : ℂ) (f : ℂ → ℂ) (a c : ℂ) :
    segInt (fun y ↦ b * f y) a c = b * segInt f a c := by
  simp only [segInt, mul_assoc, intervalIntegral.integral_const_mul]

/-- `pgramInt` is linear in constant factors. -/
lemma pgramInt_const_mul (b : ℂ) (f : ℂ → ℂ) (y₀ e₁ e₂ : ℂ) (S T : ℝ) :
    pgramInt (fun y ↦ b * f y) y₀ e₁ e₂ S T = b * pgramInt f y₀ e₁ e₂ S T := by
  simp only [pgramInt, segInt_const_mul]; ring

/-- Additivity of `pgramInt` for functions continuous on the boundary of the parallelogram
`y₀ + [0, S]e₁ + [0, T]e₂` (`S, T ≥ 0`). -/
lemma pgramInt_add {f₁ f₂ : ℂ → ℂ} {y₀ e₁ e₂ : ℂ} {S T : ℝ} (hS : 0 ≤ S) (hT : 0 ≤ T)
    (h₁ : ∀ s ∈ Icc 0 S, ∀ t ∈ Icc 0 T, (s = 0 ∨ s = S ∨ t = 0 ∨ t = T) →
      ContinuousAt f₁ (y₀ + s * e₁ + t * e₂))
    (h₂ : ∀ s ∈ Icc 0 S, ∀ t ∈ Icc 0 T, (s = 0 ∨ s = S ∨ t = 0 ∨ t = T) →
      ContinuousAt f₂ (y₀ + s * e₁ + t * e₂)) :
    pgramInt (fun y ↦ f₁ y + f₂ y) y₀ e₁ e₂ S T =
      pgramInt f₁ y₀ e₁ e₂ S T + pgramInt f₂ y₀ e₁ e₂ S T := by
  have hm : ∀ {τ : ℝ} {L : ℝ}, 0 ≤ L → τ ∈ Icc (0 : ℝ) 1 → τ * L ∈ Icc 0 L := fun hL hτ ↦
    ⟨mul_nonneg hτ.1 hL, mul_le_of_le_one_left hL hτ.2⟩
  have hS0 : (0 : ℝ) ∈ Icc 0 S := ⟨le_rfl, hS⟩
  have hSS : S ∈ Icc 0 S := ⟨hS, le_rfl⟩
  have hT0 : (0 : ℝ) ∈ Icc 0 T := ⟨le_rfl, hT⟩
  have hTT : T ∈ Icc 0 T := ⟨hT, le_rfl⟩
  have side : ∀ (f : ℂ → ℂ), (∀ s ∈ Icc 0 S, ∀ t ∈ Icc 0 T, (s = 0 ∨ s = S ∨ t = 0 ∨ t = T) →
      ContinuousAt f (y₀ + s * e₁ + t * e₂)) →
      (∀ τ ∈ Icc (0 : ℝ) 1, ContinuousAt f (y₀ + τ * (y₀ + S * e₁ - y₀))) ∧
      (∀ τ ∈ Icc (0 : ℝ) 1, ContinuousAt f (y₀ + S * e₁ + τ * (y₀ + S * e₁ + T * e₂ -
        (y₀ + S * e₁)))) ∧
      (∀ τ ∈ Icc (0 : ℝ) 1, ContinuousAt f (y₀ + τ * (y₀ + T * e₂ - y₀))) ∧
      (∀ τ ∈ Icc (0 : ℝ) 1, ContinuousAt f (y₀ + T * e₂ + τ * (y₀ + S * e₁ + T * e₂ -
        (y₀ + T * e₂)))) := by
    intro f hf
    refine ⟨fun τ hτ ↦ ?_, fun τ hτ ↦ ?_, fun τ hτ ↦ ?_, fun τ hτ ↦ ?_⟩
    · have e : y₀ + τ * (y₀ + S * e₁ - y₀) = y₀ + ((τ * S : ℝ) : ℂ) * e₁ + ((0 : ℝ) : ℂ) * e₂ := by
        push_cast; ring
      rw [e]; exact hf _ (hm hS hτ) _ hT0 (Or.inr (Or.inr (Or.inl rfl)))
    · have e : y₀ + S * e₁ + τ * (y₀ + S * e₁ + T * e₂ - (y₀ + S * e₁)) =
          y₀ + ((S : ℝ) : ℂ) * e₁ + ((τ * T : ℝ) : ℂ) * e₂ := by push_cast; ring
      rw [e]; exact hf _ hSS _ (hm hT hτ) (Or.inr (Or.inl rfl))
    · have e : y₀ + τ * (y₀ + T * e₂ - y₀) = y₀ + ((0 : ℝ) : ℂ) * e₁ + ((τ * T : ℝ) : ℂ) * e₂ := by
        push_cast; ring
      rw [e]; exact hf _ hS0 _ (hm hT hτ) (Or.inl rfl)
    · have e : y₀ + T * e₂ + τ * (y₀ + S * e₁ + T * e₂ - (y₀ + T * e₂)) =
          y₀ + ((τ * S : ℝ) : ℂ) * e₁ + ((T : ℝ) : ℂ) * e₂ := by push_cast; ring
      rw [e]; exact hf _ (hm hS hτ) _ hTT (Or.inr (Or.inr (Or.inr rfl)))
  obtain ⟨a1, a2, a3, a4⟩ := side f₁ h₁
  obtain ⟨b1, b2, b3, b4⟩ := side f₂ h₂
  simp only [pgramInt, segInt_add a1 b1, segInt_add a2 b2, segInt_add a3 b3, segInt_add a4 b4]
  ring

/-- **Rotating a ray across a sector with poles**, given the parallelograms
`g + [0, R_m]v + [0, R_m]w` along a sequence `R_m → ∞`: if their boundary integrals tend to `K`,
the integrals over their far sides (from `g + R_mv`, resp. `g + R_mw`, to `g + R_mv + R_mw`) tend
to `0`, and both ray integrals converge absolutely, then
`∫₀^∞ f(g + rv)v dr − ∫₀^∞ f(g + rw)w dr = K`. -/
theorem integral_ray_sub_ray_of_pgram {f : ℂ → ℂ} {g v w K : ℂ} {R : ℕ → ℝ}
    (hR : Tendsto R atTop atTop)
    (hiv : IntegrableOn (fun r : ℝ ↦ f (g + r * v) * v) (Ioi 0))
    (hiw : IntegrableOn (fun r : ℝ ↦ f (g + r * w) * w) (Ioi 0))
    (hpg : Tendsto (fun m ↦ pgramInt f g v w (R m) (R m)) atTop (𝓝 K))
    (hfar : Tendsto (fun m ↦ segInt f (g + R m * v) (g + R m * v + R m * w) -
      segInt f (g + R m * w) (g + R m * v + R m * w)) atTop (𝓝 0)) :
    (∫ r in Ioi (0 : ℝ), f (g + r * v) * v) - ∫ r in Ioi (0 : ℝ), f (g + r * w) * w = K := by
  have tv := (intervalIntegral_tendsto_integral_Ioi 0 hiv tendsto_id).comp hR
  have tw := (intervalIntegral_tendsto_integral_Ioi 0 hiw tendsto_id).comp hR
  have t := (tv.sub tw).add hfar
  rw [add_zero] at t
  refine tendsto_nhds_unique t (hpg.congr fun m ↦ ?_)
  simp only [Function.comp, id, pgramInt]
  rw [← segInt_add_mul, ← segInt_add_mul]
  ring

/-- **Rotating a ray across a sector with poles**, with an exponential bound on the far sides:
if `‖f(g + R_mv + cw)‖ ≤ Ce^{−κR_m}` and `‖f(g + av + R_mw)‖ ≤ Ce^{−κR_m}` for
`a, c ∈ [0, R_m]` (`κ > 0`, `R_m ≥ 0`, `R_m → ∞`), the boundary integrals of the parallelograms
`g + [0, R_m]v + [0, R_m]w` tend to `K`, and both ray integrals converge absolutely, then
`∫₀^∞ f(g + rv)v dr − ∫₀^∞ f(g + rw)w dr = K`. -/
theorem integral_ray_sub_ray_of_pgram_exp {f : ℂ → ℂ} {g v w K : ℂ} {R : ℕ → ℝ} {C κ : ℝ}
    (hκ : 0 < κ) (hR0 : ∀ m, 0 ≤ R m) (hR : Tendsto R atTop atTop)
    (hiv : IntegrableOn (fun r : ℝ ↦ f (g + r * v) * v) (Ioi 0))
    (hiw : IntegrableOn (fun r : ℝ ↦ f (g + r * w) * w) (Ioi 0))
    (hpg : Tendsto (fun m ↦ pgramInt f g v w (R m) (R m)) atTop (𝓝 K))
    (hb1 : ∀ᶠ m in atTop, ∀ c ∈ Icc 0 (R m),
      ‖f (g + R m * v + c * w)‖ ≤ C * Real.exp (-(κ * R m)))
    (hb2 : ∀ᶠ m in atTop, ∀ a ∈ Icc 0 (R m),
      ‖f (g + a * v + R m * w)‖ ≤ C * Real.exp (-(κ * R m))) :
    (∫ r in Ioi (0 : ℝ), f (g + r * v) * v) - ∫ r in Ioi (0 : ℝ), f (g + r * w) * w = K := by
  refine integral_ray_sub_ray_of_pgram hR hiv hiw hpg ?_
  have t := ((tendsto_mul_exp_neg_mul hκ).comp hR).const_mul (|C| * (‖v‖ + ‖w‖))
  rw [mul_zero] at t
  refine squeeze_zero_norm' ?_ t
  filter_upwards [hb1, hb2] with m h1 h2
  have hm : ∀ τ ∈ Icc (0 : ℝ) 1, τ * R m ∈ Icc 0 (R m) := fun τ hτ ↦
    ⟨mul_nonneg hτ.1 (hR0 m), mul_le_of_le_one_left (hR0 m) hτ.2⟩
  have s1 := norm_segInt_le (h := f) (a := g + R m * v) (c := g + R m * v + R m * w)
    (B := |C| * Real.exp (-(κ * R m))) fun τ hτ ↦ by
      have e : g + R m * v + τ * (g + R m * v + R m * w - (g + R m * v)) =
          g + R m * v + ((τ * R m : ℝ) : ℂ) * w := by push_cast; ring
      rw [e]
      exact (h1 _ (hm τ hτ)).trans (mul_le_mul_of_nonneg_right (le_abs_self C)
        (Real.exp_pos _).le)
  have s2 := norm_segInt_le (h := f) (a := g + R m * w) (c := g + R m * v + R m * w)
    (B := |C| * Real.exp (-(κ * R m))) fun τ hτ ↦ by
      have e : g + R m * w + τ * (g + R m * v + R m * w - (g + R m * w)) =
          g + ((τ * R m : ℝ) : ℂ) * v + R m * w := by push_cast; ring
      rw [e]
      exact (h2 _ (hm τ hτ)).trans (mul_le_mul_of_nonneg_right (le_abs_self C)
        (Real.exp_pos _).le)
  have l1 : ‖g + R m * v + R m * w - (g + R m * v)‖ = R m * ‖w‖ := by
    rw [show g + R m * v + R m * w - (g + R m * v) = (R m : ℂ) * w by ring, norm_mul,
      Complex.norm_real, Real.norm_of_nonneg (hR0 m)]
  have l2 : ‖g + R m * v + R m * w - (g + R m * w)‖ = R m * ‖v‖ := by
    rw [show g + R m * v + R m * w - (g + R m * w) = (R m : ℂ) * v by ring, norm_mul,
      Complex.norm_real, Real.norm_of_nonneg (hR0 m)]
  rw [l1] at s1
  rw [l2] at s2
  calc ‖segInt f (g + R m * v) (g + R m * v + R m * w) -
        segInt f (g + R m * w) (g + R m * v + R m * w)‖
      ≤ ‖segInt f (g + R m * v) (g + R m * v + R m * w)‖ +
        ‖segInt f (g + R m * w) (g + R m * v + R m * w)‖ := norm_sub_le _ _
    _ ≤ |C| * Real.exp (-(κ * R m)) * (R m * ‖w‖) + |C| * Real.exp (-(κ * R m)) * (R m * ‖v‖) :=
        add_le_add s1 s2
    _ = _ := by simp only [Function.comp]; ring

end QSeries.Analytic
