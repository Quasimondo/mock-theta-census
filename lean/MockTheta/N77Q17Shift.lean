module

public import MockTheta.N77Q11P386
import Mathlib.Tactic

/-!
# v280 Lemma P386 (1)(a): the shift identity under the text's condition on `N`

On a decoupled V-shaped contour `Γ_{γ_L, γ_R}` the shift identity holds for every `N` with
`(N − ½)|t| cos γ_L < π cos α_L` and `(N − ½)|t| cos γ_R < π cos α_R` (`n69_a_cond` at `δ_L`,
`δ_R`),
for `H_a` and `H̃_a`. The margin `f(δ) = π cos(arg x/2 − δ) − (N − ½)|t| cos(arg x/2 + δ)` is a
sinusoid in `δ`, so `f ≥ min(f(δ_L), f(δ_R)) > 0` on the whole sector between the rays
(`n77_q17_margin`); `f(δ)` bounds from below the distance of every segment `[0, w + t(j − ½)]`,
`w` on the ray `δ`, to `iπ(2ℤ + 1)` (`n77_q17_seg_dist`). Hence `D_N` is holomorphic and of
exponential growth on every ray of the sector (`n77_q17_DN_ray`), the left half of `Γ_{γ_L, γ_R}`
can be turned to `δ_R` for `H_a·D_N` (`n77_q17_rotate`), and the straight-line identity
`n77_m9_shiftW` on `Γ_{δ_R}` transfers to `Γ_{γ_L, γ_R}`.
-/

@[expose] public section

open Complex Set Filter Topology MeasureTheory QSeries.Analytic
open scoped Real

noncomputable section

namespace MockTheta.N77

open MockTheta.Z9 MockTheta.N43 MockTheta.N49 MockTheta.N62 MockTheta.N69
  MockTheta.N63

/-- The margin `f(δ) = π cos(A − δ) − B cos(A + δ)`. -/
def n77_q17_f (A B δ : ℝ) : ℝ := π * Real.cos (A - δ) - B * Real.cos (A + δ)

/-- **The margin is at least its smaller endpoint value** between two rays less than `π` apart. -/
lemma n77_q17_margin {A B δ₁ δ₂ δ : ℝ} (h1 : δ₁ ≤ δ) (h2 : δ ≤ δ₂) (hπ : δ₂ - δ₁ < π)
    (h0 : 0 ≤ min (n77_q17_f A B δ₁) (n77_q17_f A B δ₂)) :
    min (n77_q17_f A B δ₁) (n77_q17_f A B δ₂) ≤ n77_q17_f A B δ := by
  rcases eq_or_lt_of_le (h1.trans h2) with h | h
  · have e1 : δ = δ₁ := le_antisymm (h ▸ h2) h1
    rw [e1]; exact min_le_left _ _
  have hs : 0 < Real.sin (δ₂ - δ₁) := Real.sin_pos_of_pos_of_lt_pi (by linarith) hπ
  have hs1 : 0 ≤ Real.sin (δ₂ - δ) := Real.sin_nonneg_of_nonneg_of_le_pi (by linarith)
    (by linarith)
  have hs2 : 0 ≤ Real.sin (δ - δ₁) := Real.sin_nonneg_of_nonneg_of_le_pi (by linarith)
    (by linarith)
  -- `sin(δ₂ − δ₁)·f(δ) = sin(δ₂ − δ)·f(δ₁) + sin(δ − δ₁)·f(δ₂)`
  have key : ∀ c : ℝ, Real.sin (δ₂ - δ₁) * Real.cos (c + δ) =
      Real.sin (δ₂ - δ) * Real.cos (c + δ₁) + Real.sin (δ - δ₁) * Real.cos (c + δ₂) := by
    intro c
    have e1 : δ₂ - δ₁ = (δ₂ - δ) + (δ - δ₁) := by ring
    have e2 : c + δ₁ = (c + δ) - (δ - δ₁) := by ring
    have e3 : c + δ₂ = (c + δ) + (δ₂ - δ) := by ring
    rw [e1, e2, e3]
    simp only [Real.sin_add, Real.cos_add, Real.cos_sub]
    ring
  have keyf : Real.sin (δ₂ - δ₁) * n77_q17_f A B δ =
      Real.sin (δ₂ - δ) * n77_q17_f A B δ₁ + Real.sin (δ - δ₁) * n77_q17_f A B δ₂ := by
    unfold n77_q17_f
    have k1 := key (-A)
    have k2 := key A
    have c1 : ∀ u, Real.cos (A - u) = Real.cos (-A + u) := fun u ↦ by
      rw [← Real.cos_neg]; ring_nf
    rw [c1 δ, c1 δ₁, c1 δ₂]
    linear_combination π * k1 - B * k2
  have hsum : Real.sin (δ₂ - δ₁) ≤ Real.sin (δ₂ - δ) + Real.sin (δ - δ₁) := by
    have e1 : δ₂ - δ₁ = (δ₂ - δ) + (δ - δ₁) := by ring
    rw [e1, Real.sin_add]
    have := Real.cos_le_one (δ - δ₁)
    have := Real.cos_le_one (δ₂ - δ)
    nlinarith
  set m := min (n77_q17_f A B δ₁) (n77_q17_f A B δ₂)
  have hm1 : m ≤ n77_q17_f A B δ₁ := min_le_left _ _
  have hm2 : m ≤ n77_q17_f A B δ₂ := min_le_right _ _
  have : Real.sin (δ₂ - δ₁) * n77_q17_f A B δ ≥ m * Real.sin (δ₂ - δ₁) := by
    rw [keyf]
    nlinarith [mul_le_mul_of_nonneg_left hm1 hs1, mul_le_mul_of_nonneg_left hm2 hs2]
  nlinarith

/-- **The distance of `[0, w + t(j − ½)]` to the poles** for `w` on the ray `δ`, `j < N`: at least
the margin `π cos α − (N − ½)|t| cos γ` (`α = arg x/2 − δ`, `γ = arg x/2 + δ`, both cosines
`≥ 0`). -/
lemma n77_q17_seg_dist {x : ℂ} {δ : ℝ} (hcα : 0 ≤ Real.cos (arg x / 2 - δ))
    (hcγ : 0 ≤ Real.cos (arg x / 2 + δ)) (r : ℝ) {N j : ℕ} (hj : j < N) {σ : ℝ}
    (hσ : σ ∈ Icc (0 : ℝ) 1) (m : ℤ) :
    n77_q17_f (arg x / 2) (((N : ℝ) - 1 / 2) * ‖n62_s_t x‖) δ ≤
      ‖(σ : ℂ) * (I * n62_s_t x * ((r : ℂ) * n62_s_eg x δ) +
        n62_s_t x * ((j : ℂ) + 1 - 1 / 2)) - I * π * (2 * m + 1)‖ := by
  have hpi := Real.pi_pos
  obtain ⟨hwL, hwR⟩ := n77_m9_w_halves x δ r
  obtain ⟨ρ', hw⟩ : ∃ ρ' : ℝ, I * n62_s_t x * ((r : ℂ) * n62_s_eg x δ) =
      (ρ' : ℂ) * cexp ((arg x / 2 - δ : ℝ) * I) := by
    rcases le_total r 0 with hr | hr
    · exact ⟨-(2 * π * ‖x‖ * |r|), by rw [hwL hr, n49_wL]; push_cast; ring⟩
    · exact ⟨2 * π * ‖x‖ * |r|, by rw [hwR hr, n49_wR]⟩
  set A := arg x / 2 with hA
  set u := cexp (-(((A - δ : ℝ) : ℂ) * I)) with hu
  have hun : ‖u‖ = 1 := by
    rw [hu, show -(((A - δ : ℝ) : ℂ) * I) = ((-(A - δ) : ℝ) : ℂ) * I by push_cast; ring,
      norm_exp_ofReal_mul_I]
  have hue : u * cexp (((A - δ : ℝ) : ℂ) * I) = 1 := by
    rw [hu, ← Complex.exp_add]; simp
  have htn : ‖n62_s_t x‖ = 2 * π * ‖x‖ := by
    rw [n62_s_t, norm_mul, norm_mul, norm_mul, norm_neg, norm_I]
    simp [abs_of_pos hpi]
  have hut : (u * n62_s_t x).im = -(‖n62_s_t x‖ * Real.cos (A + δ)) := by
    have hxe : x = (‖x‖ : ℂ) * cexp (arg x * I) := (norm_mul_exp_arg_mul_I x).symm
    have he : u * cexp (arg x * I) = cexp (((A + δ : ℝ) : ℂ) * I) := by
      rw [hu, ← Complex.exp_add]; congr 1; simp only [hA]; push_cast; ring
    have e : u * n62_s_t x = ((-(2 * π * ‖x‖) : ℝ) : ℂ) * I * cexp (((A + δ : ℝ) : ℂ) * I) := by
      rw [← he, n62_s_t]
      conv_lhs => rw [hxe]
      push_cast; ring
    have hre := Complex.exp_ofReal_mul_I_re (A + δ)
    have him := Complex.exp_ofReal_mul_I_im (A + δ)
    rw [e, htn]
    simp only [mul_im, mul_re, ofReal_re, ofReal_im, I_re, I_im, hre, him]
    ring
  have hup : (u * (I * π * (2 * m + 1))).im = π * (2 * m + 1) * Real.cos (A - δ) := by
    have hre := Complex.exp_ofReal_mul_I_re (-(A - δ))
    have him := Complex.exp_ofReal_mul_I_im (-(A - δ))
    rw [hu, show -(((A - δ : ℝ) : ℂ) * I) = ((-(A - δ) : ℝ) : ℂ) * I by push_cast; ring,
      show (2 * (m : ℂ) + 1) = ((2 * m + 1 : ℝ) : ℂ) by push_cast; ring]
    simp only [mul_im, mul_re, ofReal_re, ofReal_im, I_re, I_im, hre, him, Real.cos_neg,
      Real.sin_neg]
    ring
  set P := (σ : ℂ) * (I * n62_s_t x * ((r : ℂ) * n62_s_eg x δ) +
        n62_s_t x * ((j : ℂ) + 1 - 1 / 2)) - I * π * (2 * m + 1)
  have eP : u * P = ((σ * ρ' : ℝ) : ℂ) + ((σ * (j + 1 / 2) : ℝ) : ℂ) * (u * n62_s_t x) -
      u * (I * π * (2 * m + 1)) := by
    simp only [P, hw]
    push_cast at hue ⊢
    linear_combination ((σ : ℂ) * ρ') * hue
  have him : (u * P).im = -(σ * (j + 1 / 2) * ‖n62_s_t x‖ * Real.cos (A + δ)) -
      π * (2 * m + 1) * Real.cos (A - δ) := by
    rw [eP, sub_im, add_im, Complex.ofReal_im, Complex.im_ofReal_mul, hut, hup]; ring
  have hnorm : |(u * P).im| ≤ ‖P‖ := by
    have := Complex.abs_im_le_norm (u * P)
    rwa [norm_mul, hun, one_mul] at this
  have hjN : (j : ℝ) + 1 / 2 ≤ N - 1 / 2 := by
    have : (j : ℝ) + 1 ≤ N := by exact_mod_cast hj
    linarith
  have ht0 := norm_nonneg (n62_s_t x)
  have hσj : σ * (j + 1 / 2) ≤ N - 1 / 2 := by
    have : σ * ((j : ℝ) + 1 / 2) ≤ 1 * ((j : ℝ) + 1 / 2) :=
      mul_le_mul_of_nonneg_right hσ.2 (by positivity)
    linarith
  have hσ0 : 0 ≤ σ * ((j : ℝ) + 1 / 2) := mul_nonneg hσ.1 (by positivity)
  have hk : σ * (j + 1 / 2) * ‖n62_s_t x‖ * Real.cos (A + δ) ≤
      (N - 1 / 2) * ‖n62_s_t x‖ * Real.cos (A + δ) :=
    mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hσj ht0) hcγ
  have hk0 : 0 ≤ σ * (j + 1 / 2) * ‖n62_s_t x‖ * Real.cos (A + δ) :=
    mul_nonneg (mul_nonneg hσ0 ht0) hcγ
  unfold n77_q17_f
  refine le_trans ?_ hnorm
  set c1 := Real.cos (A - δ)
  rcases le_or_gt 0 m with hm | hm
  · have hm' : (0 : ℝ) ≤ m := by exact_mod_cast hm
    have h5 : π * c1 ≤ π * (2 * m + 1) * c1 := by nlinarith [mul_nonneg hpi.le hcα]
    have h6 : 0 ≤ π * (2 * m + 1) * c1 := by nlinarith [mul_nonneg hpi.le hcα]
    rw [him, abs_of_nonpos (by linarith)]
    linarith
  · have hm' : (m : ℝ) ≤ -1 := by exact_mod_cast (show m ≤ -1 by omega)
    have h5 : π * c1 ≤ -(π * (2 * m + 1) * c1) := by nlinarith [mul_nonneg hpi.le hcα]
    refine le_trans ?_ (le_abs_self _)
    rw [him]
    linarith

/-- **`D_N` on a ray with margin `≥ d`**: holomorphic, and
`|D_N| ≤ (½e^{L(d)N|t|})ᴺ e^{NL(d)|t||r|}`. -/
lemma n77_q17_DN_ray {x : ℂ} {δ d : ℝ} (hd0 : 0 < d) (hd1 : d ≤ 1)
    (hcα : 0 ≤ Real.cos (arg x / 2 - δ)) (hcγ : 0 ≤ Real.cos (arg x / 2 + δ)) {N : ℕ}
    (hf : d ≤ n77_q17_f (arg x / 2) (((N : ℝ) - 1 / 2) * ‖n62_s_t x‖) δ) (r : ℝ) :
    DifferentiableAt ℂ (fun s ↦ n43_D (n62_s_t x) (I * n62_s_t x * s) N)
        ((r : ℂ) * n62_s_eg x δ) ∧
      ‖n43_D (n62_s_t x) (I * n62_s_t x * ((r : ℂ) * n62_s_eg x δ)) N‖ ≤
        (1 / 2 * Real.exp (n77_m9_L d * (N * ‖n62_s_t x‖))) ^ N *
          Real.exp (N * (n77_m9_L d * ‖n62_s_t x‖) * |r|) := by
  have hL := (n77_m9_L_pos hd0 hd1).le
  have hseg : ∀ j < N, ∀ σ ∈ Icc (0 : ℝ) 1, ∀ m : ℤ, d ≤
      ‖(σ : ℂ) * (I * n62_s_t x * ((r : ℂ) * n62_s_eg x δ) +
        n62_s_t x * ((j : ℂ) + 1 - 1 / 2)) - I * π * (2 * m + 1)‖ := fun j hj σ hσ m ↦
    hf.trans (n77_q17_seg_dist hcα hcγ r hj hσ m)
  refine ⟨?_, ?_⟩
  · have hD := n77_q11_D_diff (t := n62_s_t x) (N := N) hd0 (w₀ := I * n62_s_t x *
      ((r : ℂ) * n62_s_eg x δ)) fun j hj m ↦ by
        have := hseg j hj 1 ⟨zero_le_one, le_rfl⟩ m
        simpa using this
    exact hD.comp _ (by fun_prop)
  · have hw : ‖I * n62_s_t x * ((r : ℂ) * n62_s_eg x δ)‖ = ‖n62_s_t x‖ * |r| := by
      rw [norm_mul, norm_mul, norm_I, one_mul, norm_mul, n77_m9_norm_eg, mul_one, norm_real,
        Real.norm_eq_abs]
    have hfac : ∀ j ∈ Finset.range N,
        ‖n43_g (cexp (-(I * n62_s_t x * ((r : ℂ) * n62_s_eg x δ) +
          n62_s_t x * ((j : ℂ) + 1 - 1 / 2))))‖ ≤
        1 / 2 * Real.exp (n77_m9_L d * (N * ‖n62_s_t x‖)) *
          Real.exp (n77_m9_L d * ‖n62_s_t x‖ * |r|) := by
      intro j hj
      rw [Finset.mem_range] at hj
      refine (n77_m9_lemmaG hd0 hd1 fun σ hσ m ↦ hseg j hj σ hσ m).trans ?_
      rw [mul_assoc (1 / 2 : ℝ), ← Real.exp_add]
      gcongr
      have h1 : ‖n62_s_t x * ((j : ℂ) + 1 - 1 / 2)‖ ≤ N * ‖n62_s_t x‖ := by
        rw [norm_mul, show (j : ℂ) + 1 - 1 / 2 = ((j + 1 / 2 : ℝ) : ℂ) by push_cast; ring,
          norm_real, Real.norm_of_nonneg (by positivity)]
        have : (j : ℝ) + 1 / 2 ≤ N := by
          have : (j : ℝ) + 1 ≤ N := by exact_mod_cast hj
          linarith
        nlinarith [norm_nonneg (n62_s_t x)]
      have h2 := norm_add_le (I * n62_s_t x * ((r : ℂ) * n62_s_eg x δ))
        (n62_s_t x * ((j : ℂ) + 1 - 1 / 2))
      rw [hw] at h2
      have h3 : ‖I * n62_s_t x * ((r : ℂ) * n62_s_eg x δ) + n62_s_t x * ((j : ℂ) + 1 - 1 / 2)‖ ≤
          ‖n62_s_t x‖ * |r| + N * ‖n62_s_t x‖ := by linarith
      nlinarith [mul_le_mul_of_nonneg_left h3 hL]
    unfold n43_D
    rw [norm_prod]
    calc _ ≤ ∏ _j ∈ Finset.range N, 1 / 2 * Real.exp (n77_m9_L d * (N * ‖n62_s_t x‖)) *
          Real.exp (n77_m9_L d * ‖n62_s_t x‖ * |r|) :=
          Finset.prod_le_prod₀ (fun _ _ ↦ norm_nonneg _) hfac
      _ = _ := by
        rw [Finset.prod_const, Finset.card_range, mul_pow, ← Real.exp_nat_mul]
        ring_nf

/-- **Turning a half-ray of `H_a·G`** between any two rays `δ₁ ≤ δ₂` of the box, with `G`
controlled only on the rays between them. -/
theorem n77_q17_rotate_le {αm γm εm C0 x0 : ℝ} (hP : n77_q10_Par αm γm εm)
    (hC0 : 0 < C0) (hΦ : n77_q10_PhiProp αm γm εm C0 x0) {x : ℂ}
    (hx0 : x ≠ 0) (hxs : ‖x‖ ≤ x0) (hε : |arg x| ≤ εm) {δ₁ δ₂ : ℝ} (h1 : 0 < δ₁)
    (h12 : δ₁ ≤ δ₂) (hα1 : |arg x / 2 - δ₁| ≤ αm) (hα2 : |arg x / 2 - δ₂| ≤ αm)
    (hγ1 : |arg x / 2 + δ₁| ≤ γm) (hγ2 : |arg x / 2 + δ₂| ≤ γm) (a : ℝ) {G : ℂ → ℂ} {B M : ℝ}
    (hG : ∀ δ : ℝ, δ₁ ≤ δ → δ ≤ δ₂ → ∀ r : ℝ, DifferentiableAt ℂ G ((r : ℂ) * n62_s_eg x δ) ∧
      ‖G ((r : ℂ) * n62_s_eg x δ)‖ ≤ B * Real.exp (M * |r|))
    (ε : ℝ) (hε1 : ε = 1 ∨ ε = -1) :
    IntegrableOn (fun r : ℝ ↦ n77_m9_H x a (0 + r * (ε * n62_s_eg x δ₁)) *
        G (0 + r * (ε * n62_s_eg x δ₁)) * (ε * n62_s_eg x δ₁)) (Ioi 0) ∧
      IntegrableOn (fun r : ℝ ↦ n77_m9_H x a (0 + r * (ε * n62_s_eg x δ₂)) *
        G (0 + r * (ε * n62_s_eg x δ₂)) * (ε * n62_s_eg x δ₂)) (Ioi 0) ∧
      ∫ r in Ioi (0 : ℝ), n77_m9_H x a (0 + r * (ε * n62_s_eg x δ₁)) *
          G (0 + r * (ε * n62_s_eg x δ₁)) * (ε * n62_s_eg x δ₁) =
        ∫ r in Ioi (0 : ℝ), n77_m9_H x a (0 + r * (ε * n62_s_eg x δ₂)) *
          G (0 + r * (ε * n62_s_eg x δ₂)) * (ε * n62_s_eg x δ₂) := by
  have hpi := Real.pi_pos
  obtain ⟨-, -, -, h83, -, -⟩ := id hP
  have b1 := abs_le.1 hγ1; have b2 := abs_le.1 hγ2
  have a1 := abs_le.1 hα1; have a2 := abs_le.1 hα2
  set m₁ := δ₁ + (δ₂ - δ₁) / 3
  set m₂ := δ₁ + 2 * (δ₂ - δ₁) / 3
  have hw : (δ₂ - δ₁) / 3 ≤ n77_m9_deg 80 := by
    unfold n77_m9_deg; push_cast; linarith
  have hα : ∀ δ, δ₁ ≤ δ → δ ≤ δ₂ → |arg x / 2 - δ| ≤ αm := fun δ h h' ↦
    abs_le.2 ⟨by linarith, by linarith⟩
  have hγ : ∀ δ, δ₁ ≤ δ → δ ≤ δ₂ → |arg x / 2 + δ| ≤ γm := fun δ h h' ↦
    abs_le.2 ⟨by linarith, by linarith⟩
  have r1 := n77_q11_rotate_half_mul hP hC0 hΦ hx0 hxs hε (δ₁ := δ₁) (δ₂ := m₁) h1
    (by simp only [m₁]; linarith) (by simp only [m₁]; linarith) hα1
    (hα _ (by simp only [m₁]; linarith) (by simp only [m₁]; linarith)) hγ1
    (hγ _ (by simp only [m₁]; linarith) (by simp only [m₁]; linarith)) a
    (fun δ h h' ↦ hG δ h (by simp only [m₁] at h'; linarith)) ε hε1
  have r2 := n77_q11_rotate_half_mul hP hC0 hΦ hx0 hxs hε (δ₁ := m₁) (δ₂ := m₂)
    (by simp only [m₁]; linarith) (by simp only [m₁, m₂]; linarith)
    (by simp only [m₁, m₂]; linarith)
    (hα _ (by simp only [m₁]; linarith) (by simp only [m₁]; linarith))
    (hα _ (by simp only [m₂]; linarith) (by simp only [m₂]; linarith))
    (hγ _ (by simp only [m₁]; linarith) (by simp only [m₁]; linarith))
    (hγ _ (by simp only [m₂]; linarith) (by simp only [m₂]; linarith)) a
    (fun δ h h' ↦ hG δ (by simp only [m₁] at h; linarith) (by simp only [m₂] at h'; linarith))
    ε hε1
  have r3 := n77_q11_rotate_half_mul hP hC0 hΦ hx0 hxs hε (δ₁ := m₂) (δ₂ := δ₂)
    (by simp only [m₂]; linarith) (by simp only [m₂]; linarith)
    (by simp only [m₂]; linarith)
    (hα _ (by simp only [m₂]; linarith) (by simp only [m₂]; linarith)) hα2
    (hγ _ (by simp only [m₂]; linarith) (by simp only [m₂]; linarith)) hγ2 a
    (fun δ h h' ↦ hG δ (by simp only [m₂] at h; linarith) h') ε hε1
  exact ⟨r1.1, r3.2.1, r1.2.2.trans (r2.2.2.trans r3.2.2)⟩

/-- **The shift identity on V-shaped contours** (Lemma P386 (1)(a)) under the text's condition
`(N − ½)|t| cos γ < π cos α` on both rays. -/
theorem n77_q17_shiftV {αm γm εm C0 x0 : ℝ} (hP : n77_q10_Par αm γm εm) (hC0 : 0 < C0)
    (hΦ : n77_q10_PhiProp αm γm εm C0 x0) {x : ℂ} (hx0 : x ≠ 0) (hxs : ‖x‖ ≤ x0)
    (hx4 : ‖x‖ ≤ 1 / 4) (hε : |arg x| ≤ εm) {δL δR : ℝ} (hL1 : 0 < δL)
    (hL2 : |arg x / 2 - δL| ≤ αm) (hL3 : |arg x / 2 + δL| ≤ γm) (hR1 : 0 < δR)
    (hR2 : |arg x / 2 - δR| ≤ αm) (hR3 : |arg x / 2 + δR| ≤ γm) (a : ℝ) {N : ℕ}
    (hcL : n69_a_cond x δL N) (hcR : n69_a_cond x δR N) :
    cexp (n62_s_t x / 8) * n77_q10_IV (n77_m9_H x a) x δL δR =
      ∑ n ∈ Finset.range N, -(cexp (2 * π * I * a))⁻¹ ^ (n + 1) * n43_tau n (n62_s_t x) +
        (cexp (2 * π * I * a))⁻¹ ^ N * cexp (n62_s_t x / 8) *
          n77_q10_IV (fun s ↦ n77_m9_H x a s * n43_D (n62_s_t x) (I * n62_s_t x * s) N)
            x δL δR := by
  have hpi := Real.pi_pos
  obtain ⟨hαp, hαm, hγp, hγm, -, hεm⟩ := id hP
  have hslit : x ∈ slitPlane := Complex.mem_slitPlane_iff_arg.2
    ⟨fun h ↦ by rw [h, abs_of_pos hpi] at hε; linarith, hx0⟩
  have hδ' : δR < π / 2 - |arg x / 2| := by
    have a1 := abs_le.1 hR2; have a2 := abs_le.1 hR3
    rcases abs_cases (arg x / 2) with ⟨h, -⟩ | ⟨h, -⟩ <;> rw [h] <;> linarith
  have hS := n77_m9_shiftW hslit hx4 hR1 hδ' hcR a
  rw [n77_q10_IV_hom hP hC0 hΦ hx0 hxs hε hL1 hL2 hL3 hR1 hR2 hR3 hR1 hR2 hR3 a]
  -- the margin and `D_N` on the sector between the rays
  set Bn := ((N : ℝ) - 1 / 2) * ‖n62_s_t x‖
  set A := arg x / 2
  have fL : 0 < n77_q17_f A Bn δL := by
    have := hcL; unfold n69_a_cond at this; simp only [n77_q17_f, Bn, A]; linarith
  have fR : 0 < n77_q17_f A Bn δR := by
    have := hcR; unfold n69_a_cond at this; simp only [n77_q17_f, Bn, A]; linarith
  set d := min 1 (min (n77_q17_f A Bn δL) (n77_q17_f A Bn δR))
  have hd0 : 0 < d := lt_min one_pos (lt_min fL fR)
  have hd1 : d ≤ 1 := min_le_left _ _
  set G : ℂ → ℂ := fun s ↦ n43_D (n62_s_t x) (I * n62_s_t x * s) N
  have hbox : ∀ δ₁ δ₂ : ℝ, |A - δ₁| ≤ αm → |A + δ₁| ≤ γm → |A - δ₂| ≤ αm → |A + δ₂| ≤ γm →
      ∀ δ, δ₁ ≤ δ → δ ≤ δ₂ → 0 ≤ Real.cos (A - δ) ∧ 0 ≤ Real.cos (A + δ) := by
    intro δ₁ δ₂ a1 b1 a2 b2 δ h h'
    have a1 := abs_le.1 a1; have a2 := abs_le.1 a2
    have b1 := abs_le.1 b1; have b2 := abs_le.1 b2
    exact ⟨Real.cos_nonneg_of_mem_Icc ⟨by linarith, by linarith⟩,
      Real.cos_nonneg_of_mem_Icc ⟨by linarith, by linarith⟩⟩
  have hG : ∀ δ₁ δ₂ : ℝ, (δ₁ = δL ∧ δ₂ = δR) ∨ (δ₁ = δR ∧ δ₂ = δL) → ∀ δ : ℝ, δ₁ ≤ δ →
      δ ≤ δ₂ → ∀ r : ℝ, DifferentiableAt ℂ G ((r : ℂ) * n62_s_eg x δ) ∧
      ‖G ((r : ℂ) * n62_s_eg x δ)‖ ≤
        (1 / 2 * Real.exp (n77_m9_L d * (N * ‖n62_s_t x‖))) ^ N *
          Real.exp (N * (n77_m9_L d * ‖n62_s_t x‖) * |r|) := by
    intro δ₁ δ₂ hδ δ h h' r
    have hπ : δ₂ - δ₁ < π := by
      rcases hδ with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · have := abs_le.1 hL3; have := abs_le.1 hR3; linarith
      · have := abs_le.1 hL3; have := abs_le.1 hR3; linarith
    have hm : min (n77_q17_f A Bn δ₁) (n77_q17_f A Bn δ₂) =
        min (n77_q17_f A Bn δL) (n77_q17_f A Bn δR) := by
      rcases hδ with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · rfl
      · exact min_comm _ _
    have hmar := n77_q17_margin (A := A) (B := Bn) h h' hπ (by rw [hm]; exact (lt_min fL fR).le)
    rw [hm] at hmar
    obtain ⟨c1, c2⟩ : 0 ≤ Real.cos (A - δ) ∧ 0 ≤ Real.cos (A + δ) := by
      rcases hδ with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact hbox _ _ hL2 hL3 hR2 hR3 δ h h'
      · exact hbox _ _ hR2 hR3 hL2 hL3 δ h h'
    exact n77_q17_DN_ray hd0 hd1 c1 c2 ((min_le_right _ _).trans hmar) r
  -- turn the left half of `H_a·D_N` from `δ_L` to `δ_R`
  have eL : ∫ r in Ioi (0 : ℝ), n77_m9_H x a (0 + r * ((-1 : ℝ) * n62_s_eg x δL)) *
        G (0 + r * ((-1 : ℝ) * n62_s_eg x δL)) * ((-1 : ℝ) * n62_s_eg x δL) =
      ∫ r in Ioi (0 : ℝ), n77_m9_H x a (0 + r * ((-1 : ℝ) * n62_s_eg x δR)) *
        G (0 + r * ((-1 : ℝ) * n62_s_eg x δR)) * ((-1 : ℝ) * n62_s_eg x δR) := by
    rcases le_total δL δR with h | h
    · exact (n77_q17_rotate_le hP hC0 hΦ hx0 hxs hε hL1 h hL2 hR2 hL3 hR3 a
        (hG δL δR (Or.inl ⟨rfl, rfl⟩)) (-1) (Or.inr rfl)).2.2
    · exact (n77_q17_rotate_le hP hC0 hΦ hx0 hxs hε hR1 h hR2 hL2 hR3 hL3 a
        (hG δR δL (Or.inr ⟨rfl, rfl⟩)) (-1) (Or.inr rfl)).2.2.symm
  have hGR : ∀ δ : ℝ, δR ≤ δ → δ ≤ δR → ∀ r : ℝ, DifferentiableAt ℂ G ((r : ℂ) * n62_s_eg x δ) ∧
      ‖G ((r : ℂ) * n62_s_eg x δ)‖ ≤
        (1 / 2 * Real.exp (n77_m9_L d * (N * ‖n62_s_t x‖))) ^ N *
          Real.exp (N * (n77_m9_L d * ‖n62_s_t x‖) * |r|) := fun δ h h' r ↦ by
    have e : δ = δR := le_antisymm h' h
    rcases le_total δL δR with hh | hh
    · exact hG δL δR (Or.inl ⟨rfl, rfl⟩) δ (by linarith) h' r
    · exact hG δR δL (Or.inr ⟨rfl, rfl⟩) δ h (by linarith) r
  obtain ⟨i1, -⟩ := n77_q17_rotate_le hP hC0 hΦ hx0 hxs hε hR1 le_rfl hR2 hR2 hR3 hR3 a hGR 1
    (Or.inl rfl)
  obtain ⟨i2, -⟩ := n77_q17_rotate_le hP hC0 hΦ hx0 hxs hε hR1 le_rfl hR2 hR2 hR3 hR3 a hGR (-1)
    (Or.inr rfl)
  simp only [ofReal_one, one_mul, ofReal_neg, neg_mul] at eL i1 i2
  have Lδ := n63_e_line_integrable (f := fun s ↦ n77_m9_H x a s * G s) i1 i2
  have sδ := integral_line_eq_rays (f := fun s ↦ n77_m9_H x a s * G s) (g := 0) Lδ
  simp only [zero_add] at sδ eL
  have hD : n77_q10_IV (fun s ↦ n77_m9_H x a s * G s) x δL δR =
      ∫ r : ℝ, n77_m9_H x a (r * n62_s_eg x δR) * G (r * n62_s_eg x δR) * n62_s_eg x δR := by
    rw [n77_q10_IV, sδ, eL]
  simp only [G] at hD
  rw [hD]
  exact hS

/-- **Lemma P386 (1)(a), shift identity, under the text's condition on `N`.** For `H_a` and for
`H̃_a`, on every decoupled V-shaped contour `Γ_{γ_L,γ_R}` with both rays admissible inside the
parameter box of `n77_q10_Par`: `e^{t/8}∫H = Σ_{n<N}(−z^{−n−1})τ_n + z^{−N}e^{t/8}∫H·D_N` for
every `N` with `(N − ½)|t| cos γ_L < π cos α_L` and `(N − ½)|t| cos γ_R < π cos α_R`.
Scope: `|x| ≤ min(x₀, 1/4)` as in `n77_q11_P386_shift` (which it supersedes); the `ψ₀*` versions
(`H^{(0)}_{1/2}`, `H̃^{(0)}_{1/2}`) are not covered.
[formalises: v280 Lemma P386 (1a, the shift identity for H and H̃)] -/
theorem n77_q17_P386_shift {αm γm εm C0 x0 : ℝ} (hP : n77_q10_Par αm γm εm) (hC0 : 0 < C0)
    (hΦ : n77_q10_PhiProp αm γm εm C0 x0) {x : ℂ} (hx0 : x ≠ 0) (hxs : ‖x‖ ≤ x0)
    (hx4 : ‖x‖ ≤ 1 / 4) (hε : |arg x| ≤ εm) {δL δR : ℝ} (hL1 : 0 < δL)
    (hL2 : |arg x / 2 - δL| ≤ αm) (hL3 : |arg x / 2 + δL| ≤ γm) (hR1 : 0 < δR)
    (hR2 : |arg x / 2 - δR| ≤ αm) (hR3 : |arg x / 2 + δR| ≤ γm) (a : ℝ) {N : ℕ}
    (hcL : n69_a_cond x δL N) (hcR : n69_a_cond x δR N) :
    (cexp (n62_s_t x / 8) * n77_q10_IV (n77_m9_H x a) x δL δR =
      ∑ n ∈ Finset.range N, -(cexp (2 * π * I * a))⁻¹ ^ (n + 1) * n43_tau n (n62_s_t x) +
        (cexp (2 * π * I * a))⁻¹ ^ N * cexp (n62_s_t x / 8) *
          n77_q10_IV (fun s ↦ n77_m9_H x a s * n43_D (n62_s_t x) (I * n62_s_t x * s) N)
            x δL δR) ∧
    (cexp (n62_s_t x / 8) * n77_q10_IV (n77_m9_Ht x a) x δL δR =
      ∑ n ∈ Finset.range N, -(cexp (2 * π * I * a))⁻¹ ^ (n + 1) * n43_tau n (n62_s_t x) +
        (cexp (2 * π * I * a))⁻¹ ^ N * cexp (n62_s_t x / 8) *
          n77_q10_IV (fun s ↦ n77_m9_Ht x a s * n43_D (n62_s_t x) (I * n62_s_t x * s) N)
            x δL δR) := by
  refine ⟨n77_q17_shiftV hP hC0 hΦ hx0 hxs hx4 hε hL1 hL2 hL3 hR1 hR2 hR3 a hcL hcR, ?_⟩
  have hz : cexp (2 * π * I * ((a + 1 : ℝ) : ℂ)) = cexp (2 * π * I * a) := by
    rw [show 2 * π * I * ((a + 1 : ℝ) : ℂ) = 2 * π * I * a + 2 * π * I by push_cast; ring,
      Complex.exp_add, Complex.exp_two_pi_mul_I, mul_one]
  have h := n77_q17_shiftV hP hC0 hΦ hx0 hxs hx4 hε hL1 hL2 hL3 hR1 hR2 hR3 (a + 1) hcL hcR
  rw [hz] at h
  have e1 : n77_m9_Ht x a = n77_m9_H x (a + 1) := funext (n77_m9_Ht_eq x a)
  simp only [e1]
  exact h

end MockTheta.N77
