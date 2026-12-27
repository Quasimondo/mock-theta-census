module

public import MockTheta.N77AK3Sigma
public import MockTheta.N7V251B
public import QSeries.Analytic.PeriodRationalFricke
public import QSeries.Analytic.MaassFPlusDecay
import Mathlib.Tactic

/-!
# v289 Lemma P410 (3): the Fricke law at the positive rationals

`G = (f(w/√2), −f(−w/√2))` is the vector `F⁺` on `ℍ`, `F⁻` on `ℍ₋` of the rescaled Cohen data
(`n77_ak3_G_upper`, `n77_ak3_G_lower`), so `G(w) = Φ(w) + w⁻¹WG(−1/w)` with the period function
`Φ` of `N77AK2Maass`; `G(w + √2) = DG(w)` (`f(z + 1) = e(1/24)f(z)`), `G` decays exponentially
and `Φ` has a limit at `0` inside the cones (`maass_period_at_zero`). The level-2 version of the
Lewis–Zagier argument (`ntlim_rational_fricke`) gives limits of `f` inside every double cone at
every rational `x`, and the vertical limit from above identifies them with Cohen's terminating
value `f(x) = e(x/24)σ(e(x))` (v251 Lemma P341 (2)): `n77_ak3_f_ntlim`. Letting `z = x + iε`,
`ε → 0⁺`, in the Fricke law gives P410 (3) (`n77_ak3_P410_three`).
-/

@[expose] public section

open Complex Set Filter Topology QSeries.Analytic
open scoped Real

noncomputable section

namespace MockTheta.N77

open MockTheta.N6 MockTheta.N7 MockTheta.BlrRadial

/-! ### Periodicity of `f` -/

lemma n77_ak3_f_add_one {z : ℂ} (hz : z.im ≠ 0) :
    n77_ak2_f (z + 1) = cexp (π * I / 12) * n77_ak2_f z := by
  have e1 : cexp (π * I * (z + 1) / 12) = cexp (π * I / 12) * cexp (π * I * z / 12) := by
    rw [← Complex.exp_add]; congr 1; ring
  rcases hz.lt_or_gt with h | h
  · have h' : (z + 1).im < 0 := by simpa using h
    have e2 : cexp (-(2 * π * I * (z + 1))) = cexp (-(2 * π * I * z)) := by
      rw [show -(2 * π * I * (z + 1)) = -(2 * π * I * z) + (-1 : ℤ) * (2 * π * I) by
        push_cast; ring, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]
    rw [n77_ak3_f_lower h', n77_ak3_f_lower h, e1, e2]; ring
  · have h' : 0 < (z + 1).im := by simpa using h
    have e2 : cexp (2 * π * I * (z + 1)) = cexp (2 * π * I * z) := by
      rw [show 2 * π * I * (z + 1) = 2 * π * I * z + (1 : ℤ) * (2 * π * I) by
        push_cast; ring, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]
    rw [n77_ak3_f_upper h', n77_ak3_f_upper h, e1, e2]; ring

lemma n77_ak3_f_sub_one {z : ℂ} (hz : z.im ≠ 0) :
    n77_ak2_f (z - 1) = cexp (-(π * I / 12)) * n77_ak2_f z := by
  have h := n77_ak3_f_add_one (z := z - 1) (by simpa using hz)
  rw [sub_add_cancel] at h
  rw [h, ← mul_assoc, ← Complex.exp_add, neg_add_cancel, Complex.exp_zero, one_mul]

/-! ### The vector `G` -/

/-- `G(w) = (f(w/√2), −f(−w/√2))`. -/
def n77_ak3_G (k : Fin 2) (w : ℂ) : ℂ :=
  if k = 0 then n77_ak2_f (w / √2) else -n77_ak2_f (-w / √2)

lemma n77_ak3_sqrt2_ne : (√2 : ℂ) ≠ 0 := by exact_mod_cast (Real.sqrt_pos.2 two_pos).ne'

lemma n77_ak3_im_div (w : ℂ) : (w / √2).im = w.im / √2 := by
  rw [show (√2 : ℂ) = ((√2 : ℝ) : ℂ) from rfl, Complex.div_ofReal_im]

lemma n77_ak3_G_upper (k : Fin 2) {w : ℂ} (hw : 0 < w.im) :
    n77_ak3_G k w = maassFPlus n77_ak2_DD (1 / 2) k w := by
  have hs := n77_ak3_sqrt2_ne
  have hs0 : (0 : ℝ) < √2 := Real.sqrt_pos.2 two_pos
  fin_cases k
  · simp only [n77_ak3_G, Fin.zero_eta, Fin.isValue, if_true]
    rw [n77_ak2_f_upper (by rw [n77_ak3_im_div]; positivity), mul_div_cancel₀ _ hs]
  · simp only [n77_ak3_G, Fin.mk_one, Fin.isValue, one_ne_zero, if_false]
    have him : (-w / √2).im < 0 := by
      rw [n77_ak3_im_div, neg_im]; exact div_neg_of_neg_of_pos (by linarith) hs0
    rw [n77_ak2_f_lower him, neg_neg, mul_div_cancel₀ _ hs, neg_neg]

lemma n77_ak3_G_lower (k : Fin 2) {w : ℂ} (hw : w.im < 0) :
    n77_ak3_G k w = maassFMinus n77_ak2_DD (1 / 2) k w := by
  have hs := n77_ak3_sqrt2_ne
  have hs0 : (0 : ℝ) < √2 := Real.sqrt_pos.2 two_pos
  rw [maassFMinus_eq]
  fin_cases k
  · simp only [n77_ak3_G, Fin.zero_eta, Fin.isValue, if_true]
    rw [n77_ak2_f_lower (by rw [n77_ak3_im_div]; exact div_neg_of_neg_of_pos hw hs0),
      mul_div_cancel₀ _ hs, n77_ak2_refl0]
  · simp only [n77_ak3_G, Fin.mk_one, Fin.isValue, one_ne_zero, if_false]
    have him : 0 < (-w / √2).im := by
      rw [n77_ak3_im_div, neg_im]; exact div_pos (by linarith) hs0
    rw [n77_ak2_f_upper him, mul_div_cancel₀ _ hs, n77_ak2_refl1]

lemma n77_ak3_im_neg_inv (w : ℂ) : (-1 / w).im = w.im / Complex.normSq w := by
  simp [div_eq_mul_inv, Complex.inv_im]

/-- The period relation `G(w) = Φ(w) + w⁻¹WG(−1/w)`. -/
lemma n77_ak3_G_rel (h : n77_ak2_Cohen) (k : Fin 2) {w : ℂ} (hw : w.im ≠ 0) :
    n77_ak3_G k w = n77_ak2_Phi h k w + w⁻¹ * ∑ j, n77_ak2_W k j * n77_ak3_G j (-1 / w) := by
  have hw0 : w ≠ 0 := fun h0 ↦ hw (by simp [h0])
  have hn : 0 < Complex.normSq w := Complex.normSq_pos.2 hw0
  have hcp : w ^ (-(2 * (1 / 2 : ℂ))) = w⁻¹ := by
    rw [show -(2 * (1 / 2 : ℂ)) = -1 by ring, cpow_neg_one]
  rcases hw.lt_or_gt with hneg | hpos
  · have hi : (-1 / w).im < 0 := by rw [n77_ak3_im_neg_inv]; exact div_neg_of_neg_of_pos hneg hn
    rw [(n77_ak2_Phi_spec h).2.2.1 k w hneg, hcp, n77_ak3_G_lower k hneg]
    simp_rw [n77_ak3_G_lower _ hi]
    ring
  · have hi : 0 < (-1 / w).im := by rw [n77_ak3_im_neg_inv]; exact div_pos hpos hn
    rw [(n77_ak2_Phi_spec h).2.1 k w hpos, hcp, n77_ak3_G_upper k hpos]
    simp_rw [n77_ak3_G_upper _ hi]
    ring

/-- The multipliers `e(±1/24)`. -/
def n77_ak3_d (k : Fin 2) : ℂ := if k = 0 then cexp (π * I / 12) else cexp (-(π * I / 12))

lemma n77_ak3_G_per (k : Fin 2) {w : ℂ} (hw : w.im ≠ 0) :
    n77_ak3_G k (w + √2) = n77_ak3_d k * n77_ak3_G k w := by
  have hs := n77_ak3_sqrt2_ne
  have hs0 : (0 : ℝ) < √2 := Real.sqrt_pos.2 two_pos
  have him : (w / √2).im ≠ 0 := by rw [n77_ak3_im_div]; exact div_ne_zero hw hs0.ne'
  have him' : (-w / √2).im ≠ 0 := by
    rw [n77_ak3_im_div, neg_im]; exact div_ne_zero (neg_ne_zero.2 hw) hs0.ne'
  fin_cases k
  · simp only [n77_ak3_G, n77_ak3_d, Fin.zero_eta, Fin.isValue, if_true]
    rw [show (w + √2) / √2 = w / √2 + 1 by field_simp, n77_ak3_f_add_one him]
  · simp only [n77_ak3_G, n77_ak3_d, Fin.mk_one, Fin.isValue, one_ne_zero, if_false]
    rw [show -(w + √2) / √2 = -w / √2 - 1 by field_simp; ring, n77_ak3_f_sub_one him']
    ring

/-! ### Limits inside the cones -/

lemma n77_ak3_Phi_psi (h : n77_ak2_Cohen) :
    ∀ k z, 0 < z.im → n77_ak2_Phi h k z = maassPsiPlus n77_ak2_DD (1 / 2) n77_ak2_W k z :=
  fun k z hz ↦ (n77_ak2_Phi_spec h).2.1 k z hz

lemma n77_ak3_Phi_lim0 (h : n77_ak2_Cohen) (k : Fin 2) :
    HasNTLimit (n77_ak2_Phi h k) 0 (2 * maassL1 n77_ak2_DD (1 / 2) k 0) := by
  refine hasNTLimit_zero_of_sector fun δ hδ ↦ ?_
  obtain ⟨M, hM⟩ := maass_period_at_zero (n77_ak2_maassFE h) n77_ak2_W_sq
    (n77_ak2_Phi_spec h).1 (n77_ak3_Phi_psi h) hδ (c := 1) le_rfl
  exact ⟨M, fun z hz harg hz1 ↦ by simpa [Real.rpow_one] using hM k z hz harg hz1⟩

lemma n77_ak3_G_dec : ∃ C c : ℝ, 0 < c ∧ ∀ k w, 1 ≤ |w.im| →
    ‖n77_ak3_G k w‖ ≤ C * Real.exp (-(c * |w.im|)) := by
  have hδ : ∀ k : Fin 2, (n77_ak2_DD k).δ = 1 / (24 * √2) := fun k ↦ by
    fin_cases k <;> rfl
  choose C hC using fun k ↦ norm_maassFPlus_le_exp n77_ak2_DD (1 / 2) k
  choose C' hC' using fun k ↦ norm_maassFMinus_le_exp n77_ak2_DD (1 / 2) k
  refine ⟨∑ k, (|C k| + |C' k|), 2 * π * (1 / (24 * √2)), by positivity, fun k w hw ↦ ?_⟩
  have hS : |C k| + |C' k| ≤ ∑ k, (|C k| + |C' k|) :=
    Finset.single_le_sum (f := fun k ↦ |C k| + |C' k|) (fun _ _ ↦ by positivity)
      (Finset.mem_univ k)
  rcases le_or_gt 0 w.im with h0 | h0
  · have hw1 : 1 ≤ w.im := by rwa [abs_of_nonneg h0] at hw
    rw [n77_ak3_G_upper k (by linarith), abs_of_nonneg h0]
    refine (hC k w hw1).trans ?_
    rw [hδ, show 2 * π * (1 / (24 * √2)) * w.im = 2 * π * (1 / (24 * √2)) * w.im by ring]
    gcongr
    exact (le_abs_self _).trans ((le_add_of_nonneg_right (abs_nonneg _)).trans hS)
  · have hw1 : w.im ≤ -1 := by rw [abs_of_neg h0] at hw; linarith
    rw [n77_ak3_G_lower k h0]
    refine (hC' k w hw1).trans ?_
    rw [hδ]
    gcongr
    exact (le_abs_self _).trans ((le_add_of_nonneg_left (abs_nonneg _)).trans hS)

/-- Limits of `G` inside the cones at every `√2·x`, `x ∈ ℚ`. -/
lemma n77_ak3_G_ntp (h : n77_ak2_Cohen) (x : ℚ) : NTP n77_ak3_G (√2 * x) := by
  refine ntlim_rational_fricke (d := n77_ak3_d) (N := n77_ak2_W) (Ψ := n77_ak2_Phi h)
    (fun k ↦ ?_) (fun k w hw ↦ n77_ak3_G_per k hw) n77_ak2_W_sq
    (fun k w hw ↦ n77_ak3_G_rel h k hw) (fun k x hx ↦ ?_) (n77_ak3_Phi_lim0 h)
    n77_ak3_G_dec x
  · fin_cases k <;> simp [n77_ak3_d, Complex.exp_ne_zero]
  · refine ((n77_ak2_Phi_spec h).1 k).differentiableAt ?_ |>.continuousAt
    exact isOpen_slitPlane.mem_nhds (ofReal_mem_slitPlane.2 hx)

/-- The vertical limit from above: `f(x + iε) → e(x/24)σ(e(x))` as `ε → 0⁺`. -/
lemma n77_ak3_f_vertical (x : ℚ) :
    Tendsto (fun ε : ℝ ↦ n77_ak2_f ((x : ℂ) + ε * I)) (𝓝[>] 0) (𝓝 (n77_ae1_f x)) := by
  set ζ := cexp (2 * π * I * (x : ℂ))
  have hζ : IsPrimitiveRoot ζ x.den := Complex.isPrimitiveRoot_exp_rat x
  have hlim := ((n6_lemmaP341_2 x.pos hζ).2.2.1.1)
  have ht : Tendsto (fun ε : ℝ ↦ 2 * π * ε) (𝓝[>] 0) (𝓝[>] 0) := by
    refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
    · have : Tendsto (fun ε : ℝ ↦ 2 * π * ε) (𝓝 0) (𝓝 (2 * π * 0)) :=
        (continuous_const.mul continuous_id).tendsto 0
      simpa using this.mono_left nhdsWithin_le_nhds
    · filter_upwards [self_mem_nhdsWithin] with ε hε
      exact mul_pos (by positivity) hε
  have h1 := hlim.comp ht
  have h2 : Tendsto (fun ε : ℝ ↦ cexp (π * I * ((x : ℂ) + ε * I) / 12)) (𝓝[>] 0)
      (𝓝 (cexp (π * I * ((x : ℂ) + (0 : ℝ) * I) / 12))) :=
    ((by fun_prop : Continuous fun ε : ℝ ↦ cexp (π * I * ((x : ℂ) + ε * I) / 12)).tendsto
      0).mono_left nhdsWithin_le_nhds
  have h3 := h2.mul h1
  have e0 : cexp (π * I * ((x : ℂ) + (0 : ℝ) * I) / 12) * n6_sigM ζ x.den = n77_ae1_f x := by
    rw [n77_ae1_f]; congr 2; push_cast; ring
  rw [e0] at h3
  refine h3.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with ε hε
  have him : 0 < ((x : ℂ) + ε * I).im := by simpa using hε
  rw [n77_ak3_f_upper him]
  simp only [Function.comp, bld_Q]
  congr 2
  rw [show 2 * π * I * ((x : ℂ) + ε * I) = 2 * π * I * x + (-(2 * π * ε) : ℝ) by
    push_cast; ring_nf; rw [I_sq]; ring, Complex.exp_add, ← Complex.ofReal_exp]

/-- **Cohen's `f` has limits inside every double cone at every rational point**, equal to
`f(x) = e(x/24)σ(e(x))` (given Cohen's symmetry). -/
theorem n77_ak3_f_ntlim (h : n77_ak2_Cohen) (x : ℚ) :
    HasNTLimit n77_ak2_f x (n77_ae1_f x) := by
  obtain ⟨ℓ, hℓ⟩ := n77_ak3_G_ntp h x
  have hs0 : (0 : ℝ) < √2 := Real.sqrt_pos.2 two_pos
  have hf : HasNTLimit n77_ak2_f x (ℓ 0) := by
    have := (hℓ 0).comp_mul (c := √2) (x := x) hs0
    convert this using 1
    funext z
    simp only [n77_ak3_G, if_true]
    congr 1
    field_simp
  -- the vertical path lies in the cone `K = 0`
  have hv : Tendsto (fun ε : ℝ ↦ (x : ℂ) + ε * I) (𝓝[>] 0) (𝓝[ntCone 0 x] ((x : ℝ) : ℂ)) := by
    refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
    · have : Tendsto (fun ε : ℝ ↦ (x : ℂ) + ε * I) (𝓝 0) (𝓝 ((x : ℂ) + (0 : ℝ) * I)) :=
        ((by fun_prop : Continuous fun ε : ℝ ↦ (x : ℂ) + ε * I)).tendsto 0
      simpa using this.mono_left nhdsWithin_le_nhds
    · filter_upwards [self_mem_nhdsWithin] with ε hε
      refine ⟨by simpa using (ne_of_gt hε), ?_⟩
      simp
  have hl := tendsto_nhds_unique ((hf 0).comp hv) (n77_ak3_f_vertical x)
  rwa [hl] at hf

/-! ### Lemma P410 (3) -/

lemma n77_ak3_inv_eq (x ε : ℝ) (hx : 0 < x) :
    -1 / (2 * ((x : ℂ) + ε * I)) =
      ((-x / (2 * (x ^ 2 + ε ^ 2)) : ℝ) : ℂ) + ((ε / (2 * (x ^ 2 + ε ^ 2)) : ℝ) : ℂ) * I := by
  have hd : x ^ 2 + ε ^ 2 ≠ 0 := by positivity
  have hz : (x : ℂ) + ε * I ≠ 0 := fun h0 ↦ by
    have := congrArg Complex.re h0; simp at this; linarith
  have hd' : (x : ℂ) ^ 2 + (ε : ℂ) ^ 2 ≠ 0 := by exact_mod_cast hd
  rw [div_eq_iff (mul_ne_zero two_ne_zero hz)]
  push_cast
  field_simp
  ring_nf
  rw [I_sq]
  field_simp
  ring

/-- `−1/(2(x + iε))` tends to `−1/(2x)` inside the cone of aperture `1`. -/
lemma n77_ak3_tendsto_inv (x : ℝ) (hx : 0 < x) :
    Tendsto (fun ε : ℝ ↦ -1 / (2 * ((x : ℂ) + ε * I))) (𝓝[>] 0)
      (𝓝[ntCone 1 (-1 / (2 * x))] ((-1 / (2 * x) : ℝ) : ℂ)) := by
  refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
  · have hc : ContinuousAt (fun ε : ℝ ↦ -1 / (2 * ((x : ℂ) + ε * I))) 0 := by
      refine continuousAt_const.div (by fun_prop) ?_
      simp [hx.ne']
    have := hc.tendsto
    rw [show -1 / (2 * ((x : ℂ) + ((0 : ℝ) : ℂ) * I)) = ((-1 / (2 * x) : ℝ) : ℂ) by
      push_cast; ring] at this
    exact this.mono_left nhdsWithin_le_nhds
  · have hev : ∀ᶠ ε in 𝓝[>] (0 : ℝ), 0 < ε ∧ ε ≤ x := by
      have : Set.Ioc (0 : ℝ) x ∈ 𝓝[>] (0 : ℝ) := Ioc_mem_nhdsGT hx
      filter_upwards [this] with ε hε using hε
    filter_upwards [hev] with ε ⟨hε, hεx⟩
    rw [n77_ak3_inv_eq x ε hx]
    have hd : 0 < x ^ 2 + ε ^ 2 := by positivity
    simp only [ntCone, Set.mem_setOf_eq, add_re, ofReal_re, mul_re, ofReal_im, I_re, I_im,
      mul_zero, sub_zero, add_im, mul_im, zero_add, mul_one, add_zero]
    refine ⟨by positivity, ?_⟩
    have e : -x / (2 * (x ^ 2 + ε ^ 2)) - -1 / (2 * x) = ε ^ 2 / (2 * x * (x ^ 2 + ε ^ 2)) := by
      field_simp; ring
    rw [e, abs_of_nonneg (by positivity), abs_of_nonneg (by positivity), one_mul,
      div_le_div_iff₀ (by positivity) (by positivity)]
    have : 0 ≤ ε * (2 * (x ^ 2 + ε ^ 2)) := by positivity
    nlinarith

/-- **Lemma P410 (3)** (given Cohen's symmetry): for every rational `x > 0`,
`f(−1/(2x)) + √2·x·conj f(x) = H_{W₂}(x)`, `f(x) = e(x/24)σ(e(x))` Cohen's terminating value.

Scope: `f` at rationals is `n77_ae1_f` (Cohen's finite sum), the left side is `n77_ae1_H x`;
`H_{W₂}` is `n77_ak2_HW` (`−√2z·Φ₁(√2z)` with the Lewis–Zagier period function, holomorphic on
`ℂ ∖ (−∞, 0]`), not the Green's-form integral of the text; Cohen's symmetry enters on the
imaginary axis (`n77_ak2_Cohen`, a hypothesis). The radial-limit input is replaced by limits of
`f` inside every double cone at every rational point (`n77_ak3_f_ntlim`), from the period
relation by the Lewis–Zagier argument for the Fricke group of level 2 and v251 Lemma P341 (2).
[formalises: v289 Lemma P410 (3, given Cohen 1988 symmetry)] -/
theorem n77_ak3_P410_three (h : n77_ak2_Cohen) (x : ℚ) (hx : 0 < x) :
    n77_ae1_H x = n77_ak2_HW h (x : ℂ) := by
  have hxr : (0 : ℝ) < x := by exact_mod_cast hx
  set z : ℝ → ℂ := fun ε ↦ (x : ℂ) + ε * I
  -- the right side
  have hR : Tendsto (fun ε ↦ n77_ak2_HW h (z ε)) (𝓝[>] 0) (𝓝 (n77_ak2_HW h (x : ℂ))) := by
    have hc : ContinuousAt (n77_ak2_HW h) (x : ℂ) :=
      ((n77_ak2_HW_diff h).differentiableAt
        (isOpen_slitPlane.mem_nhds (by simpa using ofReal_mem_slitPlane.2 hxr))).continuousAt
    have hz : Tendsto z (𝓝[>] 0) (𝓝 (x : ℂ)) := by
      have : Tendsto z (𝓝 0) (𝓝 ((x : ℂ) + (0 : ℝ) * I)) :=
        ((by fun_prop : Continuous z)).tendsto 0
      simpa using this.mono_left nhdsWithin_le_nhds
    exact hc.tendsto.comp hz
  -- the first term
  have hA : Tendsto (fun ε ↦ n77_ak2_f (-1 / (2 * z ε))) (𝓝[>] 0)
      (𝓝 (n77_ae1_f (-1 / (2 * x)))) := by
    have e : ((((-1 / (2 * x) : ℚ)) : ℝ)) = -1 / (2 * (x : ℝ)) := by push_cast; ring
    have h0 := n77_ak3_tendsto_inv x hxr
    rw [← e] at h0
    have h1 := (n77_ak3_f_ntlim h (-1 / (2 * x)) 1).comp h0
    convert h1 using 2
    simp only [z, Function.comp]
    push_cast; rfl
  -- the second term
  have hB : Tendsto (fun ε ↦ (√2 * z ε) * n77_ak2_f (-z ε)) (𝓝[>] 0)
      (𝓝 ((√2 * (x : ℂ)) * (starRingEnd ℂ) (n77_ae1_f x))) := by
    have hv : Tendsto (fun ε : ℝ ↦ -z ε) (𝓝[>] 0) (𝓝[ntCone 0 ((-x : ℚ) : ℝ)]
        (((-x : ℚ) : ℝ) : ℂ)) := by
      refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
      · have : Tendsto (fun ε : ℝ ↦ -z ε) (𝓝 0) (𝓝 (-z 0)) :=
          ((by fun_prop : Continuous fun ε : ℝ ↦ -z ε)).tendsto 0
        have e : -z 0 = (((-x : ℚ) : ℝ) : ℂ) := by simp [z]
        rw [e] at this
        exact this.mono_left nhdsWithin_le_nhds
      · filter_upwards [self_mem_nhdsWithin] with ε hε
        refine ⟨by simpa [z] using (ne_of_gt hε), ?_⟩
        simp [z]
    have h1 := (n77_ak3_f_ntlim h (-x) 0).comp hv
    rw [n77_ae1_f_neg] at h1
    have h2 : Tendsto (fun ε ↦ √2 * z ε) (𝓝[>] 0) (𝓝 (√2 * (x : ℂ))) := by
      have : Tendsto (fun ε ↦ √2 * z ε) (𝓝 0) (𝓝 (√2 * ((x : ℂ) + (0 : ℝ) * I))) :=
        ((by fun_prop : Continuous fun ε ↦ (√2 : ℂ) * z ε)).tendsto 0
      simpa using this.mono_left nhdsWithin_le_nhds
    exact h2.mul h1
  have hL := hA.add hB
  have heq : ∀ᶠ ε in 𝓝[>] (0 : ℝ), n77_ak2_f (-1 / (2 * z ε)) + (√2 * z ε) * n77_ak2_f (-z ε) =
      n77_ak2_HW h (z ε) := by
    filter_upwards [self_mem_nhdsWithin] with ε hε
    exact (n77_ak2_P410_two h).2 (z ε) (by simpa [z] using (ne_of_gt hε))
  have := tendsto_nhds_unique (hL.congr' heq) hR
  rw [← this, n77_ae1_H]
  push_cast
  ring

end MockTheta.N77
