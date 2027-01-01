module

public import MockTheta.N77AF7T339
public import QSeries.Borel.RayDiff
import Mathlib.Tactic

/-!
# v290 Theorem 339 (3): `R_conv(B₊) ≤ V`

`n77_af7_Rconv`: the series `Σ β_jξ^j/j!` does not converge on any disc `|ξ| < R` with `R > V`.
Proof of the text: otherwise its sum `g` is holomorphic on `|ξ| < R₁`, `V < R₁ < R`, and equals the
Borel functions `B₋` (direction `ψ₋ = π/2 − ε`, Theorem 339 (2)) and `B₊` (direction
`ψ₊ = π/2 + ε`, Theorem 339 (1)) on the ray segments (identity theorem,
`QSeries.Borel.eq_on_ray_of_hasSum`); at `τ = iy` the difference of the two Laplace integrals is
`O(e^{−R′cos ε/y})` (`QSeries.Borel.laplaceRay_sub_le`), while by the jump it equals
`iτK₋(τ)/((2/√3)^{1/2}e^{iV/(2τ)})`, of size `≥ (y/2)e^{−V/y}`; this fails for small `y` when
`R′cos ε > V`.
-/

@[expose] public section

open Complex Set Metric QSeries.Borel
open scoped Real ComplexConjugate

noncomputable section

namespace MockTheta.N77

open MockTheta.V210 MockTheta.N76 MockTheta.V189

lemma n77_af7_re_iy {s y : ℝ} (hy : 0 < y) :
    (cexp (s * I) / ((y : ℂ) * I)).re = Real.sin s / y := by
  rw [Complex.div_re]
  simp only [exp_ofReal_mul_I_re, exp_ofReal_mul_I_im, mul_re, mul_im, ofReal_re, ofReal_im,
    I_re, I_im, Complex.normSq_apply]
  field_simp
  ring

lemma n77_af7_disc_iy {ψ y : ℝ} (hy : 0 < y) (h : 2 * y < Real.sin ψ) :
    cexp (-(ψ * I)) * ((y : ℂ) * I) ∈ borelDisc (1 / 2) := by
  rw [mem_borelDisc_iff, mul_inv, Complex.exp_neg, inv_inv, ← div_eq_mul_inv, n77_af7_re_iy hy,
    lt_div_iff₀ hy]
  linarith

lemma n77_af7_iy_facts {y : ℝ} (hy : 0 < y) :
    ((y : ℂ) * I) ∈ n77_af2_CP ∧ n77_af2_phi ((y : ℂ) * I) = π / 2 ∧ ‖(y : ℂ) * I‖ = y := by
  have hpi := Real.pi_pos
  have h := n77_af5_polar (φ := π / 2) hy (by linarith) (by linarith)
  have e : (y : ℂ) * cexp (((π / 2 : ℝ) : ℂ) * I) = (y : ℂ) * I := by
    rw [show ((π / 2 : ℝ) : ℂ) * I = π / 2 * I by push_cast; ring, exp_pi_div_two_mul_I]
  rwa [e] at h

lemma n77_af7_rc_Fm : ∃ y₀ : ℝ, 0 < y₀ ∧ ∀ y : ℝ, 0 < y → y ≤ y₀ →
    1 / 2 ≤ ‖n77_af3_Fm ((y : ℂ) * I)‖ := by
  have hpi := Real.pi_pos
  obtain ⟨C, A', hC⟩ := n77_af6_T338one
  refine ⟨min (1 / 2) (1 / (2 * (|C| * |A'|) + 2)), lt_min (by norm_num) (by positivity),
    fun y hy0 hy ↦ ?_⟩
  have hy1 : y ≤ 1 / 2 := hy.trans (min_le_left _ _)
  have hy3 : y ≤ 1 / (2 * (|C| * |A'|) + 2) := hy.trans (min_le_right _ _)
  obtain ⟨hτCP, hτφ, hτn⟩ := n77_af7_iy_facts hy0
  have h := hC _ hτCP (by rw [hτφ]; unfold n77_af3_deg; linarith)
    (by rw [hτφ]; unfold n77_af3_deg; linarith) (by rw [hτn]; exact hy1) 1 le_rfl
  simp only [Finset.range_one, Finset.sum_singleton, pow_zero, mul_one, pow_one,
    Nat.factorial_one, Nat.cast_one, V190.bP_zero, map_one, hτn] at h
  have h2 : C * A' * y ≤ |C| * |A'| * y :=
    mul_le_mul_of_nonneg_right ((le_abs_self _).trans (abs_mul C A').le) hy0.le
  have h3 : |C| * |A'| * y ≤ 1 / 2 := by
    have hpos : 0 < 2 * (|C| * |A'|) + 2 := by positivity
    rw [le_div_iff₀ hpos] at hy3
    nlinarith [abs_nonneg C, abs_nonneg A']
  have h4 := norm_sub_norm_le (1 : ℂ) (1 - n77_af3_Fm ((y : ℂ) * I))
  rw [sub_sub_cancel, norm_one, norm_sub_rev] at h4
  linarith

/-- The jump at `τ = iy`: `|L_{ψ₊}B₊(τ) − L_{ψ₋}B₋(τ)| = y|F₋(τ)|e^{−V/y}`. -/
lemma n77_af7_rc_low {ψm ψp y : ℝ} {Bm Bp : ℂ → ℂ} (hT2 : n77_af3_T339two ψm Bm)
    (hT1 : ∀ τ : ℂ, cexp (-(ψp * I)) * τ ∈ borelDisc (1 / 2) →
      n77_af2_Ip τ = n77_af3_c * cexp (I * Vcl / (2 * τ)) * borelSum ψp Bp τ)
    (hy0 : 0 < y) (hdm : 2 * y < Real.sin ψm) (hdp : 2 * y < Real.sin ψp)
    (hF : 1 / 2 ≤ ‖n77_af3_Fm ((y : ℂ) * I)‖) :
    y / 2 * Real.exp (-(Vcl / y)) ≤
      ‖laplaceRay ψp Bp ((y : ℂ) * I) - laplaceRay ψm Bm ((y : ℂ) * I)‖ := by
  set τ : ℂ := (y : ℂ) * I with hτ
  obtain ⟨-, -, hτn⟩ := n77_af7_iy_facts hy0
  rw [← hτ] at hτn
  have hj2 := hT2 τ (n77_af7_disc_iy hy0 hdm)
  have hj1 := hT1 τ (n77_af7_disc_iy hy0 hdp)
  have hτ0 : τ ≠ 0 := by rw [hτ]; exact mul_ne_zero (by exact_mod_cast hy0.ne') I_ne_zero
  have eV1 : I * Vcl / (2 * τ) = ((Vcl / (2 * y) : ℝ) : ℂ) := by
    rw [hτ]; push_cast; field_simp
  have eV2 : -(I * Vcl) / (2 * τ) = ((-(Vcl / (2 * y)) : ℝ) : ℂ) := by
    rw [hτ]; push_cast; field_simp
  have hFm : n77_af2_Im τ = n77_af3_Fm τ * (n77_af3_c * cexp (-(I * Vcl) / (2 * τ))) := by
    rw [n77_af3_Fm]; field_simp [n77_af3_c_ne, Complex.exp_ne_zero]
  have hIm : I * n77_af2_Im τ = n77_af3_c * cexp (I * Vcl / (2 * τ)) * borelSum ψp Bp τ -
      n77_af3_c * cexp (I * Vcl / (2 * τ)) * borelSum ψm Bm τ := by
    rw [← hj1, ← hj2]; ring
  have hdiff : laplaceRay ψp Bp τ - laplaceRay ψm Bm τ =
      τ * I * n77_af3_Fm τ * (cexp (-(I * Vcl) / (2 * τ)) / cexp (I * Vcl / (2 * τ))) := by
    have hc := n77_af3_c_ne
    have he := Complex.exp_ne_zero (I * Vcl / (2 * τ))
    rw [hFm, borelSum, borelSum] at hIm
    field_simp at hIm ⊢
    linear_combination -hIm
  rw [hdiff, norm_mul, norm_mul, norm_mul, hτn, norm_I, mul_one, norm_div, eV1, eV2,
    Complex.norm_exp_ofReal, Complex.norm_exp_ofReal, ← Real.exp_sub]
  have e : -(Vcl / (2 * y)) - Vcl / (2 * y) = -(Vcl / y) := by field_simp; ring
  rw [e]
  have h1 := mul_le_mul_of_nonneg_left hF (mul_pos hy0 (Real.exp_pos (-(Vcl / y)))).le
  linarith

set_option maxHeartbeats 1600000 in
-- the main assembly has many local definitions
/-- **Theorem 339 (3)**, the radius bound: `Σ β_jξ^j/j!` diverges somewhere in every disc of radius
`R > V`, i.e. `R_conv(B₊) ≤ V`. -/
theorem n77_af7_Rconv {R : ℝ} (hR : Vcl < R) :
    ¬ ∀ ξ : ℂ, ‖ξ‖ < R → Summable (fun k ↦ V190.bP k * ξ ^ k / (k.factorial : ℂ)) := by
  intro hS
  have hV := V210.Vcl_ge
  have hpi := Real.pi_gt_three
  set R₁ := (Vcl + R) / 2 with hR₁
  set R' := (Vcl + R₁) / 2 with hR'
  have hR₁0 : 0 < R₁ := by rw [hR₁]; linarith
  have hR'0 : 0 < R' := by rw [hR']; linarith
  have hR'1 : R' < R₁ := by rw [hR']; linarith
  have hVR' : Vcl < R' := by rw [hR']; linarith
  -- the coefficient bound from convergence at `R₁`
  have hs1 := hS (R₁ : ℂ) (by rw [Complex.norm_real, Real.norm_of_nonneg hR₁0.le]; linarith)
  obtain ⟨A, hA⟩ := (hs1.tendsto_atTop_zero.norm).bddAbove_range
  have hA' : ∀ k, ‖V190.bP k * (R₁ : ℂ) ^ k / (k.factorial : ℂ)‖ ≤ A := fun k ↦ hA ⟨k, rfl⟩
  have hA0 : 0 ≤ A := (norm_nonneg _).trans (hA' 0)
  set σ := R₁⁻¹ with hσ
  have hσ0 : 0 < σ := inv_pos.2 hR₁0
  have hcoef : ∀ k, ‖V190.bP k‖ ≤ A * σ ^ k * k.factorial := by
    intro k
    have h := hA' k
    rw [norm_div, norm_mul, norm_pow, Complex.norm_real, Real.norm_of_nonneg hR₁0.le,
      Complex.norm_natCast, div_le_iff₀ (by positivity)] at h
    rw [hσ, inv_pow]
    have hp : 0 < R₁ ^ k := by positivity
    rw [show A * (R₁ ^ k)⁻¹ * k.factorial = A * k.factorial / R₁ ^ k by field_simp,
      le_div_iff₀ hp]
    linarith
  set g := borelTransform V190.bP with hg_def
  have hσinv : σ⁻¹ = R₁ := by rw [hσ, inv_inv]
  have hg : DifferentiableOn ℂ g (ball 0 R₁) := by
    rw [← hσinv]; exact differentiableOn_borelTransform hσ0 hcoef
  have hgs : ∀ ξ ∈ ball (0 : ℂ) R₁,
      HasSum (fun k ↦ V190.bP k * ξ ^ k / (k.factorial : ℂ)) (g ξ) := fun ξ hξ ↦
    hasSum_borelTransform hσ0 hcoef (by rw [hσinv]; simpa using hξ)
  set M := A / (1 - σ * R') with hM
  have hσR : σ * R' < 1 := by
    rw [hσ, inv_mul_lt_iff₀ hR₁0]; linarith
  have hM0 : 0 ≤ M := div_nonneg hA0 (by linarith)
  have hgM : ∀ s : ℝ, ‖g (cexp (s * I) * R')‖ ≤ M := by
    intro s
    have hn : ‖cexp (s * I) * (R' : ℂ)‖ = R' := by
      rw [norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul, Complex.norm_real,
        Real.norm_of_nonneg hR'0.le]
    have := norm_borelTransform_le hσ0 hcoef (ζ := cexp (s * I) * R')
      (by rw [hn, hσinv]; exact hR'1)
    rwa [hn] at this
  -- the angle `ε`
  set ψs := Real.arctan (Vcl / π ^ 2) with hψs
  have hψs0 := n77_af7_arctan_pos
  have hψs1 : ψs < π / 2 := Real.arctan_lt_pi_div_two _
  set d := 1 - Vcl / R' with hd
  have hd0 : 0 < d := by
    rw [hd, sub_pos, div_lt_one hR'0]; exact hVR'
  set ε := min (d / 2) (min ((π / 2 - ψs) / 2) (1 / 2)) with hε
  have hε1 : ε ≤ d / 2 := min_le_left _ _
  have hε2 : ε ≤ (π / 2 - ψs) / 2 := (min_le_right _ _).trans (min_le_left _ _)
  have hε3 : ε ≤ 1 / 2 := (min_le_right _ _).trans (min_le_right _ _)
  have hε0 : 0 < ε := lt_min (by linarith) (lt_min (by linarith) (by norm_num))
  set cε := 1 - ε ^ 2 / 2 with hcεd
  have hcε : cε ≤ Real.cos ε := Real.one_sub_sq_div_two_le_cos
  have hcε1 : 7 / 8 ≤ cε := by rw [hcεd]; nlinarith
  have hsin : ∀ s : ℝ, π / 2 - ε ≤ s → s ≤ π / 2 + ε → cε ≤ Real.sin s := by
    intro s h1 h2
    rw [← Real.cos_pi_div_two_sub, ← Real.cos_abs]
    refine hcε.trans (Real.cos_le_cos_of_nonneg_of_le_pi (abs_nonneg _) (by linarith) ?_)
    rw [abs_le]; constructor <;> linarith
  set δ0 := R' * cε - Vcl with hδ0
  have hδ00 : 0 < δ0 := by
    have hVd : Vcl = R' * (1 - d) := by rw [hd]; field_simp; ring
    have : ε ^ 2 ≤ d / 4 := by nlinarith
    rw [hδ0, hVd, hcεd]; nlinarith
  -- the two Borel functions
  set ψm := π / 2 - ε with hψm
  set ψp := π / 2 + ε with hψp
  have hm0 : ψs < ψm := by rw [hψm]; linarith
  have hp1 : ψp < n77_af3_deg 145.5 := by rw [hψp]; unfold n77_af3_deg; linarith
  obtain ⟨Am, σm, hσm, Bm, hBmd, hBms, hBmb, hT2, -⟩ :=
    n77_af7_T339_two.2 ψm hm0 (by rw [hψm]; linarith)
  obtain ⟨Ap, σp, hσp, Bp, hBpd, hBps, hBpb, hT1⟩ :=
    n77_af7_T339_one (ψ := ψp) (by rw [hψp]; linarith) hp1
  set r := min σm⁻¹ (min σp⁻¹ R₁) with hr
  have hr0 : 0 < r := lt_min (inv_pos.2 hσm) (lt_min (inv_pos.2 hσp) hR₁0)
  have hrm : ball (0 : ℂ) r ⊆ ball 0 σm⁻¹ := ball_subset_ball (min_le_left _ _)
  have hrp : ball (0 : ℂ) r ⊆ ball 0 σp⁻¹ :=
    ball_subset_ball ((min_le_right _ _).trans (min_le_left _ _))
  have hrg : ball (0 : ℂ) r ⊆ ball 0 R₁ :=
    ball_subset_ball ((min_le_right _ _).trans (min_le_right _ _))
  have hidm : ∀ t ∈ Icc (0 : ℝ) R', Bm (cexp (ψm * I) * t) = g (cexp (ψm * I) * t) :=
    fun t ht ↦ eq_on_ray_of_hasSum (inv_pos.2 hσm) hR₁0 hBmd hg hr0
      (fun ξ hξ ↦ hBms ξ (hrm hξ)) (fun ξ hξ ↦ hgs ξ (hrg hξ)) ht.1 (by linarith [ht.2])
  have hidp : ∀ t ∈ Icc (0 : ℝ) R', Bp (cexp (ψp * I) * t) = g (cexp (ψp * I) * t) :=
    fun t ht ↦ eq_on_ray_of_hasSum (inv_pos.2 hσp) hR₁0 hBpd hg hr0
      (fun ξ hξ ↦ hBps ξ (hrp hξ)) (fun ξ hξ ↦ hgs ξ (hrg hξ)) ht.1 (by linarith [ht.2])
  -- the rays lie in the strips
  have hray : ∀ (ψ ρ : ℝ), 0 < ρ → ∀ t : ℝ, 0 ≤ t →
      cexp (-(ψ * I)) * (cexp (ψ * I) * t) ∈ borelStrip ρ := by
    intro ψ ρ hρ t ht
    refine ⟨t, ht, ?_⟩
    rw [← mul_assoc, ← Complex.exp_add, neg_add_cancel, Complex.exp_zero, one_mul, sub_self,
      norm_zero]; exact hρ
  have hnt : ∀ (ψ t : ℝ), 0 ≤ t → ‖cexp (ψ * I) * (t : ℂ)‖ = t := fun ψ t ht ↦ by
    rw [norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul, Complex.norm_real,
      Real.norm_of_nonneg ht]
  have hcm : ContinuousOn (fun t : ℝ ↦ Bm (cexp (ψm * I) * t)) (Ici 0) :=
    hBmd.continuousOn.comp (by fun_prop : Continuous fun t : ℝ ↦ cexp (ψm * I) * t).continuousOn
      fun t ht ↦ hray ψm _ (inv_pos.2 hσm) t ht
  have hcp : ContinuousOn (fun t : ℝ ↦ Bp (cexp (ψp * I) * t)) (Ici 0) :=
    hBpd.continuousOn.comp (by fun_prop : Continuous fun t : ℝ ↦ cexp (ψp * I) * t).continuousOn
      fun t ht ↦ hray ψp _ (inv_pos.2 hσp) t ht
  set Km := sokalConst Am σm (σm + 1) (1 / 2)
  set Kp := sokalConst Ap σp (σp + 1) (1 / 2)
  set K := max Km Kp with hK
  have hKm : ∀ t : ℝ, 0 ≤ t → ‖Bm (cexp (ψm * I) * t)‖ ≤ K * Real.exp (2 * t) := by
    intro t ht
    have := hBmb (σm + 1) (by linarith) _ (hray ψm _ (by positivity) t ht)
    rw [hnt ψm t ht] at this
    exact this.trans (by gcongr; exact le_max_left _ _)
  have hKp : ∀ t : ℝ, 0 ≤ t → ‖Bp (cexp (ψp * I) * t)‖ ≤ K * Real.exp (2 * t) := by
    intro t ht
    have := hBpb (σp + 1) (by linarith) _ (hray ψp _ (by positivity) t ht)
    rw [hnt ψp t ht] at this
    exact this.trans (by gcongr; exact le_max_right _ _)
  have hK0 : 0 ≤ K := by
    have := (norm_nonneg _).trans (hKm 0 le_rfl)
    simpa using this
  -- the point `τ = iy`
  obtain ⟨y₀, hy₀, hFy⟩ := n77_af7_rc_Fm
  set C₁ := (R' * (2 * ε) * M + 2 * K) * Real.exp (2 * R') with hC₁
  have hC₁0 : 0 ≤ C₁ := by positivity
  set y := min y₀ (min (1 / 16) (δ0 ^ 2 / (8 * C₁ + 8))) with hy
  have hy0 : 0 < y := lt_min hy₀ (lt_min (by norm_num) (by positivity))
  have hy1 : y ≤ y₀ := min_le_left _ _
  have hy2 : y ≤ 1 / 16 := (min_le_right _ _).trans (min_le_left _ _)
  have hy4 : y ≤ δ0 ^ 2 / (8 * C₁ + 8) := (min_le_right _ _).trans (min_le_right _ _)
  set τ : ℂ := (y : ℂ) * I with hτ
  have hlow := n77_af7_rc_low hT2 (fun τ hτ ↦ (hT1 τ hτ).1) hy0
    (by linarith [hsin ψm le_rfl (by linarith)]) (by linarith [hsin ψp (by linarith) le_rfl])
    (hFy y hy0 hy1)
  rw [← hτ] at hlow
  -- the upper bound
  have ha : ∀ s ∈ Icc ψm ψp, cε / y ≤ (cexp (s * I) / τ).re := by
    intro s hs
    rw [hτ, n77_af7_re_iy hy0]
    exact div_le_div_of_nonneg_right (hsin s hs.1 hs.2) hy0.le
  have hac : (2 : ℝ) < cε / y := by
    rw [lt_div_iff₀ hy0]; linarith
  have hup := laplaceRay_sub_le hR'0 hR'1 (by linarith : ψm ≤ ψp) hg (fun s _ ↦ hgM s) hidm hidp
    hcm hcp hKm hKp (by norm_num) hac ha
  have hK2 : K / (cε / y - 2) ≤ K := by
    rw [div_le_iff₀ (by linarith)]
    have : 1 ≤ cε / y - 2 := by
      have : 3 ≤ cε / y := by rw [le_div_iff₀ hy0]; linarith
      linarith
    nlinarith
  have hexp : Real.exp (-((cε / y - 2) * R')) =
      Real.exp (2 * R') * Real.exp (-(R' * cε / y)) := by
    rw [← Real.exp_add]; congr 1; field_simp; ring
  have hup2 : ‖laplaceRay ψp Bp τ - laplaceRay ψm Bm τ‖ ≤ C₁ * Real.exp (-(R' * cε / y)) := by
    refine hup.trans ?_
    rw [hexp, hC₁, show ψp - ψm = 2 * ε by rw [hψp, hψm]; ring]
    have : R' * (2 * ε) * M + 2 * (K / (cε / y - 2)) ≤ R' * (2 * ε) * M + 2 * K := by linarith
    have h0 : 0 ≤ Real.exp (2 * R') * Real.exp (-(R' * cε / y)) := by positivity
    nlinarith
  -- the contradiction
  have hcomb : y / 2 ≤ C₁ * Real.exp (-(δ0 / y)) := by
    have h := hlow.trans hup2
    have e : Real.exp (-(R' * cε / y)) = Real.exp (-(Vcl / y)) * Real.exp (-(δ0 / y)) := by
      rw [← Real.exp_add, hδ0]; congr 1; field_simp; ring
    rw [e] at h
    have hp := Real.exp_pos (-(Vcl / y))
    nlinarith
  have hE := QSeries.Analytic.exp_neg_div_le_factorial_mul_pow hδ00 hy0 2
  simp only [Nat.factorial_two, Nat.cast_ofNat] at hE
  have h5 : y / 2 ≤ C₁ * (2 * (y / δ0) ^ 2) :=
    hcomb.trans (mul_le_mul_of_nonneg_left hE hC₁0)
  have h6 : y * δ0 ^ 2 ≤ 4 * C₁ * y ^ 2 := by
    rw [div_pow] at h5
    have : C₁ * (2 * (y ^ 2 / δ0 ^ 2)) = 2 * C₁ * y ^ 2 / δ0 ^ 2 := by ring
    rw [this, le_div_iff₀ (by positivity)] at h5
    linarith
  have h7 : δ0 ^ 2 ≤ 4 * C₁ * y := by
    have := h6
    nlinarith
  have h8 : y * (8 * C₁ + 8) ≤ δ0 ^ 2 := by
    rw [le_div_iff₀ (by positivity)] at hy4; linarith
  nlinarith

end MockTheta.N77
