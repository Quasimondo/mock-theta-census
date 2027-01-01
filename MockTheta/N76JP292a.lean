module

public import MockTheta.N76EP292
import Mathlib.Tactic

/-!
# v228 Lemma P292 (a): the Laplace integral of `ρ̂` turned to a ray of any direction `θ`

Lemma P268 (a) of v218 (`MockTheta.N52.n52_rot_P268_a`) for `τ = ρe^{iφ}` and the ray of the
direction `φ`, here for any `τ` and any direction `0 < θ < π/2` with `a₁ = Re(1/τ) > 0` and
`a_θ = Re(e^{iθ}/τ) > 0` (for `τ = |τ|e^{iφ}`: `a₁ = cos φ/|τ|`, `a_θ = cos(φ − θ)/|τ|`).
The proof is that of `MockTheta.N52`: the parallelograms `[0, R]·(1, e^{iθ})`, the residues at the
poles `πn(û − 2πk)`, `k ≤ k₀`, in oblique coordinates of the direction `θ`; the only change is
`|e^{−(x + ye^{iθ})/τ}| = e^{−(xa₁ + ya_θ)}` (`n76_jr_norm_exp`) in place of the formula for
`θ = φ`.
-/

@[expose] public section

open Complex MeasureTheory Set Filter Topology Metric QSeries.Analytic
open scoped Real

noncomputable section

namespace MockTheta.N76

open MockTheta.V210 MockTheta.N48 MockTheta.N52

/-- `|e^{−(x + ye^{iθ})/τ}| = e^{−(x·Re(1/τ) + y·Re(e^{iθ}/τ))}`. -/
lemma n76_jr_norm_exp (τ : ℂ) (θ x y : ℝ) :
    ‖cexp (-((x : ℂ) + y * cexp (θ * I)) / τ)‖ =
      Real.exp (-(x * (1 / τ).re + y * (cexp (θ * I) / τ).re)) := by
  rw [Complex.norm_exp]
  congr 1
  rw [show -((x : ℂ) + y * cexp (θ * I)) / τ = -((x : ℂ) * (1 / τ) + y * (cexp (θ * I) / τ)) by
    ring]
  simp only [neg_re, add_re, re_ofReal_mul]

lemma n76_jr_f_le {τ : ℂ} {θ : ℝ} {ℓ : ℝ} (hℓ : 0 < ℓ) {u : ℂ} {n : ℕ} {x y : ℝ}
    (h : n52_rot_good ℓ u n ((x : ℂ) + y * cexp (θ * I))) :
    ‖cexp (-((x : ℂ) + y * cexp (θ * I)) / τ) *
      rhoTerm (cexp (I * u)) ((x : ℂ) + y * cexp (θ * I)) n‖ ≤
      n52_rot_B ℓ n * Real.exp (-(x * (1 / τ).re + y * (cexp (θ * I) / τ).re)) := by
  rw [norm_mul, n76_jr_norm_exp, mul_comm]
  exact mul_le_mul_of_nonneg_right (n52_rot_term_le hℓ h) (Real.exp_pos _).le

lemma n76_jr_norm_p {τ : ℂ} (ha1 : 0 < (1 / τ).re) : ‖cexp (-(2 * π ^ 2) / τ)‖ < 1 := by
  have e : -(2 * (π : ℂ) ^ 2) / τ =
      -(((2 * π ^ 2 : ℝ) : ℂ) + ((0 : ℝ) : ℂ) * cexp ((0 : ℝ) * I)) / τ := by
    push_cast; ring
  rw [e, n76_jr_norm_exp, Real.exp_lt_one_iff]
  have : 0 < 2 * π ^ 2 * (1 / τ).re := by positivity
  linarith

lemma n76_jr_norm_zt {τ : ℂ} {θ : ℝ} (hs : 0 < Real.sin θ) (ha1 : 0 < (1 / τ).re)
    (hae : 0 < (cexp (θ * I) / τ).re) {u : ℂ} (hu : 0 < u.im) {k : ℤ}
    (hk : 0 < n52_rot_A θ u - 2 * π * k) :
    ‖n52_rot_zt τ u k‖ < 1 := by
  have h := n52_rot_obl hs.ne' (u - 2 * π * k)
  rw [n52_rot_A_sub_int] at h
  have him : (u - 2 * π * k).im = u.im := by simp
  rw [him] at h
  have e : -(π * (u - 2 * π * k)) / τ =
      -(((π * (n52_rot_A θ u - 2 * π * k) : ℝ) : ℂ) +
        ((π * (u.im / Real.sin θ) : ℝ) : ℂ) * cexp (θ * I)) / τ := by
    conv_lhs => rw [h]
    push_cast; ring
  rw [n52_rot_zt, e, n76_jr_norm_exp, Real.exp_lt_one_iff, neg_lt_zero]
  have : 0 < π * (u.im / Real.sin θ) := by positivity
  have : 0 < π * (n52_rot_A θ u - 2 * π * k) := by positivity
  positivity

/-- The rotation for one term of `ρ̂`, ray of direction `θ`. -/
theorem n76_jr_term_rot {τ : ℂ} {θ : ℝ} (hs : 0 < Real.sin θ) (ha1 : 0 < (1 / τ).re)
    (hae : 0 < (cexp (θ * I) / τ).re) {u : ℂ}
    (hu : 0 < u.im) {k₀ : ℤ} (hb1 : 0 < n52_rot_A θ u - 2 * π * k₀)
    (hb2 : n52_rot_A θ u - 2 * π * k₀ < 2 * π) (n : ℕ) :
    (∫ r in Ioi (0 : ℝ), cexp (-(r : ℂ) / τ) * rhoTerm (cexp (I * u)) r n) -
      (∫ r in Ioi (0 : ℝ), cexp (-((r : ℂ) * cexp (θ * I)) / τ) *
        rhoTerm (cexp (I * u)) (r * cexp (θ * I)) n * cexp (θ * I)) =
      ∑' j : ℕ, Tkm (n52_rot_zt τ u k₀) (cexp (-(2 * π ^ 2) / τ)) (j, n) := by
  have hpi := Real.pi_pos
  set e : ℂ := cexp (θ * I) with he
  set β := n52_rot_A θ u - 2 * π * k₀ with hβ
  set ar := n52_rot_ar n with har_def
  have har := n52_rot_ar_pos n
  set Nr : ℝ := π * ((n : ℝ) + 1) with hNr
  have hNr0 : 0 < Nr := by positivity
  have harN : ar * Nr = 1 := by simp only [ar, n52_rot_ar, Nr]; field_simp
  set R : ℕ → ℝ := fun M ↦ Nr * (β + 2 * π * M + π) with hR
  have hR0 : ∀ M, 0 ≤ R M := fun M ↦ by simp only [R]; positivity
  have harR : ∀ M, ar * R M = β + 2 * π * M + π := fun M ↦ by
    simp only [R]; rw [← mul_assoc, harN, one_mul]
  set f : ℂ → ℂ := fun s ↦ cexp (-s / τ) * rhoTerm (cexp (I * u)) s n with hf
  set δ := min β (2 * π - β) with hδ
  have hδ0 : 0 < δ := lt_min hb1 (by linarith)
  set ℓ := min (min u.im (Real.sin θ * δ)) (π * Real.sin θ) with hℓ
  have hℓ0 : 0 < ℓ := lt_min (lt_min hu (by positivity)) (by positivity)
  set w := n52_rot_zt τ u k₀ with hw_def
  set p := cexp (-(2 * π ^ 2) / τ) with hp_def
  have hw : ‖w‖ < 1 := n76_jr_norm_zt hs ha1 hae hu hb1
  have hp : ‖p‖ < 1 := n76_jr_norm_p ha1
  -- good points
  have gR : ∀ r : ℝ, n52_rot_good ℓ u n (r : ℂ) := fun r ↦
    n52_rot_good_mono ((min_le_left _ _).trans (min_le_left _ _)) (n52_rot_good_real hu n r)
  have gT : ∀ r : ℝ, n52_rot_good ℓ u n ((r : ℂ) * e) := fun r ↦
    n52_rot_good_mono ((min_le_left _ _).trans (min_le_right _ _))
      (n52_rot_good_tilt hs (n52_rot_delta hb1 hb2) n r)
  have gA : ∀ M : ℕ, ∀ y : ℝ, 0 ≤ y → n52_rot_good ℓ u n ((R M : ℂ) + y * e) := by
    intro M y hy
    refine n52_rot_good_mono (le_min ((min_le_left _ _).trans (min_le_left _ _))
      (min_le_right _ _)) (n52_rot_good_farA hs hu (fun k ↦ ?_) hy)
    rw [harR]; exact n52_rot_farA_cond _ k₀ M k
  obtain ⟨M₀, hM₀⟩ := exists_nat_gt (u.im / (π * Real.sin θ))
  have hMc : ∀ M, M₀ ≤ M → 2 * u.im ≤ ar * R M * Real.sin θ := by
    intro M hM
    rw [harR]
    have h1 : (M₀ : ℝ) ≤ M := by exact_mod_cast hM
    have h2 : u.im < π * Real.sin θ * M₀ := by
      rw [div_lt_iff₀ (by positivity)] at hM₀; linarith
    have h3 := mul_le_mul_of_nonneg_left h1 (by positivity : (0 : ℝ) ≤ π * Real.sin θ)
    nlinarith [mul_pos hb1 hs, mul_pos hpi hs]
  have gC : ∀ M, M₀ ≤ M → ∀ x : ℝ, n52_rot_good ℓ u n ((x : ℂ) + R M * e) := fun M hM x ↦
    n52_rot_good_mono ((min_le_left _ _).trans (min_le_left _ _))
      (n52_rot_good_farC hs hu (hMc M hM) x)
  have hpt : ∀ s t : ℝ, (0 : ℂ) + s * 1 + t * e = (s : ℂ) + t * e := fun s t ↦ by ring
  have gB : ∀ M, M₀ ≤ M → ∀ s ∈ Icc 0 (R M), ∀ t ∈ Icc 0 (R M),
      (s = 0 ∨ s = R M ∨ t = 0 ∨ t = R M) → n52_rot_good ℓ u n ((0 : ℂ) + s * 1 + t * e) := by
    intro M hM s hs' t ht hb
    rw [hpt]
    rcases hb with h | h | h | h
    · subst h; simpa using gT t
    · rw [h]; exact gA M t ht.1
    · subst h; simpa using gR s
    · rw [h]; exact gC M hM s
  set a := n52_rot_a n with ha_def
  set c := n52_rot_c n with hc_def
  have hfe : f = fun s ↦ c * (n52_rot_G τ u a s / n52_rot_D u a s +
      n52_rot_G τ u (-a) s / n52_rot_D u (-a) s) := funext fun s ↦ n52_rot_f_eq τ u s n
  have cont1 : ∀ s, n52_rot_good ℓ u n s →
      ContinuousAt (fun s ↦ n52_rot_G τ u a s / n52_rot_D u a s) s := fun s hg ↦
    (n52_rot_differentiable_G _ _ _).continuous.continuousAt.div
      (n52_rot_differentiable_D _ _).continuous.continuousAt (n52_rot_one_sub_ne hℓ0 hg.1)
  have cont2 : ∀ s, n52_rot_good ℓ u n s →
      ContinuousAt (fun s ↦ n52_rot_G τ u (-a) s / n52_rot_D u (-a) s) s := fun s hg ↦
    (n52_rot_differentiable_G _ _ _).continuous.continuousAt.div
      (n52_rot_differentiable_D _ _).continuous.continuousAt (n52_rot_one_sub_ne hℓ0 hg.2)
  have he' : 0 < (e / 1).im := by
    rw [div_one, he, exp_ofReal_mul_I_im]; exact hs
  have hptZ : ∀ j : ℕ, (0 : ℂ) + ((Nr * (β + 2 * π * j) : ℝ) : ℂ) * 1 +
      ((Nr * u.im / Real.sin θ : ℝ) : ℂ) * e =
      π * ((n : ℂ) + 1) * (u - 2 * π * ((k₀ - j : ℤ) : ℂ)) := by
    intro j
    rw [n52_rot_pole_obl hs.ne' u n (k₀ - j)]
    simp only [hβ, Nr]; push_cast; ring
  have hpg : ∀ M, M₀ ≤ M →
      pgramInt f 0 1 e (R M) (R M) = ∑ j ∈ Finset.range (M + 1), Tkm w p (j, n) := by
    intro M hM
    have P1 : pgramInt (fun s ↦ n52_rot_G τ u a s / n52_rot_D u a s) 0 1 e (R M) (R M) = 0 :=
      pgramInt_eq_zero (hR0 M) (hR0 M) fun s _ t ht ↦ by
        rw [hpt]
        exact ((n52_rot_differentiable_G _ _ _) _).div ((n52_rot_differentiable_D _ _) _)
          (n52_rot_one_sub_ne hu fun k ↦ n52_rot_good_plus hs hu n ht.1 k)
    set Z : Finset (ℝ × ℝ) := (Finset.range (M + 1)).image
      fun j : ℕ ↦ (Nr * (β + 2 * π * j), Nr * u.im / Real.sin θ) with hZ_def
    have hZ : ∀ z ∈ Z, 0 < z.1 ∧ z.1 < R M ∧ 0 < z.2 ∧ z.2 < R M := by
      intro z hz
      obtain ⟨j, hj, rfl⟩ := Finset.mem_image.1 hz
      have hj' : (j : ℝ) ≤ M := by exact_mod_cast Nat.lt_succ_iff.1 (Finset.mem_range.1 hj)
      refine ⟨by positivity, ?_, by positivity, ?_⟩
      · exact mul_lt_mul_of_pos_left (by nlinarith) hNr0
      · have h1 := hMc M hM
        rw [harR] at h1
        rw [mul_div_assoc]
        refine mul_lt_mul_of_pos_left ?_ hNr0
        rw [div_lt_iff₀ hs]; linarith
    have hZ0 : ∀ z ∈ Z, n52_rot_D u (-a) (0 + z.1 * 1 + z.2 * e) = 0 := by
      intro z hz
      obtain ⟨j, -, rfl⟩ := Finset.mem_image.1 hz
      rw [hptZ]; exact n52_rot_D_zero _
    have hX : ∀ m : ℤ, cexp (I * (u + -a * (π * ((n : ℂ) + 1) * (u - 2 * π * m)))) = 1 := by
      intro m
      have h := n52_rot_D_zero (u := u) (n := n) m
      rw [n52_rot_D, sub_eq_zero] at h; exact h.symm
    have ha0 : a ≠ 0 := by
      rw [ha_def, n52_rot_a_eq]; exact ofReal_ne_zero.2 har.ne'
    have hZ' : ∀ z ∈ Z, deriv (n52_rot_D u (-a)) (0 + z.1 * 1 + z.2 * e) ≠ 0 := by
      intro z hz
      obtain ⟨j, -, rfl⟩ := Finset.mem_image.1 hz
      rw [hptZ, (n52_rot_hasDerivAt_D _ _ _).deriv, hX]
      simp [ha0]
    have hzero : ∀ s ∈ Icc 0 (R M), ∀ t ∈ Icc 0 (R M),
        n52_rot_D u (-a) (0 + s * 1 + t * e) = 0 → (s, t) ∈ Z := by
      intro s hs' t ht h0
      obtain ⟨m, hm⟩ := n52_rot_D_eq_zero h0
      rw [n52_rot_pole_obl hs.ne' u n m] at hm
      have hm' : (0 : ℂ) + s * 1 + t * e = 0 + ((π * ((n : ℝ) + 1) *
          (n52_rot_A θ u - 2 * π * m) : ℝ) : ℂ) * 1 +
          ((π * ((n : ℝ) + 1) * u.im / Real.sin θ : ℝ) : ℂ) * e := by
        rw [hm]; ring
      obtain ⟨h1, h2⟩ := pgram_pt_inj he' hm'
      set j' : ℤ := k₀ - m with hj'
      have hA : n52_rot_A θ u - 2 * π * m = β + 2 * π * j' := by
        simp only [hβ, hj']; push_cast; ring
      rw [hA] at h1
      have hj0 : 0 ≤ j' := by
        by_contra hneg
        have : (j' : ℝ) ≤ -1 := by exact_mod_cast (show j' ≤ -1 by omega)
        have : β + 2 * π * j' < 0 := by nlinarith
        have : s < 0 := by rw [h1]; exact mul_neg_of_pos_of_neg hNr0 this
        linarith [hs'.1]
      have hjM : j' ≤ M := by
        have h3 : Nr * (β + 2 * π * j') ≤ Nr * (β + 2 * π * M + π) := by
          rw [← h1]; exact hs'.2
        have h4 : β + 2 * π * j' ≤ β + 2 * π * M + π := le_of_mul_le_mul_left h3 hNr0
        have h5 : (j' : ℝ) < M + 1 := by nlinarith
        have h6 : j' < (M : ℤ) + 1 := by exact_mod_cast h5
        omega
      refine Finset.mem_image.2 ⟨j'.toNat, Finset.mem_range.2 (by omega), ?_⟩
      have hc' : ((j'.toNat : ℕ) : ℝ) = (j' : ℝ) := by exact_mod_cast Int.toNat_of_nonneg hj0
      rw [hc', h1, h2]
    have P2 := pgramInt_div_eq_sum_residues (G := n52_rot_G τ u (-a)) (D := n52_rot_D u (-a))
      he' (hR0 M) (hR0 M) (n52_rot_differentiable_G _ _ _) (n52_rot_differentiable_D _ _) Z hZ
      hZ0 hZ' hzero
    have hinj : ∀ x ∈ Finset.range (M + 1), ∀ y ∈ Finset.range (M + 1),
        (Nr * (β + 2 * π * (x : ℝ)), Nr * u.im / Real.sin θ) =
          (Nr * (β + 2 * π * (y : ℝ)), Nr * u.im / Real.sin θ) → x = y := by
      intro x _ y _ hxy
      have h1 := (Prod.mk.inj hxy).1
      have h2 : (x : ℝ) = y := by
        have := mul_left_cancel₀ hNr0.ne' h1
        have hpi2 : (2 * π) ≠ 0 := by positivity
        have h3 : 2 * π * (x : ℝ) = 2 * π * y := by linarith
        exact mul_left_cancel₀ hpi2 h3
      exact_mod_cast h2
    rw [hfe, pgramInt_const_mul, pgramInt_add (hR0 M) (hR0 M)
      (fun s hs' t ht hb ↦ cont1 _ (gB M hM s hs' t ht hb))
      (fun s hs' t ht hb ↦ cont2 _ (gB M hM s hs' t ht hb)), P1, P2, zero_add,
      Finset.sum_image hinj, Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    simp only
    rw [hptZ j, (n52_rot_hasDerivAt_D _ _ _).deriv, n52_rot_G, hX, n52_rot_zt_pow,
      n52_rot_zt_sub]
    simp only [Tkm, hc_def, ha_def, n52_rot_c, n52_rot_a]
    have hN := n52_rot_N_ne n
    have hn1 : (n : ℂ) + 1 ≠ 0 := by exact_mod_cast Nat.succ_ne_zero n
    have hpi' : (π : ℂ) ≠ 0 := ofReal_ne_zero.2 Real.pi_ne_zero
    field_simp
    rw [hw_def, hp_def, neg_div]
  have hlim : Tendsto (fun M ↦ pgramInt f 0 1 e (R M) (R M)) atTop
      (𝓝 (∑' j, Tkm w p (j, n))) := by
    have t := (n52_rot_T_summable_n hw hp n).hasSum.tendsto_sum_nat.comp
      (tendsto_add_atTop_nat 1)
    refine t.congr' ?_
    filter_upwards [eventually_ge_atTop M₀] with M hM
    exact (hpg M hM).symm
  set a1 := (1 / τ).re with ha1_def
  set ae := (e / τ).re with hae_def
  set κ := min a1 ae with hκ_def
  have hκ : 0 < κ := lt_min ha1 hae
  have hB := n52_rot_B_nonneg hℓ0 n
  have hb1 : ∀ᶠ M in atTop, ∀ c' ∈ Icc 0 (R M),
      ‖f (0 + R M * 1 + c' * e)‖ ≤ n52_rot_B ℓ n * Real.exp (-(κ * R M)) := by
    filter_upwards with M c' hc'
    rw [hpt]
    refine (n76_jr_f_le hℓ0 (gA M c' hc'.1)).trans
      (mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_) hB)
    have h1 : κ * R M ≤ R M * a1 := by
      rw [mul_comm]; exact mul_le_mul_of_nonneg_left (min_le_left _ _) (hR0 M)
    have h2 : 0 ≤ c' * ae := mul_nonneg hc'.1 hae.le
    linarith
  have hb2 : ∀ᶠ M in atTop, ∀ a' ∈ Icc 0 (R M),
      ‖f (0 + a' * 1 + R M * e)‖ ≤ n52_rot_B ℓ n * Real.exp (-(κ * R M)) := by
    filter_upwards [eventually_ge_atTop M₀] with M hM a' ha'
    rw [hpt]
    refine (n76_jr_f_le hℓ0 (gC M hM a')).trans
      (mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_) hB)
    have h1 : κ * R M ≤ R M * ae := by
      rw [mul_comm]; exact mul_le_mul_of_nonneg_left (min_le_right _ _) (hR0 M)
    have h2 : 0 ≤ a' * a1 := mul_nonneg ha'.1 ha1.le
    linarith
  have hiv : IntegrableOn (fun r : ℝ ↦ f (0 + r * 1) * 1) (Ioi 0) := by
    refine integrableOn_ray_of_bound_exp (C := n52_rot_B ℓ n) (r₀ := 0) (κ := a1)
      (fun r _ ↦ ?_) ha1 fun r _ ↦ ?_
    · rw [show (0 : ℂ) + r * 1 = r by ring]; exact n52_rot_term_cont hℓ0 τ (gR r)
    · rw [show (0 : ℂ) + r * 1 = (r : ℂ) + ((0 : ℝ) : ℂ) * e by simp]
      refine (n76_jr_f_le hℓ0 (by simpa using gR r)).trans_eq ?_
      congr 2; ring
  have hiw : IntegrableOn (fun r : ℝ ↦ f (0 + r * e) * e) (Ioi 0) := by
    refine integrableOn_ray_of_bound_exp (C := n52_rot_B ℓ n) (r₀ := 0) (κ := ae)
      (fun r _ ↦ ?_) hae fun r _ ↦ ?_
    · rw [show (0 : ℂ) + r * e = r * e by ring]; exact n52_rot_term_cont hℓ0 τ (gT r)
    · rw [show (0 : ℂ) + r * e = ((0 : ℝ) : ℂ) + r * e by simp]
      refine (n76_jr_f_le hℓ0 (by simpa using gT r)).trans_eq ?_
      congr 2; ring
  have hRt : Tendsto R atTop atTop := by
    have t := (tendsto_natCast_atTop_atTop (R := ℝ)).const_mul_atTop
      (by positivity : (0 : ℝ) < Nr * (2 * π))
    refine (t.atTop_add (tendsto_const_nhds (x := Nr * (β + π)))).congr fun M ↦ ?_
    simp only [R]; ring
  have key := integral_ray_sub_ray_of_pgram_exp hκ hR0 hRt hiv hiw hlim hb1 hb2
  simp only [zero_add, mul_one] at key
  exact key

/-- The rotation of the Laplace integral to the ray of direction `θ`: with
`β = A_θ(û) − 2πk₀ ∈ (0, 2π)`, `w = z̃_{k₀}`, `p = e^{−2π²/τ}`:
`Σ_{j ≥ 0} log(1 − wp^j) = ∫₀^{∞e^{iθ}} e^{−s/τ}ρ̂ ds − ∫₀^∞ e^{−s/τ}ρ̂ ds`. -/
theorem n76_jr_main {τ : ℂ} {θ : ℝ} (hs : 0 < Real.sin θ) (ha1 : 0 < (1 / τ).re)
    (hae : 0 < (cexp (θ * I) / τ).re) {u : ℂ}
    (hu : 0 < u.im) {k₀ : ℤ} (hb1 : 0 < n52_rot_A θ u - 2 * π * k₀)
    (hb2 : n52_rot_A θ u - 2 * π * k₀ < 2 * π) :
    ‖n52_rot_zt τ u k₀‖ < 1 ∧ ‖cexp (-(2 * π ^ 2) / τ)‖ < 1 ∧
    HasSum (fun j : ℕ ↦ log (1 - n52_rot_zt τ u k₀ * cexp (-(2 * π ^ 2) / τ) ^ j))
      (n52_rot_Lray τ θ u - n52_rot_Lreal τ u) := by
  have hpi := Real.pi_pos
  set e : ℂ := cexp (θ * I) with he
  set w := n52_rot_zt τ u k₀ with hw_def
  set p := cexp (-(2 * π ^ 2) / τ) with hp_def
  have hw : ‖w‖ < 1 := n76_jr_norm_zt hs ha1 hae hu hb1
  have hp : ‖p‖ < 1 := n76_jr_norm_p ha1
  refine ⟨hw, hp, ?_⟩
  set δ := min (n52_rot_A θ u - 2 * π * k₀) (2 * π - (n52_rot_A θ u - 2 * π * k₀))
  have hδ0 : 0 < δ := lt_min hb1 (by linarith)
  set ℓ := min u.im (Real.sin θ * δ) with hℓ
  have hℓ0 : 0 < ℓ := lt_min hu (by positivity)
  have gR : ∀ (n : ℕ) (r : ℝ), n52_rot_good ℓ u n ((r : ℂ) * 1) := fun n r ↦ by
    rw [mul_one]; exact n52_rot_good_mono (min_le_left _ _) (n52_rot_good_real hu n r)
  have gT : ∀ (n : ℕ) (r : ℝ), n52_rot_good ℓ u n ((r : ℂ) * e) := fun n r ↦
    n52_rot_good_mono (min_le_right _ _) (n52_rot_good_tilt hs (n52_rot_delta hb1 hb2) n r)
  have eR : ∀ r : ℝ, ‖cexp (-((r : ℂ) * 1) / τ)‖ ≤ Real.exp (-((1 / τ).re * r)) :=
    fun r ↦ by
      rw [show ((r : ℂ) * 1) = (r : ℂ) + ((0 : ℝ) : ℂ) * e by simp, n76_jr_norm_exp]
      exact le_of_eq (by congr 1; ring)
  have eT : ∀ r : ℝ, ‖cexp (-((r : ℂ) * e) / τ)‖ ≤ Real.exp (-((e / τ).re * r)) := fun r ↦ by
    rw [show ((r : ℂ) * e) = ((0 : ℝ) : ℂ) + r * e by simp, n76_jr_norm_exp]
    exact le_of_eq (by congr 1; ring)
  have bR := fun n ↦ n52_rot_int_bound (τ := τ) hℓ0 ha1 (gR n) eR
  have bT := fun n ↦ n52_rot_int_bound (τ := τ) hℓ0 hae (gT n) eT
  have hsB : ∀ C : ℝ, Summable fun n : ℕ ↦ n52_rot_B ℓ n * C := fun C ↦ by
    have := (summable_inv_sq.mul_left ((1 + 1 / n48_fm ℓ) / π ^ 2 * C))
    refine this.congr fun n ↦ ?_
    simp only [n52_rot_B]; field_simp
  have sR := hasSum_integral_of_summable_integral_norm (fun n ↦ (bR n).1)
    (Summable.of_nonneg_of_le (fun n ↦ integral_nonneg fun _ ↦ norm_nonneg _) (fun n ↦ (bR n).2)
      ((hsB (‖(1 : ℂ)‖ / (1 / τ).re)).congr fun n ↦ by ring))
  have sT := hasSum_integral_of_summable_integral_norm (fun n ↦ (bT n).1)
    (Summable.of_nonneg_of_le (fun n ↦ integral_nonneg fun _ ↦ norm_nonneg _) (fun n ↦ (bT n).2)
      ((hsB (‖e‖ / (e / τ).re)).congr fun n ↦ by ring))
  have eLR : ∫ r in Ioi (0 : ℝ), ∑' n : ℕ, cexp (-((r : ℂ) * 1) / τ) *
      rhoTerm (cexp (I * u)) (r * 1) n * 1 = n52_rot_Lreal τ u := by
    rw [n52_rot_Lreal]
    refine setIntegral_congr_fun measurableSet_Ioi fun r _ ↦ ?_
    simp only [mul_one]
    rw [tsum_mul_left, rhoHat]
  have eLT : ∫ r in Ioi (0 : ℝ), ∑' n : ℕ, cexp (-((r : ℂ) * e) / τ) *
      rhoTerm (cexp (I * u)) (r * e) n * e = n52_rot_Lray τ θ u := by
    rw [n52_rot_Lray]
    refine setIntegral_congr_fun measurableSet_Ioi fun r _ ↦ ?_
    rw [tsum_mul_right, tsum_mul_left, rhoHat]
  rw [eLR] at sR
  rw [eLT] at sT
  have hdiff := sR.sub sT
  have hterm : ∀ n : ℕ, (∫ r in Ioi (0 : ℝ), cexp (-((r : ℂ) * 1) / τ) *
      rhoTerm (cexp (I * u)) (r * 1) n * 1) - (∫ r in Ioi (0 : ℝ), cexp (-((r : ℂ) * e) / τ) *
      rhoTerm (cexp (I * u)) (r * e) n * e) = ∑' j : ℕ, Tkm w p (j, n) := fun n ↦ by
    have h := n76_jr_term_rot hs ha1 hae hu hb1 hb2 n
    simp only [mul_one]
    exact h
  simp only [hterm] at hdiff
  have hT := n52_rot_T_summable hw hp
  have hM : ∀ n : ℕ, HasSum (fun j ↦ (Tkm w p ∘ Equiv.prodComm ℕ ℕ) (n, j))
      (∑' j : ℕ, Tkm w p (j, n)) := fun n ↦ by
    have := (n52_rot_T_summable_n hw hp n).hasSum
    simpa using this
  have h1 := ((Equiv.hasSum_iff _).2 hT.hasSum).prod_fiberwise hM
  have h2 := hT.hasSum.prod_fiberwise fun j ↦ (hasSum_log_succ (z := w * p ^ j) (by
    rw [norm_mul, norm_pow]
    calc ‖w‖ * ‖p‖ ^ j ≤ ‖w‖ * 1 :=
          mul_le_mul_of_nonneg_left (pow_le_one₀ (norm_nonneg _) hp.le) (norm_nonneg _)
      _ < 1 := by linarith))
  have h3 := h2.neg
  simp only [neg_neg] at h3
  rw [← hdiff.unique h1] at h3
  convert h3 using 1
  ring

/-- **Lemma P292 (a)** of v228 (generic form): for `τ` with `Re(1/τ) > 0`, a direction
`0 < θ < π/2` with `Re(e^{iθ}/τ) > 0`, `Im û > 0` and `arg(û − 2πk) ≠ θ` for all `k`, with
`K_θ = {k : 0 < arg(û − 2πk) < θ}`: `|z̃_k| < 1` for `k ∈ K_θ` and
`∫₀^∞ e^{−s/τ}ρ̂(z, s) ds = ∫₀^{∞e^{iθ}} e^{−s/τ}ρ̂(z, s) ds − Σ_{k∈K_θ} log(1 − z̃_k)`. -/
theorem n76_jr_P292a_gen {τ : ℂ} {θ : ℝ} (hθ0 : 0 < θ) (hθ1 : θ < π / 2)
    (ha1 : 0 < (1 / τ).re) (hae : 0 < (cexp (θ * I) / τ).re) {u : ℂ}
    (hu : 0 < u.im) (harg : ∀ k : ℤ, arg (u - 2 * π * k) ≠ θ) :
    (∀ k ∈ n52_rot_K θ u, ‖n52_rot_zt τ u k‖ < 1) ∧
    Summable (fun k : n52_rot_K θ u ↦ log (1 - n52_rot_zt τ u k)) ∧
    ∫ s in Ioi (0 : ℝ), cexp (-(s : ℂ) / τ) * rhoHat (cexp (I * u)) s =
      (∫ r in Ioi (0 : ℝ), cexp (-((r : ℂ) * cexp (θ * I)) / τ) *
        rhoHat (cexp (I * u)) (r * cexp (θ * I)) * cexp (θ * I)) -
      ∑' k : n52_rot_K θ u, log (1 - n52_rot_zt τ u k) := by
  have hpi := Real.pi_pos
  have hs : 0 < Real.sin θ := Real.sin_pos_of_pos_of_lt_pi hθ0 (by linarith)
  set A := n52_rot_A θ u with hA_def
  have hA : ∀ k : ℤ, A ≠ 2 * π * k := fun k h ↦ by
    have hx : 0 < (u - 2 * π * k).im := by simpa using hu
    exact harg k ((n52_rot_arg hθ0 hθ1 hx).2.2.2 (by rw [n52_rot_A_sub_int, ← hA_def, h]; ring))
  set x := A / (2 * π) with hx_def
  set k₀ : ℤ := ⌈x⌉ - 1 with hk₀
  have hk1 : 0 < A - 2 * π * k₀ := by
    have h1 : ((⌈x⌉ : ℤ) : ℝ) < x + 1 := Int.ceil_lt_add_one x
    have h2 : (k₀ : ℝ) < x := by rw [hk₀]; push_cast; linarith
    have h3 : 2 * π * (k₀ : ℝ) < 2 * π * x := mul_lt_mul_of_pos_left h2 (by positivity)
    rw [hx_def, mul_div_cancel₀ _ (by positivity)] at h3
    linarith
  have hk2 : A - 2 * π * k₀ < 2 * π := by
    have h1 : x ≤ ((⌈x⌉ : ℤ) : ℝ) := Int.le_ceil x
    have h3 : 2 * π * x ≤ 2 * π * ((⌈x⌉ : ℤ) : ℝ) := mul_le_mul_of_nonneg_left h1 (by positivity)
    rw [hx_def, mul_div_cancel₀ _ (by positivity)] at h3
    have h4 := hA ⌈x⌉
    have h5 : A < 2 * π * ((⌈x⌉ : ℤ) : ℝ) := lt_of_le_of_ne h3 h4
    rw [hk₀]; push_cast; linarith
  obtain ⟨-, -, hsum⟩ := n76_jr_main hs ha1 hae hu hk1 hk2
  have hmemK := n52_rot_mem_K hθ0 hθ1 hu
  have hKle : ∀ k : ℤ, k ∈ n52_rot_K θ u ↔ k ≤ k₀ := fun k ↦ by
    rw [hmemK, ← hA_def, sub_pos]
    constructor
    · intro h
      have h1 : (k : ℝ) < x := by
        rw [hx_def, lt_div_iff₀ (by positivity)]; linarith
      have h2 : k < ⌈x⌉ := Int.lt_ceil.2 h1
      omega
    · intro h
      have h1 : (k : ℝ) ≤ k₀ := by exact_mod_cast h
      nlinarith
  let eqv : ℕ ≃ n52_rot_K θ u :=
    { toFun := fun j ↦ ⟨k₀ - j, (hKle _).2 (by omega)⟩
      invFun := fun k ↦ (k₀ - k).toNat
      left_inv := fun j ↦ by simp
      right_inv := fun k ↦ by
        have := (hKle k).1 k.2
        ext; simp only; omega }
  have hf : (fun k : n52_rot_K θ u ↦ log (1 - n52_rot_zt τ u k)) ∘ eqv =
      fun j : ℕ ↦ log (1 - n52_rot_zt τ u k₀ * cexp (-(2 * π ^ 2) / τ) ^ j) := by
    funext j
    simp only [Function.comp, eqv, Equiv.coe_fn_mk]
    rw [n52_rot_zt_sub]
  have hK : HasSum (fun k : n52_rot_K θ u ↦ log (1 - n52_rot_zt τ u k))
      (n52_rot_Lray τ θ u - n52_rot_Lreal τ u) := by
    rw [← eqv.hasSum_iff, hf]; exact hsum
  refine ⟨fun k hk ↦ n76_jr_norm_zt hs ha1 hae hu ((hmemK k).1 hk), hK.summable, ?_⟩
  rw [hK.tsum_eq]
  simp only [n52_rot_Lray, n52_rot_Lreal]
  ring

/-- `Re(1/(ρe^{iφ})) = cos φ/ρ`. -/
lemma n76_jr_re_inv {ρ : ℝ} (hρ : 0 < ρ) (φ : ℝ) :
    (1 / (ρ * cexp (φ * I))).re = Real.cos φ / ρ := by
  have h := MockTheta.N76.n76_re_exp_div hρ φ 0
  simpa using h

/-- **Lemma P292 (a)** of v228: `τ = ρe^{iφ}`, `0 < θ ≤ φ < π/2`, `Im û > 0`,
`arg(û − 2πk) ≠ θ` for all `k ∈ ℤ`, `K_θ = {k : 0 < arg(û − 2πk) < θ}`. Then `|z̃_k| < 1` for
`k ∈ K_θ` and
`∫₀^∞ e^{−s/τ}ρ̂(z, s) ds = ∫₀^{∞e^{iθ}} e^{−s/τ}ρ̂(z, s) ds − Σ_{k∈K_θ} log(1 − z̃_k)`.

Scope: as Lemma P268 (a) of v218 (`MockTheta.N52.n52_rot_P268_a`): `ρ̂ = V210.rhoHat` at
`z = e^{iû}`, `z̃_k = n52_rot_zt τ û k`, `K_θ = n52_rot_K θ û`, `log` principal; the integral along
the ray is the Bochner integral over `r > 0` of `e^{−re^{iθ}/τ}ρ̂(z, re^{iθ})e^{iθ}`; the sum over
`K_θ` is a `tsum` over the subtype and its convergence is part of the statement. Only
`cos φ > 0` and `cos(φ − θ) > 0` are used (`n76_jr_P292a_gen`, for any `τ`).

[formalises: v228 Lemma P292 (a)] -/
theorem n76_jr_P292a {ρ φ θ : ℝ} (hρ : 0 < ρ) (hθ0 : 0 < θ) (hθφ : θ ≤ φ) (hφ1 : φ < π / 2)
    {u : ℂ} (hu : 0 < u.im) (harg : ∀ k : ℤ, arg (u - 2 * π * k) ≠ θ) :
    (∀ k ∈ n52_rot_K θ u, ‖n52_rot_zt (ρ * cexp (φ * I)) u k‖ < 1) ∧
    Summable (fun k : n52_rot_K θ u ↦ log (1 - n52_rot_zt (ρ * cexp (φ * I)) u k)) ∧
    ∫ s in Ioi (0 : ℝ), cexp (-(s : ℂ) / (ρ * cexp (φ * I))) * rhoHat (cexp (I * u)) s =
      (∫ r in Ioi (0 : ℝ), cexp (-((r : ℂ) * cexp (θ * I)) / (ρ * cexp (φ * I))) *
        rhoHat (cexp (I * u)) (r * cexp (θ * I)) * cexp (θ * I)) -
      ∑' k : n52_rot_K θ u, log (1 - n52_rot_zt (ρ * cexp (φ * I)) u k) := by
  have hpi := Real.pi_pos
  have ha1 : 0 < (1 / (ρ * cexp (φ * I))).re := by
    rw [n76_jr_re_inv hρ]
    exact div_pos (Real.cos_pos_of_mem_Ioo ⟨by linarith, hφ1⟩) hρ
  have hae : 0 < (cexp (θ * I) / (ρ * cexp (φ * I))).re := by
    rw [n76_re_exp_div hρ]
    exact div_pos (Real.cos_pos_of_mem_Ioo ⟨by linarith, by linarith⟩) hρ
  exact n76_jr_P292a_gen hθ0 (by linarith) ha1 hae hu harg

end MockTheta.N76
