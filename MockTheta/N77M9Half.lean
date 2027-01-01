module

public import MockTheta.N77M9Whole
public import MockTheta.N67ABorel
import Mathlib.Tactic

/-!
# Theorem 308 (1), (2) at `a = ½` on the directions `[−120°, −41°]`

v17 Theorem 5 (`N67.n67_a_thm5`, directions `[−120°, −80°]`, series `Φ` of v13) and the extended
Patch C of Theorem 308 (`n77_m9_thm308F_E`, directions `[−112°, −41°]`) give one Borel transform on
the neighbourhood of the sector `[−120°, −41°]`:

* `n77_m9_asym_unique`: uniqueness of asymptotic expansions along `x = 1/X → 0`;
* `n77_m9_phi_eq`: the coefficients `aₖ` of v13 are `c_k(−1)` (both expand `P·J(1/(2b))`);
* `n77_m9_nb_star`: the `ρ`-neighbourhood of a sector is star-convex about `0`;
* `n77_m9_thm308_half`: the glued statement.
-/

@[expose] public section

open Complex Set Filter Topology Metric MeasureTheory QSeries.Analytic QSeries.Borel
open scoped Real Nat

noncomputable section

namespace MockTheta.N77

open MockTheta.Z9 MockTheta.N29 MockTheta.N33 MockTheta.N62 MockTheta.N66 MockTheta.N67

/-- **Uniqueness of asymptotic expansions** along a curve `T(X) → 0`, `T(X) ≠ 0`. -/
lemma n77_m9_asym_unique {f T : ℝ → ℂ} {c d : ℕ → ℂ} (hT0 : ∀ᶠ X in atTop, T X ≠ 0)
    (hT : Tendsto (fun X ↦ ‖T X‖) atTop (𝓝 0))
    (hc : ∀ K : ℕ, ∃ M X₀ : ℝ, ∀ X, X₀ ≤ X →
      ‖f X - ∑ k ∈ Finset.range K, c k * T X ^ k‖ ≤ M * ‖T X‖ ^ K)
    (hd : ∀ K : ℕ, ∃ M X₀ : ℝ, ∀ X, X₀ ≤ X →
      ‖f X - ∑ k ∈ Finset.range K, d k * T X ^ k‖ ≤ M * ‖T X‖ ^ K) : c = d := by
  funext k
  induction k using Nat.strong_induction_on with
  | _ k ih =>
    obtain ⟨M1, X1, h1⟩ := hc (k + 1)
    obtain ⟨M2, X2, h2⟩ := hd (k + 1)
    have key : ∀ᶠ X in atTop, ‖c k - d k‖ ≤ (M1 + M2) * ‖T X‖ := by
      filter_upwards [hT0, eventually_ge_atTop (max X1 X2)] with X hX0 hX
      have hs : ∑ j ∈ Finset.range (k + 1), c j * T X ^ j -
          ∑ j ∈ Finset.range (k + 1), d j * T X ^ j = (c k - d k) * T X ^ k := by
        rw [← Finset.sum_sub_distrib, Finset.sum_range_succ,
          Finset.sum_eq_zero fun j hj ↦ by rw [ih j (Finset.mem_range.1 hj), sub_self], zero_add]
        ring
      have hb : ‖(c k - d k) * T X ^ k‖ ≤ (M1 + M2) * ‖T X‖ ^ (k + 1) := by
        rw [← hs]
        calc _ = ‖(f X - ∑ j ∈ Finset.range (k + 1), d j * T X ^ j) -
              (f X - ∑ j ∈ Finset.range (k + 1), c j * T X ^ j)‖ := by congr 1; ring
          _ ≤ _ := norm_sub_le _ _
          _ ≤ M2 * ‖T X‖ ^ (k + 1) + M1 * ‖T X‖ ^ (k + 1) :=
              add_le_add (h2 X ((le_max_right _ _).trans hX)) (h1 X ((le_max_left _ _).trans hX))
          _ = _ := by ring
      have hn : 0 < ‖T X‖ ^ k := pow_pos (norm_pos_iff.2 hX0) k
      rw [norm_mul, norm_pow, pow_succ, ← mul_assoc] at hb
      have := le_of_mul_le_mul_right (by linarith : ‖c k - d k‖ * ‖T X‖ ^ k ≤
        (M1 + M2) * ‖T X‖ * ‖T X‖ ^ k) hn
      exact this
    have hlim : Tendsto (fun X ↦ (M1 + M2) * ‖T X‖) atTop (𝓝 0) := by
      simpa using hT.const_mul (M1 + M2)
    have := ge_of_tendsto hlim key
    exact sub_eq_zero.1 (norm_le_zero_iff.1 this)

lemma n77_m9_half_val (x : ℂ) :
    I * n33_P x * cexp (-(π * I * ((1 / 2 : ℝ) : ℂ))) *
      n29_FJ (π / 18) x (((1 / 2 : ℝ) : ℂ) / z9_b x) =
    n33_P x * n29_FJ (π / 18) x (1 / (2 * z9_b x)) := by
  have e : cexp (-(π * I * ((1 / 2 : ℝ) : ℂ))) = -I := by
    rw [show -(π * I * ((1 / 2 : ℝ) : ℂ)) = -(π / 2 * I) by push_cast; ring, Complex.exp_neg,
      Complex.exp_pi_div_two_mul_I, inv_I]
  rw [e, show ((1 / 2 : ℝ) : ℂ) / z9_b x = 1 / (2 * z9_b x) by push_cast; field_simp]
  ring_nf; rw [I_sq]; ring

/-- **The coefficients of v13 are `c_k(−1)`**: `aₖ = c_k(e^{πi})`. -/
lemma n77_m9_phi_eq : n67_c_phi = fun k ↦ n77_m9_c k (cexp (2 * π * I * ((1 / 2 : ℝ) : ℂ))) := by
  have hpi := Real.pi_pos
  set T : ℝ → ℂ := fun X ↦ n62_s_t ((X⁻¹ : ℝ) : ℂ)
  have hTn : ∀ X : ℝ, 0 < X → ‖T X‖ = 2 * π / X := fun X hX ↦ by
    simp only [T]; rw [n77_m9_norm_t, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
    field_simp
  refine n77_m9_asym_unique (f := fun X ↦ n33_P ((X⁻¹ : ℝ) : ℂ) *
    n29_FJ (π / 18) ((X⁻¹ : ℝ) : ℂ) (1 / (2 * z9_b ((X⁻¹ : ℝ) : ℂ)))) (T := T) ?_ ?_ ?_ ?_
  · filter_upwards [eventually_gt_atTop 0] with X hX
    rw [← norm_pos_iff, hTn X hX]; positivity
  · have : Tendsto (fun X : ℝ ↦ 2 * π / X) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop tendsto_id
    refine this.congr' ?_
    filter_upwards [eventually_gt_atTop 0] with X hX
    rw [hTn X hX]
  · obtain ⟨⟨A, hA, h⟩, -⟩ := n67_c_thm4
    intro K
    refine ⟨A * K ! * 240 ^ K, 200 * π, fun X hX ↦ ?_⟩
    have hX0 : 0 < X := by linarith
    have hS : ((X⁻¹ : ℝ) : ℂ) ∈ n66_S := by
      refine ⟨by exact_mod_cast (inv_pos.2 hX0).ne', ?_, by simpa using hX0, ?_⟩
      · rw [Complex.norm_real, Real.norm_of_nonneg (by positivity), one_div]
        exact inv_anti₀ (by positivity) hX
      · rw [← ofReal_inv, inv_inv, ofReal_re]; nlinarith [Real.pi_gt_three]
    refine ((h _ hS K).1).trans (le_of_eq ?_)
    rw [mul_pow]; ring
  · obtain ⟨A, B, X₀, -, -, -, h⟩ := n77_m9_thm307_one (a₁ := 1 / 2) (by norm_num)
    intro K
    refine ⟨A * K ! * B ^ K, X₀, fun X hX ↦ ?_⟩
    have := h X hX (1 / 2) le_rfl (by norm_num) K
    rw [n77_m9_half_val] at this
    refine this.trans (le_of_eq ?_)
    rw [mul_pow]; ring

/-- The `ρ`-neighbourhood `{ξ : ∃ θ ∈ Θ, dist(e^{−iθ}ξ, [0, ∞)) < ρ}` of the sector `Θ`. -/
def n77_m9_nb (Θ : Set ℝ) (ρ : ℝ) : Set ℂ :=
  {ξ : ℂ | ∃ θ ∈ Θ, cexp (-(θ * I)) * ξ ∈ borelStrip ρ}

lemma n77_m9_nb_open (Θ : Set ℝ) (ρ : ℝ) : IsOpen (n77_m9_nb Θ ρ) := by
  have : n77_m9_nb Θ ρ = ⋃ θ ∈ Θ, {ξ : ℂ | cexp (-(θ * I)) * ξ ∈ borelStrip ρ} := by
    ext ξ; simp [n77_m9_nb]
  rw [this]; exact isOpen_biUnion fun θ _ ↦ isOpen_rot_borelStrip θ ρ

lemma n77_m9_nb_star (Θ : Set ℝ) {ρ : ℝ} (hρ : 0 < ρ) : StarConvex ℝ 0 (n77_m9_nb Θ ρ) := by
  rintro ξ ⟨θ, hθ, r, hr, hξ⟩ a b ha hb hab
  refine ⟨θ, hθ, b * r, mul_nonneg hb hr, ?_⟩
  rw [smul_zero, zero_add, Complex.real_smul]
  rcases hb.eq_or_lt with h | h
  · rw [← h]; simpa using hρ
  · calc ‖cexp (-(θ * I)) * ((b : ℂ) * ξ) - ((b * r : ℝ) : ℂ)‖ =
        b * ‖cexp (-(θ * I)) * ξ - r‖ := by
          rw [show cexp (-(θ * I)) * ((b : ℂ) * ξ) - ((b * r : ℝ) : ℂ) =
            (b : ℂ) * (cexp (-(θ * I)) * ξ - r) by push_cast; ring, norm_mul, Complex.norm_real,
            Real.norm_of_nonneg hb]
      _ ≤ 1 * ‖cexp (-(θ * I)) * ξ - r‖ := by
          gcongr
          linarith
      _ < ρ := by rw [one_mul]; exact hξ

lemma n77_m9_zero_nb {Θ : Set ℝ} {θ : ℝ} (hθ : θ ∈ Θ) {ρ : ℝ} (hρ : 0 < ρ) :
    (0 : ℂ) ∈ n77_m9_nb Θ ρ := ⟨θ, hθ, 0, le_rfl, by simpa using hρ⟩

lemma n77_m9_ray_nb {Θ : Set ℝ} {θ : ℝ} (hθ : θ ∈ Θ) {ρ : ℝ} (hρ : 0 < ρ) {r : ℝ}
    (hr : 0 ≤ r) : cexp (θ * I) * r ∈ n77_m9_nb Θ ρ :=
  ⟨θ, hθ, r, hr, by
    rw [← mul_assoc, ← Complex.exp_add, neg_add_cancel, Complex.exp_zero, one_mul]
    simpa using hρ⟩

lemma n77_m9_borelSum_congr {θ : ℝ} {B B' : ℂ → ℂ}
    (h : ∀ r : ℝ, 0 < r → B (cexp (θ * I) * r) = B' (cexp (θ * I) * r)) (t : ℂ) :
    borelSum θ B t = borelSum θ B' t := by
  unfold borelSum laplaceRay
  congr 1
  refine setIntegral_congr_fun measurableSet_Ioi fun r hr ↦ ?_
  rw [h r hr]

/-- **v276 Theorem 308 (1), (2) at `a = ½` on `θ₀ ∈ [−120°, −41°]`**: the Borel transform `B` of
`Σ c_k(−1)tᵏ` is holomorphic on the `ρ`-neighbourhood of the sector `[−120°, −41°]`, bounded by
`C·e^{|ξ|/R}` on every narrower neighbourhood, `P·J(1/(2b)) = 𝒮_{θ₀}[B]` on `C_R(θ₀)` for
`θ₀ ∈ [−120°, −80°]`, `F(½; t) = 𝒮_{θ₀}[B](t)` on `C_R(θ₀)` for `θ₀ ∈ [−112°, −41°]`, and
`P·J(1/(2b)) = iPe^{−πi/2}J(½/b) = 𝒮_{θ₀}[B](t)` at real `0 < 2πx < R·cos(θ₀ + 90°)` for every
`θ₀ ∈ [−120°, −41°]`. -/
theorem n77_m9_thm308_half : ∃ ρ R : ℝ, 0 < ρ ∧ 0 < R ∧ ∃ B : ℂ → ℂ,
    DifferentiableOn ℂ B (n77_m9_nb (Icc (n77_m9_deg (-120)) (n77_m9_deg (-41))) ρ) ∧
    (∀ ξ ∈ ball (0 : ℂ) ρ, HasSum (fun k ↦ n77_m9_c k (cexp (2 * π * I * ((1 / 2 : ℝ) : ℂ))) *
      ξ ^ k / (k ! : ℂ)) (B ξ)) ∧
    (∀ ρ' : ℝ, 0 < ρ' → ρ' < ρ → ∃ C : ℝ, ∀ ξ ∈ n77_m9_nb (Icc (n77_m9_deg (-120))
      (n77_m9_deg (-41))) ρ', ‖B ξ‖ ≤ C * Real.exp (‖ξ‖ / R)) ∧
    (∀ θ ∈ Icc (n77_m9_deg (-120)) (n77_m9_deg (-80)), ∀ x : ℂ,
      cexp (-(θ * I)) * n62_s_t x ∈ borelDisc R →
      n33_P x * n29_FJ (π / 18) x (1 / (2 * z9_b x)) = borelSum θ B (n62_s_t x)) ∧
    (∀ θ ∈ Icc (n77_m9_deg (-112)) (n77_m9_deg (-41)), ∀ t : ℂ,
      cexp (-(θ * I)) * t ∈ borelDisc R →
      n77_m9_Fp (n77_m9_blocksC ++ n77_m9_blocksE) (1 / 2) (I * t / (2 * π)) = borelSum θ B t) ∧
    (∀ θ ∈ Icc (n77_m9_deg (-120)) (n77_m9_deg (-41)), ∀ x : ℝ, 0 < x →
      2 * π * x < R * Real.cos (θ + π / 2) →
      n77_m9_tgtJ (1 / 2) x = borelSum θ B (n62_s_t x)) := by
  have hpi := Real.pi_pos
  obtain ⟨B1, B0, hB1d, -, hB1s, -, ⟨C1, hC1⟩, hB1e⟩ := n67_a_thm5
  obtain ⟨A2, σ, R2, -, hσ, hR2, hE⟩ := n77_m9_thm308F_E
  obtain ⟨B2, hB2d, hB2s, hB2b, hB2e, hB2r⟩ := hE (1 / 2) ⟨le_rfl, le_rfl⟩
  set Θ1 := Icc (n77_m9_deg (-120)) (n77_m9_deg (-80))
  set Θ2 := Icc (n77_m9_deg (-112)) (n77_m9_deg (-41))
  set Θ := Icc (n77_m9_deg (-120)) (n77_m9_deg (-41))
  have hΘ1 : n67_a_Theta = Θ1 := by
    simp only [n67_a_Theta, Θ1, n77_m9_deg]; congr 1 <;> push_cast <;> ring
  rw [hΘ1] at hB1e hC1 hB1d
  set ρ := min (1 / 241) σ⁻¹
  have hρ : 0 < ρ := lt_min (by norm_num) (inv_pos.2 hσ)
  set N1 := n77_m9_nb Θ1 ρ
  set N2 := n77_m9_nb Θ2 ρ
  have hm1 : n77_m9_deg (-120) ∈ Θ1 := ⟨le_rfl, n77_m9_deg_le (by norm_num)⟩
  have hm2 : n77_m9_deg (-80) ∈ Θ2 := ⟨n77_m9_deg_le (by norm_num), n77_m9_deg_le (by norm_num)⟩
  have hN1 : ∀ ξ ∈ N1, ∃ θ ∈ Θ1, ∃ r : ℝ, 0 ≤ r ∧ ‖ξ - r * cexp (θ * I)‖ < 1 / 240 :=
    fun ξ ⟨θ, hθ, hξ⟩ ↦ by
      obtain ⟨r, hr, h⟩ := (mem_rot_borelStrip_iff θ ρ ξ).1 hξ
      exact ⟨θ, hθ, r, hr, h.trans_le ((min_le_left _ _).trans (by norm_num))⟩
  have hB1N : DifferentiableOn ℂ B1 N1 := hB1d.mono fun ξ hξ ↦ hN1 ξ hξ
  have hB2N : DifferentiableOn ℂ B2 N2 := hB2d.mono fun ξ ⟨θ, hθ, r, hr, h⟩ ↦
    ⟨θ, hθ, r, hr, h.trans_le (min_le_right _ _)⟩
  -- the two transforms agree near `0`
  have hphi := n77_m9_phi_eq
  have h0 : ∀ ξ ∈ ball (0 : ℂ) ρ, B1 ξ = B2 ξ := fun ξ hξ ↦ by
    have h1 := hB1s ξ (mem_ball.2 ((mem_ball.1 hξ).trans_le
      ((min_le_left _ _).trans (by norm_num))))
    have h2 := hB2s ξ (mem_ball.2 ((mem_ball.1 hξ).trans_le (min_le_right _ _)))
    rw [hphi] at h1
    exact h1.unique h2
  have hU : IsOpen (N1 ∩ N2) := (n77_m9_nb_open _ _).inter (n77_m9_nb_open _ _)
  have h0U : (0 : ℂ) ∈ N1 ∩ N2 := ⟨n77_m9_zero_nb hm1 hρ, n77_m9_zero_nb hm2 hρ⟩
  have hagree : EqOn B1 B2 (N1 ∩ N2) :=
    ((hB1N.mono inter_subset_left).analyticOnNhd hU).eqOn_of_preconnected_of_eventuallyEq
      ((hB2N.mono inter_subset_right).analyticOnNhd hU)
      (((n77_m9_nb_star Θ1 hρ).inter (n77_m9_nb_star Θ2 hρ)).isPathConnected
        h0U).isConnected.isPreconnected h0U
      (Filter.eventually_of_mem (ball_mem_nhds 0 hρ) h0)
  classical
  set B : ℂ → ℂ := fun ξ ↦ if ξ ∈ N1 then B1 ξ else B2 ξ
  have hBN1 : ∀ ξ ∈ N1, B ξ = B1 ξ := fun ξ h ↦ if_pos h
  have hBN2 : ∀ ξ ∈ N2, B ξ = B2 ξ := fun ξ h ↦ by
    by_cases h1 : ξ ∈ N1
    · rw [hBN1 ξ h1]; exact hagree ⟨h1, h⟩
    · exact if_neg h1
  have hcover : ∀ θ ∈ Θ, θ ∈ Θ1 ∨ θ ∈ Θ2 := fun θ ⟨h1, h2⟩ ↦ by
    rcases le_or_gt θ (n77_m9_deg (-80)) with h | h
    · exact Or.inl ⟨h1, h⟩
    · exact Or.inr ⟨le_trans (n77_m9_deg_le (by norm_num)) h.le, h2⟩
  set R := min (1 / 100) R2
  have hR : 0 < R := lt_min (by norm_num) hR2
  refine ⟨ρ, R, hρ, hR, B, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rintro ξ ⟨θ, hθ, hξ⟩
    rcases hcover θ hθ with h | h
    · have hm : ξ ∈ N1 := ⟨θ, h, hξ⟩
      exact ((hB1N ξ hm).differentiableAt ((n77_m9_nb_open _ _).mem_nhds hm)).congr_of_eventuallyEq
        (Filter.eventually_of_mem ((n77_m9_nb_open _ _).mem_nhds hm) hBN1)
        |>.differentiableWithinAt
    · have hm : ξ ∈ N2 := ⟨θ, h, hξ⟩
      exact ((hB2N ξ hm).differentiableAt ((n77_m9_nb_open _ _).mem_nhds hm)).congr_of_eventuallyEq
        (Filter.eventually_of_mem ((n77_m9_nb_open _ _).mem_nhds hm) hBN2)
        |>.differentiableWithinAt
  · intro ξ hξ
    rw [hBN2 ξ (ball_subset_borelStrip ρ hξ |> fun h ↦ ⟨n77_m9_deg (-80), hm2, by
      rw [show cexp (-((n77_m9_deg (-80) : ℂ) * I)) * ξ = cexp (-((n77_m9_deg (-80) : ℂ) * I)) * ξ
        from rfl]
      refine ball_subset_borelStrip ρ ?_
      rw [mem_ball_zero_iff, norm_mul, show -((n77_m9_deg (-80) : ℂ) * I) =
        ((-n77_m9_deg (-80) : ℝ) : ℂ) * I by push_cast; ring, Complex.norm_exp_ofReal_mul_I,
        one_mul]
      exact mem_ball_zero_iff.1 hξ⟩)]
    exact hB2s ξ (mem_ball.2 ((mem_ball.1 hξ).trans_le (min_le_right _ _)))
  · intro ρ' hρ' hρρ
    have hs' : σ < ρ'⁻¹ := by
      rw [lt_inv_comm₀ hσ hρ']; exact hρρ.trans_le (min_le_right _ _)
    obtain hK2 := hB2b ρ'⁻¹ hs'
    refine ⟨max (max C1 (sokalConst A2 σ ρ'⁻¹ R2)) 0, fun ξ ⟨θ, hθ, hξ⟩ ↦ ?_⟩
    have hexp1 : Real.exp (‖ξ‖ / (1 / 100)) ≤ Real.exp (‖ξ‖ / R) :=
      Real.exp_le_exp.2 (div_le_div_of_nonneg_left (norm_nonneg _) hR (min_le_left _ _))
    have hexp2 : Real.exp (‖ξ‖ / R2) ≤ Real.exp (‖ξ‖ / R) :=
      Real.exp_le_exp.2 (div_le_div_of_nonneg_left (norm_nonneg _) hR (min_le_right _ _))
    rcases hcover θ hθ with h | h
    · have hm : ξ ∈ N1 := ⟨θ, h, (by
        obtain ⟨r, hr, hh⟩ := hξ; exact ⟨r, hr, hh.trans hρρ⟩)⟩
      rw [hBN1 ξ hm]
      obtain ⟨r, hr, hh⟩ := (mem_rot_borelStrip_iff θ ρ' ξ).1 hξ
      have hb := (hC1 ξ ⟨θ, h, r, hr, hh.le.trans (hρρ.le.trans (min_le_left _ _))⟩).1
      calc ‖B1 ξ‖ ≤ C1 * Real.exp (‖ξ‖ / (1 / 100)) := hb
        _ ≤ max (max C1 (sokalConst A2 σ ρ'⁻¹ R2)) 0 * Real.exp (‖ξ‖ / R) :=
          mul_le_mul ((le_max_left _ _).trans (le_max_left _ _)) hexp1 (Real.exp_pos _).le
            (le_max_right _ _)
    · have hm : ξ ∈ N2 := ⟨θ, h, (by
        obtain ⟨r, hr, hh⟩ := hξ; exact ⟨r, hr, hh.trans hρρ⟩)⟩
      rw [hBN2 ξ hm]
      have hb := hK2 θ h ξ (by rw [inv_inv]; exact hξ)
      calc ‖B2 ξ‖ ≤ sokalConst A2 σ ρ'⁻¹ R2 * Real.exp (‖ξ‖ / R2) := hb
        _ ≤ max (max C1 (sokalConst A2 σ ρ'⁻¹ R2)) 0 * Real.exp (‖ξ‖ / R) :=
          mul_le_mul ((le_max_right _ _).trans (le_max_left _ _)) hexp2 (Real.exp_pos _).le
            (le_max_right _ _)
  · intro θ hθ x hx
    have hx' : cexp (-(θ * I)) * n62_s_t x ∈ borelDisc (1 / 100) := by
      rw [mem_borelDisc_iff] at hx ⊢
      exact lt_of_le_of_lt (one_div_le_one_div_of_le hR (min_le_left _ _)) hx
    rw [(hB1e θ hθ x hx').1]
    exact n77_m9_borelSum_congr (fun r hr ↦ (hBN1 _ (n77_m9_ray_nb hθ hρ hr.le)).symm) _
  · intro θ hθ t ht
    have ht' : cexp (-(θ * I)) * t ∈ borelDisc R2 := by
      rw [mem_borelDisc_iff] at ht ⊢
      exact lt_of_le_of_lt (one_div_le_one_div_of_le hR (min_le_right _ _)) ht
    rw [hB2e θ hθ t ht']
    exact n77_m9_borelSum_congr (fun r hr ↦ (hBN2 _ (n77_m9_ray_nb hθ hρ hr.le)).symm) _
  · intro θ hθ x hx hxR
    rcases hcover θ hθ with h | h
    · have hd := n77_m9_real_disc (hR.trans_le (min_le_left _ _)) hx
        (hxR.trans_le (mul_le_mul_of_nonneg_right (min_le_left _ _) (by
          by_contra hc; push_neg at hc; nlinarith)))
      rw [n77_m9_tgtJ, n77_m9_half_val, (hB1e θ h x hd).1]
      exact n77_m9_borelSum_congr (fun r hr ↦ (hBN1 _ (n77_m9_ray_nb h hρ hr.le)).symm) _
    · rw [hB2r θ h x hx (hxR.trans_le (mul_le_mul_of_nonneg_right (min_le_right _ _) (by
          by_contra hc; push_neg at hc; nlinarith)))]
      exact n77_m9_borelSum_congr (fun r hr ↦ (hBN2 _ (n77_m9_ray_nb h hρ hr.le)).symm) _

end MockTheta.N77
