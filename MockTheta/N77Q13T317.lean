module

public import MockTheta.N77Q13T316JI
public import MockTheta.N77Q10T316J
public import MockTheta.N77M9Sing
import Mathlib.Tactic

/-!
# v280 Theorem 317 (2): the exact Stokes jump for every `a ∈ [0.05, 0.55]`

* `n77_q13_jump_of`: two Theorem 308-type results (`n77_q10_T308F`) for `J` (patch `P`,
  `c(a) = a`) and `J − I` (patch `Q`, `c(a) = a + 1`) give, at small real `x > 0`, the jump
  `𝒮_{θ₋}[B₋] − 𝒮_{θ₊}[B₊] = iPe^{−πia}I(a/b)` for every pair of Borel continuations;
* `n77_q13_rot`: rotation of the Borel sum inside a closed sector of opening `≤ 90°`;
* `n77_q13_sing_of`: then `B(z; ·)` has no continuation of exponential type to a neighbourhood
  of the closed sector `θ₋ ≤ arg ξ ≤ θ₊` (`0 < a < 1`, `−180° < θ₋ ≤ θ₊ < 0°`);
* `n77_q13_thm317_two`: the four `a`-ranges of Theorem 317 (2), with `(θ₋, θ₊)` =
  `(−150°, −25°)`, `(−110°, −20°)`, `(−70°, −15°)`, `(−45°, −13°)` (corrected value).
-/

@[expose] public section

open Complex Set Filter Topology Metric MeasureTheory QSeries.Analytic QSeries.Borel
open scoped Real Nat

noncomputable section

namespace MockTheta.N77

open MockTheta.Z9 MockTheta.N29 MockTheta.N33 MockTheta.N62

/-- The jump property at `a` between the directions `θ₋` and `θ₊`. -/
def n77_q13_Jump (a θm θp : ℝ) : Prop :=
  ∃ R : ℝ, 0 < R ∧ ∀ x : ℝ, 0 < x → 2 * π * x < R * Real.cos (θm + π / 2) →
    2 * π * x < R * Real.cos (θp + π / 2) → ∀ ρ : ℝ, 0 < ρ → ∀ Bm Bp : ℂ → ℂ,
    DifferentiableOn ℂ Bm {ξ : ℂ | cexp (-(θm * I)) * ξ ∈ borelStrip ρ} →
    DifferentiableOn ℂ Bp {ξ : ℂ | cexp (-(θp * I)) * ξ ∈ borelStrip ρ} →
    (∀ ξ ∈ ball (0 : ℂ) ρ, HasSum (fun k ↦ n77_m9_c k (cexp (2 * π * I * a)) * ξ ^ k /
      (k ! : ℂ)) (Bm ξ)) →
    (∀ ξ ∈ ball (0 : ℂ) ρ, HasSum (fun k ↦ n77_m9_c k (cexp (2 * π * I * a)) * ξ ^ k /
      (k ! : ℂ)) (Bp ξ)) →
    borelSum θm Bm (n62_s_t x) - borelSum θp Bp (n62_s_t x) =
      I * n33_P x * cexp (-(π * I * a)) * n29_FI (π / 18) x ((a : ℂ) / z9_b x)

/-- **The jump from two Borel summability results.** -/
theorem n77_q13_jump_of {P Q : List (ℤ × ℤ × ℤ)} {SP SQ : Set ℝ} {θ1 θ2 θ3 θ4 : ℝ}
    (hP : n77_q10_T308F P SP (fun a ↦ a) n77_m9_tgtJ θ1 θ2)
    (hQ : n77_q10_T308F Q SQ (fun a ↦ a + 1) n77_m9_tgtJI θ3 θ4) {a : ℝ} (haP : a ∈ SP)
    (haQ : a ∈ SQ) {θm θp : ℝ} (hm : θm ∈ Icc θ1 θ2) (hp : θp ∈ Icc θ3 θ4) :
    n77_q13_Jump a θm θp := by
  obtain ⟨A1, σ1, R1, -, hσ1, hR1, hA⟩ := hP
  obtain ⟨A2, σ2, R2, -, hσ2, hR2, hB⟩ := hQ
  refine ⟨min R1 R2, lt_min hR1 hR2, fun x hx hxA hxB ρ hρ BA BB hBA hBB hsA hsB ↦ ?_⟩
  have hc1 : 0 ≤ Real.cos (θm + π / 2) := by
    by_contra h; push Not at h
    have := mul_neg_of_pos_of_neg (lt_min hR1 hR2) h
    have := Real.pi_pos; nlinarith
  have hc2 : 0 ≤ Real.cos (θp + π / 2) := by
    by_contra h; push Not at h
    have := mul_neg_of_pos_of_neg (lt_min hR1 hR2) h
    have := Real.pi_pos; nlinarith
  obtain ⟨BA0, hBA0d, hBA0s, -, -, hBA0r⟩ := hA a haP
  obtain ⟨BB0, hBB0d, hBB0s, -, -, hBB0r⟩ := hB a haQ
  have eA := hBA0r _ hm x hx (hxA.trans_le (mul_le_mul_of_nonneg_right (min_le_left _ _) hc1))
  have eB := hBB0r _ hp x hx (hxB.trans_le (mul_le_mul_of_nonneg_right (min_le_right _ _) hc2))
  set ρA := min ρ σ1⁻¹
  set ρB := min ρ σ2⁻¹
  have uA : borelSum θm BA (n62_s_t x) = borelSum θm BA0 (n62_s_t x) := by
    refine n77_m9_borelSum_unique (ρ := ρA) (lt_min hρ (inv_pos.2 hσ1))
      (hBA.mono fun ξ hξ ↦ ?_) (hBA0d.mono fun ξ hξ ↦ ⟨_, hm, ?_⟩) (fun ξ hξ ↦ ?_) _
    · obtain ⟨r, hr, h⟩ := hξ; exact ⟨r, hr, h.trans_le (min_le_left _ _)⟩
    · obtain ⟨r, hr, h⟩ := hξ; exact ⟨r, hr, h.trans_le (min_le_right _ _)⟩
    · have h1 := mem_ball.2 ((mem_ball.1 hξ).trans_le (min_le_left _ _))
      have h2 := mem_ball.2 ((mem_ball.1 hξ).trans_le (min_le_right _ _))
      exact (hsA ξ h1).unique (hBA0s ξ h2)
  have uB : borelSum θp BB (n62_s_t x) = borelSum θp BB0 (n62_s_t x) := by
    refine n77_m9_borelSum_unique (ρ := ρB) (lt_min hρ (inv_pos.2 hσ2))
      (hBB.mono fun ξ hξ ↦ ?_) (hBB0d.mono fun ξ hξ ↦ ⟨_, hp, ?_⟩) (fun ξ hξ ↦ ?_) _
    · obtain ⟨r, hr, h⟩ := hξ; exact ⟨r, hr, h.trans_le (min_le_left _ _)⟩
    · obtain ⟨r, hr, h⟩ := hξ; exact ⟨r, hr, h.trans_le (min_le_right _ _)⟩
    · have h1 := mem_ball.2 ((mem_ball.1 hξ).trans_le (min_le_left _ _))
      have h2 := mem_ball.2 ((mem_ball.1 hξ).trans_le (min_le_right _ _))
      exact (hsB ξ h1).unique (hBB0s ξ h2)
  rw [uA, uB, ← eA, ← eB, n77_m9_tgtJ, n77_m9_tgtJI]
  ring

/-- **Rotation inside a closed sector** `[α, β]` on which `B̂` is holomorphic (neighbourhood of
width `ρ`) with `|B̂(re^{iθ})| ≤ Ce^{Kr}`: `𝒮_{θ₁}[B̂](t) = 𝒮_{θ₂}[B̂](t)` for
`α ≤ θ₁ ≤ θ₂ ≤ β`, `θ₂ − θ₁ ≤ 90°`, `Re(e^{iθᵢ}/t) > |K|`. -/
lemma n77_q13_rot {Bh : ℂ → ℂ} {ρ C K α β : ℝ} (hρ : 0 < ρ)
    (hd : DifferentiableOn ℂ Bh {ξ : ℂ | ∃ θ ∈ Icc α β, cexp (-(θ * I)) * ξ ∈ borelStrip ρ})
    (hb : ∀ θ ∈ Icc α β, ∀ r : ℝ, 0 ≤ r → ‖Bh (r * cexp (θ * I))‖ ≤ C * Real.exp (K * r))
    {θ1 θ2 : ℝ} (h1 : α ≤ θ1) (h12 : θ1 ≤ θ2) (h2 : θ2 ≤ β) (hΔ : θ2 - θ1 ≤ π / 2) {t : ℂ}
    (ht1 : |K| < (cexp (θ1 * I) / t).re) (ht2 : |K| < (cexp (θ2 * I) / t).re) :
    borelSum θ1 Bh t = borelSum θ2 Bh t := by
  have hsec : ∀ a' c : ℝ, 0 ≤ a' → 0 ≤ c → ∃ θ ∈ Icc α β, ∃ r : ℝ, 0 ≤ r ∧
      (a' : ℂ) * cexp (θ1 * I) + c * cexp (θ2 * I) = r * cexp (θ * I) := by
    intro a' c ha hc
    obtain ⟨γ', ρ', g1, g2, g3, g4⟩ := n77_m9_sector_pt (γ₁ := -θ2) (γ₂ := -θ1) (a := c)
      (c := a') (by linarith) (by linarith) hc ha
    have hcos : 0 ≤ Real.cos (-θ1 - -θ2) := Real.cos_nonneg_of_mem_Icc ⟨by linarith,
      by linarith⟩
    have hρ0 : 0 ≤ ρ' := le_trans (mul_nonneg (by linarith) hcos) g3
    refine ⟨-γ', ⟨by linarith, by linarith⟩, ρ', hρ0, ?_⟩
    rw [show (a' : ℂ) * cexp (θ1 * I) + c * cexp (θ2 * I) =
      (c : ℂ) * cexp (-((-θ2 : ℝ) * I)) + a' * cexp (-((-θ1 : ℝ) * I)) by push_cast; ring_nf,
      g4]; push_cast; ring_nf
  refine n77_m9_borelSum_rotate (C := max C 0) (K := |K|) (fun a' c ha hc ↦ ?_)
    (fun a' c ha hc ↦ ?_) (by rwa [abs_abs]) (by rwa [abs_abs])
  · obtain ⟨θ, hθ, r, hr, he⟩ := hsec a' c ha hc
    rw [he]
    refine hd.differentiableAt (Filter.mem_of_superset (ball_mem_nhds _ hρ) fun ξ hξ ↦ ?_)
    refine ⟨θ, hθ, (mem_rot_borelStrip_iff θ ρ _).2 ⟨r, hr, ?_⟩⟩
    rw [mem_ball, dist_eq_norm] at hξ; exact hξ
  · obtain ⟨θ, hθ, r, hr, he⟩ := hsec a' c ha hc
    rw [he]
    have hr' : r ≤ a' + c := by
      have : ‖(r : ℂ) * cexp (θ * I)‖ = r := by
        rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hr, Complex.norm_exp_ofReal_mul_I,
          mul_one]
      rw [← this, ← he]
      refine (norm_add_le _ _).trans ?_
      rw [norm_mul, norm_mul, Complex.norm_real, Complex.norm_real, Real.norm_of_nonneg ha,
        Real.norm_of_nonneg hc, Complex.norm_exp_ofReal_mul_I, Complex.norm_exp_ofReal_mul_I]
      linarith
    refine (hb θ hθ r hr).trans ?_
    have e1 : K * r ≤ |(|K|)| * (a' + c) := by
      rw [abs_abs]
      nlinarith [le_abs_self K, abs_nonneg K]
    calc C * Real.exp (K * r) ≤ max C 0 * Real.exp (K * r) :=
          mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.exp_pos _).le
      _ ≤ _ := mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 e1) (le_max_right _ _)

/-- No continuation of `Σ c_k(z)ξᵏ/k!` of exponential type to a neighbourhood of the closed
sector `θ₋ ≤ arg ξ ≤ θ₊`. -/
def n77_q13_NoCont (a θm θp : ℝ) : Prop :=
  ¬ ∃ (Bh : ℂ → ℂ) (ρ C K : ℝ), 0 < ρ ∧
    DifferentiableOn ℂ Bh {ξ : ℂ | ∃ θ ∈ Icc θm θp, cexp (-(θ * I)) * ξ ∈ borelStrip ρ} ∧
    (∀ θ ∈ Icc θm θp, ∀ r : ℝ, 0 ≤ r → ‖Bh (r * cexp (θ * I))‖ ≤ C * Real.exp (K * r)) ∧
    (∀ ξ ∈ ball (0 : ℂ) ρ, HasSum (fun k ↦ n77_m9_c k (cexp (2 * π * I * a)) * ξ ^ k /
      (k ! : ℂ)) (Bh ξ))

/-- **The singularity from the jump** (rotation in two steps through `θ_m`). -/
theorem n77_q13_sing_of {a θm θc θp : ℝ} (ha0 : 0 < a) (ha1 : a < 1)
    (hJ : n77_q13_Jump a θm θp) (h0 : -π < θm) (h1 : θm ≤ θc) (h2 : θc ≤ θp) (h3 : θp < 0)
    (h4 : θc - θm ≤ π / 2) (h5 : θp - θc ≤ π / 2) : n77_q13_NoCont a θm θp := by
  rintro ⟨Bh, ρ, C, K, hρ, hd, hb, hs⟩
  have hpi := Real.pi_pos
  obtain ⟨R, hR, hjump⟩ := hJ
  obtain ⟨x₂, hx₂, hI⟩ := n77_m9_FI_ne ha0 ha1
  have sinneg : ∀ θ : ℝ, -π < θ → θ < 0 → 0 < -Real.sin θ := fun θ g1 g2 ↦ by
    have := Real.sin_neg_of_neg_of_neg_pi_lt g2 g1; linarith
  have hcA : 0 < Real.cos (θm + π / 2) := by
    rw [Real.cos_add_pi_div_two]; exact sinneg θm h0 (by linarith)
  have hcB : 0 < Real.cos (θp + π / 2) := by
    rw [Real.cos_add_pi_div_two]; exact sinneg θp (by linarith) h3
  have hsA := sinneg θm h0 (by linarith)
  have hsB := sinneg θp (by linarith) h3
  have hsC := sinneg θc (by linarith) (by linarith)
  set mc := min (Real.cos (θm + π / 2)) (Real.cos (θp + π / 2))
  set ms := min (min (-Real.sin θm) (-Real.sin θp)) (-Real.sin θc)
  have hm1 : 0 < mc := lt_min hcA hcB
  have hm2 : 0 < ms := lt_min (lt_min hsA hsB) hsC
  set x := min (min x₂ (R * mc / (4 * π))) (ms / (4 * π * (|K| + 1)))
  have hx : 0 < x := lt_min (lt_min hx₂ (by positivity)) (by positivity)
  have hxa : x ≤ R * mc / (4 * π) := (min_le_left _ _).trans (min_le_right _ _)
  have hxb : x ≤ ms / (4 * π * (|K| + 1)) := min_le_right _ _
  have hxR : ∀ cθ : ℝ, mc ≤ cθ → 2 * π * x < R * cθ := fun cθ hc ↦ by
    have : 4 * π * x ≤ R * mc := by rw [le_div_iff₀ (by positivity)] at hxa; linarith
    have : R * mc ≤ R * cθ := mul_le_mul_of_nonneg_left hc hR.le
    nlinarith
  have hK : ∀ θ : ℝ, ms ≤ -Real.sin θ → |K| < (cexp (θ * I) / n62_s_t x).re := fun θ hs' ↦ by
    rw [n77_m9_re_ray hx, lt_div_iff₀ (by positivity)]
    have h1 : 4 * π * (|K| + 1) * x ≤ ms := by
      rw [le_div_iff₀ (by positivity)] at hxb; linarith
    nlinarith [abs_nonneg K]
  have hstrip : ∀ θ ∈ Icc θm θp, DifferentiableOn ℂ Bh
      {ξ : ℂ | cexp (-(θ * I)) * ξ ∈ borelStrip ρ} := fun θ hθ ↦ hd.mono fun ξ hξ ↦ ⟨θ, hθ, hξ⟩
  have hj := hjump x hx (hxR _ (min_le_left _ _)) (hxR _ (min_le_right _ _)) ρ hρ Bh Bh
    (hstrip θm ⟨le_rfl, by linarith⟩) (hstrip θp ⟨by linarith, le_rfl⟩) hs hs
  have kA := hK θm ((min_le_left _ _).trans (min_le_left _ _))
  have kB := hK θp ((min_le_left _ _).trans (min_le_right _ _))
  have kC := hK θc (min_le_right _ _)
  have r1 := n77_q13_rot hρ hd hb le_rfl h1 (by linarith) h4 kA kC
  have r2 := n77_q13_rot hρ hd hb (by linarith) h2 le_rfl h5 kC kB
  rw [r1, r2, sub_self] at hj
  have hP : n33_P x ≠ 0 := by
    have hx0 : (x : ℂ) ≠ 0 := by exact_mod_cast hx.ne'
    unfold n33_P QSeries.Modular.qOf
    refine div_ne_zero (mul_ne_zero (Complex.exp_ne_zero _) (Complex.exp_ne_zero _))
      (mul_ne_zero (by exact_mod_cast (Real.sqrt_pos.2 two_pos).ne') ?_)
    exact MockTheta.Z7.z7_sqrt_ne hx0
  have hxx : x ≤ x₂ := (min_le_left _ _).trans (min_le_left _ _)
  exact hI x hx hxx (by
    have := hj.symm
    simpa [hP, Complex.exp_ne_zero, I_ne_zero] using this)

/-- The conclusion of Theorem 317 (2) at `a` for the pair `(θ₋, θ₊)`: the exact jump at small
real `x > 0`, `I(a/b) ≠ 0` there, and the singularity in the closed sector. -/
def n77_q13_T317 (a θm θp : ℝ) : Prop :=
  n77_q13_Jump a θm θp ∧
    (∃ x₂ : ℝ, 0 < x₂ ∧ ∀ x : ℝ, 0 < x → x ≤ x₂ → n29_FI (π / 18) x ((a : ℂ) / z9_b x) ≠ 0) ∧
    n77_q13_NoCont a θm θp

lemma n77_q13_T317_of {P Q : List (ℤ × ℤ × ℤ)} {SP SQ : Set ℝ} {θ1 θ2 θ3 θ4 : ℝ}
    (hP : n77_q10_T308F P SP (fun a ↦ a) n77_m9_tgtJ θ1 θ2)
    (hQ : n77_q10_T308F Q SQ (fun a ↦ a + 1) n77_m9_tgtJI θ3 θ4) {a : ℝ} (haP : a ∈ SP)
    (haQ : a ∈ SQ) (ha0 : 0 < a) (ha1 : a < 1) {θm θc θp : ℝ} (hm : θm ∈ Icc θ1 θ2)
    (hp : θp ∈ Icc θ3 θ4) (h0 : -π < θm) (h1 : θm ≤ θc) (h2 : θc ≤ θp) (h3 : θp < 0)
    (h4 : θc - θm ≤ π / 2) (h5 : θp - θc ≤ π / 2) : n77_q13_T317 a θm θp := by
  have hJ := n77_q13_jump_of hP hQ haP haQ hm hp
  exact ⟨hJ, n77_m9_FI_ne ha0 ha1, n77_q13_sing_of ha0 ha1 hJ h0 h1 h2 h3 h4 h5⟩

lemma n77_q13_T317_hd {P Q : List (ℤ × ℤ × ℤ)} {SP SQ : Set ℝ} {u1 u2 u3 u4 m c p : ℤ}
    (hP : n77_q10_T308F P SP (fun a ↦ a) n77_m9_tgtJ (n77_q10_hd u1) (n77_q10_hd u2))
    (hQ : n77_q10_T308F Q SQ (fun a ↦ a + 1) n77_m9_tgtJI (n77_q10_hd u3) (n77_q10_hd u4))
    {a : ℝ} (haP : a ∈ SP) (haQ : a ∈ SQ) (ha0 : 0 < a) (ha1 : a < 1) (hm1 : u1 ≤ m)
    (hm2 : m ≤ u2) (hp1 : u3 ≤ p) (hp2 : p ≤ u4) (h0 : -360 < m) (h1 : m ≤ c) (h2 : c ≤ p)
    (h3 : p < 0) (h4 : c - m ≤ 180) (h5 : p - c ≤ 180) :
    n77_q13_T317 a (n77_q10_hd m) (n77_q10_hd p) := by
  have e0 := n77_q10_hd_lt h0
  rw [n77_q10_hd_neg, n77_q10_hd_360] at e0
  have e3 := n77_q10_hd_lt h3
  rw [n77_q10_hd_zero] at e3
  have e4 := n77_q10_hd_le h4
  have e5 := n77_q10_hd_le h5
  rw [n77_q10_hd_sub, n77_q10_hd_180] at e4 e5
  exact n77_q13_T317_of hP hQ haP haQ ha0 ha1 ⟨n77_q10_hd_le hm1, n77_q10_hd_le hm2⟩
    ⟨n77_q10_hd_le hp1, n77_q10_hd_le hp2⟩ e0 (n77_q10_hd_le h1) (n77_q10_hd_le h2) e3 e4 e5

/-- **v280 Theorem 317 (2)**: for every `a ∈ [0.05, 0.55]`, with `(θ₋, θ₊) = (−150°, −25°)` on
`[0.05, 0.12]`, `(−110°, −20°)` on `[0.12, 0.22]`, `(−70°, −15°)` on `[0.20, 0.40]` and
`(−45°, −13°)` on `[0.35, 0.55]`: for small real `x > 0` (`2πx < R cos(θ_± + 90°)`) and any
Borel continuations `B_±` of `Σ c_k(z)ξᵏ/k!` along `θ_±`,
`𝒮_{θ₋}[B₋](t) − 𝒮_{θ₊}[B₊](t) = iPe^{−πia}I(a/b)`; `I(a/b) ≠ 0` for small real `x > 0`; and
`B(z; ·)` has no continuation of exponential type to a neighbourhood of `θ₋ ≤ arg ξ ≤ θ₊`.
Scope: the jump is stated at small real `x > 0` (the text's `C_R(θ₋) ∩ C_R(θ₊)` statement off the
real axis, and the remark on small `t > 0`, are not formalised); the Borel sums are those of
Theorem 316 (2) (`n77_q10_thm316_two_J`, `n77_q13_thm316_two_JI`); the corrected last pair
`(−45°, −13°)` of the check instance is used; `I(a/b) ≠ 0` is v19 Theorem 7 (`n77_m9_FI_ne`);
"at least one singularity in the open sector" is stated as the non-existence of a continuation
to a neighbourhood of the closed sector.
[formalises: v280 Theorem 317 (2 for small real x)] -/
theorem n77_q13_thm317_two :
    (∀ a : ℝ, 1 / 20 ≤ a → a ≤ 3 / 25 → n77_q13_T317 a (n77_m9_deg (-150)) (n77_m9_deg (-25))) ∧
    (∀ a : ℝ, 3 / 25 ≤ a → a ≤ 11 / 50 →
      n77_q13_T317 a (n77_m9_deg (-110)) (n77_m9_deg (-20))) ∧
    (∀ a : ℝ, 1 / 5 ≤ a → a ≤ 2 / 5 → n77_q13_T317 a (n77_m9_deg (-70)) (n77_m9_deg (-15))) ∧
    (∀ a : ℝ, 7 / 20 ≤ a → a ≤ 11 / 20 →
      n77_q13_T317 a (n77_m9_deg (-45)) (n77_m9_deg (-13))) := by
  obtain ⟨hJ1, hJ2, hJ3, hJ4, -, -⟩ := n77_q10_thm316_two_J
  obtain ⟨hI1, hI2, hI3, hI4⟩ := n77_q13_thm316_two_JI
  simp only [← n77_q10_hd_deg] at hJ1 hJ2 hJ3 hJ4 hI1 hI2 hI3 hI4 ⊢
  refine ⟨fun a h1 h2 ↦ ?_, fun a h1 h2 ↦ ?_, fun a h1 h2 ↦ ?_, fun a h1 h2 ↦ ?_⟩
  · exact n77_q13_T317_hd (c := -175) hJ1 hI1 ⟨h1, h2⟩ ⟨by linarith, by linarith⟩
      (by linarith) (by linarith) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · exact n77_q13_T317_hd (c := 2 * -20) hJ2 hI2 ⟨by linarith, h2⟩ ⟨h1, by linarith⟩
      (by linarith) (by linarith) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · rcases le_total a (3 / 10) with ha | ha
    · exact n77_q13_T317_hd (c := 2 * -15) hJ3 hI2 ⟨h1, h2⟩ ⟨by linarith, ha⟩
        (by linarith) (by linarith) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    · exact n77_q13_T317_hd (c := 2 * -15) hJ3 hI3 ⟨h1, h2⟩ ⟨by linarith, by linarith⟩
        (by linarith) (by linarith) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · rcases le_total a (11 / 25) with ha | ha
    · exact n77_q13_T317_hd (c := 2 * -13) hJ4 hI3 ⟨h1, by linarith⟩ ⟨by linarith, ha⟩
        (by linarith) (by linarith) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    · exact n77_q13_T317_hd (c := 2 * -13) hJ4 hI4 ⟨h1, by linarith⟩ ⟨by linarith, h2⟩
        (by linarith) (by linarith) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

end MockTheta.N77
