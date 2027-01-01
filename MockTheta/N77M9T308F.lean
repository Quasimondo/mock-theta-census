module

public import MockTheta.N77M9T307F
public import MockTheta.N77M9T308
import Mathlib.Tactic

/-!
# v276 Theorem 308 for the function `F(a; t)` itself (Borel summability on the patches)

From Theorem 307 (3) for `F` (`MockTheta.N77M9T307F`): for `θ₀` in the direction interval
`[ε₋, ε₊ − 180°]` of a patch, the discs `C_R(θ₀)`, `R ≤ 2πx₁`, lie in the open sector of the
patch, so the Nevanlinna–Sokal theorem applies to `f(t) = F(a; it/2π)`
(`QSeries.Borel.nevanlinna_sokal_sector`).

* `n77_m9_T308F_of`: Theorem 308 (1), (2) on a patch;
* `n77_m9_borelSum_unique`: the Borel sum along `θ` is the same for every holomorphic
  continuation of `Σ c_k ξᵏ/k!` to a strip around the ray `θ`;
* the patches A–D and C5-5 with the direction intervals of the text, and the jump of (3).
-/

@[expose] public section

open Complex Set Filter Topology Metric MeasureTheory QSeries.Analytic QSeries.Borel
open scoped Real Nat

noncomputable section

namespace MockTheta.N77

open MockTheta.Z9 MockTheta.N29 MockTheta.N33 MockTheta.N62

/-- `C_R(θ)` lies in the sector `(e₁, e₂)` when `e₁ ≤ θ`, `θ + 180° ≤ e₂` and `R ≤ 2πx₁`, after
`x = it/2π`. -/
lemma n77_m9_disc_sec {R x1 θ : ℝ} {e1 e2 : ℤ} (h1 : -180 ≤ e1) (h2 : e2 ≤ 180) (hR : 0 < R)
    (hRx : R ≤ 2 * π * x1) (hθ1 : n77_m9_deg e1 ≤ θ) (hθ2 : θ + π ≤ n77_m9_deg e2) {t : ℂ}
    (ht : cexp (-(θ * I)) * t ∈ borelDisc R) : I * t / (2 * π) ∈ n77_m9_sec x1 e1 e2 := by
  have hpi := Real.pi_pos
  have l1 := n77_m9_deg_le h1; have l2 := n77_m9_deg_le h2
  rw [n77_m9_deg_neg, n77_m9_deg_180] at l1; rw [n77_m9_deg_180] at l2
  set u := cexp (-(θ * I)) * t with hu
  have hun : ‖u‖ < R := n77_m9_norm_lt_of_disc hR ht
  have hu0 : u ≠ 0 := by
    rintro h; rw [mem_borelDisc_iff, h, inv_zero, zero_re] at ht
    have : 0 < 1 / R := by positivity
    linarith
  have hure : 0 < u.re := by
    have h := ht; rw [mem_borelDisc_iff, Complex.inv_re] at h
    have hn : 0 < normSq u := Complex.normSq_pos.2 hu0
    have : 0 < u.re / normSq u := lt_trans (by positivity) h
    exact (div_pos_iff_of_pos_right hn).1 this
  have harg := abs_lt.1 (abs_arg_lt_pi_div_two_iff.2 (Or.inl hure))
  have ht' : t = cexp (θ * I) * u := by
    rw [hu, ← mul_assoc, ← Complex.exp_add, add_neg_cancel, Complex.exp_zero, one_mul]
  have hn0 := norm_pos_iff.2 hu0
  set ph := θ + π / 2 + arg u
  have hx : I * t / (2 * π) = ((‖u‖ / (2 * π) : ℝ) : ℂ) * cexp ((ph : ℂ) * I) := by
    have hu' := norm_mul_exp_arg_mul_I u
    rw [ht']
    calc I * (cexp (θ * I) * u) / (2 * π) =
        I * (cexp (θ * I) * (‖u‖ * cexp (arg u * I))) / (2 * π) := by rw [hu']
      _ = _ := by
        simp only [ph]
        push_cast
        rw [add_mul, add_mul, Complex.exp_add, Complex.exp_add,
          show (π : ℂ) / 2 * I = π / 2 * I from rfl, Complex.exp_pi_div_two_mul_I]
        field_simp
  have hph1 : -π < ph := by simp only [ph]; linarith
  have hph2 : ph < π := by simp only [ph]; linarith
  have harg' : arg (I * t / (2 * π)) = ph := by
    rw [hx, arg_real_mul _ (by positivity), Complex.exp_mul_I,
      arg_cos_add_sin_mul_I ⟨hph1, hph2.le⟩]
  have hnorm : ‖I * t / (2 * π)‖ = ‖u‖ / (2 * π) := by
    rw [hx, norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one, Complex.norm_real,
      Real.norm_of_nonneg (by positivity)]
  refine ⟨mem_slitPlane_iff_arg.2 ⟨by rw [harg']; exact hph2.ne, ?_⟩, ?_, ?_, ?_⟩
  · rw [← norm_pos_iff, hnorm]; positivity
  · rw [hnorm, div_lt_iff₀ (by positivity)]; linarith
  · rw [harg']; simp only [ph]; linarith
  · rw [harg']; simp only [ph]; linarith

lemma n77_m9_t_it (t : ℂ) : n62_s_t (I * t / (2 * π)) = t := by
  have hpi : (π : ℂ) ≠ 0 := by exact_mod_cast Real.pi_pos.ne'
  rw [n62_s_t]; field_simp; rw [I_sq]; ring

lemma n77_m9_it_t (x : ℂ) : I * n62_s_t x / (2 * π) = x := by
  have hpi : (π : ℂ) ≠ 0 := by exact_mod_cast Real.pi_pos.ne'
  rw [n62_s_t]; field_simp; rw [I_sq]; ring

/-- Theorem 308 (1), (2) for `F(a; t) = n77_m9_Fp P (c a) (it/2π)` on the directions
`θ ∈ [θ₋, θ₊]`, with real-axis values `tgt a x`. -/
def n77_m9_T308F (P : List (ℤ × ℤ × ℤ)) (S : Set ℝ) (c : ℝ → ℝ) (tgt : ℝ → ℝ → ℂ)
    (θm θp : ℝ) : Prop :=
  ∃ A σ R : ℝ, 0 < A ∧ 0 < σ ∧ 0 < R ∧ ∀ a ∈ S, ∃ B : ℂ → ℂ,
    DifferentiableOn ℂ B {ξ : ℂ | ∃ θ ∈ Icc θm θp, cexp (-(θ * I)) * ξ ∈ borelStrip σ⁻¹} ∧
    (∀ ξ ∈ ball (0 : ℂ) σ⁻¹, HasSum (fun k ↦ n77_m9_c k (cexp (2 * π * I * a)) * ξ ^ k /
      (k ! : ℂ)) (B ξ)) ∧
    (∀ σ' > σ, ∀ θ ∈ Icc θm θp, ∀ ξ : ℂ, cexp (-(θ * I)) * ξ ∈ borelStrip σ'⁻¹ →
      ‖B ξ‖ ≤ sokalConst A σ σ' R * Real.exp (‖ξ‖ / R)) ∧
    (∀ θ ∈ Icc θm θp, ∀ t : ℂ, cexp (-(θ * I)) * t ∈ borelDisc R →
      n77_m9_Fp P (c a) (I * t / (2 * π)) = borelSum θ B t) ∧
    (∀ θ ∈ Icc θm θp, ∀ x : ℝ, 0 < x → 2 * π * x < R * Real.cos (θ + π / 2) →
      tgt a x = borelSum θ B (n62_s_t x))

/-- **Theorem 308 (1), (2) on a patch**, from Theorem 307 (3) for `F`. -/
theorem n77_m9_T308F_of {P : List (ℤ × ℤ × ℤ)} {S : Set ℝ} {c : ℝ → ℝ} {tgt : ℝ → ℝ → ℂ}
    {e1 e2 : ℤ} (h1 : -180 ≤ e1) (h2 : e2 ≤ 180) (h : n77_m9_T307F P S c tgt e1 e2) {θm θp : ℝ}
    (hθ : θm ≤ θp) (hθ1 : n77_m9_deg e1 ≤ θm) (hθ2 : θp + π ≤ n77_m9_deg e2) :
    n77_m9_T308F P S c tgt θm θp := by
  have hpi := Real.pi_pos
  obtain ⟨x1, A, Bc, t₀, hx1, hA, hB, ht₀, ht₀x, hF⟩ := h
  refine ⟨A, Bc, t₀, hA, hB, ht₀, fun a ha ↦ ?_⟩
  obtain ⟨hholo, hreal, -, hgev⟩ := hF a ha
  have hsec : ∀ θ ∈ Icc θm θp, ∀ t : ℂ, cexp (-(θ * I)) * t ∈ borelDisc t₀ →
      I * t / (2 * π) ∈ n77_m9_sec x1 e1 e2 := fun θ hθ' t ht ↦
    n77_m9_disc_sec h1 h2 ht₀ ht₀x (hθ1.trans hθ'.1) (by linarith [hθ'.2]) ht
  have hdiffL : Differentiable ℂ (fun t : ℂ ↦ I * t / (2 * π)) := by fun_prop
  obtain ⟨B, hBd, hBs, hBb, hBe⟩ := nevanlinna_sokal_sector (f := fun t ↦
      n77_m9_Fp P (c a) (I * t / (2 * π))) (c := fun k ↦ n77_m9_c k (cexp (2 * π * I * a)))
    (A := A) (σ := Bc) (R := t₀) (Θ := Icc θm θp) (θ₀ := θm) ⟨le_rfl, hθ⟩ hB ht₀
    (fun θ hθ' ↦ hholo.comp hdiffL.differentiableOn fun t ht ↦ hsec θ hθ' t ht)
    (fun θ hθ' N t ht ↦ by
      have hm := hsec θ hθ' t ht
      have hn := n77_m9_norm_lt_of_disc ht₀ ht
      rw [n77_m9_norm_rot] at hn
      have := hgev (I * t / (2 * π)) (slitPlane_ne_zero hm.1) hm.2.2.1.le hm.2.2.2.le
        (by rw [n77_m9_t_it]; exact hn.le) N
      rw [n77_m9_t_it] at this
      refine this.trans (le_of_eq ?_)
      rw [mul_pow]; ring)
  refine ⟨B, hBd, hBs, hBb, hBe, fun θ hθ' x hx hxR ↦ ?_⟩
  have hd := n77_m9_real_disc ht₀ hx hxR
  have := hBe θ hθ' _ hd
  rw [n77_m9_it_t] at this
  rw [← this, hreal x hx]
  have hc : Real.cos (θ + π / 2) ≤ 1 := Real.cos_le_one _
  have : 2 * π * x < 2 * π * x1 := by nlinarith
  nlinarith

/-- **Uniqueness of the Borel sum**: two functions holomorphic on the strip of width `ρ` around
the ray `θ` and equal near `0` have the same Borel sums in direction `θ`. -/
lemma n77_m9_borelSum_unique {θ ρ : ℝ} (hρ : 0 < ρ) {B B' : ℂ → ℂ}
    (hB : DifferentiableOn ℂ B {ξ : ℂ | cexp (-(θ * I)) * ξ ∈ borelStrip ρ})
    (hB' : DifferentiableOn ℂ B' {ξ : ℂ | cexp (-(θ * I)) * ξ ∈ borelStrip ρ})
    (h0 : ∀ ξ ∈ ball (0 : ℂ) ρ, B ξ = B' ξ) (t : ℂ) : borelSum θ B t = borelSum θ B' t := by
  set U := {ξ : ℂ | cexp (-(θ * I)) * ξ ∈ borelStrip ρ}
  have hU : IsOpen U := isOpen_rot_borelStrip θ ρ
  have h0U : (0 : ℂ) ∈ U := by
    show cexp (-(θ * I)) * 0 ∈ borelStrip ρ
    rw [mul_zero]; exact ball_subset_borelStrip ρ (mem_ball_self hρ)
  have heq : EqOn B B' U := (hB.analyticOnNhd hU).eqOn_of_preconnected_of_eventuallyEq
    (hB'.analyticOnNhd hU) (convex_rot_borelStrip θ ρ).isPreconnected h0U
    (Filter.eventually_of_mem (ball_mem_nhds 0 hρ) h0)
  unfold borelSum laplaceRay
  congr 1
  refine setIntegral_congr_fun measurableSet_Ioi fun r hr ↦ ?_
  have hm : cexp (θ * I) * r ∈ U := by
    show cexp (-(θ * I)) * (cexp (θ * I) * r) ∈ borelStrip ρ
    rw [← mul_assoc, ← Complex.exp_add, neg_add_cancel, Complex.exp_zero, one_mul]
    exact ⟨r, le_of_lt hr, by simpa using hρ⟩
  rw [heq hm]

/-! ### The patches -/

/-- Patch A: `θ₀ ∈ [−36°, −35°]`. -/
theorem n77_m9_thm308F_A : n77_m9_T308F n77_m9_blocksA {a | 0 < a ∧ a ≤ 11 / 100}
    (fun a ↦ a + 1) n77_m9_tgtJI (n77_m9_deg (-36)) (n77_m9_deg (-35)) := by
  refine n77_m9_T308F_of (by norm_num) (by norm_num) n77_m9_thm307F_A
    (n77_m9_deg_le (by norm_num)) le_rfl ?_
  rw [← n77_m9_deg_180, ← n77_m9_deg_add]; exact n77_m9_deg_le (by norm_num)

/-- Patch B: `θ₀ ∈ [−112°, −110°]`. -/
theorem n77_m9_thm308F_B : n77_m9_T308F n77_m9_blocksB {a | 10 / 100 ≤ a ∧ a ≤ 16 / 100}
    (fun a ↦ a) n77_m9_tgtJ (n77_m9_deg (-112)) (n77_m9_deg (-110)) := by
  refine n77_m9_T308F_of (by norm_num) (by norm_num) n77_m9_thm307F_B
    (n77_m9_deg_le (by norm_num)) le_rfl ?_
  rw [← n77_m9_deg_180, ← n77_m9_deg_add]; exact n77_m9_deg_le (by norm_num)

/-- Patch C: `θ₀ ∈ [−112°, −88°]` (contains `θ₀ = −90°`). -/
theorem n77_m9_thm308F_C : n77_m9_T308F n77_m9_blocksC {a | 15 / 100 ≤ a ∧ a ≤ 88 / 100}
    (fun a ↦ a) n77_m9_tgtJ (n77_m9_deg (-112)) (n77_m9_deg (-88)) := by
  refine n77_m9_T308F_of (by norm_num) (by norm_num) n77_m9_thm307F_C
    (n77_m9_deg_le (by norm_num)) le_rfl ?_
  rw [← n77_m9_deg_180, ← n77_m9_deg_add]; exact n77_m9_deg_le (by norm_num)

/-- Patch D: `θ₀ ∈ [−72°, −42°]` (includes `a = 1`). -/
theorem n77_m9_thm308F_D : n77_m9_T308F n77_m9_blocksD {a | 85 / 100 ≤ a ∧ a ≤ 1}
    (fun a ↦ a) n77_m9_tgtJ (n77_m9_deg (-72)) (n77_m9_deg (-42)) := by
  refine n77_m9_T308F_of (by norm_num) (by norm_num) n77_m9_thm307F_D
    (n77_m9_deg_le (by norm_num)) le_rfl ?_
  rw [← n77_m9_deg_180, ← n77_m9_deg_add]; exact n77_m9_deg_le (by norm_num)

/-- The extended Patch C at `a = ½`: `θ₀ ∈ [−112°, −41°]`. -/
theorem n77_m9_thm308F_E : n77_m9_T308F (n77_m9_blocksC ++ n77_m9_blocksE)
    {a | 1 / 2 ≤ a ∧ a ≤ 1 / 2} (fun a ↦ a) n77_m9_tgtJ (n77_m9_deg (-112)) (n77_m9_deg (-41)) := by
  refine n77_m9_T308F_of (by norm_num) (by norm_num) n77_m9_thm307F_E
    (n77_m9_deg_le (by norm_num)) le_rfl ?_
  rw [← n77_m9_deg_180, ← n77_m9_deg_add]; exact n77_m9_deg_le (by norm_num)

/-- **The jump of Theorem 308 (3)**: for `a ∈ [0.10, 0.11]` and small real `x > 0`, the Borel
sums along `−111°` and `−35.5°` of any holomorphic continuations of `Σ c_k ξᵏ/k!` to strips
around these rays differ by `iPe^{−πia}I(a/b)`. -/
theorem n77_m9_thm308F_jump : ∃ R : ℝ, 0 < R ∧ ∀ a : ℝ, 10 / 100 ≤ a → a ≤ 11 / 100 →
    ∀ x : ℝ, 0 < x → 2 * π * x < R * Real.cos (n77_m9_deg (-71) / 2 + π / 2) →
    2 * π * x < R * Real.cos (n77_m9_deg (-111) + π / 2) →
    ∀ ρ : ℝ, 0 < ρ → ∀ BA BB : ℂ → ℂ,
    DifferentiableOn ℂ BA {ξ : ℂ | cexp (-((n77_m9_deg (-71) / 2 : ℝ) * I)) * ξ ∈ borelStrip ρ} →
    DifferentiableOn ℂ BB {ξ : ℂ | cexp (-((n77_m9_deg (-111) : ℝ) * I)) * ξ ∈ borelStrip ρ} →
    (∀ ξ ∈ ball (0 : ℂ) ρ, HasSum (fun k ↦ n77_m9_c k (cexp (2 * π * I * a)) * ξ ^ k /
      (k ! : ℂ)) (BA ξ)) →
    (∀ ξ ∈ ball (0 : ℂ) ρ, HasSum (fun k ↦ n77_m9_c k (cexp (2 * π * I * a)) * ξ ^ k /
      (k ! : ℂ)) (BB ξ)) →
    borelSum (n77_m9_deg (-111)) BB (n62_s_t x) - borelSum (n77_m9_deg (-71) / 2) BA (n62_s_t x) =
      I * n33_P x * cexp (-(π * I * a)) * n29_FI (π / 18) x ((a : ℂ) / z9_b x) := by
  obtain ⟨A1, σ1, R1, -, hσ1, hR1, hA⟩ := n77_m9_thm308F_A
  obtain ⟨A2, σ2, R2, -, hσ2, hR2, hB⟩ := n77_m9_thm308F_B
  refine ⟨min R1 R2, lt_min hR1 hR2, fun a ha1 ha2 x hx hxA hxB ρ hρ BA BB hBA hBB hsA hsB ↦ ?_⟩
  have hc1 : 0 ≤ Real.cos (n77_m9_deg (-71) / 2 + π / 2) := by
    apply Real.cos_nonneg_of_mem_Icc
    unfold n77_m9_deg; have := Real.pi_pos; push_cast; constructor <;> linarith
  have hc2 : 0 ≤ Real.cos (n77_m9_deg (-111) + π / 2) := by
    apply Real.cos_nonneg_of_mem_Icc
    unfold n77_m9_deg; have := Real.pi_pos; push_cast; constructor <;> linarith
  obtain ⟨BA0, hBA0d, hBA0s, -, -, hBA0r⟩ := hA a ⟨by linarith, ha2⟩
  obtain ⟨BB0, hBB0d, hBB0s, -, -, hBB0r⟩ := hB a ⟨ha1, by linarith⟩
  have hθA : n77_m9_deg (-71) / 2 ∈ Icc (n77_m9_deg (-36)) (n77_m9_deg (-35)) := by
    unfold n77_m9_deg; have := Real.pi_pos; push_cast; constructor <;> linarith
  have hθB : n77_m9_deg (-111) ∈ Icc (n77_m9_deg (-112)) (n77_m9_deg (-110)) :=
    ⟨n77_m9_deg_le (by norm_num), n77_m9_deg_le (by norm_num)⟩
  have eA := hBA0r _ hθA x hx (hxA.trans_le (mul_le_mul_of_nonneg_right (min_le_left _ _) hc1))
  have eB := hBB0r _ hθB x hx (hxB.trans_le (mul_le_mul_of_nonneg_right (min_le_right _ _) hc2))
  set ρA := min ρ σ1⁻¹
  set ρB := min ρ σ2⁻¹
  have uA : borelSum (n77_m9_deg (-71) / 2) BA (n62_s_t x) =
      borelSum (n77_m9_deg (-71) / 2) BA0 (n62_s_t x) := by
    refine n77_m9_borelSum_unique (ρ := ρA) (lt_min hρ (inv_pos.2 hσ1))
      (hBA.mono fun ξ hξ ↦ ?_) (hBA0d.mono fun ξ hξ ↦ ⟨_, hθA, ?_⟩) (fun ξ hξ ↦ ?_) _
    · obtain ⟨r, hr, h⟩ := hξ; exact ⟨r, hr, h.trans_le (min_le_left _ _)⟩
    · obtain ⟨r, hr, h⟩ := hξ; exact ⟨r, hr, h.trans_le (min_le_right _ _)⟩
    · have h1 := mem_ball.2 ((mem_ball.1 hξ).trans_le (min_le_left _ _))
      have h2 := mem_ball.2 ((mem_ball.1 hξ).trans_le (min_le_right _ _))
      exact (hsA ξ h1).unique (hBA0s ξ h2)
  have uB : borelSum (n77_m9_deg (-111)) BB (n62_s_t x) =
      borelSum (n77_m9_deg (-111)) BB0 (n62_s_t x) := by
    refine n77_m9_borelSum_unique (ρ := ρB) (lt_min hρ (inv_pos.2 hσ2))
      (hBB.mono fun ξ hξ ↦ ?_) (hBB0d.mono fun ξ hξ ↦ ⟨_, hθB, ?_⟩) (fun ξ hξ ↦ ?_) _
    · obtain ⟨r, hr, h⟩ := hξ; exact ⟨r, hr, h.trans_le (min_le_left _ _)⟩
    · obtain ⟨r, hr, h⟩ := hξ; exact ⟨r, hr, h.trans_le (min_le_right _ _)⟩
    · have h1 := mem_ball.2 ((mem_ball.1 hξ).trans_le (min_le_left _ _))
      have h2 := mem_ball.2 ((mem_ball.1 hξ).trans_le (min_le_right _ _))
      exact (hsB ξ h1).unique (hBB0s ξ h2)
  rw [uA, uB, ← eA, ← eB, n77_m9_tgtJ, n77_m9_tgtJI]
  ring

end MockTheta.N77
