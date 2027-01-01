module

public import MockTheta.N77Q13T316JI
public import MockTheta.N77Q10T316J
public import QSeries.Borel.Conj
import Mathlib.Tactic

/-!
# Schwarz reflection for v280 Theorem 316 (real coefficients at `z = ±1`)

* `n77_q14_G_conj`: `G_k(ū) = (−1)ᵏ·conj(G_k(u))` for `u ≠ 1` (strong induction: the Taylor
  coefficients of `h` satisfy `conj(h_i) = (−1)ⁱh_i`, and `θ = u·d/du` commutes with the
  reflection);
* `n77_q14_c_real`: `c_k(z) = G_k(2z)/(−2πi)ᵏ` is real for real `z ≠ ½` (in particular at
  `z = 1`, `a = 1`, and `z = −1`, `a = ½`);
* `n77_q14_T308R`, `n77_q14_refl`: a Theorem 308-type result on the directions `[θ₋, θ₊]` with real
  coefficients gives Borel summability on the reflected directions `[−θ₊, −θ₋]`, with Borel sum
  `conj F(a; conj t)`;
* `n77_q14_thm316_two` (tagged): v280 Theorem 316 (2) whole.
-/

@[expose] public section

open Complex Set Filter Topology Metric MeasureTheory QSeries.Analytic QSeries.Borel
open scoped Real Nat ComplexConjugate

noncomputable section

namespace MockTheta.N77

open MockTheta.N62

/-- The set `u ≠ 1`. -/
abbrev n77_q14_U : Set ℂ := {u : ℂ | u ≠ 1}

lemma n77_q14_conj_mem {u : ℂ} (hu : u ∈ n77_q14_U) : conj u ∈ n77_q14_U := by
  intro h; apply hu; simpa using congrArg conj h

/-- `θ` commutes with the reflection: if `f(ū) = σ·conj(f(u))` on `u ≠ 1` (`σ` real), then the
same holds for `θf = u·f'`. -/
lemma n77_q14_th_conj {f : ℂ → ℂ} {σ : ℂ} (hσ : conj σ = σ)
    (hf : DifferentiableOn ℂ f n77_q14_U) (hc : ∀ u ∈ n77_q14_U, f (conj u) = σ * conj (f u)) :
    ∀ u ∈ n77_q14_U, n62_t_th f (conj u) = σ * conj (n62_t_th f u) := by
  intro u hu
  have hU : IsOpen n77_q14_U := isOpen_ne
  have hu' := n77_q14_conj_mem hu
  have h1 : HasDerivAt f (deriv f (conj u)) (conj u) :=
    ((hf _ hu').differentiableAt (hU.mem_nhds hu')).hasDerivAt
  have h2 := h1.conj_conj
  rw [Complex.conj_conj] at h2
  have h3 : HasDerivAt (fun v ↦ σ * f v) (σ * deriv f u) u :=
    (((hf _ hu).differentiableAt (hU.mem_nhds hu)).hasDerivAt).const_mul σ
  have heq : (conj ∘ f ∘ conj) =ᶠ[𝓝 u] fun v ↦ σ * f v := by
    filter_upwards [hU.mem_nhds hu] with v hv
    simp only [Function.comp_apply, hc v hv, map_mul, Complex.conj_conj, hσ]
  have h4 := h2.congr_of_eventuallyEq heq.symm
  have h5 : conj (deriv f (conj u)) = σ * deriv f u := h4.unique h3
  have h6 : deriv f (conj u) = σ * conj (deriv f u) := by
    have := congrArg conj h5; rw [Complex.conj_conj, map_mul, hσ] at this; exact this
  unfold n62_t_th
  rw [h6, map_mul]; ring

lemma n77_q14_th_iter_conj {f : ℂ → ℂ} {σ : ℂ} (hσ : conj σ = σ)
    (hf : DifferentiableOn ℂ f n77_q14_U) (hc : ∀ u ∈ n77_q14_U, f (conj u) = σ * conj (f u))
    (j : ℕ) : ∀ u ∈ n77_q14_U, n62_t_th^[j] f (conj u) = σ * conj (n62_t_th^[j] f u) := by
  induction j with
  | zero => simpa using hc
  | succ j ih =>
    rw [Function.iterate_succ_apply']
    exact n77_q14_th_conj hσ (n62_t_th_iter_diff isOpen_ne hf j) ih

lemma n77_q14_h_conj (i : ℕ) : conj (n62_t_h i) = (-1) ^ i * n62_t_h i := by
  unfold n62_t_h
  simp only [map_div₀, map_add, map_mul, map_pow, map_ofNat, Complex.conj_ofReal, Complex.conj_I,
    map_natCast]
  rw [show (2 * (π : ℂ) * -I) = (-1) * (2 * π * I) by ring,
    show (4 * (π : ℂ) * -I) = (-1) * (4 * π * I) by ring, mul_pow (-1 : ℂ) (2 * π * I) i,
    mul_pow (-1 : ℂ) (4 * π * I) i, ← mul_add,
    mul_div_assoc]

lemma n77_q14_neg_one_pow_conj (k : ℕ) : conj ((-1 : ℂ) ^ k) = (-1) ^ k := by simp

/-- **`G_k(ū) = (−1)ᵏ conj(G_k(u))`** for `u ≠ 1`. -/
theorem n77_q14_G_conj (k : ℕ) : ∀ u ∈ n77_q14_U, n62_t_G k (conj u) =
    (-1) ^ k * conj (n62_t_G k u) := by
  induction k using Nat.strong_induction_on with
  | _ k ih =>
    intro u hu
    have hF : ∀ i < k, ∀ j : ℕ, ∀ v ∈ n77_q14_U,
        n62_t_th^[j] (fun v ↦ v * n62_t_G i v) (conj v) =
          (-1) ^ i * conj (n62_t_th^[j] (fun v ↦ v * n62_t_G i v) v) := by
      intro i hi j
      refine n77_q14_th_iter_conj (n77_q14_neg_one_pow_conj i)
        (differentiableOn_id.mul (n62_t_G_diff i)) (fun v hv ↦ ?_) j
      change conj v * n62_t_G i (conj v) = (-1) ^ i * conj (v * n62_t_G i v)
      rw [ih i hi v hv, map_mul]; ring
    rw [n62_t_G_eq, n62_t_G_eq]
    have hnum : ((if k = 0 then 1 else 0) + ∑ i ∈ Finset.range k,
        n62_t_h (k - i) * n62_t_th^[k - i] (fun v ↦ v * n62_t_G i v) (conj u)) =
        (-1) ^ k * conj ((if k = 0 then 1 else 0) + ∑ i ∈ Finset.range k,
          n62_t_h (k - i) * n62_t_th^[k - i] (fun v ↦ v * n62_t_G i v) u) := by
      rw [map_add, map_sum, mul_add, Finset.mul_sum]
      congr 1
      · split_ifs with h
        · subst h; simp
        · simp
      · refine Finset.sum_congr rfl fun i hi ↦ ?_
        have hik := Finset.mem_range.1 hi
        rw [hF i hik (k - i) u hu, map_mul, n77_q14_h_conj]
        have e : (-1 : ℂ) ^ k = (-1) ^ (k - i) * (-1) ^ i := by
          rw [← pow_add, Nat.sub_add_cancel hik.le]
        rw [e]
        have hsq : ((-1 : ℂ) ^ (k - i)) * (-1) ^ (k - i) = 1 := by
          rw [← mul_pow]; norm_num
        calc n62_t_h (k - i) * ((-1) ^ i *
              conj (n62_t_th^[k - i] (fun v ↦ v * n62_t_G i v) u))
            = ((-1) ^ (k - i) * (-1) ^ (k - i)) * n62_t_h (k - i) * ((-1) ^ i *
              conj (n62_t_th^[k - i] (fun v ↦ v * n62_t_G i v) u)) := by rw [hsq, one_mul]
          _ = _ := by ring
    rw [hnum, map_div₀, map_sub, map_one]
    ring

/-- **`c_k(z)` is real for real `z`**, `2z ≠ 1`. -/
theorem n77_q14_c_real {z : ℂ} (hz : conj z = z) (hz1 : 2 * z ≠ 1) (k : ℕ) :
    conj (n77_m9_c k z) = n77_m9_c k z := by
  have hu : (2 * z) ∈ n77_q14_U := hz1
  have h := n77_q14_G_conj k (2 * z) hu
  rw [map_mul, map_ofNat, hz] at h
  have hG : conj (n62_t_G k (2 * z)) = (-1) ^ k * n62_t_G k (2 * z) := by
    have := congrArg (fun w ↦ (-1 : ℂ) ^ k * w) h
    rw [← mul_assoc, ← mul_pow] at this; norm_num at this
    exact this.symm
  unfold n77_m9_c n62_t_c
  rw [map_div₀, hG, map_pow, map_mul, map_mul, map_neg, map_ofNat, Complex.conj_ofReal,
    Complex.conj_I]
  have hpi : (π : ℂ) ≠ 0 := by exact_mod_cast Real.pi_pos.ne'
  rw [show -2 * (π : ℂ) * -I = (-1) * (-2 * π * I) by ring, mul_pow]
  have h1 : ((-1 : ℂ) ^ k) ≠ 0 := pow_ne_zero _ (by norm_num)
  rw [mul_div_mul_left _ _ h1]

lemma n77_q14_c_real_one (k : ℕ) :
    conj (n77_m9_c k (cexp (2 * π * I * ((1 : ℝ) : ℂ)))) =
      n77_m9_c k (cexp (2 * π * I * ((1 : ℝ) : ℂ))) := by
  have e : cexp (2 * π * I * ((1 : ℝ) : ℂ)) = 1 := by
    rw [ofReal_one, mul_one, Complex.exp_two_pi_mul_I]
  rw [e]; exact n77_q14_c_real (by simp) (by norm_num) k

lemma n77_q14_c_real_half (k : ℕ) :
    conj (n77_m9_c k (cexp (2 * π * I * ((1 / 2 : ℝ) : ℂ)))) =
      n77_m9_c k (cexp (2 * π * I * ((1 / 2 : ℝ) : ℂ))) := by
  have e : cexp (2 * π * I * ((1 / 2 : ℝ) : ℂ)) = -1 := by
    rw [show 2 * π * I * ((1 / 2 : ℝ) : ℂ) = π * I by push_cast; ring, Complex.exp_pi_mul_I]
  rw [e]; exact n77_q14_c_real (by simp) (by norm_num) k

/-! ### Reflected Borel summability -/

/-- Theorem 308 (1) on the directions `[θ₋, θ₊]` for the reflected function
`t ↦ conj F(a; conj t)`, `F(a; t) = n77_q10_Fp P (c a) (it/2π)`. -/
def n77_q14_T308R (P : List (ℤ × ℤ × ℤ)) (S : Set ℝ) (c : ℝ → ℝ) (θm θp : ℝ) : Prop :=
  ∃ A σ R : ℝ, 0 < A ∧ 0 < σ ∧ 0 < R ∧ ∀ a ∈ S, ∃ B : ℂ → ℂ,
    DifferentiableOn ℂ B {ξ : ℂ | ∃ θ ∈ Icc θm θp, cexp (-(θ * I)) * ξ ∈ borelStrip σ⁻¹} ∧
    (∀ ξ ∈ ball (0 : ℂ) σ⁻¹, HasSum (fun k ↦ n77_m9_c k (cexp (2 * π * I * a)) * ξ ^ k /
      (k ! : ℂ)) (B ξ)) ∧
    (∀ σ' > σ, ∀ θ ∈ Icc θm θp, ∀ ξ : ℂ, cexp (-(θ * I)) * ξ ∈ borelStrip σ'⁻¹ →
      ‖B ξ‖ ≤ sokalConst A σ σ' R * Real.exp (‖ξ‖ / R)) ∧
    (∀ θ ∈ Icc θm θp, ∀ t : ℂ, cexp (-(θ * I)) * t ∈ borelDisc R →
      conj (n77_q10_Fp P (c a) (I * conj t / (2 * π))) = borelSum θ B t)

lemma n77_q14_rot_strip {θ ρ : ℝ} {ξ : ℂ} :
    cexp (-(θ * I)) * ξ ∈ borelStrip ρ ↔ cexp (-(((-θ : ℝ) : ℂ) * I)) * conj ξ ∈ borelStrip ρ :=
  conj_mem_rot_borelStrip.symm

/-- **Schwarz reflection** of a Theorem 308-type result with real coefficients. -/
theorem n77_q14_refl {P : List (ℤ × ℤ × ℤ)} {S : Set ℝ} {c : ℝ → ℝ} {tgt : ℝ → ℝ → ℂ}
    {θm θp : ℝ} (h : n77_q10_T308F P S c tgt θm θp)
    (hr : ∀ a ∈ S, ∀ k, conj (n77_m9_c k (cexp (2 * π * I * a))) =
      n77_m9_c k (cexp (2 * π * I * a))) :
    n77_q14_T308R P S c (-θp) (-θm) := by
  obtain ⟨A, σ, R, hA, hσ, hR, hF⟩ := h
  refine ⟨A, σ, R, hA, hσ, hR, fun a ha ↦ ?_⟩
  obtain ⟨B, hBd, hBs, hBb, hBe, -⟩ := hF a ha
  have hU : IsOpen {ξ : ℂ | ∃ θ ∈ Icc θm θp, cexp (-(θ * I)) * ξ ∈ borelStrip σ⁻¹} := by
    have : {ξ : ℂ | ∃ θ ∈ Icc θm θp, cexp (-(θ * I)) * ξ ∈ borelStrip σ⁻¹} =
        ⋃ θ ∈ Icc θm θp, {ξ : ℂ | cexp (-(θ * I)) * ξ ∈ borelStrip σ⁻¹} := by
      ext ξ; simp
    rw [this]; exact isOpen_biUnion fun θ _ ↦ isOpen_rot_borelStrip θ _
  refine ⟨borelConj B, (differentiableOn_borelConj hU hBd).mono ?_, hasSum_conj_borel (hr a ha) hBs,
    ?_, ?_⟩
  · rintro ξ ⟨θ, hθ, hξ⟩
    refine ⟨-θ, ⟨by linarith [hθ.2], by linarith [hθ.1]⟩, ?_⟩
    rw [n77_q14_rot_strip, neg_neg, Complex.conj_conj]; exact hξ
  · intro σ' hσ' θ hθ ξ hξ
    have h1 := hBb σ' hσ' (-θ) ⟨by linarith [hθ.2], by linarith [hθ.1]⟩ (conj ξ)
      (by rw [n77_q14_rot_strip, neg_neg, Complex.conj_conj]; exact hξ)
    rw [Complex.norm_conj] at h1
    unfold borelConj; rwa [Complex.norm_conj]
  · intro θ hθ t ht
    have hθ' : -θ ∈ Icc θm θp := ⟨by linarith [hθ.2], by linarith [hθ.1]⟩
    have hd : cexp (-(((-θ : ℝ) : ℂ) * I)) * conj t ∈ borelDisc R := by
      have := (conj_mem_rot_borelDisc (θ := θ) (R := R) (z := t)).2 ht
      exact this
    have e := hBe (-θ) hθ' (conj t) hd
    rw [show θ = -(-θ) by ring, borelSum_conj, ← e]

/-- Restriction of a Theorem 308-type result to a smaller parameter set. -/
lemma n77_q14_T308F_mono {P : List (ℤ × ℤ × ℤ)} {S S' : Set ℝ} {c : ℝ → ℝ} {tgt : ℝ → ℝ → ℂ}
    {θm θp : ℝ} (h : n77_q10_T308F P S c tgt θm θp) (hS : S' ⊆ S) :
    n77_q10_T308F P S' c tgt θm θp := by
  obtain ⟨A, σ, R, hA, hσ, hR, hF⟩ := h
  exact ⟨A, σ, R, hA, hσ, hR, fun a ha ↦ hF a (hS ha)⟩

/-- At `a = 1`: Borel summability of `𝓕(1; t)` on `[18°, 84°]` (reflection of patch `J-6`). -/
theorem n77_q14_J6_refl : n77_q14_T308R n77_q10_bJ6 {a : ℝ | a = 1} (fun a ↦ a)
    (n77_m9_deg 18) (n77_m9_deg 84) := by
  have h := n77_q14_refl (n77_q14_T308F_mono n77_q10_T308FJ6 (S' := {a : ℝ | a = 1})
    (fun a (ha : a = 1) ↦ ⟨by rw [ha]; norm_num, by rw [ha]⟩)) (fun a (ha : a = 1) k ↦ by
      subst ha; exact n77_q14_c_real_one k)
  have e1 : -n77_m9_deg (-18) = n77_m9_deg 18 := by unfold n77_m9_deg; push_cast; ring
  have e2 : -n77_m9_deg (-84) = n77_m9_deg 84 := by unfold n77_m9_deg; push_cast; ring
  rwa [e1, e2] at h

/-- **v280 Theorem 316 (2)**: on the ten general-`a` patches `J-1`–`J-6` (`F(a; ·)` the
continuation of `iPe^{−πia}J(a/b)`) and `JI-1`–`JI-4` (`F(a; ·)` the continuation of
`iPe^{−πia}(J − I)(a/b)`) the Borel transform `B(z; ξ)` (`z = e^{2πia}`) continues to the strips
of width `1/σ` around the directions of the patch with the Nevanlinna–Sokal exponential bound
and `F(a; t) = 𝒮_{θ₀}[B](t)` on `C_R(θ₀)`; at `a = 1` the coefficients `c_k(1)` are real and
`𝓕(1; t)` is Borel summable on `[18°, 84°]` with `𝒮_{θ₀}[B](t) = conj F(1; t̄)`.
Scope: the patches as in `n77_q10_thm316_two_J`, `n77_q13_thm316_two_JI` (`JI-1` on the closed
range `a ∈ [0, 0.15]`); the reflected statement is `n77_q14_T308R` with one `B` per patch.
[formalises: v280 Theorem 316 (2)] -/
theorem n77_q14_thm316_two :
    (n77_q10_T308F n77_q10_bJ1 {a : ℝ | 1 / 20 ≤ a ∧ a ≤ 3 / 25} (fun a ↦ a) n77_m9_tgtJ
      (n77_m9_deg (-169)) (n77_m9_deg (-138)) ∧
    n77_q10_T308F n77_q10_bJ2 {a : ℝ | 1 / 10 ≤ a ∧ a ≤ 11 / 50} (fun a ↦ a) n77_m9_tgtJ
      (n77_m9_deg (-167)) (n77_m9_deg (-102)) ∧
    n77_q10_T308F n77_q10_bJ3 {a : ℝ | 1 / 5 ≤ a ∧ a ≤ 2 / 5} (fun a ↦ a) n77_m9_tgtJ
      (n77_m9_deg (-164)) (n77_m9_deg (-66)) ∧
    n77_q10_T308F n77_q10_bJ4 {a : ℝ | 7 / 20 ≤ a ∧ a ≤ 17 / 25} (fun a ↦ a) n77_m9_tgtJ
      (n77_m9_deg (-156)) (n77_m9_deg (-42)) ∧
    n77_q10_T308F n77_q10_bJ5 {a : ℝ | 16 / 25 ≤ a ∧ a ≤ 22 / 25} (fun a ↦ a) n77_m9_tgtJ
      (n77_m9_deg (-128)) (n77_m9_deg (-26)) ∧
    n77_q10_T308F n77_q10_bJ6 {a : ℝ | 17 / 20 ≤ a ∧ a ≤ 1} (fun a ↦ a) n77_m9_tgtJ
      (n77_m9_deg (-84)) (n77_m9_deg (-18))) ∧
    (n77_q10_T308F (n77_q13_P (-60) 328) {a : ℝ | 0 ≤ a ∧ a ≤ 3 / 20} (fun a ↦ a + 1)
      n77_m9_tgtJI (n77_m9_deg (-30)) (n77_m9_deg (-16)) ∧
    n77_q10_T308F (n77_q13_P (-46) 332) {a : ℝ | 3 / 25 ≤ a ∧ a ≤ 3 / 10} (fun a ↦ a + 1)
      n77_m9_tgtJI (n77_m9_deg (-23)) (n77_m9_deg (-14)) ∧
    n77_q10_T308F (n77_q13_P (-36) 334) {a : ℝ | 7 / 25 ≤ a ∧ a ≤ 11 / 25} (fun a ↦ a + 1)
      n77_m9_tgtJI (n77_m9_deg (-18)) (n77_m9_deg (-13)) ∧
    n77_q10_T308F (n77_q13_P (-26) 337) {a : ℝ | 21 / 50 ≤ a ∧ a ≤ 11 / 20} (fun a ↦ a + 1)
      n77_m9_tgtJI (n77_m9_deg (-13)) (n77_q10_hd (-23))) ∧
    (∀ k, conj (n77_m9_c k 1) = n77_m9_c k 1) ∧
    n77_q14_T308R n77_q10_bJ6 {a : ℝ | a = 1} (fun a ↦ a) (n77_m9_deg 18) (n77_m9_deg 84) :=
  ⟨n77_q10_thm316_two_J, n77_q13_thm316_two_JI,
    fun k ↦ n77_q14_c_real (by simp) (by norm_num) k, n77_q14_J6_refl⟩

end MockTheta.N77
