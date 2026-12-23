module

public import MockTheta.G3BoundaryLimit
public import MockTheta.G3Boundary
public import MockTheta.G3Radial
import Mathlib.Tactic

/-!
# v242 Theorem 260 and Corollary 104: the boundary radial limits of `g₃`

At `α = {k′(a/b + Ah/k)} ∈ {1/6, 5/6}`: `g₃(ζ_b^a q^A, q^B) − M^ε(q)/2 → C₀ + 3(1/2 − A/B)R`
(`theorem260`), and with Corollary 103 of v238 a limit at every cusp (`corollary104`).
-/

@[expose] public section

open Finset Complex Filter Topology QSeries.Analytic
open scoped QTheory Real

noncomputable section

namespace MockTheta.G3

variable {m : ℕ} {Q₀ : ℂ} {B : ℕ}

/-- The decomposition (4.3) in the normalized variables for `|s| ≤ 1/6` (the proof of
`g3_decomp_norm` uses only `|s| ≤ 1/4`). -/
theorem g3_decomp_norm_le (hJL : g3_JL7) {Qh₀ X₀ : ℂ} (hm : 0 < m) (hq : IsPrimitiveRoot Q₀ m)
    (hX : ‖X₀‖ = 1) {s : ℝ} (hs : |s| ≤ 1 / 6) (hXs : X₀ ^ m = g3_e s) (hQh2 : Qh₀ ^ 2 = Q₀)
    (hQhm : Qh₀ ^ m = -1) (A : ℤ) (hB : 0 < B) (hpole : ∀ n : ℤ, ¬(X₀ = Q₀ ^ n ∧ A = n * B))
    {t : ℝ} (ht : 0 < t) :
    g3_g3 (g3_Xt X₀ A t) (g3_Qt Q₀ B t) - g3_Mf (g3_Xt X₀ A t) (g3_Qt Q₀ B t) (g3_Qht Qh₀ B t) =
      -(g3_Xt X₀ A t)⁻¹ + (g3_Xt X₀ A t)⁻¹ ^ 2 * g3_gt (g3_Xt X₀ A t) (g3_Qt Q₀ B t) +
        g3_AL (g3_Xt X₀ A t) (g3_Qt Q₀ B t) (g3_Qht Qh₀ B t) := by
  have hQ1 : ‖Q₀‖ = 1 := hq.norm'_eq_one hm.ne'
  have hQh : ‖Qh₀‖ = 1 := by
    have : ‖Qh₀‖ ^ 2 = 1 := by rw [← norm_pow, hQh2, hQ1]
    nlinarith [norm_nonneg Qh₀, sq_nonneg (‖Qh₀‖ - 1)]
  have hBR : (0 : ℝ) < B := by exact_mod_cast hB
  have hXQ : ‖X₀ * Qh₀‖ = 1 := by rw [norm_mul, hX, hQh, one_mul]
  have hXQm : (X₀ * Qh₀) ^ m ≠ 1 := by
    rw [mul_pow, hXs, hQhm, mul_neg_one]; intro h
    have := g3_e_re_nonneg (s := s) (by linarith [abs_nonneg s])
    have h' : (-g3_e s).re = 1 := by rw [h]; simp
    rw [neg_re] at h'; linarith
  have hQn : ‖g3_Qt Q₀ B t‖ < 1 := by
    rw [g3_norm_Qt hQ1]; exact Real.exp_lt_one_iff.2 (by nlinarith)
  have hQ0 : g3_Qt Q₀ B t ≠ 0 := by
    rw [← norm_ne_zero_iff, g3_norm_Qt hQ1]; exact (Real.exp_pos _).ne'
  have hQht0 : g3_Qht Qh₀ B t ≠ 0 := by
    rw [← norm_ne_zero_iff, g3_Qht, g3_norm_xt hQh]; exact (Real.exp_pos _).ne'
  have hx := g3_Xt_ne (A := A) hX t
  have hjx : g3_j (g3_Xt X₀ A t) (g3_Qt Q₀ B t) ≠ 0 := by
    refine g3_j_ne_zero hQn hQ0 hx fun n hn ↦ hpole n ?_
    obtain ⟨h1, h2⟩ := g3_xt_eq_Qt_zpow hX hQ1 ht hn
    exact ⟨h1, by exact_mod_cast h2⟩
  have hjxQ : g3_j (g3_Xt X₀ A t * g3_Qht Qh₀ B t) (g3_Qt Q₀ B t) ≠ 0 := by
    have e : g3_Xt X₀ A t * g3_Qht Qh₀ B t = g3_xt (X₀ * Qh₀) (A + B / 2) t :=
      g3_xt_mul _ _ _ _ _
    rw [e]
    refine g3_j_ne_zero hQn hQ0 (e ▸ mul_ne_zero hx hQht0) fun n hn ↦ hXQm ?_
    rw [(g3_xt_eq_Qt_zpow hXQ hQ1 ht hn).1, ← zpow_natCast, ← zpow_mul, mul_comm, zpow_mul,
      zpow_natCast, hq.pow_eq_one, one_zpow]
  have hw : ∀ n : ℤ, 1 - (g3_Xt X₀ A t)⁻¹ * (g3_Qht Qh₀ B t)⁻¹ * g3_Qt Q₀ B t ^ n ≠ 0 :=
    fun n ↦ by
      rw [← norm_pos_iff]
      exact lt_of_lt_of_le (by positivity)
        (g3_wn_lower hq (by linarith [abs_nonneg s]) hXs hQhm A B t n)
  exact g3_decomp hJL hQn (g3_Qht_sq hQh2 t) hx hQht0 hjx hjxQ hw

lemma g3_e_sixth {s : ℝ} (hs : |s| = 1 / 6) :
    ∃ σ : ℤ, (σ = 1 ∨ σ = -1) ∧ g3_e s = 1 / 2 + σ * (Real.sqrt 3 / 2 * Complex.I) := by
  have hc : Real.cos (2 * π * s) = 1 / 2 := by
    rcases abs_eq (by norm_num : (0 : ℝ) ≤ 1 / 6) |>.1 hs with h | h <;> rw [h]
    · rw [show 2 * π * (1 / 6) = π / 3 by ring, Real.cos_pi_div_three]
    · rw [show 2 * π * (-(1 / 6)) = -(π / 3) by ring, Real.cos_neg, Real.cos_pi_div_three]
  rcases abs_eq (by norm_num : (0 : ℝ) ≤ 1 / 6) |>.1 hs with h | h
  · refine ⟨1, Or.inl rfl, Complex.ext ?_ ?_⟩
    · rw [g3_e, Complex.exp_ofReal_mul_I_re, hc]; simp
    · rw [g3_e, Complex.exp_ofReal_mul_I_im, h, show 2 * π * (1 / 6) = π / 3 by ring,
        Real.sin_pi_div_three]; simp
  · refine ⟨-1, Or.inr rfl, Complex.ext ?_ ?_⟩
    · rw [g3_e, Complex.exp_ofReal_mul_I_re, hc]; simp
    · rw [g3_e, Complex.exp_ofReal_mul_I_im, h, show 2 * π * (-(1 / 6)) = -(π / 3) by ring,
        Real.sin_neg, Real.sin_pi_div_three]; simp

/-- The constant term of `e^{cu} G(X₀e^u)`: from `G(X₀e^u) = R/u + C₀ + o(1)`,
`e^{cu}G(X₀e^u) = R/u + (C₀ + cR) + o(1)`. -/
lemma g3_laurent_exp {G : ℂ → ℂ} {R C₀ : ℂ} (c : ℂ)
    (h : Tendsto (fun u ↦ G u - R / u) (𝓝[≠] 0) (𝓝 C₀)) :
    Tendsto (fun u ↦ cexp (c * u) * G u - R / u) (𝓝[≠] 0) (𝓝 (C₀ + c * R)) := by
  have he : Tendsto (fun u : ℂ ↦ cexp (c * u)) (𝓝[≠] 0) (𝓝 1) := by
    have : Continuous (fun u : ℂ ↦ cexp (c * u)) := by fun_prop
    simpa using (this.tendsto 0).mono_left nhdsWithin_le_nhds
  have hd : Tendsto (fun u : ℂ ↦ (cexp (c * u) - 1) / u) (𝓝[≠] 0) (𝓝 c) := by
    have hD : HasDerivAt (fun u : ℂ ↦ cexp (c * u)) c 0 := by
      have := ((hasDerivAt_id (0 : ℂ)).const_mul c).cexp
      simpa using this
    have := hD.tendsto_slope_zero
    simp only [zero_add, mul_zero, Complex.exp_zero, smul_eq_mul] at this
    refine this.congr fun u ↦ ?_
    rw [div_eq_inv_mul]
  have := (he.mul h).add (hd.const_mul R)
  rw [one_mul, mul_comm R c] at this
  refine this.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with u hu
  field_simp
  ring

/-- **Theorem 260 in the normalized variables.** -/
theorem g3_thm260_norm (hJL : g3_JL7) {Qh₀ X₀ : ℂ} (hm : 0 < m) (hq : IsPrimitiveRoot Q₀ m)
    (hX : ‖X₀‖ = 1) {s : ℝ} (hs : |s| = 1 / 6) (hXs : X₀ ^ m = g3_e s) (hQh2 : Qh₀ ^ 2 = Q₀)
    (hQhm : Qh₀ ^ m = -1) (A : ℤ) (hB : 0 < B) (hpole : ∀ n : ℤ, ¬(X₀ = Q₀ ^ n ∧ A = n * B))
    {R C₀ : ℂ} (hRC : Tendsto (fun u ↦ g3_G m Q₀ (X₀ * cexp u) - R / u) (𝓝[≠] 0) (𝓝 C₀)) :
    Tendsto (fun t ↦ g3_g3 (g3_Xt X₀ A t) (g3_Qt Q₀ B t) -
      1 / 2 * g3_Mf (g3_Xt X₀ A t) (g3_Qt Q₀ B t) (g3_Qht Qh₀ B t)) (𝓝[>] 0)
      (𝓝 (C₀ + 3 * (1 / 2 - A / B) * R)) := by
  obtain ⟨σ, hσ, hσX⟩ := g3_e_sixth hs
  rw [← hXs] at hσX
  have hω := g3_hω_of_sigma hσ hσX
  have hX0 : X₀ ≠ 0 := norm_ne_zero_iff.1 (by rw [hX]; norm_num)
  have hQ1 : ‖Q₀‖ = 1 := hq.norm'_eq_one hm.ne'
  have hQh : ‖Qh₀‖ = 1 := by
    have : ‖Qh₀‖ ^ 2 = 1 := by rw [← norm_pow, hQh2, hQ1]
    nlinarith [norm_nonneg Qh₀, sq_nonneg (‖Qh₀‖ - 1)]
  have h1 := g3_blocks_tendsto (A := A) hm hB hq hX hω
  have h2 : Tendsto (fun t ↦ -(g3_Xt X₀ A t)⁻¹) (𝓝[>] 0) (𝓝 (-X₀⁻¹)) := by
    have := ((g3_Xt_cont X₀ A).tendsto 0).inv₀ (by rwa [g3_Xt_zero])
    rw [g3_Xt_zero] at this
    exact (this.neg).mono_left nhdsWithin_le_nhds
  have h3 := (g3_AL_boundary (Qh₀ := Qh₀) hm hq hX hs hXs hQh hQhm A hB).2
  have hsum := ((h1.add h2).add h3).const_mul (1 / 2 : ℂ)
  have hval : 1 / 2 * (fderiv ℝ (g3_FF m Q₀ X₀ A B) 0 (1, 0) / m +
      fderiv ℝ (g3_GG m Q₀ X₀ A B) 0 (1, 0) / m -
      (7 / 3 + 2 * (fderiv ℝ (g3_PP m Q₀ X₀ A B) 0 (0, 1) / (m ^ 2 * B))) *
        g3_Sfwd m Q₀ X₀ 1 + -X₀⁻¹ + 0) = C₀ + 3 * (1 / 2 - A / B) * R := by
    have h12 := (lemmaP326_b_12 hm hq hσ hσX).2.2 A B (by exact_mod_cast hB) R C₀ hRC
    push_cast at h12
    rw [← h12]
    have hFG := g3_FG_deriv (A := A) (B := B) hm hq hω
    have hP := g3_PP_deriv_t (A := A) (B := B) hm hq hω
    have hm0 : (m : ℂ) ≠ 0 := by exact_mod_cast hm.ne'
    rw [hP]
    rw [show fderiv ℝ (g3_FF m Q₀ X₀ A B) 0 (1, 0) / m + fderiv ℝ (g3_GG m Q₀ X₀ A B) 0 (1, 0) / m
      = (fderiv ℝ (g3_FF m Q₀ X₀ A B) 0 (1, 0) + fderiv ℝ (g3_GG m Q₀ X₀ A B) 0 (1, 0)) / m by
        ring, hFG]
    field_simp
    ring
  rw [hval] at hsum
  refine hsum.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with t ht
  have hd := g3_decomp_norm_le hJL hm hq hX hs.le hXs hQh2 hQhm A hB hpole ht
  linear_combination (-1 / 2 : ℂ) * hd

/-! ### The original variables -/

lemma g3_orig_boundary {a : ℤ} {b : ℕ} (hb : 0 < b) (hab : IsCoprime a b) (A : ℤ) {B : ℕ}
    (hBA : b = 1 → ¬ (B : ℤ) ∣ A) {h : ℤ} {k : ℕ} (hk : 0 < k) (hhk : IsCoprime h k)
    (hα : g3_alpha a b A B h k = 1 / 6 ∨ g3_alpha a b A B h k = 5 / 6) :
    ∃ s : ℝ, |s| = 1 / 6 ∧ g3_X0 a b A h k ^ g3_kp k B = g3_e s := by
  obtain ⟨-, -, -, ⟨s, -, hXs, hsα⟩, -⟩ :=
    g3_orig_hyps_le hb hab A hBA hk hhk (by rcases hα with h' | h' <;> rw [h'] <;> norm_num)
  exact ⟨s, by rw [hsα]; rcases hα with h' | h' <;> rw [h'] <;> norm_num, hXs⟩

/-- **v242 Theorem 260**, the limit: given the cited identity `g3_JL7`, at
`α = {k′(a/b + Ah/k)} ∈ {1/6, 5/6}` the Laurent expansion `G_{k′}(X₀e^u; Q₀) = R/u + C₀ + o(1)`
exists, and for every such `R, C₀`:
`g₃(ζ_b^a q^A, q^B) − M^ε(q)/2 → C₀ + 3(1/2 − A/B)R` as `t → 0⁺` (`q = ζ_k^h e^{−t}`,
`ε = (−1)^{hB′−1}`), and `C₀ + 3(1/2 − A/B)R` is the constant term of
`e^{3(1/2 − A/B)u} G_{k′}(X₀e^u; Q₀)`, i.e. `[u⁰](e^{3(1/2 − A/B)u} G_{k′}(X₀e^u; Q₀))`.

Scope: `a, A, h ∈ ℤ`, `b, B, k ∈ ℕ` positive, `(a, b) = 1`, `(h, k) = 1`, `B ∤ A` if `b = 1`,
`α = g3_alpha ∈ {1/6, 5/6}`; the limit is the radial one, `q = ζ_k^h e^{−t}`, `t → 0⁺`;
`M^ε(q)` is the expression (4.1) (`g3_Mf` at `Q_h = εq^{B/2}`), its modularity
(Jang–Löbrich Lemma 3.1) is not formalised. The identity (7) of Jang–Löbrich
(arXiv:1504.05365v3, proof of Lemma 3.6, p. 8) is the explicit hypothesis `hJL : g3_JL7`, the
cited result, used for the decomposition (4.3) as in Theorem 251. `G_{k′}` is `g3_G`, equal to
the rational function off its poles (Theorem 250); the Laurent remainder `O(u)` is weakened to
`o(1)` in the hypothesis on `R, C₀` (a stronger statement), and the existence of such `R, C₀` is
proved. Lemma P327 enters only through `AL_ε → 0` (`g3_AL_boundary`). Nothing else omitted.

[formalises: v242 Theorem 260] -/
theorem theorem260 (hJL : g3_JL7) {a : ℤ} {b : ℕ} (hb : 0 < b) (hab : IsCoprime a b)
    (A : ℤ) {B : ℕ} (hB : 0 < B) (hBA : b = 1 → ¬ (B : ℤ) ∣ A) {h : ℤ} {k : ℕ} (hk : 0 < k)
    (hhk : IsCoprime h k) (hα : g3_alpha a b A B h k = 1 / 6 ∨ g3_alpha a b A B h k = 5 / 6) :
    (∃ R C₀ : ℂ, Tendsto (fun u ↦ g3_G (g3_kp k B) (g3_Q0 B h k) (g3_X0 a b A h k * cexp u) -
      R / u) (𝓝[≠] 0) (𝓝 C₀)) ∧
    ∀ R C₀ : ℂ, Tendsto (fun u ↦ g3_G (g3_kp k B) (g3_Q0 B h k) (g3_X0 a b A h k * cexp u) -
        R / u) (𝓝[≠] 0) (𝓝 C₀) →
      Tendsto (fun t ↦ g3_g3 (g3_e ((a : ℝ) / b) * g3_q h k t ^ A) (g3_q h k t ^ B) -
        1 / 2 * g3_Mf (g3_e ((a : ℝ) / b) * g3_q h k t ^ A) (g3_q h k t ^ B) (g3_Qh B h k t))
        (𝓝[>] 0) (𝓝 (C₀ + 3 * (1 / 2 - A / B) * R)) ∧
      Tendsto (fun u ↦ cexp (3 * (1 / 2 - A / B) * u) *
          g3_G (g3_kp k B) (g3_Q0 B h k) (g3_X0 a b A h k * cexp u) - R / u) (𝓝[≠] 0)
        (𝓝 (C₀ + 3 * (1 / 2 - A / B) * R)) := by
  obtain ⟨hk0, hq, hX, -, hQh2, hQhm, hpole⟩ :=
    g3_orig_hyps_le hb hab A hBA hk hhk (by rcases hα with h' | h' <;> rw [h'] <;> norm_num)
  obtain ⟨s, hs, hXs⟩ := g3_orig_boundary hb hab A hBA hk hhk hα
  obtain ⟨σ, hσ, hσX⟩ := g3_e_sixth hs
  rw [← hXs] at hσX
  refine ⟨(lemmaP326_b_12 hk0 hq hσ hσX).2.1, fun R C₀ hRC ↦ ⟨?_, ?_⟩⟩
  · refine (g3_thm260_norm hJL hk0 hq hX hs hXs hQh2 hQhm A hB hpole hRC).congr fun t ↦ ?_
    rw [g3_X_eq, g3_q_pow_B hk, g3_Qh_eq]
  · have := g3_laurent_exp (G := fun u ↦ g3_G (g3_kp k B) (g3_Q0 B h k)
      (g3_X0 a b A h k * cexp u)) (3 * (1 / 2 - A / B)) hRC
    rw [mul_comm (3 * (1 / 2 - (A : ℂ) / B)) R, ← mul_comm] at this
    simpa [mul_comm] using this

/-! ### Corollary 104 -/

lemma g3_cor104_hq {B : ℕ} {h : ℤ} {k : ℕ} (hk : 0 < k) (hhk : IsCoprime h k) :
    0 < g3_kp k B ∧ IsPrimitiveRoot (g3_Q0 B h k) (g3_kp k B) := by
  obtain ⟨hk0, -, -, -⟩ := g3_kp_spec hk B
  have hc := g3_coprime_hBp hk hhk B
  refine ⟨hk0, ?_⟩
  have := g3_e_prim hk0 hc
  rw [g3_Q0]; convert this using 2; push_cast; ring

/-- The convergent range `1/6 < α < 5/6` (`M = 0`), as in the proof of Corollary 103. -/
lemma g3_cor104_mid (hJL25 : g3_JL25) {a : ℤ} {b : ℕ} (hb : 0 < b) (hab : IsCoprime a b)
    (A : ℤ) {B : ℕ} (hB : 0 < B) (hBA : b = 1 → ¬ (B : ℤ) ∣ A) {h : ℤ} {k : ℕ} (hk : 0 < k)
    (hhk : IsCoprime h k) (hmid : 1 / 6 < g3_alpha a b A B h k ∧ g3_alpha a b A B h k < 5 / 6) :
    Tendsto (fun t ↦ g3_g3 (g3_e ((a : ℝ) / b) * g3_q h k t ^ A) (g3_q h k t ^ B) - 0)
      (𝓝[>] 0) (𝓝 (g3_FSch (g3_kp k B) (g3_Q0 B h k) (g3_X0 a b A h k))) := by
  obtain ⟨hk0, hq⟩ := g3_cor104_hq (B := B) hk hhk
  have hX : ‖g3_X0 a b A h k‖ = 1 := g3_norm_e _
  have hX0 : g3_X0 a b A h k ≠ 0 := norm_ne_zero_iff.1 (by rw [hX]; norm_num)
  have hΔ := g3_norm_Δ (m := g3_kp k B) hX
  rw [g3_X0_pow (a := a) (b := b) A B h k] at hΔ
  have hlim := hJL25 a b A B h k hb hab hB hBA hk hhk hmid.1 hmid.2
  have hre := g3_cos_lt_half hmid.1 hmid.2
  have hΔne : g3_Δ (g3_kp k B) (g3_X0 a b A h k) ≠ 0 := by
    intro h0; rw [h0, norm_zero] at hΔ; linarith
  have hDne : 1 - g3_Δ (g3_kp k B) (g3_X0 a b A h k) ≠ 0 := by
    intro h0
    have h1 : g3_Δ (g3_kp k B) (g3_X0 a b A h k) = 1 := by linear_combination -h0
    rw [h1, norm_one] at hΔ; linarith
  rw [← g3_Ffwd_eq_FSch hk0 hq hX0 hΔne hDne]
  simpa using hlim

/-- `‖α‖ < 1/6` (`M = M^ε`), as in the proof of Corollary 103. -/
lemma g3_cor104_inner (hJL : g3_JL7) {a : ℤ} {b : ℕ} (hb : 0 < b) (hab : IsCoprime a b)
    (A : ℤ) {B : ℕ} (hB : 0 < B) (hBA : b = 1 → ¬ (B : ℤ) ∣ A) {h : ℤ} {k : ℕ} (hk : 0 < k)
    (hhk : IsCoprime h k) (hα' : g3_alpha a b A B h k < 1 / 6 ∨ 5 / 6 < g3_alpha a b A B h k) :
    Tendsto (fun t ↦ g3_g3 (g3_e ((a : ℝ) / b) * g3_q h k t ^ A) (g3_q h k t ^ B) -
      g3_Mpm (g3_eps h k B) a b A B h k t)
      (𝓝[>] 0) (𝓝 (g3_FSch (g3_kp k B) (g3_Q0 B h k) (g3_X0 a b A h k))) := by
  obtain ⟨hk0, hq⟩ := g3_cor104_hq (B := B) hk hhk
  have hX : ‖g3_X0 a b A h k‖ = 1 := g3_norm_e _
  have hX0 : g3_X0 a b A h k ≠ 0 := norm_ne_zero_iff.1 (by rw [hX]; norm_num)
  set α := g3_alpha a b A B h k
  have hα0 : 0 ≤ α := Int.fract_nonneg _
  have hXm := g3_X0_pow (a := a) (b := b) A B h k
  have hΔ := g3_norm_Δ (m := g3_kp k B) hX
  rw [hXm] at hΔ
  have h251 := g3_theorem251 hJL hb hab A hB hBA hk hhk hα'
  have hre : 1 / 2 < (g3_e α).re := by
    have hs : |(if α < 1 / 2 then α else α - 1)| < 1 / 6 := by
      split_ifs with h'
      · rw [abs_of_nonneg hα0]; rcases hα' with h'' | h'' <;> linarith
      · have hα1 : α < 1 := Int.fract_lt_one _
        rw [abs_of_neg (by linarith)]
        rcases hα' with h'' | h'' <;> linarith
    have := g3_e_re_gt hs
    split_ifs at this
    · exact this
    · rwa [show α - 1 = α + ((-1 : ℤ) : ℝ) by push_cast; ring, g3_e_add_int] at this
  have hDne : 1 - g3_Δ (g3_kp k B) (g3_X0 a b A h k) ≠ 0 := by
    intro h0
    have h1 : g3_Δ (g3_kp k B) (g3_X0 a b A h k) = 1 := by linear_combination -h0
    rw [h1, norm_one] at hΔ; linarith
  rw [← g3_Ftail_eq_FSch hk0 hq hX0 hDne]
  have h3 : 1 + g3_X0 a b A h k ^ (3 * g3_kp k B) ≠ 0 := by
    rw [mul_comm, pow_mul, hXm]
    exact g3_one_add_cube_ne (g3_norm_e α) hre
  rw [← g3_G_eq_Ftail hk0 hq hX0 h3]
  refine h251.congr fun t ↦ ?_
  simp only [g3_Mpm, g3_Qh, g3_qhalf, mul_assoc]

/-- `F^{Sch}_{k′}(X₀; Q₀) = G_{k′}(X₀; Q₀)` for `α ∉ {1/6, 1/2, 5/6}` (from the proof of
`g3_corollary103_G`). -/
lemma g3_FSch_eq_G {a : ℤ} {b : ℕ} (A : ℤ) {B : ℕ} {h : ℤ} {k : ℕ} (hk : 0 < k)
    (hhk : IsCoprime h k)
    (hα : g3_alpha a b A B h k ≠ 1 / 6 ∧ g3_alpha a b A B h k ≠ 5 / 6 ∧
      g3_alpha a b A B h k ≠ 1 / 2) :
    g3_FSch (g3_kp k B) (g3_Q0 B h k) (g3_X0 a b A h k) =
      g3_G (g3_kp k B) (g3_Q0 B h k) (g3_X0 a b A h k) := by
  obtain ⟨hk0, hq⟩ := g3_cor104_hq (B := B) hk hhk
  have hX : ‖g3_X0 a b A h k‖ = 1 := g3_norm_e _
  have hX0 : g3_X0 a b A h k ≠ 0 := norm_ne_zero_iff.1 (by rw [hX]; norm_num)
  have h3 : 1 + g3_X0 a b A h k ^ (3 * g3_kp k B) ≠ 0 := by
    rw [mul_comm, pow_mul, g3_X0_pow, g3_e_pow]
    intro h0
    set α := g3_alpha a b A B h k
    have hα0 : 0 ≤ α := Int.fract_nonneg _
    have hα1 : α < 1 := Int.fract_lt_one _
    have h1 : g3_e ((3 : ℕ) * α - 1 / 2) = 1 := by
      rw [sub_eq_add_neg, g3_e_add, g3_e_neg, g3_e_half, inv_neg, inv_one, mul_neg_one]
      linear_combination -h0
    obtain ⟨N, hN⟩ := (g3_e_eq_one_iff _).1 h1
    push_cast at hN
    have hN0 : -1 < (N : ℝ) := by linarith
    have hN1 : (N : ℝ) < 3 := by linarith
    have : N = 0 ∨ N = 1 ∨ N = 2 := by
      have := Int.cast_lt.1 (show ((-1 : ℤ) : ℝ) < N by exact_mod_cast hN0)
      have := Int.cast_lt.1 (show (N : ℝ) < ((3 : ℤ) : ℝ) by exact_mod_cast hN1)
      omega
    rcases this with rfl | rfl | rfl <;> push_cast at hN
    · exact hα.1 (by linarith)
    · exact hα.2.2 (by linarith)
    · exact hα.2.1 (by linarith)
  rw [(theorem250_pt hk0 hq hX0 h3).1, (theorem250_pt hk0 hq hX0 h3).2.1]

/-- **v242 Corollary 104.** Given the cited results `g3_JL7` and `g3_JL25` of Jang–Löbrich: for
every `a, b, A, B` as in Theorem 251 and **every** cusp `h/k` there is `M` in the fixed set
`{0, M⁺, M⁻, M⁺/2, M⁻/2}` with: `M = 0` for `1/6 < α < 5/6`, `M = M^ε` for `‖α‖ < 1/6`,
`M = M^ε/2` for `‖α‖ = 1/6` (`ε = (−1)^{hB′−1}`), and the radial limit of
`g₃(ζ_b^a q^A, q^B) − M(q)` is `F^{Sch}_{k′}(X₀; Q₀)` for `‖α‖ ≠ 1/6` (`= G_{k′}(X₀; Q₀)` if
moreover `α ≠ 1/2`) and `C₀ + 3(1/2 − A/B)R` for `‖α‖ = 1/6`.

Scope: assumptions as in `theorem260` without the condition on `α` (`‖α‖ < 1/6` is written
`α < 1/6 ∨ 5/6 < α`, `‖α‖ = 1/6` is `α ∈ {1/6, 5/6}`, `α = g3_alpha ∈ [0, 1)`); radial limits
`q = ζ_k^h e^{−t}`, `t → 0⁺`. Cited results as explicit hypotheses: `hJL : g3_JL7`, identity (7)
of Jang–Löbrich (arXiv:1504.05365v3, proof of Lemma 3.6, p. 8), and `hJL25 : g3_JL25`, their
Theorem 2.5 (the radial limit `F_{k′}^{fwd}(X₀; Q₀)` for `α ∈ (1/6, 5/6)`), as in Corollary 103.
For `‖α‖ ≠ 1/6` the limit is stated as `F_{k′}^{Sch}`, which is `G_{k′}` in `K(X)`
(`theorem250_ratFunc`), and as Lean's `g3_G` when moreover `α ≠ 1/2` (there `g3_G`, the
unreduced quotient with `1 + x^{3k′}` in the denominator, is not defined); for `‖α‖ = 1/6` the
value `[u⁰](e^{3(1/2 − A/B)u} G_{k′}(X₀e^u; Q₀))` is `C₀ + 3(1/2 − A/B)R` for the Laurent
coefficients `R, C₀` (`theorem260`). This theorem gives the limits only: `M^±` are the explicit
functions (4.1). Their modularity (Jang–Löbrich Lemma 3.1) is proved in
`MockTheta.M1.corollary104_modular` (`MockTheta/M1G3Modular.lean`), which bundles it with these
limits under the whole tag. The remark on Rhoades' Question 1.2 is not formalised.

[formalises: v242 Corollary 104 (limits)] -/
theorem corollary104 (hJL : g3_JL7) (hJL25 : g3_JL25) {a : ℤ} {b : ℕ} (hb : 0 < b)
    (hab : IsCoprime a b) (A : ℤ) {B : ℕ} (hB : 0 < B) (hBA : b = 1 → ¬ (B : ℤ) ∣ A) {h : ℤ}
    {k : ℕ} (hk : 0 < k) (hhk : IsCoprime h k) :
    ∃ M ∈ ({0, g3_Mpm 1 a b A B h k, g3_Mpm (-1) a b A B h k,
        fun t ↦ 1 / 2 * g3_Mpm 1 a b A B h k t, fun t ↦ 1 / 2 * g3_Mpm (-1) a b A B h k t} :
        Set (ℝ → ℂ)),
      (1 / 6 < g3_alpha a b A B h k ∧ g3_alpha a b A B h k < 5 / 6 → M = 0) ∧
      (g3_alpha a b A B h k < 1 / 6 ∨ 5 / 6 < g3_alpha a b A B h k →
        M = g3_Mpm (g3_eps h k B) a b A B h k) ∧
      (g3_alpha a b A B h k = 1 / 6 ∨ g3_alpha a b A B h k = 5 / 6 →
        M = fun t ↦ 1 / 2 * g3_Mpm (g3_eps h k B) a b A B h k t) ∧
      (g3_alpha a b A B h k ≠ 1 / 6 ∧ g3_alpha a b A B h k ≠ 5 / 6 →
        Tendsto (fun t ↦ g3_g3 (g3_e ((a : ℝ) / b) * g3_q h k t ^ A) (g3_q h k t ^ B) - M t)
          (𝓝[>] 0) (𝓝 (g3_FSch (g3_kp k B) (g3_Q0 B h k) (g3_X0 a b A h k)))) ∧
      (g3_alpha a b A B h k ≠ 1 / 6 ∧ g3_alpha a b A B h k ≠ 5 / 6 ∧
          g3_alpha a b A B h k ≠ 1 / 2 →
        Tendsto (fun t ↦ g3_g3 (g3_e ((a : ℝ) / b) * g3_q h k t ^ A) (g3_q h k t ^ B) - M t)
          (𝓝[>] 0) (𝓝 (g3_G (g3_kp k B) (g3_Q0 B h k) (g3_X0 a b A h k)))) ∧
      (g3_alpha a b A B h k = 1 / 6 ∨ g3_alpha a b A B h k = 5 / 6 → ∀ R C₀ : ℂ,
        Tendsto (fun u ↦ g3_G (g3_kp k B) (g3_Q0 B h k) (g3_X0 a b A h k * cexp u) - R / u)
          (𝓝[≠] 0) (𝓝 C₀) →
        Tendsto (fun t ↦ g3_g3 (g3_e ((a : ℝ) / b) * g3_q h k t ^ A) (g3_q h k t ^ B) - M t)
          (𝓝[>] 0) (𝓝 (C₀ + 3 * (1 / 2 - A / B) * R))) := by
  set α := g3_alpha a b A B h k
  have hε : g3_eps h k B = 1 ∨ g3_eps h k B = -1 := by
    rcases Int.even_or_odd (h * g3_Bp k B - 1) with he | ho
    · exact Or.inl (he.neg_one_zpow)
    · exact Or.inr (ho.neg_one_zpow)
  -- the `‖α‖ ≠ 1/6` limits give the `G_{k′}` limits
  have hG : ∀ M : ℝ → ℂ, (α ≠ 1 / 6 ∧ α ≠ 5 / 6 →
      Tendsto (fun t ↦ g3_g3 (g3_e ((a : ℝ) / b) * g3_q h k t ^ A) (g3_q h k t ^ B) - M t)
        (𝓝[>] 0) (𝓝 (g3_FSch (g3_kp k B) (g3_Q0 B h k) (g3_X0 a b A h k)))) →
      (α ≠ 1 / 6 ∧ α ≠ 5 / 6 ∧ α ≠ 1 / 2 →
        Tendsto (fun t ↦ g3_g3 (g3_e ((a : ℝ) / b) * g3_q h k t ^ A) (g3_q h k t ^ B) - M t)
          (𝓝[>] 0) (𝓝 (g3_G (g3_kp k B) (g3_Q0 B h k) (g3_X0 a b A h k)))) :=
    fun M hM hα ↦ by rw [← g3_FSch_eq_G A hk hhk hα]; exact hM ⟨hα.1, hα.2.1⟩
  by_cases hmid : 1 / 6 < α ∧ α < 5 / 6
  · have hne : α ≠ 1 / 6 ∧ α ≠ 5 / 6 := ⟨by linarith [hmid.1], by linarith [hmid.2]⟩
    have hF := fun _ : α ≠ 1 / 6 ∧ α ≠ 5 / 6 ↦ g3_cor104_mid hJL25 hb hab A hB hBA hk hhk hmid
    refine ⟨0, by simp, fun _ ↦ rfl, fun h' ↦ ?_, fun h' ↦ ?_, hF, hG 0 hF, fun h' ↦ ?_⟩
    · rcases h' with h' | h' <;> linarith [hmid.1, hmid.2]
    · rcases h' with h' | h' <;> linarith [hmid.1, hmid.2]
    · rcases h' with h' | h' <;> linarith [hmid.1, hmid.2]
  by_cases hbd : α = 1 / 6 ∨ α = 5 / 6
  · refine ⟨fun t ↦ 1 / 2 * g3_Mpm (g3_eps h k B) a b A B h k t, ?_, fun h' ↦ ?_, fun h' ↦ ?_,
      fun _ ↦ rfl, fun h' ↦ ?_, fun h' ↦ ?_, fun _ R C₀ hRC ↦ ?_⟩
    · rcases hε with he | he <;> rw [he] <;> simp
    · rcases hbd with h'' | h'' <;> rw [h''] at h' <;> norm_num at h'
    · rcases hbd with h'' | h'' <;> rw [h''] at h' <;> norm_num at h'
    · rcases hbd with h'' | h'' <;> [exact absurd h'' h'.1; exact absurd h'' h'.2]
    · rcases hbd with h'' | h'' <;> [exact absurd h'' h'.1; exact absurd h'' h'.2.1]
    · refine ((theorem260 hJL hb hab A hB hBA hk hhk hbd).2 R C₀ hRC).1.congr fun t ↦ ?_
      simp only [g3_Mpm, g3_Qh, g3_qhalf, mul_assoc]
  · have hα' : α < 1 / 6 ∨ 5 / 6 < α := by
      rcases not_and_or.1 hmid with h' | h'
      · exact Or.inl (lt_of_le_of_ne (not_lt.1 h') fun h'' ↦ hbd (Or.inl h''))
      · exact Or.inr (lt_of_le_of_ne (not_lt.1 h') fun h'' ↦ hbd (Or.inr h''.symm))
    have hF := fun _ : α ≠ 1 / 6 ∧ α ≠ 5 / 6 ↦ g3_cor104_inner hJL hb hab A hB hBA hk hhk hα'
    refine ⟨g3_Mpm (g3_eps h k B) a b A B h k, ?_, fun h' ↦ ?_, fun _ ↦ rfl, fun h' ↦ ?_, hF,
      hG _ hF, fun h' ↦ ?_⟩
    · rcases hε with he | he <;> rw [he] <;> simp
    · rcases hα' with h'' | h'' <;> linarith [h'.1, h'.2]
    · exact absurd h' hbd
    · exact absurd h' hbd

end MockTheta.G3
