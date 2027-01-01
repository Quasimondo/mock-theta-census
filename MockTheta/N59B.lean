module

public import MockTheta.N59A
public import QSeries.Analytic.Faddeev
import Mathlib.Tactic

/-!
# v257 Theorem 286 (2): the Laplace step on the horizontal ray through `κ₊`

Notation of `N59A.lean`; `0 ≤ θ < π`, `t = |τ|`, `κ₊ = u₊/τ`, `x₊ = Re κ₊ + ½`,
`N(τ) = e^{S_θ(u₊)/τ − c·u₊}`. The rescaled integrand is

  `g_τ(w) = 1_{w > −x₊√t}·f(κ₊ + w/√t)/N(τ)`  (`n59_g`),

so that `∫ g_τ = √t·B(τ)/N(τ)` with `B(τ) = ∫_0^∞ f(−½ + x + i·Im κ₊) dx` (`n59_g_integral`).

* `n59_g_tendsto`: `g_τ(w) → e^{−bw²}` for every `w` (Lemma P348 and the second-order Taylor
  expansion of `S_θ` at the saddle, `S_θ′(u₊) = 0`, `S_θ″(u₊) = −2b`);
* `n59_g_bound`: `|g_τ(w)| ≤ e^C(e^{−0.0325w²} + e^{−|w|/2})` for `τ` small in `𝒯_K` ((3.1)
  with Lemma P347 (b), (c) for `Re u° ≤ R₀`, (3.2) beyond);
* `n59_gauss_lim`: `∫ g_τ → (π/b)^{1/2}` (dominated convergence);
* `n59_B_lim`: `B(τ)/𝔖(θ, c; τ) → 1`.
-/

@[expose] public section

open Complex Set Filter Topology MeasureTheory
open scoped Real

noncomputable section

namespace MockTheta.N59

open MockTheta.V189 MockTheta.N45 MockTheta.N50 MockTheta.N53 QSeries.Analytic

/-- `N(τ) = e^{S_θ(u₊)/τ − c·u₊}`. -/
def n59_N (θ : ℝ) (c τ : ℂ) : ℂ :=
  cexp (n50_p348_S θ (n50_p347_up θ) / τ - c * n50_p347_up θ)

/-- The rescaled integrand `g_τ(w) = 1_{w > −x₊√t}·f(κ₊ + w/√t)/N(τ)`. -/
def n59_g (θ : ℝ) (c τ : ℂ) (w : ℝ) : ℂ :=
  Set.indicator (Ioi (-(((n50_p347_up θ / τ).re + 1 / 2) * Real.sqrt ‖τ‖)))
    (fun w : ℝ ↦ n50_p348_f θ c τ (n50_p347_up θ / τ + ((w / Real.sqrt ‖τ‖ : ℝ) : ℂ))) w /
    n59_N θ c τ

/-- The horizontal integral `B(τ) = ∫_0^∞ f(−½ + x + i·Im κ₊) dx`. -/
def n59_B (θ : ℝ) (c τ : ℂ) : ℂ :=
  ∫ x in Ioi (0 : ℝ), n50_p348_f θ c τ
    (((-1 / 2 + x : ℝ) : ℂ) + (((n50_p347_up θ / τ).im : ℝ) : ℂ) * I)

lemma n59_N_ne (θ : ℝ) (c τ : ℂ) : n59_N θ c τ ≠ 0 := Complex.exp_ne_zero _

lemma n59_norm_N (θ : ℝ) (c τ : ℂ) :
    ‖n59_N θ c τ‖ = Real.exp ((n50_p348_S θ (n50_p347_up θ) / τ - c * n50_p347_up θ).re) :=
  Complex.norm_exp _

/-- The point `κ₊ + w/√t` on the ray `−½ + x + i·Im κ₊`, `x = x₊ + w/√t`. -/
lemma n59_pt (u τ : ℂ) (s w : ℝ) :
    u / τ + ((w / s : ℝ) : ℂ) =
      (((-1 / 2 + ((u / τ).re + 1 / 2 + w / s) : ℝ) : ℂ) + (((u / τ).im : ℝ) : ℂ) * I) := by
  apply Complex.ext <;> simp; ring

/-- **The change of variables** `x = x₊ + w/√t`: `∫ g_τ = √t·B(τ)/N(τ)`. -/
theorem n59_g_integral (θ : ℝ) (c : ℂ) {τ : ℂ} (hτ : τ ≠ 0) :
    ∫ w, n59_g θ c τ w = Real.sqrt ‖τ‖ * n59_B θ c τ / n59_N θ c τ := by
  have ht : 0 < ‖τ‖ := norm_pos_iff.2 hτ
  set s := Real.sqrt ‖τ‖ with hs
  have hs0 : 0 < s := Real.sqrt_pos.2 ht
  set xp := (n50_p347_up θ / τ).re + 1 / 2 with hxp
  set F : ℝ → ℂ := fun x ↦ n50_p348_f θ c τ
    (((-1 / 2 + x : ℝ) : ℂ) + (((n50_p347_up θ / τ).im : ℝ) : ℂ) * I) with hF
  set G := Set.indicator (Ioi (0 : ℝ)) F with hG
  have hpt : ∀ w : ℝ, Set.indicator (Ioi (-(xp * s)))
      (fun w : ℝ ↦ n50_p348_f θ c τ (n50_p347_up θ / τ + ((w / s : ℝ) : ℂ))) w =
      G (xp + s⁻¹ * w) := by
    intro w
    have hiff : w ∈ Ioi (-(xp * s)) ↔ xp + s⁻¹ * w ∈ Ioi (0 : ℝ) := by
      simp only [mem_Ioi]
      constructor
      · intro h
        have : -xp < w / s := by rw [lt_div_iff₀ hs0]; linarith
        rw [inv_mul_eq_div]; linarith
      · intro h
        rw [inv_mul_eq_div] at h
        have : -xp < w / s := by linarith
        rwa [lt_div_iff₀ hs0, neg_mul] at this
    by_cases hw : w ∈ Ioi (-(xp * s))
    · rw [indicator_of_mem hw, hG, indicator_of_mem (hiff.1 hw), hF, n59_pt _ _ s w,
        inv_mul_eq_div]
    · rw [indicator_of_notMem hw, hG, indicator_of_notMem (fun h ↦ hw (hiff.2 h))]
  have e1 : ∫ w, n59_g θ c τ w = (∫ w, G (xp + s⁻¹ * w)) / n59_N θ c τ := by
    rw [← integral_div]
    congr 1; ext w
    rw [n59_g, hpt w]
  have e2 : ∫ w, G (xp + s⁻¹ * w) = s * ∫ x, G x := by
    rw [Measure.integral_comp_mul_left (fun y ↦ G (xp + y)) s⁻¹, inv_inv,
      abs_of_pos hs0, integral_add_left_eq_self, Complex.real_smul]
  rw [e1, e2, hG, integral_indicator measurableSet_Ioi]
  rfl

/-! ### The pointwise limit -/

lemma n59_tendsto_sqrt (K : ℝ) :
    Tendsto (fun τ : ℂ ↦ Real.sqrt ‖τ‖) (𝓝[n53_h_T K] 0) (𝓝[>] 0) := by
  refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
  · have := (Real.continuous_sqrt.tendsto 0).comp
      ((n53_h_tendsto_norm K).mono_right nhdsWithin_le_nhds)
    rw [Real.sqrt_zero] at this
    exact this
  · filter_upwards [n53_h_ev_T K] with τ h
    exact Real.sqrt_pos.2 (n53_h_norm_pos h)

/-- Eventually `x₊√t > a` for every `a` (`r* > 0`). -/
lemma n59_ev_ind {K : ℝ} (hK : 0 ≤ K) {θ : ℝ} (h0 : 0 ≤ θ) (hπ : θ < π) (a : ℝ) :
    ∀ᶠ τ in 𝓝[n53_h_T K] (0 : ℂ),
      a < ((n50_p347_up θ / τ).re + 1 / 2) * Real.sqrt ‖τ‖ := by
  set u := n50_p347_up θ with hu
  have hr := n59_re_up_pos h0 hπ
  have hlim : Tendsto (fun τ : ℂ ↦ u.re / 2 / Real.sqrt ‖τ‖) (𝓝[n53_h_T K] 0) atTop := by
    have := (tendsto_inv_nhdsGT_zero.comp (n59_tendsto_sqrt K)).const_mul_atTop
      (by positivity : 0 < u.re / 2)
    exact this.congr fun τ ↦ by simp [div_eq_mul_inv]
  have hε : (0 : ℝ) < u.re / (4 * (K + 1) * (‖u‖ + 1)) := by positivity
  filter_upwards [hlim.eventually_gt_atTop a, n53_h_ev_T K, n53_h_ev_small K hε,
    n53_h_ev_small K one_pos] with τ ha hT hsm h1
  have ht := n53_h_norm_pos hT
  set T := ‖τ‖
  have hsT := Real.sqrt_pos.2 ht
  have hsq : Real.sqrt T * Real.sqrt T = T := Real.mul_self_sqrt ht.le
  -- `T·Re(u/τ) ≥ r*/2`
  have hp : ‖(T : ℂ) * (u / τ) - u‖ ≤ ‖u‖ * (2 * K * T) := by
    rw [show (T : ℂ) * (u / τ) - u = u * ((T : ℂ) / τ - 1) by ring, norm_mul]
    exact mul_le_mul_of_nonneg_left (n59_ratio hT) (norm_nonneg _)
  have hre : u.re / 2 ≤ T * (u / τ).re := by
    have h1 := (abs_re_le_norm ((T : ℂ) * (u / τ) - u)).trans hp
    rw [sub_re, re_ofReal_mul] at h1
    have h2 : ‖u‖ * (2 * K * T) ≤ u.re / 2 := by
      have : T * (4 * (K + 1) * (‖u‖ + 1)) < u.re := by rwa [lt_div_iff₀ (by positivity)] at hsm
      nlinarith [norm_nonneg u]
    linarith [neg_abs_le (T * (u / τ).re - u.re)]
  have : u.re / 2 / Real.sqrt T ≤ ((u / τ).re + 1 / 2) * Real.sqrt T := by
    rw [div_le_iff₀ hsT, mul_assoc, hsq]; nlinarith
  linarith

set_option maxHeartbeats 1600000 in
-- four error terms, each with its own smallness condition
/-- **The pointwise limit**: `g_τ(w) → e^{−bw²}`. -/
theorem n59_g_tendsto {K : ℝ} (hK : 0 ≤ K) (c : ℂ) {θ : ℝ} (h0 : 0 ≤ θ) (hπ : θ < π) (w : ℝ) :
    Tendsto (fun τ ↦ n59_g θ c τ w) (𝓝[n53_h_T K] 0) (𝓝 (cexp (-n59_b θ * (w : ℂ) ^ 2))) := by
  have hpi := Real.pi_pos
  set u := n50_p347_up θ with hu
  set S2 : ℂ := -2 * (n45_Yp θ + 2) / (n45_Yp θ + 1) with hS2
  set z0 : ℂ := -n59_b θ * (w : ℂ) ^ 2 with hz0
  have hS2b : S2 / 2 * (w : ℂ) ^ 2 = z0 := by
    rw [hS2, hz0, n59_b]; ring
  obtain ⟨hr0, hv0, -, hv3⟩ := n50_p347_up_bounds h0 hπ.le
  have hθ : |θ| ≤ π := abs_le.2 ⟨by linarith, hπ.le⟩
  -- the Taylor expansion at `u₊`
  have hball : ∀ z ∈ Metric.ball u (1 / 20), HasDerivAt (n50_p348_S θ) (n50_p347_S1 θ z) z := by
    intro z hz
    rw [Metric.mem_ball, dist_eq_norm] at hz
    have a1 := abs_re_le_norm (z - u)
    have a2 := abs_im_le_norm (z - u)
    rw [sub_re] at a1; rw [sub_im] at a2
    refine n50_p347_hasDerivAt_S θ (n53_h_S1_bound hθ ?_ ?_).1
    · linarith [neg_abs_le (z.re - u.re)]
    · have : |z.im| ≤ |u.im| + |z.im - u.im| := by
        have := abs_add_le u.im (z.im - u.im); simpa using this
      rw [abs_of_nonneg (by linarith : 0 ≤ u.im)] at this
      linarith [Real.pi_lt_d2]
  have hS1 := n50_p347_S1_up h0 hπ.le
  have hS2d := n50_p347_S2_up h0 hπ.le
  -- continuity of `exp` at `z0`
  refine Metric.tendsto_nhds.2 fun η hη ↦ ?_
  obtain ⟨δ₂, hδ₂, hexp⟩ := Metric.continuousAt_iff.1 (Complex.continuous_exp.continuousAt
    (x := z0)) η hη
  set ε₁ : ℝ := δ₂ / (8 * (w ^ 2 + 1)) with hε₁
  obtain ⟨δt, hδt, htay⟩ := norm_sub_taylor_two_le (by norm_num : (0 : ℝ) < 1 / 20) hball hS2d
    (by positivity : 0 < ε₁)
  set M : ℝ := ‖S2 / 2‖ * w ^ 2 * 2 * K + ‖c‖ * |w| + 3 + 1 with hM
  have hM1 : 1 ≤ M := by
    have : 0 ≤ ‖S2 / 2‖ * w ^ 2 * 2 * K := by positivity
    have : 0 ≤ ‖c‖ * |w| := by positivity
    rw [hM]; linarith
  set ρ : ℝ := min (min 1 (min δt (1 / 20))) (δ₂ / (8 * M)) / (|w| + 1) with hρ
  have hρ0 : 0 < ρ := by positivity
  have hρw : ρ * (|w| + 1) ≤ min 1 (min δt (1 / 20)) := by
    rw [hρ, div_mul_cancel₀ _ (by positivity)]; exact min_le_left _ _
  have hρw2 : ρ * (|w| + 1) ≤ δ₂ / (8 * M) := by
    rw [hρ, div_mul_cancel₀ _ (by positivity)]; exact min_le_right _ _
  have hρ1 : ρ ≤ 1 := by
    have : ρ ≤ ρ * (|w| + 1) := le_mul_of_one_le_right hρ0.le (by linarith [abs_nonneg w])
    linarith [hρw, min_le_left (1 : ℝ) (min δt (1 / 20))]
  filter_upwards [n53_h_ev_good hK, n53_h_ev_small K (by positivity : 0 < ρ ^ 2),
    n59_ev_ind hK h0 hπ (-w)] with τ ⟨hτ, hIm, h1, h2⟩ hsm hind
  have hT : τ ∈ n53_h_T K := ⟨hτ, hIm⟩
  have ht := n53_h_norm_pos hT
  have hτ0 := n53_h_T_ne hT
  set T := ‖τ‖ with hTdef
  set s := Real.sqrt T with hs
  have hs0 : 0 < s := Real.sqrt_pos.2 ht
  have hsq : s * s = T := Real.mul_self_sqrt ht.le
  have hsρ : s < ρ := by
    rw [hs, Real.sqrt_lt' hρ0]; exact hsm
  have hTρ : T ≤ ρ := by nlinarith
  -- the indicator is active
  have hmem : w ∈ Ioi (-(((u / τ).re + 1 / 2) * s)) := by simp only [mem_Ioi]; linarith
  -- `ε = τ·w/√t`
  set ε : ℂ := τ * ((w / s : ℝ) : ℂ) with hε
  have hεn : ‖ε‖ = s * |w| := by
    rw [hε, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_div, abs_of_pos hs0]
    rw [show ‖τ‖ = s * s from hsq.symm]
    field_simp
  have hεs : s * |w| ≤ ρ * (|w| + 1) := by nlinarith [abs_nonneg w]
  have hεδ : ‖ε‖ < δt := by
    rw [hεn]
    have := hρw.trans (min_le_right _ _ |>.trans (min_le_left _ _))
    have h3 : s * |w| < ρ * (|w| + 1) := by nlinarith [abs_nonneg w]
    linarith
  have hε20 : ‖ε‖ ≤ 1 / 20 := by
    rw [hεn]
    linarith [hρw.trans (min_le_right _ _ |>.trans (min_le_right _ _))]
  -- Lemma P348 at `κ = κ₊ + w/√t`
  have hκ : τ * (u / τ + ((w / s : ℝ) : ℂ)) = u + ε := by rw [hε]; field_simp
  have hU : (-1 / 20 ≤ (τ * (u / τ + ((w / s : ℝ) : ℂ))).re ∧
      |(τ * (u / τ + ((w / s : ℝ) : ℂ))).im| ≤ 1.25) ∨
      1 / 2 ≤ (τ * (u / τ + ((w / s : ℝ) : ℂ))).re := by
    left
    rw [hκ, add_re, add_im]
    have a1 := abs_re_le_norm ε
    have a2 := abs_im_le_norm ε
    refine ⟨by linarith [neg_abs_le ε.re], ?_⟩
    refine (abs_add_le _ _).trans ?_
    rw [abs_of_nonneg (by linarith : 0 ≤ u.im)]
    linarith [Real.pi_lt_d2]
  obtain ⟨-, -, E, hE, hf⟩ := n50_lemmaP348 θ c hτ hIm h1 h2 hU
  rw [hκ] at hf
  have hg : n59_g θ c τ w = cexp ((n50_p348_S θ (u + ε) - n50_p348_S θ u) / τ - c * ε + E) := by
    rw [n59_g, indicator_of_mem hmem]
    rw [hf, n59_N, ← Complex.exp_sub]
    congr 1; field_simp; ring
  rw [hg]
  refine hexp ?_
  rw [dist_eq_norm]
  -- the four pieces
  have htay' := htay ε hεδ
  rw [hS1, zero_mul, sub_zero] at htay'
  set Rε := n50_p348_S θ (u + ε) - n50_p348_S θ u - S2 / 2 * ε ^ 2 with hRε
  have hεsq : ε ^ 2 / τ = τ * ((w : ℂ) ^ 2 / T) := by
    rw [hε]
    have : ((s : ℝ) : ℂ) ^ 2 = (T : ℂ) := by rw [← ofReal_pow, sq, hsq]
    have hs0' : (s : ℂ) ≠ 0 := ofReal_ne_zero.2 hs0.ne'
    push_cast
    rw [← this]
    field_simp
  have e : (n50_p348_S θ (u + ε) - n50_p348_S θ u) / τ - c * ε + E - z0 =
      Rε / τ + S2 / 2 * (w : ℂ) ^ 2 * (τ / T - 1) - c * ε + E := by
    rw [← hS2b]
    have hT0 : (T : ℂ) ≠ 0 := ofReal_ne_zero.2 ht.ne'
    have : S2 / 2 * ε ^ 2 / τ = S2 / 2 * (w : ℂ) ^ 2 * (τ / T) := by
      rw [mul_div_assoc, hεsq]; field_simp
    rw [hRε, sub_div, sub_div, this]; ring
  rw [e]
  have b1 : ‖Rε / τ‖ ≤ δ₂ / 8 := by
    rw [norm_div, div_le_iff₀ ht]
    refine htay'.trans ?_
    rw [hεn, mul_pow, sq_abs, sq s, hsq, hε₁]
    have : w ^ 2 / (w ^ 2 + 1) ≤ 1 := by
      rw [div_le_one (by positivity)]; linarith
    calc δ₂ / (8 * (w ^ 2 + 1)) * (T * w ^ 2) = δ₂ / 8 * (w ^ 2 / (w ^ 2 + 1)) * T := by
          field_simp
      _ ≤ δ₂ / 8 * 1 * T := by gcongr
      _ = δ₂ / 8 * T := by ring
  have hτT : ‖τ / (T : ℂ) - 1‖ ≤ 2 * K * T := by
    have hT0 : (T : ℂ) ≠ 0 := ofReal_ne_zero.2 ht.ne'
    rw [show τ / (T : ℂ) - 1 = (τ - T) / T by field_simp, norm_div, Complex.norm_real,
      Real.norm_eq_abs, abs_of_pos ht, div_le_iff₀ ht]
    have := n53_h_norm_sub τ hτ
    nlinarith
  have hMρ : M * ρ ≤ δ₂ / 8 := by
    have : ρ ≤ ρ * (|w| + 1) := le_mul_of_one_le_right hρ0.le (by linarith [abs_nonneg w])
    have h8 : M * (δ₂ / (8 * M)) = δ₂ / 8 := by field_simp
    nlinarith
  have b2 : ‖S2 / 2 * (w : ℂ) ^ 2 * (τ / T - 1)‖ ≤ ‖S2 / 2‖ * w ^ 2 * 2 * K * ρ := by
    rw [norm_mul, norm_mul, norm_pow, Complex.norm_real, Real.norm_eq_abs, sq_abs]
    calc ‖S2 / 2‖ * w ^ 2 * ‖τ / (T : ℂ) - 1‖ ≤ ‖S2 / 2‖ * w ^ 2 * (2 * K * T) := by gcongr
      _ ≤ ‖S2 / 2‖ * w ^ 2 * (2 * K * ρ) := by gcongr
      _ = _ := by ring
  have b3 : ‖c * ε‖ ≤ ‖c‖ * |w| * ρ := by
    rw [norm_mul, hεn]
    have : s * |w| ≤ ρ * |w| := mul_le_mul_of_nonneg_right hsρ.le (abs_nonneg w)
    nlinarith [norm_nonneg c]
  have b4 : ‖E‖ ≤ 3 * ρ := hE.trans (by linarith)
  have hsum : ‖S2 / 2‖ * w ^ 2 * 2 * K * ρ + ‖c‖ * |w| * ρ + 3 * ρ ≤ δ₂ / 8 := by
    have : ‖S2 / 2‖ * w ^ 2 * 2 * K * ρ + ‖c‖ * |w| * ρ + 3 * ρ ≤ M * ρ := by
      rw [hM]; nlinarith
    linarith
  calc ‖Rε / τ + S2 / 2 * (w : ℂ) ^ 2 * (τ / T - 1) - c * ε + E‖
      ≤ ‖Rε / τ‖ + ‖S2 / 2 * (w : ℂ) ^ 2 * (τ / T - 1)‖ + ‖c * ε‖ + ‖E‖ := by
        refine (norm_add_le _ _).trans ?_
        gcongr
        refine (norm_sub_le _ _).trans ?_
        gcongr
        exact norm_add_le _ _
    _ ≤ δ₂ / 8 + δ₂ / 8 := by linarith
    _ < δ₂ := by linarith

end MockTheta.N59
