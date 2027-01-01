module

public import MockTheta.N59E
public import MockTheta.N53L6
import Mathlib.Tactic

/-!
# v257 Theorem 286 (2), (3) and the whole theorem

Notation of `N59A.lean`–`N59E.lean`.

* `n59_Yp_neg`, `n59_up_neg`, `n59_S_conj`, `n59_fS_conj`: `Y₊(−θ) = conj Y₊(θ)`,
  `u₊(−θ) = conj u₊(θ)`, `S_{−θ}(ū) = conj S_θ(u)` at `u = u₊`, and
  `𝔖(−θ, c̄; τ̄) = conj 𝔖(θ, c; τ)` for `0 < θ < π`, `Re τ > 0`;
* `n59_h286_2`: **Theorem 286 (2)** for `|θ| < π`, the case `θ < 0` by conjugation;
* `n59_h286_3`: **Theorem 286 (3)**: for `|θ| < θ_c`, `H = 𝔖·(1 + o(1))` and `|H| → ∞`; for
  `|θ| = θ_c`, `C₁t^{−1/2} ≤ |H − 1/(1 − 2e^{iθ})| ≤ C₂t^{−1/2}` and `H` has no limit;
* `n59_h286`: **Theorem 286** (all three parts).
-/

@[expose] public section

open Complex Set Filter Topology MeasureTheory
open scoped Real ComplexConjugate

noncomputable section

namespace MockTheta.N59

open MockTheta.V189 MockTheta.N45 MockTheta.N50 MockTheta.N53 QSeries.Analytic

/-! ### Conjugation -/

lemma n59_h_neg (θ : ℝ) : n45_h (-θ) = conj (n45_h θ) := by
  rw [n45_h, n45_h, ← Complex.exp_conj]
  congr 1; simp [Complex.conj_ofReal]; rw [map_ofNat]; ring

/-- `Y₊(−θ) = conj Y₊(θ)`. -/
lemma n59_Yp_neg (θ : ℝ) : n45_Yp (-θ) = conj (n45_Yp θ) := by
  have hw : (4 + n45_h θ ^ 2).arg ≠ π := by
    intro h
    have hre : 0 < (4 + n45_h θ ^ 2).re := by
      rw [add_re, show n45_h θ ^ 2 = cexp (θ * I) by
        rw [n45_h, ← Complex.exp_nat_mul]; congr 1; push_cast; ring]
      rw [Complex.exp_ofReal_mul_I_re]; norm_num; linarith [Real.neg_one_le_cos θ]
    have := (abs_arg_lt_pi_div_two_iff (z := 4 + n45_h θ ^ 2)).2 (Or.inl hre)
    rw [h, abs_of_pos Real.pi_pos] at this; linarith [Real.pi_pos]
  have hs : n45_s (-θ) = conj (n45_s θ) := by
    rw [n45_s, n45_s, n59_h_neg, ← map_pow, ← map_ofNat (starRingEnd ℂ) 4, ← map_add,
      conj_cpow _ _ hw]
    congr 2
    all_goals first | rw [map_inv₀, map_ofNat] | (apply Complex.ext <;> simp)
  rw [n45_Yp, n45_Yp, n59_h_neg, hs]
  simp [map_mul, map_add, map_div₀]
  rw [map_ofNat]

/-- `Arg Y₊(θ) ≠ π` for `0 ≤ θ ≤ π`. -/
lemma n59_arg_ne {θ : ℝ} (h0 : 0 ≤ θ) (hπ : θ ≤ π) : arg (n45_Yp θ) ≠ π := by
  have := (n50_p347_arg h0 hπ).2.2.2.1
  intro h; rw [h] at this; linarith [Real.pi_pos]

/-- `u₊(−θ) = conj u₊(θ)` for `0 ≤ θ ≤ π`. -/
lemma n59_up_neg {θ : ℝ} (h0 : 0 ≤ θ) (hπ : θ ≤ π) :
    n50_p347_up (-θ) = conj (n50_p347_up θ) := by
  rw [n50_p347_up, n50_p347_up, n59_Yp_neg, log_conj _ (n59_arg_ne h0 hπ)]
  simp [map_div₀]
  rw [map_ofNat]

/-- `S_{−θ}(ū₊) = conj S_θ(u₊)` for `0 < θ < π`. -/
lemma n59_S_conj {θ : ℝ} (h0 : 0 < θ) (hπ : θ < π) :
    n50_p348_S (-θ) (conj (n50_p347_up θ)) = conj (n50_p348_S θ (n50_p347_up θ)) := by
  obtain ⟨hY0, ha1, -, ha3, -⟩ := n50_p347_arg h0.le hπ.le
  have he : cexp (-2 * n50_p347_up θ) = (n45_Yp θ)⁻¹ := by
    rw [n50_p347_up, show -2 * (Complex.log (n45_Yp θ) / 2) = -Complex.log (n45_Yp θ) by ring,
      Complex.exp_neg, Complex.exp_log hY0]
  have him : (-cexp (-2 * n50_p347_up θ)).im ≠ 0 := by
    rw [he, neg_im, inv_im, neg_div, neg_neg]
    have hYim : (n45_Yp θ).im ≠ 0 := by
      intro h
      have h1 : 0 < arg (n45_Yp θ) := by linarith
      have h2 : arg (n45_Yp θ) < π := by linarith [Real.pi_pos]
      rw [Complex.arg_lt_pi_iff] at h2
      rcases h2 with h2 | h2
      · have := Complex.arg_eq_zero_iff.2 ⟨h2, h⟩; linarith
      · exact h2 h
    exact div_ne_zero hYim (normSq_pos.2 hY0).ne'
  have hc : cexp (-2 * conj (n50_p347_up θ)) = conj (cexp (-2 * n50_p347_up θ)) := by
    rw [← Complex.exp_conj]; congr 1; rw [map_mul, map_neg, map_ofNat]
  rw [n50_p348_S, n50_p348_S, hc, ← map_neg, n53_l_Li2c_conj him]
  simp only [map_add, map_neg, map_pow, map_mul, map_div₀, conj_I, Complex.conj_ofReal,
    map_ofNat]
  push_cast; ring

/-- The argument of `π(Y₊ + 1)/(τ(Y₊ + 2))` is not `π`, for `0 ≤ θ ≤ π` and `Re τ > 0`. -/
lemma n59_arg_cpow_ne {θ : ℝ} (h0 : 0 ≤ θ) (hπ : θ ≤ π) {τ : ℂ} (hτ : 0 < τ.re) :
    arg (π * (n45_Yp θ + 1) / (τ * (n45_Yp θ + 2))) ≠ π := by
  have hpi := Real.pi_pos
  have hb := n59_b_ne h0 hπ
  have hτ0 : τ ≠ 0 := fun h ↦ by rw [h] at hτ; simp at hτ
  set w := (n59_b θ)⁻¹ with hw
  have hw0 : w ≠ 0 := inv_ne_zero hb
  have hwre : 0 < w.re := by
    rw [hw, inv_re]; exact div_pos (n59_b_re h0 hπ) (normSq_pos.2 hb)
  have hτi : 0 < (τ⁻¹).re := by rw [inv_re]; exact div_pos hτ (normSq_pos.2 hτ0)
  have e : π * (n45_Yp θ + 1) / (τ * (n45_Yp θ + 2)) = (π : ℂ) * (w * τ⁻¹) := by
    rw [hw, n59_b]
    have h1 := n59_Y1_ne h0 hπ
    have h2 := n59_Y2_ne h0 hπ
    field_simp
  rw [e, arg_real_mul _ hpi]
  have a1 := (abs_arg_lt_pi_div_two_iff (z := w)).2 (Or.inl hwre)
  have a2 := (abs_arg_lt_pi_div_two_iff (z := τ⁻¹)).2 (Or.inl hτi)
  rw [abs_lt] at a1 a2
  rw [arg_mul hw0 (inv_ne_zero hτ0) ⟨by linarith, by linarith⟩]
  intro h; linarith

/-- `𝔖(−θ, c̄; τ̄) = conj 𝔖(θ, c; τ)` for `0 < θ < π`, `Re τ > 0`. -/
lemma n59_fS_conj {θ : ℝ} (h0 : 0 < θ) (hπ : θ < π) (c : ℂ) {τ : ℂ} (hτ : 0 < τ.re) :
    n59_fS (-θ) (conj c) (conj τ) = conj (n59_fS θ c τ) := by
  rw [n59_fS, n59_fS, n59_Yp_neg, n59_up_neg h0.le hπ.le, n59_S_conj h0 hπ]
  simp only [map_mul, ← Complex.exp_conj, map_neg, map_div₀]
  congr 2
  · have hh : conj (1 / 2 : ℂ) = 1 / 2 := by rw [map_div₀, map_one, map_ofNat]
    have h := conj_cpow _ (1 / 2 : ℂ) (n59_arg_cpow_ne h0.le hπ.le hτ)
    rw [hh] at h
    rw [← h]
    congr 1
    simp only [map_mul, map_add, map_div₀, Complex.conj_ofReal, map_one]
    try rw [map_ofNat]
  all_goals rfl

/-- `τ ↦ τ̄` maps `𝓝[𝒯_K] 0` to itself. -/
lemma n59_conj_map (K : ℝ) :
    Tendsto (fun τ : ℂ ↦ conj τ) (𝓝[n53_h_T K] 0) (𝓝[n53_h_T K] 0) := by
  refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
  · have := (Complex.continuous_conj.tendsto 0).mono_left
      (nhdsWithin_le_nhds (s := n53_h_T K))
    simpa using this
  · filter_upwards [self_mem_nhdsWithin] with τ hτ using n53_h_conj_T.2 hτ

/-! ### Theorem 286 (2) -/

/-- **Theorem 286 (2)**: for `|θ| < π`,
`H(θ, c; τ) = 1/(1 − 2e^{iθ}) + 𝔖(θ, c; τ)·(1 + o(1)) + o(1)` as `τ → 0` in `𝒯_K`.

Scope: as stated, for every `K ≥ 0`, `c ∈ ℂ`; `𝔖 = n59_fS θ c τ` with `Y₊ = n45_Yp θ` (for `θ < 0`
this is the conjugate of `Y₊(−θ)`, `n59_Yp_neg`), `u₊ = ½·Log Y₊`, `S_θ = n50_p348_S θ` and the
principal root; the `o(1)` terms are functions `ε₁, ε₂ → 0` along `𝓝[𝒯_K] 0`.

[formalises: v257 Theorem 286 (2)] -/
theorem n59_h286_2 {K : ℝ} (hK : 0 ≤ K) (c : ℂ) {θ : ℝ} (hθ : |θ| < π) :
    ∃ ε₁ ε₂ : ℂ → ℂ, Tendsto ε₁ (𝓝[n53_h_T K] 0) (𝓝 0) ∧
      Tendsto ε₂ (𝓝[n53_h_T K] 0) (𝓝 0) ∧
      ∀ᶠ τ in 𝓝[n53_h_T K] (0 : ℂ),
        n53_h_H θ c τ = 1 / (1 - 2 * cexp (θ * I)) + n59_fS θ c τ * (1 + ε₁ τ) + ε₂ τ := by
  rcases le_or_gt 0 θ with h0 | h0
  · exact n59_h286_2_nonneg hK c h0 (by rw [abs_of_nonneg h0] at hθ; exact hθ)
  rw [abs_of_neg h0] at hθ
  obtain ⟨ε₁, ε₂, h1, h2, h3⟩ := n59_h286_2_nonneg hK (conj c) (by linarith : 0 ≤ -θ) hθ
  have hm := n59_conj_map K
  refine ⟨fun τ ↦ conj (ε₁ (conj τ)), fun τ ↦ conj (ε₂ (conj τ)), ?_, ?_, ?_⟩
  · have := (Complex.continuous_conj.tendsto _).comp (h1.comp hm)
    rw [map_zero] at this; exact this
  · have := (Complex.continuous_conj.tendsto _).comp (h2.comp hm)
    rw [map_zero] at this; exact this
  · filter_upwards [hm.eventually h3, n53_h_ev_T K] with τ h hT
    rw [n53_h_H_conj θ c τ, h]
    have hτ : 0 < (conj τ).re := by simpa using hT.1
    have hfs := n59_fS_conj (by linarith : 0 < -θ) hθ (conj c) hτ
    rw [neg_neg, Complex.conj_conj, Complex.conj_conj] at hfs
    rw [map_add, map_add, map_mul, ← hfs, map_add, map_one, map_div₀, map_one, map_sub, map_one,
      map_mul, map_ofNat, ← Complex.exp_conj]
    congr 4
    simp [Complex.conj_ofReal]

/-! ### Theorem 286 (3) -/

/-- `|𝔖(θ, c; τ)| = |𝔖(|θ|, c'; τ')|` with `c' ∈ {c, c̄}`, `τ' ∈ {τ, τ̄}`: the size estimate of
`n59_fS_norm` holds for all `|θ| < π`, with `σ(|θ|)`. -/
theorem n59_fS_norm_abs {K : ℝ} (c : ℂ) {θ : ℝ} (hθ : |θ| < π) :
    ∃ C : ℝ, 0 < ‖n59_b |θ|‖ ∧ ∀ τ ∈ n53_h_T K,
      Real.exp (-C) * Real.sqrt (π / (‖n59_b |θ|‖ * ‖τ‖)) *
          Real.exp (n50_p347_sigma |θ| / ‖τ‖) ≤ ‖n59_fS θ c τ‖ ∧
      ‖n59_fS θ c τ‖ ≤
        Real.exp C * Real.sqrt (π / (‖n59_b |θ|‖ * ‖τ‖)) * Real.exp (n50_p347_sigma |θ| / ‖τ‖) := by
  rcases le_or_gt 0 θ with h0 | h0
  · rw [abs_of_nonneg h0] at hθ ⊢
    obtain ⟨C, hC⟩ := n59_fS_norm (K := K) c h0 hθ.le
    exact ⟨C, norm_pos_iff.2 (n59_b_ne h0 hθ.le), hC⟩
  · rw [abs_of_neg h0] at hθ ⊢
    obtain ⟨C, hC⟩ := n59_fS_norm (K := K) (conj c) (by linarith : 0 ≤ -θ) hθ.le
    refine ⟨C, norm_pos_iff.2 (n59_b_ne (by linarith) hθ.le), fun τ hT ↦ ?_⟩
    have hT' : conj τ ∈ n53_h_T K := n53_h_conj_T.2 hT
    have hfs := n59_fS_conj (by linarith : 0 < -θ) hθ (conj c) (τ := conj τ)
      (by simpa using hT.1)
    rw [neg_neg, Complex.conj_conj, Complex.conj_conj] at hfs
    have hn : ‖n59_fS θ c τ‖ = ‖n59_fS (-θ) (conj c) (conj τ)‖ := by
      rw [hfs, Complex.norm_conj]
    rw [hn]
    have := hC (conj τ) hT'
    rwa [Complex.norm_conj] at this

/-- The filter `𝓝[𝒯_K] 0` is nontrivial (it contains the positive reals near `0`). -/
lemma n59_neBot {K : ℝ} (hK : 0 ≤ K) : (𝓝[n53_h_T K] (0 : ℂ)).NeBot := by
  have h : Tendsto (fun ε : ℝ ↦ (ε : ℂ)) (𝓝[>] 0) (𝓝[n53_h_T K] 0) := by
    refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
    · have := (continuous_ofReal.tendsto (0 : ℝ)).mono_left (nhdsWithin_le_nhds (s := Ioi 0))
      simpa using this
    · filter_upwards [self_mem_nhdsWithin] with ε hε
      exact ⟨by simpa using hε, by simp; positivity⟩
  exact h.neBot

/-- **Theorem 286 (3)**: if `|θ| < θ_c`, then `H = 𝔖·(1 + o(1))` and `|H| → ∞`; if `|θ| = θ_c`,
then `|H − 1/(1 − 2e^{iθ})| ≍ |τ|^{−1/2}` and `H` has no limit.

Scope: as stated, for every `K ≥ 0`, `c ∈ ℂ`; `θ_c = n53_h_thetac`; "`≍`" is two-sided bounds
`C₁|τ|^{−1/2} ≤ · ≤ C₂|τ|^{−1/2}` with `C₁, C₂ > 0`, eventually; "no limit" is: no `L ∈ ℂ` with
`H → L`.

[formalises: v257 Theorem 286 (3)] -/
theorem n59_h286_3 {K : ℝ} (hK : 0 ≤ K) (c : ℂ) :
    (∀ θ : ℝ, |θ| < n53_h_thetac →
      (∃ ε : ℂ → ℂ, Tendsto ε (𝓝[n53_h_T K] 0) (𝓝 0) ∧
        ∀ᶠ τ in 𝓝[n53_h_T K] (0 : ℂ), n53_h_H θ c τ = n59_fS θ c τ * (1 + ε τ)) ∧
      Tendsto (fun τ ↦ ‖n53_h_H θ c τ‖) (𝓝[n53_h_T K] 0) atTop) ∧
    (∀ θ : ℝ, |θ| = n53_h_thetac →
      (∃ C₁ C₂ : ℝ, 0 < C₁ ∧ 0 < C₂ ∧ ∀ᶠ τ in 𝓝[n53_h_T K] (0 : ℂ),
        C₁ / Real.sqrt ‖τ‖ ≤ ‖n53_h_H θ c τ - 1 / (1 - 2 * cexp (θ * I))‖ ∧
        ‖n53_h_H θ c τ - 1 / (1 - 2 * cexp (θ * I))‖ ≤ C₂ / Real.sqrt ‖τ‖) ∧
      ¬ ∃ L : ℂ, Tendsto (fun τ ↦ n53_h_H θ c τ) (𝓝[n53_h_T K] 0) (𝓝 L)) := by
  have hpi := Real.pi_pos
  obtain ⟨⟨hc0, hcπ⟩, hσc, hpos, -⟩ := n53_h_thetac_spec
  have := n59_neBot hK
  constructor
  · intro θ hθ
    have hθπ : |θ| < π := by linarith
    obtain ⟨ε₁, ε₂, h1, h2, h3⟩ := n59_h286_2 hK c hθπ
    obtain ⟨C, hb, hC⟩ := n59_fS_norm_abs (K := K) c hθπ
    have hσ : 0 < n50_p347_sigma |θ| := hpos |θ| ⟨abs_nonneg θ, by linarith⟩ hθ
    -- `|𝔖| → ∞`
    have hinf : Tendsto (fun τ ↦ ‖n59_fS θ c τ‖) (𝓝[n53_h_T K] 0) atTop := by
      have hl := (Real.tendsto_exp_atTop.comp (n53_h_tendsto_inv K hσ)).const_mul_atTop
        (by positivity : 0 < Real.exp (-C) * Real.sqrt (π / ‖n59_b |θ|‖))
      refine tendsto_atTop_mono' _ ?_ hl
      filter_upwards [n53_h_ev_T K, n53_h_ev_small K one_pos] with τ hT h1
      have ht := n53_h_norm_pos hT
      refine le_trans ?_ (hC τ hT).1
      simp only [Function.comp_apply]
      gcongr
      nlinarith
    set G : ℂ := 1 / (1 - 2 * cexp (θ * I))
    set ε : ℂ → ℂ := fun τ ↦ ε₁ τ + (G + ε₂ τ) / n59_fS θ c τ with hε
    have hε0 : Tendsto ε (𝓝[n53_h_T K] 0) (𝓝 0) := by
      have hq : Tendsto (fun τ ↦ (G + ε₂ τ) / n59_fS θ c τ) (𝓝[n53_h_T K] 0) (𝓝 0) := by
        have hb2 : ∀ᶠ τ in 𝓝[n53_h_T K] (0 : ℂ), ‖G + ε₂ τ‖ ≤ ‖G‖ + 1 := by
          filter_upwards [h2.norm.eventually (gt_mem_nhds (by norm_num : ‖(0 : ℂ)‖ < 1))] with τ h
          exact (norm_add_le _ _).trans (by linarith)
        refine squeeze_zero_norm' ?_ (hinf.const_div_atTop (‖G‖ + 1))
        filter_upwards [hb2] with τ h
        rw [norm_div]; gcongr
      have := h1.add hq; rwa [add_zero] at this
    have hfs0 : ∀ᶠ τ in 𝓝[n53_h_T K] (0 : ℂ), n59_fS θ c τ ≠ 0 := by
      filter_upwards [hinf.eventually_gt_atTop 0] with τ h
      exact norm_pos_iff.1 h
    refine ⟨⟨ε, hε0, ?_⟩, ?_⟩
    · filter_upwards [h3, hfs0] with τ h hne
      rw [h, hε]; field_simp; ring
    · -- `|H| ≥ |𝔖|/2`
      have hH : ∀ᶠ τ in 𝓝[n53_h_T K] (0 : ℂ), ‖n59_fS θ c τ‖ / 2 ≤ ‖n53_h_H θ c τ‖ := by
        filter_upwards [h3, hfs0, hε0.norm.eventually (gt_mem_nhds (by norm_num :
          ‖(0 : ℂ)‖ < 1 / 2))] with τ h hne hsm
        have e : n53_h_H θ c τ = n59_fS θ c τ * (1 + ε τ) := by
          rw [h, hε]; field_simp; ring
        rw [e, norm_mul]
        have : 1 / 2 ≤ ‖1 + ε τ‖ := by
          have := norm_sub_norm_le (1 : ℂ) (-ε τ)
          rw [sub_neg_eq_add, norm_one, norm_neg] at this
          linarith
        nlinarith [norm_nonneg (n59_fS θ c τ)]
      exact tendsto_atTop_mono' _ hH (hinf.atTop_div_const (by norm_num))
  · intro θ hθ
    have hθπ : |θ| < π := by linarith
    obtain ⟨ε₁, ε₂, h1, h2, h3⟩ := n59_h286_2 hK c hθπ
    obtain ⟨C, hb, hC⟩ := n59_fS_norm_abs (K := K) c hθπ
    rw [hθ, hσc] at hC
    rw [hθ] at hb
    simp only [zero_div, Real.exp_zero, mul_one] at hC
    set G : ℂ := 1 / (1 - 2 * cexp (θ * I))
    set a : ℝ := Real.sqrt (π / ‖n59_b n53_h_thetac‖) with ha
    have ha0 : 0 < a := Real.sqrt_pos.2 (by positivity)
    have hsq : ∀ τ : ℂ, 0 < ‖τ‖ →
        Real.sqrt (π / (‖n59_b n53_h_thetac‖ * ‖τ‖)) = a / Real.sqrt ‖τ‖ := fun τ ht ↦ by
      rw [ha, ← Real.sqrt_div' _ ht.le, div_div]
    set C₁ : ℝ := Real.exp (-C) * a / 4 with hC₁
    set C₂ : ℝ := 2 * Real.exp C * a + 1 with hC₂
    have hC₁0 : 0 < C₁ := by positivity
    have hbounds : ∀ᶠ τ in 𝓝[n53_h_T K] (0 : ℂ),
        C₁ / Real.sqrt ‖τ‖ ≤ ‖n53_h_H θ c τ - G‖ ∧ ‖n53_h_H θ c τ - G‖ ≤ C₂ / Real.sqrt ‖τ‖ := by
      have hε : (0 : ℝ) < min 1 (C₁ ^ 2) := by positivity
      filter_upwards [h3, n53_h_ev_T K, h1.norm.eventually (gt_mem_nhds (by norm_num :
        ‖(0 : ℂ)‖ < 1 / 2)), h2.norm.eventually (gt_mem_nhds (by norm_num : ‖(0 : ℂ)‖ < 1)),
        n53_h_ev_small K hε] with τ h hT he1 he2 hsm
      have ht := n53_h_norm_pos hT
      have hs0 : 0 < Real.sqrt ‖τ‖ := Real.sqrt_pos.2 ht
      have hs1 : Real.sqrt ‖τ‖ ≤ 1 := by
        rw [Real.sqrt_le_one]; exact (hsm.trans_le (min_le_left _ _)).le
      have hsC : Real.sqrt ‖τ‖ ≤ C₁ := by
        rw [Real.sqrt_le_left hC₁0.le]; exact (hsm.trans_le (min_le_right _ _)).le
      obtain ⟨hlo, hup⟩ := hC τ hT
      rw [hsq τ ht] at hlo hup
      have e : n53_h_H θ c τ - G = n59_fS θ c τ * (1 + ε₁ τ) + ε₂ τ := by rw [h]; ring
      rw [e]
      have hn1 : 1 / 2 ≤ ‖1 + ε₁ τ‖ := by
        have := norm_sub_norm_le (1 : ℂ) (-ε₁ τ)
        rw [sub_neg_eq_add, norm_one, norm_neg] at this
        linarith
      have hn2 : ‖1 + ε₁ τ‖ ≤ 2 := (norm_add_le _ _).trans (by rw [norm_one]; linarith)
      have hS := norm_nonneg (n59_fS θ c τ)
      constructor
      · have h4 := norm_sub_norm_le (n59_fS θ c τ * (1 + ε₁ τ)) (-ε₂ τ)
        rw [sub_neg_eq_add, norm_neg, norm_mul] at h4
        have h5 : Real.exp (-C) * (a / Real.sqrt ‖τ‖) / 2 ≤
            ‖n59_fS θ c τ‖ * ‖1 + ε₁ τ‖ := by nlinarith
        have h6 : Real.exp (-C) * (a / Real.sqrt ‖τ‖) = 4 * (C₁ / Real.sqrt ‖τ‖) := by
          rw [hC₁]; field_simp
        have h7 : 1 ≤ C₁ / Real.sqrt ‖τ‖ := by rw [le_div_iff₀ hs0]; linarith
        nlinarith
      · refine (norm_add_le _ _).trans ?_
        rw [norm_mul]
        have h8 : ‖n59_fS θ c τ‖ * ‖1 + ε₁ τ‖ ≤ Real.exp C * (a / Real.sqrt ‖τ‖) * 2 :=
          mul_le_mul hup hn2 (norm_nonneg _) (by positivity)
        have h9 : 1 ≤ 1 / Real.sqrt ‖τ‖ := by rw [le_div_iff₀ hs0]; linarith
        have h10 : C₂ / Real.sqrt ‖τ‖ = 2 * Real.exp C * (a / Real.sqrt ‖τ‖) +
            1 / Real.sqrt ‖τ‖ := by rw [hC₂]; field_simp
        rw [h10]; linarith
    refine ⟨⟨C₁, C₂, hC₁0, by positivity, hbounds⟩, ?_⟩
    rintro ⟨L, hL⟩
    -- `|H − G|` is bounded, but `≥ C₁/√t → ∞`
    have hbd : ∀ᶠ τ in 𝓝[n53_h_T K] (0 : ℂ), ‖n53_h_H θ c τ - G‖ ≤ ‖L - G‖ + 1 := by
      filter_upwards [(hL.sub_const G).norm.eventually (gt_mem_nhds (lt_add_one ‖L - G‖))]
        with τ h using h.le
    have hinf : Tendsto (fun τ : ℂ ↦ C₁ / Real.sqrt ‖τ‖) (𝓝[n53_h_T K] 0) atTop := by
      have := (tendsto_inv_nhdsGT_zero.comp (n59_tendsto_sqrt K)).const_mul_atTop hC₁0
      exact this.congr fun τ ↦ by simp [div_eq_mul_inv]
    obtain ⟨τ, h1, h2⟩ := ((hinf.eventually_gt_atTop (‖L - G‖ + 1)).and
      (hbounds.and hbd)).exists
    linarith [h2.1.1, h2.2]

/-! ### Theorem 286 -/

/-- **Theorem 286**: as `τ → 0` in `𝒯_K`: (1) `H → 1/(1 − 2e^{iθ})` for `θ_c < |θ| ≤ π`;
(2) `H = 1/(1 − 2e^{iθ}) + 𝔖·(1 + o(1)) + o(1)` for `|θ| < π`; (3) for `|θ| < θ_c`,
`H = 𝔖·(1 + o(1))` and `|H| → ∞`, and for `|θ| = θ_c`, `|H − 1/(1 − 2e^{iθ})| ≍ |τ|^{−1/2}` and
`H` has no limit.

Scope: the conjunction of `N53.n53_h286_1` (part 1), `n59_h286_2` (part 2) and `n59_h286_3`
(part 3), for every `K ≥ 0` and `c ∈ ℂ`; notation and the forms of `o(1)` and `≍` as there.

[formalises: v257 Theorem 286] -/
theorem n59_h286 {K : ℝ} (hK : 0 ≤ K) (c : ℂ) :
    (∀ θ : ℝ, n53_h_thetac < |θ| → |θ| ≤ π →
      Tendsto (fun τ ↦ n53_h_H θ c τ) (𝓝[n53_h_T K] 0) (𝓝 (1 / (1 - 2 * cexp (θ * I))))) ∧
    (∀ θ : ℝ, |θ| < π → ∃ ε₁ ε₂ : ℂ → ℂ, Tendsto ε₁ (𝓝[n53_h_T K] 0) (𝓝 0) ∧
      Tendsto ε₂ (𝓝[n53_h_T K] 0) (𝓝 0) ∧
      ∀ᶠ τ in 𝓝[n53_h_T K] (0 : ℂ),
        n53_h_H θ c τ = 1 / (1 - 2 * cexp (θ * I)) + n59_fS θ c τ * (1 + ε₁ τ) + ε₂ τ) ∧
    ((∀ θ : ℝ, |θ| < n53_h_thetac →
      (∃ ε : ℂ → ℂ, Tendsto ε (𝓝[n53_h_T K] 0) (𝓝 0) ∧
        ∀ᶠ τ in 𝓝[n53_h_T K] (0 : ℂ), n53_h_H θ c τ = n59_fS θ c τ * (1 + ε τ)) ∧
      Tendsto (fun τ ↦ ‖n53_h_H θ c τ‖) (𝓝[n53_h_T K] 0) atTop) ∧
    (∀ θ : ℝ, |θ| = n53_h_thetac →
      (∃ C₁ C₂ : ℝ, 0 < C₁ ∧ 0 < C₂ ∧ ∀ᶠ τ in 𝓝[n53_h_T K] (0 : ℂ),
        C₁ / Real.sqrt ‖τ‖ ≤ ‖n53_h_H θ c τ - 1 / (1 - 2 * cexp (θ * I))‖ ∧
        ‖n53_h_H θ c τ - 1 / (1 - 2 * cexp (θ * I))‖ ≤ C₂ / Real.sqrt ‖τ‖) ∧
      ¬ ∃ L : ℂ, Tendsto (fun τ ↦ n53_h_H θ c τ) (𝓝[n53_h_T K] 0) (𝓝 L))) :=
  ⟨fun θ h1 h2 ↦ n53_h286_1 hK c h1 h2, fun θ h ↦ n59_h286_2 hK c h, n59_h286_3 hK c⟩

end MockTheta.N59
