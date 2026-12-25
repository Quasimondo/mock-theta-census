module

public import MockTheta.N71BBi
public import MockTheta.N71BDeriv
import Mathlib.Tactic

/-!
# v212 Lemma P248, v212 Lemma P250 (a), v218 Lemma P269 (a)

The tagged statements, from `N71BZeros` (certified bounds of `|f_i|`), `N71BAnalytic`,
`N71BDeriv`, `N71BMorse` (the inverse `u` with `ρ_G = 0.3855`) and `N71BBi` (`𝔟_i`).
-/

@[expose] public section

open Complex Set Metric Filter Topology

noncomputable section

namespace MockTheta.N71

/-! ### Smaller `ρ_G` -/

/-- The Morse inverse `n71_b_U` restricted to `|𝗌|²/2 < ρ`, `0 < ρ ≤ 0.3855`. -/
def n71_b_Mr (ρ : ℝ) (_h0 : 0 < ρ) (h1 : ρ ≤ 0.3855) : n71_MorseInv ρ where
  u := n71_b_M.u
  diff := n71_b_M.diff.mono (ball_subset_ball (Real.sqrt_le_sqrt (by linarith)))
  mapsTo := n71_b_M.mapsTo.mono_left (ball_subset_ball (Real.sqrt_le_sqrt (by linarith)))
  eq := fun s hs ↦ n71_b_M.eq s (ball_subset_ball (Real.sqrt_le_sqrt (by linarith)) hs)
  zero := n71_b_M.zero
  deriv_zero := n71_b_M.deriv_zero
  surj := fun w hw hf ↦ by
    obtain ⟨s, hs, rfl⟩ := n71_b_M.surj w hw (by linarith)
    refine ⟨s, ?_, rfl⟩
    rw [n71_b_M.eq s hs, norm_div, norm_pow] at hf
    rw [mem_ball_zero_iff, Real.lt_sqrt (norm_nonneg _)]
    norm_num at hf; linarith

lemma n71_b_cc_val : V211.cc = ((√(√3 / 2) : ℝ) : ℂ) * cexp (((Real.pi / 12 : ℝ) : ℂ) * I) :=
  N48.n48_fcc_eq

/-! ### Lemma P248 -/

/-- **Lemma P248 (a)** of v212.

Scope: `f_i = A₁ − Φ_i` (`n71_fi`, with the continuation `Li2c` of `Li₂`), `Ḡ_i = n71_b_Gbar`,
`G_i = n71_Gi`; the neighbourhood of `Ḡ_i` is the strip `−π/2 < Re u < 3π/2`. The bound on the
boundary is `|f_i| ≥ 0.3856` (stronger than `> 0.30`), certified in ball arithmetic
(`N71BEdgeL`, `N71BEdgeO`); "the only zero in `G_i`" is proved on `Ḡ_i` (`N71BTree0`–`3` and the
disc `|u − x₀| ≤ 0.86`); "double zero" is `f_i′(x₀) = 0`, `f_i″(x₀) = (3 + √3·i)/4 ≠ 0`.

[formalises: v212 Lemma P248 (a)] -/
theorem n71_b_P248_a :
    (n71_b_Gbar ⊆ n71_b_strip ∧ IsOpen n71_b_strip ∧ DifferentiableOn ℂ n71_fi n71_b_strip) ∧
    (∀ u ∈ n71_b_Gbar, ‖n71_b_fD u‖ ≤ 6) ∧
    (∀ u ∈ n71_b_Gbar, u ∉ n71_Gi → 0.30 < ‖n71_fi u‖) ∧
    (∀ u ∈ n71_b_Gbar, n71_fi u = 0 ↔ u = n71_b_x0) ∧
    (∀ u ∈ n71_b_strip, HasDerivAt n71_fi (n71_b_fD u) u) ∧ n71_b_fD n71_b_x0 = 0 ∧
    HasDerivAt n71_b_fD ((3 + (√3 : ℝ) * I) / 4) n71_b_x0 ∧ (3 + (√3 : ℝ) * I) / 4 ≠ 0 := by
  refine ⟨⟨fun _ hu ↦ n71_b_Gbar_strip hu, n71_b_isOpen_strip, n71_b_differentiableOn_fi⟩,
    fun _ hu ↦ n71_b_norm_fD_le hu, fun _ hu hG ↦ ?_, fun _ hu ↦ n71_b_zero_iff hu,
    fun _ hu ↦ n71_b_hasDerivAt_fi hu, n71_b_fD_zero_x0, n71_b_f2_x0, ?_⟩
  · linarith [n71_b_bdry hu hG]
  · rw [← V211.F2_zero, ← V211.cc_sq]; exact pow_ne_zero 2 V211.cc_ne

/-- **Lemma P248 (b)** of v212, for every `0 < ρ_G ≤ 0.3855` (v212: `ρ_G = 0.30`).

Scope: `σ = n71_b_sg` is holomorphic on `G_i` with `σ²/2 = f_i`, `σ(x₀) = 0`,
`σ′(x₀) = (√3/2)^{1/2}e^{iπ/12}`; the subdomain is `E_ρ = {w ∈ G_i : |f_i(w)| < ρ}`, which `σ`
maps one-to-one onto `|𝗌| < (2ρ)^{1/2}`; the inverse is `M.u` of `M : n71_MorseInv ρ` (holomorphic,
values in `G_i`, `f_i(u(𝗌)) = 𝗌²/2`, that is `Φ_i(u(𝗌)) = A₁ − 𝗌²/2`), and `u(σ(w)) = w` on `E_ρ`.
The proof is not the argument principle of the text but a covering-space argument
(`QSeries.Analytic.pli_exists_inverse_conn`) with the connectedness of `E_ρ` from the maximum
principle for `1/f_i`.

[formalises: v212 Lemma P248 (b)] -/
theorem n71_b_P248_b {ρ : ℝ} (h0 : 0 < ρ) (h1 : ρ ≤ 0.3855) :
    ∃ σ : ℂ → ℂ, DifferentiableOn ℂ σ n71_Gi ∧ (∀ w, σ w ^ 2 / 2 = n71_fi w) ∧
      σ n71_b_x0 = 0 ∧
      HasDerivAt σ (((√(√3 / 2) : ℝ) : ℂ) * cexp (((Real.pi / 12 : ℝ) : ℂ) * I)) n71_b_x0 ∧
      ∃ M : n71_MorseInv ρ,
        InjOn σ {w | w ∈ n71_Gi ∧ ‖n71_fi w‖ < ρ} ∧
        σ '' {w | w ∈ n71_Gi ∧ ‖n71_fi w‖ < ρ} = ball 0 (√(2 * ρ)) ∧
        (∀ s ∈ ball (0 : ℂ) (√(2 * ρ)), σ (M.u s) = s ∧ V189.PhiIc (M.u s) = V211.A1 - s ^ 2 / 2) ∧
        ∀ w ∈ n71_Gi, ‖n71_fi w‖ < ρ → M.u (σ w) = w := by
  have hsub : ∀ {w}, w ∈ n71_Gi → ‖n71_fi w‖ < ρ → w ∈ n71_b_E := fun hw hf ↦
    ⟨hw, by simp only [mem_preimage, mem_Iio, n71_b_rho]; linarith⟩
  have hleft : ∀ w ∈ n71_Gi, ‖n71_fi w‖ < ρ → n71_b_U (n71_b_sg w) = w := fun w hw hf ↦
    n71_b_U_left (hsub hw hf)
  have hright : ∀ s ∈ ball (0 : ℂ) (√(2 * ρ)), n71_b_sg (n71_b_U s) = s := fun s hs ↦
    n71_b_inverse.choose_spec.2.2.1 s (ball_subset_ball (Real.sqrt_le_sqrt (by
      simp only [n71_b_rho]; linarith)) hs)
  set M := n71_b_Mr ρ h0 h1
  refine ⟨n71_b_sg, n71_b_sg_diff, fun w ↦ by rw [n71_b_sg_sq]; ring, n71_b_sg_x0,
    n71_b_cc_val ▸ n71_b_sg_d0, M, ?_, ?_, fun s hs ↦ ⟨hright s hs, ?_⟩,
    fun w hw hf ↦ hleft w hw hf⟩
  · intro a ha b hb e
    rw [← hleft a ha.1 ha.2, ← hleft b hb.1 hb.2, e]
  · ext s
    constructor
    · rintro ⟨w, ⟨hw, hf⟩, rfl⟩
      rw [mem_ball_zero_iff, ← Real.sqrt_sq (norm_nonneg _), n71_b_sg_norm]
      exact Real.sqrt_lt_sqrt (by positivity) (by linarith)
    · intro hs
      refine ⟨M.u s, ⟨M.mapsTo hs, ?_⟩, hright s hs⟩
      rw [M.eq s hs, norm_div, norm_pow]
      have := (Real.lt_sqrt (norm_nonneg _)).1 (mem_ball_zero_iff.1 hs)
      norm_num; linarith
  · have := M.eq s hs
    simp only [n71_fi] at this
    linear_combination -this

/-- **Lemma P248 (c)** of v212, first sentence, with `0.1507` in place of `0.1508`.

Scope: `|u + π/2| ≥ 0.1507` on `Ḡ_i` (`n71_b_Gbar`). The text has `0.1508` from
`π/2 − 1.42 > 0.1508`, but `π/2 − 1.42 = 0.15079…` and the point `u = −1.42` of `Ḡ_i` has
`|u + π/2| < 0.1508`, so the bound with `0.1508` is false (`n71_b_P248_c_sharp`). The second
sentence (analyticity and boundedness of `ρ̂_i`, `E_i` on `Ḡ_i × {|s| ≤ 0.4}`) is not formalised.

[formalises: v212 Lemma P248 (c)] -/
theorem n71_b_P248_c {u : ℂ} (hu : u ∈ n71_b_Gbar) : 0.1507 ≤ ‖u + (Real.pi : ℂ) / 2‖ := by
  have hpi := Real.pi_gt_d6
  refine le_trans ?_ (re_le_norm _)
  simp only [add_re, div_ofNat_re, ofReal_re]
  linarith [hu.1]

/-- The constant `0.1508` of Lemma P248 (c) is not attained: `u = −1.42 ∈ Ḡ_i` has
`|u + π/2| < 0.1508`. -/
theorem n71_b_P248_c_sharp : ((-1.42 : ℝ) : ℂ) ∈ n71_b_Gbar ∧
    ‖((-1.42 : ℝ) : ℂ) + (Real.pi : ℂ) / 2‖ < 0.1508 := by
  have hpi := Real.pi_lt_d6
  refine ⟨⟨by simp, by simp; norm_num, by simp; norm_num, by simp; norm_num⟩, ?_⟩
  have e : ((-1.42 : ℝ) : ℂ) + (Real.pi : ℂ) / 2 = ((-1.42 + Real.pi / 2 : ℝ) : ℂ) := by
    push_cast; ring
  rw [e, Complex.norm_real, Real.norm_eq_abs, abs_lt]
  constructor <;> linarith [Real.pi_gt_three]

/-! ### Lemma P269 (a) of v218 -/

/-- **Lemma P269 (a)** of v218.

Scope: `|f_i| ≥ 0.3855` on `∂G_i = Ḡ_i ∖ G_i` (proved: `≥ 0.3856`, in ball arithmetic); in place
of the winding number `2`, the statement it is used for: `x₀` is the only zero of `f_i` in
`Ḡ_i`. Lemma P248 with `ρ_G = 0.3855` is `n71_b_M : n71_MorseInv 0.3855` (and `n71_b_P248_b`).
`𝔟_i = e^{−iπ/4}·bB(u + π/2)` (`n71_e_bM`) is holomorphic on `|ξ| < 0.3855` and bounded on
`|ξ| ≤ 0.385`, for every `M : n71_MorseInv 0.3855`; all of them give the same `𝔟_i` there, and
`𝔟_i` is the function `V211.saddleY.bd.b` of v212 on `|ξ| < 0.245`.

[formalises: v218 Lemma P269 (a)] -/
theorem n71_b_P269_a :
    (∀ u ∈ n71_b_Gbar, u ∉ n71_Gi → 0.3855 ≤ ‖n71_fi u‖) ∧
    (∀ u ∈ n71_b_Gbar, n71_fi u = 0 ↔ u = n71_b_x0) ∧ Nonempty (n71_MorseInv 0.3855) ∧
    ∀ M : n71_MorseInv 0.3855, DifferentiableOn ℂ (n71_e_bM M) (ball 0 0.3855) ∧
      (∃ K, ∀ ξ ∈ closedBall (0 : ℂ) 0.385, ‖n71_e_bM M ξ‖ ≤ K) ∧
      (∀ ξ : ℂ, ‖ξ‖ < 0.3855 → n71_e_bM M ξ = n71_e_bM n71_b_M ξ) ∧
      ∀ ξ : ℂ, ‖ξ‖ < 0.245 → n71_e_bM M ξ = V211.saddleY.bd.b ξ := by
  refine ⟨fun u hu hG ↦ by linarith [n71_b_bdry hu hG], fun _ hu ↦ n71_b_zero_iff hu,
    ⟨n71_b_M⟩, fun M ↦ ⟨n71_b_bM_diff M (by norm_num) le_rfl, n71_b_bM_bdd M,
    fun ξ hξ ↦ n71_b_bM_eq M hξ, fun ξ hξ ↦ ?_⟩⟩
  rw [n71_b_bM_eq M (by linarith), n71_b_eq_saddleY hξ]

/-! ### Lemma P250 (a) and the `BD` structures -/

/-- **Lemma P250 (a)** of v212.

Scope: for every Morse inverse `M : n71_MorseInv 0.30` (Lemma P248 (b), `ρ_G = 0.30`),
`𝔟_i = e^{−iπ/4}·bB(u + π/2)` (`n71_e_bM M`) is holomorphic on `|σ| < 0.30` and bounded on
`|σ| ≤ ρ_i = 0.28`.

[formalises: v212 Lemma P250 (a)] -/
theorem n71_b_P250_a (M : n71_MorseInv 0.30) :
    DifferentiableOn ℂ (n71_e_bM M) (ball 0 0.30) ∧
      ∃ K, ∀ σ ∈ closedBall (0 : ℂ) 0.28, ‖n71_e_bM M σ‖ ≤ K := by
  have hd := n71_b_bM_diff M (by norm_num) (by norm_num)
  refine ⟨hd, ?_⟩
  obtain ⟨K, hK⟩ := (isCompact_closedBall (0 : ℂ) 0.28).exists_bound_of_continuousOn
    (hd.continuousOn.mono (closedBall_subset_ball (by norm_num)))
  exact ⟨K, hK⟩

/-- `𝔟_i` as a `BD` with `σ₁ = s1`, radius `ρ < 0.3855`. -/
def n71_b_BD (s1 ρ : ℝ) (h1 : 0 < s1) (h2 : s1 < ρ) (h3 : ρ < 0.3855) : V211.BD where
  b := n71_e_bM n71_b_M
  s1 := s1
  ρ := ρ
  ρ' := 0.3855
  hs1 := h1
  hs1ρ := h2
  hρ' := h3
  diff := n71_b_bM_diff n71_b_M (by norm_num) le_rfl

/-- The Taylor coefficients of `𝔟_i` are tied to `V190.bP` as in `V211.lemmaP247_a`:
`(2/√3)^{1/2}·b_j = Σ_{i+m=j} c_i/(8^m m!)`, `c_i = (2π)^{−1/2}𝔟_{i,i}Γ(i + ½)`. -/
theorem n71_b_BD_coeff (s1 ρ : ℝ) (h1 : 0 < s1) (h2 : s1 < ρ) (h3 : ρ < 0.3855) (j : ℕ) :
    ((√(2 / √3) : ℝ) : ℂ) * V190.bP j = (n71_b_BD s1 ρ h1 h2 h3).dK j := by
  obtain ⟨t₀, κ₀, ht₀, -, hκ₀, hF⟩ := V211.saddleY.hForm
  rw [V211.saddleY.bd.coeff_eq ht₀ hκ₀ hF j]
  simp only [V211.BD.dK, V211.BD.cB, V211.BD.bj, n71_b_BD,
    n71_b_germ.iteratedDeriv_eq]

end MockTheta.N71
