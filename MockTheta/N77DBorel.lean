module

public import MockTheta.N77DPhase
public import QSeries.Analytic.BetaKernel
public import QSeries.Analytic.EvenSquare
public import MockTheta.N76FLemP298
import Mathlib.Tactic

/-!
# The Borel function `𝔟*` of an arbitrary saddle (v230 §1)

For an amplitude `𝐀` and an inverse `u` of the Morse coordinate at a saddle `û*`
(`u(0) = û*`): `a(𝗌) = 𝐀(u(𝗌))u′(𝗌)`,
`√2·𝔟*(𝗌²/2) = a(𝗌) + a(−𝗌) + 𝗌²∫₀¹[a(y𝗌)E(u(y𝗌), s) + a(−y𝗌)E(u(−y𝗌), s)] dy` with
`s = (1 − y²)𝗌²/2` (`n77_bB`; for `𝐀 = A` the principal branch this is `bB u` of Lemma P242 of
v210). Here: `𝔟*` is holomorphic near `0`, and its coefficients are
`𝔟*_j = √2·2^j·H_j/(2j − 1)!!`, `H_j = Σ_{m+i=j}(2m − 1)!!·h_{i,2m}`,
`a(𝗌)ε_i(u(𝗌)) = Σ_k h_{i,k}𝗌^k` (`n77_bj_eq`), as in the proof of Lemma P298 (a) of v230.
-/

@[expose] public section

open Complex Filter Topology Set Metric Finset
open scoped Interval Real

noncomputable section

namespace MockTheta.N77

open MockTheta.V190 MockTheta.V210 MockTheta.N76 QSeries.Analytic

/-- `a(𝗌) = 𝐀(u(𝗌))u′(𝗌)`. -/
def n77_aS (A U : ℂ → ℂ) (s : ℂ) : ℂ := A (U s) * deriv U s

/-- `a(p)E(u(p), x)`. -/
def n77_K (A U : ℂ → ℂ) (p x : ℂ) : ℂ := n77_aS A U p * Econv (U p, x)

/-- `a(w)E(u(w), x) + a(−w)E(u(−w), x)`. -/
def n77_mS (A U : ℂ → ℂ) (w x : ℂ) : ℂ := n77_K A U w x + n77_K A U (-w) x

/-- `𝔟*(w²/2)`. -/
def n77_Bw (A U : ℂ → ℂ) (w : ℂ) : ℂ :=
  (n77_aS A U w + n77_aS A U (-w)) / √2 +
    w ^ 2 * ∫ y in (0 : ℝ)..1, n77_mS A U (y * w) ((1 - y ^ 2) * w ^ 2 / 2) / √2

/-- `𝔟*(σ)`. -/
def n77_bB (A U : ℂ → ℂ) (σ : ℂ) : ℂ := n77_Bw A U ((2 * σ) ^ (1 / 2 : ℂ))

/-- `𝔟*_j`. -/
def n77_bj (A U : ℂ → ℂ) (j : ℕ) : ℂ := iteratedDeriv j (n77_bB A U) 0 / j.factorial

/-- `T_j = 𝔟*_jΓ(j + ½)/(𝔟*_0Γ(½))`. -/
def n77_T (A U : ℂ → ℂ) (j : ℕ) : ℂ :=
  n77_bj A U j * Real.Gamma ((j : ℝ) + 1 / 2) / (n77_bj A U 0 * Real.Gamma (1 / 2))

/-- For the principal branch `A` of v210 these are the objects of Lemma P242 of v210. -/
lemma n77_T_Aamp (U : ℂ → ℂ) : n77_T Aamp U = n76_fT U := by
  have hB : n77_Bw Aamp U = Bw U := by
    funext w; simp only [n77_Bw, Bw, n77_mS, n77_K, mS, n77_aS, aS]
  have hb : n77_bB Aamp U = bB U := by funext σ; simp only [n77_bB, bB, hB]
  funext j; simp only [n77_T, n76_fT, n77_bj, bj, hb]

/-! ### The disc where everything is holomorphic -/

section Disc

variable {Φ Φ1 A U : ℂ → ℂ} {u0 : ℂ} {V : Set ℂ}

lemma n77_exists_r (h : n77_Sad Φ Φ1 A u0 V) (hU : AnalyticAt ℂ U 0) (hU0 : U 0 = u0) :
    ∃ r > 0, ∀ s ∈ ball (0 : ℂ) r, U s ∈ V ∧ AnalyticAt ℂ U s ∧ r < π * infDist (U s) S2pi := by
  have hd0 : 0 < infDist u0 S2pi :=
    (n76_m_isClosed_S2pi.notMem_iff_infDist_pos n76_m_S2pi_ne).1 (n77_notS2pi h h.mem)
  have hc : ContinuousAt (fun s ↦ infDist (U s) S2pi) 0 :=
    ((continuous_infDist_pt S2pi).continuousAt).comp hU.continuousAt
  have h1 : ∀ᶠ s in 𝓝 (0 : ℂ), infDist u0 S2pi / 2 < infDist (U s) S2pi := by
    refine hc.eventually (lt_mem_nhds ?_); show _ < infDist (U 0) S2pi; rw [hU0]; linarith
  have h2 : ∀ᶠ s in 𝓝 (0 : ℂ), U s ∈ V := by
    refine hU.continuousAt.preimage_mem_nhds ?_; rw [hU0]; exact h.isOpen.mem_nhds h.mem
  obtain ⟨ε, hε, hball⟩ := Metric.eventually_nhds_iff_ball.1
    ((h1.and h2).and hU.eventually_analyticAt)
  refine ⟨min ε (π * (infDist u0 S2pi / 2)), lt_min hε (by positivity), fun s hs ↦ ?_⟩
  have hs' : s ∈ ball (0 : ℂ) ε := ball_subset_ball (min_le_left _ _) hs
  obtain ⟨⟨h1s, h2s⟩, h3s⟩ := hball s hs'
  refine ⟨h2s, h3s, ?_⟩
  calc min ε (π * (infDist u0 S2pi / 2)) ≤ π * (infDist u0 S2pi / 2) := min_le_right _ _
    _ < π * infDist (U s) S2pi := by gcongr

variable (h : n77_Sad Φ Φ1 A u0 V) {r : ℝ}
  (hr : ∀ s ∈ ball (0 : ℂ) r, U s ∈ V ∧ AnalyticAt ℂ U s ∧ r < π * infDist (U s) S2pi)
include h hr

lemma n77_aS_diff {s : ℂ} (hs : s ∈ ball (0 : ℂ) r) : DifferentiableAt ℂ (n77_aS A U) s := by
  obtain ⟨hV, hUa, -⟩ := hr s hs
  have hA : DifferentiableAt ℂ A (U s) := (h.hasDerivA _ hV).differentiableAt
  exact (hA.comp s hUa.differentiableAt).mul hUa.deriv.differentiableAt

lemma n77_K_diff : DifferentiableOn ℂ (fun q : ℂ × ℂ ↦ n77_K A U q.1 q.2)
    (ball 0 r ×ˢ ball 0 r) := by
  rintro ⟨p, x⟩ ⟨hp, hx⟩
  obtain ⟨-, hUa, hrd⟩ := hr p hp
  have hO : ((U p, x) : ℂ × ℂ) ∈ Omega := by
    change ‖x‖ < π * infDist (U p) S2pi
    exact (mem_ball_zero_iff.1 hx).trans hrd
  have hE : DifferentiableAt ℂ Econv (U p, x) :=
    (lemmaP239_a.1 _ hO).differentiableAt (isOpen_Omega.mem_nhds hO)
  have ha : DifferentiableAt ℂ (fun q : ℂ × ℂ ↦ n77_aS A U q.1) (p, x) :=
    (n77_aS_diff h hr hp).comp (p, x) differentiableAt_fst
  have hUq : DifferentiableAt ℂ (fun q : ℂ × ℂ ↦ ((U q.1, q.2) : ℂ × ℂ)) (p, x) :=
    (hUa.differentiableAt.comp (p, x) differentiableAt_fst).prodMk differentiableAt_snd
  exact (ha.mul (hE.comp (p, x) hUq)).differentiableWithinAt

lemma n77_Kneg_diff : DifferentiableOn ℂ (fun q : ℂ × ℂ ↦ n77_K A U (-q.1) q.2)
    (ball 0 r ×ˢ ball 0 r) := by
  have hm : MapsTo (fun q : ℂ × ℂ ↦ ((-q.1, q.2) : ℂ × ℂ)) (ball 0 r ×ˢ ball 0 r)
      (ball 0 r ×ˢ ball 0 r) := by
    rintro ⟨p, x⟩ ⟨hp, hx⟩
    exact ⟨by rw [mem_ball_zero_iff, norm_neg]; exact mem_ball_zero_iff.1 hp, hx⟩
  exact (n77_K_diff h hr).comp (by fun_prop) hm

omit h hr in
lemma n77_Bw_neg (w : ℂ) : n77_Bw A U (-w) = n77_Bw A U w := by
  simp only [n77_Bw, neg_neg, neg_sq, mul_neg, n77_mS]
  congr 1
  · ring
  · congr 1
    refine intervalIntegral.integral_congr fun y _ ↦ ?_
    ring_nf

omit h hr in
lemma n77_sqrt2_Bw (w : ℂ) : (√2 : ℂ) * n77_Bw A U w = n77_aS A U w + n77_aS A U (-w) +
    w ^ 2 * ∫ y in (0 : ℝ)..1, n77_mS A U (y * w) ((1 - y ^ 2) * w ^ 2 / 2) := by
  have h2 : (√2 : ℂ) ≠ 0 := ofReal_ne_zero.2 (by positivity)
  rw [n77_Bw, intervalIntegral.integral_div]
  field_simp

lemma n77_Bw_diff (hr0 : 0 < r) : DifferentiableOn ℂ (n77_Bw A U) (ball 0 (min r 1)) := by
  set W : Set (ℂ × ℂ) := ball 0 r ×ˢ ball 0 r
  have hW : IsOpen W := isOpen_ball.prod isOpen_ball
  set g1 : ℂ × ℂ → ℂ × ℂ := fun q ↦ (q.2 * q.1, (1 - q.2 ^ 2) * q.1 ^ 2 / 2)
  set g2 : ℂ × ℂ → ℂ × ℂ := fun q ↦ (-(q.2 * q.1), (1 - q.2 ^ 2) * q.1 ^ 2 / 2)
  set Vs : Set (ℂ × ℂ) := g1 ⁻¹' W ∩ g2 ⁻¹' W
  have hVs : IsOpen Vs :=
    (hW.preimage (by fun_prop)).inter (hW.preimage (by fun_prop))
  set kJ : ℂ × ℂ → ℂ := fun q ↦ n77_mS A U (q.2 * q.1) ((1 - q.2 ^ 2) * q.1 ^ 2 / 2)
  have hk : DifferentiableOn ℂ kJ Vs := by
    have e : kJ = fun q ↦ (fun q : ℂ × ℂ ↦ n77_K A U q.1 q.2) (g1 q) +
        (fun q : ℂ × ℂ ↦ n77_K A U q.1 q.2) (g2 q) := by
      funext q; simp only [kJ, n77_mS, g1, g2]
    rw [e]
    have hm1 : MapsTo g1 Vs W := fun q hq ↦ hq.1
    have hm2 : MapsTo g2 Vs W := fun q hq ↦ hq.2
    exact ((n77_K_diff h hr).comp (by fun_prop) hm1).add ((n77_K_diff h hr).comp (by fun_prop) hm2)
  have hUV : ∀ w ∈ ball (0 : ℂ) (min r 1), ∀ y ∈ Icc (0 : ℝ) 1, ((w, (y : ℂ)) : ℂ × ℂ) ∈ Vs := by
    intro w hw y hy
    have hw' : ‖w‖ < min r 1 := mem_ball_zero_iff.1 hw
    have hwr : ‖w‖ < r := hw'.trans_le (min_le_left _ _)
    have hw1 : ‖w‖ < 1 := hw'.trans_le (min_le_right _ _)
    have hp : ‖(y : ℂ) * w‖ < r := by
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hy.1]
      calc y * ‖w‖ ≤ 1 * ‖w‖ := by gcongr; exact hy.2
        _ < r := by rw [one_mul]; exact hwr
    have hx : ‖(1 - (y : ℂ) ^ 2) * w ^ 2 / 2‖ < r := by
      have hy2 : y ^ 2 ≤ 1 := by nlinarith [hy.1, hy.2]
      rw [show (1 - (y : ℂ) ^ 2) = ((1 - y ^ 2 : ℝ) : ℂ) by push_cast; ring, norm_div, norm_mul,
        Complex.norm_real, Real.norm_of_nonneg (by linarith), norm_pow]
      simp only [RCLike.norm_ofNat]
      have : ‖w‖ ^ 2 < r := by nlinarith [norm_nonneg w]
      nlinarith [norm_nonneg w, sq_nonneg ‖w‖]
    refine ⟨⟨mem_ball_zero_iff.2 hp, mem_ball_zero_iff.2 hx⟩,
      ⟨mem_ball_zero_iff.2 (by rwa [norm_neg]), mem_ball_zero_iff.2 hx⟩⟩
  have hI := integral_holo hVs hk isOpen_ball hUV
  have hsub : ball (0 : ℂ) (min r 1) ⊆ ball 0 r := ball_subset_ball (min_le_left _ _)
  have ha : DifferentiableOn ℂ (n77_aS A U) (ball 0 (min r 1)) := fun w hw ↦
    (n77_aS_diff h hr (hsub hw)).differentiableWithinAt
  have ha' : DifferentiableOn ℂ (fun w ↦ n77_aS A U (-w)) (ball 0 (min r 1)) := fun w hw ↦ by
    have : -w ∈ ball (0 : ℂ) r := by
      rw [mem_ball_zero_iff, norm_neg]; exact mem_ball_zero_iff.1 (hsub hw)
    exact ((n77_aS_diff h hr this).comp w (by fun_prop)).differentiableWithinAt
  have e : n77_Bw A U = fun w ↦ (n77_aS A U w + n77_aS A U (-w) +
      w ^ 2 * ∫ y in (0 : ℝ)..1, kJ (w, (y : ℂ))) / √2 := by
    funext w
    have h2 : (√2 : ℂ) ≠ 0 := ofReal_ne_zero.2 (by positivity)
    rw [eq_div_iff h2, mul_comm, n77_sqrt2_Bw]
  rw [e]
  exact ((ha.add ha').add ((differentiableOn_pow 2).mul hI)).div_const _

/-- `𝔟*` is holomorphic on a disc around `0`, and `𝔟*(w²/2) = 𝔟*(w)` there. -/
lemma n77_bB_diff (hr0 : 0 < r) :
    DifferentiableOn ℂ (n77_bB A U) (ball 0 (min r 1 ^ 2 / 2)) ∧
      ∀ w ∈ ball (0 : ℂ) (min r 1), n77_bB A U (w ^ 2 / 2) = n77_Bw A U w := by
  have hρ : 0 < min r 1 := lt_min hr0 one_pos
  obtain ⟨hd, hsq⟩ := differentiableOn_even_comp_sqrt hρ (n77_Bw_diff h hr hr0)
    fun s _ ↦ n77_Bw_neg s
  refine ⟨?_, fun w hw ↦ ?_⟩
  · have hm : MapsTo (fun σ : ℂ ↦ 2 * σ) (ball 0 (min r 1 ^ 2 / 2)) (ball 0 (min r 1 ^ 2)) := by
      intro σ hσ
      rw [mem_ball_zero_iff] at hσ ⊢
      rw [norm_mul, RCLike.norm_ofNat]; linarith
    exact hd.comp (by fun_prop) hm
  · rw [n77_bB, show 2 * (w ^ 2 / 2) = w ^ 2 by ring]; exact hsq w hw

end Disc

end MockTheta.N77
