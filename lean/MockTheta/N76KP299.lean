module

public import MockTheta.N76KMorse
import Mathlib.Tactic

/-!
# v230 Lemma P299 and Theorem 240 without the hypotheses on the conjugate saddle

* (a): `N76KFt` (analyticity, `f̃′`, `|f̃′| ≤ 7.2`, the saddle), `N76KZeros` (the certificates:
  `|f̃| > 2.0` on `∂G̃`, `û^σ` the only zero in `Ḡ̃`);
* (b): `N76KMorse` (`𝗌` and its inverse `n76_kk_U` on `|𝗌| < 2`, that is `|𝗌|²/2 < 2.0`);
* (c): `n76_infDist_Gt` (`N76FP299d`) and a compact set of pairs in `Ω`;
* (d): `n76_lemP299_d` of `N76FP299d` for `u = n76_kk_U`;
* Theorem 240 given only Lemma P298 (a) at the conjugate saddle (for the inverse `n76_kk_U`).
-/

@[expose] public section

open Complex Set Metric Filter Topology
open scoped Real

noncomputable section

namespace MockTheta.N76

open Real MockTheta.V210

/-! ### (a) -/

lemma n76_kk_c2_bounds : 0.69098 < 1 - 1 / (2 * goldenRatio) ∧
    1 - 1 / (2 * goldenRatio) < 0.69099 := by
  have h1 : (2.236067 : ℝ) < √5 := by
    rw [Real.lt_sqrt (by norm_num)]; norm_num
  have h2 : √5 < (2.236068 : ℝ) := by
    rw [Real.sqrt_lt' (by norm_num)]; norm_num
  have hp : 0 < goldenRatio := goldenRatio_pos
  have e : 1 / (2 * goldenRatio) = (√5 - 1) / 4 := by
    rw [goldenRatio]
    have h5 : (√5) ^ 2 = 5 := Real.sq_sqrt (by norm_num)
    field_simp
    nlinarith [h5]
  rw [e]; constructor <;> linarith

/-- **Lemma P299 (a)** of v230.

Scope: `f̃ = n76_kk_F` (`−π²/20 + (û − π)²/2 − Li₂(e^{iû})/2`, principal `Li₂`), `G̃ = n76_Gt`,
`Ḡ̃ = n76_kk_Gc`, `û^σ = n76_kk_u`; the neighbourhood of `Ḡ̃` is the strip `0 < Re û < 2π`, and
the zero statement is proved on the closed rectangle; `f̃″(û^σ) = 1 − 1/(2φ)` as the derivative
of `f̃′`, with `0.69098 < 1 − 1/(2φ) < 0.69099`.

[formalises: v230 Lemma P299 (a)] -/
theorem n76_lemP299_a :
    n76_kk_Gc ⊆ n76_kk_strip ∧ IsOpen n76_kk_strip ∧ DifferentiableOn ℂ n76_kk_F n76_kk_strip ∧
    (∀ w ∈ n76_kk_strip, HasDerivAt n76_kk_F (n76_kk_FD w) w) ∧
    (∀ w ∈ n76_kk_Gc, ‖n76_kk_FD w‖ ≤ 7.2) ∧
    (∀ w ∈ n76_kk_Gc, w ∉ n76_Gt → 2 < ‖n76_kk_F w‖) ∧
    n76_kk_u ∈ n76_Gt ∧ (∀ w ∈ n76_kk_Gc, n76_kk_F w = 0 ↔ w = n76_kk_u) ∧
    n76_kk_FD n76_kk_u = 0 ∧
    HasDerivAt n76_kk_FD ((1 - 1 / (2 * goldenRatio) : ℝ) : ℂ) n76_kk_u ∧
    0.69098 < 1 - 1 / (2 * goldenRatio) ∧ 1 - 1 / (2 * goldenRatio) < 0.69099 := by
  refine ⟨fun _ h ↦ n76_kk_Gc_strip h, n76_kk_isOpen_strip, n76_kk_differentiableOn_F,
    fun _ h ↦ n76_kk_hasDerivAt_F h, fun _ h ↦ n76_kk_norm_FD_le h, fun _ h hn ↦ n76_kk_bdry h hn,
    n76_kk_u_mem, fun _ h ↦ n76_kk_zero_iff h, n76_kk_FD_u, ?_, n76_kk_c2_bounds⟩
  have := n76_kk_hasDerivAt_FD n76_kk_u_strip
  rw [n76_kk_F2_u] at this
  convert this using 1; push_cast; ring

/-! ### (b) -/

/-- **Lemma P299 (b)** of v230: `𝗌` on `G̃` with `𝗌²/2 = f̃`, `𝗌(û^σ) = 0`, one-to-one from the
subdomain `E = {w ∈ G̃ : |f̃| < 2}` onto `|𝗌|²/2 < 2.0` (the disc `|𝗌| < 2`), with the analytic
inverse `u(𝗌)` (`u(0) = û^σ`) with values in `E ⊆ G̃`.

Scope: as in the text; `u` is `n76_kk_U`.

[formalises: v230 Lemma P299 (b)] -/
theorem n76_lemP299_b : ∃ σ : ℂ → ℂ, DifferentiableOn ℂ σ n76_Gt ∧
    (∀ w, σ w ^ 2 / 2 = n76_kk_F w) ∧ σ n76_kk_u = 0 ∧
    ∃ E ⊆ n76_Gt, IsOpen E ∧ BijOn σ E (ball 0 2) ∧
      DifferentiableOn ℂ n76_kk_U (ball 0 2) ∧ MapsTo n76_kk_U (ball 0 2) E ∧
      (∀ s ∈ ball (0 : ℂ) 2, σ (n76_kk_U s) = s) ∧ (∀ w ∈ E, n76_kk_U (σ w) = w) ∧
      n76_kk_U 0 = n76_kk_u ∧ ∀ s ∈ ball (0 : ℂ) 2, n76_kk_F (n76_kk_U s) = s ^ 2 / 2 := by
  refine ⟨n76_kk_sg, n76_kk_sg_diff, fun w ↦ by rw [n76_kk_sg_sq]; ring, n76_kk_sg_u,
    n76_kk_E, inter_subset_left, n76_kk_isOpen_E, ⟨n76_kk_sg_maps, ?_, ?_⟩, n76_kk_U_diff,
    fun _ h ↦ n76_kk_U_E h, fun _ h ↦ n76_kk_sg_U h, fun _ h ↦ n76_kk_U_sg h, n76_kk_U_zero,
    fun _ h ↦ n76_kk_F_U h⟩
  · intro a ha b hb hab
    rw [← n76_kk_U_sg ha, ← n76_kk_U_sg hb, hab]
  · intro s hs
    exact ⟨n76_kk_U s, n76_kk_U_E hs, n76_kk_sg_U hs⟩

/-! ### (c) -/

lemma n76_kk_norm_sqrt (z : ℂ) : ‖z ^ (1 / 2 : ℂ)‖ ^ 2 = ‖z‖ := by
  have e : (1 / 2 : ℂ) = ((1 / 2 : ℝ) : ℂ) := by push_cast; ring
  rw [e, norm_cpow_real, ← Real.rpow_natCast, ← Real.rpow_mul (norm_nonneg _)]
  norm_num

/-- **Lemma P299 (c)** of v230: `dist(G̃, 2πℤ) ≥ π − 2.45`, `π(π − 2.45) > 2.0`, and for an
inverse `u` as in (b) the pairs `(u(±(2ϑσ)^{1/2}), (1 − ϑ)σ)`, `|σ| ≤ 1.95`, `0 ≤ ϑ ≤ 1`, lie in
a compact subset of `Ω`.

Scope: `u` is any function holomorphic on `|𝗌| < 2` with values in `G̃`; the compact set is the
image of `{(s, x) : |s|²/2 + |x| ≤ 1.95}` under `(s, x) ↦ (u(s), x)`.

[formalises: v230 Lemma P299 (c)] -/
theorem n76_lemP299_c : (∀ v ∈ n76_Gt, π - 2.45 ≤ infDist v S2pi) ∧ 2 < π * (π - 2.45) ∧
    ∀ u : ℂ → ℂ, DifferentiableOn ℂ u (ball 0 2) → MapsTo u (ball 0 2) n76_Gt →
      ∃ K ⊆ Omega, IsCompact K ∧ ∀ σ ∈ closedBall (0 : ℂ) 1.95, ∀ ϑ ∈ Icc (0 : ℝ) 1,
        ((u ((2 * ϑ * σ) ^ (1 / 2 : ℂ)), (1 - ϑ) * σ) : ℂ × ℂ) ∈ K ∧
        ((u (-(2 * ϑ * σ) ^ (1 / 2 : ℂ)), (1 - ϑ) * σ) : ℂ × ℂ) ∈ K := by
  have hpi := Real.pi_gt_d2
  refine ⟨fun v hv ↦ n76_infDist_Gt hv, by nlinarith, fun u hd hm ↦ ?_⟩
  have h := n76_hypSad_of_Gt hd hm
  set A : Set (ℂ × ℂ) := {p | ‖p.1‖ ^ 2 / 2 + ‖p.2‖ ≤ 1.95}
  have hA : IsCompact A := by
    refine Metric.isCompact_of_isClosed_isBounded
      (isClosed_le (by fun_prop) continuous_const) ?_
    refine (isBounded_closedBall (x := (0 : ℂ × ℂ)) (r := 2)).subset fun p hp ↦ ?_
    have hp' : ‖p.1‖ ^ 2 / 2 + ‖p.2‖ ≤ 1.95 := hp
    have h1 : ‖p.1‖ ≤ 2 := by nlinarith [norm_nonneg p.1, norm_nonneg p.2]
    have h2 : ‖p.2‖ ≤ 2 := by nlinarith [norm_nonneg p.1, norm_nonneg p.2]
    rw [mem_closedBall_zero_iff, Prod.norm_def]
    exact max_le h1 h2
  have hAs : ∀ p ∈ A, p.1 ∈ ball (0 : ℂ) 2 := fun p hp ↦ by
    have hp' : ‖p.1‖ ^ 2 / 2 + ‖p.2‖ ≤ 1.95 := hp
    rw [mem_ball_zero_iff]; nlinarith [norm_nonneg p.1, norm_nonneg p.2]
  have hc : ContinuousOn (fun p : ℂ × ℂ ↦ ((u p.1, p.2) : ℂ × ℂ)) A :=
    ((hd.continuousOn.comp continuous_fst.continuousOn fun p hp ↦ hAs p hp)).prodMk
      continuous_snd.continuousOn
  refine ⟨_, ?_, hA.image_of_continuousOn hc, fun σ hσ ϑ hϑ ↦ ?_⟩
  · rintro _ ⟨p, hp, rfl⟩
    have hp' : ‖p.1‖ ^ 2 / 2 + ‖p.2‖ ≤ 1.95 := hp
    exact n76_hs_omega h (by norm_num [n76_fR]; linarith [norm_nonneg p.2])
      (by norm_num [n76_fR]; linarith)
  · rw [mem_closedBall_zero_iff] at hσ
    have hn : ‖(2 * ϑ * σ) ^ (1 / 2 : ℂ)‖ ^ 2 / 2 + ‖(1 - (ϑ : ℂ)) * σ‖ ≤ 1.95 := by
      rw [n76_kk_norm_sqrt, norm_mul, norm_mul, norm_mul,
        show (1 - (ϑ : ℂ)) = ((1 - ϑ : ℝ) : ℂ) by push_cast; ring, Complex.norm_real,
        Complex.norm_real, Real.norm_of_nonneg hϑ.1, Real.norm_of_nonneg (by linarith [hϑ.2])]
      norm_num; nlinarith [hϑ.1, hϑ.2, norm_nonneg σ]
    refine ⟨⟨((2 * ϑ * σ) ^ (1 / 2 : ℂ), (1 - ϑ) * σ), hn, rfl⟩,
      ⟨(-(2 * ϑ * σ) ^ (1 / 2 : ℂ), (1 - ϑ) * σ), ?_, rfl⟩⟩
    change ‖-(2 * ϑ * σ) ^ (1 / 2 : ℂ)‖ ^ 2 / 2 + ‖(1 - (ϑ : ℂ)) * σ‖ ≤ 1.95
    rwa [norm_neg]

/-! ### (d) -/

/-- **Lemma P299 (d)** of v230: `𝔟^σ = bB u` for the inverse `u = n76_kk_U` of (b) is analytic and
bounded on `|σ| ≤ 1.95`, and `|𝔟^σ_j| ≤ K_σ·1.95^{−j}`.

Scope: as `n76_lemP299_d` (the function of §1 with amplitude `A` and `E` of Lemma P239 of v210),
now with the inverse of (b) constructed.

[formalises: v230 Lemma P299 (d)] -/
theorem n76_lemP299_d_full :
    AnalyticOnNhd ℂ (bB n76_kk_U) (closedBall 0 n76_fR) ∧
    (∃ K, ∀ σ ∈ closedBall (0 : ℂ) n76_fR, ‖bB n76_kk_U σ‖ ≤ K) ∧
    ∃ K, 0 ≤ K ∧ ∀ j, ‖bj n76_kk_U j‖ ≤ K * n76_fR⁻¹ ^ j :=
  n76_lemP299_d n76_kk_U_diff fun _ h ↦ n76_kk_U_Gt h

/-- **Lemma P299** of v230: (a), (b), (c) and (d) together (as in `n76_lemP299_a`,
`n76_lemP299_b`, `n76_lemP299_c`, `n76_lemP299_d_full`).

[formalises: v230 Lemma P299] -/
theorem n76_lemP299 :
    (n76_kk_Gc ⊆ n76_kk_strip ∧ IsOpen n76_kk_strip ∧
      DifferentiableOn ℂ n76_kk_F n76_kk_strip ∧
      (∀ w ∈ n76_kk_strip, HasDerivAt n76_kk_F (n76_kk_FD w) w) ∧
      (∀ w ∈ n76_kk_Gc, ‖n76_kk_FD w‖ ≤ 7.2) ∧
      (∀ w ∈ n76_kk_Gc, w ∉ n76_Gt → 2 < ‖n76_kk_F w‖) ∧
      n76_kk_u ∈ n76_Gt ∧ (∀ w ∈ n76_kk_Gc, n76_kk_F w = 0 ↔ w = n76_kk_u) ∧
      n76_kk_FD n76_kk_u = 0 ∧
      HasDerivAt n76_kk_FD ((1 - 1 / (2 * goldenRatio) : ℝ) : ℂ) n76_kk_u ∧
      0.69098 < 1 - 1 / (2 * goldenRatio) ∧ 1 - 1 / (2 * goldenRatio) < 0.69099) ∧
    (∃ σ : ℂ → ℂ, DifferentiableOn ℂ σ n76_Gt ∧
      (∀ w, σ w ^ 2 / 2 = n76_kk_F w) ∧ σ n76_kk_u = 0 ∧
      ∃ E ⊆ n76_Gt, IsOpen E ∧ BijOn σ E (ball 0 2) ∧
        DifferentiableOn ℂ n76_kk_U (ball 0 2) ∧ MapsTo n76_kk_U (ball 0 2) E ∧
        (∀ s ∈ ball (0 : ℂ) 2, σ (n76_kk_U s) = s) ∧ (∀ w ∈ E, n76_kk_U (σ w) = w) ∧
        n76_kk_U 0 = n76_kk_u ∧ ∀ s ∈ ball (0 : ℂ) 2, n76_kk_F (n76_kk_U s) = s ^ 2 / 2) ∧
    ((∀ v ∈ n76_Gt, π - 2.45 ≤ infDist v S2pi) ∧ 2 < π * (π - 2.45) ∧
      ∀ u : ℂ → ℂ, DifferentiableOn ℂ u (ball 0 2) → MapsTo u (ball 0 2) n76_Gt →
        ∃ K ⊆ Omega, IsCompact K ∧ ∀ σ ∈ closedBall (0 : ℂ) 1.95, ∀ ϑ ∈ Icc (0 : ℝ) 1,
          ((u ((2 * ϑ * σ) ^ (1 / 2 : ℂ)), (1 - ϑ) * σ) : ℂ × ℂ) ∈ K ∧
          ((u (-(2 * ϑ * σ) ^ (1 / 2 : ℂ)), (1 - ϑ) * σ) : ℂ × ℂ) ∈ K) ∧
    (AnalyticOnNhd ℂ (bB n76_kk_U) (closedBall 0 n76_fR) ∧
      (∃ K, ∀ σ ∈ closedBall (0 : ℂ) n76_fR, ‖bB n76_kk_U σ‖ ≤ K) ∧
      ∃ K, 0 ≤ K ∧ ∀ j, ‖bj n76_kk_U j‖ ≤ K * n76_fR⁻¹ ^ j) :=
  ⟨n76_lemP299_a, n76_lemP299_b, n76_lemP299_c, n76_lemP299_d_full⟩

/-! ### Theorem 240 -/

/-- **Theorem 240** of v230 given only Lemma P298 (a) at the conjugate saddle: for the inverse
`uσ = n76_kk_U` of `𝗌` at `û^σ` (Lemma P299 (b), now constructed), `T^σ_j = ϱ_j(−1/φ)` gives
(a), (b), (c) as in `n76_thm240`.

[formalises: v230 Theorem 240 (given Lemma P298 (a) at the conjugate saddle)] -/
theorem n76_thm240_of_P298
    (hP298 : ∀ j, n76_fT n76_kk_U j = n76_rho (-1 / goldenRatio) j) :
    PowerSeries.mk (n76_fT n76_kk_U) =
      n76_eS (-1 / 4) * PowerSeries.rescale (-1 : ℂ) (PowerSeries.mk (n76_fT uL)) ∧
    (∃ K, 0 ≤ K ∧ (∀ j, ‖bj uL j‖ ≤ K * n76_fR⁻¹ ^ j) ∧
      AnalyticOnNhd ℂ n76_fB (ball 0 n76_fR) ∧ (∀ σ ∈ ball (0 : ℂ) rhoB, n76_fB σ = bB uL σ) ∧
      (∀ σ ∈ ball (0 : ℂ) n76_fR, ‖n76_fB σ‖ ≤ K / (1 - ‖σ‖ / n76_fR)) ∧
      ∀ σ ∈ ball (0 : ℂ) n76_fR, ∀ J : ℕ,
        ‖n76_fB σ - ∑ j ∈ Finset.range J, bj uL j * σ ^ j‖ ≤
          K * (‖σ‖ / n76_fR) ^ J / (1 - ‖σ‖ / n76_fR)) ∧
    ∃ K, ∀ j : ℕ, ‖V190.aP j‖ ≤ K * j.factorial * n76_fR⁻¹ ^ j ∧
      ‖V190.cR goldenRatio j‖ ≤ K * j.factorial * n76_fR⁻¹ ^ j :=
  n76_thm240_of_P299b hP298 n76_kk_U_diff fun _ h ↦ n76_kk_U_Gt h

end MockTheta.N76
