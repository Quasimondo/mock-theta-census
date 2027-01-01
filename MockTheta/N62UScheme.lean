module

public import MockTheta.N62URay
import Mathlib.Tactic

/-!
# v28 Theorem 19: the two asymptotic schemes

On the ray `x = r·e^{iε}` (`n62_u_x`), `t = −2πix` (`n62_u_t`), `p = e^{−πi/x}`:

* `n62_u_psi_scheme`: for `0 < ε ≤ 10°`, a law
  `G = K + σ·A·t^{−1/2}·(c·e^{−S̄/t}·W(p)·u + c'·e^{−S/t}·pW₃(p)·v)` with `K` bounded,
  `|c| = |c'| = 1`, `u, v → 1` gives `|G| = |σ|·A·|t|^{−1/2}·e^{λ₁(ε)/|t|}·(1 + o(1))`;
* `n62_u_f_scheme`: for `0 < ε ≤ 2.5°`, a law
  `G = K + σ·A·t^{−1/2}·(c·e^{−S̄/t}·F_a(p)·u + c'·e^{−S/t}·F_b(p)·v)` gives
  `|G| = |σ|·A·|t|^{−1/2}·e^{λ₂(ε)/|t|}·(1 + o(1))`.
-/

@[expose] public section

open Complex MockTheta.Z9 QSeries.Modular Filter Topology
open scoped Real

noncomputable section

namespace MockTheta.N62

open MockTheta.N21 MockTheta.N29 MockTheta.V189

/-- `G = K + M·U + M·V` with `K/M → 0`, `U → 1`, `V → 0` gives `|G|/|M| → 1`. -/
lemma n62_u_assemble {l : Filter ℝ} {G M K U V : ℝ → ℂ}
    (hG : ∀ᶠ r in l, G r = K r + M r * U r + M r * V r) (hM : ∀ᶠ r in l, M r ≠ 0)
    (hK : Tendsto (fun r ↦ K r / M r) l (𝓝 0)) (hU : Tendsto U l (𝓝 1))
    (hV : Tendsto V l (𝓝 0)) : Tendsto (fun r ↦ ‖G r‖ / ‖M r‖) l (𝓝 1) := by
  have h : Tendsto (fun r ↦ K r / M r + U r + V r) l (𝓝 1) := by
    simpa using (hK.add hU).add hV
  have h2 := h.norm
  rw [norm_one] at h2
  refine h2.congr' ?_
  filter_upwards [hG, hM] with r h1 h3
  rw [h1, ← norm_div, add_div, add_div, mul_div_cancel_left₀ _ h3, mul_div_cancel_left₀ _ h3]

lemma n62_u_A_pos : 0 < n62_A := Real.sqrt_pos.2 (by positivity)

/-- A bounded `K` is negligible against `|M| = s·A·|t|^{−1/2}·e^{λ/|t|}` with `λ ≥ 0`. -/
lemma n62_u_kernel {K M : ℝ → ℂ} {B s lam : ℝ} (hs : 0 < s) (hlam : 0 ≤ lam)
    (hK : ∀ᶠ r in 𝓝[>] 0, ‖K r‖ ≤ B)
    (hM : ∀ᶠ r in 𝓝[>] 0, ‖M r‖ =
      s * n62_A * (2 * π * r) ^ (-(1 / 2) : ℝ) * Real.exp (lam / (2 * π * r))) :
    Tendsto (fun r ↦ K r / M r) (𝓝[>] 0) (𝓝 0) := by
  have hA := n62_u_A_pos
  have hpi := Real.pi_pos
  have hlim : Tendsto (fun r : ℝ ↦ B / (s * n62_A) * Real.sqrt (2 * π * r)) (𝓝[>] 0) (𝓝 0) := by
    simpa using n62_u_tendsto_sqrt.const_mul (B / (s * n62_A))
  refine squeeze_zero_norm' ?_ hlim
  filter_upwards [hK, hM, n62_u_ev_pos] with r hKr hMr hr
  have hq : 0 < Real.sqrt (2 * π * r) := Real.sqrt_pos.2 (by positivity)
  have hrp : (2 * π * r) ^ (-(1 / 2) : ℝ) = (Real.sqrt (2 * π * r))⁻¹ := by
    rw [Real.rpow_neg (by positivity), Real.sqrt_eq_rpow]
  have hB0 : 0 ≤ B := (norm_nonneg _).trans hKr
  have he := Real.one_le_exp (show 0 ≤ lam / (2 * π * r) by positivity)
  rw [norm_div, hMr, hrp, div_le_iff₀ (by positivity)]
  calc ‖K r‖ ≤ B := hKr
    _ ≤ B * Real.exp (lam / (2 * π * r)) := le_mul_of_one_le_right hB0 he
    _ = B / (s * n62_A) * Real.sqrt (2 * π * r) *
        (s * n62_A * (Real.sqrt (2 * π * r))⁻¹ * Real.exp (lam / (2 * π * r))) := by
      field_simp

lemma n62_u_ev_p_small {ε : ℝ} (h0 : 0 < ε) (h1 : ε < π) :
    ∀ᶠ r in 𝓝[>] 0, ‖n21_p (n62_u_x ε r)‖ ≤ 1 / 2 := by
  have h := (n62_u_tendsto_p h0 h1).norm
  rw [norm_zero] at h
  exact h.eventually (ge_mem_nhds (by norm_num))

lemma n62_u_tendsto_W {ε : ℝ} (h0 : 0 < ε) (h1 : ε < π) :
    Tendsto (fun r ↦ n21_W (n21_p (n62_u_x ε r)) 1) (𝓝[>] 0) (𝓝 1) := by
  rw [tendsto_iff_norm_sub_tendsto_zero]
  have hp := (n62_u_tendsto_p h0 h1).norm
  rw [norm_zero] at hp
  refine squeeze_zero' (Eventually.of_forall fun r ↦ norm_nonneg _) ?_
    (by simpa using (hp.pow 2).const_mul 3)
  filter_upwards [n62_u_ev_p_small h0 h1] with r hr using n62_r_W_one hr

lemma n62_u_tendsto_Fb {ε : ℝ} (h0 : 0 < ε) (h1 : ε < π) :
    Tendsto (fun r ↦ n21_Fb (n21_p (n62_u_x ε r))) (𝓝[>] 0) (𝓝 1) := by
  rw [tendsto_iff_norm_sub_tendsto_zero]
  have hp := (n62_u_tendsto_p h0 h1).norm
  rw [norm_zero] at hp
  refine squeeze_zero' (Eventually.of_forall fun r ↦ norm_nonneg _) ?_
    (by simpa using hp.const_mul 6)
  filter_upwards [n62_u_ev_p_small h0 h1] with r hr using n62_r_Fb hr

lemma n62_u_tendsto_Fa {ε : ℝ} (h0 : 0 < ε) (h1 : ε < π) :
    Tendsto (fun r ↦ n21_Fa (n21_p (n62_u_x ε r)) / n21_p (n62_u_x ε r)) (𝓝[>] 0) (𝓝 1) := by
  rw [tendsto_iff_norm_sub_tendsto_zero]
  have hp := (n62_u_tendsto_p h0 h1).norm
  rw [norm_zero] at hp
  refine squeeze_zero' (Eventually.of_forall fun r ↦ norm_nonneg _) ?_
    (by simpa using hp.const_mul 6)
  filter_upwards [n62_u_ev_p_small h0 h1, n62_u_ev_pos] with r hr hr0
  have hp0 : n21_p (n62_u_x ε r) ≠ 0 := by rw [n62_u_p_eq hr0]; exact exp_ne_zero _
  have hpn : 0 < ‖n21_p (n62_u_x ε r)‖ := norm_pos_iff.2 hp0
  rw [div_sub_one hp0, norm_div, div_le_iff₀ hpn]
  have := n62_r_Fa hr
  nlinarith

/-- **The `ψ`-scheme.** For `0 < ε ≤ 10°` a law
`G = K + σ·A·t^{−1/2}·(c·e^{−S̄/t}·W(p)·u + c'·e^{−S/t}·pW₃(p)·v)` with `K` bounded,
`|c| = |c'| = 1` and `u, v → 1` gives `|G|/(|σ|·A·|t|^{−1/2}·e^{λ₁(ε)/|t|}) → 1`. -/
theorem n62_u_psi_scheme {ε : ℝ} (h0 : 0 < ε) (h1 : ε ≤ π / 18) {G K u v : ℝ → ℂ}
    {σ c c' : ℂ} {B : ℝ} (hσ : σ ≠ 0) (hc : ‖c‖ = 1) (hc' : ‖c'‖ = 1)
    (hK : ∀ᶠ r in 𝓝[>] 0, ‖K r‖ ≤ B) (hu : Tendsto u (𝓝[>] 0) (𝓝 1))
    (hv : Tendsto v (𝓝[>] 0) (𝓝 1))
    (hG : ∀ᶠ r in 𝓝[>] 0, G r = K r + σ * (n62_A * n62_u_t ε r ^ (-(1 / 2) : ℂ)) *
      (c * cexp (-(starRingEnd ℂ n62_S) / n62_u_t ε r) * n21_W (n21_p (n62_u_x ε r)) 1 * u r +
        c' * cexp (-n62_S / n62_u_t ε r) * (n21_p (n62_u_x ε r) *
          n21_W (n21_p (n62_u_x ε r)) (n21_p (n62_u_x ε r) ^ 2)) * v r)) :
    Tendsto (fun r ↦ ‖G r‖ / (‖σ‖ * n62_A * (2 * π * r) ^ (-(1 / 2) : ℝ) *
      Real.exp ((Cl2 (π / 3) * Real.cos ε - π ^ 2 / 3 * Real.sin ε) / (2 * π * r))))
      (𝓝[>] 0) (𝓝 1) := by
  have hpi := Real.pi_pos
  have hA := n62_u_A_pos
  have hε : ε < π := by linarith
  have hlam := n62_u_lam1_nonneg h0.le h1
  have hcos : 0 ≤ Real.cos ε := Real.cos_nonneg_of_mem_Icc ⟨by linarith, by linarith⟩
  have hCl := n62_u_Cl_ge
  have hc0 : c ≠ 0 := norm_ne_zero_iff.1 (by rw [hc]; norm_num)
  set X := fun r ↦ cexp (-(starRingEnd ℂ n62_S) / n62_u_t ε r) with hX
  set Y := fun r ↦ cexp (-n62_S / n62_u_t ε r) with hY
  set p := fun r ↦ n21_p (n62_u_x ε r) with hp
  set Mt := fun r ↦ (n62_A : ℂ) * n62_u_t ε r ^ (-(1 / 2) : ℂ) with hMt
  have hMn : ∀ᶠ r in 𝓝[>] 0, ‖σ * Mt r * c * X r‖ = ‖σ‖ * n62_A *
      (2 * π * r) ^ (-(1 / 2) : ℝ) *
        Real.exp ((Cl2 (π / 3) * Real.cos ε - π ^ 2 / 3 * Real.sin ε) / (2 * π * r)) := by
    filter_upwards [n62_u_ev_pos] with r hr
    simp only [hX, hMt]
    rw [norm_mul, norm_mul, norm_mul, norm_mul, hc, n62_u_norm_X hr, n62_u_norm_cpow hr,
      Complex.norm_of_nonneg hA.le]
    ring
  have hM0 : ∀ᶠ r in 𝓝[>] 0, σ * Mt r * c * X r ≠ 0 := by
    filter_upwards [hMn, n62_u_ev_pos] with r h hr
    rw [← norm_pos_iff, h]
    have : 0 < ‖σ‖ := norm_pos_iff.2 hσ
    positivity
  have key := n62_u_assemble (G := G) (K := K) (M := fun r ↦ σ * Mt r * c * X r)
    (U := fun r ↦ n21_W (p r) 1 * u r)
    (V := fun r ↦ c' * Y r * (p r * n21_W (p r) (p r ^ 2)) * v r / (c * X r)) ?_ hM0
    (n62_u_kernel (norm_pos_iff.2 hσ) hlam hK hMn)
    (by simpa using (n62_u_tendsto_W h0 hε).mul hu) ?_
  · refine key.congr' ?_
    filter_upwards [hMn] with r h
    rw [h]
  · filter_upwards [hG] with r h
    have hX0 : X r ≠ 0 := exp_ne_zero _
    rw [h]
    simp only [hX, hY, hp, hMt]
    field_simp
    ring
  · have hpl := (n62_u_tendsto_p h0 hε).norm
    rw [norm_zero] at hpl
    refine squeeze_zero_norm' ?_ (by simpa using (hpl.const_mul 3).mul hv.norm)
    filter_upwards [n62_u_ev_pos, n62_u_ev_p_small h0 hε] with r hr hps
    have hXp : 0 < ‖X r‖ := norm_pos_iff.2 (exp_ne_zero _)
    have hYX : ‖Y r‖ ≤ ‖X r‖ := by
      simp only [hX, hY]
      rw [n62_u_norm_X hr, n62_u_norm_Y hr]
      gcongr
      nlinarith
    have hW3 := n62_r_W3 hps
    rw [norm_div, norm_mul, norm_mul, norm_mul, norm_mul, norm_mul, hc, hc', one_mul, one_mul,
      div_le_iff₀ hXp]
    calc ‖Y r‖ * (‖p r‖ * ‖n21_W (p r) (p r ^ 2)‖) * ‖v r‖ ≤ ‖X r‖ * (‖p r‖ * 3) * ‖v r‖ := by
          gcongr
      _ = 3 * ‖p r‖ * ‖v r‖ * ‖X r‖ := by ring

/-- **The `f`-scheme.** For `0 < ε ≤ 2.5°` a law
`G = K + σ·A·t^{−1/2}·(c·e^{−S̄/t}·F_a(p)·u + c'·e^{−S/t}·F_b(p)·v)` with `K` bounded,
`|c| = |c'| = 1` and `u, v → 1` gives `|G|/(|σ|·A·|t|^{−1/2}·e^{λ₂(ε)/|t|}) → 1`. -/
theorem n62_u_f_scheme {ε : ℝ} (h0 : 0 < ε) (h1 : ε ≤ π / 72) {G K u v : ℝ → ℂ}
    {σ c c' : ℂ} {B : ℝ} (hσ : σ ≠ 0) (hc : ‖c‖ = 1) (hc' : ‖c'‖ = 1)
    (hK : ∀ᶠ r in 𝓝[>] 0, ‖K r‖ ≤ B) (hu : Tendsto u (𝓝[>] 0) (𝓝 1))
    (hv : Tendsto v (𝓝[>] 0) (𝓝 1))
    (hG : ∀ᶠ r in 𝓝[>] 0, G r = K r + σ * (n62_A * n62_u_t ε r ^ (-(1 / 2) : ℂ)) *
      (c * cexp (-(starRingEnd ℂ n62_S) / n62_u_t ε r) * n21_Fa (n21_p (n62_u_x ε r)) * u r +
        c' * cexp (-n62_S / n62_u_t ε r) * n21_Fb (n21_p (n62_u_x ε r)) * v r)) :
    Tendsto (fun r ↦ ‖G r‖ / (‖σ‖ * n62_A * (2 * π * r) ^ (-(1 / 2) : ℝ) *
      Real.exp ((Cl2 (π / 3) * Real.cos ε - 7 * π ^ 2 / 3 * Real.sin ε) / (2 * π * r))))
      (𝓝[>] 0) (𝓝 1) := by
  have hpi := Real.pi_pos
  have hA := n62_u_A_pos
  have hε : ε < π := by linarith
  have hlam := n62_u_lam2_nonneg h0.le h1
  have hsin : 0 < Real.sin ε := Real.sin_pos_of_pos_of_lt_pi h0 hε
  have hc0 : c ≠ 0 := norm_ne_zero_iff.1 (by rw [hc]; norm_num)
  set X := fun r ↦ cexp (-(starRingEnd ℂ n62_S) / n62_u_t ε r) with hX
  set Y := fun r ↦ cexp (-n62_S / n62_u_t ε r) with hY
  set p := fun r ↦ n21_p (n62_u_x ε r) with hp
  set Mt := fun r ↦ (n62_A : ℂ) * n62_u_t ε r ^ (-(1 / 2) : ℂ) with hMt
  have hp0 : ∀ᶠ r in 𝓝[>] 0, p r ≠ 0 := by
    filter_upwards [n62_u_ev_pos] with r hr
    simp only [hp]; rw [n62_u_p_eq hr]; exact exp_ne_zero _
  have hMn : ∀ᶠ r in 𝓝[>] 0, ‖σ * Mt r * c * X r * p r‖ = ‖σ‖ * n62_A *
      (2 * π * r) ^ (-(1 / 2) : ℝ) *
        Real.exp ((Cl2 (π / 3) * Real.cos ε - 7 * π ^ 2 / 3 * Real.sin ε) / (2 * π * r)) := by
    filter_upwards [n62_u_ev_pos] with r hr
    simp only [hX, hMt, hp]
    rw [norm_mul, norm_mul, norm_mul, norm_mul, norm_mul, hc, n62_u_norm_X hr,
      n62_u_norm_cpow hr, Complex.norm_of_nonneg hA.le, n62_u_norm_p hr]
    have he : Real.exp ((Cl2 (π / 3) * Real.cos ε - 7 * π ^ 2 / 3 * Real.sin ε) / (2 * π * r)) =
        Real.exp ((Cl2 (π / 3) * Real.cos ε - π ^ 2 / 3 * Real.sin ε) / (2 * π * r)) *
          Real.exp (-(π * Real.sin ε / r)) := by
      rw [← Real.exp_add]
      congr 1
      field_simp
      ring
    rw [he]
    ring
  have hM0 : ∀ᶠ r in 𝓝[>] 0, σ * Mt r * c * X r * p r ≠ 0 := by
    filter_upwards [hMn, n62_u_ev_pos] with r h hr
    rw [← norm_pos_iff, h]
    have : 0 < ‖σ‖ := norm_pos_iff.2 hσ
    positivity
  have key := n62_u_assemble (G := G) (K := K) (M := fun r ↦ σ * Mt r * c * X r * p r)
    (U := fun r ↦ n21_Fa (p r) / p r * u r)
    (V := fun r ↦ c' * Y r * n21_Fb (p r) * v r / (c * X r * p r)) ?_ hM0
    (n62_u_kernel (norm_pos_iff.2 hσ) hlam hK hMn)
    (by simpa using (n62_u_tendsto_Fa h0 hε).mul hu) ?_
  · refine key.congr' ?_
    filter_upwards [hMn] with r h
    rw [h]
  · filter_upwards [hG, hp0] with r h hpr
    have hX0 : X r ≠ 0 := exp_ne_zero _
    rw [h]
    simp only [hX, hY, hp, hMt] at hpr ⊢
    field_simp
    ring
  · set c₀ := (Cl2 (π / 3) * Real.cos ε - π ^ 2 * Real.sin ε) / π with hc₀
    have hc₀p : 0 < c₀ := by
      rw [hc₀]
      have : 0 < π ^ 2 * Real.sin ε := by positivity
      apply div_pos _ hpi
      nlinarith
    have hlim := ((n62_u_tendsto_exp hc₀p).mul (n62_u_tendsto_Fb h0 hε).norm).mul hv.norm
    simp only [norm_one, mul_one] at hlim
    refine squeeze_zero_norm' ?_ hlim
    filter_upwards [n62_u_ev_pos, hp0] with r hr hpr
    have hXp : 0 < ‖X r‖ := norm_pos_iff.2 (exp_ne_zero _)
    have hpp : 0 < ‖p r‖ := norm_pos_iff.2 hpr
    have hYX : ‖Y r‖ = Real.exp (-(c₀ / r)) * (‖X r‖ * ‖p r‖) := by
      simp only [hX, hY, hp]
      rw [n62_u_norm_X hr, n62_u_norm_Y hr, n62_u_norm_p hr, ← Real.exp_add, ← Real.exp_add]
      congr 1
      rw [hc₀]
      field_simp
      ring
    apply le_of_eq
    rw [norm_div, norm_mul, norm_mul, norm_mul, norm_mul, norm_mul, hc, hc', one_mul, one_mul,
      hYX]
    field_simp
    exact mul_comm _ _

end MockTheta.N62
