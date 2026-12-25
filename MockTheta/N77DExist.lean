module

public import MockTheta.N77DPhase
public import QSeries.Analytic.StarPrimitive
public import QSeries.Analytic.EvenSquare
public import Mathlib.Analysis.Calculus.InverseFunctionTheorem.Analytic
import Mathlib.Tactic

/-!
# Every admissible point carries a setting of v230 §1

For every `û*` with `z* = e^{iû*} ≠ 1` and `β = 1 + y*/2 ≠ 0` there are a phase `𝚽` with
`𝚽′(û*) = 0`, `𝚽″ = −1 − y/2`, an amplitude `𝐀 ≠ 0` with `𝐀′ = (i/2)(1 + y)𝐀` (primitives on a
disc around `û*`), and an inverse `u` of the Morse coordinate, `𝚽(u(𝗌)) = 𝚽(û*) − 𝗌²/2`
(`n77_sad_exists`). So the hypotheses of `n77_T_eq_rho` are satisfiable at every such `û*`.
-/

@[expose] public section

open Complex Filter Topology Set Metric

noncomputable section

namespace MockTheta.N77

open MockTheta.V190 MockTheta.V210 MockTheta.N76 QSeries.Analytic

/-- **The Morse lemma** for `Ψ` with `Ψ(0) = Ψ′(0) = 0`, `Ψ″(0) = −β ≠ 0`: there is `r`
analytic at `0` with `r(0) = 0` and `Ψ(r(𝗌)) = −𝗌²/2` near `0`. -/
lemma n77_morse_exists {Ψ : ℂ → ℂ} {β : ℂ} (hΨ : AnalyticAt ℂ Ψ 0) (h0 : Ψ 0 = 0)
    (h1 : deriv Ψ 0 = 0) (h2 : deriv (deriv Ψ) 0 = -β) (hβ : β ≠ 0) :
    ∃ r : ℂ → ℂ, AnalyticAt ℂ r 0 ∧ r 0 = 0 ∧ ∀ᶠ s in 𝓝 0, Ψ (r s) = -s ^ 2 / 2 := by
  set f : ℂ → ℂ := fun v ↦ -2 * Ψ v
  have hf : AnalyticAt ℂ f 0 := analyticAt_const.mul hΨ
  have hf0 : f 0 = 0 := by simp [f, h0]
  have hdf : deriv f = fun x ↦ -2 * deriv Ψ x := deriv_const_mul_field' _
  have hd1 : dslope f 0 0 = 0 := by rw [dslope_same, hdf]; simp [h1]
  set k := dslope (dslope f 0) 0
  have hk : AnalyticAt ℂ k 0 := (hf.dslope 0).dslope 0
  have hfk : ∀ v, f v = v ^ 2 * k v := by
    intro v; rw [n77_dslope_eq hf0 v, n77_dslope_eq hd1 v]; ring
  have hk0 : k 0 = β := by
    have e1 : tcoef f 2 = k 0 := by
      have e : f = fun x ↦ x * (x * k x) := by funext x; rw [hfk]; ring
      rw [e, n77_tcoef_X_mul (by fun_prop), n77_tcoef_X_mul hk, n77_tcoef_zero]
    have e2 : tcoef f 2 = deriv (deriv f) 0 / 2 := by
      simp [tcoef, iteratedDeriv_succ, iteratedDeriv_one]
    have e3 : deriv (deriv f) 0 = 2 * β := by
      rw [hdf, deriv_const_mul_field']; simp only [h2]; ring
    rw [← e1, e2, e3]; ring
  set b : ℂ := β ^ (1 / 2 : ℂ)
  have hb : b ^ 2 = β := evenSq_cpow_sq β
  have hb0 : b ≠ 0 := fun h ↦ hβ (by rw [← hb, h]; ring)
  have hq : AnalyticAt ℂ (fun v ↦ k v / β) 0 := hk.div analyticAt_const hβ
  have hq0 : (fun v ↦ k v / β) 0 ∈ slitPlane := by
    simp only [hk0, div_self hβ]; exact one_mem_slitPlane
  set m : ℂ → ℂ := fun v ↦ b * cexp (Complex.log (k v / β) / 2)
  have hm : AnalyticAt ℂ m 0 :=
    analyticAt_const.mul (((hq.clog hq0).div analyticAt_const two_ne_zero).cexp)
  have hm0 : m 0 = b := by simp [m, hk0, div_self hβ]
  have hmk : ∀ᶠ v in 𝓝 (0 : ℂ), m v ^ 2 = k v := by
    filter_upwards [hq.continuousAt.preimage_mem_nhds (isOpen_slitPlane.mem_nhds hq0)] with v hv
    simp only [m, mul_pow, ← Complex.exp_nat_mul, hb]
    rw [show ((2 : ℕ) : ℂ) * (Complex.log (k v / β) / 2) = Complex.log (k v / β) by push_cast; ring,
      Complex.exp_log (slitPlane_ne_zero hv)]
    field_simp
  set σ : ℂ → ℂ := fun v ↦ v * m v
  have hσ : AnalyticAt ℂ σ 0 := analyticAt_id.mul hm
  have hσ0 : σ 0 = 0 := by simp [σ]
  have hdσ : deriv σ 0 = b := by
    have h := (hasDerivAt_id (0 : ℂ)).mul hm.differentiableAt.hasDerivAt
    simp only [id, one_mul, zero_mul, add_zero, hm0] at h
    exact h.deriv
  have hdσ0 : deriv σ 0 ≠ 0 := by rw [hdσ]; exact hb0
  set r := hσ.hasStrictDerivAt.localInverse σ (deriv σ 0) 0 hdσ0
  have hra : AnalyticAt ℂ r (σ 0) := hσ.analyticAt_localInverse hdσ0
  rw [hσ0] at hra
  have hright := hσ.hasStrictDerivAt.eventually_right_inverse hdσ0
  rw [hσ0] at hright
  have hleft := (hσ.hasStrictDerivAt.eventually_left_inverse hdσ0).self_of_nhds
  rw [hσ0] at hleft
  refine ⟨r, hra, hleft, ?_⟩
  have hrc : Tendsto r (𝓝 0) (𝓝 0) := by
    have := hra.continuousAt.tendsto
    have e : r 0 = 0 := hleft
    rwa [e] at this
  filter_upwards [hright, hrc.eventually hmk] with s hs hmks
  have hfr := hfk (r s)
  rw [← hmks] at hfr
  have : f (r s) = σ (r s) ^ 2 := by rw [hfr]; simp only [σ]; ring
  rw [hs] at this
  simp only [f] at this
  linear_combination this / (-2)

/-- **Existence of a setting**: for every `û*` with `e^{iû*} ≠ 1` and `1 + y*/2 ≠ 0` there are
`𝚽`, `𝚽′`, `𝐀`, a disc `V` and `u` satisfying the hypotheses of `n77_T_eq_rho`. -/
theorem n77_sad_exists {u0 : ℂ} (hz : cexp (I * u0) ≠ 1) (hβ : 1 + n77_y u0 / 2 ≠ 0) :
    ∃ (Φ Φ1 A U : ℂ → ℂ) (V : Set ℂ), n77_Sad Φ Φ1 A u0 V ∧ AnalyticAt ℂ U 0 ∧ U 0 = u0 ∧
      ∀ᶠ s in 𝓝 0, Φ (U s) = Φ u0 - s ^ 2 / 2 := by
  have hu0 : u0 ∉ S2pi := fun hm ↦ hz ((n76_m_mem_S2pi_iff u0).1 hm)
  set d := infDist u0 S2pi
  have hd : 0 < d := (n76_m_isClosed_S2pi.notMem_iff_infDist_pos n76_m_S2pi_ne).1 hu0
  set V := ball u0 d
  have hV1 : ∀ w ∈ V, cexp (I * w) ≠ 1 := by
    intro w hw he
    have hm : w ∈ S2pi := (n76_m_mem_S2pi_iff w).2 he
    have := infDist_le_dist_of_mem (x := u0) hm
    rw [dist_comm] at this
    exact absurd (mem_ball.1 hw) (not_lt.2 this)
  have hy : DifferentiableOn ℂ n77_y V := fun w hw ↦ by
    have h1 : 1 - cexp (I * w) ≠ 0 := sub_ne_zero.2 (hV1 w hw).symm
    have hn : DifferentiableAt ℂ (fun w : ℂ ↦ cexp (I * w)) w := by fun_prop
    exact (hn.div ((differentiableAt_const _).sub hn) h1).differentiableWithinAt
  obtain ⟨F1, hF1⟩ := exists_primitive_of_convex isOpen_ball (convex_ball u0 d)
    (f := fun w ↦ -1 - n77_y w / 2) ((differentiableOn_const _).sub (hy.div_const _))
  set Φ1 : ℂ → ℂ := fun w ↦ F1 w - F1 u0
  have hΦ1 : ∀ w ∈ V, HasDerivAt Φ1 (-1 - n77_y w / 2) w := fun w hw ↦
    (hF1 w hw).sub_const _
  have hΦ1d : DifferentiableOn ℂ Φ1 V := fun w hw ↦
    (hΦ1 w hw).differentiableAt.differentiableWithinAt
  obtain ⟨Φ, hΦ⟩ := exists_primitive_of_convex isOpen_ball (convex_ball u0 d) hΦ1d
  obtain ⟨G, hG⟩ := exists_primitive_of_convex isOpen_ball (convex_ball u0 d)
    (f := fun w ↦ I / 2 * (1 + n77_y w)) ((differentiableOn_const _).mul
      ((differentiableOn_const _).add hy))
  set A : ℂ → ℂ := fun w ↦ cexp (G w)
  have hS : n77_Sad Φ Φ1 A u0 V :=
    { isOpen := isOpen_ball
      mem := mem_ball_self hd
      ne_one := hV1
      hasDerivPhi := hΦ
      hasDerivPhi1 := hΦ1
      crit := by simp [Φ1]
      hasDerivA := fun w hw ↦ by
        have := (hG w hw).cexp
        convert this using 1; simp only [A]; ring
      A_ne := Complex.exp_ne_zero _ }
  obtain ⟨r, hr, hr0, hΨr⟩ := n77_morse_exists (n77_Psi_an hS) n77_Psi_zero (n77_Psi_deriv0 hS)
    (n77_Psi_deriv20 hS) hβ
  refine ⟨Φ, Φ1, A, fun s ↦ u0 + r s, V, hS, analyticAt_const.add hr, by simp [hr0], ?_⟩
  filter_upwards [hΨr] with s hs
  simp only [n77_Psi] at hs
  linear_combination hs

end MockTheta.N77
