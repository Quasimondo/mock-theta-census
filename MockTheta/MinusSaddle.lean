module

public import MockTheta.LemmaP189a
import Mathlib.Tactic

/-!
# v211: the saddle of `Φ_i` (Lemma P245 (a), a soft form)

A Morse lemma in one complex variable: if `Ψ` is holomorphic on a disc about `0` with
`Ψ(0) = Ψ′(0) = 0` and `Ψ″(0) = −β`, `β` in the slit plane, then `Ψ(v) = −S(v)²/2` with
`S(v) = v·w(v)`, `w(v) = (−2h(v))^{1/2}`, `Ψ(v) = v²h(v)` (`dslope` twice), and the local
inverse `U` of `S` (the inverse function theorem) satisfies `Ψ(U(𝗌)) = −𝗌²/2` on a disc.
For `Ψ = Φ_i(x₀ + ·) − iV/2` this is the coordinate `𝗌` of Lemma P245 (a) of v211.
-/

@[expose] public section

open Complex Set Filter Topology Metric

noncomputable section

namespace MockTheta.V211

/-- The output of the Morse lemma: the local inverse `U` of `S(v) = v·w(v)` on `|𝗌| < R`,
with `Ψ(U(𝗌)) = −𝗌²/2`, and `U(S(v)) = v` for `|v| < d₀`. -/
structure MorseData (Ψ : ℂ → ℂ) (r : ℝ) (β : ℂ) where
  w : ℂ → ℂ
  U : ℂ → ℂ
  R : ℝ
  d0 : ℝ
  hR : 0 < R
  hd0 : 0 < d0
  diff : DifferentiableOn ℂ U (ball 0 R)
  maps : MapsTo U (ball 0 R) (ball 0 r)
  eq : ∀ s ∈ ball (0 : ℂ) R, Ψ (U s) = -s ^ 2 / 2
  wcont : ContinuousAt w 0
  w0 : w 0 = β ^ (1 / 2 : ℂ)
  left : ∀ v ∈ ball (0 : ℂ) d0, v * w v ∈ ball (0 : ℂ) R ∧ U (v * w v) = v

lemma eq_mul_dslope {f : ℂ → ℂ} (h0 : f 0 = 0) (v : ℂ) : f v = v * dslope f 0 v := by
  have := sub_smul_dslope f 0 v
  rw [sub_zero, smul_eq_mul, h0, sub_zero] at this; exact this.symm

lemma sq_cpow_half (x : ℂ) : (x ^ (1 / 2 : ℂ)) ^ 2 = x := by
  have := cpow_nat_inv_pow x (n := 2) two_ne_zero
  rwa [show ((2 : ℕ) : ℂ)⁻¹ = 1 / 2 by norm_num] at this

/-- **The Morse lemma** in one complex variable. -/
theorem morse_exists {Ψ : ℂ → ℂ} {r : ℝ} (hr : 0 < r) (hd : DifferentiableOn ℂ Ψ (ball 0 r))
    (h0 : Ψ 0 = 0) (h1 : deriv Ψ 0 = 0) {β : ℂ} (h2 : deriv (deriv Ψ) 0 = -β)
    (hβ : β ∈ slitPlane) : Nonempty (MorseData Ψ r β) := by
  have hB : ball (0 : ℂ) r ∈ 𝓝 0 := ball_mem_nhds 0 hr
  set g := dslope Ψ 0 with hgdef
  have hg : DifferentiableOn ℂ g (ball 0 r) := (differentiableOn_dslope hB).2 hd
  have hg0 : g 0 = 0 := by rw [hgdef, dslope_same, h1]
  set h := dslope g 0 with hhdef
  have hh : DifferentiableOn ℂ h (ball 0 r) := (differentiableOn_dslope hB).2 hg
  have hΨg : Ψ = fun v ↦ v * g v := funext (eq_mul_dslope h0)
  have hgh : g = fun v ↦ v * h v := funext (eq_mul_dslope hg0)
  -- `h(0) = −β/2`
  have hdg : DifferentiableOn ℂ (deriv g) (ball 0 r) := hg.deriv isOpen_ball
  have hev : deriv Ψ =ᶠ[𝓝 0] fun v ↦ g v + v * deriv g v := by
    filter_upwards [isOpen_ball.mem_nhds (mem_ball_self hr)] with v hv
    have hgv := (hg v hv).differentiableAt (isOpen_ball.mem_nhds hv)
    rw [hΨg]
    have := (hasDerivAt_id' v).mul hgv.hasDerivAt
    simp only [one_mul] at this
    exact this.deriv
  have hdg0 := (hdg 0 (mem_ball_self hr)).differentiableAt hB
  have hg0' := (hg 0 (mem_ball_self hr)).differentiableAt hB
  have hD2 : deriv (deriv Ψ) 0 = 2 * deriv g 0 := by
    rw [hev.deriv_eq]
    have := hg0'.hasDerivAt.add ((hasDerivAt_id' (0 : ℂ)).mul hdg0.hasDerivAt)
    simp only [one_mul, zero_mul, add_zero] at this
    rw [show (fun v ↦ g v + v * deriv g v) = g + (fun x ↦ x) * deriv g from rfl, this.deriv]
    ring
  have hh0 : h 0 = -β / 2 := by
    rw [hhdef, dslope_same]; rw [h2] at hD2; linear_combination -hD2 / 2
  -- `w`, `S`
  set q : ℂ → ℂ := fun v ↦ -2 * h v with hqdef
  have hq0 : q 0 = β := by simp only [q, hh0]; ring
  have hqc : ContinuousAt q 0 :=
    (((hh 0 (mem_ball_self hr)).differentiableAt hB).continuousAt).const_mul _
  obtain ⟨r1, hr1, hr1s⟩ := Metric.eventually_nhds_iff_ball.1
    ((hqc.eventually_mem (isOpen_slitPlane.mem_nhds (hq0 ▸ hβ))).and
      (show ∀ᶠ v in 𝓝 (0 : ℂ), v ∈ ball (0 : ℂ) r from hB))
  set w : ℂ → ℂ := fun v ↦ q v ^ (1 / 2 : ℂ) with hwdef
  set S : ℂ → ℂ := fun v ↦ v * w v with hSdef
  have hwd : DifferentiableOn ℂ w (ball 0 r1) := fun v hv ↦ by
    have hv' := hr1s v hv
    have hqv : DifferentiableAt ℂ q v :=
      ((hh v hv'.2).differentiableAt (isOpen_ball.mem_nhds hv'.2)).const_mul _
    exact (hqv.cpow_const (c := (1 / 2 : ℂ)) hv'.1).differentiableWithinAt
  have hSd : DifferentiableOn ℂ S (ball 0 r1) := differentiableOn_id.mul hwd
  have hΨS : ∀ v, Ψ v = -S v ^ 2 / 2 := fun v ↦ by
    simp only [S, w, mul_pow, sq_cpow_half, q]
    rw [hΨg]; simp only; rw [hgh]; ring
  have hB1 : ball (0 : ℂ) r1 ∈ 𝓝 0 := ball_mem_nhds 0 hr1
  have hw0 : w 0 = β ^ (1 / 2 : ℂ) := by simp only [w, hq0]
  have hβ0 : β ≠ 0 := slitPlane_ne_zero hβ
  have hw0ne : w 0 ≠ 0 := by
    rw [hw0]; exact cpow_ne_zero_iff.2 (Or.inl hβ0)
  have hwd0 := (hwd 0 (mem_ball_self hr1)).differentiableAt hB1
  have hSder : HasDerivAt S (w 0) 0 := by
    have := (hasDerivAt_id' (0 : ℂ)).mul hwd0.hasDerivAt
    simp only [one_mul, zero_mul, add_zero] at this
    exact this
  have hSa : AnalyticAt ℂ S 0 := hSd.analyticAt hB1
  have hSs : HasStrictDerivAt S (w 0) 0 := by
    have := hSa.hasStrictDerivAt; rwa [hSder.deriv] at this
  -- `S′ ≠ 0` near `0`
  have hdS : DifferentiableOn ℂ (deriv S) (ball 0 r1) := hSd.deriv isOpen_ball
  have hdSc : ContinuousAt (deriv S) 0 :=
    ((hdS 0 (mem_ball_self hr1)).differentiableAt hB1).continuousAt
  obtain ⟨r2, hr2, hr2s⟩ := Metric.eventually_nhds_iff_ball.1
    ((hdSc.eventually_mem (isOpen_ne.mem_nhds (show deriv S 0 ≠ 0 by
      rw [hSder.deriv]; exact hw0ne))).and
      (show ∀ᶠ v in 𝓝 (0 : ℂ), v ∈ ball (0 : ℂ) r1 from hB1))
  -- the local inverse
  set P := (hSs.hasStrictFDerivAt_equiv hw0ne).toOpenPartialHomeomorph S with hPdef
  have hPc : (P : ℂ → ℂ) = S := rfl
  have hsrc : (0 : ℂ) ∈ P.source := HasStrictFDerivAt.mem_toOpenPartialHomeomorph_source _
  have hS0 : S 0 = 0 := by simp [S]
  have htgt : (0 : ℂ) ∈ P.target := by
    have := HasStrictFDerivAt.image_mem_toOpenPartialHomeomorph_target
      (hSs.hasStrictFDerivAt_equiv hw0ne)
    rwa [hS0] at this
  have hsym0 : P.symm 0 = 0 := by
    have := P.left_inv hsrc; rwa [hPc, hS0] at this
  have hsymc : ContinuousAt P.symm 0 := P.continuousAt_symm htgt
  obtain ⟨R, hR, hRs⟩ := Metric.eventually_nhds_iff_ball.1
    ((hsymc.eventually_mem (by rw [hsym0]; exact ball_mem_nhds 0 hr2)).and
      (show ∀ᶠ v in 𝓝 (0 : ℂ), v ∈ P.target from P.open_target.mem_nhds htgt))
  have hSc : ContinuousAt S 0 := hSd.continuousOn.continuousAt hB1
  obtain ⟨d0, hd0, hd0s⟩ := Metric.eventually_nhds_iff_ball.1
    ((hSc.eventually_mem (by rw [hS0]; exact ball_mem_nhds 0 hR)).and
      (show ∀ᶠ v in 𝓝 (0 : ℂ), v ∈ P.source from P.open_source.mem_nhds hsrc))
  refine ⟨⟨w, P.symm, R, d0, hR, hd0, ?_, ?_, ?_, ?_, hw0, ?_⟩⟩
  · intro y hy
    obtain ⟨hy1, hy2⟩ := hRs y hy
    have hx : P.symm y ∈ ball (0 : ℂ) r2 := hy1
    obtain ⟨hne, hx1⟩ := hr2s _ hx
    have hSx : HasDerivAt S (deriv S (P.symm y)) (P.symm y) :=
      ((hSd _ hx1).differentiableAt (isOpen_ball.mem_nhds hx1)).hasDerivAt
    have hfg : ∀ᶠ z in 𝓝 y, S (P.symm z) = z := by
      filter_upwards [P.open_target.mem_nhds hy2] with z hz
      exact P.right_inv hz
    exact (hSx.of_local_left_inverse (P.continuousAt_symm hy2) hne hfg).differentiableAt
      |>.differentiableWithinAt
  · intro y hy
    have hx : P.symm y ∈ ball (0 : ℂ) r2 := (hRs y hy).1
    exact (hr1s _ (hr2s _ hx).2).2
  · intro y hy
    rw [hΨS, show S (P.symm y) = y from P.right_inv (hRs y hy).2]
  · exact hwd0.continuousAt
  · intro v hv
    obtain ⟨hv1, hv2⟩ := hd0s v hv
    exact ⟨hv1, P.left_inv hv2⟩

end MockTheta.V211
