module

public import MockTheta.N75C2P281
public import MockTheta.N71EP271a
public import MockTheta.MinusMorseY
public import MockTheta.N71EP270
public import MockTheta.N71BMorse
import Mathlib.Tactic

/-!
# v222 Lemma P282: `𝔟_i` on the disc `|ξ| < 0.482`

With the inverse `u(𝗌)` of Lemma P281 (b), in the variable `û = u + π/2` (`n75_c2_uh`), the
function `𝔟_i = e^{−iπ/4}·bB û` of v211 (`V210.bB`: `ã_i(ξ) + ξ∫₀¹ϑ^{−1/2}ẽ_i(ϑξ, (1 − ϑ)ξ) dϑ`)
is holomorphic on `|ξ| < 0.482` and bounded on `|ξ| ≤ 0.48`. The proof of Lemma P246 (a) of v211
(`V211.differentiableOn_bB'`) is repeated with the condition of Lemma P281 (c) in place of the
product domain: the pairs that occur are `(û(𝗌), s)` with `|s| < 0.482 − |f(u(𝗌))|`, and
`π|û| + |f(u)| ≥ 0.5` puts them in `Ω` (`n75_c2_HypW`). Near `0`, `û(𝗌)` is the Morse map of
`V211.saddleY` (Lemma P281 (b)), so the germ of `𝔟_i` at `0` is that of the soft `𝔟_i` of
`MinusP247`; this gives an `N71.n71_e_BI` (the hypothesis "Lemma P269 (a)" of `N71EP271a/b`).
-/

@[expose] public section

open Complex Set Metric Filter Topology MeasureTheory
open scoped Interval

noncomputable section

namespace MockTheta.N75

open MockTheta.N71
open V210 (aS mS Bw bB Jf Econv Omega)

/-! ### The holomorphy of `bB` under the pointwise condition -/

/-- The hypotheses on the path map `û` used for `𝔟`: holomorphic on `|𝗌| < R`, `A` holomorphic
at `û(𝗌)`, and `(û(𝗌), s) ∈ Ω` whenever `|s| < R²/2 − |𝗌|²/2`. -/
structure n75_c2_HypW (u : ℂ → ℂ) (R : ℝ) : Prop where
  pos : 0 < R
  diff : DifferentiableOn ℂ u (ball 0 R)
  slit : ∀ s ∈ ball (0 : ℂ) R, 1 - cexp (I * u s) ∈ slitPlane
  omega : ∀ s ∈ ball (0 : ℂ) R, ∀ x : ℂ, ‖x‖ < R ^ 2 / 2 - ‖s‖ ^ 2 / 2 →
    ((u s, x) : ℂ × ℂ) ∈ Omega

variable {u : ℂ → ℂ} {R : ℝ}

lemma n75_c2_dAS (hu : n75_c2_HypW u R) {s : ℂ} (hs : s ∈ ball (0 : ℂ) R) :
    DifferentiableAt ℂ (aS u) s := by
  have hdu := hu.diff.differentiableAt (isOpen_ball.mem_nhds hs)
  have h1 : DifferentiableAt ℂ (fun s ↦ V210.Aamp (u s)) s :=
    DifferentiableAt.comp (g := V210.Aamp) (f := u) s (V211.differentiableAt_Aamp' (hu.slit s hs))
      hdu
  exact h1.mul (((hu.diff.deriv isOpen_ball) s hs).differentiableAt (isOpen_ball.mem_nhds hs))

lemma n75_c2_isOpen_VgL (hu : n75_c2_HypW u R) : IsOpen (V211.VgL u R) := by
  set A : Set (ℂ × ℂ) := {p | p.2 * p.1 ∈ ball (0 : ℂ) R ∧ -(p.2 * p.1) ∈ ball (0 : ℂ) R}
  have hA : IsOpen A :=
    (isOpen_ball.preimage (by fun_prop : Continuous fun p : ℂ × ℂ ↦ p.2 * p.1)).inter
      (isOpen_ball.preimage (by fun_prop : Continuous fun p : ℂ × ℂ ↦ -(p.2 * p.1)))
  have hc : ∀ e : ℂ, (e = 1 ∨ e = -1) → ContinuousOn (V210.fV u e) A := by
    intro e he
    have hm : MapsTo (fun p : ℂ × ℂ ↦ e * (p.2 * p.1)) A (ball (0 : ℂ) R) := by
      intro p hp
      rcases he with rfl | rfl
      · simpa using hp.1
      · simpa using hp.2
    have c1 : ContinuousOn (fun p : ℂ × ℂ ↦ u (e * (p.2 * p.1))) A :=
      ContinuousOn.comp (g := u) (f := fun p : ℂ × ℂ ↦ e * (p.2 * p.1)) (t := ball 0 R)
        hu.diff.continuousOn (by fun_prop) hm
    exact c1.prodMk
      ((by fun_prop : Continuous fun p : ℂ × ℂ ↦ (1 - p.2 ^ 2) * p.1 ^ 2 / 2).continuousOn)
  have h1 := (hc 1 (Or.inl rfl)).isOpen_inter_preimage hA V210.isOpen_Omega
  exact ((hc (-1) (Or.inr rfl)).mono inter_subset_left).isOpen_inter_preimage h1
    V210.isOpen_Omega

lemma n75_c2_dkJ (hu : n75_c2_HypW u R) : DifferentiableOn ℂ (V210.kJ u) (V211.VgL u R) := by
  rintro p ⟨⟨⟨hs1, hs2⟩, hO1'⟩, hO2'⟩
  have hO1 : ((u (p.2 * p.1), (1 - p.2 ^ 2) * p.1 ^ 2 / 2) : ℂ × ℂ) ∈ Omega := by
    simpa [V210.fV] using hO1'
  have hO2 : ((u (-(p.2 * p.1)), (1 - p.2 ^ 2) * p.1 ^ 2 / 2) : ℂ × ℂ) ∈ Omega := by
    simpa [V210.fV] using hO2'
  refine DifferentiableAt.differentiableWithinAt ?_
  have hE := (V210.lemmaP239_a).1
  have hm : DifferentiableAt ℂ (fun p : ℂ × ℂ ↦ p.2 * p.1) p := by fun_prop
  have hn : DifferentiableAt ℂ (fun p : ℂ × ℂ ↦ -(p.2 * p.1)) p := by fun_prop
  have hx : DifferentiableAt ℂ (fun p : ℂ × ℂ ↦ (1 - p.2 ^ 2) * p.1 ^ 2 / 2) p := by fun_prop
  have du1 : DifferentiableAt ℂ (fun p : ℂ × ℂ ↦ u (p.2 * p.1)) p :=
    DifferentiableAt.comp (g := u) (f := fun p : ℂ × ℂ ↦ p.2 * p.1) p
      (hu.diff.differentiableAt (isOpen_ball.mem_nhds hs1)) hm
  have du2 : DifferentiableAt ℂ (fun p : ℂ × ℂ ↦ u (-(p.2 * p.1))) p :=
    DifferentiableAt.comp (g := u) (f := fun p : ℂ × ℂ ↦ -(p.2 * p.1)) p
      (hu.diff.differentiableAt (isOpen_ball.mem_nhds hs2)) hn
  have da1 : DifferentiableAt ℂ (fun p : ℂ × ℂ ↦ aS u (p.2 * p.1)) p :=
    DifferentiableAt.comp (g := aS u) (f := fun p : ℂ × ℂ ↦ p.2 * p.1) p
      (n75_c2_dAS hu hs1) hm
  have da2 : DifferentiableAt ℂ (fun p : ℂ × ℂ ↦ aS u (-(p.2 * p.1))) p :=
    DifferentiableAt.comp (g := aS u) (f := fun p : ℂ × ℂ ↦ -(p.2 * p.1)) p
      (n75_c2_dAS hu hs2) hn
  have de1 : DifferentiableAt ℂ
      (fun p : ℂ × ℂ ↦ Econv (u (p.2 * p.1), (1 - p.2 ^ 2) * p.1 ^ 2 / 2)) p :=
    DifferentiableAt.comp (g := Econv)
      (f := fun p : ℂ × ℂ ↦ ((u (p.2 * p.1), (1 - p.2 ^ 2) * p.1 ^ 2 / 2) : ℂ × ℂ)) p
      ((hE _ hO1).differentiableAt (V210.isOpen_Omega.mem_nhds hO1)) (du1.prodMk hx)
  have de2 : DifferentiableAt ℂ
      (fun p : ℂ × ℂ ↦ Econv (u (-(p.2 * p.1)), (1 - p.2 ^ 2) * p.1 ^ 2 / 2)) p :=
    DifferentiableAt.comp (g := Econv)
      (f := fun p : ℂ × ℂ ↦ ((u (-(p.2 * p.1)), (1 - p.2 ^ 2) * p.1 ^ 2 / 2) : ℂ × ℂ)) p
      ((hE _ hO2).differentiableAt (V210.isOpen_Omega.mem_nhds hO2)) (du2.prodMk hx)
  exact (da1.mul de1).add (da2.mul de2)

lemma n75_c2_mem_VgL (hu : n75_c2_HypW u R) {w : ℂ} (hw : w ∈ ball (0 : ℂ) R) {y : ℝ}
    (hy : y ∈ Icc (0 : ℝ) 1) : ((w, (y : ℂ)) : ℂ × ℂ) ∈ V211.VgL u R := by
  have hwR := mem_ball_zero_iff.1 hw
  have hny : ‖(y : ℂ) * w‖ = y * ‖w‖ := by
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hy.1]
  have hs : (y : ℂ) * w ∈ ball (0 : ℂ) R := by
    rw [mem_ball_zero_iff, hny]; nlinarith [norm_nonneg w, hy.1, hy.2]
  have hs' : -((y : ℂ) * w) ∈ ball (0 : ℂ) R := by
    rw [mem_ball_zero_iff, norm_neg]; exact mem_ball_zero_iff.1 hs
  have hx : ‖(1 - (y : ℂ) ^ 2) * w ^ 2 / 2‖ < R ^ 2 / 2 - ‖(y : ℂ) * w‖ ^ 2 / 2 := by
    rw [show (1 - (y : ℂ) ^ 2) = ((1 - y ^ 2 : ℝ) : ℂ) by push_cast; ring, norm_div, norm_mul,
      Complex.norm_real, Real.norm_of_nonneg (by nlinarith [hy.1, hy.2]), norm_pow, hny]
    simp only [RCLike.norm_ofNat]
    have h1 : ‖w‖ ^ 2 < R ^ 2 := by
      have := hu.pos; nlinarith [norm_nonneg w]
    nlinarith
  have hx' : ‖(1 - (y : ℂ) ^ 2) * w ^ 2 / 2‖ < R ^ 2 / 2 - ‖-((y : ℂ) * w)‖ ^ 2 / 2 := by
    rwa [norm_neg]
  refine ⟨⟨⟨hs, hs'⟩, ?_⟩, ?_⟩
  · simpa [V210.fV] using hu.omega _ hs _ hx
  · simpa [V210.fV] using hu.omega _ hs' _ hx'

lemma n75_c2_dBw (hu : n75_c2_HypW u R) : DifferentiableOn ℂ (Bw u) (ball 0 R) := by
  have hJ : DifferentiableOn ℂ (Jf u) (ball 0 R) :=
    V210.integral_holo (n75_c2_isOpen_VgL hu) (n75_c2_dkJ hu) isOpen_ball
      fun w hw y hy ↦ n75_c2_mem_VgL hu hw hy
  have ha : DifferentiableOn ℂ (aS u) (ball 0 R) := fun w hw ↦
    (n75_c2_dAS hu hw).differentiableWithinAt
  have ha' : DifferentiableOn ℂ (fun w ↦ aS u (-w)) (ball 0 R) := fun w hw ↦
    (DifferentiableAt.comp (g := aS u) (f := fun w : ℂ ↦ -w) w
      (n75_c2_dAS hu (by rw [mem_ball_zero_iff, norm_neg]; exact mem_ball_zero_iff.1 hw))
      (by fun_prop)).differentiableWithinAt
  rw [V210.Bw_eq]
  exact ((ha.add ha').add ((differentiableOn_pow 2).mul hJ)).div_const _

/-- `bB û` is holomorphic on `|σ| < R²/2` (as `V211.differentiableOn_bB'`). -/
lemma n75_c2_dbB (hu : n75_c2_HypW u R) : DifferentiableOn ℂ (bB u) (ball 0 (R ^ 2 / 2)) := by
  have hd := n75_c2_dBw hu
  have hR := hu.pos
  have hpos : (0 : ℝ) < R ^ 2 / 2 := by positivity
  refine (Complex.differentiableOn_compl_singleton_and_continuousAt_iff
    (ball_mem_nhds 0 hpos)).1 ⟨fun σ hσ ↦ ?_, ?_⟩
  · exact (V210.differentiableAt_bB hR hd hσ.2 (mem_ball_zero_iff.1 hσ.1)).differentiableWithinAt
  · have h0 : (2 * (0 : ℂ)) ^ (1 / 2 : ℂ) = 0 := by
      rw [mul_zero, zero_cpow (by norm_num)]
    have hB : ContinuousAt (Bw u) ((2 * (0 : ℂ)) ^ (1 / 2 : ℂ)) := by
      rw [h0]; exact (hd.differentiableAt (ball_mem_nhds 0 hR)).continuousAt
    have hs : ContinuousAt (fun σ : ℂ ↦ (2 * σ) ^ (1 / 2 : ℂ)) 0 := by
      have := Complex.continuousAt_cpow_const_of_re_pos (z := 2 * (0 : ℂ)) (w := 1 / 2)
        (Or.inl (by simp)) (by norm_num)
      exact this.comp (f := fun σ : ℂ ↦ 2 * σ) (by fun_prop)
    exact ContinuousAt.comp (g := Bw u) (f := fun σ : ℂ ↦ (2 * σ) ^ (1 / 2 : ℂ)) hB hs

/-! ### `bB` depends only on the path map near `0` -/

lemma n75_c2_aS_congr {u₁ u₂ : ℂ → ℂ} {r : ℝ} (h : EqOn u₁ u₂ (ball 0 r)) {s : ℂ}
    (hs : s ∈ ball (0 : ℂ) r) : aS u₁ s = aS u₂ s := by
  have hd : deriv u₁ s = deriv u₂ s :=
    Filter.EventuallyEq.deriv_eq (eventually_of_mem (isOpen_ball.mem_nhds hs) h)
  simp only [aS, h hs, hd]

lemma n75_c2_Bw_congr {u₁ u₂ : ℂ → ℂ} {r : ℝ} (h : EqOn u₁ u₂ (ball 0 r)) {w : ℂ}
    (hw : w ∈ ball (0 : ℂ) r) : Bw u₁ w = Bw u₂ w := by
  have hw' : -w ∈ ball (0 : ℂ) r := by
    rw [mem_ball_zero_iff, norm_neg]; exact mem_ball_zero_iff.1 hw
  rw [V210.Bw_eq, V210.Bw_eq]
  simp only
  rw [n75_c2_aS_congr h hw, n75_c2_aS_congr h hw']
  congr 3
  refine intervalIntegral.integral_congr fun y hy ↦ ?_
  rw [uIcc_of_le zero_le_one] at hy
  have hny : ‖(y : ℂ) * w‖ ≤ ‖w‖ := by
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hy.1]
    nlinarith [norm_nonneg w, hy.2]
  have h1 : (y : ℂ) * w ∈ ball (0 : ℂ) r := by
    rw [mem_ball_zero_iff]; exact hny.trans_lt (mem_ball_zero_iff.1 hw)
  have h2 : -((y : ℂ) * w) ∈ ball (0 : ℂ) r := by
    rw [mem_ball_zero_iff, norm_neg]; exact mem_ball_zero_iff.1 h1
  simp only [mS, n75_c2_aS_congr h h1, n75_c2_aS_congr h h2, h h1, h h2]

lemma n75_c2_bB_congr {u₁ u₂ : ℂ → ℂ} {r : ℝ} (hr : 0 < r) (h : EqOn u₁ u₂ (ball 0 r)) :
    bB u₁ =ᶠ[𝓝 0] bB u₂ := by
  filter_upwards [ball_mem_nhds (0 : ℂ) (by positivity : (0 : ℝ) < r ^ 2 / 2)] with σ hσ
  refine n75_c2_Bw_congr h ?_
  rw [mem_ball_zero_iff]
  have hsq : ‖(2 * σ) ^ (1 / 2 : ℂ)‖ ^ 2 = ‖2 * σ‖ := by
    rw [← norm_pow, V210.sq_cpow_half]
  have h2 : ‖2 * σ‖ < r ^ 2 := by
    rw [norm_mul, Complex.norm_ofNat]; have := mem_ball_zero_iff.1 hσ; linarith
  exact (pow_lt_pow_iff_left₀ (norm_nonneg _) hr.le two_ne_zero).1 (by rw [hsq]; exact h2)

/-! ### The path map of Lemma P281 -/

/-- `û(𝗌) = u(𝗌) + π/2`, `u(𝗌)` the inverse of Lemma P281 (b). -/
def n75_c2_uh (s : ℂ) : ℂ := n75_c2_U s + (Real.pi : ℂ) / 2

/-- `R = (2·0.482)^{1/2}`. -/
def n75_c2_R : ℝ := √(2 * n75_c2_rho)

lemma n75_c2_R_sq : n75_c2_R ^ 2 / 2 = 0.482 := by
  rw [n75_c2_R, Real.sq_sqrt (by norm_num [n75_c2_rho])]; norm_num [n75_c2_rho]

lemma n75_c2_hypW : n75_c2_HypW n75_c2_uh n75_c2_R where
  pos := n75_c2_sqrt_pos
  diff := n75_c2_U_diff.add_const _
  slit s hs := by
    have hG := (n75_c2_U_E hs).1
    have h := n71_b_slit (n75_c2_Gbar_strip (n75_c2_G_sub hG))
    rwa [V211.I_mul_cexp] at h
  omega s hs x hx := by
    have hG := n75_c2_G_sub (n75_c2_U_E hs).1
    have hc := n75_c2_branch hG
    obtain ⟨-, hn⟩ := n75_c2_hat_bounds hG
    have hpi := Real.pi_gt_three
    have hD := V210.infDist_S2pi (v := n75_c2_U s + ((Real.pi / 2 : ℝ) : ℂ)) (by linarith)
    have e : n75_c2_uh s = n75_c2_U s + ((Real.pi / 2 : ℝ) : ℂ) := by
      simp only [n75_c2_uh]; push_cast; ring
    have hf : ‖n71_fi (n75_c2_U s)‖ = ‖s‖ ^ 2 / 2 := by
      rw [n75_c2_f_U hs, norm_div, norm_pow, Complex.norm_ofNat]
    change ‖x‖ < Real.pi * infDist (n75_c2_uh s) V210.S2pi
    rw [e, hD]
    rw [n75_c2_R_sq] at hx
    linarith

/-- `û(𝗌)` is the Morse map of `V211.saddleY` on `|𝗌| < 0.4`. -/
lemma n75_c2_uh_eq : EqOn n75_c2_uh V211.saddleY.uh (ball 0 0.4) := fun s hs ↦ by
  simp only [n75_c2_uh, n75_c2_U_eq_n48 s hs, N48.n48_fu, N48.n48_fx0, V211.saddleY, V211.w0]
  push_cast; ring

/-! ### `𝔟_i` -/

/-- `𝔟_i = e^{−iπ/4}·bB û` with the path map of Lemma P281. -/
def n75_c2_b (σ : ℂ) : ℂ := cexp (-(Real.pi / 4 : ℂ) * I) * bB n75_c2_uh σ

lemma n75_c2_b_diff : DifferentiableOn ℂ n75_c2_b (ball 0 0.482) := by
  have h := n75_c2_dbB n75_c2_hypW
  rw [n75_c2_R_sq] at h
  exact h.const_mul _

lemma n75_c2_b_germ : n75_c2_b =ᶠ[𝓝 0] V211.saddleY.bd.b := by
  filter_upwards [n75_c2_bB_congr (by norm_num) n75_c2_uh_eq] with σ hσ
  simp only [n75_c2_b, V211.SaddleData.bd, hσ]

/-- `𝔟_i` as the data `N71.n71_e_BI` (holomorphic on `|ξ| < 0.482`, the germ of the soft
`𝔟_i` at `0`). -/
def n75_c2_BI : n71_e_BI where
  b := n75_c2_b
  ρ' := 0.482
  hρ' := by norm_num
  diff := n75_c2_b_diff
  germ := ⟨V211.saddleY, n75_c2_b_germ⟩

/-- `bB` depends only on the path map on `|𝗌| < r`: equality on `|σ| < r²/2`. -/
lemma n75_c2_bB_eqOn {u₁ u₂ : ℂ → ℂ} {r : ℝ} (hr : 0 < r) (h : EqOn u₁ u₂ (ball 0 r)) :
    EqOn (bB u₁) (bB u₂) (ball 0 (r ^ 2 / 2)) := fun σ hσ ↦ by
  refine n75_c2_Bw_congr h ?_
  rw [mem_ball_zero_iff]
  have hsq : ‖(2 * σ) ^ (1 / 2 : ℂ)‖ ^ 2 = ‖2 * σ‖ := by
    rw [← norm_pow, V210.sq_cpow_half]
  have h2 : ‖2 * σ‖ < r ^ 2 := by
    rw [norm_mul, Complex.norm_ofNat]; have := mem_ball_zero_iff.1 hσ; linarith
  exact (pow_lt_pow_iff_left₀ (norm_nonneg _) hr.le two_ne_zero).1 (by rw [hsq]; exact h2)

/-- On `|ξ| < 0.3855` the `𝔟_i` of Lemma P282 is the `𝔟_i` of v212/v218, `n71_e_bM n71_b_M`
(both are built from the same `u(𝗌)`, Lemma P281 (b)). -/
lemma n75_c2_b_eq_bM : EqOn n75_c2_b (n71_e_bM n71_b_M) (ball 0 0.3855) := by
  have hr : (0 : ℝ) < √(2 * 0.3855) := Real.sqrt_pos.2 (by norm_num)
  have hu : EqOn n75_c2_uh (fun s ↦ n71_b_M.u s + (Real.pi : ℂ) / 2) (ball 0 (√(2 * 0.3855))) :=
    fun s hs ↦ by
      simp only [n75_c2_uh, n75_c2_U_eq_P248 n71_b_M (by norm_num [n75_c2_rho]) s hs]
  have h := n75_c2_bB_eqOn hr hu
  rw [Real.sq_sqrt (by norm_num)] at h
  intro ξ hξ
  simp only [n75_c2_b, n71_e_bM]
  rw [h (by convert hξ using 2; norm_num)]

/-- **Lemma P282** of v222: `𝔟_i` is holomorphic on `|ξ| < 0.482` and bounded on `|ξ| ≤ 0.48`;
near `0` it is the `𝔟_i` of v211 (the soft one of `MinusP247`, on a small disc).

Scope: `𝔟_i = e^{−iπ/4}·V210.bB û` (the function `ã_i(ξ) + ξ∫₀¹ϑ^{−1/2}ẽ_i(ϑξ, (1 − ϑ)ξ) dϑ` of
v211 §3) with `û = u + π/2`, `u(𝗌)` the inverse of Lemma P281 (b) (`n75_c2_U`); `E` is the
function of Lemma P239 of v210 as formalised (`V210.Econv`, holomorphic on `Ω` by Lemma P239
(a)). Hypotheses that differ: the last sentence (`= 𝔟_i` of Lemma P250 of v212 on `|ξ| ≤ 0.28`)
is stated on `|ξ| < 0.3855` with the `𝔟_i` of Lemma P250 as formalised, `n71_e_bM n71_b_M`
(the same construction from the inverse of Lemma P248 (b) with `ρ_G = 0.3855`); also the germ
at `0` is that of the soft `𝔟_i` built on `V211.saddleY`. Not formalised: nothing else.
[formalises: v222 Lemma P282] -/
theorem n75_c2_P282 :
    DifferentiableOn ℂ n75_c2_b (ball 0 0.482) ∧
    (∃ K, ∀ ξ ∈ closedBall (0 : ℂ) 0.48, ‖n75_c2_b ξ‖ ≤ K) ∧
    EqOn n75_c2_b (n71_e_bM n71_b_M) (ball 0 0.3855) ∧
    n75_c2_b =ᶠ[𝓝 0] V211.saddleY.bd.b := by
  refine ⟨n75_c2_b_diff, ?_, n75_c2_b_eq_bM, n75_c2_b_germ⟩
  exact (isCompact_closedBall (0 : ℂ) 0.48).exists_bound_of_continuousOn
    (n75_c2_b_diff.continuousOn.mono (closedBall_subset_ball (by norm_num)))

end MockTheta.N75
