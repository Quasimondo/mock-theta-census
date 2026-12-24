module

public import MockTheta.N76FThm240
import Mathlib.Tactic

/-!
# v230 Lemma P299 (d): the Borel function of a saddle is analytic where the inverse allows

The holomorphy part of the proof of Lemma P242 (a) of v210, with the disc `|𝗌| < R_s` of the
inverse `u` and the radius `R` of `𝔟` as parameters. What is used of `u` (`n76_HypSad`): `u` is
holomorphic on `|𝗌| < R_s`, `1 − e^{iu(𝗌)}` lies in the slit plane there (so `A(u(𝗌))` is the
principal branch, holomorphic; on the strip `0 < Re û < 2π` this holds), `2R < R_s²`, and for
`|𝗌|²/2 ≤ R`: `R < |𝗌|²/2 + π·dist(u(𝗌), 2πℤ)` (so the pairs `(u(±(2ϑσ)^{1/2}), (1 − ϑ)σ)` lie in
`Ω`). Then `𝔟 = bB u` is holomorphic on a disc of radius `> R`. For the conjugate saddle
(`R_s = 2`, `R = 1.95`) these are Lemma P299 (b), (c) of v230.
-/

@[expose] public section

open Complex Real Set Filter Topology MeasureTheory Metric
open scoped Interval

noncomputable section

namespace MockTheta.N76

open MockTheta.V210

/-- What the holomorphy of `𝔟 = bB u` on `|σ| ≤ R` uses of the inverse `u`. -/
structure n76_HypSad (u : ℂ → ℂ) (Rs R : ℝ) : Prop where
  pos : 0 < R
  rspos : 0 < Rs
  rad : 2 * R < Rs ^ 2
  diff : DifferentiableOn ℂ u (ball 0 Rs)
  slit : ∀ s ∈ ball (0 : ℂ) Rs, 1 - cexp (I * u s) ∈ slitPlane
  disc : ∀ s : ℂ, ‖s‖ ^ 2 / 2 ≤ R → R < ‖s‖ ^ 2 / 2 + π * infDist (u s) S2pi

variable {u : ℂ → ℂ} {Rs R : ℝ}

lemma n76_hs_ball (h : n76_HypSad u Rs R) {s : ℂ} (hs : ‖s‖ ^ 2 / 2 ≤ R) :
    s ∈ ball (0 : ℂ) Rs := by
  rw [mem_ball_zero_iff]
  have h1 : ‖s‖ ^ 2 < Rs ^ 2 := by linarith [h.rad]
  exact (pow_lt_pow_iff_left₀ (norm_nonneg _) h.rspos.le two_ne_zero).1 h1

lemma n76_hs_omega (h : n76_HypSad u Rs R) {s x : ℂ} (hs : ‖s‖ ^ 2 / 2 ≤ R)
    (hx : ‖x‖ ≤ R - ‖s‖ ^ 2 / 2) : ((u s, x) : ℂ × ℂ) ∈ Omega := by
  change ‖x‖ < π * infDist (u s) S2pi
  linarith [h.disc s hs]

lemma n76_hs_aS (h : n76_HypSad u Rs R) {s : ℂ} (hs : s ∈ ball (0 : ℂ) Rs) :
    DifferentiableAt ℂ (aS u) s := by
  have hdu := h.diff.differentiableAt (isOpen_ball.mem_nhds hs)
  have hA : DifferentiableAt ℂ Aamp (u s) := by
    have h1 : DifferentiableAt ℂ (fun w : ℂ ↦ 1 - cexp (I * w)) (u s) := by fun_prop
    exact (by fun_prop : DifferentiableAt ℂ (fun w : ℂ ↦ cexp (I * w / 2)) (u s)).mul
      (h1.cpow (differentiableAt_const _) (h.slit s hs))
  have h1 : DifferentiableAt ℂ (fun s ↦ Aamp (u s)) s :=
    DifferentiableAt.comp (g := Aamp) (f := u) s hA hdu
  exact h1.mul (((h.diff.deriv isOpen_ball) s hs).differentiableAt (isOpen_ball.mem_nhds hs))

/-- `{(w, y) : ±yw ∈ B(0, R_s)}`. -/
def n76_hAset (Rs : ℝ) : Set (ℂ × ℂ) :=
  {p | p.2 * p.1 ∈ ball (0 : ℂ) Rs ∧ -(p.2 * p.1) ∈ ball (0 : ℂ) Rs}

/-- Where `kJ u` is holomorphic. -/
def n76_hVg (u : ℂ → ℂ) (Rs : ℝ) : Set (ℂ × ℂ) :=
  (n76_hAset Rs ∩ fV u 1 ⁻¹' Omega) ∩ fV u (-1) ⁻¹' Omega

lemma n76_isOpen_hAset (Rs : ℝ) : IsOpen (n76_hAset Rs) :=
  (isOpen_ball.preimage (by fun_prop : Continuous fun p : ℂ × ℂ ↦ p.2 * p.1)).inter
    (isOpen_ball.preimage (by fun_prop : Continuous fun p : ℂ × ℂ ↦ -(p.2 * p.1)))

lemma n76_continuousOn_fV (h : n76_HypSad u Rs R) {e : ℂ} (he : e = 1 ∨ e = -1) :
    ContinuousOn (fV u e) (n76_hAset Rs) := by
  have hm : MapsTo (fun p : ℂ × ℂ ↦ e * (p.2 * p.1)) (n76_hAset Rs) (ball (0 : ℂ) Rs) := by
    intro p hp
    rcases he with rfl | rfl
    · simpa using hp.1
    · simpa using hp.2
  have c0 : ContinuousOn (fun p : ℂ × ℂ ↦ e * (p.2 * p.1)) (n76_hAset Rs) :=
    (by fun_prop : Continuous fun p : ℂ × ℂ ↦ e * (p.2 * p.1)).continuousOn
  have c1 : ContinuousOn (fun p : ℂ × ℂ ↦ u (e * (p.2 * p.1))) (n76_hAset Rs) :=
    ContinuousOn.comp (g := u) (f := fun p : ℂ × ℂ ↦ e * (p.2 * p.1)) (t := ball 0 Rs)
      h.diff.continuousOn c0 hm
  have c2 : Continuous fun p : ℂ × ℂ ↦ (1 - p.2 ^ 2) * p.1 ^ 2 / 2 := by fun_prop
  exact c1.prodMk c2.continuousOn

lemma n76_isOpen_hVg (h : n76_HypSad u Rs R) : IsOpen (n76_hVg u Rs) := by
  have h1 := (n76_continuousOn_fV h (Or.inl rfl)).isOpen_inter_preimage (n76_isOpen_hAset Rs)
    isOpen_Omega
  exact ((n76_continuousOn_fV h (Or.inr rfl)).mono inter_subset_left).isOpen_inter_preimage h1
    isOpen_Omega

lemma n76_differentiableOn_kJ (h : n76_HypSad u Rs R) :
    DifferentiableOn ℂ (kJ u) (n76_hVg u Rs) := by
  rintro p ⟨⟨⟨hs1, hs2⟩, hO1'⟩, hO2'⟩
  have hO1 : ((u (p.2 * p.1), (1 - p.2 ^ 2) * p.1 ^ 2 / 2) : ℂ × ℂ) ∈ Omega := by
    simpa [fV] using hO1'
  have hO2 : ((u (-(p.2 * p.1)), (1 - p.2 ^ 2) * p.1 ^ 2 / 2) : ℂ × ℂ) ∈ Omega := by
    simpa [fV] using hO2'
  refine DifferentiableAt.differentiableWithinAt ?_
  have hE := (lemmaP239_a).1
  have hm : DifferentiableAt ℂ (fun p : ℂ × ℂ ↦ p.2 * p.1) p := by fun_prop
  have hn : DifferentiableAt ℂ (fun p : ℂ × ℂ ↦ -(p.2 * p.1)) p := by fun_prop
  have hx : DifferentiableAt ℂ (fun p : ℂ × ℂ ↦ (1 - p.2 ^ 2) * p.1 ^ 2 / 2) p := by fun_prop
  have du1 : DifferentiableAt ℂ (fun p : ℂ × ℂ ↦ u (p.2 * p.1)) p :=
    DifferentiableAt.comp (g := u) (f := fun p : ℂ × ℂ ↦ p.2 * p.1) p
      (h.diff.differentiableAt (isOpen_ball.mem_nhds hs1)) hm
  have du2 : DifferentiableAt ℂ (fun p : ℂ × ℂ ↦ u (-(p.2 * p.1))) p :=
    DifferentiableAt.comp (g := u) (f := fun p : ℂ × ℂ ↦ -(p.2 * p.1)) p
      (h.diff.differentiableAt (isOpen_ball.mem_nhds hs2)) hn
  have da1 : DifferentiableAt ℂ (fun p : ℂ × ℂ ↦ aS u (p.2 * p.1)) p :=
    DifferentiableAt.comp (g := aS u) (f := fun p : ℂ × ℂ ↦ p.2 * p.1) p (n76_hs_aS h hs1) hm
  have da2 : DifferentiableAt ℂ (fun p : ℂ × ℂ ↦ aS u (-(p.2 * p.1))) p :=
    DifferentiableAt.comp (g := aS u) (f := fun p : ℂ × ℂ ↦ -(p.2 * p.1)) p (n76_hs_aS h hs2) hn
  have de1 : DifferentiableAt ℂ
      (fun p : ℂ × ℂ ↦ Econv (u (p.2 * p.1), (1 - p.2 ^ 2) * p.1 ^ 2 / 2)) p :=
    DifferentiableAt.comp (g := Econv)
      (f := fun p : ℂ × ℂ ↦ ((u (p.2 * p.1), (1 - p.2 ^ 2) * p.1 ^ 2 / 2) : ℂ × ℂ)) p
      ((hE _ hO1).differentiableAt (isOpen_Omega.mem_nhds hO1)) (du1.prodMk hx)
  have de2 : DifferentiableAt ℂ
      (fun p : ℂ × ℂ ↦ Econv (u (-(p.2 * p.1)), (1 - p.2 ^ 2) * p.1 ^ 2 / 2)) p :=
    DifferentiableAt.comp (g := Econv)
      (f := fun p : ℂ × ℂ ↦ ((u (-(p.2 * p.1)), (1 - p.2 ^ 2) * p.1 ^ 2 / 2) : ℂ × ℂ)) p
      ((hE _ hO2).differentiableAt (isOpen_Omega.mem_nhds hO2)) (du2.prodMk hx)
  exact (da1.mul de1).add (da2.mul de2)

lemma n76_mem_hVg (h : n76_HypSad u Rs R) {w : ℂ} (hw : w ∈ closedBall (0 : ℂ) √(2 * R))
    {y : ℝ} (hy : y ∈ Icc (0 : ℝ) 1) : ((w, (y : ℂ)) : ℂ × ℂ) ∈ n76_hVg u Rs := by
  have hR := h.pos
  rw [mem_closedBall, dist_zero_right] at hw
  have hw2 : ‖w‖ ^ 2 / 2 ≤ R := by
    have := pow_le_pow_left₀ (norm_nonneg w) hw 2
    rw [Real.sq_sqrt (by linarith)] at this; linarith
  have hny : ‖(y : ℂ) * w‖ = y * ‖w‖ := by
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hy.1]
  have hy2 : y ^ 2 ≤ 1 := by nlinarith [hy.1, hy.2]
  have hs : ‖(y : ℂ) * w‖ ^ 2 / 2 ≤ R := by
    rw [hny, mul_pow]; nlinarith [sq_nonneg ‖w‖, sq_nonneg y]
  have hs' : ‖-((y : ℂ) * w)‖ ^ 2 / 2 ≤ R := by rwa [norm_neg]
  have hx : ‖(1 - (y : ℂ) ^ 2) * w ^ 2 / 2‖ ≤ R - ‖(y : ℂ) * w‖ ^ 2 / 2 := by
    rw [show (1 - (y : ℂ) ^ 2) = ((1 - y ^ 2 : ℝ) : ℂ) by push_cast; ring, norm_div, norm_mul,
      Complex.norm_real, Real.norm_of_nonneg (by linarith), norm_pow, hny, mul_pow]
    simp only [RCLike.norm_ofNat]
    nlinarith [sq_nonneg ‖w‖, sq_nonneg y]
  have hx' : ‖(1 - (y : ℂ) ^ 2) * w ^ 2 / 2‖ ≤ R - ‖-((y : ℂ) * w)‖ ^ 2 / 2 := by
    rwa [norm_neg]
  refine ⟨⟨⟨n76_hs_ball h hs, n76_hs_ball h hs'⟩, ?_⟩, ?_⟩
  · simpa [fV] using n76_hs_omega h hs hx
  · simpa [fV] using n76_hs_omega h hs' hx'

lemma n76_exists_Bw_diff (h : n76_HypSad u Rs R) :
    ∃ R1, √(2 * R) < R1 ∧ DifferentiableOn ℂ (Bw u) (ball 0 R1) := by
  have hR := h.pos
  set R0 := √(2 * R)
  have hR0 : 0 < R0 := Real.sqrt_pos.2 (by linarith)
  have hR0s : R0 < Rs := (Real.sqrt_lt' h.rspos).2 h.rad
  set K := (fun q : ℂ × ℝ ↦ ((q.1, (q.2 : ℂ)) : ℂ × ℂ)) '' (closedBall (0 : ℂ) R0 ×ˢ Icc 0 1)
  have hK : IsCompact K := ((isCompact_closedBall _ _).prod isCompact_Icc).image (by fun_prop)
  have hKV : K ⊆ n76_hVg u Rs := by rintro _ ⟨q, ⟨h1, h2⟩, rfl⟩; exact n76_mem_hVg h h1 h2
  obtain ⟨δ, hδ, hδV⟩ := hK.exists_thickening_subset_open (n76_isOpen_hVg h) hKV
  set δ' := min δ (Rs - R0)
  have hδ' : 0 < δ' := lt_min hδ (by linarith)
  refine ⟨δ' + R0, by linarith, ?_⟩
  have hU : ∀ w ∈ ball (0 : ℂ) (δ' + R0), ∀ y ∈ Icc (0 : ℝ) 1,
      ((w, (y : ℂ)) : ℂ × ℂ) ∈ n76_hVg u Rs := by
    intro w hw y hy
    rw [← thickening_closedBall hδ' hR0.le, mem_thickening_iff] at hw
    obtain ⟨w0, hw0, hd⟩ := hw
    refine hδV (mem_thickening_iff.2 ⟨(w0, (y : ℂ)), ⟨(w0, y), ⟨hw0, hy⟩, rfl⟩, ?_⟩)
    rw [Prod.dist_eq, dist_self, max_eq_left dist_nonneg]
    exact hd.trans_le (min_le_left _ _)
  have hJ : DifferentiableOn ℂ (Jf u) (ball 0 (δ' + R0)) :=
    integral_holo (n76_isOpen_hVg h) (n76_differentiableOn_kJ h) isOpen_ball hU
  have hsub : ball (0 : ℂ) (δ' + R0) ⊆ ball 0 Rs :=
    ball_subset_ball (by linarith [min_le_right δ (Rs - R0)])
  have ha : DifferentiableOn ℂ (aS u) (ball 0 (δ' + R0)) := fun w hw ↦
    (n76_hs_aS h (hsub hw)).differentiableWithinAt
  have ha' : DifferentiableOn ℂ (fun w ↦ aS u (-w)) (ball 0 (δ' + R0)) := fun w hw ↦ by
    have : -w ∈ ball (0 : ℂ) Rs := by
      rw [mem_ball_zero_iff, norm_neg]; exact mem_ball_zero_iff.1 (hsub hw)
    exact (DifferentiableAt.comp (g := aS u) (f := fun w : ℂ ↦ -w) w
      (n76_hs_aS h this) (by fun_prop)).differentiableWithinAt
  rw [Bw_eq]
  exact ((ha.add ha').add ((differentiableOn_pow 2).mul hJ)).div_const _

/-- `𝔟 = bB u` is holomorphic on a disc of radius `> R`. -/
lemma n76_exists_bB_diff (h : n76_HypSad u Rs R) :
    ∃ ρ', R < ρ' ∧ DifferentiableOn ℂ (bB u) (ball 0 ρ') := by
  have hR := h.pos
  obtain ⟨R1, hR1, hd⟩ := n76_exists_Bw_diff h
  have hR0 : √(2 * R) ^ 2 = 2 * R := Real.sq_sqrt (by linarith)
  have hR0p : 0 < √(2 * R) := Real.sqrt_pos.2 (by linarith)
  have hρ : R < R1 ^ 2 / 2 := by nlinarith
  refine ⟨R1 ^ 2 / 2, hρ, ?_⟩
  have hpos : (0 : ℝ) < R1 ^ 2 / 2 := by linarith
  have hR1 : (0 : ℝ) < R1 := hR0p.trans hR1
  refine (Complex.differentiableOn_compl_singleton_and_continuousAt_iff
    (ball_mem_nhds 0 hpos)).1 ⟨fun σ hσ ↦ ?_, ?_⟩
  · exact (differentiableAt_bB hR1 hd hσ.2 (mem_ball_zero_iff.1 hσ.1)).differentiableWithinAt
  · have h0 : (2 * (0 : ℂ)) ^ (1 / 2 : ℂ) = 0 := by
      rw [mul_zero, zero_cpow (by norm_num)]
    have hB : ContinuousAt (Bw u) ((2 * (0 : ℂ)) ^ (1 / 2 : ℂ)) := by
      rw [h0]; exact (hd.differentiableAt (ball_mem_nhds 0 hR1)).continuousAt
    have hs : ContinuousAt (fun σ : ℂ ↦ (2 * σ) ^ (1 / 2 : ℂ)) 0 := by
      have := Complex.continuousAt_cpow_const_of_re_pos (z := 2 * (0 : ℂ)) (w := 1 / 2)
        (Or.inl (by simp)) (by norm_num)
      exact this.comp (f := fun σ : ℂ ↦ 2 * σ) (by fun_prop)
    exact ContinuousAt.comp (g := Bw u) (f := fun σ : ℂ ↦ (2 * σ) ^ (1 / 2 : ℂ)) hB hs

/-- `1 − e^{iû}` lies in the slit plane on the strip `0 < Re û < 2π`. -/
lemma n76_slit_strip {w : ℂ} (h0 : 0 < w.re) (h1 : w.re < 2 * π) :
    1 - cexp (I * w) ∈ slitPlane := by
  have he : cexp (I * w) = (Real.exp (-w.im) : ℂ) * (Real.cos w.re + Real.sin w.re * I) := by
    rw [show I * w = ((-w.im : ℝ) : ℂ) + (w.re : ℂ) * I by apply Complex.ext <;> simp,
      Complex.exp_add_mul_I, ← ofReal_exp, ← ofReal_cos, ← ofReal_sin]
  have hre : (1 - cexp (I * w)).re = 1 - Real.exp (-w.im) * Real.cos w.re := by
    rw [he, sub_re, one_re, re_ofReal_mul]; simp [Complex.cos_ofReal_re]
  have him : (1 - cexp (I * w)).im = -(Real.exp (-w.im) * Real.sin w.re) := by
    rw [he, sub_im, one_im, im_ofReal_mul]; simp [Complex.sin_ofReal_re]
  rw [mem_slitPlane_iff]
  by_cases hs : Real.sin w.re = 0
  · left
    obtain ⟨k, hk⟩ := Real.sin_eq_zero_iff.1 hs
    have hk1 : (0 : ℝ) < k := by
      have := Real.pi_pos; nlinarith
    have hk2 : (k : ℝ) < 2 := by
      have := Real.pi_pos; nlinarith
    have hk' : k = 1 := by
      have : (0 : ℤ) < k := by exact_mod_cast hk1
      have : k < (2 : ℤ) := by exact_mod_cast hk2
      omega
    rw [hre, ← hk, hk']
    simp only [Int.cast_one, one_mul, Real.cos_pi]
    have := Real.exp_pos (-w.im)
    linarith
  · right
    rw [him, neg_ne_zero]
    exact mul_ne_zero (Real.exp_pos _).ne' hs

/-! ### The conjugate saddle -/

/-- `G̃ = {π − 2.45 < Re û < π + 2.45, −3.2 < Im û < 2.2}`. -/
def n76_Gt : Set ℂ := {v | |v.re - π| < 2.45 ∧ -3.2 < v.im ∧ v.im < 2.2}

/-- `dist(G̃, 2πℤ) ≥ π − 2.45`. -/
lemma n76_infDist_Gt {v : ℂ} (hv : v ∈ n76_Gt) : π - 2.45 ≤ infDist v S2pi := by
  have h0 : (0 : ℂ) ∈ S2pi := ⟨0, by simp⟩
  refine (le_infDist ⟨0, h0⟩).2 fun y hy ↦ ?_
  obtain ⟨k, rfl⟩ := hy
  have hre := abs_lt.1 hv.1
  have h1 : |v.re - 2 * π * k| ≤ dist v (2 * π * k) := by
    rw [dist_eq_norm]
    have := Complex.abs_re_le_norm (v - 2 * π * k)
    simpa using this
  refine le_trans ?_ h1
  rcases le_or_gt k 0 with hk | hk
  · have hk' : (k : ℝ) ≤ 0 := by exact_mod_cast hk
    have h2 : 2 * π * k ≤ 0 := by nlinarith [Real.pi_pos]
    have h3 := Real.pi_gt_three
    rw [abs_of_nonneg (by linarith)]
    linarith
  · have hk' : (1 : ℝ) ≤ k := by exact_mod_cast hk
    have h2 : 2 * π ≤ 2 * π * k := by nlinarith [Real.pi_pos]
    have h3 := Real.pi_gt_three
    rw [abs_of_nonpos (by linarith)]
    linarith

/-- `R_s = 2` (`|𝗌|²/2 < 2.0`) and `R = 1.95`: the inverse `u` of `𝗌` at `û^σ` on `|𝗌| < 2` with
values in `G̃` satisfies `n76_HypSad u 2 1.95`. -/
lemma n76_hypSad_of_Gt {u : ℂ → ℂ} (hd : DifferentiableOn ℂ u (ball 0 2))
    (hm : MapsTo u (ball 0 2) n76_Gt) : n76_HypSad u 2 n76_fR where
  pos := n76_fR_pos
  rspos := by norm_num
  rad := by norm_num [n76_fR]
  diff := hd
  slit s hs := by
    have h := abs_lt.1 (hm hs).1
    exact n76_slit_strip (by linarith [Real.pi_gt_three]) (by linarith [Real.pi_gt_three])
  disc s hs := by
    have hrad : ‖s‖ < 2 := by
      have h1 : ‖s‖ ^ 2 < 2 ^ 2 := by norm_num [n76_fR] at hs ⊢; linarith
      exact (pow_lt_pow_iff_left₀ (norm_nonneg _) (by norm_num) two_ne_zero).1 h1
    have hG := n76_infDist_Gt (hm (mem_ball_zero_iff.2 hrad))
    have hpi := Real.pi_gt_d2
    have h2 : (2 : ℝ) < π * (π - 2.45) := by nlinarith
    have h3 : π * (π - 2.45) ≤ π * infDist (u s) S2pi :=
      mul_le_mul_of_nonneg_left hG Real.pi_pos.le
    have h4 : 0 ≤ ‖s‖ ^ 2 / 2 := by positivity
    norm_num [n76_fR]; linarith

/-- **Lemma P299 (d)** of v230: `𝔟^σ = bB u` is analytic and bounded on `|σ| ≤ 1.95`, and
`|𝔟^σ_j| ≤ K_σ·1.95^{−j}`.

Scope: `u` is any function holomorphic on `|𝗌| < 2` with values in `G̃` (what is used of Lemma
P299 (b); (c) is `n76_infDist_Gt`, `n76_hypSad_of_Gt`); `𝔟^σ = bB u` is the function of §1 of
v230 for this `u` (amplitude `A`, the principal branch on the strip, and `E` of Lemma P239 of
v210). The construction of `u` (Lemma P299 (a), (b)) is not formalised here.

[formalises: v230 Lemma P299 (d, given Lemma P299 (b))] -/
theorem n76_lemP299_d {u : ℂ → ℂ} (hd : DifferentiableOn ℂ u (ball 0 2))
    (hm : MapsTo u (ball 0 2) n76_Gt) :
    AnalyticOnNhd ℂ (bB u) (closedBall 0 n76_fR) ∧
    (∃ K, ∀ σ ∈ closedBall (0 : ℂ) n76_fR, ‖bB u σ‖ ≤ K) ∧
    ∃ K, 0 ≤ K ∧ ∀ j, ‖bj u j‖ ≤ K * n76_fR⁻¹ ^ j := by
  obtain ⟨ρ', hρ', hdiff⟩ := n76_exists_bB_diff (n76_hypSad_of_Gt hd hm)
  have hsub : closedBall (0 : ℂ) n76_fR ⊆ ball 0 ρ' := closedBall_subset_ball hρ'
  have ha : AnalyticOnNhd ℂ (bB u) (closedBall 0 n76_fR) :=
    (hdiff.analyticOnNhd isOpen_ball).mono hsub
  exact ⟨ha, (isCompact_closedBall (0 : ℂ) n76_fR).exists_bound_of_continuousOn ha.continuousOn,
    n76_bj_bound_of n76_fR_pos ha⟩

/-- **Theorem 240** of v230 from Lemma P298 (a) at the conjugate saddle and Lemma P299 (b) (the
inverse `u` on `|𝗌| < 2` with values in `G̃`): (a), (b), (c) as in `n76_thm240`.

[formalises: v230 Theorem 240 (given Lemmas P298 (a) at the conjugate saddle, P299 (b))] -/
theorem n76_thm240_of_P299b {uσ : ℂ → ℂ}
    (hP298 : ∀ j, n76_fT uσ j = n76_rho (-1 / goldenRatio) j)
    (hd : DifferentiableOn ℂ uσ (ball 0 2)) (hm : MapsTo uσ (ball 0 2) n76_Gt) :
    PowerSeries.mk (n76_fT uσ) =
      n76_eS (-1 / 4) * PowerSeries.rescale (-1 : ℂ) (PowerSeries.mk (n76_fT uL)) ∧
    (∃ K, 0 ≤ K ∧ (∀ j, ‖bj uL j‖ ≤ K * n76_fR⁻¹ ^ j) ∧
      AnalyticOnNhd ℂ n76_fB (ball 0 n76_fR) ∧ (∀ σ ∈ ball (0 : ℂ) rhoB, n76_fB σ = bB uL σ) ∧
      (∀ σ ∈ ball (0 : ℂ) n76_fR, ‖n76_fB σ‖ ≤ K / (1 - ‖σ‖ / n76_fR)) ∧
      ∀ σ ∈ ball (0 : ℂ) n76_fR, ∀ J : ℕ,
        ‖n76_fB σ - ∑ j ∈ Finset.range J, bj uL j * σ ^ j‖ ≤
          K * (‖σ‖ / n76_fR) ^ J / (1 - ‖σ‖ / n76_fR)) ∧
    ∃ K, ∀ j : ℕ, ‖V190.aP j‖ ≤ K * j.factorial * n76_fR⁻¹ ^ j ∧
      ‖V190.cR goldenRatio j‖ ≤ K * j.factorial * n76_fR⁻¹ ^ j :=
  n76_thm240 hP298 (n76_lemP299_d hd hm).1

end MockTheta.N76
