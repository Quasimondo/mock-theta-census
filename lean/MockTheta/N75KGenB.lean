module

public import MockTheta.N75KGenA
import Mathlib.Tactic

/-!
# Holomorphy of `𝔟` for an abstract amplitude and kernel

`n75_k_diffOn_bB`: under `n75_k_Hyp A Ke G` and `n75_k_HypL G û R`, the function
`𝔟 = n75_k_bB A Ke û` is holomorphic on `|σ| < R²/2` (the proof of `V211.differentiableOn_bB'`,
Lemma P246 (a) of v211).
-/

@[expose] public section

open Complex Set Filter Topology MeasureTheory Metric
open scoped Real Interval

noncomputable section

namespace MockTheta.N75

open V210 (Omega)

variable {A : ℂ → ℂ} {Ke : ℂ × ℂ → ℂ} {G : Set ℂ} {u : ℂ → ℂ} {R : ℝ}

/-- Where `kJ` is holomorphic. -/
def n75_k_VgL (u : ℂ → ℂ) (R : ℝ) : Set (ℂ × ℂ) :=
  ({p | p.2 * p.1 ∈ ball (0 : ℂ) R ∧ -(p.2 * p.1) ∈ ball (0 : ℂ) R} ∩
    V210.fV u 1 ⁻¹' Omega) ∩ V210.fV u (-1) ⁻¹' Omega

lemma n75_k_isOpen_VgL (hu : n75_k_HypL G u R) : IsOpen (n75_k_VgL u R) := by
  set S : Set (ℂ × ℂ) := {p | p.2 * p.1 ∈ ball (0 : ℂ) R ∧ -(p.2 * p.1) ∈ ball (0 : ℂ) R}
  have hS : IsOpen S :=
    (isOpen_ball.preimage (by fun_prop : Continuous fun p : ℂ × ℂ ↦ p.2 * p.1)).inter
      (isOpen_ball.preimage (by fun_prop : Continuous fun p : ℂ × ℂ ↦ -(p.2 * p.1)))
  have hc : ∀ e : ℂ, (e = 1 ∨ e = -1) → ContinuousOn (V210.fV u e) S := by
    intro e he
    have hm : MapsTo (fun p : ℂ × ℂ ↦ e * (p.2 * p.1)) S (ball (0 : ℂ) R) := by
      intro p hp
      rcases he with rfl | rfl
      · simpa using hp.1
      · simpa using hp.2
    have c1 : ContinuousOn (fun p : ℂ × ℂ ↦ u (e * (p.2 * p.1))) S :=
      ContinuousOn.comp (g := u) (f := fun p : ℂ × ℂ ↦ e * (p.2 * p.1)) (t := ball 0 R)
        hu.diff.continuousOn (by fun_prop) hm
    exact c1.prodMk
      ((by fun_prop : Continuous fun p : ℂ × ℂ ↦ (1 - p.2 ^ 2) * p.1 ^ 2 / 2).continuousOn)
  have h1 := (hc 1 (Or.inl rfl)).isOpen_inter_preimage hS V210.isOpen_Omega
  exact ((hc (-1) (Or.inr rfl)).mono inter_subset_left).isOpen_inter_preimage h1
    V210.isOpen_Omega

lemma n75_k_diffOn_kJ (hK : n75_k_Hyp A Ke G) (hu : n75_k_HypL G u R) :
    DifferentiableOn ℂ (n75_k_kJ A Ke u) (n75_k_VgL u R) := by
  rintro p ⟨⟨⟨hs1, hs2⟩, hO1'⟩, hO2'⟩
  have hO1 : ((u (p.2 * p.1), (1 - p.2 ^ 2) * p.1 ^ 2 / 2) : ℂ × ℂ) ∈ Omega := by
    simpa [V210.fV] using hO1'
  have hO2 : ((u (-(p.2 * p.1)), (1 - p.2 ^ 2) * p.1 ^ 2 / 2) : ℂ × ℂ) ∈ Omega := by
    simpa [V210.fV] using hO2'
  refine DifferentiableAt.differentiableWithinAt ?_
  have hm : DifferentiableAt ℂ (fun p : ℂ × ℂ ↦ p.2 * p.1) p := by fun_prop
  have hn : DifferentiableAt ℂ (fun p : ℂ × ℂ ↦ -(p.2 * p.1)) p := by fun_prop
  have hx : DifferentiableAt ℂ (fun p : ℂ × ℂ ↦ (1 - p.2 ^ 2) * p.1 ^ 2 / 2) p := by fun_prop
  have du1 : DifferentiableAt ℂ (fun p : ℂ × ℂ ↦ u (p.2 * p.1)) p :=
    DifferentiableAt.comp (g := u) (f := fun p : ℂ × ℂ ↦ p.2 * p.1) p
      (hu.diff.differentiableAt (isOpen_ball.mem_nhds hs1)) hm
  have du2 : DifferentiableAt ℂ (fun p : ℂ × ℂ ↦ u (-(p.2 * p.1))) p :=
    DifferentiableAt.comp (g := u) (f := fun p : ℂ × ℂ ↦ -(p.2 * p.1)) p
      (hu.diff.differentiableAt (isOpen_ball.mem_nhds hs2)) hn
  have da1 : DifferentiableAt ℂ (fun p : ℂ × ℂ ↦ n75_k_aS A u (p.2 * p.1)) p :=
    DifferentiableAt.comp (g := n75_k_aS A u) (f := fun p : ℂ × ℂ ↦ p.2 * p.1) p
      (n75_k_diffAt_aS hK hu hs1) hm
  have da2 : DifferentiableAt ℂ (fun p : ℂ × ℂ ↦ n75_k_aS A u (-(p.2 * p.1))) p :=
    DifferentiableAt.comp (g := n75_k_aS A u) (f := fun p : ℂ × ℂ ↦ -(p.2 * p.1)) p
      (n75_k_diffAt_aS hK hu hs2) hn
  have de1 : DifferentiableAt ℂ
      (fun p : ℂ × ℂ ↦ Ke (u (p.2 * p.1), (1 - p.2 ^ 2) * p.1 ^ 2 / 2)) p :=
    DifferentiableAt.comp (g := Ke)
      (f := fun p : ℂ × ℂ ↦ ((u (p.2 * p.1), (1 - p.2 ^ 2) * p.1 ^ 2 / 2) : ℂ × ℂ)) p
      (hK.dK.differentiableAt (V210.isOpen_Omega.mem_nhds hO1)) (du1.prodMk hx)
  have de2 : DifferentiableAt ℂ
      (fun p : ℂ × ℂ ↦ Ke (u (-(p.2 * p.1)), (1 - p.2 ^ 2) * p.1 ^ 2 / 2)) p :=
    DifferentiableAt.comp (g := Ke)
      (f := fun p : ℂ × ℂ ↦ ((u (-(p.2 * p.1)), (1 - p.2 ^ 2) * p.1 ^ 2 / 2) : ℂ × ℂ)) p
      (hK.dK.differentiableAt (V210.isOpen_Omega.mem_nhds hO2)) (du2.prodMk hx)
  exact (da1.mul de1).add (da2.mul de2)

lemma n75_k_mem_VgL (hK : n75_k_Hyp A Ke G) (hu : n75_k_HypL G u R) {w : ℂ}
    (hw : w ∈ ball (0 : ℂ) R) {y : ℝ} (hy : y ∈ Icc (0 : ℝ) 1) :
    ((w, (y : ℂ)) : ℂ × ℂ) ∈ n75_k_VgL u R := by
  have hny : ‖(y : ℂ) * w‖ = y * ‖w‖ := by
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hy.1]
  have hwR := mem_ball_zero_iff.1 hw
  have hs : (y : ℂ) * w ∈ ball (0 : ℂ) R := by
    rw [mem_ball_zero_iff, hny]; nlinarith [norm_nonneg w, hy.1, hy.2]
  have hs' := n75_k_neg_mem_ball hs
  have hR1 := hu.le1
  have hx : ‖(1 - (y : ℂ) ^ 2) * w ^ 2 / 2‖ ≤ 1 / 2 := by
    rw [show (1 - (y : ℂ) ^ 2) = ((1 - y ^ 2 : ℝ) : ℂ) by push_cast; ring, norm_div, norm_mul,
      Complex.norm_real, Real.norm_of_nonneg (by nlinarith [hy.1, hy.2]), norm_pow]
    simp only [RCLike.norm_ofNat]
    have h1 : ‖w‖ ^ 2 ≤ 1 := by nlinarith [norm_nonneg w]
    nlinarith [sq_nonneg y, norm_nonneg w]
  refine ⟨⟨⟨hs, hs'⟩, ?_⟩, ?_⟩
  · simpa [V210.fV] using n75_k_mem_Omega (hK.sub (hu.good hs)) hx
  · simpa [V210.fV] using n75_k_mem_Omega (hK.sub (hu.good hs')) hx

lemma n75_k_Bw_eq (u : ℂ → ℂ) : n75_k_Bw A Ke u = fun w ↦
    ((n75_k_aS A u w + n75_k_aS A u (-w)) + w ^ 2 * n75_k_Jf A Ke u w) / √2 := by
  funext w
  have h2 : (√2 : ℂ) ≠ 0 := ofReal_ne_zero.2 (by positivity)
  rw [← n75_k_sqrt2_Bw]; field_simp

lemma n75_k_diffOn_Bw (hK : n75_k_Hyp A Ke G) (hu : n75_k_HypL G u R) :
    DifferentiableOn ℂ (n75_k_Bw A Ke u) (ball 0 R) := by
  have hJ : DifferentiableOn ℂ (n75_k_Jf A Ke u) (ball 0 R) :=
    V210.integral_holo (n75_k_isOpen_VgL hu) (n75_k_diffOn_kJ hK hu) isOpen_ball
      fun w hw y hy ↦ n75_k_mem_VgL hK hu hw hy
  have ha : DifferentiableOn ℂ (n75_k_aS A u) (ball 0 R) := fun w hw ↦
    (n75_k_diffAt_aS hK hu hw).differentiableWithinAt
  have ha' : DifferentiableOn ℂ (fun w ↦ n75_k_aS A u (-w)) (ball 0 R) := fun w hw ↦
    (DifferentiableAt.comp (g := n75_k_aS A u) (f := fun w : ℂ ↦ -w) w
      (n75_k_diffAt_aS hK hu (n75_k_neg_mem_ball hw)) (by fun_prop)).differentiableWithinAt
  rw [n75_k_Bw_eq]
  exact ((ha.add ha').add ((differentiableOn_pow 2).mul hJ)).div_const _

lemma n75_k_mS_neg (u : ℂ → ℂ) (w x : ℂ) : n75_k_mS A Ke u (-w) x = n75_k_mS A Ke u w x := by
  simp only [n75_k_mS, neg_neg]; ring

lemma n75_k_Bw_neg (u : ℂ → ℂ) (w : ℂ) : n75_k_Bw A Ke u (-w) = n75_k_Bw A Ke u w := by
  simp only [n75_k_Bw, neg_neg, neg_sq, mul_neg, n75_k_mS_neg]; ring

lemma n75_k_Bw_of_sq (u : ℂ → ℂ) {w z : ℂ} (h : w ^ 2 = z) :
    n75_k_Bw A Ke u w = n75_k_Bw A Ke u (z ^ (1 / 2 : ℂ)) := by
  have h2 := V210.sq_cpow_half z
  have : (w - z ^ (1 / 2 : ℂ)) * (w + z ^ (1 / 2 : ℂ)) = 0 := by
    linear_combination h - h2
  rcases mul_eq_zero.1 this with h3 | h3
  · rw [sub_eq_zero.1 h3]
  · rw [eq_neg_of_add_eq_zero_left h3, n75_k_Bw_neg]

lemma n75_k_diffAt_bB {R1 : ℝ} (hR : 0 < R1)
    (hd : DifferentiableOn ℂ (n75_k_Bw A Ke u) (ball 0 R1))
    {σ0 : ℂ} (hσ0 : σ0 ≠ 0) (hσ : ‖σ0‖ < R1 ^ 2 / 2) :
    DifferentiableAt ℂ (n75_k_bB A Ke u) σ0 := by
  set c := (2 * σ0) ^ (1 / 2 : ℂ) with hc
  have hc2 : c ^ 2 = 2 * σ0 := V210.sq_cpow_half _
  have hc0 : c ≠ 0 := fun h ↦ by
    rw [h] at hc2
    have : (2 : ℂ) * σ0 = 0 := by rw [← hc2]; ring
    exact hσ0 ((mul_eq_zero.1 this).resolve_left two_ne_zero)
  have hcc : c ^ 2 ≠ 0 := pow_ne_zero 2 hc0
  set g : ℂ → ℂ := fun σ ↦ c * (2 * σ / c ^ 2) ^ (1 / 2 : ℂ)
  have hg : n75_k_bB A Ke u = n75_k_Bw A Ke u ∘ g := by
    funext σ
    simp only [Function.comp, n75_k_bB, g]
    refine (n75_k_Bw_of_sq u ?_).symm
    rw [mul_pow, V210.sq_cpow_half (2 * σ / c ^ 2)]; exact mul_div_cancel₀ _ hcc
  have hg0 : g σ0 = c := by
    simp only [g]; rw [← hc2, div_self hcc, one_cpow, mul_one]
  have hgd : DifferentiableAt ℂ g σ0 := by
    have h1 : 2 * σ0 / c ^ 2 ∈ slitPlane := by
      rw [← hc2, div_self hcc]; exact one_mem_slitPlane
    exact (differentiableAt_const _).mul
      ((by fun_prop : DifferentiableAt ℂ (fun σ ↦ 2 * σ / c ^ 2) σ0).cpow
        (differentiableAt_const _) h1)
  have hcR : c ∈ ball (0 : ℂ) R1 := by
    rw [mem_ball_zero_iff]
    have h1 : ‖c‖ ^ 2 < R1 ^ 2 := by
      rw [hc, V210.norm_cpow_half, norm_mul]; simp only [RCLike.norm_ofNat]; linarith
    exact (pow_lt_pow_iff_left₀ (norm_nonneg _) hR.le two_ne_zero).1 h1
  rw [hg]
  refine DifferentiableAt.comp (g := n75_k_Bw A Ke u) (f := g) σ0 ?_ hgd
  rw [hg0]; exact hd.differentiableAt (isOpen_ball.mem_nhds hcR)

/-- **Holomorphy of `𝔟`** (Lemma P246 (a) of v211 for `A`, `Ke`): `𝔟` is holomorphic on
`|σ| < R²/2`. -/
lemma n75_k_diffOn_bB (hK : n75_k_Hyp A Ke G) (hu : n75_k_HypL G u R) :
    DifferentiableOn ℂ (n75_k_bB A Ke u) (ball 0 (R ^ 2 / 2)) := by
  have hd := n75_k_diffOn_Bw hK hu
  have hR := hu.pos
  have hpos : (0 : ℝ) < R ^ 2 / 2 := by positivity
  refine (Complex.differentiableOn_compl_singleton_and_continuousAt_iff
    (ball_mem_nhds 0 hpos)).1 ⟨fun σ hσ ↦ ?_, ?_⟩
  · exact (n75_k_diffAt_bB hR hd hσ.2 (mem_ball_zero_iff.1 hσ.1)).differentiableWithinAt
  · have h0 : (2 * (0 : ℂ)) ^ (1 / 2 : ℂ) = 0 := by
      rw [mul_zero, zero_cpow (by norm_num)]
    have hB : ContinuousAt (n75_k_Bw A Ke u) ((2 * (0 : ℂ)) ^ (1 / 2 : ℂ)) := by
      rw [h0]; exact (hd.differentiableAt (ball_mem_nhds 0 hR)).continuousAt
    have hs : ContinuousAt (fun σ : ℂ ↦ (2 * σ) ^ (1 / 2 : ℂ)) 0 := by
      have := Complex.continuousAt_cpow_const_of_re_pos (z := 2 * (0 : ℂ)) (w := 1 / 2)
        (Or.inl (by simp)) (by norm_num)
      exact this.comp (f := fun σ : ℂ ↦ 2 * σ) (by fun_prop)
    exact ContinuousAt.comp (g := n75_k_Bw A Ke u) (f := fun σ : ℂ ↦ (2 * σ) ^ (1 / 2 : ℂ)) hB hs

end MockTheta.N75
