module

public import MockTheta.Z9T120
public import MockTheta.Z9Inv
import Mathlib.Tactic

/-!
# v110 Theorem 120 for the contours `C(y₀; θ₁, θ₂)`, the whole Theorem 120, and v118 Lemma P99

Notation of v110, `MockTheta.Z9Phi`, `MockTheta.Z9Inv`. `C(y₀; θ₁, θ₂)` comes in along
`y₀ + e^{iθ₁}ℝ₊` and leaves along `y₀ + e^{iθ₂}ℝ₊` (`z9_IC`), `π/2 + β < θ₁ < π`,
`0 < θ₂ < π/2 − β`, `β = arg b`, with all poles above it.

The proof follows the text with straight segments in place of arcs. In the coordinates
`y = i(μb + ν/b)` the directions `e^{iθ₁}`, `e^{iθ₂}` lie in the regions (c) `μ > 0 > ν` and
(a) `μ < 0 < ν` of Lemma P90, where the integrand decays (`z9_norm_G_le_c`, `z9_norm_G_le_a`;
the second by the inversion relation). The apex is moved to the apex `y₀′` of a `Γ(δ, δ)` in
two translations (half-strips without poles), and the rays are then rotated onto those of
`Γ(δ, δ)` (sectors without poles); the holomorphic integrand `G` of `MockTheta.Z9Inv` agrees
with `F` off a countable set, so the ray integrals are those of `F`.
-/

@[expose] public section

open Complex Set Filter Topology MeasureTheory QSeries.Analytic

noncomputable section

namespace MockTheta.Z9

open MockTheta.V118C MockTheta.Z7
open scoped Real

variable {x : ℂ}

/-! ### Directions -/

lemma z9_b_re_im_pos (hx : 0 < x.im) : 0 < (z9_b x).re ∧ 0 < (z9_b x).im := by
  have h := Complex.sqrt_eq_real_add_ite (a := x)
  rw [ite_eq_left hx.le, one_mul] at h
  have hlt := Complex.abs_re_lt_norm.2 hx.ne'
  have h1 : 0 < (‖x‖ + x.re) / 2 := by have := neg_abs_le x.re; linarith
  have h2 : 0 < (‖x‖ - x.re) / 2 := by have := le_abs_self x.re; linarith
  have hre : (z9_b x).re = Real.sqrt ((‖x‖ + x.re) / 2) := by
    rw [z9_b, h]; simp
  have him : (z9_b x).im = Real.sqrt ((‖x‖ - x.re) / 2) := by
    rw [z9_b, h]; simp
  exact ⟨hre ▸ Real.sqrt_pos.2 h1, him ▸ Real.sqrt_pos.2 h2⟩

/-- `β = arg b ∈ (0, π/2)`. -/
lemma z9_arg_b (hx : 0 < x.im) : 0 < arg (z9_b x) ∧ arg (z9_b x) < π / 2 := by
  obtain ⟨h1, h2⟩ := z9_b_re_im_pos hx
  refine ⟨lt_of_le_of_ne (arg_nonneg_iff.2 h2.le) fun h ↦ ?_,
    arg_lt_pi_div_two_iff.2 (Or.inl h1)⟩
  exact h2.ne' (arg_eq_zero_iff.1 h.symm).2

lemma z9_normSq_eq (hx : 0 < x.im) : normSq x = ‖z9_b x‖ ^ 4 := by
  have h := z9_b_sq hx
  conv_lhs => rw [← h]
  rw [normSq_eq_norm_sq, norm_pow]; ring

lemma z9_cM_exp (θ : ℝ) :
    z9_cM x (cexp (θ * I)) = -(‖z9_b x‖ * Real.cos (θ + arg (z9_b x))) / x.im := by
  rw [z9_cM]
  congr 2
  conv_lhs => rw [← norm_mul_exp_arg_mul_I (z9_b x)]
  rw [mul_assoc, ← Complex.exp_add, show (arg (z9_b x) : ℂ) * I + θ * I =
    ((θ + arg (z9_b x) : ℝ) : ℂ) * I by push_cast; ring, re_ofReal_mul, exp_ofReal_mul_I_re]

lemma z9_cN_exp (hx : 0 < x.im) (θ : ℝ) :
    z9_cN x (cexp (θ * I)) = ‖z9_b x‖ ^ 3 * Real.cos (θ - arg (z9_b x)) / x.im := by
  have hb := norm_pos_iff.2 (z9_b_ne_zero hx)
  rw [z9_cN, z9_normSq_eq hx]
  have e : cexp (θ * I) / z9_b x =
      ((‖z9_b x‖⁻¹ : ℝ) : ℂ) * cexp (((θ - arg (z9_b x) : ℝ) : ℂ) * I) := by
    conv_lhs => rw [← norm_mul_exp_arg_mul_I (z9_b x)]
    rw [ofReal_sub, sub_mul, Complex.exp_sub, ofReal_inv]
    field_simp
  rw [e, re_ofReal_mul, exp_ofReal_mul_I_re]
  field_simp

/-- `cos²(θ + β) − cos²(θ − β) = −4 sin θ cos θ sin β cos β`. -/
lemma z9_cos_sq_sub (θ β : ℝ) :
    Real.cos (θ + β) ^ 2 - Real.cos (θ - β) ^ 2 =
      -(4 * (Real.sin θ * Real.cos θ) * (Real.sin β * Real.cos β)) := by
  rw [Real.cos_add, Real.cos_sub]; ring

/-- The coordinates `(m₁, n₁)` of `e^{iθ₁}`, `π/2 + β < θ₁ < π`: region (c) with decay. -/
lemma z9_dir_c (hx : 0 < x.im) {θ : ℝ} (h1 : π / 2 + arg (z9_b x) < θ) (h1' : θ < π) :
    0 < z9_cM x (cexp (θ * I)) ∧ z9_cN x (cexp (θ * I)) < 0 ∧
      z9_cN x (cexp (θ * I)) ^ 2 < normSq x * z9_cM x (cexp (θ * I)) ^ 2 := by
  obtain ⟨hβ0, hβ1⟩ := z9_arg_b hx
  rw [z9_cM_exp, z9_cN_exp hx, z9_normSq_eq hx]
  have hpi := Real.pi_pos
  set β := arg (z9_b x)
  have hb := norm_pos_iff.2 (z9_b_ne_zero hx)
  have c1 : Real.cos (θ + β) < 0 :=
    Real.cos_neg_of_pi_div_two_lt_of_lt (by linarith) (by linarith)
  have c2 : Real.cos (θ - β) < 0 :=
    Real.cos_neg_of_pi_div_two_lt_of_lt (by linarith) (by linarith)
  have s1 : 0 < Real.sin θ := Real.sin_pos_of_pos_of_lt_pi (by linarith) h1'
  have c3 : Real.cos θ < 0 := Real.cos_neg_of_pi_div_two_lt_of_lt (by linarith) (by linarith)
  have s2 : 0 < Real.sin β := Real.sin_pos_of_pos_of_lt_pi hβ0 (by linarith)
  have c4 : 0 < Real.cos β := Real.cos_pos_of_mem_Ioo ⟨by linarith, hβ1⟩
  have hd := z9_cos_sq_sub θ β
  refine ⟨div_pos (neg_pos.2 (mul_neg_of_pos_of_neg hb c1)) hx,
    div_neg_of_neg_of_pos (mul_neg_of_pos_of_neg (pow_pos hb 3) c2) hx, ?_⟩
  rw [div_pow, div_pow, ← mul_div_assoc, div_lt_div_iff_of_pos_right (by positivity)]
  have : Real.cos (θ - β) ^ 2 < Real.cos (θ + β) ^ 2 := by
    have := mul_pos (mul_pos s1 (neg_pos.2 c3)) (mul_pos s2 c4); nlinarith
  have hb6 : 0 < ‖z9_b x‖ ^ 6 := by positivity
  nlinarith

/-- The coordinates `(m₂, n₂)` of `e^{iθ₂}`, `0 < θ₂ < π/2 − β`: region (a) with decay. -/
lemma z9_dir_a (hx : 0 < x.im) {θ : ℝ} (h2 : 0 < θ) (h2' : θ < π / 2 - arg (z9_b x)) :
    z9_cM x (cexp (θ * I)) < 0 ∧ 0 < z9_cN x (cexp (θ * I)) ∧
      normSq x * z9_cM x (cexp (θ * I)) ^ 2 < z9_cN x (cexp (θ * I)) ^ 2 := by
  obtain ⟨hβ0, hβ1⟩ := z9_arg_b hx
  rw [z9_cM_exp, z9_cN_exp hx, z9_normSq_eq hx]
  have hpi := Real.pi_pos
  set β := arg (z9_b x)
  have hb := norm_pos_iff.2 (z9_b_ne_zero hx)
  have c1 : 0 < Real.cos (θ + β) := Real.cos_pos_of_mem_Ioo ⟨by linarith, by linarith⟩
  have c2 : 0 < Real.cos (θ - β) := Real.cos_pos_of_mem_Ioo ⟨by linarith, by linarith⟩
  have s1 : 0 < Real.sin θ := Real.sin_pos_of_pos_of_lt_pi h2 (by linarith)
  have c3 : 0 < Real.cos θ := Real.cos_pos_of_mem_Ioo ⟨by linarith, by linarith⟩
  have s2 : 0 < Real.sin β := Real.sin_pos_of_pos_of_lt_pi hβ0 (by linarith)
  have c4 : 0 < Real.cos β := Real.cos_pos_of_mem_Ioo ⟨by linarith, hβ1⟩
  have hd := z9_cos_sq_sub θ β
  refine ⟨div_neg_of_neg_of_pos (neg_neg_of_pos (mul_pos hb c1)) hx,
    div_pos (by positivity) hx, ?_⟩
  rw [div_pow, div_pow, ← mul_div_assoc, div_lt_div_iff_of_pos_right (by positivity)]
  have : Real.cos (θ + β) ^ 2 < Real.cos (θ - β) ^ 2 := by
    have := mul_pos (mul_pos s1 c3) (mul_pos s2 c4); nlinarith
  have hb6 : 0 < ‖z9_b x‖ ^ 6 := by positivity
  nlinarith

/-! ### Gaussian decay along rays and far sides -/

lemma z9_exp_affine {P Q c K κ : ℝ} (hc : 0 ≤ c) {m n μ ν R : ℝ} (hm : |m| ≤ K) (hn : |n| ≤ K)
    (hμ : |μ| ≤ K) (hν : |ν| ≤ K) (hR : 0 ≤ R) (hq : P * m ^ 2 + Q * n ^ 2 ≤ -κ) :
    P * (m * R + μ) ^ 2 + Q * (n * R + ν) ^ 2 + c * (|m * R + μ| + |n * R + ν|) ≤
      -(κ * R ^ 2) + (2 * (|P| + |Q|) * K ^ 2 + 2 * c * K) * R +
        ((|P| + |Q|) * K ^ 2 + 2 * c * K) := by
  have hK : 0 ≤ K := (abs_nonneg _).trans hm
  have aux : ∀ P m μ : ℝ, |m| ≤ K → |μ| ≤ K →
      P * (m * R + μ) ^ 2 ≤ P * m ^ 2 * R ^ 2 + 2 * |P| * K ^ 2 * R + |P| * K ^ 2 := by
    intro P m μ hm hμ
    have e1 : P * m * μ ≤ |P| * K ^ 2 := by
      calc P * m * μ ≤ |P * m * μ| := le_abs_self _
        _ = |P| * |m| * |μ| := by rw [abs_mul, abs_mul]
        _ ≤ |P| * K * K := by gcongr
        _ = _ := by ring
    have hμ2 : μ ^ 2 ≤ K ^ 2 := by rw [← sq_abs μ]; exact pow_le_pow_left₀ (abs_nonneg _) hμ 2
    have e2 : P * μ ^ 2 ≤ |P| * K ^ 2 :=
      (mul_le_mul_of_nonneg_right (le_abs_self P) (sq_nonneg _)).trans
        (mul_le_mul_of_nonneg_left hμ2 (abs_nonneg _))
    have e3 := mul_le_mul_of_nonneg_right e1 hR
    nlinarith
  have aff : ∀ m μ : ℝ, |m| ≤ K → |μ| ≤ K → |m * R + μ| ≤ K * R + K := fun m μ hm hμ ↦
    (abs_add_le _ _).trans (by
      rw [abs_mul, abs_of_nonneg hR]
      nlinarith)
  have h1 := aux P m μ hm hμ
  have h2 := aux Q n ν hn hν
  have h3 := mul_le_mul_of_nonneg_left (add_le_add (aff m μ hm hμ) (aff n ν hn hν)) hc
  have h4 := mul_le_mul_of_nonneg_right hq (sq_nonneg R)
  nlinarith

lemma z9_pt_aff (P₀ Q₀ m n r : ℝ) :
    z9_pt x P₀ Q₀ + r * z9_pt x m n = z9_pt x (m * r + P₀) (n * r + Q₀) := by
  simp only [z9_pt]; push_cast; ring

lemma z9_c0_nonneg (x u : ℂ) : 0 ≤ z9_c0 x u := by unfold z9_c0; positivity

/-- From a region bound `C·exp(PM² + QN² + c₀(|M| + |N|))` to `C′e^{−κR² + LR}`. -/
lemma z9_bound_affine {f : ℂ → ℂ} {P Q C K κ : ℝ} (hC : 0 < C) (u : ℂ)
    {m n μ ν R : ℝ} (hm : |m| ≤ K) (hn : |n| ≤ K) (hμ : |μ| ≤ K) (hν : |ν| ≤ K) (hR : 0 ≤ R)
    (hq : P * m ^ 2 + Q * n ^ 2 ≤ -κ)
    (hb : ‖f (z9_pt x (m * R + μ) (n * R + ν))‖ ≤ C * Real.exp (P * (m * R + μ) ^ 2 +
      Q * (n * R + ν) ^ 2 + z9_c0 x u * (|m * R + μ| + |n * R + ν|))) :
    ‖f (z9_pt x (m * R + μ) (n * R + ν))‖ ≤
      C * Real.exp ((|P| + |Q|) * K ^ 2 + 2 * z9_c0 x u * K) *
        Real.exp (-(κ * R ^ 2) + (2 * (|P| + |Q|) * K ^ 2 + 2 * z9_c0 x u * K) * R) := by
  refine hb.trans ?_
  rw [mul_assoc, ← Real.exp_add]
  refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_) hC.le
  have := z9_exp_affine (z9_c0_nonneg x u) hm hn hμ hν hR hq
  linarith

/-- Region (a) bound in the form `P M² + Q N²`. -/
lemma z9_norm_G_le_a' (hx : 0 < x.im) (u : ℂ) {δ : ℝ} (hδ : 0 < δ) :
    ∃ C > 0, ∀ M N : ℝ, M ≤ 1 / 2 - δ → 0 ≤ N → ‖z9_G x u (z9_pt x M N)‖ ≤
      C * Real.exp (π / 2 * x.im * M ^ 2 + -(z9_lam x / 4) * N ^ 2 +
        z9_c0 x u * (|M| + |N|)) := by
  obtain ⟨C, hC, h⟩ := z9_norm_G_le_a hx u hδ
  exact ⟨C, hC, fun M N hM hN ↦ (h M N hM hN).trans_eq (by ring_nf)⟩

/-- Region (c) bound in the form `P M² + Q N²`. -/
lemma z9_norm_G_le_c' (hx : 0 < x.im) (u : ℂ) {δ : ℝ} (hδ : 0 < δ) :
    ∃ C > 0, ∀ M N : ℝ, 0 ≤ M → N ≤ 1 / 2 - δ → ‖z9_G x u (z9_pt x M N)‖ ≤
      C * Real.exp (-(π / 2 * x.im) * M ^ 2 + z9_lam x / 4 * N ^ 2 +
        z9_c0 x u * (|M| + |N|)) := by
  obtain ⟨C, hC, h⟩ := z9_norm_G_le_c hx u hδ
  exact ⟨C, hC, fun M N hM hN ↦ (h M N hM hN).trans_eq (by ring_nf)⟩

/-- Far sides in a region where `‖G‖ ≤ C·exp(PM² + QN² + c₀(|M| + |N|))` tend to `0`. -/
lemma z9_tendsto_far {u : ℂ} {Reg : ℝ → ℝ → Prop} {P Q C : ℝ} (hC : 0 < C)
    (hG : ∀ M N, Reg M N → ‖z9_G x u (z9_pt x M N)‖ ≤
      C * Real.exp (P * M ^ 2 + Q * N ^ 2 + z9_c0 x u * (|M| + |N|)))
    {a c : ℝ → ℂ} {κ K K' : ℝ} (hκ : 0 < κ)
    (hlen : ∀ᶠ R in atTop, ‖c R - a R‖ ≤ K' * (R + 1))
    (hpts : ∀ᶠ R in atTop, ∀ t ∈ Icc (0 : ℝ) 1, ∃ m n μ ν : ℝ, |m| ≤ K ∧ |n| ≤ K ∧
      |μ| ≤ K ∧ |ν| ≤ K ∧ P * m ^ 2 + Q * n ^ 2 ≤ -κ ∧ Reg (m * R + μ) (n * R + ν) ∧
      a R + t * (c R - a R) = z9_pt x (m * R + μ) (n * R + ν)) :
    Tendsto (fun R ↦ segInt (z9_G x u) (a R) (c R)) atTop (𝓝 0) := by
  refine tendsto_segInt_zero (C := C * Real.exp ((|P| + |Q|) * K ^ 2 + 2 * z9_c0 x u * K))
    (L := 2 * (|P| + |Q|) * K ^ 2 + 2 * z9_c0 x u * K) hκ hlen ?_
  filter_upwards [hpts, eventually_ge_atTop 0] with R hR hR0 t ht
  obtain ⟨m, n, μ, ν, hm, hn, hμ, hν, hq, hreg, he⟩ := hR t ht
  rw [he]
  exact z9_bound_affine hC u hm hn hμ hν hR0 hq (hG _ _ hreg)

/-- Rays in a region where `‖G‖ ≤ C·exp(PM² + QN² + c₀(|M| + |N|))` far out, without
poles on them, are integrable. -/
lemma z9_integrable_ray (hx : 0 < x.im) {u : ℂ} {Reg : ℝ → ℝ → Prop} {P Q C : ℝ} (hC : 0 < C)
    (hG : ∀ M N, Reg M N → ‖z9_G x u (z9_pt x M N)‖ ≤
      C * Real.exp (P * M ^ 2 + Q * N ^ 2 + z9_c0 x u * (|M| + |N|)))
    {P₀ Q₀ m n κ : ℝ} (hκ : 0 < κ) (hq : P * m ^ 2 + Q * n ^ 2 ≤ -κ)
    (hpf : ∀ r : ℝ, 0 ≤ r → m * r + P₀ < 1 / 2 ∨ n * r + Q₀ < 1 / 2)
    (hreg' : ∀ᶠ r in atTop, Reg (m * r + P₀) (n * r + Q₀)) :
    IntegrableOn (fun r : ℝ ↦ z9_G x u (z9_pt x P₀ Q₀ + r * z9_pt x m n) * z9_pt x m n)
      (Ioi 0) := by
  obtain ⟨r₀, hreg⟩ := eventually_atTop.1 hreg'
  set K := max (max |m| |n|) (max |P₀| |Q₀|)
  refine integrableOn_ray_of_bound (r₀ := max r₀ 0)
    (C := C * Real.exp ((|P| + |Q|) * K ^ 2 + 2 * z9_c0 x u * K))
    (L := 2 * (|P| + |Q|) * K ^ 2 + 2 * z9_c0 x u * K) (fun r hr ↦ ?_) hκ fun r hr ↦ ?_
  · rw [z9_pt_aff]
    refine (z9_differentiableAt_G hx u ?_).continuousAt
    rw [z9_cM_pt hx, z9_cN_pt hx]; exact hpf r hr
  · rw [z9_pt_aff]
    exact z9_bound_affine hC u (K := K) (le_max_of_le_left (le_max_left _ _))
      (le_max_of_le_left (le_max_right _ _)) (le_max_of_le_right (le_max_left _ _))
      (le_max_of_le_right (le_max_right _ _)) ((le_max_right _ _).trans hr) hq
      (hG _ _ (hreg r ((le_max_left _ _).trans hr)))

lemma z9_ev_c {m n : ℝ} (hm : 0 < m) (hn : n < 0) (P₀ Q₀ δ : ℝ) (hδ : δ ≤ 1 / 2) :
    ∀ᶠ r in atTop, 0 ≤ m * r + P₀ ∧ n * r + Q₀ ≤ 1 / 2 - δ := by
  filter_upwards [(tendsto_id.const_mul_atTop hm).eventually_ge_atTop |P₀|,
    (tendsto_id.const_mul_atTop (neg_pos.2 hn)).eventually_ge_atTop (|Q₀| + 1)] with r h1 h2
  simp only [id] at h1 h2
  exact ⟨by linarith [neg_abs_le P₀], by linarith [le_abs_self Q₀]⟩

lemma z9_ev_a {m n : ℝ} (hm : m < 0) (hn : 0 < n) (P₀ Q₀ δ : ℝ) (hδ : δ ≤ 1 / 2) :
    ∀ᶠ r in atTop, m * r + P₀ ≤ 1 / 2 - δ ∧ 0 ≤ n * r + Q₀ := by
  filter_upwards [(tendsto_id.const_mul_atTop (neg_pos.2 hm)).eventually_ge_atTop (|P₀| + 1),
    (tendsto_id.const_mul_atTop hn).eventually_ge_atTop |Q₀|] with r h1 h2
  simp only [id] at h1 h2
  exact ⟨by linarith [le_abs_self P₀], by linarith [neg_abs_le Q₀]⟩

/-- Along a ray, `F` and `G` have the same integral. -/
lemma z9_integral_F_eq_G (hx : 0 < x.im) (u p d : ℂ) (hd : d ≠ 0) :
    ∫ r in Ioi (0 : ℝ), z9_F x u (p + r * d) * d =
      ∫ r in Ioi (0 : ℝ), z9_G x u (p + r * d) * d := by
  have hinj : Function.Injective fun r : ℝ ↦ p + r * d := fun a c h ↦ by
    have := mul_right_cancel₀ hd (add_left_cancel h)
    exact_mod_cast this
  have hc := (z9_G_eq_F_off hx u).preimage hinj
  refine setIntegral_congr_ae measurableSet_Ioi ?_
  filter_upwards [measure_eq_zero_iff_ae_notMem.1 (hc.measure_zero volume)] with r hr _
  simp only [mem_preimage, mem_ofPred_eq, not_not] at hr
  rw [hr]

lemma z9_abs_tm {τ t' t m : ℝ} (hτ : τ ∈ Icc (0 : ℝ) 1) (h0 : 0 ≤ t') (ht : t' ≤ t) :
    |τ * t' * m| ≤ t * |m| := by
  rw [abs_mul, abs_mul, abs_of_nonneg hτ.1, abs_of_nonneg h0]
  have := abs_nonneg m
  have : τ * t' ≤ t := by nlinarith [hτ.2]
  nlinarith

/-! ### Theorem 120 for `C(y₀; θ₁, θ₂)` -/

/-- `∫_{C(y₀;θ₁,θ₂)} F(y) dy`: in along `y₀ + e^{iθ₁}ℝ₊`, out along `y₀ + e^{iθ₂}ℝ₊`. -/
def z9_IC (x u y₀ : ℂ) (θ₁ θ₂ : ℝ) : ℂ :=
  (∫ r in Ioi (0 : ℝ), z9_F x u (y₀ + r * cexp (θ₂ * I)) * cexp (θ₂ * I)) -
    ∫ r in Ioi (0 : ℝ), z9_F x u (y₀ + r * cexp (θ₁ * I)) * cexp (θ₁ * I)

lemma z9_pt3 (P Q m n m' n' a c : ℝ) :
    z9_pt x P Q + a * z9_pt x m n + c * z9_pt x m' n' =
      z9_pt x (P + a * m + c * m') (Q + a * n + c * n') := by
  simp only [z9_pt]; push_cast; ring

lemma z9_y0_eq (hx : 0 < x.im) (δ₁ δ₂ : ℝ) :
    z9_y0 x δ₁ δ₂ = z9_pt x (1 / 2 - δ₁) (1 / 2 - δ₂) := by
  have := z9_y0_add hx δ₁ δ₂ 0 0
  simp only [ofReal_zero, zero_mul, add_zero] at this
  exact this

lemma z9_e1_eq (x : ℂ) : z9_e1 x = z9_pt x 0 1 := by simp [z9_e1, z9_pt, div_eq_mul_inv]

lemma z9_e2_eq (x : ℂ) : z9_e2 x = z9_pt x 1 0 := by simp [z9_e2, z9_pt]

lemma z9_lenR (g v w : ℂ) : ∀ᶠ R : ℝ in atTop, ‖g + R * w - (g + R * v)‖ ≤ ‖w - v‖ * (R + 1) := by
  filter_upwards [eventually_ge_atTop 0] with R hR
  rw [show g + R * w - (g + R * v) = (R : ℂ) * (w - v) by ring, norm_mul, Complex.norm_real,
    Real.norm_of_nonneg hR]
  nlinarith [norm_nonneg (w - v)]

lemma z9_hAB (hx : 0 < x.im) : π / 2 * x.im = z9_lam x / 4 * normSq x := by
  have := normSq_pos.2 (z9_ne_zero hx)
  unfold z9_lam; field_simp; norm_num

/-- The far sides `[y₀′ + Re^{iθ₂}, y₀′ + Ri/b]` of the sector between the outgoing rays. -/
lemma z9_far_rot_a (hx : 0 < x.im) (u : ℂ) {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ ≤ 1 / 2)
    {m₂ n₂ : ℝ} (hm₂ : m₂ < 0) (hk₂ : normSq x * m₂ ^ 2 < n₂ ^ 2) (hn₂ : 0 < n₂) :
    Tendsto (fun R : ℝ ↦ segInt (z9_G x u)
      (z9_pt x (1 / 2 - δ) (1 / 2 - δ) + R * z9_pt x m₂ n₂)
      (z9_pt x (1 / 2 - δ) (1 / 2 - δ) + R * z9_pt x 0 1)) atTop (𝓝 0) := by
  obtain ⟨Ca, hCa, hGa⟩ := z9_norm_G_le_a' hx u hδ0
  have hB : 0 < z9_lam x / 4 := by have := z9_lam_pos hx; positivity
  have hρ : normSq x = ‖x‖ ^ 2 := normSq_eq_norm_sq x
  have hρ0 : 0 < ‖x‖ := norm_pos_iff.2 (z9_ne_zero hx)
  have ha2 : ‖x‖ * -m₂ < n₂ := by
    by_contra h; push Not at h
    have := mul_pos hρ0 (neg_pos.2 hm₂); rw [hρ] at hk₂; nlinarith
  obtain ⟨η, hηa, hηb, hη0⟩ : ∃ η : ℝ, η ≤ n₂ - ‖x‖ * -m₂ ∧ η ≤ 1 ∧ 0 < η :=
    ⟨min (n₂ - ‖x‖ * -m₂) 1, min_le_left _ _, min_le_right _ _, lt_min (by linarith) one_pos⟩
  set K := 2 + |m₂| + |n₂|
  have hK2 : |1 / 2 - δ| ≤ K := by
    rw [abs_of_nonneg (by linarith)]; linarith [abs_nonneg m₂, abs_nonneg n₂]
  refine z9_tendsto_far (Reg := fun M N ↦ M ≤ 1 / 2 - δ ∧ 0 ≤ N) hCa
    (fun M N h ↦ hGa M N h.1 h.2) (κ := z9_lam x / 4 * η ^ 2) (by positivity) (K := K)
    (z9_lenR _ _ _) ?_
  filter_upwards [eventually_ge_atTop 0] with R hR τ hτ
  have h1τ : 0 ≤ 1 - τ := by linarith [hτ.2]
  have hw : 0 ≤ (1 - τ) * -m₂ := mul_nonneg h1τ (by linarith)
  refine ⟨(1 - τ) * m₂, (1 - τ) * n₂ + τ, 1 / 2 - δ, 1 / 2 - δ, ?_, ?_, hK2, hK2, ?_,
    ⟨?_, ?_⟩, ?_⟩
  · rw [abs_mul, abs_of_nonneg h1τ]
    have := mul_le_of_le_one_left (abs_nonneg m₂) (by linarith [hτ.1] : 1 - τ ≤ 1)
    linarith [abs_nonneg n₂]
  · refine (abs_add_le _ _).trans ?_
    rw [abs_mul, abs_of_nonneg h1τ, abs_of_nonneg hτ.1]
    have := mul_le_of_le_one_left (abs_nonneg n₂) (by linarith [hτ.1] : 1 - τ ≤ 1)
    linarith [abs_nonneg m₂, hτ.2]
  · have e1 := mul_le_mul_of_nonneg_left hηa h1τ
    have e2 := mul_le_mul_of_nonneg_left hηb hτ.1
    have d1 : η ≤ (1 - τ) * n₂ + τ - ‖x‖ * ((1 - τ) * -m₂) := by linarith
    have d2 : η ≤ (1 - τ) * n₂ + τ + ‖x‖ * ((1 - τ) * -m₂) := by
      have := mul_nonneg hρ0.le hw; linarith
    have d3 := mul_le_mul d1 d2 hη0.le (by linarith)
    have d4 := mul_le_mul_of_nonneg_left d3 hB.le
    rw [z9_hAB hx, hρ]
    linarith
  · have := mul_nonneg hw hR; linarith
  · have := mul_nonneg (by nlinarith [hτ.1] : 0 ≤ (1 - τ) * n₂ + τ) hR; linarith
  · simp only [z9_pt]; push_cast; ring

/-- The far sides `[y₀′ + Re^{iθ₁}, y₀′ + Rib]` of the sector between the incoming rays. -/
lemma z9_far_rot_c (hx : 0 < x.im) (u : ℂ) {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ ≤ 1 / 2)
    {m₁ n₁ : ℝ} (hm₁ : 0 < m₁) (hk₁ : n₁ ^ 2 < normSq x * m₁ ^ 2) (hn₁ : n₁ < 0) :
    Tendsto (fun R : ℝ ↦ segInt (z9_G x u)
      (z9_pt x (1 / 2 - δ) (1 / 2 - δ) + R * z9_pt x m₁ n₁)
      (z9_pt x (1 / 2 - δ) (1 / 2 - δ) + R * z9_pt x 1 0)) atTop (𝓝 0) := by
  obtain ⟨Cc, hCc, hGc⟩ := z9_norm_G_le_c' hx u hδ0
  have hB : 0 < z9_lam x / 4 := by have := z9_lam_pos hx; positivity
  have hρ : normSq x = ‖x‖ ^ 2 := normSq_eq_norm_sq x
  have hρ0 : 0 < ‖x‖ := norm_pos_iff.2 (z9_ne_zero hx)
  have hc1 : -n₁ < ‖x‖ * m₁ := by
    by_contra h; push Not at h
    have := mul_pos hρ0 hm₁; rw [hρ] at hk₁; nlinarith
  obtain ⟨η, hηa, hηb, hη0⟩ : ∃ η : ℝ, η ≤ ‖x‖ * m₁ + n₁ ∧ η ≤ ‖x‖ ∧ 0 < η :=
    ⟨min (‖x‖ * m₁ + n₁) ‖x‖, min_le_left _ _, min_le_right _ _, lt_min (by linarith) hρ0⟩
  set K := 2 + |m₁| + |n₁|
  have hK2 : |1 / 2 - δ| ≤ K := by
    rw [abs_of_nonneg (by linarith)]; linarith [abs_nonneg m₁, abs_nonneg n₁]
  refine z9_tendsto_far (Reg := fun M N ↦ 0 ≤ M ∧ N ≤ 1 / 2 - δ) hCc
    (fun M N h ↦ hGc M N h.1 h.2) (κ := z9_lam x / 4 * η ^ 2) (by positivity) (K := K)
    (z9_lenR _ _ _) ?_
  filter_upwards [eventually_ge_atTop 0] with R hR τ hτ
  have h1τ : 0 ≤ 1 - τ := by linarith [hτ.2]
  have hw : 0 ≤ (1 - τ) * -n₁ := mul_nonneg h1τ (by linarith)
  refine ⟨(1 - τ) * m₁ + τ, (1 - τ) * n₁, 1 / 2 - δ, 1 / 2 - δ, ?_, ?_, hK2, hK2, ?_,
    ⟨?_, ?_⟩, ?_⟩
  · refine (abs_add_le _ _).trans ?_
    rw [abs_mul, abs_of_nonneg h1τ, abs_of_nonneg hτ.1]
    have := mul_le_of_le_one_left (abs_nonneg m₁) (by linarith [hτ.1] : 1 - τ ≤ 1)
    linarith [abs_nonneg n₁, hτ.2]
  · rw [abs_mul, abs_of_nonneg h1τ]
    have := mul_le_of_le_one_left (abs_nonneg n₁) (by linarith [hτ.1] : 1 - τ ≤ 1)
    linarith [abs_nonneg m₁]
  · have e1 := mul_le_mul_of_nonneg_left hηa h1τ
    have e2 := mul_le_mul_of_nonneg_left hηb hτ.1
    have d1 : η ≤ ‖x‖ * ((1 - τ) * m₁ + τ) - (1 - τ) * -n₁ := by linarith
    have d2 : η ≤ ‖x‖ * ((1 - τ) * m₁ + τ) + (1 - τ) * -n₁ := by linarith
    have d3 := mul_le_mul d1 d2 hη0.le (by linarith)
    have d4 := mul_le_mul_of_nonneg_left d3 hB.le
    rw [z9_hAB hx, hρ]
    linarith
  · have := mul_nonneg (by nlinarith [hτ.1] : 0 ≤ (1 - τ) * m₁ + τ) hR; linarith
  · have := mul_nonneg hw hR; linarith
  · simp only [z9_pt]; push_cast; ring

set_option maxHeartbeats 1600000 in
-- one long proof: six contour moves, each with its bounds, in the same coordinates
/-- **Theorem 120 of v110** for the contours `C(y₀; θ₁, θ₂)`: `∫_C F(y) dy = 𝓡(u)`.

[formalises: v110 Theorem 120 (the contours C(y₀; θ₁, θ₂))]

Scope: `Im x > 0`, every `u ∈ ℂ`, `b = x^{1/2}` principal, `β = arg b`,
`π/2 + β < θ₁ < π`, `0 < θ₂ < π/2 − β`; "all poles above" is the hypothesis that every pole
`c_b + i(mb + n/b)`, `m, n ≥ 0`, is `y₀ + se^{iθ₁} + te^{iθ₂}` with `s, t > 0`.
`∫_C` is `∫₀^∞ F(y₀ + re^{iθ₂})e^{iθ₂} dr − ∫₀^∞ F(y₀ + re^{iθ₁})e^{iθ₁} dr` (`z9_IC`; both
converge absolutely). The inversion relation of `Φ_b`, which the text assumes, is proved
(`z9_inversion`, from Jacobi's triple product and the transformation of `θ`). Straight
segments replace the arcs of the text: two translations of the apex and two rotations of
the rays carry `C` to `Γ(δ, δ)`. -/
theorem z9_theorem120_C (hx : 0 < x.im) (u : ℂ) {y₀ : ℂ} {θ₁ θ₂ : ℝ}
    (h1 : π / 2 + arg (z9_b x) < θ₁) (h1' : θ₁ < π) (h2 : 0 < θ₂)
    (h2' : θ₂ < π / 2 - arg (z9_b x))
    (hP : ∀ m n : ℕ, ∃ s t : ℝ, 0 < s ∧ 0 < t ∧
      z9_pt x (m + 1 / 2) (n + 1 / 2) = y₀ + s * cexp (θ₁ * I) + t * cexp (θ₂ * I)) :
    z9_IC x u y₀ θ₁ θ₂ = z7_R120 x u := by
  obtain ⟨hm₁, hn₁, hk₁⟩ := z9_dir_c hx h1 h1'
  obtain ⟨hm₂, hn₂, hk₂⟩ := z9_dir_a hx h2 h2'
  obtain ⟨s, t, hs, ht, hst⟩ := hP 0 0
  have hD1 := z9_pt_coord hx (cexp (θ₁ * I))
  have hD2 := z9_pt_coord hx (cexp (θ₂ * I))
  have hY0 := z9_pt_coord hx y₀
  have hD1ne : z9_pt x (z9_cM x (cexp (θ₁ * I))) (z9_cN x (cexp (θ₁ * I))) ≠ 0 := by
    rw [hD1]; exact exp_ne_zero _
  have hD2ne : z9_pt x (z9_cM x (cexp (θ₂ * I))) (z9_cN x (cexp (θ₂ * I))) ≠ 0 := by
    rw [hD2]; exact exp_ne_zero _
  set m₁ := z9_cM x (cexp (θ₁ * I))
  set n₁ := z9_cN x (cexp (θ₁ * I))
  set m₂ := z9_cM x (cexp (θ₂ * I))
  set n₂ := z9_cN x (cexp (θ₂ * I))
  set M₀ := z9_cM x y₀
  set N₀ := z9_cN x y₀
  rw [z9_IC, ← hD1, ← hD2, ← hY0]
  rw [← hD1, ← hD2, ← hY0, z9_pt3] at hst
  have eM : 1 / 2 = M₀ + s * m₁ + t * m₂ := by
    have := congrArg (z9_cM x) hst; rw [z9_cM_pt hx, z9_cM_pt hx] at this
    push_cast at this; linarith
  have eN : 1 / 2 = N₀ + s * n₁ + t * n₂ := by
    have := congrArg (z9_cN x) hst; rw [z9_cN_pt hx, z9_cN_pt hx] at this
    push_cast at this; linarith
  clear_value m₁ n₁ m₂ n₂ M₀ N₀
  have hns : 0 < normSq x := normSq_pos.2 (z9_ne_zero hx)
  have hAB : π / 2 * x.im = z9_lam x / 4 * normSq x := by unfold z9_lam; field_simp; norm_num
  have hB : 0 < z9_lam x / 4 := by have := z9_lam_pos hx; positivity
  have hA : 0 < π / 2 * x.im := by have := Real.pi_pos; positivity
  have hdet : 0 < m₁ * n₂ - m₂ * n₁ := by
    have a1 : m₂ ^ 2 * n₁ ^ 2 < m₂ ^ 2 * (normSq x * m₁ ^ 2) :=
      mul_lt_mul_of_pos_left hk₁ (by nlinarith)
    have a2 : normSq x * m₂ ^ 2 * m₁ ^ 2 < n₂ ^ 2 * m₁ ^ 2 :=
      mul_lt_mul_of_pos_right hk₂ (by nlinarith)
    have a3 : 0 < m₂ * n₁ := mul_pos_of_neg_of_neg hm₂ hn₁
    have a4 : 0 < m₁ * n₂ := mul_pos hm₁ hn₂
    nlinarith
  -- no poles below `C`
  have hpf : ∀ α γ : ℝ, (α < s ∨ γ < t) →
      M₀ + α * m₁ + γ * m₂ < 1 / 2 ∨ N₀ + α * n₁ + γ * n₂ < 1 / 2 := by
    intro α γ hαγ
    by_contra hc
    push Not at hc
    obtain ⟨hM, hN⟩ := hc
    have u1 : (α - s) * (m₁ * n₂ - m₂ * n₁) =
        n₂ * (M₀ + α * m₁ + γ * m₂ - 1 / 2) - m₂ * (N₀ + α * n₁ + γ * n₂ - 1 / 2) := by
      linear_combination n₂ * eM - m₂ * eN
    have u2 : (γ - t) * (m₁ * n₂ - m₂ * n₁) =
        m₁ * (N₀ + α * n₁ + γ * n₂ - 1 / 2) - n₁ * (M₀ + α * m₁ + γ * m₂ - 1 / 2) := by
      linear_combination m₁ * eN - n₁ * eM
    have v1 : 0 ≤ (α - s) * (m₁ * n₂ - m₂ * n₁) := by
      rw [u1]; nlinarith
    have v2 : 0 ≤ (γ - t) * (m₁ * n₂ - m₂ * n₁) := by
      rw [u2]; nlinarith
    rcases hαγ with h | h
    · nlinarith
    · nlinarith
  -- the apex `y₀′ = c_b − δ(1 + i)…` of `Γ(δ, δ)`
  set det := m₁ * n₂ - m₂ * n₁ with hdet_def
  set k₁ := (n₂ - m₂) / det with hk₁_def
  set k₂ := (m₁ - n₁) / det with hk₂_def
  have hk₁0 : 0 < k₁ := div_pos (by linarith) hdet
  have hk₂0 : 0 < k₂ := div_pos (by linarith) hdet
  have ek1 : k₁ * m₁ + k₂ * m₂ = 1 := by
    rw [hk₁_def, hk₂_def]; field_simp; rw [hdet_def]; ring
  have ek2 : k₁ * n₁ + k₂ * n₂ = 1 := by
    rw [hk₁_def, hk₂_def]; field_simp; rw [hdet_def]; ring
  set δ := min (1 / 2) (min (s / (2 * k₁)) (t / (2 * k₂))) with hδ_def
  have hδ0 : 0 < δ := lt_min (by norm_num) (lt_min (by positivity) (by positivity))
  have hδ1 : δ ≤ 1 / 2 := min_le_left _ _
  have hδs : δ * k₁ ≤ s / 2 := by
    have : δ ≤ s / (2 * k₁) := (min_le_right _ _).trans (min_le_left _ _)
    rw [le_div_iff₀ (by positivity)] at this; linarith
  have hδt : δ * k₂ ≤ t / 2 := by
    have : δ ≤ t / (2 * k₂) := (min_le_right _ _).trans (min_le_right _ _)
    rw [le_div_iff₀ (by positivity)] at this; linarith
  set s' := s - δ * k₁ with hs'_def
  set t' := t - δ * k₂ with ht'_def
  have hs' : 0 < s' := by linarith
  have hs's : s' < s := by have := mul_pos hδ0 hk₁0; linarith
  have ht' : 0 < t' := by linarith
  have ht't : t' < t := by have := mul_pos hδ0 hk₂0; linarith
  have eGM : M₀ + s' * m₁ + t' * m₂ = 1 / 2 - δ := by linear_combination -eM - δ * ek1
  have eGN : N₀ + s' * n₁ + t' * n₂ = 1 / 2 - δ := by linear_combination -eN - δ * ek2
  clear_value δ s' t'
  -- bounds
  obtain ⟨Ca, hCa, hGa⟩ := z9_norm_G_le_a' hx u hδ0
  obtain ⟨Cc, hCc, hGc⟩ := z9_norm_G_le_c' hx u hδ0
  have hGa' : ∀ M N : ℝ, (M ≤ 1 / 2 - δ ∧ 0 ≤ N) → ‖z9_G x u (z9_pt x M N)‖ ≤
      Ca * Real.exp (π / 2 * x.im * M ^ 2 + -(z9_lam x / 4) * N ^ 2 +
        z9_c0 x u * (|M| + |N|)) := fun M N h ↦ hGa M N h.1 h.2
  have hGc' : ∀ M N : ℝ, (0 ≤ M ∧ N ≤ 1 / 2 - δ) → ‖z9_G x u (z9_pt x M N)‖ ≤
      Cc * Real.exp (-(π / 2 * x.im) * M ^ 2 + z9_lam x / 4 * N ^ 2 +
        z9_c0 x u * (|M| + |N|)) := fun M N h ↦ hGc M N h.1 h.2
  have hκc : 0 < z9_lam x / 4 * (normSq x * m₁ ^ 2 - n₁ ^ 2) := mul_pos hB (by linarith)
  have hqc : -(π / 2 * x.im) * m₁ ^ 2 + z9_lam x / 4 * n₁ ^ 2 ≤
      -(z9_lam x / 4 * (normSq x * m₁ ^ 2 - n₁ ^ 2)) := le_of_eq (by rw [hAB]; ring)
  have hκa : 0 < z9_lam x / 4 * (n₂ ^ 2 - normSq x * m₂ ^ 2) := mul_pos hB (by linarith)
  have hqa : π / 2 * x.im * m₂ ^ 2 + -(z9_lam x / 4) * n₂ ^ 2 ≤
      -(z9_lam x / 4 * (n₂ ^ 2 - normSq x * m₂ ^ 2)) := le_of_eq (by rw [hAB]; ring)
  -- the rays
  have rayc : ∀ P₀ Q₀ α₀ γ₀ : ℝ, γ₀ < t → M₀ + α₀ * m₁ + γ₀ * m₂ = P₀ →
      N₀ + α₀ * n₁ + γ₀ * n₂ = Q₀ → IntegrableOn (fun r : ℝ ↦
        z9_G x u (z9_pt x P₀ Q₀ + r * z9_pt x m₁ n₁) * z9_pt x m₁ n₁) (Ioi 0) :=
    fun P₀ Q₀ α₀ γ₀ hγ hP hQ ↦ z9_integrable_ray hx hCc hGc' hκc hqc
      (fun r _ ↦ (hpf (α₀ + r) γ₀ (Or.inr hγ)).imp (fun h ↦ by linarith) fun h ↦ by linarith)
      (z9_ev_c hm₁ hn₁ P₀ Q₀ δ hδ1)
  have raya : ∀ P₀ Q₀ α₀ γ₀ : ℝ, α₀ < s → M₀ + α₀ * m₁ + γ₀ * m₂ = P₀ →
      N₀ + α₀ * n₁ + γ₀ * n₂ = Q₀ → IntegrableOn (fun r : ℝ ↦
        z9_G x u (z9_pt x P₀ Q₀ + r * z9_pt x m₂ n₂) * z9_pt x m₂ n₂) (Ioi 0) :=
    fun P₀ Q₀ α₀ γ₀ hα hP hQ ↦ z9_integrable_ray hx hCa hGa' hκa hqa
      (fun r _ ↦ (hpf α₀ (γ₀ + r) (Or.inl hα)).imp (fun h ↦ by linarith) fun h ↦ by linarith)
      (z9_ev_a hm₂ hn₂ P₀ Q₀ δ hδ1)
  have iY0D1 := rayc M₀ N₀ 0 0 ht (by ring) (by ring)
  have iY1D1 := rayc (M₀ + t' * m₂) (N₀ + t' * n₂) 0 t' ht't (by ring) (by ring)
  have iG0D1 := rayc (1 / 2 - δ) (1 / 2 - δ) s' t' ht't eGM eGN
  have iY0D2 := raya M₀ N₀ 0 0 hs (by ring) (by ring)
  have iY1D2 := raya (M₀ + t' * m₂) (N₀ + t' * n₂) 0 t' hs (by ring) (by ring)
  have iG0D2 := raya (1 / 2 - δ) (1 / 2 - δ) s' t' hs's eGM eGN
  have iG0E1 : IntegrableOn (fun r : ℝ ↦ z9_G x u (z9_pt x (1 / 2 - δ) (1 / 2 - δ) +
      r * z9_pt x 0 1) * z9_pt x 0 1) (Ioi 0) :=
    z9_integrable_ray hx hCa hGa' hB (by ring_nf; rfl) (fun r _ ↦ Or.inl (by linarith))
      (by filter_upwards [eventually_ge_atTop 0] with r hr; constructor <;> linarith)
  have iG0E2 : IntegrableOn (fun r : ℝ ↦ z9_G x u (z9_pt x (1 / 2 - δ) (1 / 2 - δ) +
      r * z9_pt x 1 0) * z9_pt x 1 0) (Ioi 0) :=
    z9_integrable_ray hx hCc hGc' hA (by ring_nf; rfl) (fun r _ ↦ Or.inr (by linarith))
      (by filter_upwards [eventually_ge_atTop 0] with r hr; constructor <;> linarith)
  -- the far sides of the half-strips
  set K := 2 + |M₀| + |N₀| + |m₁| + |n₁| + |m₂| + |n₂| + s * |m₁| + s * |n₁| + t * |m₂| +
    t * |n₂| with hK
  have k1 : 0 ≤ s * |m₁| := by positivity
  have k2 : 0 ≤ s * |n₁| := by positivity
  have k3 : 0 ≤ t * |m₂| := by positivity
  have k4 : 0 ≤ t * |n₂| := by positivity
  have k5 := abs_nonneg M₀
  have k6 := abs_nonneg N₀
  have k7 := abs_nonneg m₁
  have k8 := abs_nonneg n₁
  have k9 := abs_nonneg m₂
  have k10 := abs_nonneg n₂
  have ev1 : ∀ᶠ R in atTop, K ≤ m₁ * R ∧ K ≤ -n₁ * R ∧ K ≤ -m₂ * R ∧ K ≤ n₂ * R ∧ 0 ≤ R := by
    filter_upwards [(tendsto_id.const_mul_atTop hm₁).eventually_ge_atTop K,
      (tendsto_id.const_mul_atTop (neg_pos.2 hn₁)).eventually_ge_atTop K,
      (tendsto_id.const_mul_atTop (neg_pos.2 hm₂)).eventually_ge_atTop K,
      (tendsto_id.const_mul_atTop hn₂).eventually_ge_atTop K, eventually_ge_atTop 0]
      with R a b c d e
    exact ⟨a, b, c, d, e⟩
  have hlen : ∀ (h₀ : ℝ) (y v w : ℂ), 0 ≤ h₀ → ∀ᶠ R : ℝ in atTop,
      ‖y + R * v + h₀ * w - (y + R * v)‖ ≤ h₀ * ‖w‖ * (R + 1) := by
    intro h₀ y v w hh
    filter_upwards [eventually_ge_atTop 0] with R hR
    rw [add_sub_cancel_left, norm_mul, Complex.norm_real, Real.norm_of_nonneg hh]
    nlinarith [mul_nonneg hh (norm_nonneg w)]
  have farc : ∀ P₀ Q₀ h₀ pm pn : ℝ, 0 ≤ h₀ →
      (∀ τ ∈ Icc (0 : ℝ) 1, |P₀ + τ * h₀ * pm| ≤ K ∧ |Q₀ + τ * h₀ * pn| ≤ K) →
      Tendsto (fun R : ℝ ↦ segInt (z9_G x u) (z9_pt x P₀ Q₀ + R * z9_pt x m₁ n₁)
        (z9_pt x P₀ Q₀ + R * z9_pt x m₁ n₁ + h₀ * z9_pt x pm pn)) atTop (𝓝 0) := by
    intro P₀ Q₀ h₀ pm pn hh hb
    refine z9_tendsto_far hCc hGc' hκc (K := K) (hlen h₀ _ _ _ hh) ?_
    filter_upwards [ev1] with R ⟨e1, e2, e3, e4, e5⟩ τ hτ
    obtain ⟨b1, b2⟩ := hb τ hτ
    refine ⟨m₁, n₁, P₀ + τ * h₀ * pm, Q₀ + τ * h₀ * pn, by linarith, by linarith, b1, b2, hqc,
      ⟨by linarith [neg_abs_le (P₀ + τ * h₀ * pm)],
        by linarith [le_abs_self (Q₀ + τ * h₀ * pn)]⟩, ?_⟩
    simp only [z9_pt]; push_cast; ring
  have fara : ∀ P₀ Q₀ h₀ pm pn : ℝ, 0 ≤ h₀ →
      (∀ τ ∈ Icc (0 : ℝ) 1, |P₀ + τ * h₀ * pm| ≤ K ∧ |Q₀ + τ * h₀ * pn| ≤ K) →
      Tendsto (fun R : ℝ ↦ segInt (z9_G x u) (z9_pt x P₀ Q₀ + R * z9_pt x m₂ n₂)
        (z9_pt x P₀ Q₀ + R * z9_pt x m₂ n₂ + h₀ * z9_pt x pm pn)) atTop (𝓝 0) := by
    intro P₀ Q₀ h₀ pm pn hh hb
    refine z9_tendsto_far hCa hGa' hκa (K := K) (hlen h₀ _ _ _ hh) ?_
    filter_upwards [ev1] with R ⟨e1, e2, e3, e4, e5⟩ τ hτ
    obtain ⟨b1, b2⟩ := hb τ hτ
    refine ⟨m₂, n₂, P₀ + τ * h₀ * pm, Q₀ + τ * h₀ * pn, by linarith, by linarith, b1, b2, hqa,
      ⟨by linarith [le_abs_self (P₀ + τ * h₀ * pm)],
        by linarith [neg_abs_le (Q₀ + τ * h₀ * pn)]⟩, ?_⟩
    simp only [z9_pt]; push_cast; ring
  have tm₂ : |t' * m₂| ≤ t * |m₂| := by
    simpa using z9_abs_tm (τ := 1) ⟨zero_le_one, le_rfl⟩ ht'.le ht't.le (m := m₂)
  have tn₂ : |t' * n₂| ≤ t * |n₂| := by
    simpa using z9_abs_tm (τ := 1) ⟨zero_le_one, le_rfl⟩ ht'.le ht't.le (m := n₂)
  have b0 : ∀ τ ∈ Icc (0 : ℝ) 1, |M₀ + τ * t' * m₂| ≤ K ∧ |N₀ + τ * t' * n₂| ≤ K :=
    fun τ hτ ↦ ⟨(abs_add_le _ _).trans (by linarith [z9_abs_tm hτ ht'.le ht't.le (m := m₂)]),
      (abs_add_le _ _).trans (by linarith [z9_abs_tm hτ ht'.le ht't.le (m := n₂)])⟩
  have b1 : ∀ τ ∈ Icc (0 : ℝ) 1,
      |M₀ + t' * m₂ + τ * s' * m₁| ≤ K ∧ |N₀ + t' * n₂ + τ * s' * n₁| ≤ K :=
    fun τ hτ ↦ ⟨(abs_add_le _ _).trans (by
        linarith [z9_abs_tm hτ hs'.le hs's.le (m := m₁), abs_add_le M₀ (t' * m₂)]),
      (abs_add_le _ _).trans (by
        linarith [z9_abs_tm hτ hs'.le hs's.le (m := n₁), abs_add_le N₀ (t' * n₂)])⟩
  have hfar1 := farc M₀ N₀ t' m₂ n₂ ht'.le b0
  have hfar2 := fara M₀ N₀ t' m₂ n₂ ht'.le b0
  have hfar3 := fara (M₀ + t' * m₂) (N₀ + t' * n₂) s' m₁ n₁ hs'.le b1
  have hfar4 := farc (M₀ + t' * m₂) (N₀ + t' * n₂) s' m₁ n₁ hs'.le b1
  have hfar5 := z9_far_rot_a hx u hδ0 hδ1 hm₂ hk₂ hn₂
  have hfar6 := z9_far_rot_c hx u hδ0 hδ1 hm₁ hk₁ hn₁
  -- the six moves
  have hY1 : z9_pt x M₀ N₀ + (t' : ℂ) * z9_pt x m₂ n₂ = z9_pt x (M₀ + t' * m₂) (N₀ + t' * n₂) := by
    simp only [z9_pt]; push_cast; ring
  have hG0 : z9_pt x (M₀ + t' * m₂) (N₀ + t' * n₂) + (s' : ℂ) * z9_pt x m₁ n₁ =
      z9_pt x (1 / 2 - δ) (1 / 2 - δ) := by
    rw [z9_pt_aff]; congr 1 <;> linarith
  have dG : ∀ P Q : ℝ, (P < 1 / 2 ∨ Q < 1 / 2) → DifferentiableAt ℂ (z9_G x u) (z9_pt x P Q) :=
    fun P Q h ↦ z9_differentiableAt_G hx u (by rw [z9_cM_pt hx, z9_cN_pt hx]; exact h)
  have S1 := integral_ray_translate (f := z9_G x u) (y₀ := z9_pt x M₀ N₀) (v := z9_pt x m₁ n₁)
    (w := z9_pt x m₂ n₂) ht'.le (fun a _ c hc ↦ by
      rw [z9_pt3]; exact dG _ _ (hpf a c (Or.inr (lt_of_le_of_lt hc.2 ht't))))
    hfar1 iY0D1 (by rw [hY1]; exact iY1D1)
  have S2 := integral_ray_translate (f := z9_G x u) (y₀ := z9_pt x M₀ N₀) (v := z9_pt x m₂ n₂)
    (w := z9_pt x m₂ n₂) ht'.le (fun a _ c _ ↦ by
      rw [z9_pt3]; exact dG _ _ ((hpf 0 (a + c) (Or.inl hs)).imp (fun h ↦ by linarith)
        fun h ↦ by linarith))
    hfar2 iY0D2 (by rw [hY1]; exact iY1D2)
  rw [hY1] at S1 S2
  have S3 := integral_ray_translate (f := z9_G x u) (y₀ := z9_pt x (M₀ + t' * m₂) (N₀ + t' * n₂))
    (v := z9_pt x m₂ n₂) (w := z9_pt x m₁ n₁) hs'.le (fun a ha c hc ↦ by
      rw [z9_pt3]; exact dG _ _ ((hpf c (t' + a) (Or.inl (lt_of_le_of_lt hc.2 hs's))).imp
        (fun h ↦ by linarith) fun h ↦ by linarith))
    hfar3 iY1D2 (by rw [hG0]; exact iG0D2)
  have S4 := integral_ray_translate (f := z9_G x u) (y₀ := z9_pt x (M₀ + t' * m₂) (N₀ + t' * n₂))
    (v := z9_pt x m₁ n₁) (w := z9_pt x m₁ n₁) hs'.le (fun a ha c hc ↦ by
      rw [z9_pt3]; exact dG _ _ ((hpf (a + c) t' (Or.inr ht't)).imp
        (fun h ↦ by linarith) fun h ↦ by linarith))
    hfar4 iY1D1 (by rw [hG0]; exact iG0D1)
  rw [hG0] at S3 S4
  have S5 := integral_ray_rotate (f := z9_G x u) (g := z9_pt x (1 / 2 - δ) (1 / 2 - δ))
    (v := z9_pt x m₂ n₂) (w := z9_pt x 0 1) (fun a ha c hc ↦ by
      rw [z9_pt3]; exact dG _ _ (Or.inl (by nlinarith))) hfar5 iG0D2 iG0E1
  have S6 := integral_ray_rotate (f := z9_G x u) (g := z9_pt x (1 / 2 - δ) (1 / 2 - δ))
    (v := z9_pt x m₁ n₁) (w := z9_pt x 1 0) (fun a ha c hc ↦ by
      rw [z9_pt3]; exact dG _ _ (Or.inr (by nlinarith))) hfar6 iG0D1 iG0E2
  -- Theorem 120 for `Γ(δ, δ)`
  have hE1 : z9_pt x 0 1 ≠ 0 := by rw [← z9_e1_eq]; simp [z9_e1, z9_b_ne_zero hx]
  have hE2 : z9_pt x 1 0 ≠ 0 := by rw [← z9_e2_eq]; simp [z9_e2, z9_b_ne_zero hx]
  have T := z9_theorem120_Gamma hx u hδ0 hδ1 hδ0 hδ1
  rw [z9_IGamma, z9_y0_eq hx, z9_e1_eq, z9_e2_eq, z9_integral_F_eq_G hx u _ _ hE1,
    z9_integral_F_eq_G hx u _ _ hE2] at T
  rw [z9_integral_F_eq_G hx u _ _ hD2ne, z9_integral_F_eq_G hx u _ _ hD1ne]
  linear_combination S2 - S1 + S3 - S4 + S5 - S6 + T

/-! ### The whole Theorem 120 and Lemma P99 -/

/-- **Theorem 120 of v110**: for every `u`, the integral of
`F(y) = Φ_b(y)e^{−πiy²/2 + 2πiuy}` over the contours `Γ(δ₁, δ₂)`, `0 < δ₁, δ₂ ≤ ½`, and
`C(y₀; θ₁, θ₂)`, `π/2 + β < θ₁ < π`, `0 < θ₂ < π/2 − β`, all poles above, is
`−ib·e^{−πic_b²/2 + 2πiuc_b}·((Q)∞/(Q̃)∞)·[EẼ + EÕ + OẼ − OÕ]`.

[formalises: v110 Theorem 120]

Scope: `Im x > 0`; as in `z9_theorem120_Gamma` and `z9_theorem120_C`. The inversion relation
that the text takes as given is proved (`z9_inversion`). -/
theorem z9_theorem120 (hx : 0 < x.im) (u : ℂ) :
    (∀ δ₁ δ₂ : ℝ, 0 < δ₁ → δ₁ ≤ 1 / 2 → 0 < δ₂ → δ₂ ≤ 1 / 2 →
      z9_IGamma x u δ₁ δ₂ = z7_R120 x u) ∧
    ∀ (y₀ : ℂ) (θ₁ θ₂ : ℝ), π / 2 + arg (z9_b x) < θ₁ → θ₁ < π → 0 < θ₂ →
      θ₂ < π / 2 - arg (z9_b x) →
      (∀ m n : ℕ, ∃ s t : ℝ, 0 < s ∧ 0 < t ∧
        z9_pt x (m + 1 / 2) (n + 1 / 2) = y₀ + s * cexp (θ₁ * I) + t * cexp (θ₂ * I)) →
      z9_IC x u y₀ θ₁ θ₂ = z7_R120 x u :=
  ⟨fun _ _ h1 h1' h2 h2' ↦ z9_theorem120_Gamma hx u h1 h1' h2 h2',
    fun _ _ _ h1 h1' h2 h2' hP ↦ z9_theorem120_C hx u h1 h1' h2 h2' hP⟩

/-- **Lemma P99 (ii) of v118**: at `u = ct/(2πb)`, the integral of Theorem 120 over its
contours is `e^{π²/(12t) + iπc − t(1/48 + c/2)}·M_c`.

[formalises: v118 Lemma P99 (ii)]

Scope: `Im x > 0`, `c` real, `t = −2πix`, `b = x^{1/2}` principal; the contours and integrals
of `z9_theorem120`; `M_c = A_c·Ẽ(Ỹ_c) + B_c·Õ(Ỹ_c)` (`cM`). -/
theorem z9_lemmaP99_ii (hx : 0 < x.im) (c : ℝ) :
    (∀ δ₁ δ₂ : ℝ, 0 < δ₁ → δ₁ ≤ 1 / 2 → 0 < δ₂ → δ₂ ≤ 1 / 2 →
      z9_IGamma x (c * z7_t x / (2 * π * z9_b x)) δ₁ δ₂ =
        cexp (π ^ 2 / (12 * z7_t x) + I * π * c - z7_t x * (1 / 48 + c / 2)) * cM x c) ∧
    ∀ (y₀ : ℂ) (θ₁ θ₂ : ℝ), π / 2 + arg (z9_b x) < θ₁ → θ₁ < π → 0 < θ₂ →
      θ₂ < π / 2 - arg (z9_b x) →
      (∀ m n : ℕ, ∃ s t : ℝ, 0 < s ∧ 0 < t ∧
        z9_pt x (m + 1 / 2) (n + 1 / 2) = y₀ + s * cexp (θ₁ * I) + t * cexp (θ₂ * I)) →
      z9_IC x (c * z7_t x / (2 * π * z9_b x)) y₀ θ₁ θ₂ =
        cexp (π ^ 2 / (12 * z7_t x) + I * π * c - z7_t x * (1 / 48 + c / 2)) * cM x c := by
  have h := z9_theorem120 hx (c * z7_t x / (2 * π * z9_b x))
  have e : z7_R120 x (c * z7_t x / (2 * π * z9_b x)) =
      cexp (π ^ 2 / (12 * z7_t x) + I * π * c - z7_t x * (1 / 48 + c / 2)) * cM x c := by
    rw [z9_b, lemmaP99_ii hx c]
  exact ⟨fun δ₁ δ₂ h1 h1' h2 h2' ↦ (h.1 δ₁ δ₂ h1 h1' h2 h2').trans e,
    fun y₀ θ₁ θ₂ h1 h1' h2 h2' hP ↦ (h.2 y₀ θ₁ θ₂ h1 h1' h2 h2' hP).trans e⟩

/-- **Lemma P99 of v118**, all three parts: (i) the Wronskian identity
`ω₀(Y)ω₀(−pY) + ω₀(−Y)ω₀(pY) = 2` and `A_nB_{n+1} + A_{n+1}B_n = 2`; (ii) the integral of
Theorem 120 at `u = ct/(2πb)` is `e^{π²/(12t) + iπc − t(1/48 + c/2)}·M_c`; (iii)
`m_n = A_n·Ẽ₀ + (−1)ⁿB_n·Õ₀` and `m_nB_{n+1} + m_{n+1}B_n = 2Ẽ₀`.

[formalises: v118 Lemma P99]

Scope: as in `MockTheta.V118C.lemmaP99_i`, `z9_lemmaP99_ii` and
`MockTheta.V118C.lemmaP99_iii`. -/
theorem z9_lemmaP99 :
    (∀ {p : ℂ}, ‖p‖ < 1 →
      (∀ Y : ℂ, cω p Y * cω p (-(p * Y)) + cω p (-Y) * cω p (p * Y) = 2) ∧
      ∀ {x : ℂ}, 0 < x.im → ∀ n : ℤ, cA x (((n : ℝ) + 1) / 2) * cB x (((n : ℝ) + 2) / 2) +
        cA x (((n : ℝ) + 2) / 2) * cB x (((n : ℝ) + 1) / 2) = 2) ∧
    (∀ {x : ℂ}, 0 < x.im → ∀ c : ℝ,
      (∀ δ₁ δ₂ : ℝ, 0 < δ₁ → δ₁ ≤ 1 / 2 → 0 < δ₂ → δ₂ ≤ 1 / 2 →
        z9_IGamma x (c * z7_t x / (2 * π * z9_b x)) δ₁ δ₂ =
          cexp (π ^ 2 / (12 * z7_t x) + I * π * c - z7_t x * (1 / 48 + c / 2)) * cM x c) ∧
      ∀ (y₀ : ℂ) (θ₁ θ₂ : ℝ), π / 2 + arg (z9_b x) < θ₁ → θ₁ < π → 0 < θ₂ →
        θ₂ < π / 2 - arg (z9_b x) →
        (∀ m n : ℕ, ∃ s t : ℝ, 0 < s ∧ 0 < t ∧
          z9_pt x (m + 1 / 2) (n + 1 / 2) = y₀ + s * cexp (θ₁ * I) + t * cexp (θ₂ * I)) →
        z9_IC x (c * z7_t x / (2 * π * z9_b x)) y₀ θ₁ θ₂ =
          cexp (π ^ 2 / (12 * z7_t x) + I * π * c - z7_t x * (1 / 48 + c / 2)) * cM x c) ∧
    ∀ {x : ℂ}, 0 < x.im → ∀ n : ℤ,
      cM x (((n : ℝ) + 1) / 2) = cA x (((n : ℝ) + 1) / 2) * cE (crt x) (I * crt x) +
        (-1) ^ n * cB x (((n : ℝ) + 1) / 2) * cO (crt x) (I * crt x) ∧
      cM x (((n : ℝ) + 1) / 2) * cB x (((n : ℝ) + 2) / 2) +
        cM x (((n : ℝ) + 2) / 2) * cB x (((n : ℝ) + 1) / 2) = 2 * cE (crt x) (I * crt x) :=
  ⟨fun hp ↦ lemmaP99_i hp, fun hx c ↦ z9_lemmaP99_ii hx c, fun hx n ↦ lemmaP99_iii hx n⟩

end MockTheta.Z9
