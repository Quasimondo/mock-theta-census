module

public import MockTheta.N63CLine
public import QSeries.Analytic.TaylorBall
import Mathlib.Tactic

/-!
# v252 Theorem 279, Step 2: (L2), the local expansion and the Taylor bound for `V_eff`

Notation of `N63CBound`, `N63CLine`: real `0 < x ≤ ¼`, `t = −2πix`, `G = n51_gE x (α/b)`,
`V_eff = n63_c_Veff α`, `d = n63_c_d`.

* `n63_c_L2`: **global (L2)**: `|G(w)| ≤ C·e^{C|w|}·|e^{V_eff(w)/t}|` at every `w` with
  `Re w ≤ 0`, `Im w ≥ −π`, or `Re w > 0`, `Im w ≤ π`, `Re w + Im w ≥ −π + c₀`, one `C` for all
  `x`, `α` (from `n63_c_left`, `n63_c_right`);
* `n63_c_local`: **the local expansion** (Lemma P343 for `K = 1`, `δ = ¼`):
  `|G(w) − e^{V_eff(w)/t}| ≤ C|t|·|e^{V_eff(w)/t}|` for `|Re w| ≥ ¼`, `|Im w| ≤ 3π`;
* `n63_c_Veff_norm`: `|V_eff(w)| ≤ |w|² + 2π|α||w| + 4`;
* `n63_c_taylor`: **the Taylor bound** at a critical point `w₀` (`V1(w₀) = 0`) with
  `|Re w₀| ≥ 0.38`, `|w₀| ≤ 4`, `|α| ≤ 2`: `V_eff(w₀ + sd) = V_eff(w₀) + A₂s²/2 + A₃s³ + O(s⁴)`
  for `|s| ≤ 0.15`, `A₂ = V2(w₀)·d²`, with absolute constants (Cauchy's estimates on the disc
  `|w − w₀| ≤ 0.3`, `QSeries.Analytic.norm_sub_taylor_le_of_sphere`).
-/

@[expose] public section

open Complex Set Filter Topology Metric
open scoped Real

noncomputable section

namespace MockTheta.N63

open MockTheta.V189 MockTheta.Z9 MockTheta.N29 MockTheta.N46 MockTheta.N49 MockTheta.N51
  MockTheta.N53 QSeries.Analytic

lemma n63_c_norm_t {x : ℝ} (hx : 0 < x) : ‖-2 * π * I * (x : ℂ)‖ = 2 * π * x := by
  rw [norm_mul, norm_mul, norm_mul, norm_neg, Complex.norm_I, Complex.norm_real,
    Complex.norm_real, Real.norm_of_nonneg Real.pi_pos.le, Real.norm_of_nonneg hx.le]
  norm_num

/-- **Global (L2).** -/
theorem n63_c_L2 {c₀ : ℝ} (hc₀ : 0 < c₀) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ x : ℝ, 0 < x → x ≤ 1 / 4 → ∀ (α : ℝ) (w : ℂ),
      ((w.re ≤ 0 ∧ -π ≤ w.im) ∨ (0 < w.re ∧ w.im ≤ π ∧ -π + c₀ ≤ w.re + w.im)) →
      ‖n51_gE x ((α : ℂ) / z9_b x) w‖ ≤
        C * Real.exp (C * ‖w‖) * ‖cexp (n63_c_Veff α w / (-2 * π * I * x))‖ := by
  set κ := 1 - Real.exp (-c₀) with hκ
  have hκ0 : 0 < κ := by
    have : Real.exp (-c₀) < 1 := Real.exp_lt_one_iff.2 (by linarith)
    linarith
  have hκ1 : κ ≤ 1 := by have := Real.exp_pos (-c₀); linarith
  set L := -Real.log κ with hL
  have hL0 : 0 ≤ L := by have := Real.log_nonpos hκ0.le hκ1; linarith
  set C := Real.exp (5 * π + 1 + L) + 1 + L with hC
  have hE := Real.exp_pos (5 * π + 1 + L)
  refine ⟨C, by positivity, fun x hx hx4 α w hw ↦ ?_⟩
  have hw0 := norm_nonneg w
  rcases hw with ⟨hre, him⟩ | ⟨hre, him, hs⟩
  · rw [show n63_c_Veff α w = n53_Va α w by simp [n63_c_Veff, hre]]
    refine (n63_c_left hx hx4 α hre him).trans (mul_le_mul_of_nonneg_right ?_ (norm_nonneg _))
    have h2 := n63_c_two_pow_le w
    calc Real.exp (5 * π) * 2 ^ (n29_N w).toNat ≤ Real.exp (5 * π) * Real.exp (‖w‖ + 1) := by
          gcongr
      _ = Real.exp (5 * π + 1) * Real.exp (1 * ‖w‖) := by
          rw [← Real.exp_add, ← Real.exp_add]; ring_nf
      _ ≤ C * Real.exp (C * ‖w‖) := by
          refine mul_le_mul ((Real.exp_le_exp.2 (show 5 * π + 1 ≤ 5 * π + 1 + L by linarith)).trans
            (show Real.exp (5 * π + 1 + L) ≤ C by linarith))
            (Real.exp_le_exp.2 ?_) (Real.exp_pos _).le (by positivity)
          exact mul_le_mul_of_nonneg_right (by linarith) hw0
  · rw [show n63_c_Veff α w = n63_c_VR α w by simp [n63_c_Veff, not_le.2 hre]]
    refine (n63_c_right hx hx4 α hc₀ hre him hs).trans
      (mul_le_mul_of_nonneg_right ?_ (norm_nonneg _))
    have h2 := n63_c_inv_pow_le hκ0 hκ1 (-w)
    rw [norm_neg] at h2
    calc Real.exp (5 * π) * ((1 - Real.exp (-c₀)) ^ (n29_N (-w)).toNat)⁻¹ ≤
        Real.exp (5 * π) * Real.exp (L * (‖w‖ + 1)) := by gcongr
      _ = Real.exp (5 * π + L) * Real.exp (L * ‖w‖) := by
          rw [← Real.exp_add, ← Real.exp_add]; ring_nf
      _ ≤ C * Real.exp (C * ‖w‖) := by
          refine mul_le_mul ((Real.exp_le_exp.2 (show 5 * π + L ≤ 5 * π + 1 + L by linarith)).trans
            (show Real.exp (5 * π + 1 + L) ≤ C by linarith))
            (Real.exp_le_exp.2 ?_) (Real.exp_pos _).le (by positivity)
          exact mul_le_mul_of_nonneg_right (by linarith) hw0

/-- `|e^z − 1| ≤ |z|e^{|z|}`. -/
lemma n63_c_exp_sub_one (z : ℂ) : ‖cexp z - 1‖ ≤ ‖z‖ * Real.exp ‖z‖ := by
  refine (n53_vl_norm_exp_sub_one z).trans ?_
  have h := Real.add_one_le_exp (-‖z‖)
  have h2 : Real.exp (-‖z‖) * Real.exp ‖z‖ = 1 := by rw [← Real.exp_add]; simp
  have h3 := Real.exp_pos ‖z‖
  nlinarith

/-- **The local expansion** (Lemma P343, `K = 1`). -/
theorem n63_c_local :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ x : ℝ, 0 < x → x ≤ 1 / 4 → ∀ (α : ℝ) (w : ℂ), 1 / 4 ≤ |w.re| →
      |w.im| ≤ 3 * π →
      ‖n51_gE x ((α : ℂ) / z9_b x) w - cexp (n63_c_Veff α w / (-2 * π * I * x))‖ ≤
        C * ‖-2 * π * I * (x : ℂ)‖ * ‖cexp (n63_c_Veff α w / (-2 * π * I * x))‖ := by
  have hpi := Real.pi_pos
  obtain ⟨C₁, hC₁, h1⟩ := n53_p343_one (by norm_num : (0 : ℝ) < 1 / 4)
  obtain ⟨C₂, hC₂, h2⟩ := n53_p343_two (by norm_num : (0 : ℝ) < 1 / 4)
  set K := C₁ + C₂ + 1 with hK
  set C := K * Real.exp (K * π) with hC
  refine ⟨C, by positivity, fun x hx hx4 α w hre him ↦ ?_⟩
  set t : ℂ := -2 * π * I * (x : ℂ) with ht
  have htn : ‖t‖ = 2 * π * x := n63_c_norm_t hx
  have htπ : ‖t‖ ≤ π := by rw [htn]; nlinarith
  have hc : n29_c (x : ℂ) = 1 / 2 := n51_g_c_half hx (by linarith)
  set X := x⁻¹ with hX
  have hX2 : 2 ≤ X := by rw [hX, le_inv_comm₀ (by norm_num) hx]; linarith
  have hxX : ((X⁻¹ : ℝ) : ℂ) = (x : ℂ) := by rw [hX, inv_inv]
  -- the reduction: `G = e^{V/t}·e^E` with `|E| ≤ K|t|`
  suffices hE : ∃ E : ℂ, ‖E‖ ≤ K * ‖t‖ ∧
      n51_gE x ((α : ℂ) / z9_b x) w = cexp (n63_c_Veff α w / t) * cexp E by
    obtain ⟨E, hEb, hG⟩ := hE
    rw [hG, ← mul_sub_one, norm_mul, mul_comm]
    have hK0 : 0 ≤ K := by positivity
    refine mul_le_mul_of_nonneg_right ((n63_c_exp_sub_one E).trans ?_) (norm_nonneg _)
    have hEπ : ‖E‖ ≤ K * π := hEb.trans (mul_le_mul_of_nonneg_left htπ hK0)
    calc ‖E‖ * Real.exp ‖E‖ ≤ (K * ‖t‖) * Real.exp (K * π) := by
          gcongr
      _ = C * ‖t‖ := by rw [hC]; ring
  unfold n51_gE
  rw [hc, n63_c_quad hx α w]
  rcases le_total w.re 0 with hneg | hpos
  · have hre' : w.re ≤ -(1 / 4) := by
      rw [abs_of_nonpos hneg] at hre; linarith
    obtain ⟨E₁, -, hE₁, -, hΨ, -⟩ := h1 X hX2 w hre' him
    rw [hxX] at hE₁ hΨ
    refine ⟨E₁, hE₁.trans (by gcongr; linarith), ?_⟩
    rw [hΨ, show n63_c_Veff α w = n53_Va α w by simp [n63_c_Veff, hneg]]
    have hdisc : ‖-cexp w‖ ≤ 1 := by
      rw [norm_neg, Complex.norm_exp]; exact Real.exp_le_one_iff.2 hneg
    rw [← n49_Li2c_eq_Li2_disc hdisc, ← Complex.exp_add, ← Complex.exp_add, ← ht]
    congr 1
    simp only [n53_Va]; ring
  · have hre' : 1 / 4 ≤ w.re := by rw [abs_of_nonneg hpos] at hre; exact hre
    obtain ⟨E₁, -, hE₁, -, hΨ, -⟩ := h2 X hX2 w hre' him
    rw [hxX] at hE₁ hΨ
    refine ⟨t / 24 - E₁, ?_, ?_⟩
    · calc ‖t / 24 - E₁‖ ≤ ‖t / 24‖ + ‖E₁‖ := norm_sub_le _ _
        _ ≤ ‖t‖ + C₂ * ‖t‖ := by
            gcongr
            rw [norm_div]; have : ‖(24 : ℂ)‖ = 24 := by norm_num
            rw [this]; have := norm_nonneg t; linarith
        _ ≤ K * ‖t‖ := by rw [hK]; have := norm_nonneg t; nlinarith
    · have hpos' : 0 < w.re := by linarith
      rw [hΨ, show n63_c_Veff α w = n63_c_VR α w by simp [n63_c_Veff, not_le.2 hpos']]
      have hdisc : ‖-cexp (-w)‖ ≤ 1 := by
        rw [norm_neg, Complex.norm_exp]; exact Real.exp_le_one_iff.2 (by simp; linarith)
      rw [← n49_Li2c_eq_Li2_disc hdisc, ← Complex.exp_add, ← Complex.exp_add, ← ht]
      congr 1
      have ht0 : t ≠ 0 := by
        rw [← norm_pos_iff, htn]; positivity
      simp only [n63_c_VR]
      field_simp
      ring

/-- `|V_eff(w)| ≤ |w|² + 2π|α||w| + 4`. -/
lemma n63_c_Veff_norm (α : ℝ) (w : ℂ) :
    ‖n63_c_Veff α w‖ ≤ ‖w‖ ^ 2 + 2 * π * |α| * ‖w‖ + 4 := by
  have hpi := Real.pi_pos
  have hpi2 : π ^ 2 / 6 ≤ 2 := by nlinarith [Real.pi_lt_d2]
  have hα : ‖2 * π * I * (α : ℂ) * w‖ = 2 * π * |α| * ‖w‖ := by
    rw [norm_mul, norm_mul, norm_mul, norm_mul, Complex.norm_I, Complex.norm_real,
      Complex.norm_real, Real.norm_of_nonneg hpi.le, Real.norm_eq_abs]
    norm_num
  have hw2 : ‖w ^ 2‖ = ‖w‖ ^ 2 := norm_pow w 2
  unfold n63_c_Veff
  split_ifs with h
  · have hdisc : ‖-cexp w‖ ≤ 1 := by
      rw [norm_neg, Complex.norm_exp]; exact Real.exp_le_one_iff.2 h
    have hL := n53_vl_norm_le hdisc
    simp only [n53_Va]
    calc ‖-(w ^ 2 / 2) - 2 * π * I * α * w + Li2c (-cexp w)‖ ≤
          ‖w ^ 2 / 2‖ + ‖2 * π * I * α * w‖ + ‖Li2c (-cexp w)‖ := by
          refine (norm_add_le _ _).trans ?_
          gcongr
          refine (norm_sub_le _ _).trans ?_
          rw [norm_neg]
      _ ≤ ‖w‖ ^ 2 + 2 * π * |α| * ‖w‖ + 4 := by
          rw [norm_div, hw2, hα]
          have : ‖(2 : ℂ)‖ = 2 := by norm_num
          rw [this]; have := sq_nonneg ‖w‖; linarith
  · have hdisc : ‖-cexp (-w)‖ ≤ 1 := by
      rw [norm_neg, Complex.norm_exp]; exact Real.exp_le_one_iff.2 (by simp; linarith)
    have hL := n53_vl_norm_le hdisc
    have hp : ‖(π : ℂ) ^ 2 / 6‖ ≤ 2 := by
      rw [show (π : ℂ) ^ 2 / 6 = ((π ^ 2 / 6 : ℝ) : ℂ) by push_cast; ring, Complex.norm_real,
        Real.norm_of_nonneg (by positivity)]; exact hpi2
    simp only [n63_c_VR]
    calc ‖-w ^ 2 - 2 * π * I * α * w - Li2c (-cexp (-w)) - π ^ 2 / 6‖ ≤
          ‖w ^ 2‖ + ‖2 * π * I * α * w‖ + ‖Li2c (-cexp (-w))‖ + ‖(π : ℂ) ^ 2 / 6‖ := by
          refine (norm_sub_le _ _).trans ?_
          gcongr
          refine (norm_sub_le _ _).trans ?_
          gcongr
          refine (norm_sub_le _ _).trans ?_
          rw [norm_neg]
      _ ≤ ‖w‖ ^ 2 + 2 * π * |α| * ‖w‖ + 4 := by
          rw [hw2, hα]; linarith

/-- **The Taylor bound** at a critical point. -/
theorem n63_c_taylor {α : ℝ} {w₀ : ℂ} (hα : |α| ≤ 2) (hw₀ : ‖w₀‖ ≤ 4) (hre : 0.38 ≤ |w₀.re|)
    (hcrit : n63_c_V1 α w₀ = 0) :
    ∃ A3 : ℂ, ‖A3‖ ≤ 100 / 0.3 ^ 3 ∧ ∀ s : ℝ, |s| ≤ 0.15 →
      ‖n63_c_Veff α (w₀ + s * n63_c_d) - n63_c_Veff α w₀ -
        n63_c_V2 w₀ * n63_c_d ^ 2 / 2 * s ^ 2 - A3 * s ^ 3‖ ≤ 2 * 100 / 0.3 ^ 4 * s ^ 4 := by
  have hpi := Real.pi_pos
  set f : ℂ → ℂ := fun z ↦ n63_c_Veff α (w₀ + z) with hf
  -- points of the disc `|z| < 0.38` are off the line `Re w = 0`
  have hoff : ∀ z : ℂ, ‖z‖ < 0.38 → (w₀ + z).re ≠ 0 := by
    intro z hz h0
    have h1 : |z.re| ≤ ‖z‖ := abs_re_le_norm z
    have : z.re = -w₀.re := by simp at h0; linarith
    rw [this, abs_neg] at h1; linarith
  have hD : ∀ z : ℂ, ‖z‖ < 0.38 → HasDerivAt f (n63_c_V1 α (w₀ + z)) z := by
    intro z hz
    have := (n63_c_hasDerivAt_Veff α (Or.inl (hoff z hz))).comp z
      ((hasDerivAt_id z).const_add w₀)
    rw [mul_one] at this; exact this
  have hD1 : ∀ z : ℂ, ‖z‖ < 0.38 →
      HasDerivAt (fun z ↦ n63_c_V1 α (w₀ + z)) (n63_c_V2 (w₀ + z)) z := by
    intro z hz
    have := (n63_c_hasDerivAt_V1 α (Or.inl (hoff z hz))).comp z
      ((hasDerivAt_id z).const_add w₀)
    rw [mul_one] at this; exact this
  have hdiff : DifferentiableOn ℂ f (closedBall 0 0.3) := fun z hz ↦ by
    rw [mem_closedBall_zero_iff] at hz
    exact (hD z (by linarith)).differentiableAt.differentiableWithinAt
  have hB : ∀ z ∈ sphere (0 : ℂ) 0.3, ‖f z‖ ≤ 100 := by
    intro z hz
    rw [mem_sphere_zero_iff_norm] at hz
    have hn : ‖w₀ + z‖ ≤ 4.3 := by
      calc ‖w₀ + z‖ ≤ ‖w₀‖ + ‖z‖ := norm_add_le _ _
        _ ≤ 4.3 := by rw [hz]; linarith
    refine (n63_c_Veff_norm α _).trans ?_
    have h0 := norm_nonneg (w₀ + z)
    have h1 : ‖w₀ + z‖ ^ 2 ≤ 4.3 ^ 2 := by gcongr
    have h2 : 2 * π * |α| * ‖w₀ + z‖ ≤ 2 * π * 2 * 4.3 := by gcongr
    nlinarith [Real.pi_lt_d2]
  -- the derivatives at `0`
  have hd0 : iteratedDeriv 0 f 0 = n63_c_Veff α w₀ := by simp [f]
  have hd1 : iteratedDeriv 1 f 0 = 0 := by
    rw [iteratedDeriv_one, (hD 0 (by simp; norm_num)).deriv]; simpa using hcrit
  have hev : deriv f =ᶠ[𝓝 0] fun z ↦ n63_c_V1 α (w₀ + z) := by
    have : ball (0 : ℂ) 0.38 ∈ 𝓝 (0 : ℂ) := ball_mem_nhds 0 (by norm_num)
    filter_upwards [this] with z hz
    rw [mem_ball_zero_iff] at hz
    exact (hD z hz).deriv
  have hd2 : iteratedDeriv 2 f 0 = n63_c_V2 w₀ := by
    rw [iteratedDeriv_succ, iteratedDeriv_one, hev.deriv_eq,
      (hD1 0 (by simp; norm_num)).deriv]
    simp
  have hdc : DiffContOnCl ℂ f (ball 0 0.3) := by
    refine DifferentiableOn.diffContOnCl ?_
    rwa [closure_ball _ (by norm_num)]
  have h3 := Complex.norm_iteratedDeriv_le_of_forall_mem_sphere_norm_le 3 (by norm_num) hdc hB
  refine ⟨iteratedDeriv 3 f 0 / 6 * n63_c_d ^ 3, ?_, fun s hs ↦ ?_⟩
  · rw [norm_mul, norm_pow, n63_c_d_norm, one_pow, mul_one, norm_div]
    have : ‖(6 : ℂ)‖ = 6 := by norm_num
    rw [this, div_le_iff₀ (by norm_num)]
    refine h3.trans (le_of_eq ?_)
    simp [Nat.factorial]; ring
  · have hz : ‖(s : ℂ) * n63_c_d‖ ≤ 0.3 / 2 := by
      rw [norm_mul, n63_c_d_norm, mul_one, Complex.norm_real, Real.norm_eq_abs]; linarith
    have hT := norm_sub_taylor_le_of_sphere (by norm_num) hdiff hB 4 hz
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, hd0, hd1, hd2] at hT
    have hzn : ‖(s : ℂ) * n63_c_d‖ = |s| := by
      rw [norm_mul, n63_c_d_norm, mul_one, Complex.norm_real, Real.norm_eq_abs]
    rw [hzn] at hT
    have e : f (s * n63_c_d) = n63_c_Veff α (w₀ + s * n63_c_d) := rfl
    rw [e] at hT
    have hs4 : 2 * 100 * (|s| / 0.3) ^ 4 = 2 * 100 / 0.3 ^ 4 * s ^ 4 := by
      have h4 : |s| ^ 4 = s ^ 4 := by
        calc |s| ^ 4 = (|s| ^ 2) ^ 2 := by ring
          _ = (s ^ 2) ^ 2 := by rw [sq_abs]
          _ = s ^ 4 := by ring
      rw [div_pow, h4]; ring
    rw [hs4] at hT
    refine le_of_eq_of_le ?_ hT
    congr 1
    simp [Nat.factorial]
    ring

end MockTheta.N63
