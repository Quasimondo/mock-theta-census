module

public import Mathlib.Analysis.Complex.PhragmenLindelof
public import Mathlib.Analysis.SpecialFunctions.Complex.Arg
public import Mathlib.Analysis.Analytic.IsolatedZeros
import Mathlib.Tactic

/-!
# Watson's uniqueness: a function with zero Gevrey-1 expansion on a sector wider than `π` is zero

* `le_two_mul_exp_of_forall_factorial`: optimal truncation, `a ≤ A·K!·yᴷ` for all `K` gives
  `a ≤ 2A·e^{−log 2/(2y)}`;
* `abs_arg_add_exp_le`, `norm_add_exp_ge`: for `z₀ > 0` and `|τ| ≤ ph`, `π/2 < ph < π`, the point
  `w = z₀ + e^{σ+iτ}` has `|arg w| ≤ ph` and `|w| ≥ z₀ sin ph`;
* `isPreconnected_sector`, `isOpen_sector`: the open sector `{0 < |x| < r, α < arg x < β}`;
* `eq_zero_of_gevrey_sector`: if `g` is holomorphic on the closed sector
  `{0 < |x| ≤ r, α ≤ arg x ≤ β}` with `β − α > π` and `|g(x)| ≤ A·K!·(B|x|)ᴷ` there for all `K`,
  then `g = 0` on the open sector. Proof: the bound gives `|g(x)| ≤ 2A·e^{−c/|x|}`; for
  `x = e^{iγ}/(z₀ + e^ζ)` (`γ` the bisector, `|Im ζ| ≤ ph = (β − α)/2`) the function
  `g(x)·exp(M e^{ρζ})`, `ρφ ∈ (π/2, π)`, is bounded on the strip and by `2A·e^{cz₀}` on its
  edges, so Phragmén–Lindelöf (`PhragmenLindelof.horizontal_strip`) and `M → ∞` give `g = 0` on
  the bisector, then the identity theorem.
-/

@[expose] public section

open Complex Set Filter Topology
open scoped Real Nat

noncomputable section

namespace QSeries.Analytic

lemma factorial_le_self_pow (n : ℕ) : n ! ≤ n ^ n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Nat.factorial_succ, pow_succ']
    exact Nat.mul_le_mul_left _ (ih.trans (Nat.pow_le_pow_left (Nat.le_succ n) n))

/-- Optimal truncation: `a ≤ A·K!·yᴷ` for every `K` gives `a ≤ 2A·e^{−log 2/(2y)}`. -/
theorem le_two_mul_exp_of_forall_factorial {a A y : ℝ} (hA : 0 ≤ A) (hy : 0 < y)
    (h : ∀ K : ℕ, a ≤ A * K ! * y ^ K) : a ≤ 2 * A * Real.exp (-(Real.log 2 / 2 / y)) := by
  set K := ⌊1 / (2 * y)⌋₊
  have hK1 : (K : ℝ) ≤ 1 / (2 * y) := Nat.floor_le (by positivity)
  have hK2 : 1 / (2 * y) < K + 1 := Nat.lt_floor_add_one _
  have hKy : (K : ℝ) * y ≤ 1 / 2 := by
    rw [le_div_iff₀ (by positivity)] at hK1; nlinarith
  have hf : (K ! : ℝ) * y ^ K ≤ (1 / 2) ^ K := by
    calc (K ! : ℝ) * y ^ K ≤ (K : ℝ) ^ K * y ^ K := by
          gcongr; exact_mod_cast factorial_le_self_pow K
      _ = (K * y) ^ K := (mul_pow _ _ _).symm
      _ ≤ (1 / 2) ^ K := pow_le_pow_left₀ (by positivity) hKy K
  have hl : (0 : ℝ) < Real.log 2 := Real.log_pos (by norm_num)
  have he : ((1 : ℝ) / 2) ^ K ≤ 2 * Real.exp (-(Real.log 2 / 2 / y)) := by
    rw [show ((1 : ℝ) / 2) ^ K = Real.exp (-(K * Real.log 2)) by
      rw [Real.exp_neg, ← Real.log_pow, Real.exp_log (by positivity)]; simp]
    rw [show (2 : ℝ) = Real.exp (Real.log 2) from (Real.exp_log (by norm_num)).symm,
      ← Real.exp_add, Real.exp_log (by norm_num)]
    apply Real.exp_le_exp.2
    have : Real.log 2 / 2 / y = 1 / (2 * y) * Real.log 2 := by field_simp
    rw [this]; nlinarith
  calc a ≤ A * K ! * y ^ K := h K
    _ = A * ((K ! : ℝ) * y ^ K) := by ring
    _ ≤ A * (2 * Real.exp (-(Real.log 2 / 2 / y))) :=
        mul_le_mul_of_nonneg_left (hf.trans he) hA
    _ = _ := by ring

/-- `w = z₀ + e^{σ+iτ}` with `z₀ > 0`, `|τ| ≤ ph`, `π/2 < ph < π` has `|arg w| ≤ ph`. -/
theorem abs_arg_add_exp_le {z₀ σ τ ph : ℝ} (hz : 0 < z₀) (hph1 : π / 2 < ph) (hph2 : ph < π)
    (hτ : |τ| ≤ ph) : |arg ((z₀ : ℂ) + cexp (σ + τ * I))| ≤ ph := by
  set w : ℂ := (z₀ : ℂ) + cexp (σ + τ * I)
  set u := Real.exp σ
  have hu : 0 < u := Real.exp_pos σ
  have hw : w = ((z₀ + u * Real.cos τ : ℝ) : ℂ) + ((u * Real.sin τ : ℝ) : ℂ) * I := by
    simp only [w, u, Complex.exp_add, Complex.exp_mul_I, ← Complex.ofReal_exp,
      ← Complex.ofReal_cos, ← Complex.ofReal_sin]
    push_cast; ring
  have hre : w.re = z₀ + u * Real.cos τ := by
    rw [hw]; simp only [add_re, ofReal_re, mul_re, ofReal_im, I_re, I_im]; ring
  have him : w.im = u * Real.sin τ := by
    rw [hw]; simp only [add_im, ofReal_re, mul_im, ofReal_im, I_re, I_im]; ring
  rcases le_or_gt 0 w.re with h0 | h0
  · exact (abs_arg_le_pi_div_two_iff.2 h0).trans hph1.le
  have hc : Real.cos τ < 0 := by
    by_contra hc; push Not at hc; rw [hre] at h0; nlinarith
  have hw0 : w ≠ 0 := fun h ↦ by rw [h] at h0; simp at h0
  have hn : 0 < ‖w‖ := norm_pos_iff.2 hw0
  have htri : u - z₀ ≤ ‖w‖ := by
    have h1 : ‖cexp (σ + τ * I)‖ = u := by
      rw [Complex.norm_exp]; simp [u]
    have := norm_sub_norm_le (cexp (σ + τ * I)) (-(z₀ : ℂ))
    rw [h1, norm_neg, Complex.norm_real, Real.norm_of_nonneg hz.le,
      sub_neg_eq_add, add_comm] at this
    exact this
  have key : Real.cos |τ| ≤ w.re / ‖w‖ := by
    rw [Real.cos_abs, le_div_iff₀ hn, hre]
    have : Real.cos τ * (‖w‖ - u) ≤ z₀ := by
      have : -Real.cos τ ≤ 1 := by linarith [Real.neg_one_le_cos τ]
      nlinarith
    nlinarith
  have hτπ : |τ| ≤ π := hτ.trans hph2.le
  have hacos : Real.arccos (w.re / ‖w‖) ≤ |τ| := by
    rw [← Real.arccos_cos (abs_nonneg τ) hτπ]
    exact Real.arccos_le_arccos key
  rcases le_or_gt 0 τ with ht | ht
  · have hs : 0 ≤ w.im := by
      rw [him]; exact mul_nonneg hu.le (Real.sin_nonneg_of_nonneg_of_le_pi ht (by
        rw [abs_of_nonneg ht] at hτπ; exact hτπ))
    rw [arg_of_im_nonneg_of_ne_zero hs hw0, abs_of_nonneg (Real.arccos_nonneg _)]
    exact hacos.trans hτ
  · have hs : w.im < 0 := by
      rw [him]
      have : Real.sin τ < 0 := Real.sin_neg_of_neg_of_neg_pi_lt ht (by
        rw [abs_of_neg ht] at hτπ
        rcases hτπ.lt_or_eq with h | h
        · linarith
        · exfalso; have : τ = -π := by linarith
          rw [this, Real.cos_neg, Real.cos_pi] at hc
          rw [abs_of_neg ht, this, neg_neg] at hτ; linarith)
      exact mul_neg_of_pos_of_neg hu this
    rw [arg_of_im_neg hs, abs_neg, abs_of_nonneg (Real.arccos_nonneg _)]
    exact hacos.trans hτ

/-- `w = z₀ + e^{σ+iτ}` with `z₀ > 0`, `|τ| ≤ ph`, `π/2 < ph < π` has `|w| ≥ z₀ sin ph`. -/
theorem norm_add_exp_ge {z₀ σ τ ph : ℝ} (hz : 0 < z₀) (hph1 : π / 2 < ph) (hph2 : ph < π)
    (hτ : |τ| ≤ ph) : z₀ * Real.sin ph ≤ ‖(z₀ : ℂ) + cexp (σ + τ * I)‖ := by
  set w : ℂ := (z₀ : ℂ) + cexp (σ + τ * I)
  set u := Real.exp σ
  have hw : w = ((z₀ + u * Real.cos τ : ℝ) : ℂ) + ((u * Real.sin τ : ℝ) : ℂ) * I := by
    simp only [w, u, Complex.exp_add, Complex.exp_mul_I, ← Complex.ofReal_exp,
      ← Complex.ofReal_cos, ← Complex.ofReal_sin]
    push_cast; ring
  have hre : w.re = z₀ + u * Real.cos τ := by
    rw [hw]; simp only [add_re, ofReal_re, mul_re, ofReal_im, I_re, I_im]; ring
  have him : w.im = u * Real.sin τ := by
    rw [hw]; simp only [add_im, ofReal_re, mul_im, ofReal_im, I_re, I_im]; ring
  have hs1 : Real.sin ph ≤ 1 := Real.sin_le_one ph
  have hs0 : 0 < Real.sin ph := Real.sin_pos_of_pos_of_lt_pi (by linarith) hph2
  rcases le_or_gt 0 (Real.cos τ) with hc | hc
  · calc z₀ * Real.sin ph ≤ z₀ := by nlinarith
      _ ≤ w.re := by rw [hre]; nlinarith [Real.exp_pos σ]
      _ ≤ ‖w‖ := Complex.re_le_norm w
  · have hcph : Real.cos ph ≤ Real.cos τ := by
      rw [← Real.cos_abs τ]
      exact Real.cos_le_cos_of_nonneg_of_le_pi (abs_nonneg τ) hph2.le hτ
    have hsq : Real.sin ph ^ 2 ≤ Real.sin τ ^ 2 := by
      have hcph0 : Real.cos ph < 0 := lt_of_le_of_lt hcph hc
      have := Real.sin_sq_add_cos_sq ph; have := Real.sin_sq_add_cos_sq τ
      nlinarith [mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.2 hcph)
        (by linarith : Real.cos τ + Real.cos ph ≤ 0)]
    have h2 : (z₀ * Real.sin ph) ^ 2 ≤ ‖w‖ ^ 2 := by
      rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply, hre, him]
      have := Real.sin_sq_add_cos_sq τ
      have e : (z₀ + u * Real.cos τ) * (z₀ + u * Real.cos τ) + u * Real.sin τ * (u * Real.sin τ) =
          (u + z₀ * Real.cos τ) ^ 2 + z₀ ^ 2 * Real.sin τ ^ 2 := by
        linear_combination (u ^ 2 - z₀ ^ 2) * this
      rw [e]
      nlinarith [sq_nonneg (u + z₀ * Real.cos τ), mul_le_mul_of_nonneg_left hsq (sq_nonneg z₀)]
    exact (pow_le_pow_iff_left₀ (by positivity) (norm_nonneg w) two_ne_zero).1 h2

/-- The open sector `{0 < |x| < r, α < arg x < β}`. -/
def openSector (r α β : ℝ) : Set ℂ := {x : ℂ | x ≠ 0 ∧ α < arg x ∧ arg x < β ∧ ‖x‖ < r}

lemma arg_real_mul_exp {ρ θ : ℝ} (hρ : 0 < ρ) (h1 : -π < θ) (h2 : θ ≤ π) :
    arg ((ρ : ℂ) * cexp (θ * I)) = θ := by
  rw [arg_real_mul _ hρ, Complex.exp_mul_I]
  exact arg_cos_add_sin_mul_I ⟨h1, h2⟩

lemma norm_real_mul_exp {ρ θ : ℝ} (hρ : 0 ≤ ρ) : ‖(ρ : ℂ) * cexp (θ * I)‖ = ρ := by
  rw [norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one, Complex.norm_real,
    Real.norm_of_nonneg hρ]

theorem isPreconnected_openSector {r α β : ℝ} (hα : -π ≤ α) (hβ : β ≤ π) :
    IsPreconnected (openSector r α β) := by
  have e : openSector r α β =
      (fun p : ℝ × ℝ ↦ (p.1 : ℂ) * cexp (p.2 * I)) '' (Ioo 0 r ×ˢ Ioo α β) := by
    ext x
    constructor
    · rintro ⟨hx0, h1, h2, h3⟩
      refine ⟨(‖x‖, arg x), ⟨⟨norm_pos_iff.2 hx0, h3⟩, h1, h2⟩, norm_mul_exp_arg_mul_I x⟩
    · rintro ⟨⟨ρ, θ⟩, ⟨⟨hρ0, hρr⟩, hθ1, hθ2⟩, rfl⟩
      have harg := arg_real_mul_exp hρ0 (by linarith) (by linarith : θ ≤ π)
      refine ⟨?_, by simp only; rw [harg]; exact hθ1, by simp only; rw [harg]; exact hθ2,
        by simp only; rw [norm_real_mul_exp hρ0.le]; exact hρr⟩
      exact mul_ne_zero (by exact_mod_cast hρ0.ne') (Complex.exp_ne_zero _)
  rw [e]
  exact (isPreconnected_Ioo.prod isPreconnected_Ioo).image _ (by fun_prop)

theorem isOpen_openSector {r α β : ℝ} (hβ : β ≤ π) : IsOpen (openSector r α β) := by
  have e : openSector r α β = (slitPlane ∩ arg ⁻¹' Ioo α β) ∩ Metric.ball 0 r := by
    ext x
    simp only [openSector, mem_ofPred_eq, mem_inter_iff, mem_preimage, mem_Ioo, Metric.mem_ball,
      dist_zero_right, mem_slitPlane_iff_arg]
    constructor
    · rintro ⟨h0, h1, h2, h3⟩; exact ⟨⟨⟨by linarith, h0⟩, h1, h2⟩, h3⟩
    · rintro ⟨⟨⟨-, h0⟩, h1, h2⟩, h3⟩; exact ⟨h0, h1, h2, h3⟩
  rw [e]
  refine IsOpen.inter ?_ Metric.isOpen_ball
  exact ContinuousOn.isOpen_inter_preimage (fun x hx ↦ (continuousAt_arg hx).continuousWithinAt)
    isOpen_slitPlane isOpen_Ioo

/-- The points `x = e^{iγ}/(z₀ + e^ζ)`, `|Im ζ| ≤ φ`, lie in the closed sector. -/
lemma sector_point {α β r : ℝ} (hα : -π < α) (hβ : β ≤ π) (hαβ : π < β - α) (hr : 0 < r)
    (ζ : ℂ) (hζ : |ζ.im| ≤ (β - α) / 2) :
    let w : ℂ := ((1 / (r * Real.sin ((β - α) / 2)) : ℝ) : ℂ) + cexp ζ
    let x : ℂ := cexp (((α + β) / 2 : ℝ) * I) / w
    w ≠ 0 ∧ x ≠ 0 ∧ α ≤ arg x ∧ arg x ≤ β ∧ ‖x‖ ≤ r ∧ ‖x‖ = 1 / ‖w‖ := by
  intro w x
  set ph := (β - α) / 2
  have hph1 : π / 2 < ph := by simp only [ph]; linarith
  have hph2 : ph < π := by simp only [ph]; linarith
  have hs0 : 0 < Real.sin ph := Real.sin_pos_of_pos_of_lt_pi (by linarith) hph2
  set z₀ := 1 / (r * Real.sin ph)
  have hz : 0 < z₀ := by positivity
  have hζe : ζ = (ζ.re : ℂ) + (ζ.im : ℂ) * I := (Complex.re_add_im ζ).symm
  have hwn : 1 / r ≤ ‖w‖ := by
    have := norm_add_exp_ge (σ := ζ.re) hz hph1 hph2 hζ
    rw [← hζe] at this
    calc 1 / r = z₀ * Real.sin ph := by simp only [z₀]; field_simp
      _ ≤ ‖w‖ := this
  have hw0 : w ≠ 0 := fun h ↦ by
    rw [h, norm_zero] at hwn; have : 0 < 1 / r := by positivity
    linarith
  have hwp : 0 < ‖w‖ := norm_pos_iff.2 hw0
  have harg : |arg w| ≤ ph := by
    have := abs_arg_add_exp_le (σ := ζ.re) hz hph1 hph2 hζ
    rwa [← hζe] at this
  have hxe : x = ((1 / ‖w‖ : ℝ) : ℂ) * cexp (((α + β) / 2 - arg w : ℝ) * I) := by
    simp only [x]
    conv_lhs => rw [← norm_mul_exp_arg_mul_I w]
    have : (‖w‖ : ℂ) ≠ 0 := by exact_mod_cast hwp.ne'
    rw [show (((α + β) / 2 - arg w : ℝ) : ℂ) * I = ((α + β) / 2 : ℝ) * I - (arg w : ℂ) * I by
      push_cast; ring, Complex.exp_sub]
    push_cast
    field_simp
  have hb := abs_le.1 harg
  have hnx : ‖x‖ = 1 / ‖w‖ := by rw [hxe, norm_real_mul_exp (by positivity)]
  have hax : arg x = (α + β) / 2 - arg w := by
    rw [hxe]
    exact arg_real_mul_exp (by positivity) (by simp only [ph] at hb; linarith)
      (by simp only [ph] at hb; linarith)
  refine ⟨hw0, ?_, ?_, ?_, ?_, hnx⟩
  · rw [hxe]; exact mul_ne_zero (by exact_mod_cast (by positivity : (0 : ℝ) < 1 / ‖w‖).ne')
      (Complex.exp_ne_zero _)
  · rw [hax]; simp only [ph] at hb; linarith
  · rw [hax]; simp only [ph] at hb; linarith
  · rw [hnx, div_le_iff₀ hwp]; rw [div_le_iff₀ hr] at hwn; linarith

/-- `M e^{ρσ} − c e^σ` is bounded above for `0 ≤ ρ < 1`, `c > 0`, `M > 0`. -/
lemma exp_mul_sub_bdd {M c ρ : ℝ} (hc : 0 < c) (hM : 0 < M) (hρ0 : 0 ≤ ρ) (hρ1 : ρ < 1) :
    ∃ K : ℝ, ∀ σ : ℝ, M * Real.exp (ρ * σ) - c * Real.exp σ ≤ K := by
  set σ₀ := Real.log (M / c) / (1 - ρ)
  refine ⟨M * Real.exp (ρ * σ₀), fun σ ↦ ?_⟩
  have hρ : 0 < 1 - ρ := by linarith
  rcases le_total σ σ₀ with h | h
  · have : M * Real.exp (ρ * σ) ≤ M * Real.exp (ρ * σ₀) := by gcongr
    nlinarith [Real.exp_pos σ]
  · have h1 : M / c ≤ Real.exp ((1 - ρ) * σ) := by
      calc M / c = Real.exp ((1 - ρ) * σ₀) := by
            simp only [σ₀]; rw [mul_div_cancel₀ _ hρ.ne', Real.exp_log (by positivity)]
        _ ≤ _ := Real.exp_le_exp.2 (by nlinarith)
    have h2 : Real.exp (ρ * σ) * Real.exp ((1 - ρ) * σ) = Real.exp σ := by
      rw [← Real.exp_add]; ring_nf
    rw [div_le_iff₀ hc] at h1
    have : M * Real.exp (ρ * σ) ≤ c * Real.exp σ := by
      rw [← h2]; nlinarith [Real.exp_pos (ρ * σ)]
    nlinarith [Real.exp_pos (ρ * σ₀)]

/-- **Watson's uniqueness on a sector of opening `> π`**: if `g` is holomorphic on the closed
sector `{0 < |x| ≤ r, α ≤ arg x ≤ β}`, `−π < α`, `β ≤ π`, `β − α > π`, and
`|g(x)| ≤ A·K!·(B|x|)ᴷ` there for every `K`, then `g = 0` on the open sector. -/
theorem eq_zero_of_gevrey_sector {g : ℂ → ℂ} {α β r A B : ℝ} (hα : -π < α) (hβ : β ≤ π)
    (hαβ : π < β - α) (hr : 0 < r) (hB : 0 < B)
    (hd : ∀ x : ℂ, x ≠ 0 → α ≤ arg x → arg x ≤ β → ‖x‖ ≤ r → DifferentiableAt ℂ g x)
    (hg : ∀ x : ℂ, x ≠ 0 → α ≤ arg x → arg x ≤ β → ‖x‖ ≤ r → ∀ K : ℕ,
      ‖g x‖ ≤ A * K ! * (B * ‖x‖) ^ K) :
    ∀ x ∈ openSector r α β, g x = 0 := by
  have hπ := Real.pi_pos
  set ph := (β - α) / 2 with hph
  have hph1 : π / 2 < ph := by linarith
  have hph2 : ph < π := by linarith
  have hph0 : 0 < ph := by linarith
  set γ := (α + β) / 2 with hγ
  have hs0 : 0 < Real.sin ph := Real.sin_pos_of_pos_of_lt_pi hph0 hph2
  set z₀ := 1 / (r * Real.sin ph) with hz₀
  have hz : 0 < z₀ := by positivity
  set X : ℂ → ℂ := fun ζ ↦ cexp (γ * I) / ((z₀ : ℂ) + cexp ζ) with hX
  have hP : ∀ ζ : ℂ, |ζ.im| ≤ ph → (z₀ : ℂ) + cexp ζ ≠ 0 ∧ X ζ ≠ 0 ∧ α ≤ arg (X ζ) ∧
      arg (X ζ) ≤ β ∧ ‖X ζ‖ ≤ r ∧ ‖X ζ‖ = 1 / ‖(z₀ : ℂ) + cexp ζ‖ :=
    fun ζ hζ ↦ sector_point hα hβ hαβ hr ζ hζ
  have h0 : |(0 : ℂ).im| ≤ ph := by simp; linarith
  have hA : 0 ≤ A := by
    obtain ⟨-, hx0, h1, h2, h3, -⟩ := hP 0 h0
    have := hg _ hx0 h1 h2 h3 0
    simp only [Nat.factorial_zero, Nat.cast_one, mul_one, pow_zero] at this
    exact (norm_nonneg _).trans this
  have hl2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  set c := Real.log 2 / 2 / B with hc_def
  have hc : 0 < c := by positivity
  set C₀ := 2 * A * Real.exp (c * z₀) with hC₀
  have hdec : ∀ ζ : ℂ, |ζ.im| ≤ ph →
      ‖g (X ζ)‖ ≤ C₀ * Real.exp (-(c * Real.exp ζ.re)) := by
    intro ζ hζ
    obtain ⟨hw0, hx0, h1, h2, h3, hn⟩ := hP ζ hζ
    have hxp : 0 < ‖X ζ‖ := norm_pos_iff.2 hx0
    have h := le_two_mul_exp_of_forall_factorial hA (y := B * ‖X ζ‖) (by positivity)
      (fun K ↦ hg _ hx0 h1 h2 h3 K)
    have hw : Real.exp ζ.re - z₀ ≤ ‖(z₀ : ℂ) + cexp ζ‖ := by
      have := norm_sub_norm_le (cexp ζ) (-(z₀ : ℂ))
      rw [Complex.norm_exp, norm_neg, Complex.norm_real, Real.norm_of_nonneg hz.le,
        sub_neg_eq_add, add_comm] at this
      exact this
    have e : Real.log 2 / 2 / (B * ‖X ζ‖) = c * ‖(z₀ : ℂ) + cexp ζ‖ := by
      rw [hn, hc_def]; field_simp
    rw [e] at h
    refine h.trans ?_
    rw [hC₀, mul_assoc (2 * A), ← Real.exp_add]
    gcongr
    nlinarith
  set ρ := (π / 2 + ph) / (2 * ph) with hρ
  have hρ0 : 0 < ρ := by positivity
  have hρ1 : ρ < 1 := by rw [hρ, div_lt_one (by positivity)]; linarith
  have hρph : ρ * ph = (π / 2 + ph) / 2 := by rw [hρ]; field_simp
  have hcos : Real.cos (ρ * ph) < 0 := by
    rw [hρph]; apply Real.cos_neg_of_pi_div_two_lt_of_lt <;> linarith
  have hXd : ∀ ζ : ℂ, |ζ.im| ≤ ph → DifferentiableAt ℂ (fun ζ ↦ g (X ζ)) ζ := by
    intro ζ hζ
    obtain ⟨hw0, hx0, h1, h2, h3, -⟩ := hP ζ hζ
    exact (hd _ hx0 h1 h2 h3).comp ζ ((differentiableAt_const _).div
      ((differentiableAt_const _).add differentiableAt_exp) hw0)
  have hnormE : ∀ (M : ℝ) (ζ : ℂ), ‖cexp (M * cexp (ρ * ζ))‖ =
      Real.exp (M * (Real.exp (ρ * ζ.re) * Real.cos (ρ * ζ.im))) := by
    intro M ζ
    rw [Complex.norm_exp, Complex.re_ofReal_mul, Complex.exp_re]
    simp
  have hbound : ∀ σ : ℝ, ∀ M : ℝ, 0 < M → ‖g (X σ)‖ * Real.exp (M * Real.exp (ρ * σ)) ≤ C₀ := by
    intro σ M hM
    set G : ℂ → ℂ := fun ζ ↦ g (X ζ) * cexp (M * cexp (ρ * ζ)) with hG
    have hD : DifferentiableOn ℂ G (im ⁻¹' Icc (-ph) ph) := fun ζ hζ ↦
      ((hXd ζ (abs_le.2 hζ)).mul (by fun_prop)).differentiableWithinAt
    have hcl : closure (im ⁻¹' Ioo (-ph) ph) ⊆ im ⁻¹' Icc (-ph) ph :=
      closure_minimal (preimage_mono Ioo_subset_Icc_self) (isClosed_Icc.preimage continuous_im)
    have hdc : DiffContOnCl ℂ G (im ⁻¹' Ioo (-ph) ph) :=
      ⟨hD.mono (preimage_mono Ioo_subset_Icc_self), hD.continuousOn.mono hcl⟩
    obtain ⟨K, hK⟩ := exp_mul_sub_bdd hc hM hρ0.le hρ1
    have hGle : ∀ ζ : ℂ, |ζ.im| ≤ ph → ‖G ζ‖ ≤ C₀ * Real.exp K := by
      intro ζ hζ
      rw [hG, norm_mul, hnormE]
      have hC0 : 0 ≤ C₀ := by positivity
      calc ‖g (X ζ)‖ * Real.exp (M * (Real.exp (ρ * ζ.re) * Real.cos (ρ * ζ.im)))
          ≤ C₀ * Real.exp (-(c * Real.exp ζ.re)) * Real.exp (M * Real.exp (ρ * ζ.re)) := by
            gcongr
            · exact hdec ζ hζ
            · nlinarith [Real.cos_le_one (ρ * ζ.im), Real.exp_pos (ρ * ζ.re)]
        _ = C₀ * Real.exp (M * Real.exp (ρ * ζ.re) - c * Real.exp ζ.re) := by
            rw [mul_assoc, ← Real.exp_add]; ring_nf
        _ ≤ C₀ * Real.exp K := by gcongr; exact hK _
    have hedge : ∀ ζ : ℂ, |ζ.im| = ph → ‖G ζ‖ ≤ C₀ := by
      intro ζ hζ
      rw [hG, norm_mul, hnormE]
      have hc' : Real.cos (ρ * ζ.im) = Real.cos (ρ * ph) := by
        rcases abs_eq hph0.le |>.1 hζ with h | h
        · rw [h]
        · rw [h, mul_neg, Real.cos_neg]
      rw [hc']
      have : Real.exp (M * (Real.exp (ρ * ζ.re) * Real.cos (ρ * ph))) ≤ 1 := by
        rw [Real.exp_le_one_iff]
        exact mul_nonpos_of_nonneg_of_nonpos hM.le
          (mul_nonpos_of_nonneg_of_nonpos (Real.exp_pos _).le hcos.le)
      calc ‖g (X ζ)‖ * Real.exp (M * (Real.exp (ρ * ζ.re) * Real.cos (ρ * ph)))
          ≤ C₀ * 1 := by
            gcongr
            · exact (hdec ζ hζ.le).trans
                (mul_le_of_le_one_right (by positivity)
                  (Real.exp_le_one_iff.2 (neg_nonpos.2 (by positivity))))
        _ = C₀ := mul_one _
    have hPL := PhragmenLindelof.horizontal_strip (f := G) (a := -ph) (b := ph) (C := C₀)
      (z := (σ : ℂ)) hdc
      ⟨0, div_pos hπ (by linarith), C₀ * Real.exp K, Asymptotics.IsBigO.of_bound 1 <| by
        refine eventually_inf_principal.2 (Eventually.of_forall fun ζ hζ ↦ ?_)
        have hζ' : |ζ.im| ≤ ph := abs_le.2 ⟨hζ.1.le, hζ.2.le⟩
        rw [zero_mul, Real.exp_zero, mul_one, one_mul, Real.norm_of_nonneg (Real.exp_pos _).le]
        exact (hGle ζ hζ').trans (by linarith [Real.add_one_le_exp (C₀ * Real.exp K)])⟩
      (fun ζ hζ ↦ hedge ζ (by rw [hζ, abs_neg, abs_of_pos hph0]))
      (fun ζ hζ ↦ hedge ζ (by rw [hζ, abs_of_pos hph0])) (by simp; linarith) (by simp; linarith)
    rw [hG, norm_mul, hnormE] at hPL
    simpa using hPL
  have hzero : ∀ σ : ℝ, g (X σ) = 0 := by
    intro σ
    have hk : 0 < Real.exp (ρ * σ) := Real.exp_pos _
    have ht : Tendsto (fun M : ℝ ↦ C₀ * Real.exp (-(M * Real.exp (ρ * σ)))) atTop (𝓝 0) := by
      have := (Real.tendsto_exp_neg_atTop_nhds_zero.comp
        (tendsto_id.atTop_mul_const hk)).const_mul C₀
      simpa using this
    have hle : ‖g (X σ)‖ ≤ 0 := ge_of_tendsto ht <| by
      filter_upwards [eventually_gt_atTop 0] with M hM
      have := hbound σ M hM
      rw [Real.exp_neg, ← div_eq_mul_inv, le_div_iff₀ (Real.exp_pos _)]
      exact this
    exact norm_le_zero_iff.1 hle
  -- identity theorem
  have hreal : ∀ σ : ℝ, (z₀ : ℂ) + cexp σ = ((z₀ + Real.exp σ : ℝ) : ℂ) := fun σ ↦ by
    push_cast [Complex.ofReal_exp]; rfl
  have hXσ : ∀ σ : ℝ, X σ = ((1 / (z₀ + Real.exp σ) : ℝ) : ℂ) * cexp (γ * I) := fun σ ↦ by
    simp only [hX]; rw [hreal]; push_cast; ring
  have e0 : X 0 = ((1 / (z₀ + 1) : ℝ) : ℂ) * cexp (γ * I) := by
    rw [show (0 : ℂ) = ((0 : ℝ) : ℂ) by simp, hXσ, Real.exp_zero]
  have hx₁ : X 0 ∈ openSector r α β := by
    have e := e0
    have hp : (0 : ℝ) < 1 / (z₀ + 1) := by positivity
    refine ⟨by rw [e]; exact mul_ne_zero (by exact_mod_cast hp.ne') (Complex.exp_ne_zero _),
      ?_, ?_, ?_⟩
    · rw [e, arg_real_mul_exp hp (by linarith) (by linarith)]; linarith
    · rw [e, arg_real_mul_exp hp (by linarith) (by linarith)]; linarith
    · rw [e, norm_real_mul_exp hp.le]
      calc 1 / (z₀ + 1) < 1 / z₀ := one_div_lt_one_div_of_lt hz (by linarith)
        _ = r * Real.sin ph := by rw [hz₀, one_div_one_div]
        _ ≤ r := mul_le_of_le_one_right hr.le (Real.sin_le_one _)
  have hDU : DifferentiableOn ℂ g (openSector r α β) := fun x hx ↦
    (hd x hx.1 hx.2.1.le hx.2.2.1.le hx.2.2.2.le).differentiableWithinAt
  have hU : AnalyticOnNhd ℂ g (openSector r α β) := hDU.analyticOnNhd (isOpen_openSector hβ)
  have hcont : Continuous fun σ : ℝ ↦ X σ := by
    have : (fun σ : ℝ ↦ X σ) = fun σ : ℝ ↦ ((1 / (z₀ + Real.exp σ) : ℝ) : ℂ) * cexp (γ * I) :=
      funext hXσ
    rw [this]
    refine Continuous.mul (Complex.continuous_ofReal.comp ?_) continuous_const
    exact continuous_const.div (continuous_const.add Real.continuous_exp)
      fun σ ↦ (by positivity : (0 : ℝ) < z₀ + Real.exp σ).ne'
  have hne : ∀ σ : ℝ, σ ≠ 0 → X σ ≠ X 0 := by
    intro σ hσ h
    have h1 := congrArg norm h
    rw [hXσ, e0, norm_real_mul_exp (by positivity), norm_real_mul_exp (by positivity)] at h1
    have h2 : z₀ + Real.exp σ = z₀ + 1 := by
      have := congrArg (fun y ↦ 1 / y) h1
      simpa using this
    have : Real.exp σ = 1 := by linarith
    exact hσ (Real.exp_eq_one_iff σ |>.1 this)
  have ht : Tendsto (fun σ : ℝ ↦ X σ) (𝓝[≠] 0) (𝓝[≠] (X 0)) := by
    refine tendsto_nhdsWithin_iff.2 ⟨?_, eventually_nhdsWithin_of_forall fun σ hσ ↦ hne σ hσ⟩
    have := hcont.tendsto 0
    simp only [Complex.ofReal_zero] at this
    exact this.mono_left nhdsWithin_le_nhds
  have hfreq : ∃ᶠ x in 𝓝[≠] (X 0), g x = 0 :=
    ht.frequently (Eventually.frequently (Eventually.of_forall fun σ ↦ hzero σ))
  intro x hx
  exact hU.eqOn_zero_of_preconnected_of_frequently_eq_zero (isPreconnected_openSector hα.le hβ)
    hx₁ hfreq hx

end QSeries.Analytic
