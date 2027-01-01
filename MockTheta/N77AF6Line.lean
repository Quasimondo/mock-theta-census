module

public import MockTheta.N76GP293
public import MockTheta.N76GT237
public import MockTheta.N77AF5T338
import Mathlib.Tactic

/-!
# v290 Lemma P414: the phases `h_{±,θ,φ}` on a general tilted line

`F_m(w) = −(w − π/2)²/2 + L(w)/2 + m(w − π)` with `L = n69_f_L` (the continued `Li₂(e^{iw})`),
`w(λ) = x₀ + λe^{iθ}`, `h(λ) = Re[e^{−iφ}(F_m(x₀) − F_m(w(λ)))]` (`n77_af6_h`). For `m = 0`,
`x₀ = π/3` this is `h_{+,θ,φ}` (`n77_af5_hp`), for `m = π`, `x₀ = 5π/3` it is `h_{−,θ,φ}`
(`n77_af5_hm`).

For `0 < θ < π` (so `sin θ > 0`) and `0 < x₀ < 2π`: `h` is twice differentiable with
`h″ = Re[e^{−iφ}e^{2iθ}(1 − S(w)/2)]`, `S(w) = −e^{iw}/(1 − e^{iw})` (`n77_af6_H2`), as in
`N76.n76_gp_hasDerivAt_dh` for `θ = π/12`; `h(0) = h′(0) = 0` in the two cases. The chord bound
`n77_af6_chord`: if `g″ ≤ M` on `[a, b]`, `M ≥ 0`, then `g ≥ min(g(a), g(b)) − M(b − a)²/8` there.
-/

@[expose] public section

open Complex Set Filter Topology
open scoped Real

noncomputable section

namespace MockTheta.N77

open MockTheta.V189 MockTheta.N69 MockTheta.N76

/-- `F_m(w) = −(w − π/2)²/2 + L(w)/2 + m(w − π)`. -/
def n77_af6_F (m : ℝ) (w : ℂ) : ℂ := -(w - π / 2) ^ 2 / 2 + n69_f_L w / 2 + m * (w - π)

/-- The line `w(λ) = x₀ + λe^{iθ}`. -/
def n77_af6_w (x₀ θ l : ℝ) : ℂ := x₀ + l * cexp (θ * I)

/-- `h(λ) = Re[e^{−iφ}(F_m(x₀) − F_m(w(λ)))]`. -/
def n77_af6_h (m x₀ θ φ l : ℝ) : ℝ :=
  (cexp (-(φ * I)) * (n77_af6_F m x₀ - n77_af6_F m (n77_af6_w x₀ θ l))).re

lemma n77_af6_hp_eq (θ φ l : ℝ) : n77_af5_hp θ φ l = n77_af6_h 0 (π / 3) θ φ l := by
  rw [n77_af5_hp, n77_af6_h, n77_af6_F, n77_af6_F, n77_af6_w, n76_gp_Phi, n76_gp_Phi]
  congr 3
  · push_cast; ring_nf
  · push_cast; ring_nf

lemma n77_af6_hm_eq (θ φ l : ℝ) : n77_af5_hm θ φ l = n77_af6_h π (5 * π / 3) θ φ l := by
  rw [n77_af5_hm, n77_af6_h, n77_af6_F, n77_af6_F, n77_af6_w, n69_f_Psi, n69_f_Psi]
  congr 2
  push_cast; ring_nf

/-! ### The line -/

section line

variable {x₀ θ : ℝ}

lemma n77_af6_w_re (l : ℝ) : (n77_af6_w x₀ θ l).re = x₀ + l * Real.cos θ := by
  simp [n77_af6_w, Complex.exp_ofReal_mul_I_re]

lemma n77_af6_w_im (l : ℝ) : (n77_af6_w x₀ θ l).im = l * Real.sin θ := by
  simp [n77_af6_w, Complex.exp_ofReal_mul_I_im]

lemma n77_af6_hasDerivAt_w (l : ℝ) : HasDerivAt (n77_af6_w x₀ θ) (cexp (θ * I)) l := by
  unfold n77_af6_w
  have h := (((hasDerivAt_id (l : ℂ)).mul_const (cexp (θ * I))).const_add
    (x₀ : ℂ)).comp_ofReal
  simp only [id, one_mul] at h
  exact h

lemma n77_af6_continuous_w : Continuous (n77_af6_w x₀ θ) := by
  unfold n77_af6_w; fun_prop

/-- The set of `λ` where the first piece is used: `λ > 0` or `w` in the strip. -/
def n77_af6_G (x₀ θ : ℝ) : Set ℝ := Ioi 0 ∪ {l | |(n77_af6_w x₀ θ l).re - π| < π}

lemma n77_af6_isOpen_G : IsOpen (n77_af6_G x₀ θ) :=
  isOpen_Ioi.union (isOpen_lt (continuous_abs.comp ((continuous_re.comp
    n77_af6_continuous_w).sub continuous_const)) continuous_const)

lemma n77_af6_mem_G (hx : |x₀ - π| < π) {l : ℝ} (hl : 0 ≤ l) : l ∈ n77_af6_G x₀ θ := by
  rcases hl.lt_or_eq with h | rfl
  · exact Or.inl h
  · right
    change |(n77_af6_w x₀ θ 0).re - π| < π
    rw [n77_af6_w_re, zero_mul, add_zero]; exact hx

lemma n77_af6_G_cases (hs : 0 < Real.sin θ) {l : ℝ} (hl : l ∈ n77_af6_G x₀ θ) :
    (0 ≤ (n77_af6_w x₀ θ l).im ∨ |(n77_af6_w x₀ θ l).re - π| < π) ∧
      cexp (I * n77_af6_w x₀ θ l) ∈ Uslit := by
  rcases hl with h | h
  · have him : 0 < (n77_af6_w x₀ θ l).im := by rw [n77_af6_w_im]; exact mul_pos h hs
    exact ⟨Or.inl him.le, n69_f_mem_of_im_pos him⟩
  · exact ⟨Or.inr h, n69_f_mem_of_strip h⟩

lemma n77_af6_neg_im (hs : 0 < Real.sin θ) {l : ℝ} (hl : l < 0) :
    (n77_af6_w x₀ θ l).im < 0 := by
  rw [n77_af6_w_im]; exact mul_neg_of_neg_of_pos hl hs

/-- Derivative along the line of a function that is locally one of two pieces. -/
lemma n77_af6_line (hx : |x₀ - π| < π) {F F1 F2 G : ℂ → ℂ}
    (h1 : ∀ l ∈ n77_af6_G x₀ θ, F (n77_af6_w x₀ θ l) = F1 (n77_af6_w x₀ θ l) ∧
      HasDerivAt F1 (G (n77_af6_w x₀ θ l)) (n77_af6_w x₀ θ l))
    (h2 : ∀ l < 0, F (n77_af6_w x₀ θ l) = F2 (n77_af6_w x₀ θ l) ∧
      HasDerivAt F2 (G (n77_af6_w x₀ θ l)) (n77_af6_w x₀ θ l)) (l : ℝ) :
    HasDerivAt (fun m : ℝ ↦ F (n77_af6_w x₀ θ m)) (G (n77_af6_w x₀ θ l) * cexp (θ * I)) l := by
  rcases lt_or_ge l 0 with hl | hl
  · have hev : (fun m : ℝ ↦ F2 (n77_af6_w x₀ θ m)) =ᶠ[𝓝 l] fun m ↦ F (n77_af6_w x₀ θ m) :=
      Filter.eventually_of_mem (Iio_mem_nhds hl) fun m hm ↦ ((h2 m hm).1).symm
    exact (((h2 l hl).2).comp l (n77_af6_hasDerivAt_w l)).congr_of_eventuallyEq hev.symm
  · have hG := n77_af6_mem_G (θ := θ) hx hl
    have hev : (fun m : ℝ ↦ F1 (n77_af6_w x₀ θ m)) =ᶠ[𝓝 l] fun m ↦ F (n77_af6_w x₀ θ m) :=
      Filter.eventually_of_mem (n77_af6_isOpen_G.mem_nhds hG) fun m hm ↦ ((h1 m hm).1).symm
    exact (((h1 l hG).2).comp l (n77_af6_hasDerivAt_w l)).congr_of_eventuallyEq hev.symm

lemma n77_af6_hasDerivAt_L (hx : |x₀ - π| < π) (hs : 0 < Real.sin θ) (l : ℝ) :
    HasDerivAt (fun m : ℝ ↦ n69_f_L (n77_af6_w x₀ θ m))
      (n69_f_D (n77_af6_w x₀ θ l) * cexp (θ * I)) l := by
  refine n77_af6_line hx (F1 := n69_f_A1) (F2 := n69_f_A2) ?_ ?_ l
  · intro m hm
    obtain ⟨hc, hz⟩ := n77_af6_G_cases hs hm
    obtain ⟨e1, e2⟩ := n69_f_eq1 hc hz
    exact ⟨e1, e2 ▸ n69_f_hasDerivAt_A1 hz⟩
  · intro m hm
    have hi := n77_af6_neg_im (x₀ := x₀) hs hm
    obtain ⟨e1, e2⟩ := n69_f_eq2 hi
    exact ⟨e1, e2 ▸ n69_f_hasDerivAt_A2 (n69_f_mem_of_im_neg hi)⟩

lemma n77_af6_hasDerivAt_D (hx : |x₀ - π| < π) (hs : 0 < Real.sin θ) (l : ℝ) :
    HasDerivAt (fun m : ℝ ↦ n69_f_D (n77_af6_w x₀ θ m))
      (n69_f_S (n77_af6_w x₀ θ l) * cexp (θ * I)) l := by
  refine n77_af6_line hx (F1 := n69_f_D1) (F2 := n69_f_D2) ?_ ?_ l
  · intro m hm
    obtain ⟨hc, hz⟩ := n77_af6_G_cases hs hm
    exact ⟨(n69_f_eq1 hc hz).2, n69_f_hasDerivAt_D1 hz⟩
  · intro m hm
    have hi := n77_af6_neg_im (x₀ := x₀) hs hm
    refine ⟨(n69_f_eq2 hi).2, n69_f_hasDerivAt_D2 (n69_f_mem_of_im_neg hi) ?_⟩
    intro h1
    have := congrArg norm h1
    rw [n69_f_norm_eI, norm_one, Real.exp_eq_one_iff] at this
    linarith

end line

/-! ### `h` and its derivatives -/

/-- `F_m′(w) = −(w − π/2) + D(w)/2 + m`. -/
def n77_af6_dF (m : ℝ) (w : ℂ) : ℂ := -(w - π / 2) + n69_f_D w / 2 + m

/-- `h′(λ) = Re[e^{−iφ}(−F_m′(w))e^{iθ}]`. -/
def n77_af6_dh (m x₀ θ φ l : ℝ) : ℝ :=
  (cexp (-(φ * I)) * (-(n77_af6_dF m (n77_af6_w x₀ θ l) * cexp (θ * I)))).re

/-- `h″(λ) = Re[e^{−iφ}e^{2iθ}(1 − S(w)/2)]`. -/
def n77_af6_H2 (x₀ θ φ l : ℝ) : ℝ :=
  (cexp (-(φ * I)) * cexp (θ * I) ^ 2 * (1 - n69_f_S (n77_af6_w x₀ θ l) / 2)).re

section deriv

variable {m x₀ θ φ : ℝ}

lemma n77_af6_hasDerivAt_re {f : ℝ → ℂ} {f' : ℂ} {x : ℝ} (h : HasDerivAt f f' x) :
    HasDerivAt (fun t ↦ (f t).re) f'.re x := by
  convert (Complex.reCLM.hasFDerivAt).comp_hasDerivAt x h using 1 <;> rfl

lemma n77_af6_hasDerivAt_h (hx : |x₀ - π| < π) (hs : 0 < Real.sin θ) (l : ℝ) :
    HasDerivAt (n77_af6_h m x₀ θ φ) (n77_af6_dh m x₀ θ φ l) l := by
  have hw := n77_af6_hasDerivAt_w (x₀ := x₀) (θ := θ) l
  have hF : HasDerivAt (fun t : ℝ ↦ n77_af6_F m (n77_af6_w x₀ θ t))
      (n77_af6_dF m (n77_af6_w x₀ θ l) * cexp (θ * I)) l := by
    have key := ((((hw.sub_const ((π : ℂ) / 2)).pow 2).neg.div_const 2).add
      ((n77_af6_hasDerivAt_L hx hs l).div_const 2)).add ((hw.sub_const (π : ℂ)).const_mul
        (m : ℂ))
    refine key.congr_deriv ?_
    simp only [n77_af6_dF]
    push_cast
    ring
  have := n77_af6_hasDerivAt_re ((hF.const_sub (n77_af6_F m x₀)).const_mul (cexp (-(φ * I))))
  refine this.congr_deriv ?_
  simp only [n77_af6_dh]

lemma n77_af6_hasDerivAt_dh (hx : |x₀ - π| < π) (hs : 0 < Real.sin θ) (l : ℝ) :
    HasDerivAt (n77_af6_dh m x₀ θ φ) (n77_af6_H2 x₀ θ φ l) l := by
  have hw := n77_af6_hasDerivAt_w (x₀ := x₀) (θ := θ) l
  have hd : HasDerivAt (fun t : ℝ ↦ n77_af6_dF m (n77_af6_w x₀ θ t))
      ((-1 + n69_f_S (n77_af6_w x₀ θ l) / 2) * cexp (θ * I)) l := by
    have key := ((hw.sub_const ((π : ℂ) / 2)).neg.add
      ((n77_af6_hasDerivAt_D hx hs l).div_const 2)).add_const (m : ℂ)
    refine key.congr_deriv ?_
    ring
  have := n77_af6_hasDerivAt_re (((hd.mul_const (cexp (θ * I))).neg).const_mul
    (cexp (-(φ * I))))
  refine this.congr_deriv ?_
  simp only [n77_af6_H2]
  congr 1
  ring

lemma n77_af6_h_zero : n77_af6_h m x₀ θ φ 0 = 0 := by
  simp [n77_af6_h, n77_af6_w]

lemma n77_af6_dh_zero (hd : n77_af6_dF m x₀ = 0) : n77_af6_dh m x₀ θ φ 0 = 0 := by
  simp [n77_af6_dh, n77_af6_w, hd]

end deriv

/-- `F_0′(π/3) = 0`. -/
lemma n77_af6_dF_p : n77_af6_dF 0 (π / 3 : ℝ) = 0 := by
  have him : 0 ≤ ((π : ℂ) / 3).im := by simp
  have hD : n69_f_D (π / 3) = -(π / 3) := by
    simp only [n69_f_D, him, ↓reduceIte]
    rw [n69_f_D1, n76_gp_log_s]
    ring_nf
    rw [I_sq]
    ring
  rw [n77_af6_dF]
  push_cast
  rw [hD]
  ring

/-- `F_π′(5π/3) = 0`. -/
lemma n77_af6_dF_m : n77_af6_dF π (5 * π / 3 : ℝ) = 0 := by
  have him : 0 ≤ ((5 * π / 3 : ℂ)).im := by simp
  have hD : n69_f_D (5 * π / 3) = π / 3 := by
    simp only [n69_f_D, him, ↓reduceIte]
    rw [n69_f_D1, n69_f_log_s]
    ring_nf
    rw [I_sq]
    ring
  rw [n77_af6_dF]
  push_cast
  rw [hD]
  ring

/-! ### The chord bound -/

/-- If `g″ ≤ M` on `[a, b]` and `M ≥ 0`, then `g ≥ min(g(a), g(b)) − M(b − a)²/8` on `[a, b]`. -/
lemma n77_af6_chord {g g1 g2 : ℝ → ℝ} (hg : ∀ x, HasDerivAt g (g1 x) x)
    (hg1 : ∀ x, HasDerivAt g1 (g2 x) x) {a b M : ℝ} (hM0 : 0 ≤ M)
    (hM : ∀ x ∈ Icc a b, g2 x ≤ M) {x : ℝ} (hx : x ∈ Icc a b) :
    min (g a) (g b) - M * (b - a) ^ 2 / 8 ≤ g x := by
  have hab : a ≤ b := hx.1.trans hx.2
  set f : ℝ → ℝ := fun t ↦ -(g t + M * (t - a) * (b - t) / 2)
  set f1 : ℝ → ℝ := fun t ↦ -(g1 t + M * ((b - t) - (t - a)) / 2)
  set f2 : ℝ → ℝ := fun t ↦ -(g2 t - M)
  have hf : ∀ t, HasDerivAt f (f1 t) t := fun t ↦ by
    have h1 : HasDerivAt (fun t : ℝ ↦ M * (t - a) * (b - t) / 2)
        (M * ((b - t) - (t - a)) / 2) t := by
      have := ((((hasDerivAt_id t).sub_const a).const_mul M).mul
        ((hasDerivAt_id t).const_sub b)).div_const 2
      refine this.congr_deriv ?_
      simp only [id]; ring
    exact ((hg t).add h1).neg
  have hf1 : ∀ t, HasDerivAt f1 (f2 t) t := fun t ↦ by
    have h1 : HasDerivAt (fun t : ℝ ↦ M * ((b - t) - (t - a)) / 2) (-M) t := by
      have := ((((hasDerivAt_id t).const_sub b).sub ((hasDerivAt_id t).sub_const a)).const_mul
        M).div_const 2
      refine this.congr_deriv ?_
      ring
    have := ((hg1 t).add h1).neg
    refine this.congr_deriv ?_
    ring
  have hconv : ConvexOn ℝ (Icc a b) f := by
    refine convexOn_of_hasDerivWithinAt2_nonneg (convex_Icc a b)
      (fun t _ ↦ (hf t).continuousAt.continuousWithinAt) (f' := f1) (f'' := f2)
      (fun t _ ↦ (hf t).hasDerivWithinAt) (fun t _ ↦ (hf1 t).hasDerivWithinAt) ?_
    intro t ht
    rw [interior_Icc] at ht
    have := hM t ⟨ht.1.le, ht.2.le⟩
    simp only [f2]; linarith
  have hseg : x ∈ segment ℝ a b := by rw [segment_eq_Icc hab]; exact hx
  have key := hconv.le_on_segment (left_mem_Icc.2 hab) (right_mem_Icc.2 hab) hseg
  simp only [f, sub_self, mul_zero, zero_mul, zero_div, add_zero] at key
  have hq : (x - a) * (b - x) ≤ (b - a) ^ 2 / 4 := by nlinarith [sq_nonneg (x - a - (b - x))]
  have hq0 : M * (x - a) * (b - x) / 2 ≤ M * (b - a) ^ 2 / 8 := by
    have := mul_le_mul_of_nonneg_left hq hM0
    nlinarith
  rw [max_neg_neg] at key
  linarith

end MockTheta.N77
