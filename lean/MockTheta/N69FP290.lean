module

public import MockTheta.N52CBP290
public import MockTheta.N49Li2
import Mathlib.Tactic

/-!
# v227 Lemma P290 (a) and the whole Lemma P290

`Ψ(u) = −u²/2 + Li₂(e^{iû})/2 + πû`, `û = u + π/2`, with `Li₂(e^{iû})` continued to the lower half
plane as in Lemma P289 (b) of v227: the principal value (the series) for `Im û ≥ 0`,
`−Li₂(e^{−iû}) − π²/6 + (û − π)²/2` for `Im û < 0` (`n69_f_L`). On the line
`ℒ′ = {u_s + λe^{iφ}}`, `u_s = 7π/6`, `h(λ) = Re[e^{−iφ}(Ψ(u_s) − Ψ(u_s + λe^{iφ}))]` (`n69_f_h`).

Part (a): `h(0) = h′(0) = 0` and `h″(λ) = ½cos φ + ½Re[e^{iφ}/(1 − e^{iû})] = N52.n52_cb_H φ λ`.
Proof: near each point of `ℒ′` the function `n69_f_L` is one of the two analytic expressions
`Li₂(e^{iw})`, `−Li₂(e^{−iw}) − π²/6 + (w − π)²/2` (with the principal `Li2c`); near `λ = 0`
both agree by the reflection formula `N49.n49_Li2c_reflect`, so the first one is used on the
whole half line `λ ≥ 0` and slightly beyond. Both have the second derivative
`−e^{iw}/(1 − e^{iw})`. Then `h` is the double integral `N52.n52_cb_h` of `h″`, and (b), (c),
(d) of `MockTheta.N52CBP290` hold for the `h` of the text (`n69_f_P290`).
-/

@[expose] public section

open Complex Set Filter Topology
open scoped Real

noncomputable section

namespace MockTheta.N69

open MockTheta.V189 MockTheta.N52 MockTheta.N49

/-- The continuation of `Li₂(e^{iw})` of v227 Lemma P289 (b): the principal value for
`Im w ≥ 0`, `−Li₂(e^{−iw}) − π²/6 + (w − π)²/2` for `Im w < 0`. -/
def n69_f_L (w : ℂ) : ℂ :=
  if 0 ≤ w.im then V210.Li2 (cexp (I * w))
  else -V210.Li2 (cexp (-(I * w))) - (π : ℂ) ^ 2 / 6 + (w - π) ^ 2 / 2

/-- `Ψ(u) = −u²/2 + Li₂(e^{iû})/2 + πû`, `û = u + π/2` (v227). -/
def n69_f_Psi (u : ℂ) : ℂ := -u ^ 2 / 2 + n69_f_L (u + π / 2) / 2 + π * (u + π / 2)

/-- `h(λ) = Re[e^{−iφ}(Ψ(u_s) − Ψ(u_s + λe^{iφ}))]`, `u_s = 7π/6` (v227 §3). -/
def n69_f_h (φ l : ℝ) : ℝ :=
  (cexp (-(φ * I)) * (n69_f_Psi (7 * π / 6) - n69_f_Psi (7 * π / 6 + l * cexp (φ * I)))).re

/-! ### The two analytic pieces -/

/-- `Li₂(e^{iw})`, principal. -/
def n69_f_A1 (w : ℂ) : ℂ := Li2c (cexp (I * w))

/-- `−Li₂(e^{−iw}) − π²/6 + (w − π)²/2`, principal. -/
def n69_f_A2 (w : ℂ) : ℂ := -Li2c (cexp (-(I * w))) - (π : ℂ) ^ 2 / 6 + (w - π) ^ 2 / 2

/-- `−i·log(1 − e^{iw})`. -/
def n69_f_D1 (w : ℂ) : ℂ := -I * Complex.log (1 - cexp (I * w))

/-- `−i·log(1 − e^{−iw}) + w − π`. -/
def n69_f_D2 (w : ℂ) : ℂ := -I * Complex.log (1 - cexp (-(I * w))) + (w - π)

/-- The derivative of `n69_f_L` on `ℒ′`. -/
def n69_f_D (w : ℂ) : ℂ := if 0 ≤ w.im then n69_f_D1 w else n69_f_D2 w

/-- `−e^{iw}/(1 − e^{iw})`, the second derivative. -/
def n69_f_S (w : ℂ) : ℂ := -cexp (I * w) / (1 - cexp (I * w))

lemma n69_f_hasDerivAt_eI (w : ℂ) :
    HasDerivAt (fun w ↦ cexp (I * w)) (cexp (I * w) * I) w := by
  simpa using ((hasDerivAt_id w).const_mul I).cexp

lemma n69_f_hasDerivAt_emI (w : ℂ) :
    HasDerivAt (fun w ↦ cexp (-(I * w))) (cexp (-(I * w)) * (-I)) w := by
  simpa using ((hasDerivAt_id w).const_mul I).neg.cexp

lemma n69_f_hasDerivAt_A1 {w : ℂ} (hz : cexp (I * w) ∈ Uslit) :
    HasDerivAt n69_f_A1 (n69_f_D1 w) w := by
  have h := (hasDerivAt_Li2c hz).comp w (n69_f_hasDerivAt_eI w)
  refine h.congr_deriv ?_
  have h0 := Complex.exp_ne_zero (I * w)
  rw [fL_eq h0, n69_f_D1]
  field_simp

lemma n69_f_hasDerivAt_A2 {w : ℂ} (hz : cexp (-(I * w)) ∈ Uslit) :
    HasDerivAt n69_f_A2 (n69_f_D2 w) w := by
  have h := ((((hasDerivAt_Li2c hz).comp w (n69_f_hasDerivAt_emI w)).neg.sub_const
    ((π : ℂ) ^ 2 / 6)).add ((((hasDerivAt_id w).sub_const (π : ℂ)).pow 2).div_const 2))
  refine h.congr_deriv ?_
  have h0 := Complex.exp_ne_zero (-(I * w))
  rw [fL_eq h0, n69_f_D2]
  simp only [id]
  field_simp
  ring

lemma n69_f_hasDerivAt_D1 {w : ℂ} (hz : cexp (I * w) ∈ Uslit) :
    HasDerivAt n69_f_D1 (n69_f_S w) w := by
  have h := (((n69_f_hasDerivAt_eI w).const_sub 1).clog hz).const_mul (-I)
  refine h.congr_deriv ?_
  have h1 : 1 - cexp (I * w) ≠ 0 := slitPlane_ne_zero hz
  rw [n69_f_S]
  field_simp
  exact I_sq

lemma n69_f_hasDerivAt_D2 {w : ℂ} (hz : cexp (-(I * w)) ∈ Uslit) (hz1 : cexp (I * w) ≠ 1) :
    HasDerivAt n69_f_D2 (n69_f_S w) w := by
  have h := ((((n69_f_hasDerivAt_emI w).const_sub 1).clog hz).const_mul (-I)).add
    ((hasDerivAt_id w).sub_const (π : ℂ))
  refine h.congr_deriv ?_
  have h1 : 1 - cexp (-(I * w)) ≠ 0 := slitPlane_ne_zero hz
  have h2 : 1 - cexp (I * w) ≠ 0 := sub_ne_zero.2 (Ne.symm hz1)
  have he : cexp (-(I * w)) * cexp (I * w) = 1 := by
    rw [← Complex.exp_add]; simp
  rw [n69_f_S]
  field_simp
  ring_nf
  rw [I_sq]
  linear_combination -he

/-- In the strip `|Re w − π| < π` the two pieces and their derivatives agree. -/
lemma n69_f_reflect {w : ℂ} (hw : |w.re - π| < π) :
    n69_f_A2 w = n69_f_A1 w ∧ n69_f_D2 w = n69_f_D1 w := by
  set v : ℂ := I * w - I * π
  have hv : |v.im| < π := by simpa [v] using hw
  have hpi : cexp (-(I * π)) = -1 := by
    rw [Complex.exp_neg, mul_comm, Complex.exp_pi_mul_I]; norm_num
  have e1 : -cexp v = cexp (I * w) := by
    rw [show v = I * w + -(I * π) by ring, Complex.exp_add, hpi]; ring
  have e2 : -cexp (-v) = cexp (-(I * w)) := by
    rw [show -v = -(I * w) + -(I * π) + 2 * π * I by ring, Complex.exp_add, Complex.exp_add,
      hpi, Complex.exp_two_pi_mul_I]; ring
  constructor
  · have h := n49_Li2c_reflect hv
    rw [e1, e2] at h
    rw [n69_f_A1, n69_f_A2]
    have hv2 : v ^ 2 = -(w - π) ^ 2 := by
      simp only [v]; ring_nf; rw [I_sq]; ring
    rw [hv2] at h
    linear_combination -h
  · have h := n49_log_one_add_exp hv
    have e1' : 1 + cexp v = 1 - cexp (I * w) := by rw [← e1]; ring
    have e2' : 1 + cexp (-v) = 1 - cexp (-(I * w)) := by rw [← e2]; ring
    rw [e1', e2'] at h
    rw [n69_f_D1, n69_f_D2, h]
    simp only [v]
    ring_nf
    rw [I_sq]
    ring

lemma n69_f_norm_eI (w : ℂ) : ‖cexp (I * w)‖ = Real.exp (-w.im) := by
  rw [Complex.norm_exp]; simp

lemma n69_f_norm_emI (w : ℂ) : ‖cexp (-(I * w))‖ = Real.exp w.im := by
  rw [Complex.norm_exp]; simp

lemma n69_f_mem_of_im_pos {w : ℂ} (hw : 0 < w.im) : cexp (I * w) ∈ Uslit :=
  ball_subset_Ud (by rw [Metric.mem_ball, dist_zero_right, n69_f_norm_eI]; simpa using hw)

lemma n69_f_mem_of_im_neg {w : ℂ} (hw : w.im < 0) : cexp (-(I * w)) ∈ Uslit :=
  ball_subset_Ud (by rw [Metric.mem_ball, dist_zero_right, n69_f_norm_emI]; simpa using hw)

lemma n69_f_mem_of_strip {w : ℂ} (hw : |w.re - π| < π) : cexp (I * w) ∈ Uslit := by
  rw [mem_Ud]
  have hre : (cexp (I * w)).re = Real.exp (-w.im) * Real.cos w.re := by
    rw [Complex.exp_re]; simp
  have him : (cexp (I * w)).im = Real.exp (-w.im) * Real.sin w.re := by
    rw [Complex.exp_im]; simp
  rw [hre, him]
  rw [abs_lt] at hw
  rcases lt_trichotomy w.re π with h | h | h
  · right
    exact mul_ne_zero (Real.exp_pos _).ne'
      (Real.sin_pos_of_pos_of_lt_pi (by linarith) h).ne'
  · left
    rw [h, Real.cos_pi]
    nlinarith [Real.exp_pos (-w.im)]
  · right
    refine mul_ne_zero (Real.exp_pos _).ne' ?_
    have := Real.sin_pos_of_pos_of_lt_pi (x := w.re - π) (by linarith) (by linarith)
    rw [Real.sin_sub_pi] at this
    linarith

lemma n69_f_ne_one {z : ℂ} (hz : z ∈ Uslit) : z ≠ 1 := by
  rintro rfl
  exact slitPlane_ne_zero hz (by ring)

/-- Where `Im w ≥ 0` or `w` lies in the strip: `L = A1`, `D = D1`. -/
lemma n69_f_eq1 {w : ℂ} (hw : 0 ≤ w.im ∨ |w.re - π| < π) (hz : cexp (I * w) ∈ Uslit) :
    n69_f_L w = n69_f_A1 w ∧ n69_f_D w = n69_f_D1 w := by
  by_cases h : 0 ≤ w.im
  · refine ⟨?_, by simp [n69_f_D, h]⟩
    simp only [n69_f_L, h, ↓reduceIte]
    rw [n69_f_A1, Li2c_eq_Li2 _ (n69_f_ne_one hz)]
    rw [n69_f_norm_eI]; exact Real.exp_le_one_iff.2 (by linarith)
  · have hs := hw.resolve_left h
    have hr := n69_f_reflect hs
    push Not at h
    refine ⟨?_, by simp [n69_f_D, not_le.2 h, hr.2]⟩
    simp only [n69_f_L, not_le.2 h, ↓reduceIte]
    rw [← hr.1, n69_f_A2,
      Li2c_eq_Li2 _ (n69_f_ne_one (n69_f_mem_of_im_neg h))]
    rw [n69_f_norm_emI]; exact Real.exp_le_one_iff.2 h.le

/-- Where `Im w < 0`: `L = A2`, `D = D2`. -/
lemma n69_f_eq2 {w : ℂ} (hw : w.im < 0) : n69_f_L w = n69_f_A2 w ∧ n69_f_D w = n69_f_D2 w := by
  refine ⟨?_, by simp [n69_f_D, not_le.2 hw]⟩
  simp only [n69_f_L, not_le.2 hw, ↓reduceIte]
  rw [n69_f_A2,
    Li2c_eq_Li2 _ (n69_f_ne_one (n69_f_mem_of_im_neg hw))]
  rw [n69_f_norm_emI]; exact Real.exp_le_one_iff.2 hw.le

/-! ### The line `ℒ′` -/

/-- `û = 5π/3 + λe^{iφ}` on `ℒ′`. -/
def n69_f_uh (φ l : ℝ) : ℂ := 5 * π / 3 + l * cexp (φ * I)

lemma n69_f_uh_re (φ l : ℝ) : (n69_f_uh φ l).re = 5 * π / 3 + l * Real.cos φ := by
  simp [n69_f_uh, Complex.exp_ofReal_mul_I_re]

lemma n69_f_uh_im (φ l : ℝ) : (n69_f_uh φ l).im = l * Real.sin φ := by
  simp [n69_f_uh, Complex.exp_ofReal_mul_I_im]

lemma n69_f_hasDerivAt_uh (φ l : ℝ) : HasDerivAt (n69_f_uh φ) (cexp (φ * I)) l := by
  unfold n69_f_uh
  have h := (((hasDerivAt_id (l : ℂ)).mul_const (cexp (φ * I))).const_add
    (5 * π / 3 : ℂ)).comp_ofReal
  simp only [id, one_mul] at h
  exact h

lemma n69_f_continuous_uh (φ : ℝ) : Continuous (n69_f_uh φ) := by
  unfold n69_f_uh; fun_prop

/-- The set of `λ` where the first piece is used: `λ > 0` or `û` in the strip. -/
def n69_f_G (φ : ℝ) : Set ℝ := Ioi 0 ∪ {l | |(n69_f_uh φ l).re - π| < π}

lemma n69_f_isOpen_G (φ : ℝ) : IsOpen (n69_f_G φ) :=
  isOpen_Ioi.union (isOpen_lt (continuous_abs.comp ((continuous_re.comp
    (n69_f_continuous_uh φ)).sub continuous_const)) continuous_const)

lemma n69_f_mem_G {φ l : ℝ} (hl : 0 ≤ l) : l ∈ n69_f_G φ := by
  rcases hl.lt_or_eq with h | rfl
  · exact Or.inl h
  · right
    change |(n69_f_uh φ 0).re - π| < π
    rw [n69_f_uh_re, zero_mul, add_zero, abs_lt]; constructor <;> linarith [Real.pi_pos]

lemma n69_f_G_cases {φ l : ℝ} (hs : 0 < Real.sin φ) (hl : l ∈ n69_f_G φ) :
    (0 ≤ (n69_f_uh φ l).im ∨ |(n69_f_uh φ l).re - π| < π) ∧ cexp (I * n69_f_uh φ l) ∈ Uslit := by
  rcases hl with h | h
  · have him : 0 < (n69_f_uh φ l).im := by rw [n69_f_uh_im]; exact mul_pos h hs
    exact ⟨Or.inl him.le, n69_f_mem_of_im_pos him⟩
  · exact ⟨Or.inr h, n69_f_mem_of_strip h⟩

lemma n69_f_neg_im {φ l : ℝ} (hs : 0 < Real.sin φ) (hl : l < 0) : (n69_f_uh φ l).im < 0 := by
  rw [n69_f_uh_im]; exact mul_neg_of_neg_of_pos hl hs

/-- Derivative along `ℒ′` of a function that is locally one of two pieces. -/
lemma n69_f_line {φ : ℝ} {F F1 F2 G : ℂ → ℂ}
    (h1 : ∀ l ∈ n69_f_G φ, F (n69_f_uh φ l) = F1 (n69_f_uh φ l) ∧
      HasDerivAt F1 (G (n69_f_uh φ l)) (n69_f_uh φ l))
    (h2 : ∀ l < 0, F (n69_f_uh φ l) = F2 (n69_f_uh φ l) ∧
      HasDerivAt F2 (G (n69_f_uh φ l)) (n69_f_uh φ l)) (l : ℝ) :
    HasDerivAt (fun m : ℝ ↦ F (n69_f_uh φ m)) (G (n69_f_uh φ l) * cexp (φ * I)) l := by
  rcases lt_or_ge l 0 with hl | hl
  · have hev : (fun m : ℝ ↦ F2 (n69_f_uh φ m)) =ᶠ[𝓝 l] fun m ↦ F (n69_f_uh φ m) :=
      Filter.eventually_of_mem (Iio_mem_nhds hl) fun m hm ↦ ((h2 m hm).1).symm
    exact (((h2 l hl).2).comp l (n69_f_hasDerivAt_uh φ l)).congr_of_eventuallyEq hev.symm
  · have hG := n69_f_mem_G (φ := φ) hl
    have hev : (fun m : ℝ ↦ F1 (n69_f_uh φ m)) =ᶠ[𝓝 l] fun m ↦ F (n69_f_uh φ m) :=
      Filter.eventually_of_mem ((n69_f_isOpen_G φ).mem_nhds hG) fun m hm ↦ ((h1 m hm).1).symm
    exact (((h1 l hG).2).comp l (n69_f_hasDerivAt_uh φ l)).congr_of_eventuallyEq hev.symm

lemma n69_f_hasDerivAt_L {φ : ℝ} (hs : 0 < Real.sin φ) (l : ℝ) :
    HasDerivAt (fun m : ℝ ↦ n69_f_L (n69_f_uh φ m))
      (n69_f_D (n69_f_uh φ l) * cexp (φ * I)) l := by
  refine n69_f_line (F1 := n69_f_A1) (F2 := n69_f_A2) ?_ ?_ l
  · intro m hm
    obtain ⟨hc, hz⟩ := n69_f_G_cases hs hm
    obtain ⟨e1, e2⟩ := n69_f_eq1 hc hz
    exact ⟨e1, e2 ▸ n69_f_hasDerivAt_A1 hz⟩
  · intro m hm
    have hi := n69_f_neg_im hs hm
    obtain ⟨e1, e2⟩ := n69_f_eq2 hi
    exact ⟨e1, e2 ▸ n69_f_hasDerivAt_A2 (n69_f_mem_of_im_neg hi)⟩

lemma n69_f_hasDerivAt_D {φ : ℝ} (hs : 0 < Real.sin φ) (l : ℝ) :
    HasDerivAt (fun m : ℝ ↦ n69_f_D (n69_f_uh φ m))
      (n69_f_S (n69_f_uh φ l) * cexp (φ * I)) l := by
  refine n69_f_line (F1 := n69_f_D1) (F2 := n69_f_D2) ?_ ?_ l
  · intro m hm
    obtain ⟨hc, hz⟩ := n69_f_G_cases hs hm
    exact ⟨(n69_f_eq1 hc hz).2, n69_f_hasDerivAt_D1 hz⟩
  · intro m hm
    have hi := n69_f_neg_im hs hm
    refine ⟨(n69_f_eq2 hi).2, n69_f_hasDerivAt_D2 (n69_f_mem_of_im_neg hi) ?_⟩
    intro h1
    have := congrArg norm h1
    rw [n69_f_norm_eI, norm_one, Real.exp_eq_one_iff] at this
    linarith

/-! ### `Ψ` and `h` on `ℒ′` -/

/-- `Ψ′(u)` as a function of `w = û = u + π/2` on `ℒ′`. -/
def n69_f_dPsi (w : ℂ) : ℂ := -(w - π / 2) + n69_f_D w / 2 + π

lemma n69_f_Psi_line (φ l : ℝ) :
    n69_f_Psi (7 * π / 6 + l * cexp (φ * I)) =
      -(n69_f_uh φ l - π / 2) ^ 2 / 2 + n69_f_L (n69_f_uh φ l) / 2 + π * n69_f_uh φ l := by
  have hu : (7 * π / 6 + l * cexp (φ * I) : ℂ) = n69_f_uh φ l - π / 2 := by
    simp only [n69_f_uh]; ring
  rw [n69_f_Psi, hu, sub_add_cancel]

lemma n69_f_hasDerivAt_Psi {φ : ℝ} (hs : 0 < Real.sin φ) (l : ℝ) :
    HasDerivAt (fun m : ℝ ↦ n69_f_Psi (7 * π / 6 + m * cexp (φ * I)))
      (n69_f_dPsi (n69_f_uh φ l) * cexp (φ * I)) l := by
  have hu := n69_f_hasDerivAt_uh φ l
  have key := (((((hu.sub_const ((π : ℂ) / 2)).pow 2).neg).div_const 2).add
    ((n69_f_hasDerivAt_L hs l).div_const 2)).add (hu.const_mul (π : ℂ))
  rw [show (fun m : ℝ ↦ n69_f_Psi (7 * π / 6 + m * cexp (φ * I))) = fun m ↦
    -(n69_f_uh φ m - π / 2) ^ 2 / 2 + n69_f_L (n69_f_uh φ m) / 2 + π * n69_f_uh φ m from
    funext fun m ↦ n69_f_Psi_line φ m]
  refine key.congr_deriv ?_
  simp only [n69_f_dPsi]
  push_cast
  ring

lemma n69_f_hasDerivAt_dPsi {φ : ℝ} (hs : 0 < Real.sin φ) (l : ℝ) :
    HasDerivAt (fun m : ℝ ↦ n69_f_dPsi (n69_f_uh φ m))
      ((-1 + n69_f_S (n69_f_uh φ l) / 2) * cexp (φ * I)) l := by
  have hu := n69_f_hasDerivAt_uh φ l
  have key := (((hu.sub_const ((π : ℂ) / 2)).neg).add
    ((n69_f_hasDerivAt_D hs l).div_const 2)).add_const (π : ℂ)
  refine key.congr_deriv ?_
  ring

lemma n69_f_hasDerivAt_re {f : ℝ → ℂ} {f' : ℂ} {x : ℝ} (h : HasDerivAt f f' x) :
    HasDerivAt (fun t ↦ (f t).re) f'.re x := by
  convert (Complex.reCLM.hasFDerivAt).comp_hasDerivAt x h using 1 <;> rfl

/-- `h′(λ) = −Re Ψ′(u_s + λe^{iφ})`. -/
def n69_f_dh (φ l : ℝ) : ℝ := -(n69_f_dPsi (n69_f_uh φ l)).re

lemma n69_f_exp_mul (φ : ℝ) : cexp (-(φ * I)) * cexp (φ * I) = 1 := by
  rw [← Complex.exp_add]; simp

lemma n69_f_hasDerivAt_h {φ : ℝ} (hs : 0 < Real.sin φ) (l : ℝ) :
    HasDerivAt (n69_f_h φ) (n69_f_dh φ l) l := by
  have key := n69_f_hasDerivAt_re
    (((n69_f_hasDerivAt_Psi hs l).const_sub (n69_f_Psi (7 * π / 6))).const_mul
      (cexp (-(φ * I))))
  refine key.congr_deriv ?_
  rw [n69_f_dh, ← neg_re]
  congr 1
  linear_combination (-n69_f_dPsi (n69_f_uh φ l)) * n69_f_exp_mul φ

/-- `z = e^{iû} ≠ 1` on `ℒ′`. -/
lemma n69_f_z_ne_one {φ : ℝ} (hs : 0 < Real.sin φ) (l : ℝ) :
    cexp (I * n69_f_uh φ l) ≠ 1 := by
  rcases lt_or_ge l 0 with hl | hl
  · intro h1
    have := congrArg norm h1
    rw [n69_f_norm_eI, norm_one, Real.exp_eq_one_iff] at this
    linarith [n69_f_neg_im hs hl]
  · exact n69_f_ne_one (n69_f_G_cases hs (n69_f_mem_G hl)).2

/-- The first form of `h″` in v227 Lemma P290 (a): `½cos φ + ½Re[e^{iφ}/(1 − e^{iû})]`. -/
def n69_f_H1 (φ l : ℝ) : ℝ :=
  Real.cos φ / 2 + (cexp (φ * I) / (1 - cexp (I * n69_f_uh φ l))).re / 2

lemma n69_f_hasDerivAt_dh {φ : ℝ} (hs : 0 < Real.sin φ) (l : ℝ) :
    HasDerivAt (n69_f_dh φ) (n69_f_H1 φ l) l := by
  have key := (n69_f_hasDerivAt_re (n69_f_hasDerivAt_dPsi hs l)).neg
  refine key.congr_deriv ?_
  have hz : 1 - cexp (I * n69_f_uh φ l) ≠ 0 := sub_ne_zero.2 (Ne.symm (n69_f_z_ne_one hs l))
  have e : -((-1 + n69_f_S (n69_f_uh φ l) / 2) * cexp (φ * I)) =
      cexp (φ * I) / 2 + cexp (φ * I) / (1 - cexp (I * n69_f_uh φ l)) / 2 := by
    rw [n69_f_S]; field_simp; ring
  rw [← neg_re, e, n69_f_H1, add_re, div_ofNat_re, div_ofNat_re, exp_ofReal_mul_I_re]

/-- The two forms of `h″` agree: `½cos φ + ½Re[e^{iφ}/(1 − e^{iû})] = n52_cb_H φ λ`. -/
lemma n69_f_H1_eq {φ : ℝ} (hs : 0 < Real.sin φ) (l : ℝ) : n69_f_H1 φ l = n52_cb_H φ l := by
  have hD := n52_cb_den_pos hs l
  set X := 5 * π / 3 + l * Real.cos φ
  set Y := l * Real.sin φ
  have hz : cexp (I * n69_f_uh φ l) =
      ((Real.exp (-Y) * Real.cos X : ℝ) : ℂ) + ((Real.exp (-Y) * Real.sin X : ℝ) : ℂ) * I := by
    have hre : (I * n69_f_uh φ l).re = -Y := by rw [I_mul_re, n69_f_uh_im]
    have him : (I * n69_f_uh φ l).im = X := by rw [I_mul_im, n69_f_uh_re]
    apply Complex.ext
    · rw [Complex.exp_re, hre, him]
      simp only [add_re, mul_re, ofReal_re, ofReal_im, I_re, I_im]; ring
    · rw [Complex.exp_im, hre, him]
      simp only [add_im, mul_im, ofReal_re, ofReal_im, I_re, I_im]; ring
  set a := Real.exp (-Y)
  set b := Real.exp Y
  have hab : a * b = 1 := by rw [← Real.exp_add]; simp
  have hb : 0 < b := Real.exp_pos Y
  have hcs := Real.sin_sq_add_cos_sq X
  have hch : Real.cosh Y = (b + a) / 2 := by rw [Real.cosh_eq]
  have hsh : Real.sinh Y = (b - a) / 2 := by rw [Real.sinh_eq]
  have hN : (1 - a * Real.cos X) ^ 2 + (a * Real.sin X) ^ 2 = a * (b + a - 2 * Real.cos X) := by
    linear_combination (-1 : ℝ) * hab + a ^ 2 * hcs
  have L : n69_f_H1 φ l = Real.cos φ / 2 + (Real.cos φ * (1 - a * Real.cos X) -
      Real.sin φ * (a * Real.sin X)) / ((1 - a * Real.cos X) ^ 2 + (a * Real.sin X) ^ 2) / 2 := by
    rw [n69_f_H1, hz, Complex.div_re, normSq_apply]
    simp only [sub_re, sub_im, one_re, one_im, add_re, add_im, mul_re, mul_im, ofReal_re,
      ofReal_im, I_re, I_im, exp_ofReal_mul_I_re, exp_ofReal_mul_I_im]
    ring
  have R : n52_cb_H φ l = 3 / 4 * Real.cos φ + (Real.cos φ * ((b - a) / 2) -
      Real.sin φ * Real.sin X) / (4 * ((b + a) / 2 - Real.cos X)) := by
    rw [n52_cb_H, ← hch, ← hsh]
  have ha : a ≠ 0 := (Real.exp_pos _).ne'
  have hD' : b + a - 2 * Real.cos X ≠ 0 := by rw [hch] at hD; intro h; linarith
  rw [L, R, hN]
  field_simp
  linear_combination (-4 * Real.cos φ) * hab

/-- `log(1 − e^{5πi/3}) = iπ/3`. -/
lemma n69_f_log_s : Complex.log (1 - cexp (I * (5 * π / 3))) = I * (π / 3) := by
  have e1 : cexp (I * (5 * π / 3)) = cexp (-(I * (π / 3))) := by
    rw [show I * (5 * π / 3) = -(I * (π / 3)) + 2 * π * I by ring, Complex.exp_add,
      Complex.exp_two_pi_mul_I, mul_one]
  have hc : Complex.cos ((π : ℂ) / 3) = 1 / 2 := by
    rw [show ((π : ℂ) / 3) = ((π / 3 : ℝ) : ℂ) by push_cast; ring, ← ofReal_cos,
      Real.cos_pi_div_three]; push_cast; ring
  have h2 := Complex.two_cos ((π : ℂ) / 3)
  rw [hc] at h2
  have e2 : 1 - cexp (I * (5 * π / 3)) = cexp (I * (π / 3)) := by
    rw [e1]
    have : cexp (-(I * (π / 3))) = cexp (-(π / 3) * I) := by ring_nf
    rw [this, show I * (π / 3 : ℂ) = π / 3 * I by ring]
    linear_combination h2
  rw [e2, Complex.log_exp]
  · have : (I * (π / 3 : ℂ)).im = π / 3 := by simp
    rw [this]; linarith [Real.pi_pos]
  · have : (I * (π / 3 : ℂ)).im = π / 3 := by simp
    rw [this]; linarith [Real.pi_pos]

/-- `h′(0) = −Re Ψ′(u_s) = 0`. -/
lemma n69_f_dh_zero (φ : ℝ) : n69_f_dh φ 0 = 0 := by
  have hu : n69_f_uh φ 0 = 5 * π / 3 := by simp [n69_f_uh]
  have him : 0 ≤ (5 * (π : ℂ) / 3).im := by simp
  have hD : n69_f_D (5 * π / 3) = π / 3 := by
    simp only [n69_f_D, him, ↓reduceIte]
    rw [n69_f_D1, n69_f_log_s]
    ring_nf
    rw [I_sq]
    ring
  have h0 : n69_f_dPsi (5 * π / 3) = 0 := by
    rw [n69_f_dPsi, hD]; ring
  rw [n69_f_dh, hu, h0, zero_re, neg_zero]

lemma n69_f_h_zero (φ : ℝ) : n69_f_h φ 0 = 0 := by simp [n69_f_h]

lemma n69_f_deriv_h {φ : ℝ} (hs : 0 < Real.sin φ) : deriv (n69_f_h φ) = n69_f_dh φ :=
  funext fun x ↦ (n69_f_hasDerivAt_h hs x).deriv

lemma n69_f_hasDerivAt_dh2 {φ : ℝ} (hs : 0 < Real.sin φ) (l : ℝ) :
    HasDerivAt (n69_f_dh φ) (n52_cb_H φ l) l :=
  n69_f_H1_eq hs l ▸ n69_f_hasDerivAt_dh hs l

/-- `h` is the double integral `n52_cb_h` of the explicit `h″`. -/
lemma n69_f_h_eq {φ : ℝ} (hs : 0 < Real.sin φ) (l : ℝ) : n69_f_h φ l = n52_cb_h φ l := by
  have hdh : ∀ t, n69_f_dh φ t = ∫ s in (0 : ℝ)..t, n52_cb_H φ s := fun t ↦ by
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ ↦ n69_f_hasDerivAt_dh2 hs x)
      ((n52_cb_H_cont hs).intervalIntegrable _ _), n69_f_dh_zero, sub_zero]
  have hc : Continuous (n69_f_dh φ) :=
    continuous_iff_continuousAt.2 fun x ↦ (n69_f_hasDerivAt_dh2 hs x).continuousAt
  rw [n52_cb_h]
  simp_rw [← hdh]
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ ↦ n69_f_hasDerivAt_h hs x)
    (hc.intervalIntegrable _ _), n69_f_h_zero, sub_zero]

/-- **Lemma P290 (a)** of v227: for `h(λ) = Re[e^{−iφ}(Ψ(u_s) − Ψ(u_s + λe^{iφ}))]`,
`h(0) = h′(0) = 0`, `h` is twice differentiable, and
`h″(λ) = ½cos φ + ½Re[e^{iφ}/(1 − e^{iû})]`
`= ¾cos φ + (cos φ·sinh Y − sin φ·sin X)/(4(cosh Y − cos X))`
with `û = 5π/3 + λe^{iφ}`, `Y = λ sin φ`, `X = 5π/3 + λ cos φ`.

Scope: `Ψ(u) = −u²/2 + Li₂(e^{iû})/2 + πû` with the continuation of `Li₂(e^{iû})` written out
as in Lemma P289 (b) (`n69_f_L`: the series for `Im û ≥ 0`, the inversion formula for
`Im û < 0`), so the analyticity of that continuation on the strip is used only along `ℒ′`;
the statement holds for all `0 < φ < π`, the text's range is `π/12 ≤ φ ≤ π/2`.

[formalises: v227 Lemma P290 (a)] -/
theorem n69_f_P290a {φ : ℝ} (h0 : 0 < φ) (hπ : φ < π) :
    n69_f_h φ 0 = 0 ∧ deriv (n69_f_h φ) 0 = 0 ∧
    ∀ l : ℝ, HasDerivAt (deriv (n69_f_h φ)) (Real.cos φ / 2 +
        (cexp (φ * I) / (1 - cexp (I * (5 * π / 3 + l * cexp (φ * I))))).re / 2) l ∧
      Real.cos φ / 2 + (cexp (φ * I) / (1 - cexp (I * (5 * π / 3 + l * cexp (φ * I))))).re / 2 =
        3 / 4 * Real.cos φ + (Real.cos φ * Real.sinh (l * Real.sin φ) -
          Real.sin φ * Real.sin (5 * π / 3 + l * Real.cos φ)) /
          (4 * (Real.cosh (l * Real.sin φ) - Real.cos (5 * π / 3 + l * Real.cos φ))) := by
  have hs := Real.sin_pos_of_pos_of_lt_pi h0 hπ
  refine ⟨n69_f_h_zero φ, by rw [n69_f_deriv_h hs, n69_f_dh_zero], fun l ↦ ?_⟩
  rw [n69_f_deriv_h hs]
  exact ⟨n69_f_hasDerivAt_dh hs l, n69_f_H1_eq hs l⟩

lemma n69_f_deriv2_h {φ : ℝ} (hs : 0 < Real.sin φ) (l : ℝ) :
    deriv (deriv (n69_f_h φ)) l = n52_cb_H φ l := by
  rw [n69_f_deriv_h hs]; exact (n69_f_hasDerivAt_dh2 hs l).deriv

/-- **Lemma P290** of v227 (`ℒ′` is a line of descent), all four parts, for
`h(λ) = Re[e^{−iφ}(Ψ(u_s) − Ψ(u_s + λe^{iφ}))]`, `π/12 ≤ φ ≤ π/2`:
(a) as in `n69_f_P290a`; (b) `h″(λ) ≥ 0.3·e^{−|λ|}` for `|λ| ≤ 20`;
(c) `h″(λ) ≥ −e^{−|Y|}/(2(1 − e^{−|Y|})²)` for `|Y| ≥ 0.7`; (d) `h(λ) ≥ 0.1·min(λ², |λ|)`.

Scope: `Ψ` as in `n69_f_P290a` (the continuation of `Li₂(e^{iû})` written out as in Lemma
P289 (b)); (b), (c), (d) are `N52.n52_cb_P290b`, `n52_cb_P290c`, `n52_cb_P290d` transferred
to this `h` by (a); nothing of the text is left out.

[formalises: v227 Lemma P290] -/
theorem n69_f_P290 {φ : ℝ} (h1 : π / 12 ≤ φ) (h2 : φ ≤ π / 2) :
    (n69_f_h φ 0 = 0 ∧ deriv (n69_f_h φ) 0 = 0 ∧
      ∀ l : ℝ, HasDerivAt (deriv (n69_f_h φ)) (Real.cos φ / 2 +
          (cexp (φ * I) / (1 - cexp (I * (5 * π / 3 + l * cexp (φ * I))))).re / 2) l ∧
        Real.cos φ / 2 + (cexp (φ * I) / (1 - cexp (I * (5 * π / 3 + l * cexp (φ * I))))).re / 2 =
          3 / 4 * Real.cos φ + (Real.cos φ * Real.sinh (l * Real.sin φ) -
            Real.sin φ * Real.sin (5 * π / 3 + l * Real.cos φ)) /
            (4 * (Real.cosh (l * Real.sin φ) - Real.cos (5 * π / 3 + l * Real.cos φ)))) ∧
    (∀ l, |l| ≤ 20 → 0.3 * Real.exp (-|l|) ≤ deriv (deriv (n69_f_h φ)) l) ∧
    (∀ l, 0.7 ≤ |l * Real.sin φ| →
      -(Real.exp (-|l * Real.sin φ|) / (2 * (1 - Real.exp (-|l * Real.sin φ|)) ^ 2)) ≤
        deriv (deriv (n69_f_h φ)) l) ∧
    (∀ l, 0.1 * min (l ^ 2) |l| ≤ n69_f_h φ l) := by
  have hs := n52_cb_sin_pos h1 h2
  refine ⟨n69_f_P290a (by linarith [Real.pi_pos]) (by linarith [Real.pi_pos]),
    fun l h ↦ ?_, fun l h ↦ ?_, fun l ↦ ?_⟩
  · rw [n69_f_deriv2_h hs]; exact n52_cb_P290b h1 h2 h
  · rw [n69_f_deriv2_h hs]; exact n52_cb_P290c h1 h2 h
  · rw [n69_f_h_eq hs]; exact n52_cb_P290d h1 h2 l

end MockTheta.N69
