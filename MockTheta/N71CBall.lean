module

public import MockTheta.N71CV
public import QSeries.Ball.Series
import Mathlib.Tactic

/-!
# Ball arithmetic for `f = n71_fi` (for Lemma P269 of v218)

Where `‖i·e^{iu}‖ < 1` (that is `Im u > 0`), `f(u) = A₁ + u²/2 − ½Li₂(i·e^{iu})` with the series
of `Li₂` (`n71_c_fi_eq`). `n71_c_fiB x ρ N` encloses `f` on the ball `x` (`n71_c_mem_fiB`): `e^{iu}`
by `expB8`, `Li₂` by `serB` (`N` terms and the geometric tail on `‖z‖ ≤ ρ/S`), `A₁ = iV/2` from
`n71_c_V_bounds`. The ball itself certifies `‖i·e^{iu}‖ < 1`.

Also: balls of points `(a + bi)/d` and of rectangles (`n71_c_mem_box`), lower bounds of linear
forms `α·Re w + β·Im w` on a ball (`n71_c_lin_ge`), and the comparison of `arg` with an angle
through a linear inequality (`n71_c_le_arg`, `n71_c_arg_le`).
-/

@[expose] public section

open Complex Finset

noncomputable section

namespace MockTheta.N71

open QSeries.Ball QSeries.Ball.CBall

/-! ### `f` through the series of `Li₂` -/

lemma n71_c_fi_eq {u : ℂ} (hz : ‖I * cexp (I * u)‖ < 1) :
    n71_fi u = V211.A1 + u ^ 2 / 2 - polylogSeries 2 (I * cexp (I * u)) / 2 := by
  have h1 : I * cexp (I * u) ≠ 1 := fun h ↦ by rw [h, norm_one] at hz; exact lt_irrefl _ hz
  rw [n71_fi, V189.PhiIc, V189.Li2c_eq_Li2 hz.le h1]
  simp only [V210.Li2, polylogSeries]; ring

/-- A successful `serB` certifies `‖z‖ < 1`. -/
lemma n71_c_norm_lt_of_serB {z : ℂ} {x y : CBall} (hz : Mem z x) {ρ : ℤ} {N e : ℕ}
    (h : serB x ρ N e = some y) : ‖z‖ < 1 := by
  unfold serB at h
  split_ifs at h with hc
  obtain ⟨hr0, hr1, hr2, hr3⟩ := hc
  have hS := S_pos
  have hρS : (ρ : ℝ) < S := by exact_mod_cast hr2
  have hcn : ‖x.c‖ ≤ ((ρ - x.rad : ℤ) : ℝ) / S := by
    have hsq : ‖x.c‖ ^ 2 ≤ (((ρ - x.rad : ℤ) : ℝ) / S) ^ 2 := by
      rw [Complex.sq_norm, Complex.normSq_apply, div_pow]
      have : ((x.re ^ 2 + x.im ^ 2 : ℤ) : ℝ) ≤ ((ρ - x.rad) ^ 2 : ℤ) := by exact_mod_cast hr3
      push_cast at this
      simp only [c]
      rw [le_div_iff₀ (by positivity)]
      field_simp
      push_cast
      nlinarith
    exact (pow_le_pow_iff_left₀ (norm_nonneg _) (div_nonneg (by
      exact_mod_cast sub_nonneg.2 hr1) hS.le) (by norm_num)).1 hsq
  have := norm_add_le (z - x.c) x.c
  rw [sub_add_cancel] at this
  unfold Mem at hz
  have e : ((ρ - x.rad : ℤ) : ℝ) / S + (x.rad : ℝ) / S = (ρ : ℝ) / S := by push_cast; ring
  have hρ1 : (ρ : ℝ) / S < 1 := by rw [div_lt_one hS]; exact hρS
  linarith

/-- `A₁ = iV/2` as a ball. -/
def n71_c_A1B : CBall := ⟨0, 9361184031602459882, 92233723⟩

lemma n71_c_mem_A1 : Mem V211.A1 n71_c_A1B := by
  obtain ⟨h1, h2⟩ := n71_c_V_bounds
  unfold Mem
  have e : V211.A1 - n71_c_A1B.c = (((V210.Vcl / 2 - 9361184031602459882 / S : ℝ)) : ℂ) * I := by
    apply Complex.ext <;> simp [V211.A1, n71_c_A1B, c]
  rw [e, norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Real.norm_eq_abs, abs_le]
  simp only [n71_c_A1B, S]
  constructor <;> push_cast <;> norm_num at h1 h2 ⊢ <;> linarith

/-- `f` on the ball `x`. -/
def n71_c_fiB (x : CBall) (ρ : ℤ) (N : ℕ) : Option CBall :=
  (expB8 (mulI x)).bind fun e ↦ (serB (mulI e) ρ N 2).map fun L ↦
    add (add n71_c_A1B (divInt (mul x x) 2)) (neg (divInt L 2))

lemma n71_c_mem_fiB {u : ℂ} {x y : CBall} (hu : Mem u x) {ρ : ℤ} {N : ℕ}
    (h : n71_c_fiB x ρ N = some y) : Mem (n71_fi u) y := by
  obtain ⟨e, he, h⟩ := Option.bind_eq_some_iff.1 h
  obtain ⟨L, hL, rfl⟩ := Option.map_eq_some_iff.1 h
  have hE := mem_mulI (mem_expB8 (mem_mulI hu) he)
  have hz := n71_c_norm_lt_of_serB hE hL
  have hLi := mem_serB_polylog hE hL
  have := mem_add (mem_add n71_c_mem_A1 (mem_divInt (mem_mul hu hu) (d := 2) (by norm_num)))
    (mem_neg (mem_divInt hLi (d := 2) (by norm_num)))
  rw [n71_c_fi_eq hz]
  convert this using 1
  push_cast; ring

/-- A successful `n71_c_fiB` certifies `Im u > 0` on the ball. -/
lemma n71_c_im_pos_of_fiB {u : ℂ} {x y : CBall} (hu : Mem u x) {ρ : ℤ} {N : ℕ}
    (h : n71_c_fiB x ρ N = some y) : ‖I * cexp (I * u)‖ < 1 := by
  obtain ⟨e, he, h⟩ := Option.bind_eq_some_iff.1 h
  obtain ⟨L, hL, -⟩ := Option.map_eq_some_iff.1 h
  exact n71_c_norm_lt_of_serB (mem_mulI (mem_expB8 (mem_mulI hu) he)) hL

/-! ### Points, rectangles, linear forms -/

/-- The point `(a + bi)/d`. -/
def n71_c_ptB (a b d : ℤ) : CBall := add (ofRat a d) (mulI (ofRat b d))

lemma n71_c_mem_ptB (a b : ℤ) {d : ℤ} (hd : 0 < d) :
    Mem ((a : ℂ) / d + I * ((b : ℂ) / d)) (n71_c_ptB a b d) :=
  mem_add (mem_ofRat a hd) (mem_mulI (mem_ofRat b hd))

/-- The ball `⟨cx, cy, r⟩` contains the rectangle `|Re u − cx/S| ≤ dx/S`, `|Im u − cy/S| ≤ dy/S`
when `dx² + dy² ≤ r²`. -/
lemma n71_c_mem_box {u : ℂ} {cx cy dx dy r : ℤ} (hx : |u.re - cx / S| ≤ dx / S)
    (hy : |u.im - cy / S| ≤ dy / S) (hr : dx ^ 2 + dy ^ 2 ≤ r ^ 2) (hr0 : 0 ≤ r) :
    Mem u ⟨cx, cy, r⟩ := by
  unfold Mem
  have hS := S_pos
  have hr' : ((dx ^ 2 + dy ^ 2 : ℤ) : ℝ) ≤ ((r ^ 2 : ℤ) : ℝ) := by exact_mod_cast hr
  push_cast at hr'
  have hr0' : (0 : ℝ) ≤ r := by exact_mod_cast hr0
  have h1 : (u.re - cx / S) ^ 2 ≤ ((dx : ℝ) / S) ^ 2 := by
    rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) hx 2
  have h2 : (u.im - cy / S) ^ 2 ≤ ((dy : ℝ) / S) ^ 2 := by
    rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) hy 2
  have hn : ‖u - (⟨cx, cy, r⟩ : CBall).c‖ ^ 2 ≤ ((r : ℝ) / S) ^ 2 := by
    rw [Complex.sq_norm, Complex.normSq_apply]
    simp only [c, sub_re, sub_im]
    have : ((dx : ℝ) / S) ^ 2 + ((dy : ℝ) / S) ^ 2 ≤ ((r : ℝ) / S) ^ 2 := by
      rw [div_pow, div_pow, div_pow, ← add_div]
      exact div_le_div_of_nonneg_right hr' (by positivity)
    nlinarith
  exact (pow_le_pow_iff_left₀ (norm_nonneg _) (by positivity) (by norm_num)).1 hn

/-- A lower bound of `α·Re w + β·Im w` on a ball. -/
lemma n71_c_lin_ge {w : ℂ} {y : CBall} (hw : Mem w y) (α β : ℤ) :
    ((α * y.re + β * y.im - (nab α + nab β) * y.rad : ℤ) : ℝ) / S ≤ α * w.re + β * w.im := by
  unfold Mem at hw
  have hS := S_pos
  have h1 : |w.re - y.re / S| ≤ y.rad / S := by
    have := (abs_re_le_norm (w - y.c)).trans hw; simpa [c] using this
  have h2 : |w.im - y.im / S| ≤ y.rad / S := by
    have := (abs_im_le_norm (w - y.c)).trans hw; simpa [c] using this
  have k1 : |(α : ℝ) * (w.re - y.re / S)| ≤ |(α : ℝ)| * (y.rad / S) := by
    rw [abs_mul]; exact mul_le_mul_of_nonneg_left h1 (abs_nonneg _)
  have k2 : |(β : ℝ) * (w.im - y.im / S)| ≤ |(β : ℝ)| * (y.rad / S) := by
    rw [abs_mul]; exact mul_le_mul_of_nonneg_left h2 (abs_nonneg _)
  have e : ((α * y.re + β * y.im - (nab α + nab β) * y.rad : ℤ) : ℝ) / S =
      α * (y.re / S) + β * (y.im / S) - (|(α : ℝ)| * (y.rad / S) + |(β : ℝ)| * (y.rad / S)) := by
    push_cast [nab_cast]; ring
  rw [e]
  have := neg_abs_le ((α : ℝ) * (w.re - y.re / S))
  have := neg_abs_le ((β : ℝ) * (w.im - y.im / S))
  nlinarith

/-- `a ≤ arg x` from `sin a·Re x ≤ cos a·Im x` (for `Re x > 0`, `|a| < π/2`). -/
lemma n71_c_le_arg {x : ℂ} (hx : 0 < x.re) {a : ℝ} (_ha : -(Real.pi / 2) < a)
    (ha' : a < Real.pi / 2) (h : Real.sin a * x.re ≤ Real.cos a * x.im) : a ≤ arg x := by
  have hx0 : x ≠ 0 := fun h ↦ by rw [h] at hx; simp at hx
  have hn : 0 < ‖x‖ := norm_pos_iff.2 hx0
  have hθ := abs_lt.1 (abs_arg_lt_pi_div_two_iff.2 (Or.inl hx))
  have hre : x.re = ‖x‖ * Real.cos (arg x) := by rw [cos_arg hx0]; field_simp
  have him : x.im = ‖x‖ * Real.sin (arg x) := by rw [sin_arg]; field_simp
  by_contra hlt
  push Not at hlt
  have hs : Real.sin (arg x - a) < 0 :=
    Real.sin_neg_of_neg_of_neg_pi_lt (by linarith) (by linarith)
  rw [Real.sin_sub] at hs
  rw [hre, him] at h
  nlinarith

/-- `arg x ≤ a` from `cos a·Im x ≤ sin a·Re x` (for `Re x > 0`, `|a| < π/2`). -/
lemma n71_c_arg_le {x : ℂ} (hx : 0 < x.re) {a : ℝ} (ha : -(Real.pi / 2) < a)
    (_ha' : a < Real.pi / 2) (h : Real.cos a * x.im ≤ Real.sin a * x.re) : arg x ≤ a := by
  have hx0 : x ≠ 0 := fun h ↦ by rw [h] at hx; simp at hx
  have hn : 0 < ‖x‖ := norm_pos_iff.2 hx0
  have hθ := abs_lt.1 (abs_arg_lt_pi_div_two_iff.2 (Or.inl hx))
  have hre : x.re = ‖x‖ * Real.cos (arg x) := by rw [cos_arg hx0]; field_simp
  have him : x.im = ‖x‖ * Real.sin (arg x) := by rw [sin_arg]; field_simp
  by_contra hlt
  push Not at hlt
  have hs : 0 < Real.sin (arg x - a) := Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)
  rw [Real.sin_sub] at hs
  rw [hre, him] at h
  nlinarith

/-- Real and imaginary parts from a ball. -/
lemma n71_c_re_im_bounds {w : ℂ} {y : CBall} (hw : Mem w y) :
    ((y.re - y.rad : ℤ) : ℝ) / S ≤ w.re ∧ w.re ≤ ((y.re + y.rad : ℤ) : ℝ) / S ∧
      ((y.im - y.rad : ℤ) : ℝ) / S ≤ w.im ∧ w.im ≤ ((y.im + y.rad : ℤ) : ℝ) / S := by
  unfold Mem at hw
  have hS := S_pos
  have h1 := abs_le.1 ((abs_re_le_norm (w - y.c)).trans hw)
  have h2 := abs_le.1 ((abs_im_le_norm (w - y.c)).trans hw)
  simp only [sub_re, sub_im, c] at h1 h2
  push_cast
  refine ⟨?_, ?_, ?_, ?_⟩ <;> first | (rw [sub_div]; linarith) | (rw [add_div]; linarith)

end MockTheta.N71
