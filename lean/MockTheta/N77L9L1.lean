module

public import MockTheta.N74FL1
import Mathlib.Tactic

/-!
# v118 Theorem 122: the condition (L1) on the contour for `0 < arg x ≤ arctan(4/5)`

Notation of `MockTheta.N74FL1`: `x = |x|(a + ib)`, `ζ = b + ia = |t|/t`, the height
`φ(r) = Re((V(w* + r) − V(w*))ζ)` on the line `w* + r` (`n74_f_phiL`) and
`φ_R(u) = Re((V₊(w* + 2 + u(a + ib)) − V(w*))ζ)` on the ray (`n74_f_phiR`).
The text (and `MockTheta.N74FL1`) uses `b ≤ a/2`; here `b ≤ 4a/5`, `a ≥ 0.78`
(`tan(arg x) ≤ 4/5`, the ray `α = 0.9` of v116 has `tan(arg x) = cot 0.9 = 0.7936`).
For `b/a` near `4/5` the height on the line is no longer decreasing up to `r = 2`, but it stays
below `−r²/160`:

* `n77_l9_phiL_left`: `φ(r) ≤ −(9/40)·min(r², |r|)` for `r ≤ 0`;
* `n77_l9_L1_line`: `φ(r) ≤ −min(r², |r|)/160` for `r ≤ 2` (on `[0, 1]`: `φ′ ≤ −r/5`; on
  `[1, 2]`: `φ′ ≤ 3/40`);
* `n77_l9_L1_ray`: `φ_R(u) ≤ −(2 + u)/160` for `u ≥ 0`.
-/

@[expose] public section

open Complex Set Filter Topology QSeries.Analytic
open scoped Real

noncomputable section

namespace MockTheta.N77

open MockTheta.V189 MockTheta.N74

/-- `sinh(1/2) ≤ 0.5211`. -/
lemma n77_l9_sinh_half_le : Real.sinh (1 / 2) ≤ 0.5211 := by
  set E := Real.exp (1 / 2) with hEdef
  have hE : E ^ 2 = Real.exp 1 := by
    rw [hEdef, ← Real.exp_nat_mul]; norm_num
  have hE0 : 0 < E := Real.exp_pos _
  have he := Real.exp_one_lt_d9
  have hE1 : 1 ≤ E := Real.one_le_exp (by norm_num)
  have hEle : E ≤ 1.648722 := by nlinarith
  rw [Real.sinh_eq, Real.exp_neg, ← hEdef]
  have hinv : 1 / 1.648722 ≤ E⁻¹ := by
    rw [one_div]; exact inv_anti₀ hE0 hEle
  have : (0.60653 : ℝ) ≤ 1 / 1.648722 := by norm_num
  linarith

/-- On `r ≤ 0`: `φ′(r) ≥ (9/20)·min(|r|, 1)` for `a ≥ 0.78`. -/
lemma n77_l9_dphiL_left {a b r : ℝ} (ha : 0.78 ≤ a) (hb : 0 ≤ b) (hr : r ≤ 0) :
    9 / 10 * (min (-r) 1 / 2) ≤
      b * (n74_f_V1 (n74_f_ws + r)).re - a * (n74_f_V1 (n74_f_ws + r)).im := by
  have h1 := n74_f_re_V1_nonneg r
  have h2 := n74_f_im_V1_le hr
  set u := -Real.sinh (r / 2) with hu
  have hu0 : -r / 2 ≤ u := by
    have := Real.self_le_sinh_iff.2 (show 0 ≤ -(r / 2) by linarith)
    rw [Real.sinh_neg] at this; rw [hu]; linarith
  have hz := n74_f_z_norm_sq r
  have hz1 := n74_f_one_le_z_norm r
  set Z := ‖n74_f_z r‖
  set m := min (-r) 1 / 2
  have hm1 : m ≤ u := by have := min_le_left (-r) 1; simp only [m]; linarith
  have hm2 : m ≤ 1 / 2 := by have := min_le_right (-r) 1; simp only [m]; linarith
  have hm0 : 0 ≤ m := by
    have := le_min (by linarith : (0 : ℝ) ≤ -r) zero_le_one
    simp only [m]; linarith
  have hsq : Real.sinh (r / 2) ^ 2 = u ^ 2 := by rw [hu]; ring
  rw [hsq] at hz
  have key : 9 / 10 * m * Z ≤ a * √3 * u := by
    have hs := n74_f_sqrt3
    have hmz : (m * Z) ^ 2 ≤ 2 * u ^ 2 := by
      rw [mul_pow, hz]
      rcases le_or_gt u (1 / 2) with h | h
      · have : m ^ 2 ≤ u ^ 2 := pow_le_pow_left₀ hm0 hm1 2
        have hu2 : u ^ 2 ≤ 1 / 4 := by nlinarith
        have := mul_le_mul_of_nonneg_right this (by positivity : (0 : ℝ) ≤ 1 + 4 * u ^ 2)
        nlinarith
      · have : m ^ 2 ≤ 1 / 4 := by nlinarith
        nlinarith
    have hpos : 0 ≤ a * √3 * u := by
      have : 0 ≤ u := by linarith
      positivity
    have hmz' : (9 / 10 * m * Z) ^ 2 ≤ 81 / 100 * (2 * u ^ 2) := by
      have e : (9 / 10 * m * Z) ^ 2 = 81 / 100 * (m * Z) ^ 2 := by ring
      rw [e]; linarith
    have : 81 / 100 * (2 * u ^ 2) ≤ (a * √3 * u) ^ 2 := by
      have ha2 : (0.78 : ℝ) ^ 2 ≤ a ^ 2 := pow_le_pow_left₀ (by norm_num) ha 2
      have := mul_le_mul_of_nonneg_right ha2 (sq_nonneg u)
      rw [mul_pow, mul_pow, Real.sq_sqrt (by norm_num)]; nlinarith [sq_nonneg u]
    have hZ0 : 0 ≤ 9 / 10 * m * Z := by positivity
    exact (pow_le_pow_iff_left₀ hZ0 hpos two_ne_zero).1 (hmz'.trans this)
  have hZ0 : 0 < Z := by linarith
  have e : √3 * Real.sinh (r / 2) / Z = -(√3 * u) / Z := by rw [hu]; ring
  rw [e] at h2
  have : 9 / 10 * m ≤ a * (√3 * u / Z) := by
    rw [show a * (√3 * u / Z) = a * √3 * u / Z by ring, le_div_iff₀ hZ0]; linarith
  have hb' : 0 ≤ b * (n74_f_V1 (n74_f_ws + r)).re := mul_nonneg hb h1
  have : a * (n74_f_V1 (n74_f_ws + r)).im ≤ -(a * (√3 * u / Z)) := by
    have := mul_le_mul_of_nonneg_left h2 (by linarith : (0 : ℝ) ≤ a)
    rw [neg_div] at this; linarith
  linarith

/-- **The height on the left half-line**: `φ(r) ≤ −(9/40)·min(r², |r|)` for `r ≤ 0`. -/
theorem n77_l9_phiL_left {a b r : ℝ} (ha : 0.78 ≤ a) (hb : 0 ≤ b) (hr : r ≤ 0) :
    n74_f_phiL a b r ≤ -(9 / 40 * min (r ^ 2) |r|) := by
  have hd := n74_f_hasDerivAt_phiL a b
  have hleft : ∀ q, -1 ≤ q → q ≤ 0 → n74_f_phiL a b q ≤ -(9 / 40 * q ^ 2) := fun q hq1 hq0 ↦ by
    have := n74_f_sub_le_of_deriv (p := q) (q := 0) hq0 (φ := fun s ↦ -(9 / 40 * s ^ 2))
      (φ' := fun s ↦ -(9 / 20 * s))
      (fun s _ ↦ by convert ((hasDerivAt_pow 2 s).const_mul (9 / 40)).neg using 1; push_cast; ring)
      (fun s _ ↦ hd s) (fun s hs ↦ by
        have := n77_l9_dphiL_left ha hb hs.2.le (r := s)
        rw [min_eq_left (by linarith [hs.1])] at this
        linarith)
    rw [n74_f_phiL_zero] at this
    linarith
  rcases le_or_gt (-1) r with h1 | h1
  · have := hleft r h1 hr
    have hm := min_le_left (r ^ 2) |r|
    nlinarith
  · have h2 := hleft (-1) le_rfl (by norm_num)
    have := n74_f_sub_le_of_deriv (p := r) (q := -1) h1.le (φ := fun s ↦ 9 / 20 * s)
      (φ' := fun _ ↦ 9 / 20)
      (fun s _ ↦ by simpa using (hasDerivAt_id' s).const_mul (9 / 20 : ℝ))
      (fun s _ ↦ hd s) (fun s hs ↦ by
        have := n77_l9_dphiL_left ha hb (by linarith [hs.2]) (r := s)
        rw [min_eq_right (by linarith [hs.2])] at this
        linarith)
    have habs : |r| = -r := abs_of_neg (by linarith)
    have : min (r ^ 2) |r| = -r := by
      rw [habs]; exact min_eq_right (by nlinarith)
    rw [this]
    norm_num at h2
    linarith

/-- The common bound `φ′(r) ≤ −a·u(√3 − (8/5)u)/Z`, `u = sinh(r/2)`, `Z = |z(r)|`, for `r ≥ 0`. -/
lemma n77_l9_dphiL_right_aux {a b r : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hba : b ≤ 4 * a / 5)
    (hr0 : 0 ≤ r) :
    b * (n74_f_V1 (n74_f_ws + r)).re - a * (n74_f_V1 (n74_f_ws + r)).im ≤
      -(a * Real.sinh (r / 2) * (√3 - 8 / 5 * Real.sinh (r / 2))) / ‖n74_f_z r‖ := by
  have h1 := n74_f_re_V1_nonneg r
  have h1' := n74_f_re_V1_le r
  have h2 := n74_f_im_V1_ge hr0
  set u := Real.sinh (r / 2)
  have hz1 := n74_f_one_le_z_norm r
  set Z := ‖n74_f_z r‖
  have hZ0 : 0 < Z := by linarith
  have hre : b * (n74_f_V1 (n74_f_ws + r)).re ≤ 8 * a * u ^ 2 / (5 * Z) := by
    calc b * (n74_f_V1 (n74_f_ws + r)).re ≤ 4 * a / 5 * (n74_f_V1 (n74_f_ws + r)).re :=
          mul_le_mul_of_nonneg_right hba h1
      _ ≤ 4 * a / 5 * (2 * u ^ 2 / Z) := mul_le_mul_of_nonneg_left h1' (by positivity)
      _ = 8 * a * u ^ 2 / (5 * Z) := by field_simp; ring
  have him : a * (√3 * u / Z) ≤ a * (n74_f_V1 (n74_f_ws + r)).im :=
    mul_le_mul_of_nonneg_left h2 ha
  have e : 8 * a * u ^ 2 / (5 * Z) - a * (√3 * u / Z) = -(a * u * (√3 - 8 / 5 * u)) / Z := by
    field_simp; ring
  linarith

/-- On `0 ≤ r ≤ 1`: `φ′(r) ≤ −r/5`. -/
lemma n77_l9_dphiL_A {a b r : ℝ} (ha : 0.78 ≤ a) (hb : 0 ≤ b) (hba : b ≤ 4 * a / 5)
    (hr0 : 0 ≤ r) (hr1 : r ≤ 1) :
    b * (n74_f_V1 (n74_f_ws + r)).re - a * (n74_f_V1 (n74_f_ws + r)).im ≤ -(r / 5) := by
  have h := n77_l9_dphiL_right_aux (by linarith) hb hba hr0
  set u := Real.sinh (r / 2) with hu
  have hu0 : r / 2 ≤ u := Real.self_le_sinh_iff.2 (by linarith)
  have hu1 : u ≤ 0.5211 :=
    (Real.sinh_le_sinh.2 (by linarith)).trans n77_l9_sinh_half_le
  have hz := n74_f_z_norm_sq r
  have hz1 := n74_f_one_le_z_norm r
  set Z := ‖n74_f_z r‖
  have hZ0 : 0 < Z := by linarith
  have hZ : Z ≤ 1.4445 := by
    refine (pow_le_pow_iff_left₀ hZ0.le (by norm_num) two_ne_zero).1 ?_
    rw [hz]; nlinarith
  have hs := n74_f_sqrt3
  have key : r * Z / 5 ≤ a * u * (√3 - 8 / 5 * u) := by
    have e1 : r * Z / 5 ≤ 2 * u * 1.4445 / 5 := by
      have := mul_le_mul (by linarith : r ≤ 2 * u) hZ hZ0.le (by linarith)
      linarith
    have h3 : 0.8982 ≤ √3 - 8 / 5 * u := by linarith [hs.1]
    have e2 : 0.7 ≤ a * (√3 - 8 / 5 * u) := by nlinarith
    nlinarith
  have : -(a * u * (√3 - 8 / 5 * u)) / Z ≤ -(r / 5) := by
    rw [div_le_iff₀ hZ0]; linarith
  linarith

/-- On `0 ≤ r ≤ 2`: `φ′(r) ≤ 3/40`. -/
lemma n77_l9_dphiL_B {a b r : ℝ} (ha : 0 ≤ a) (ha1 : a ≤ 1) (hb : 0 ≤ b)
    (hba : b ≤ 4 * a / 5) (hr0 : 0 ≤ r) (hr2 : r ≤ 2) :
    b * (n74_f_V1 (n74_f_ws + r)).re - a * (n74_f_V1 (n74_f_ws + r)).im ≤ 3 / 40 := by
  have h := n77_l9_dphiL_right_aux ha hb hba hr0
  set u := Real.sinh (r / 2) with hu
  have hu0 : 0 ≤ u := Real.sinh_nonneg_iff.2 (by linarith)
  have hu1 : u ≤ 1.1753 := (Real.sinh_le_sinh.2 (by linarith)).trans n74_f_sinh_one_le
  have hz := n74_f_z_norm_sq r
  have hz1 := n74_f_one_le_z_norm r
  set Z := ‖n74_f_z r‖
  have hZ0 : 0 < Z := by linarith
  have huZ : 2 * u ≤ Z := by
    refine (pow_le_pow_iff_left₀ (by linarith) hZ0.le two_ne_zero).1 ?_
    rw [hz]; nlinarith
  have hs := n74_f_sqrt3
  have key : -(a * u * (√3 - 8 / 5 * u)) ≤ 3 / 40 * Z := by
    rcases le_or_gt (8 / 5 * u) √3 with h3 | h3
    · have : 0 ≤ a * u * (√3 - 8 / 5 * u) := by
        have := mul_nonneg ha hu0
        exact mul_nonneg this (by linarith)
      linarith
    · have h4 : 8 / 5 * u - √3 ≤ 0.1485 := by linarith [hs.1]
      have h5 : a * u * (8 / 5 * u - √3) ≤ u * 0.1485 := by
        have := mul_le_mul ha1 h4 (by linarith) zero_le_one
        have h6 : a * (8 / 5 * u - √3) ≤ 0.1485 := by nlinarith
        nlinarith
      nlinarith
  have : -(a * u * (√3 - 8 / 5 * u)) / Z ≤ 3 / 40 := by
    rw [div_le_iff₀ hZ0]; linarith
  linarith

/-- **(L1) on the line**: `φ(r) ≤ −min(r², |r|)/160` for `r ≤ 2`, if `0.78 ≤ a ≤ 1`,
`0 ≤ b ≤ 4a/5`. -/
theorem n77_l9_L1_line {a b r : ℝ} (ha : 0.78 ≤ a) (ha1 : a ≤ 1) (hb : 0 ≤ b)
    (hba : b ≤ 4 * a / 5) (hr : r ≤ 2) :
    n74_f_phiL a b r ≤ -(min (r ^ 2) |r| / 160) := by
  have hd := n74_f_hasDerivAt_phiL a b
  have hm := min_le_left (r ^ 2) |r|
  have hm' := min_le_right (r ^ 2) |r|
  have hm0 : 0 ≤ min (r ^ 2) |r| := le_min (sq_nonneg r) (abs_nonneg r)
  rcases le_or_gt 0 r with h0 | h0
  · have hA : ∀ q, 0 ≤ q → q ≤ 1 → n74_f_phiL a b q ≤ -(q ^ 2 / 10) := fun q hq0 hq1 ↦ by
      have := n74_f_sub_le_of_deriv (p := 0) (q := q) hq0 (fun s _ ↦ hd s)
        (ψ := fun s ↦ -(s ^ 2 / 10)) (ψ' := fun s ↦ -(s / 5))
        (fun s _ ↦ by convert ((hasDerivAt_pow 2 s).div_const 10).neg using 1; push_cast; ring)
        (fun s hs ↦ n77_l9_dphiL_A ha hb hba hs.1.le (by linarith [hs.2]))
      rw [n74_f_phiL_zero] at this
      linarith
    rcases le_or_gt r 1 with h1 | h1
    · have := hA r h0 h1
      nlinarith
    · have h2 := hA 1 zero_le_one le_rfl
      have := n74_f_sub_le_of_deriv (p := 1) (q := r) h1.le (fun s _ ↦ hd s)
        (ψ := fun s ↦ 3 / 40 * s) (ψ' := fun _ ↦ 3 / 40)
        (fun s _ ↦ by simpa using (hasDerivAt_id' s).const_mul (3 / 40 : ℝ))
        (fun s hs ↦ n77_l9_dphiL_B (by linarith) ha1 hb hba (by linarith [hs.1])
          (by linarith [hs.2]))
      norm_num at h2
      have : min (r ^ 2) |r| ≤ r ^ 2 := hm
      nlinarith
  · have := n77_l9_phiL_left ha hb h0.le
    nlinarith

/-- **(L1) on the ray**: `φ_R(u) ≤ −(2 + u)/160` for `u ≥ 0`. -/
theorem n77_l9_L1_ray {a b u : ℝ} (ha : 0.78 ≤ a) (hb : 0 ≤ b) (hba : b ≤ 4 * a / 5)
    (hab : a ^ 2 + b ^ 2 = 1) (hu : 0 ≤ u) :
    n74_f_phiR a b u ≤ -((2 + u) / 160) := by
  have ha1 : a ≤ 1 := by nlinarith
  have h0 : n74_f_phiR a b 0 = n74_f_phiL a b 2 := by
    rw [n74_f_phiR, n74_f_phiL, ofReal_zero, zero_mul, add_zero, ← n74_f_V_eq_Vp]
    · push_cast; ring_nf
    · have := n74_f_strip_line (2 : ℝ) (ofReal_im 2); push_cast at this; exact this
  have hL := n77_l9_L1_line ha ha1 hb hba (r := 2) le_rfl
  norm_num at hL
  have := n74_f_sub_le_of_deriv (p := 0) (q := u) hu
    (fun s hs ↦ n74_f_hasDerivAt_phiR (b := b) (by linarith) hs.1)
    (ψ := fun s ↦ -(4 / 5) * s) (ψ' := fun _ ↦ -(4 / 5))
    (fun s _ ↦ by simpa using (hasDerivAt_id s).const_mul (-(4 / 5 : ℝ)))
    (fun s hs ↦ n74_f_dphiR (by linarith) hb hab hs.1.le)
  rw [h0] at this
  linarith

end MockTheta.N77
