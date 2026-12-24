module

public import MockTheta.N76BT247f
public import MockTheta.N9P314
import Mathlib.Tactic

/-!
# v236 Theorem 247: the universal antiquantum theorem for the z-family

`m` odd, `gcd(h, m) = 1`, `ζ = e(h/m)`, `z = e^{2πia}`, `α = m·a − N ∈ (−½, ½]`:

(a) for `0 < |α| < ½`: `F(z; ζe^{−t}) = 𝔏(t) + F_{[m]}(z; ζ)/(1 − 2z^m) + O(t^{1/2}e^{Φ/T} + t)`
with the saddle term `𝔏(t)` of Theorem 241 (a) of v231 (`n76_thm247_a`); for `α = ½`:
`F(z; ζe^{−t}) = ⅓F_{[m]}(z; ζ) + O(t)` (`n76_thm247_half`); and
`F_{[m]}(z; ζ)/(1 − 2z^m) = −(1/(2z))f₁(z; ζ)` (Lemma P314 (a));

(b) for `a₀ < |α| ≤ ½`: `F(z; ζe^{−t}) = F_{[m]}(z; ζ)/(1 − 2z^m) + O(t)` and
`B(z; ζe^{−t}) = F(z; ζe^{−t}) + (1/(2z))f₁(z; ζe^{−t}) = O(t)` (`n76_thm247_b`).

The proof follows the text: the decomposition `n76_dec` (all boundary pieces but the three
vertical ones on `Re x = ½` are `O(t)`), the horizontal integral (`n76_H`, `n76_H_half`), the
block `j = 0` (`n76_F0`) and the three vertical pieces (`n76_vert_pos`, `n76_vert_neg`).
-/

@[expose] public section

open Complex Finset Set Filter Topology MeasureTheory intervalIntegral
open scoped Real Interval QTheory

noncomputable section

namespace MockTheta.N76

open MockTheta.V231 MockTheta.V189 MockTheta.Z8 MockTheta.Z2 MockTheta.Z10 MockTheta.N9
  QSeries.Analytic

/-- `F_{[m]}` of `MockTheta/N9P314.lean` is `n76_Fm`. -/
lemma n76_Fm_eq (m : ℕ) (z ζ : ℂ) : n9_Fm m z ζ = n76_Fm m ζ z := by
  rw [n9_Fm, n76_Fm]
  refine sum_congr rfl fun n _ ↦ ?_
  have h1 : qPochhammer (-ζ) ζ n = pochN ζ n := by
    unfold qPochhammer pochN
    refine prod_congr rfl fun k _ ↦ ?_
    rw [pow_succ]; ring
  rw [h1]

/-- `e^{log 2 + 2πiα} = 2z^m` for `z^m = e^{2πiα}`. -/
lemma n76_exp_lam {m : ℕ} {z : ℂ} {α : ℝ} (hzm : z ^ m = cexp (2 * π * I * α)) :
    cexp (((Real.log 2 : ℝ) : ℂ) + 2 * π * I * α) = 2 * z ^ m := by
  rw [Complex.exp_add, ← Complex.ofReal_exp, Real.exp_log (by norm_num), hzm]; push_cast; ring

/-- `F_{[m]} + F_{[m]}e^λ/(1 − e^λ) = F_{[m]}/(1 − 2z^m)`. -/
lemma n76_lin_sum {m : ℕ} {z : ℂ} (hz : ‖z‖ = 1) {α : ℝ} (hzm : z ^ m = cexp (2 * π * I * α))
    (Fm : ℂ) :
    Fm / (1 - 2 * z ^ m) = Fm + Fm * (cexp (((Real.log 2 : ℝ) : ℂ) + 2 * π * I * α) /
      (1 - cexp (((Real.log 2 : ℝ) : ℂ) + 2 * π * I * α))) := by
  rw [n76_exp_lam hzm]
  have h : (1 : ℂ) - 2 * z ^ m ≠ 0 := by
    intro h
    have h2 : ‖2 * z ^ m‖ = 2 := by rw [norm_mul, norm_pow, hz]; norm_num
    rw [← sub_eq_zero.1 h] at h2; simp at h2
  field_simp
  ring

/-- `y* ≠ 0` for `α ≠ 0`. -/
lemma n76_y0_ne {α : ℝ} (hα : |α| < 1 / 2) (hα0 : α ≠ 0) {w : ℂ}
    (hw : w ^ 2 + w = cexp (-(2 * π * I * α))) (hw1 : ‖w‖ < 1) : (z10_Xs w).im ≠ 0 := by
  intro h
  have hU := z10_U1_Xs hα hw hw1
  set s := (z10_Xs w).re
  have hX : z10_Xs w = (s : ℂ) := by apply Complex.ext <;> simp [s, h]
  rw [hX, z8_U1] at hU
  have hre : (1 : ℂ) + cexp (-(s : ℂ)) = ((1 + Real.exp (-s) : ℝ) : ℂ) := by
    push_cast; rfl
  have him : (-(s : ℂ) + Complex.log (1 + cexp (-(s : ℂ)))).im = 0 := by
    rw [hre, Complex.add_im, Complex.neg_im, Complex.ofReal_im, Complex.log_im,
      Complex.arg_ofReal_of_nonneg (by positivity)]
    simp
  rw [hU] at him
  simp only [neg_im, mul_im, mul_re, re_ofNat, ofReal_re, im_ofNat, ofReal_im, mul_zero,
    sub_zero, I_re, I_im, mul_one, zero_mul, add_zero, zero_add, neg_eq_zero] at him
  rcases mul_eq_zero.1 him with h1 | h1
  · rcases mul_eq_zero.1 h1 with h2 | h2
    · norm_num at h2
    · exact Real.pi_ne_zero h2
  · exact hα0 h1

set_option maxHeartbeats 1000000 in
-- one context for all pieces
/-- **Theorem 247 (a)** for `0 < |α| < ½`, with `ζ` a primitive `m`-th root of unity and
`z^m = e^{2πiα}`. -/
theorem n76_thm247a_aux {m : ℕ} (hodd : Odd m) {ζ : ℂ} (hζ : IsPrimitiveRoot ζ m) {α : ℝ}
    (hα : |α| < 1 / 2) (hα0 : α ≠ 0) {w : ℂ} (hw : w ^ 2 + w = cexp (-(2 * π * I * α)))
    (hw1 : ‖w‖ < 1) {z : ℂ} (hz : ‖z‖ = 1) (hzm : z ^ m = cexp (2 * π * I * α)) :
    ∃ C t₀ : ℝ, 0 < t₀ ∧ ∀ t : ℝ, 0 < t → t ≤ t₀ →
      ‖Fz z (ζ * cexp (-(t : ℂ))) -
        (2 * π / ((m : ℂ) ^ 2 * t * ((1 + 2 * w) / (1 + w)))) ^ (1 / 2 : ℂ) *
          cexp (z10_V α (z10_Xs w) / ((m : ℂ) ^ 2 * t)) *
          (zf_g m ζ (cexp (-z10_Xs w / m)) * zf_Wc m ζ z (cexp (-z10_Xs w / m)) 0) -
        n76_Fm m ζ z / (1 - 2 * z ^ m)‖ ≤
        C * (√t * Real.exp ((z10_V α (z10_Xs w)).re / ((m : ℝ) ^ 2 * t)) + t) := by
  have hm := hodd.pos
  have hm2 : (0 : ℝ) < (m : ℝ) ^ 2 := by positivity
  obtain ⟨Cdec, tdec, htdec, hdec⟩ := n76_dec hodd hζ
  obtain ⟨CH, tH, htH, hH⟩ := n76_H hodd hζ hα hw hw1 hz
  obtain ⟨C0, t0, ht0, hF0⟩ := n76_F0 hodd hζ
  obtain ⟨hs0, -, hy3, hcos, hαy, -⟩ := z10_Xs_facts hα hw hw1
  set Xs := z10_Xs w with hXsd
  set s₀ := Xs.re
  set y₀ := Xs.im with hy₀d
  have hXs : Xs = (s₀ : ℂ) + (y₀ : ℂ) * I := (Complex.re_add_im Xs).symm
  have hy₀π : |y₀| < π := by linarith [Real.pi_pos]
  have hy₀3 : |y₀| ≤ 3 := by linarith [Real.pi_lt_d2]
  have hy₀0 : y₀ ≠ 0 := n76_y0_ne hα hα0 hw hw1
  have hαy0 : 0 < α * y₀ := lt_of_le_of_ne hαy (Ne.symm (mul_ne_zero hα0 hy₀0))
  set Φ := (z10_V α Xs).re with hΦ
  set c₀ := 2 / 5 * s₀ ^ 2 with hc₀
  have hc₀0 : 0 < c₀ := by positivity
  have hc : (z8_U1 ((s₀ : ℂ) + y₀ * I)).re = 0 := by
    rw [← hXs, hXsd, z10_U1_Xs hα hw hw1]; simp
  have hVi : 3 * y₀ ^ 2 / 4 - 2 * π * α * y₀ ≤ Φ - c₀ := by
    have h := z10_concave hy₀π hcos.le hs0.le hc (s := 0) le_rfl
    rw [← hXs] at h
    have e : ((0 : ℝ) : ℂ) + y₀ * I = (y₀ : ℂ) * I := by simp
    rw [e, z10_re_U_I hy₀π] at h
    rw [hΦ, z10_V_re, hc₀]
    nlinarith
  -- the vertical pieces
  have hvert : ∃ Cv tv : ℝ, 0 < tv ∧ ∀ t : ℝ, 0 < t → t ≤ tv →
      ‖I * (∫ y in (0 : ℝ)..(y₀ / ((m : ℝ) ^ 2 * t)),
            z10_F m ζ t z α (((1 / 2 : ℝ) : ℂ) + y * I)) -
          I * (∫ y in (-(1 / (10 * ((m : ℝ) ^ 2 * t))))..0,
            z10_F m ζ t z α (((1 / 2 : ℝ) : ℂ) + y * I) * sumKer (((1 / 2 : ℝ) : ℂ) + y * I)) -
          I * (∫ y in (0 : ℝ)..(1 / (10 * ((m : ℝ) ^ 2 * t))),
            z10_F m ζ t z α (((1 / 2 : ℝ) : ℂ) + y * I) *
              (sumKer (((1 / 2 : ℝ) : ℂ) + y * I) + 1)) -
          n76_Fm m ζ z * (cexp (((Real.log 2 : ℝ) : ℂ) + 2 * π * I * α) /
            (1 - cexp (((Real.log 2 : ℝ) : ℂ) + 2 * π * I * α)))‖ ≤
        Cv * ((m : ℝ) ^ 2 * t) * (1 + Real.exp (Φ / ((m : ℝ) ^ 2 * t))) := by
    rcases lt_or_gt_of_ne hα0 with hneg | hpos
    · have hy : y₀ < 0 := by
        by_contra hc; replace hc := not_lt.1 hc; nlinarith
      exact n76_vert_neg hodd hζ z hz hneg (by linarith [neg_abs_le α]) hy
        (by linarith [neg_abs_le y₀]) hc₀0 hVi
    · have hy : 0 < y₀ := by
        by_contra hc; replace hc := not_lt.1 hc; nlinarith
      exact n76_vert_pos hodd hζ z hz hpos (by linarith [le_abs_self α]) hy
        (by linarith [le_abs_self y₀]) hc₀0 hVi
  obtain ⟨Cv, tv, htv, hv⟩ := hvert
  refine ⟨|Cdec| * (m : ℝ) ^ 2 + |CH| + |C0| + 2 * |Cv| * (m : ℝ) ^ 2,
    min (min tdec tH) (min t0 (min tv 1)),
    lt_min (lt_min htdec htH) (lt_min ht0 (lt_min htv one_pos)), fun t ht htt ↦ ?_⟩
  have h1 : t ≤ tdec := htt.trans ((min_le_left _ _).trans (min_le_left _ _))
  have h2 : t ≤ tH := htt.trans ((min_le_left _ _).trans (min_le_right _ _))
  have h3 : t ≤ t0 := htt.trans ((min_le_right _ _).trans (min_le_left _ _))
  have h4 : t ≤ tv := htt.trans ((min_le_right _ _).trans ((min_le_right _ _).trans
    (min_le_left _ _)))
  have h5 : t ≤ 1 := htt.trans ((min_le_right _ _).trans ((min_le_right _ _).trans
    (min_le_right _ _)))
  have hd := hdec t ht h1 z hz α hα.le hzm y₀ hy₀3
  have hh := hH t ht h2
  have hf := hF0 t ht h3 z hz α
  have hvt := hv t ht h4
  rw [n76_lin_sum hz hzm]
  set T := (m : ℝ) ^ 2 * t with hTd
  set E := Real.exp (Φ / T) with hEd
  have hE : 0 < E := Real.exp_pos _
  have hst : t ≤ √t := by
    have := Real.sq_sqrt ht.le
    have h0 := Real.sqrt_nonneg t
    have h1' : √t ≤ 1 := Real.sqrt_le_one.mpr h5
    nlinarith
  set Fv := Fz z (ζ * cexp (-(t : ℂ)))
  set Hh := ∫ x : ℝ in (1 / 2)..(⌈7 / T⌉₊ + 1 / 2), z10_F m ζ t z α (x + ((y₀ / T : ℝ) : ℂ) * I)
  set Vv := ∫ y in (0 : ℝ)..(y₀ / T), z10_F m ζ t z α (((1 / 2 : ℝ) : ℂ) + y * I)
  set E4 := ∫ y in (-(1 / (10 * T)))..0,
    z10_F m ζ t z α (((1 / 2 : ℝ) : ℂ) + y * I) * sumKer (((1 / 2 : ℝ) : ℂ) + y * I)
  set E5 := ∫ y in (0 : ℝ)..(1 / (10 * T)), z10_F m ζ t z α (((1 / 2 : ℝ) : ℂ) + y * I) *
    (sumKer (((1 / 2 : ℝ) : ℂ) + y * I) + 1)
  set F0v := z10_F m ζ t z α ((0 : ℕ) : ℂ)
  set Lm := (2 * π / ((m : ℂ) ^ 2 * t * ((1 + 2 * w) / (1 + w)))) ^ (1 / 2 : ℂ) *
    cexp (z10_V α Xs / ((m : ℂ) ^ 2 * t)) *
    (zf_g m ζ (cexp (-Xs / m)) * zf_Wc m ζ z (cexp (-Xs / m)) 0)
  set Fm := n76_Fm m ζ z
  set r := cexp (((Real.log 2 : ℝ) : ℂ) + 2 * π * I * α) /
    (1 - cexp (((Real.log 2 : ℝ) : ℂ) + 2 * π * I * α))
  have key : Fv - Lm - (Fm + Fm * r) = (Fv - (Hh + I * Vv + F0v - I * E4 - I * E5)) +
      (Hh - Lm) + (F0v - Fm) + (I * Vv - I * E4 - I * E5 - Fm * r) := by ring
  rw [key]
  have t1 := norm_add_le ((Fv - (Hh + I * Vv + F0v - I * E4 - I * E5)) + (Hh - Lm) + (F0v - Fm))
    (I * Vv - I * E4 - I * E5 - Fm * r)
  have t2 := norm_add_le ((Fv - (Hh + I * Vv + F0v - I * E4 - I * E5)) + (Hh - Lm)) (F0v - Fm)
  have t3 := norm_add_le (Fv - (Hh + I * Vv + F0v - I * E4 - I * E5)) (Hh - Lm)
  have b1 : Cdec * T ≤ |Cdec| * (m : ℝ) ^ 2 * t := by
    rw [hTd, ← mul_assoc]; gcongr; exact le_abs_self _
  have b2 : CH * (√t * E) ≤ |CH| * (√t * E) := by gcongr; exact le_abs_self _
  have b3 : C0 * t ≤ |C0| * t := by gcongr; exact le_abs_self _
  have b4 : Cv * T * (1 + E) ≤ |Cv| * (m : ℝ) ^ 2 * t + |Cv| * (m : ℝ) ^ 2 * (√t * E) := by
    have : Cv * T * (1 + E) ≤ |Cv| * T * (1 + E) := by gcongr; exact le_abs_self _
    refine this.trans ?_
    rw [hTd]
    have h0 : 0 ≤ |Cv| * (m : ℝ) ^ 2 := by positivity
    have := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hst hE.le) h0
    nlinarith
  have hsE : 0 ≤ √t * E := by positivity
  have hfin : (|Cdec| * (m : ℝ) ^ 2 + |CH| + |C0| + 2 * |Cv| * (m : ℝ) ^ 2) * (√t * E + t) =
      |Cdec| * (m : ℝ) ^ 2 * t + |CH| * (√t * E) + |C0| * t +
        (|Cv| * (m : ℝ) ^ 2 * t + |Cv| * (m : ℝ) ^ 2 * (√t * E)) +
        (|Cdec| * (m : ℝ) ^ 2 * (√t * E) + |CH| * t + |C0| * (√t * E) +
          (|Cv| * (m : ℝ) ^ 2 * t + |Cv| * (m : ℝ) ^ 2 * (√t * E))) := by ring
  rw [hfin]
  have hpos : 0 ≤ |Cdec| * (m : ℝ) ^ 2 * (√t * E) + |CH| * t + |C0| * (√t * E) +
      (|Cv| * (m : ℝ) ^ 2 * t + |Cv| * (m : ℝ) ^ 2 * (√t * E)) := by positivity
  linarith

set_option maxHeartbeats 1000000 in
-- one context for all pieces
/-- **Theorem 247 (a)** at `α = ½` (`z^m = −1`): `F(z; ζe^{−t}) = ⅓F_{[m]}(z; ζ) + O(t)`. -/
theorem n76_thm247half_aux {m : ℕ} (hodd : Odd m) {ζ : ℂ} (hζ : IsPrimitiveRoot ζ m) {z : ℂ}
    (hz : ‖z‖ = 1) (hzm : z ^ m = cexp (2 * π * I * ((1 / 2 : ℝ) : ℂ))) :
    ∃ C t₀ : ℝ, 0 < t₀ ∧ ∀ t : ℝ, 0 < t → t ≤ t₀ →
      ‖Fz z (ζ * cexp (-(t : ℂ))) - n76_Fm m ζ z / (1 - 2 * z ^ m)‖ ≤ C * t := by
  have hm := hodd.pos
  obtain ⟨Cdec, tdec, htdec, hdec⟩ := n76_dec hodd hζ
  obtain ⟨CH, tH, htH, hH⟩ := n76_H_half hodd hζ
  obtain ⟨C0, t0, ht0, hF0⟩ := n76_F0 hodd hζ
  have hπ := Real.pi_gt_d2
  have hπ' := Real.pi_lt_d2
  have hc3 : |2 * π / 3| ≤ 3 := by rw [abs_of_pos (by positivity)]; linarith
  have hμ : 3 * (2 * π / 3) ^ 2 / 4 - 2 * π * (1 / 2) * (2 * π / 3) ≤ 0 - π ^ 2 / 3 := by
    nlinarith
  obtain ⟨Cv, tv, htv, hv⟩ := n76_vert_pos hodd hζ z hz (α := 1 / 2) (by norm_num) le_rfl
    (c := 2 * π / 3) (by positivity) (by linarith) (by positivity) hμ
  refine ⟨|Cdec| * (m : ℝ) ^ 2 + |CH| * (m : ℝ) ^ 2 + |C0| + 2 * |Cv| * (m : ℝ) ^ 2,
    min (min tdec tH) (min t0 tv),
    lt_min (lt_min htdec htH) (lt_min ht0 htv), fun t ht htt ↦ ?_⟩
  have h1 : t ≤ tdec := htt.trans ((min_le_left _ _).trans (min_le_left _ _))
  have h2 : t ≤ tH := htt.trans ((min_le_left _ _).trans (min_le_right _ _))
  have h3 : t ≤ t0 := htt.trans ((min_le_right _ _).trans (min_le_left _ _))
  have h4 : t ≤ tv := htt.trans ((min_le_right _ _).trans (min_le_right _ _))
  have hd := hdec t ht h1 z hz (1 / 2) (by norm_num) hzm (2 * π / 3) hc3
  have hh := hH t ht h2 z hz
  have hf := hF0 t ht h3 z hz (1 / 2)
  have hvt := hv t ht h4
  rw [n76_lin_sum hz hzm]
  set T := (m : ℝ) ^ 2 * t with hTd
  have hT : 0 < T := by positivity
  rw [zero_div, Real.exp_zero] at hvt
  set Fv := Fz z (ζ * cexp (-(t : ℂ)))
  set Hh := ∫ x : ℝ in (1 / 2)..(⌈7 / T⌉₊ + 1 / 2),
    z10_F m ζ t z (1 / 2) (x + ((2 * π / 3 / T : ℝ) : ℂ) * I)
  set Vv := ∫ y in (0 : ℝ)..(2 * π / 3 / T), z10_F m ζ t z (1 / 2) (((1 / 2 : ℝ) : ℂ) + y * I)
  set E4 := ∫ y in (-(1 / (10 * T)))..0,
    z10_F m ζ t z (1 / 2) (((1 / 2 : ℝ) : ℂ) + y * I) * sumKer (((1 / 2 : ℝ) : ℂ) + y * I)
  set E5 := ∫ y in (0 : ℝ)..(1 / (10 * T)), z10_F m ζ t z (1 / 2) (((1 / 2 : ℝ) : ℂ) + y * I) *
    (sumKer (((1 / 2 : ℝ) : ℂ) + y * I) + 1)
  set F0v := z10_F m ζ t z (1 / 2) ((0 : ℕ) : ℂ)
  set Fm := n76_Fm m ζ z
  set r := cexp (((Real.log 2 : ℝ) : ℂ) + 2 * π * I * ((1 / 2 : ℝ) : ℂ)) /
    (1 - cexp (((Real.log 2 : ℝ) : ℂ) + 2 * π * I * ((1 / 2 : ℝ) : ℂ)))
  have key : Fv - (Fm + Fm * r) = (Fv - (Hh + I * Vv + F0v - I * E4 - I * E5)) +
      Hh + (F0v - Fm) + (I * Vv - I * E4 - I * E5 - Fm * r) := by ring
  rw [key]
  have t1 := norm_add_le ((Fv - (Hh + I * Vv + F0v - I * E4 - I * E5)) + Hh + (F0v - Fm))
    (I * Vv - I * E4 - I * E5 - Fm * r)
  have t2 := norm_add_le ((Fv - (Hh + I * Vv + F0v - I * E4 - I * E5)) + Hh) (F0v - Fm)
  have t3 := norm_add_le (Fv - (Hh + I * Vv + F0v - I * E4 - I * E5)) Hh
  have b1 : Cdec * T ≤ |Cdec| * (m : ℝ) ^ 2 * t := by
    rw [hTd, ← mul_assoc]; gcongr; exact le_abs_self _
  have b2 : CH * T ≤ |CH| * (m : ℝ) ^ 2 * t := by
    rw [hTd, ← mul_assoc]; gcongr; exact le_abs_self _
  have b3 : C0 * t ≤ |C0| * t := by gcongr; exact le_abs_self _
  have b4 : Cv * T * (1 + 1) ≤ 2 * |Cv| * (m : ℝ) ^ 2 * t := by
    rw [hTd]
    have : Cv ≤ |Cv| := le_abs_self _
    have h0 : 0 ≤ (m : ℝ) ^ 2 * t := by positivity
    nlinarith
  have hfin : (|Cdec| * (m : ℝ) ^ 2 + |CH| * (m : ℝ) ^ 2 + |C0| + 2 * |Cv| * (m : ℝ) ^ 2) * t =
      |Cdec| * (m : ℝ) ^ 2 * t + |CH| * (m : ℝ) ^ 2 * t + |C0| * t +
        2 * |Cv| * (m : ℝ) ^ 2 * t := by ring
  rw [hfin]
  linarith

/-- `F_{[m]}(z; ζ)/(1 − 2z^m) = −(1/(2z))f₁(z; ζ)` for `|z| = 1` (Lemma P314 (a)). -/
lemma n76_Fm_f1 {m h : ℕ} (hodd : Odd m) (hcop : h.Coprime m) {ζ : ℂ}
    (hζd : ζ = cexp (2 * π * I * (h / m))) {z : ℂ} (hz : ‖z‖ = 1) :
    n9_Fm m z ζ / (1 - 2 * z ^ m) = -(1 / (2 * z)) * n9_f1z z ζ := by
  have hm' : (0 : ℝ) < m := by exact_mod_cast hodd.pos
  have h2 : (2 : ℝ) ^ (-(1 / (m : ℝ))) < ‖z‖ := by
    rw [hz]; exact Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (by
      have : 0 < 1 / (m : ℝ) := by positivity
      linarith)
  rw [neg_mul, (n9_p314_a hodd hcop hζd h2).2.2, ← div_neg, neg_sub]

/-- `z^m = −1` at `α = ½`. -/
lemma n76_zm_half {m : ℕ} {z : ℂ} (hzm : z ^ m = cexp (2 * π * I * ((1 / 2 : ℝ) : ℂ))) :
    1 - 2 * z ^ m = 3 := by
  rw [hzm, show 2 * π * I * ((1 / 2 : ℝ) : ℂ) = π * I by push_cast; ring, Complex.exp_pi_mul_I]
  norm_num

/-- **Theorem 247 (a)** of v236: for odd `m`, `gcd(h, m) = 1`, `ζ = e^{2πih/m}`,
`z = e^{2πia}`, `α = m·a − N`: if `0 < |α| < ½`, then for every root `w` of
`w² + w = e^{−2πiα}` with `|w| < 1`, as `t → 0⁺`,
`F(z; ζe^{−t}) = 𝔏(t) + F_{[m]}(z; ζ)/(1 − 2z^m) + O(t^{1/2}e^{Re V_α(X*)/(m²t)} + t)`,
`𝔏(t) = (2π/(m²tβ))^{1/2}e^{V_α(X*)/(m²t)}𝔤(y)A` as in Theorem 241 (a) of v231; if `α = ½`,
`F(z; ζe^{−t}) = ⅓F_{[m]}(z; ζ) + O(t)`; and `F_{[m]}(z; ζ)/(1 − 2z^m) = −(1/(2z))f₁(z; ζ)`
(at `α = ½`, `1 − 2z^m = 3`).

Scope: the text's `(2π/(m²tβ))^{1/2}e^{V_α(X*)/(m²t)}(𝔤(y)A + O(t))` is written as `𝔏(t)` plus
an error `O(t^{1/2}e^{Re V_α(X*)/(m²t)})`; `O(·)` means `≤ C·(·)` for `0 < t ≤ t₀`;
`F_{[m]}(z; ζ)` is `n9_Fm m z ζ`, `f₁(z; ζ)` is `n9_f1z z ζ`, notation otherwise as in
`theorem241_a`. Lemma P301 of v231 (the summation formula along infinite paths) is replaced, as
in `theorem241_a`, by the boundary integral over a rectangle (`n76_dec`), and the three vertical
integrals are evaluated by the residue theorem on the rectangle `[½, 3/2] × [−η, η]`
(`n76_lin`, `n76_lin2`) in place of Euler's partial fraction for `1/(2 sinh(λ/2))`.

[formalises: v236 Theorem 247 (a)] -/
theorem n76_thm247_a {m h : ℕ} {ζ : ℂ} (hodd : Odd m) (hcop : h.Coprime m)
    (hζd : ζ = Complex.exp (2 * Real.pi * Complex.I * (h / m))) {a : ℝ} {N : ℤ} :
    (0 < |m * a - N| → |m * a - N| < 1 / 2 → ∀ w : ℂ,
      w ^ 2 + w = cexp (-(2 * π * I * ((m * a - N : ℝ) : ℂ))) → ‖w‖ < 1 →
      ∃ C t₀ : ℝ, 0 < t₀ ∧ ∀ t : ℝ, 0 < t → t ≤ t₀ →
        ‖Fz (cexp (2 * π * I * a)) (ζ * cexp (-(t : ℂ))) -
          (2 * π / ((m : ℂ) ^ 2 * t * ((1 + 2 * w) / (1 + w)))) ^ (1 / 2 : ℂ) *
            cexp (z10_V (m * a - N) (z10_Xs w) / ((m : ℂ) ^ 2 * t)) *
            (zf_g m ζ (cexp (-z10_Xs w / m)) *
              zf_Wc m ζ (cexp (2 * π * I * a)) (cexp (-z10_Xs w / m)) 0) -
          n9_Fm m (cexp (2 * π * I * a)) ζ / (1 - 2 * cexp (2 * π * I * a) ^ m)‖ ≤
          C * (√t * Real.exp ((z10_V (m * a - N) (z10_Xs w)).re / ((m : ℝ) ^ 2 * t)) + t)) ∧
    ((m : ℝ) * a - N = 1 / 2 → (∃ C t₀ : ℝ, 0 < t₀ ∧ ∀ t : ℝ, 0 < t → t ≤ t₀ →
        ‖Fz (cexp (2 * π * I * a)) (ζ * cexp (-(t : ℂ))) -
          n9_Fm m (cexp (2 * π * I * a)) ζ / 3‖ ≤ C * t) ∧
      1 - 2 * cexp (2 * π * I * a) ^ m = 3) ∧
    n9_Fm m (cexp (2 * π * I * a)) ζ / (1 - 2 * cexp (2 * π * I * a) ^ m) =
      -(1 / (2 * cexp (2 * π * I * a))) * n9_f1z (cexp (2 * π * I * a)) ζ := by
  have hζ : IsPrimitiveRoot ζ m :=
    hζd ▸ Complex.isPrimitiveRoot_exp_of_coprime h m hodd.pos.ne' hcop
  obtain ⟨hz, hzm⟩ := z10_z_facts m a N
  refine ⟨fun hα0 hα w hw hw1 ↦ ?_, fun h2 ↦ ?_, n76_Fm_f1 hodd hcop hζd hz⟩
  · rw [n76_Fm_eq]
    exact n76_thm247a_aux hodd hζ hα (abs_pos.1 hα0) hw hw1 hz hzm
  · rw [h2] at hzm
    have h3 := n76_zm_half hzm
    refine ⟨?_, h3⟩
    rw [← h3, n76_Fm_eq]
    exact n76_thm247half_aux hodd hζ hz hzm

/-- **Theorem 247 (b)** of v236 (antiquantum identity on the bounded arcs): for odd `m`,
`gcd(h, m) = 1`, `ζ = e^{2πih/m}`, `z = e^{2πia}`, `α = m·a − N ∈ (−½, ½]` with `a₀ < |α|`:
`F(z; ζe^{−t}) = F_{[m]}(z; ζ)/(1 − 2z^m) + O(t)` and
`B(z; ζe^{−t}) = F(z; ζe^{−t}) + (1/(2z))f₁(z; ζe^{−t}) = O(t)`.

Scope: `a₀` is `z10_a0` (the zero of `Φ*` on `(0, ½)`, `Theorem241_b`; its numerical value is
not formalised); `O(t)` means `≤ Ct` for `0 < t ≤ t₀`; `B(z; q)` is written out; with (a)
(`n76_thm247_a`) for the identity `F_{[m]}(z; ζ)/(1 − 2z^m) = −(1/(2z))f₁(z; ζ)`.

[formalises: v236 Theorem 247 (b)] -/
theorem n76_thm247_b {m h : ℕ} {ζ : ℂ} (hodd : Odd m) (hcop : h.Coprime m)
    (hζd : ζ = Complex.exp (2 * Real.pi * Complex.I * (h / m))) {a : ℝ} {N : ℤ}
    (hα1 : -(1 / 2) < m * a - N) (hα2 : m * a - N ≤ 1 / 2) (hgt : z10_a0 < |m * a - N|) :
    ∃ C t₀ : ℝ, 0 < t₀ ∧ ∀ t : ℝ, 0 < t → t ≤ t₀ →
      ‖Fz (cexp (2 * π * I * a)) (ζ * cexp (-(t : ℂ))) -
        n9_Fm m (cexp (2 * π * I * a)) ζ / (1 - 2 * cexp (2 * π * I * a) ^ m)‖ ≤ C * t ∧
      ‖Fz (cexp (2 * π * I * a)) (ζ * cexp (-(t : ℂ))) +
        1 / (2 * cexp (2 * π * I * a)) * n9_f1z (cexp (2 * π * I * a)) (ζ * cexp (-(t : ℂ)))‖ ≤
        C * t := by
  have hm := hodd.pos
  have hm2 : (0 : ℝ) < (m : ℝ) ^ 2 := by positivity
  have hζ : IsPrimitiveRoot ζ m :=
    hζd ▸ Complex.isPrimitiveRoot_exp_of_coprime h m hm.ne' hcop
  obtain ⟨hz, hzm⟩ := z10_z_facts m a N
  set z := cexp (2 * π * I * a) with hzd
  set α : ℝ := m * a - N with hαd
  -- the first estimate
  have hmain : ∃ C t₀ : ℝ, 0 < t₀ ∧ ∀ t : ℝ, 0 < t → t ≤ t₀ →
      ‖Fz z (ζ * cexp (-(t : ℂ))) - n9_Fm m z ζ / (1 - 2 * z ^ m)‖ ≤ C * t := by
    rw [n76_Fm_eq]
    rcases lt_or_eq_of_le hα2 with h2 | h2
    · have hα : |α| < 1 / 2 := abs_lt.2 ⟨hα1, h2⟩
      have hα0 : α ≠ 0 := by
        intro h0; rw [h0, abs_zero] at hgt; linarith [z10_a0_spec.1]
      obtain ⟨w, hw, hw1⟩ := z10_w_exists hα
      obtain ⟨C, t₀, ht₀, hA⟩ := n76_thm247a_aux hodd hζ hα hα0 hw hw1 hz hzm
      have hΦ : (z10_V α (z10_Xs w)).re < 0 := by
        rw [z10_Phi_eq hα hw hw1]; exact ((z10_Phi_sign hα).2.2).2 hgt
      obtain ⟨-, -, -, h1w, hre2, -⟩ := z10_w_facts hw hw1
      have hβ0 : (1 + 2 * w) / (1 + w) ≠ 0 := by
        have h1 : 1 + 2 * w ≠ 0 := fun h ↦ by rw [h] at hre2; simp at hre2
        have h2 : 1 + w ≠ 0 := fun h ↦ by rw [h, norm_zero] at h1w; linarith
        exact div_ne_zero h1 h2
      have hβ : (2 * π / ((m : ℂ) ^ 2 * ((1 + 2 * w) / (1 + w)))) ≠ 0 :=
        div_ne_zero (by simp [Real.pi_ne_zero]) (mul_ne_zero (by exact_mod_cast hm2.ne') hβ0)
      set Φ := (z10_V α (z10_Xs w)).re with hΦd
      set cL := z10_cL m ζ z w
      have hcL : 0 ≤ cL := norm_nonneg _
      refine ⟨|C| * (1 + 4 * (m : ℝ) ^ 4 / Φ ^ 2) + cL * (4 * (m : ℝ) ^ 4 / Φ ^ 2),
        min t₀ 1, lt_min ht₀ one_pos, fun t ht htt ↦ ?_⟩
      have ht1 : t ≤ 1 := htt.trans (min_le_right _ _)
      have hA' := hA t ht (htt.trans (min_le_left _ _))
      have hnL := z10_norm_L ζ z α hβ ht
      unfold z10_L at hnL
      set E := Real.exp (Φ / ((m : ℝ) ^ 2 * t)) with hEd
      have hE : E ≤ 4 * (m : ℝ) ^ 4 / Φ ^ 2 * t ^ 2 := by
        have := n76_exp_div (b := -Φ) (by linarith) (show 0 < (m : ℝ) ^ 2 * t by positivity)
        rw [show -(-Φ / ((m : ℝ) ^ 2 * t)) = Φ / ((m : ℝ) ^ 2 * t) by ring] at this
        refine this.trans_eq ?_
        rw [neg_sq]; ring
      have hsq : √t * √t = t := Real.mul_self_sqrt ht.le
      have hs0 : 0 < √t := Real.sqrt_pos.2 ht
      have hs1 : √t ≤ 1 := Real.sqrt_le_one.mpr ht1
      have hK : 0 ≤ 4 * (m : ℝ) ^ 4 / Φ ^ 2 := by positivity
      have hsE : √t * E ≤ 4 * (m : ℝ) ^ 4 / Φ ^ 2 * t := by
        calc √t * E ≤ 1 * (4 * (m : ℝ) ^ 4 / Φ ^ 2 * t ^ 2) := by gcongr
          _ ≤ 4 * (m : ℝ) ^ 4 / Φ ^ 2 * t := by
              rw [one_mul]; have : t ^ 2 ≤ t := by nlinarith
              exact mul_le_mul_of_nonneg_left this hK
      have hLb : cL * E / √t ≤ cL * (4 * (m : ℝ) ^ 4 / Φ ^ 2) * t := by
        rw [div_le_iff₀ hs0]
        calc cL * E ≤ cL * (4 * (m : ℝ) ^ 4 / Φ ^ 2 * t ^ 2) := by gcongr
          _ = cL * (4 * (m : ℝ) ^ 4 / Φ ^ 2) * t * (√t * √t) * t / t := by
              rw [hsq]; field_simp
          _ ≤ cL * (4 * (m : ℝ) ^ 4 / Φ ^ 2) * t * √t := by
              rw [mul_div_assoc, div_self ht.ne', mul_one, hsq]
              have h0 : 0 ≤ cL * (4 * (m : ℝ) ^ 4 / Φ ^ 2) * t := by positivity
              have : t * t ≤ t * √t := by
                have : t ≤ √t := by nlinarith
                exact mul_le_mul_of_nonneg_left this ht.le
              nlinarith
      set L := (2 * π / ((m : ℂ) ^ 2 * t * ((1 + 2 * w) / (1 + w)))) ^ (1 / 2 : ℂ) *
        cexp (z10_V α (z10_Xs w) / ((m : ℂ) ^ 2 * t)) *
        (zf_g m ζ (cexp (-z10_Xs w / m)) * zf_Wc m ζ z (cexp (-z10_Xs w / m)) 0)
      set Fv := Fz z (ζ * cexp (-(t : ℂ)))
      set R := n76_Fm m ζ z / (1 - 2 * z ^ m)
      have e : Fv - R = (Fv - L - R) + L := by ring
      rw [e]
      refine (norm_add_le _ _).trans ?_
      rw [hnL]
      have hC : C * (√t * E + t) ≤ |C| * (4 * (m : ℝ) ^ 4 / Φ ^ 2 * t + t) := by
        have : C * (√t * E + t) ≤ |C| * (√t * E + t) := by
          gcongr; exact le_abs_self _
        refine this.trans ?_
        gcongr
      have e2 : (|C| * (1 + 4 * (m : ℝ) ^ 4 / Φ ^ 2) + cL * (4 * (m : ℝ) ^ 4 / Φ ^ 2)) * t =
          |C| * (4 * (m : ℝ) ^ 4 / Φ ^ 2 * t + t) + cL * (4 * (m : ℝ) ^ 4 / Φ ^ 2) * t := by ring
      rw [e2]
      linarith
    · rw [h2] at hzm
      exact n76_thm247half_aux hodd hζ hz hzm
  obtain ⟨C, t₀, ht₀, hC⟩ := hmain
  obtain ⟨C₁, t₁, ht₁, hC₁⟩ := (n9_p314_b hodd hcop hζd).1 z (by rw [hz])
  refine ⟨|C| + |C₁|, min t₀ t₁, lt_min ht₀ ht₁, fun t ht htt ↦ ?_⟩
  have h1 := hC t ht (htt.trans (min_le_left _ _))
  have h2 := hC₁ t ht (htt.trans (min_le_right _ _))
  rw [Complex.ofReal_exp, Complex.ofReal_neg] at h2
  have hb1 : C * t ≤ (|C| + |C₁|) * t := by
    gcongr; linarith [le_abs_self C, abs_nonneg C₁]
  refine ⟨h1.trans hb1, ?_⟩
  have heq := n76_Fm_f1 hodd hcop hζd hz
  set Fv := Fz z (ζ * cexp (-(t : ℂ)))
  have e : Fv + 1 / (2 * z) * n9_f1z z (ζ * cexp (-(t : ℂ))) =
      (Fv - n9_Fm m z ζ / (1 - 2 * z ^ m)) +
        1 / (2 * z) * (n9_f1z z (ζ * cexp (-(t : ℂ))) - n9_f1z z ζ) := by
    rw [heq]; ring
  rw [e]
  refine (norm_add_le _ _).trans ?_
  have hz2 : ‖1 / (2 * z)‖ = 1 / 2 := by rw [norm_div, norm_mul, hz]; norm_num
  rw [norm_mul, hz2]
  have : 1 / 2 * ‖n9_f1z z (ζ * cexp (-(t : ℂ))) - n9_f1z z ζ‖ ≤ |C₁| * t := by
    have := h2.trans (mul_le_mul_of_nonneg_right (le_abs_self C₁) ht.le)
    nlinarith [norm_nonneg (n9_f1z z (ζ * cexp (-(t : ℂ))) - n9_f1z z ζ)]
  have hC1 : C * t ≤ |C| * t := by gcongr; exact le_abs_self _
  nlinarith

/-- **Theorem 247** of v236: parts (a) (`n76_thm247_a`) and (b) (`n76_thm247_b`).

Scope: as in `n76_thm247_a` and `n76_thm247_b`; `m` odd, `ζ = e^{2πih/m}`, `gcd(h, m) = 1`,
`z = e^{2πia}`, `α = m·a − N ∈ (−½, ½]`; the inputs Lemmas P300–P302 of v231 and Lemma P314
of v236 are the formalised versions (`theorem241_a` and its files, `n9_p314`).

[formalises: v236 Theorem 247] -/
theorem n76_thm247 {m h : ℕ} {ζ : ℂ} (hodd : Odd m) (hcop : h.Coprime m)
    (hζd : ζ = Complex.exp (2 * Real.pi * Complex.I * (h / m))) {a : ℝ} {N : ℤ}
    (hα1 : -(1 / 2) < m * a - N) (hα2 : m * a - N ≤ 1 / 2) :
    ((0 < |m * a - N| → |m * a - N| < 1 / 2 → ∀ w : ℂ,
      w ^ 2 + w = cexp (-(2 * π * I * ((m * a - N : ℝ) : ℂ))) → ‖w‖ < 1 →
      ∃ C t₀ : ℝ, 0 < t₀ ∧ ∀ t : ℝ, 0 < t → t ≤ t₀ →
        ‖Fz (cexp (2 * π * I * a)) (ζ * cexp (-(t : ℂ))) -
          (2 * π / ((m : ℂ) ^ 2 * t * ((1 + 2 * w) / (1 + w)))) ^ (1 / 2 : ℂ) *
            cexp (z10_V (m * a - N) (z10_Xs w) / ((m : ℂ) ^ 2 * t)) *
            (zf_g m ζ (cexp (-z10_Xs w / m)) *
              zf_Wc m ζ (cexp (2 * π * I * a)) (cexp (-z10_Xs w / m)) 0) -
          n9_Fm m (cexp (2 * π * I * a)) ζ / (1 - 2 * cexp (2 * π * I * a) ^ m)‖ ≤
          C * (√t * Real.exp ((z10_V (m * a - N) (z10_Xs w)).re / ((m : ℝ) ^ 2 * t)) + t)) ∧
    ((m : ℝ) * a - N = 1 / 2 → (∃ C t₀ : ℝ, 0 < t₀ ∧ ∀ t : ℝ, 0 < t → t ≤ t₀ →
        ‖Fz (cexp (2 * π * I * a)) (ζ * cexp (-(t : ℂ))) -
          n9_Fm m (cexp (2 * π * I * a)) ζ / 3‖ ≤ C * t) ∧
      1 - 2 * cexp (2 * π * I * a) ^ m = 3) ∧
    n9_Fm m (cexp (2 * π * I * a)) ζ / (1 - 2 * cexp (2 * π * I * a) ^ m) =
      -(1 / (2 * cexp (2 * π * I * a))) * n9_f1z (cexp (2 * π * I * a)) ζ) ∧
    (z10_a0 < |m * a - N| → ∃ C t₀ : ℝ, 0 < t₀ ∧ ∀ t : ℝ, 0 < t → t ≤ t₀ →
      ‖Fz (cexp (2 * π * I * a)) (ζ * cexp (-(t : ℂ))) -
        n9_Fm m (cexp (2 * π * I * a)) ζ / (1 - 2 * cexp (2 * π * I * a) ^ m)‖ ≤ C * t ∧
      ‖Fz (cexp (2 * π * I * a)) (ζ * cexp (-(t : ℂ))) +
        1 / (2 * cexp (2 * π * I * a)) * n9_f1z (cexp (2 * π * I * a)) (ζ * cexp (-(t : ℂ)))‖ ≤
        C * t) :=
  ⟨n76_thm247_a hodd hcop hζd, n76_thm247_b hodd hcop hζd hα1 hα2⟩

end MockTheta.N76
