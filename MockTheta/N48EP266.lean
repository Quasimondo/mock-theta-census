module

public import MockTheta.LemmaP187
import Mathlib.Tactic

/-!
# Lemma P266 of v217: the side where the exponential is small

For all real `u` and `s ≥ 0`: `Re Φ_i(u) − s·Im Φ_i(u) ≤ 0.035·(1 + s²)`, where
`Φ_i(u) = −u²/2 + ½Li₂(i·e^{iu})` (`V189.PhiI`). With `x = u + π/2`: `Im Φ_i(u) = ½Cl₂(x)` and
`Re Φ_i(u) ≤ −(3/8)(x − π/3)²` (Lemma P187 (a) of v189). Only the points with `Cl₂(x) < 0`
matter; they are `x ∈ (−π, 0)` (the case `j = 0` of the text, with the bound
`(s/2)Cl₂(y) − ky ≤ (π/6)·s·e^{−2k/s}`, as in Lemma P187 (d)), `x ∈ (π, 2π)` (the case `j = 1`,
with `Cl₂(y) ≤ (π − y)·log 2` or `Cl₂ ≤ V`), and the points with `|x − π/3| ≥ 7π/3`.
-/

@[expose] public section

open Set
open scoped Real

noncomputable section

namespace MockTheta.N48

open MockTheta.V189

/-- `(s/2)·Cl₂(y) − k·y ≤ (π/6)·s·e^{−2k/s}` for `0 < y ≤ π/3`. -/
lemma n48_eP266_m_small {s y k : ℝ} (hs : 0 < s) (h0 : 0 < y) (h1 : y ≤ π / 3) :
    s / 2 * Cl2 y - k * y ≤ π / 6 * s * Real.exp (-(2 * k / s)) := by
  have hp := Real.pi_pos
  set a := 2 * Real.sin (y / 2)
  have ha : 0 < a := two_sin_half_pos h0 (by linarith)
  have hya := le_two_sin_half h0.le h1
  have hcl := mul_le_mul_of_nonneg_left (Cl2_le_small h0 h1) (show 0 ≤ s / 2 by positivity)
  set c := 2 * k / s
  have e : s / 2 * (y * (1 - Real.log a)) - k * y = s / 2 * y * (1 - c - Real.log a) := by
    simp only [c]; field_simp; ring
  have hE := mul_one_sub_log_le (c := c) ha
  have hR : 0 ≤ π / 6 * s * Real.exp (-c) := by positivity
  by_cases hneg : 1 - c - Real.log a ≤ 0
  · have : s / 2 * y * (1 - c - Real.log a) ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos (by positivity) hneg
    linarith
  · push Not at hneg
    have h2 : s / 2 * y * (1 - c - Real.log a) ≤ s / 2 * (π / 3 * a) * (1 - c - Real.log a) :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hya (by positivity)) hneg.le
    have h4 : s / 2 * (π / 3) * (a * (1 - c - Real.log a)) ≤ s / 2 * (π / 3) * Real.exp (-c) :=
      mul_le_mul_of_nonneg_left hE (by positivity)
    have e3 : s / 2 * (π / 3 * a) * (1 - c - Real.log a) =
      s / 2 * (π / 3) * (a * (1 - c - Real.log a)) := by ring
    have e4 : s / 2 * (π / 3) * Real.exp (-c) = π / 6 * s * Real.exp (-c) := by ring
    linarith

/-- `(s/2)·Cl₂(y) − k·y ≤ (π/6)·s·e^{−2k/s}` for `0 < y < π` and `k ≥ 0`. -/
lemma n48_eP266_m {s y k : ℝ} (hs : 0 < s) (hk : 0 ≤ k) (h0 : 0 < y) (h1 : y < π) :
    s / 2 * Cl2 y - k * y ≤ π / 6 * s * Real.exp (-(2 * k / s)) := by
  have hp := Real.pi_pos
  rcases le_total y (π / 3) with h | h
  · exact n48_eP266_m_small hs h0 h
  · have := n48_eP266_m_small (k := k) hs (y := π / 3) (by positivity) le_rfl
    have hm := Cl2_antitoneOn ⟨le_rfl, by linarith⟩ ⟨h, h1.le⟩ h
    have h2 := mul_le_mul_of_nonneg_left hm (show 0 ≤ s / 2 by positivity)
    have h3 : k * (π / 3) ≤ k * y := mul_le_mul_of_nonneg_left h hk
    linarith

/-- The numerical inequality of the case `j = 0`:
`−π²/24 + (π/6)·s·e^{−3π/(2s)} ≤ 0.035·(1 + s²)` for `s > 0`. -/
lemma n48_eP266_num {s : ℝ} (hs : 0 < s) :
    -(π ^ 2 / 24) + π / 6 * s * Real.exp (-(2 * (3 * π / 4) / s)) ≤ 0.035 * (1 + s ^ 2) := by
  have hp3 := Real.pi_gt_d6
  have hp4 := Real.pi_lt_d6
  set x := 2 * (3 * π / 4) / s with hx
  have hx0 : 0 < x := by positivity
  have hxs : x * s = 3 * π / 2 := by rw [hx]; field_simp; ring
  set E := Real.exp (-x)
  have hE0 : 0 < E := Real.exp_pos _
  have hq := Real.quadratic_le_exp_of_nonneg hx0.le
  have hEe : E * Real.exp x = 1 := by rw [← Real.exp_add]; simp
  set D := 1 + x + x ^ 2 / 2
  have hD : E * D ≤ 1 := by nlinarith
  -- the polynomial inequality `π/6·s ≤ (0.035s² + 0.446)·D`
  have hpoly : π / 6 * s ≤ (0.035 * s ^ 2 + 0.446) * D := by
    have h2 : s ^ 2 * D = s ^ 2 + 3 * π / 2 * s + (3 * π / 2) ^ 2 / 2 := by
      simp only [D]; rw [← hxs]; ring
    have key : π / 6 * s * s ^ 2 ≤ (0.035 * s ^ 2 + 0.446) * (s ^ 2 * D) := by
      rw [h2]
      nlinarith [sq_nonneg (s - 6.4), sq_nonneg (s ^ 2 - 41), mul_pos hs hs,
        mul_pos (mul_pos hs hs) hs, mul_pos Real.pi_pos hs]
    have hs2 : 0 < s ^ 2 := by positivity
    nlinarith
  have hpi2 : 0.446 ≤ 0.035 + π ^ 2 / 24 := by nlinarith
  have h3 : π / 6 * s * E ≤ (0.035 * s ^ 2 + 0.446) * D * E :=
    mul_le_mul_of_nonneg_right hpoly hE0.le
  have h4 : (0.035 * s ^ 2 + 0.446) * D * E ≤ 0.035 * s ^ 2 + 0.446 := by
    have : 0 ≤ 0.035 * s ^ 2 + 0.446 := by positivity
    nlinarith
  linarith

/-- `Cl₂(y) ≤ (π − y)·log 2` for `0 ≤ y ≤ π` (`Cl₂′ = −log(2 sin(y/2)) ≥ −log 2`). -/
lemma n48_eP266_Cl2_le_log2 {y : ℝ} (h0 : 0 ≤ y) (h1 : y ≤ π) :
    Cl2 y ≤ (π - y) * Real.log 2 := by
  have hp := Real.pi_pos
  have hmono : MonotoneOn (fun x ↦ Cl2 x + x * Real.log 2) (Icc 0 π) := by
    refine monotoneOn_of_deriv_nonneg (convex_Icc _ _)
      ((continuous_Cl2.add (by fun_prop)).continuousOn) (fun x hx ↦ ?_) (fun x hx ↦ ?_) <;>
      rw [interior_Icc] at hx
    · exact ((hasDerivAt_Cl2 hx.1 (by linarith [hx.2])).add
        ((hasDerivAt_id x).mul_const (Real.log 2))).differentiableAt.differentiableWithinAt
    · have hd : HasDerivAt (fun x ↦ Cl2 x + x * Real.log 2)
          (-Real.log (2 * Real.sin (x / 2)) + 1 * Real.log 2) x :=
        (hasDerivAt_Cl2 hx.1 (by linarith [hx.2])).add ((hasDerivAt_id' x).mul_const _)
      rw [hd.deriv]
      have hs := two_sin_half_pos hx.1 (by linarith [hx.2])
      have : 2 * Real.sin (x / 2) ≤ 2 := by linarith [Real.sin_le_one (x / 2)]
      have := Real.log_le_log hs this
      linarith
  have := hmono ⟨h0, h1⟩ ⟨hp.le, le_rfl⟩ h1
  simp only [Cl2_pi] at this
  linarith

/-- **Lemma P266** of v217: for all real `u` and all `s ≥ 0`,
`Re Φ_i(u) − s·Im Φ_i(u) ≤ 0.035·(1 + s²)`.

[formalises: v217 Lemma P266]

Scope: `Φ_i(u) = −u²/2 + ½Li₂(i·e^{iu})` with the series of `Li₂` (`V189.PhiI`), `u` real; the
constant `0.035` is that of the text. The proof follows the text with three changes in the
numerics: in the case `j = 0` the bound `(π/6)·s·e^{−3π/(2s)}` of the maximum comes as in Lemma
P187 (d) of v189 (`Cl₂(y) ≤ y(1 − log(2 sin(y/2)))` and `a(1 − c − log a) ≤ e^{−c}`), and the
final inequality from `e^x ≥ 1 + x + x²/2` and one polynomial inequality instead of the interval
table; in the case `j = 1` the bound with `Cl₂(y) ≤ (π − y)·log 2` is used for `s ≤ 12` (it
holds there with `(2/3)b² − (2π/3)b`, `b = s·log 2/2`) and `Cl₂ ≤ V ≤ 1.025` for `s ≥ 12`. -/
theorem n48_eP266 (u s : ℝ) (hs : 0 ≤ s) :
    (PhiI u).re - s * (PhiI u).im ≤ 0.035 * (1 + s ^ 2) := by
  have hp3 := Real.pi_gt_d6
  have hp4 := Real.pi_lt_d6
  have hp := Real.pi_pos
  have hre := PhiI_re_le u
  have hre2 := (PhiI_re_im u).1
  rw [(PhiI_re_im u).2]
  obtain ⟨x, rfl⟩ : ∃ x, u = x - π / 2 := ⟨u + π / 2, by ring⟩
  rw [show x - π / 2 + π / 2 = x by ring] at hre2 ⊢
  rw [show x - π / 2 + π / 6 = x - π / 3 by ring] at hre
  have hR : 0 ≤ 0.035 * (1 + s ^ 2) := by positivity
  have hV := V210.Vcl_le
  have habs := abs_Cl2_le x
  rw [← V210.Vcl_eq] at habs
  obtain ⟨hl, -⟩ := abs_le.1 habs
  by_cases hc : 0 ≤ Cl2 x
  · nlinarith [mul_nonneg hs hc, sq_nonneg (x - π / 3)]
  push Not at hc
  rcases eq_or_lt_of_le hs with hs0 | hs0
  · subst hs0; nlinarith [sq_nonneg (x - π / 3)]
  -- the far points
  by_cases hfar : x ≤ -(2 * π) ∨ 8 * π / 3 ≤ x
  · have hsq : (7 * π / 3) ^ 2 ≤ (x - π / 3) ^ 2 := by
      rcases hfar with h | h <;> nlinarith
    have h1 : -(s * (Cl2 x / 2)) ≤ s * (1.025 / 2) := by nlinarith
    have : (7 * π / 3) ^ 2 ≥ 53.7 := by nlinarith
    nlinarith [sq_nonneg (s - 7.3)]
  push Not at hfar
  obtain ⟨hf1, hf2⟩ := hfar
  rcases lt_or_ge x (-π) with hx1 | hx1
  · -- `−2π < x < −π`: `Cl₂(x) = Cl₂(x + 2π) ≥ 0`
    exfalso
    have := (Cl2_Icc (x := x + 2 * π) (by linarith) (by linarith)).1
    rw [Cl2_periodic x] at this; linarith
  rcases lt_or_ge x 0 with hx2 | hx2
  · -- the case `j = 0`: `x = −y`, `0 < y < π`
    rcases eq_or_lt_of_le hx1 with hx1 | hx1
    · exfalso; rw [← hx1, Cl2_neg, Cl2_pi] at hc; linarith
    obtain ⟨y, hy⟩ : ∃ y, y = -x := ⟨_, rfl⟩
    have hy0 : 0 < y := by linarith
    have hyπ : y < π := by linarith
    have hxy : x = -y := by rw [hy]; ring
    rw [hxy, Cl2_neg] at hc ⊢
    rw [hxy, Cc2_neg, Cc2_eq hy0.le (by linarith)] at hre2
    have hm := n48_eP266_m (k := 3 * π / 4) hs0 (by positivity) hy0 hyπ
    have hn := n48_eP266_num hs0
    rw [hre2]
    nlinarith [sq_nonneg y]
  rcases le_or_gt x π with hx3 | hx3
  · exfalso; have := (Cl2_Icc hx2 hx3).1; linarith
  rcases lt_or_ge x (2 * π) with hx4 | hx4
  · -- the case `j = 1`: `x = 2π − y`, `z = π − y = x − π`
    have hcl : Cl2 x = -Cl2 (2 * π - x) := by
      rw [← Cl2_neg, show -(2 * π - x) = x - 2 * π by ring]
      have := Cl2_periodic (x - 2 * π)
      rw [show x - 2 * π + 2 * π = x by ring] at this; exact this
    rw [hcl]
    obtain ⟨z, hz⟩ : ∃ z, z = x - π := ⟨_, rfl⟩
    have hz0 : 0 < z := by linarith
    have hxz : x - π / 3 = 2 * π / 3 + z := by rw [hz]; ring
    rw [hxz] at hre
    rcases le_total s 12 with hs12 | hs12
    · have hlog := n48_eP266_Cl2_le_log2 (y := 2 * π - x) (by linarith) (by linarith)
      rw [show π - (2 * π - x) = z by rw [hz]; ring] at hlog
      have hl2 := Real.log_two_lt_d9
      have hcl0 := (Cl2_Icc (x := 2 * π - x) (by linarith) (by linarith)).1
      have h1 : s * Cl2 (2 * π - x) ≤ s * (z * 0.6932) := by
        apply mul_le_mul_of_nonneg_left _ hs
        nlinarith
      have hsq : 0 ≤ 3 / 8 * (2 * π / 3 + z - 4 / 3 * (s * 0.3466)) ^ 2 := by positivity
      have h2 : -(3 / 8) * (2 * π / 3 + z) ^ 2 + s * (z * 0.6932) / 2 ≤
          2 / 3 * (s * 0.3466) ^ 2 - 2 * π / 3 * (s * 0.3466) := by nlinarith
      have h3 : 2 / 3 * (s * 0.3466) ^ 2 - 2 * π / 3 * (s * 0.3466) ≤ 0.035 * (1 + s ^ 2) := by
        nlinarith [mul_nonneg hs (show 0 ≤ 12 - s by linarith)]
      linarith
    · have hcl0 := (Cl2_Icc (x := 2 * π - x) (by linarith) (by linarith)).2
      rw [← V210.Vcl_eq] at hcl0
      have h1 : s * Cl2 (2 * π - x) ≤ s * 1.025 := mul_le_mul_of_nonneg_left (by linarith) hs
      have h2 : -(3 / 8) * (2 * π / 3 + z) ^ 2 ≤ -(π ^ 2 / 6) := by nlinarith
      have h3 : 0 ≤ (s - 12) * (0.035 * s - 0.0925) :=
        mul_nonneg (by linarith) (by linarith)
      have h4 : 1.11 ≤ 0.035 + π ^ 2 / 6 := by nlinarith
      linarith
  · -- `2π ≤ x < 8π/3`: `Cl₂(x) = Cl₂(x − 2π) ≥ 0`
    exfalso
    have := (Cl2_Icc (x := x - 2 * π) (by linarith) (by linarith)).1
    have h := Cl2_periodic (x - 2 * π)
    rw [show x - 2 * π + 2 * π = x by ring] at h
    rw [h] at hc; linarith

end MockTheta.N48
