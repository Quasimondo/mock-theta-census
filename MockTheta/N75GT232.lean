module

public import MockTheta.N75GSec2
public import MockTheta.N75B3T233
import Mathlib.Tactic

/-!
# v219 Theorem 232 given Lemma P273 (c)

`c(n) = C_J(n) + C⁽⁴⁾_{J₄}(n) + O(e^{0.4999√n})`, `J = ⌊√n/2⌋`, `J₄ = ⌊√n/8⌋`: the circle
`|q| = e^{−t}`, `t = t_n = √V/(4√n)`, of Cauchy's formula for `c(n)` is split as in the proof of
Theorem 231 of v218 (`N71.n71_f_split`) into

* the sector at `q = −1` of half-width `√224·t`: `C_J(n) + O(t^{−k}e^{x*/t})`, `x* = V/16 + 4V/65`
  (`N75.n75_b3_minus`, the proof of v218 with the exponents of v220);
* the sectors at `q = ±i` of half-width `√15·t`: `C⁽⁴⁾_{J₄}(n) + O(t^{−k}e^{x*/t})`
  (`n75_g_sectors`, given Lemma P273 (c));
* the rest, where `|θ₄𝒪| ≤ e^{π²/(180t) + Ct^{−1/2}log(1/t)}` (Corollary 81 of v217,
  `N71.n71_f_H81_holds`) and `π²/180 + V/16 ≤ 0.12 < x* − 0.0058`;

and `t^{−k}e^{x*/t} = O(e^{0.4999√n})` (`N75.n75_b3_absorb233`).
-/

@[expose] public section

open Complex Real Set MeasureTheory
open scoped Interval

noncomputable section

namespace MockTheta.N75

open MockTheta.V189 MockTheta.V210 MockTheta.N60 MockTheta.N71

/-- The core of Theorem 232: `|c(n) − C_J(n) − C⁽⁴⁾_{J₄}(n)| ≤ C·t^{−k}e^{x*/t}` for large `n`,
given Lemma P273 (c). -/
theorem n75_g_core232 (H : n75_g_H273c) : ∃ C : ℝ, ∃ k : ℕ, ∃ N : ℕ, ∀ n : ℕ, N ≤ n →
    |N55.n55_c n - n71_f_C n - n75_b2_C4 (n75_b2_J4 n) n| ≤
      C * ((1 / n71_f_t n) ^ k * Real.exp (n75_b3_xs / n71_f_t n)) := by
  obtain ⟨Cm, km, Nm, hm⟩ := n75_b3_minus n71_z_P271b n71_z_P271a n71_h_H250
    n71_f_H267b1_holds n71_f_H267b2_holds
  obtain ⟨Ci, ki, Ni, hi⟩ := n75_g_sectors H
  obtain ⟨t₀, ht₀, Cr, hr⟩ := n71_f_rest_bound n71_f_H81_holds
  obtain ⟨εl, hεl, hl⟩ := n75_b3_small Cr (δ := 0.0058) (by norm_num)
  obtain ⟨N₀, hN₀⟩ := n71_f_eventually_t (lt_min (lt_min ht₀ hεl) (by norm_num : (0 : ℝ) < 0.004))
  set k := max km ki
  refine ⟨1 + 2 * |Cm| + |Ci|, k, max (max Nm Ni) N₀, fun n hn ↦ ?_⟩
  have hnm : Nm ≤ n := (le_max_left _ _).trans ((le_max_left _ _).trans hn)
  have hni : Ni ≤ n := (le_max_right _ _).trans ((le_max_left _ _).trans hn)
  obtain ⟨hn1, htε⟩ := hN₀ n ((le_max_right _ _).trans hn)
  set t := n71_f_t n
  have ht := n71_f_t_pos hn1
  have ht0 : t ≤ t₀ := htε.trans ((min_le_left _ _).trans (min_le_left _ _))
  have htl : t ≤ εl := htε.trans ((min_le_left _ _).trans (min_le_right _ _))
  have ht4 : t ≤ 0.004 := htε.trans (min_le_right _ _)
  have h1t : 1 ≤ 1 / t := by rw [le_div_iff₀ ht]; linarith
  set X := Real.exp (n75_b3_xs / t)
  have hX0 : 0 < X := Real.exp_pos _
  have hwid : (√224 + √15) * t ≤ π / 2 := by
    have h1 : √224 ≤ 15 := Real.sqrt_le_iff.2 ⟨by norm_num, by norm_num⟩
    have h2 : √15 ≤ 4 := Real.sqrt_le_iff.2 ⟨by norm_num, by norm_num⟩
    have := Real.pi_gt_three
    nlinarith
  -- the rest
  have hrest : ∀ θ, θ ∈ Icc (π / 2 + √15 * t) (π - √224 * t) ∪
      Icc (π + √224 * t) (3 * π / 2 - √15 * t) ∪
      Icc (3 * π / 2 + √15 * t) (5 * π / 2 - √15 * t) → ‖n60d_F t n θ‖ ≤ X := by
    intro θ hθ
    refine (hr n t θ ht ht0 hwid hθ).trans (Real.exp_le_exp.2 ?_)
    have hs := hl t ht htl
    have hrp : t ^ (-(1 / 2 : ℝ)) = (√t)⁻¹ := by
      rw [Real.rpow_neg ht.le, ← Real.sqrt_eq_rpow]
    rw [hrp]
    have hnt := n71_f_nt hn1
    have hE1 := n71_f_E1
    rw [hnt]
    have e : π ^ 2 / (180 * t) + Vcl / (16 * t) = (π ^ 2 / 180 + Vcl / 16) / t := by
      field_simp
    have h1 : (π ^ 2 / 180 + Vcl / 16) / t ≤ 0.12 / t := div_le_div_of_nonneg_right hE1 ht.le
    have h2 : 0.12 / t + 0.0058 / t ≤ n75_b3_xs / t := by
      rw [← add_div]
      exact div_le_div_of_nonneg_right (by have := n75_g_xs_lo; linarith) ht.le
    linarith
  have hsp := n71_f_split (n := n) ht hwid hrest
  rw [n71_f_arc_minus ht n √224] at hsp
  have hmin := n71_f_minus_re n t (∫ σ in (-√224)..√224, n60d_G3 t n σ)
  have hm' := hm n hnm
  have hi' := hi n hni
  set ai := ∫ θ in (π / 2 - √15 * t)..(π / 2 + √15 * t), n60d_F t n θ
  set a3 := ∫ θ in (3 * π / 2 - √15 * t)..(3 * π / 2 + √15 * t), n60d_F t n θ
  set am := 2 * π * ((-1) ^ n * (((((t / (2 * π) : ℝ) : ℂ) *
      ((1 + I) * ∫ σ in (-√224)..√224, n60d_G3 t n σ)).re : ℝ) : ℂ))
  have hid : ((N55.n55_c n - n71_f_C n - n75_b2_C4 (n75_b2_J4 n) n : ℝ) : ℂ) =
      ((N55.n55_c n : ℂ) - (2 * π : ℂ)⁻¹ * (ai + am + a3)) +
      ((2 * π : ℂ)⁻¹ * (ai + a3) - (n75_b2_C4 (n75_b2_J4 n) n : ℂ)) +
      ((2 * π : ℂ)⁻¹ * am - (n71_f_C n : ℂ)) := by push_cast; ring
  have hkm : (1 / t) ^ km ≤ (1 / t) ^ k := pow_le_pow_right₀ h1t (le_max_left _ _)
  have hki : (1 / t) ^ ki ≤ (1 / t) ^ k := pow_le_pow_right₀ h1t (le_max_right _ _)
  have hk0 : 1 ≤ (1 / t) ^ k := one_le_pow₀ h1t
  rw [← Real.norm_eq_abs, ← Complex.norm_real, hid]
  calc ‖((N55.n55_c n : ℂ) - (2 * π : ℂ)⁻¹ * (ai + am + a3)) +
        ((2 * π : ℂ)⁻¹ * (ai + a3) - (n75_b2_C4 (n75_b2_J4 n) n : ℂ)) +
        ((2 * π : ℂ)⁻¹ * am - (n71_f_C n : ℂ))‖
      ≤ ‖(N55.n55_c n : ℂ) - (2 * π : ℂ)⁻¹ * (ai + am + a3)‖ +
        ‖(2 * π : ℂ)⁻¹ * (ai + a3) - (n75_b2_C4 (n75_b2_J4 n) n : ℂ)‖ +
        ‖(2 * π : ℂ)⁻¹ * am - (n71_f_C n : ℂ)‖ := norm_add₃_le
    _ ≤ X + |Ci| * ((1 / t) ^ k * X) + 2 * (|Cm| * ((1 / t) ^ k * X)) := by
        gcongr
        · refine hi'.trans ?_
          calc Ci * (1 / t) ^ ki * X ≤ |Ci| * (1 / t) ^ ki * X := by
                gcongr; exact le_abs_self Ci
            _ ≤ |Ci| * (1 / t) ^ k * X := by gcongr
            _ = _ := by ring
        · refine hmin.trans ?_
          gcongr
          refine hm'.trans ?_
          calc Cm * (1 / t) ^ km * X ≤ |Cm| * (1 / t) ^ km * X := by
                gcongr; exact le_abs_self Cm
            _ ≤ |Cm| * (1 / t) ^ k * X := by gcongr
            _ = _ := by ring
    _ ≤ (1 + 2 * |Cm| + |Ci|) * ((1 / t) ^ k * X) := by nlinarith

/-- **Theorem 232** of v219, given Lemma P273 (c) of v219: with `J = ⌊√n/2⌋`, `J₄ = ⌊√n/8⌋`,
`c(n) = C_J(n) + C⁽⁴⁾_{J₄}(n) + O(e^{0.4999√n})`.

Scope: the statement is `N75.n75_b2_T232` (`c(n) = N55.n55_c n`, `C_J = N71.n71_f_C`,
`C⁽⁴⁾_{J₄} = n75_b2_C4 (n75_b2_J4 n)` with `d^±_j = N48.n48_dp227`, `n48_dm227`); Lemma P273 (c)
is the hypothesis `n75_g_H273c` (factorial bounds `0.096^{−j}` and the remainder of
`G_{±z}` uniformly in `J`, in the multiplicative form of `N44.n44_Hyp259a`), parts (a), (b) are
not assumed. Every other input (the sector at `q = −1`, Corollary 81, the Hankel completion of
the segments, Lemma P259 (b) for `G_{−1}`) is formalised.
[formalises: v219 Theorem 232 (given Lemma P273)] -/
theorem n75_g_T232 (H : n75_g_H273c) : n75_b2_T232 := by
  obtain ⟨C, k, N, hC⟩ := n75_g_core232 H
  obtain ⟨A, hA⟩ := n75_b3_absorb233 k
  refine ⟨|C| * A, max N 1, fun n hn ↦ ?_⟩
  have hn1 : 1 ≤ n := le_of_max_le_right hn
  refine (hC n (le_of_max_le_left hn)).trans ?_
  have h0 : 0 ≤ (1 / n71_f_t n) ^ k * Real.exp (n75_b3_xs / n71_f_t n) :=
    mul_nonneg (pow_nonneg (by have := n71_f_t_pos hn1; positivity) _) (Real.exp_pos _).le
  calc C * ((1 / n71_f_t n) ^ k * Real.exp (n75_b3_xs / n71_f_t n))
      ≤ |C| * ((1 / n71_f_t n) ^ k * Real.exp (n75_b3_xs / n71_f_t n)) := by
        gcongr; exact le_abs_self C
    _ ≤ |C| * (A * Real.exp (0.4999 * √(n : ℝ))) :=
        mul_le_mul_of_nonneg_left (hA n hn1) (abs_nonneg C)
    _ = _ := by ring

end MockTheta.N75
