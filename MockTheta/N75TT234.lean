module

public import MockTheta.N75TS6
public import MockTheta.N75B3C88
import Mathlib.Tactic

/-!
# v221 Theorem 234 for every fixed `J ≥ 1`

`−2p(n) = 𝔄_Σ(n) + C⁽⁶⁾_J(n) + O(n^{−(J+1)/2}e^{√(Vn)/3})` for `20 ≤ Σ ≤ 70`, given (L1): the
proof of `N75.n75_b3_T234_of` (Cauchy's formula on `t = t₆`, six pieces) with the sector at `ζ`
of `MockTheta/N75TS6.lean` for `J` terms; the sector at `ζ̄` is the conjugate, and the two sectors
together give `C⁽⁶⁾_J(n) = 2(π/3)^{1/2}Re{−iζ^{−n}Σ_{j<J}[d⁻_j𝔅_j(−iV/18, n) + d⁺_j𝔅_j(iV/18, n)]}`.
The arc at `−1` and the three pieces outside are exponentially smaller.
-/

@[expose] public section

open Complex Real Set Filter Topology MeasureTheory Finset
open scoped Interval

noncomputable section

namespace MockTheta.N75

open MockTheta.V210 MockTheta.V215 MockTheta.N60 MockTheta.N71 MockTheta.N44

/-- `C⁽⁶⁾_J(n) = 2(π/3)^{1/2}·Re{−i·ζ^{−n}·Σ_{j<J}[d⁻_j𝔅_j(−iV/18, n) + d⁺_j𝔅_j(iV/18, n)]}`,
`ζ = e^{iπ/3}`, with `𝔅_j = N60.n60d_B`. -/
def n75_t_C6 (J n : ℕ) : ℝ :=
  2 * √(π / 3) * (-I * cexp (-(n * π * I / 3)) * ∑ j ∈ range J,
    (n75_t_dm j * n60d_B n75_b3_B6 n j + n75_t_dp j * n60d_B n75_t_Bp n j)).re

lemma n75_t_C6_eq (J n : ℕ) : n75_t_C6 J n = 2 * (cexp (-(n * π * I / 3)) *
    (((√π : ℝ) : ℂ) * (-I / √3) * ∑ j ∈ range J,
      (n75_t_dm j * n60d_B n75_b3_B6 n j + n75_t_dp j * n60d_B n75_t_Bp n j))).re := by
  rw [n75_t_C6, Real.sqrt_div' π (by norm_num : (0 : ℝ) ≤ 3)]
  have h3 : (√3 : ℝ) ≠ 0 := by positivity
  have e : ((√π / √3 : ℝ) : ℂ) * (-I * cexp (-(n * π * I / 3)) * ∑ j ∈ range J,
      (n75_t_dm j * n60d_B n75_b3_B6 n j + n75_t_dp j * n60d_B n75_t_Bp n j)) =
      cexp (-(n * π * I / 3)) * (((√π : ℝ) : ℂ) * (-I / √3) * ∑ j ∈ range J,
        (n75_t_dm j * n60d_B n75_b3_B6 n j + n75_t_dp j * n60d_B n75_t_Bp n j)) := by
    push_cast; ring
  rw [← e, Complex.re_ofReal_mul]; ring

set_option maxHeartbeats 3200000 in
/-- Theorem 234 for `J ≥ 1` at the scale `t₆^{J+1}e^{x}` (see `n75_t_T234`). -/
theorem n75_t_T234_t (p : ℕ → ℝ) (hp : n75_b3_coeff p n75_b1_P) (hL1 : n75_b1_L1) (J : ℕ)
    (hJ : 1 ≤ J) (S : ℝ) (hS20 : 20 ≤ S) (hS70 : S ≤ 70) : ∃ K : ℝ, ∃ N : ℕ, ∀ n : ℕ, N ≤ n →
      ‖((-2 * p n : ℝ) : ℂ) - n75_b2_A S n - (n75_t_C6 J n : ℂ)‖ ≤
        K * (n75_b2_t6 n ^ (J + 1) * Real.exp (n75_b2_x6 n)) := by
  obtain ⟨Cs, Ns, hsec⟩ := n75_t_sec6 hL1 J hJ
  obtain ⟨C₂, h₂⟩ := n75_b1_P279a
  obtain ⟨t₃, ht₃, C₃, h₃⟩ := n75_b1_P279b
  have hV := n71_f_Vpos
  have hVg := n71_f_V_ge
  have hπ3 := Real.pi_gt_three
  have hπ4 := Real.pi_lt_d2
  obtain ⟨hl1, hl2⟩ := n75_b3_sqrt15
  set δ : ℝ := (Vcl / 36 - 0.0275) / 2 with hδdef
  have hδ : 0 < δ := by simp only [δ]; linarith
  obtain ⟨ε, hε, hεs⟩ := n75_b3_small C₃ hδ
  obtain ⟨Ao, -, hAo⟩ := n75_t_absorb 0 J (e := Vcl / 36 + 0.0275 + δ)
    (by simp only [δ]; linarith)
  set k₂ := ⌈|C₂|⌉₊
  obtain ⟨Aa, -, hAa⟩ := n75_t_absorb k₂ J (e := Vcl / 36 + 0.02) (by linarith)
  obtain ⟨N₀, hN₀⟩ := n75_b3_t6_small (ε := min (min ε t₃) (1 / 1000)) (by positivity)
  refine ⟨2 * Cs + 6 * Ao + 25 * |C₂| * Aa, max Ns N₀, fun n hn ↦ ?_⟩
  obtain ⟨hn1, htε⟩ := hN₀ n (le_of_max_le_right hn)
  have hnNs : Ns ≤ n := le_of_max_le_left hn
  have ht := n75_b3_t6_pos hn1
  have hnt := n75_b1_nt6 hn1
  set t := n75_b2_t6 n with htdef
  have htε' : t ≤ ε := htε.trans ((min_le_left _ _).trans (min_le_left _ _))
  have ht3 : t ≤ t₃ := htε.trans ((min_le_left _ _).trans (min_le_right _ _))
  have htk : t ≤ 1 / 1000 := htε.trans (min_le_right _ _)
  have ht1 : t ≤ 1 := by linarith
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn1
  set X := t ^ (J + 1) * Real.exp (n75_b2_x6 n) with hX
  have hX0 : 0 < X := by positivity
  set l := √15 * t with hl
  have hl0 : 0 < l := by positivity
  have hlS : l ≤ S * t := by simp only [l]; nlinarith
  have hSt : S * t ≤ 70 * t := by nlinarith
  have h20 : 20 * t ≤ S * t := by nlinarith
  set g := n75_b3_gP t n with hgdef
  obtain ⟨hgc, hpn⟩ := n75_b3_cauchy hp ht (π / 3 - l) n
  have hgc' : Continuous g := hgc
  have hII := fun a b ↦ hgc'.intervalIntegrable (μ := volume) a b
  set a1 := π / 3 - l
  set a2 := π / 3 + l
  set a3 := π - S * t
  set a4 := π + S * t
  set a5 := 5 * π / 3 - l
  set a6 := 5 * π / 3 + l
  set Z1 := ∫ θ in a1..a2, g θ
  set O1 := ∫ θ in a2..a3, g θ
  set Ar := ∫ θ in a3..a4, g θ
  set O2 := ∫ θ in a4..a5, g θ
  set Z2 := ∫ θ in a5..a6, g θ
  set O3 := ∫ θ in a6..a1 + 2 * π, g θ
  have hsplit : ∫ θ in a1..a1 + 2 * π, g θ = Z1 + O1 + Ar + O2 + Z2 + O3 := by
    simp only [Z1, O1, Ar, O2, Z2, O3]
    rw [intervalIntegral.integral_add_adjacent_intervals (hII a1 a2) (hII a2 a3),
      intervalIntegral.integral_add_adjacent_intervals (hII a1 a3) (hII a3 a4),
      intervalIntegral.integral_add_adjacent_intervals (hII a1 a4) (hII a4 a5),
      intervalIntegral.integral_add_adjacent_intervals (hII a1 a5) (hII a5 a6),
      intervalIntegral.integral_add_adjacent_intervals (hII a1 a6) (hII a6 _)]
  have hpn' : ((p n : ℝ) : ℂ) = (2 * π : ℂ)⁻¹ * ∫ θ in a1..a1 + 2 * π, g θ := by
    rw [hpn]; congr 1; push_cast; ring
  rw [hsplit] at hpn'
  -- the sector at `ζ̄` is the conjugate of the sector at `ζ`
  have hZ2 : Z2 = starRingEnd ℂ Z1 := by
    have h := intervalIntegral.integral_comp_sub_left (a := a1) (b := a2) g (2 * π)
    simp only [g, n75_b3_gP_conj hp ht n, intervalIntegral.intervalIntegral_conj] at h
    rw [show 2 * π - a2 = a5 by simp only [a2, a5]; ring,
      show 2 * π - a1 = a6 by simp only [a1, a6]; ring] at h
    exact h.symm
  -- the sector at `ζ`
  set Q : ℝ → ℂ := fun σ ↦ -2 * n75_b1_P (n44_z6 * cexp (-n44_tau t σ)) *
    cexp (n * n44_tau t σ)
  set W := (2 * π : ℂ)⁻¹ * (-2 * Z1)
  have hW : W = cexp (-(n * π * I / 3)) * (((t / (2 * π) : ℝ) : ℂ) * ∫ σ in (-√15)..√15, Q σ) := by
    have h := intervalIntegral.integral_comp_sub_mul (a := -√15) (b := √15)
      (fun θ ↦ -2 * n75_b3_gP t n θ) ht.ne' (π / 3)
    simp only [n75_b3_gP_sec] at h
    rw [show π / 3 - t * √15 = a1 by simp only [a1, l]; ring,
      show π / 3 - t * -√15 = a2 by simp only [a2, l]; ring,
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
      Complex.real_smul] at h
    simp only [W, Z1, g, Q]
    have ht' : (t : ℂ) ≠ 0 := by exact_mod_cast ht.ne'
    have hπ' : (π : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
    have h2 : (-2 : ℂ) * ∫ θ in a1..a2, n75_b3_gP t n θ = t * (cexp (-(n * π * I / 3)) *
        ∫ σ in (-√15)..√15, -2 * n75_b1_P (n44_z6 * cexp (-n44_tau t σ)) *
          cexp (n * n44_tau t σ)) := by
      rw [h]; push_cast; field_simp
    rw [h2]; push_cast; field_simp
  have hPc : Continuous fun σ : ℝ ↦ n75_b1_P (n44_z6 * cexp (-n44_tau t σ)) := by
    have hc := hgc'.comp (by fun_prop : Continuous fun σ : ℝ ↦ π / 3 - t * σ)
    have hc2 : Continuous fun σ : ℝ ↦ cexp (-(n * ((t : ℂ) - ((π / 3 - t * σ : ℝ) : ℂ) * I))) := by
      fun_prop
    refine (hc.mul hc2).congr fun σ ↦ ?_
    simp only [Function.comp, Pi.mul_apply, g, n75_b3_gP]
    have e1 : cexp (-((t : ℂ) - ((π / 3 - t * σ : ℝ) : ℂ) * I)) =
        n44_z6 * cexp (-n44_tau t σ) := by
      rw [n44_z6, ← Complex.exp_add, n44_tau]; congr 1; push_cast; ring
    rw [e1, mul_assoc, ← Complex.exp_add, add_neg_cancel, Complex.exp_zero, mul_one]
  have hS := hsec n hnNs hPc
  set M0 := ((√π : ℝ) : ℂ) * (-I / √3) * ∑ j ∈ range J,
    (n75_t_dm j * n60d_B n75_b3_B6 n j + n75_t_dp j * n60d_B n75_t_Bp n j)
  have hWM : ‖W - cexp (-(n * π * I / 3)) * M0‖ ≤ Cs * X := by
    rw [hW, ← mul_sub, norm_mul, Complex.norm_exp]
    have : (-(n * π * I / 3) : ℂ).re = 0 := by simp
    rw [this, Real.exp_zero, one_mul]
    exact hS
  -- the arc at `q = −1`
  have hArc : ‖(2 * π : ℂ)⁻¹ * (-2 * Ar) - n75_b2_A S n‖ ≤ 25 * |C₂| * Aa * X := by
    set Vt : ℝ → ℂ := fun θ ↦ n60d_F t n θ + 2 * g θ
    have hFc := n60d_continuous_F ht n
    have hVc : Continuous Vt := hFc.add (continuous_const.mul hgc')
    have hA : n75_b2_A S n = (2 * π : ℂ)⁻¹ * ∫ θ in a3..a4, n60d_F t n θ := rfl
    have e : (2 * π : ℂ)⁻¹ * (-2 * Ar) - n75_b2_A S n = -((2 * π : ℂ)⁻¹ * ∫ θ in a3..a4, Vt θ) := by
      have hsum : ∫ θ in a3..a4, Vt θ = (∫ θ in a3..a4, n60d_F t n θ) + 2 * Ar := by
        simp only [Vt, Ar]
        rw [← intervalIntegral.integral_const_mul]
        exact intervalIntegral.integral_add (hFc.intervalIntegrable _ _)
          (((continuous_const (y := (2 : ℂ))).mul hgc').intervalIntegrable _ _)
      rw [hA, hsum]; ring
    rw [e, norm_neg]
    refine n75_b3_piece (by simp only [a3, a4]; nlinarith) (by simp only [a3, a4]; nlinarith)
      fun θ hθ ↦ ?_
    have hq : ‖cexp (-((t : ℂ) - θ * I))‖ < 1 := by
      rw [n75_b3_norm_q]; exact Real.exp_lt_one_iff.2 (by linarith)
    have hv : Vt θ = n75_b1_v1 (-cexp (-((t : ℂ) - θ * I))) * cexp (n * ((t : ℂ) - θ * I)) := by
      simp only [Vt, g, n75_b3_gP]
      rw [← n75_b3_F_eq ht n θ, hL1 _ hq]; ring
    rw [hv, norm_mul, n75_b3_norm_e, n75_b3_neg_q ht]
    have hσ : |(π - θ) / t| ≤ 70 := by
      rw [abs_div, abs_of_pos ht, div_le_iff₀ ht, abs_le]
      simp only [a3, a4] at hθ
      constructor <;> linarith [hθ.1, hθ.2]
    have hv2 := (h₂ t ((π - θ) / t) ht (by linarith) hσ).1
    have hE : Real.exp (0.02 / t) * Real.exp (n * t) = Real.exp ((Vcl / 36 + 0.02) / t) := by
      rw [← Real.exp_add, hnt]; congr 1; field_simp; ring
    have hk := n75_b3_rpowle (C := C₂) ht ht1
    have hAa' := hAa n hn1
    calc ‖n75_b1_v1 (cexp (-((t : ℂ) * (1 + ((π - θ) / t : ℝ) * I))))‖ * Real.exp (n * t)
        ≤ C₂ * t ^ (-C₂) * Real.exp (0.02 / t) * Real.exp (n * t) := by gcongr
      _ ≤ |C₂| * (1 / t) ^ k₂ * (Real.exp (0.02 / t) * Real.exp (n * t)) := by
          rw [← mul_assoc]
          refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right ?_ (by positivity))
            (by positivity)
          calc C₂ * t ^ (-C₂) ≤ |C₂| * t ^ (-C₂) :=
                mul_le_mul_of_nonneg_right (le_abs_self _) (Real.rpow_nonneg ht.le _)
            _ ≤ |C₂| * (1 / t) ^ k₂ := mul_le_mul_of_nonneg_left hk (abs_nonneg _)
      _ = |C₂| * ((1 / t) ^ k₂ * Real.exp ((Vcl / 36 + 0.02) / t)) := by rw [hE]; ring
      _ ≤ |C₂| * (Aa * X) := mul_le_mul_of_nonneg_left hAa' (abs_nonneg _)
      _ ≤ 25 * |C₂| * Aa * X := by
          have hAX : 0 ≤ Aa * X := le_trans (by positivity) hAa'
          have : 0 ≤ |C₂| * (Aa * X) := mul_nonneg (abs_nonneg _) hAX
          linarith
  -- the three pieces outside
  have hout : ∀ θ : ℝ, (∀ j : ℤ, 20 * t ≤ |θ - π - 2 * π * j|) →
      (∀ j : ℤ, √15 * t ≤ |θ - π / 3 - 2 * π * j|) →
      (∀ j : ℤ, √15 * t ≤ |θ + π / 3 - 2 * π * j|) → ‖-2 * g θ‖ ≤ 2 * (Ao * X) := by
    intro θ h1 h2 h3
    have hP := h₃ t θ ht ht3 h1 h2 h3
    have e : cexp (-((t : ℂ) - θ * I)) = cexp (-t + θ * I) := by congr 1; ring
    have hs := hεs t ht htε'
    have hAo' := hAo n hn1
    rw [pow_zero, one_mul] at hAo'
    simp only [g, n75_b3_gP]
    rw [norm_mul, norm_mul, n75_b3_norm_e, e, show ‖(-2 : ℂ)‖ = 2 by simp]
    suffices hb : ‖n75_b1_P (cexp (-t + θ * I))‖ * Real.exp (n * t) ≤ Ao * X by linarith
    calc ‖n75_b1_P (cexp (-t + θ * I))‖ * Real.exp (n * t)
        ≤ Real.exp (0.0275 / t + C₃ * (√t)⁻¹ * Real.log (1 / t)) * Real.exp (n * t) := by gcongr
      _ ≤ Real.exp ((Vcl / 36 + 0.0275 + δ) / t) := by
          rw [← Real.exp_add, hnt]; refine Real.exp_le_exp.2 ?_
          have e2 : (Vcl / 36 + 0.0275 + δ) / t = 0.0275 / t + δ / t + Vcl / (36 * t) := by
            field_simp; ring
          linarith
      _ ≤ Ao * X := hAo'
  have hO1 : ‖(2 * π : ℂ)⁻¹ * (-2 * O1)‖ ≤ 2 * (Ao * X) := by
    rw [← intervalIntegral.integral_const_mul]
    refine n75_b3_piece (by simp only [a2, a3, l]; nlinarith) (by simp only [a2, a3, l]; nlinarith)
      fun θ hθ ↦ hout θ ?_ ?_ ?_
    · exact n75_b3_dist _ _ (-1) (by push_cast; simp only [a2, l] at hθ; nlinarith [hθ.1])
        (by push_cast; simp only [a3] at hθ; nlinarith [hθ.2])
    · exact n75_b3_dist _ _ 0 (by push_cast; simp only [a2, l] at hθ; nlinarith [hθ.1])
        (by push_cast; simp only [a3] at hθ; nlinarith [hθ.2])
    · exact n75_b3_dist _ _ 0 (by push_cast; simp only [a2, l] at hθ; nlinarith [hθ.1])
        (by push_cast; simp only [a3] at hθ; nlinarith [hθ.2])
  have hO2 : ‖(2 * π : ℂ)⁻¹ * (-2 * O2)‖ ≤ 2 * (Ao * X) := by
    rw [← intervalIntegral.integral_const_mul]
    refine n75_b3_piece (by simp only [a4, a5, l]; nlinarith) (by simp only [a4, a5, l]; nlinarith)
      fun θ hθ ↦ hout θ ?_ ?_ ?_
    · exact n75_b3_dist _ _ 0 (by push_cast; simp only [a4] at hθ; nlinarith [hθ.1])
        (by push_cast; simp only [a5, l] at hθ; nlinarith [hθ.2])
    · exact n75_b3_dist _ _ 0 (by push_cast; simp only [a4] at hθ; nlinarith [hθ.1])
        (by push_cast; simp only [a5, l] at hθ; nlinarith [hθ.2])
    · exact n75_b3_dist _ _ 0 (by push_cast; simp only [a4] at hθ; nlinarith [hθ.1])
        (by push_cast; simp only [a5, l] at hθ; nlinarith [hθ.2])
  have hO3 : ‖(2 * π : ℂ)⁻¹ * (-2 * O3)‖ ≤ 2 * (Ao * X) := by
    rw [← intervalIntegral.integral_const_mul]
    refine n75_b3_piece (by simp only [a6, a1, l]; nlinarith) (by simp only [a6, a1, l]; nlinarith)
      fun θ hθ ↦ hout θ ?_ ?_ ?_
    · exact n75_b3_dist _ _ 0 (by push_cast; simp only [a6, l] at hθ; nlinarith [hθ.1])
        (by push_cast; simp only [a1, l] at hθ; nlinarith [hθ.2])
    · exact n75_b3_dist _ _ 0 (by push_cast; simp only [a6, l] at hθ; nlinarith [hθ.1])
        (by push_cast; simp only [a1, l] at hθ; nlinarith [hθ.2])
    · exact n75_b3_dist _ _ 1 (by push_cast; simp only [a6, l] at hθ; nlinarith [hθ.1])
        (by push_cast; simp only [a1, l] at hθ; nlinarith [hθ.2])
  -- assembling
  have hpn2 : ((-2 * p n : ℝ) : ℂ) = (W + starRingEnd ℂ W) + (2 * π : ℂ)⁻¹ * (-2 * Ar) +
      ((2 * π : ℂ)⁻¹ * (-2 * O1) + (2 * π : ℂ)⁻¹ * (-2 * O2) + (2 * π : ℂ)⁻¹ * (-2 * O3)) := by
    have hcW : starRingEnd ℂ W = (2 * π : ℂ)⁻¹ * (-2 * Z2) := by
      simp only [W, hZ2, map_mul, map_inv₀, map_neg, map_ofNat, Complex.conj_ofReal]
    rw [hcW]; simp only [W]
    rw [show ((-2 * p n : ℝ) : ℂ) = -2 * ((p n : ℝ) : ℂ) by push_cast; ring, hpn']; ring
  have hWW : W + starRingEnd ℂ W = ((2 * W.re : ℝ) : ℂ) := by
    rw [Complex.add_conj]
  have hre : |2 * W.re - n75_t_C6 J n| ≤ 2 * (Cs * X) := by
    set m := cexp (-(n * π * I / 3)) * M0
    have e : 2 * W.re - n75_t_C6 J n = 2 * (W - m).re := by
      rw [n75_t_C6_eq, Complex.sub_re]; ring
    rw [e, abs_mul, abs_two]
    gcongr
    exact (Complex.abs_re_le_norm _).trans hWM
  rw [hpn2, hWW]
  calc ‖((2 * W.re : ℝ) : ℂ) + (2 * π : ℂ)⁻¹ * (-2 * Ar) +
        ((2 * π : ℂ)⁻¹ * (-2 * O1) + (2 * π : ℂ)⁻¹ * (-2 * O2) + (2 * π : ℂ)⁻¹ * (-2 * O3)) -
        n75_b2_A S n - (n75_t_C6 J n : ℂ)‖
      = ‖(((2 * W.re - n75_t_C6 J n : ℝ)) : ℂ) + ((2 * π : ℂ)⁻¹ * (-2 * Ar) - n75_b2_A S n) +
        ((2 * π : ℂ)⁻¹ * (-2 * O1) + (2 * π : ℂ)⁻¹ * (-2 * O2) +
          (2 * π : ℂ)⁻¹ * (-2 * O3))‖ := by congr 1; push_cast; ring
    _ ≤ |2 * W.re - n75_t_C6 J n| + ‖(2 * π : ℂ)⁻¹ * (-2 * Ar) - n75_b2_A S n‖ +
        (‖(2 * π : ℂ)⁻¹ * (-2 * O1)‖ + ‖(2 * π : ℂ)⁻¹ * (-2 * O2)‖ +
          ‖(2 * π : ℂ)⁻¹ * (-2 * O3)‖) := by
        refine (norm_add_le _ _).trans (add_le_add ((norm_add_le _ _).trans (add_le_add
          (le_of_eq (by rw [Complex.norm_real, Real.norm_eq_abs])) le_rfl)) ?_)
        exact (norm_add_le _ _).trans (add_le_add (norm_add_le _ _) le_rfl)
    _ ≤ 2 * (Cs * X) + 25 * |C₂| * Aa * X +
        (2 * (Ao * X) + 2 * (Ao * X) + 2 * (Ao * X)) := by
        gcongr
    _ = (2 * Cs + 6 * Ao + 25 * |C₂| * Aa) * X := by ring

/-- `t₆^{J+1} = (√V/6)^{J+1}·n^{−(J+1)/2}`. -/
lemma n75_t_t6_pow {n : ℕ} (hn : 1 ≤ n) (J : ℕ) :
    n75_b2_t6 n ^ (J + 1) = (√Vcl / 6) ^ (J + 1) * ((√(n : ℝ))⁻¹) ^ (J + 1) := by
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  rw [← mul_pow]
  congr 1
  rw [n75_b2_t6, Real.sqrt_div' _ (by positivity), Real.sqrt_mul (by norm_num),
    show (36 : ℝ) = 6 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  field_simp

/-- **Theorem 234** of v221, given (L1): for every fixed `J ≥ 1` and `20 ≤ Σ ≤ 70`,
`−2p(n) = 𝔄_Σ(n) + C⁽⁶⁾_J(n) + O(n^{−(J+1)/2}e^{√(Vn)/3})`; for `J = 1`,
`−2p(n) = 𝔄_Σ(n) + S₆(n) + O(n^{−1}e^{√(Vn)/3})`.

Scope: `p` is the sequence of coefficients of `P` (`n75_b3_coeff p n75_b1_P`); (L1)
`θ₄𝒪 = v₁(−q) − 2P` is the hypothesis `n75_b1_L1` (literature); `𝔄_Σ(n)` is the complex integral
`n75_b2_A`, so the statement is about the norm of the complex difference; `𝔅_j(A, n)` is the series
`N60.n60d_B` (equal to `(A/n)^{(2j+1)/4}I_{−j−1/2}(2√(An))`), `d^±_j` those of Theorem 229 of v216
(`n75_t_dp`, `n75_t_dm`); the case `J = 1` is `n75_b3_T234` (`N75.n75_b2_T234`). The inputs
Theorem 229, Lemmas P265, P274, P277–P280 are the formalised ones.
[formalises: v221 Theorem 234 (given L1)] -/
theorem n75_t_T234 (p : ℕ → ℝ) (hp : n75_b3_coeff p n75_b1_P) (hL1 : n75_b1_L1) :
    (∀ J : ℕ, 1 ≤ J → ∀ S : ℝ, 20 ≤ S → S ≤ 70 → ∃ K : ℝ, ∃ N : ℕ, ∀ n : ℕ, N ≤ n →
      ‖((-2 * p n : ℝ) : ℂ) - n75_b2_A S n - (n75_t_C6 J n : ℂ)‖ ≤
        K * (((√(n : ℝ))⁻¹) ^ (J + 1) * Real.exp (n75_b2_x6 n))) ∧
    n75_b2_T234 p := by
  refine ⟨fun J hJ S hS20 hS70 ↦ ?_, n75_b3_T234 p hp hL1⟩
  obtain ⟨K, N, hK⟩ := n75_t_T234_t p hp hL1 J hJ S hS20 hS70
  refine ⟨K * (√Vcl / 6) ^ (J + 1), max N 1, fun n hn ↦ ?_⟩
  have hn1 : 1 ≤ n := le_of_max_le_right hn
  refine (hK n (le_of_max_le_left hn)).trans (le_of_eq ?_)
  rw [n75_t_t6_pow hn1]; ring

end MockTheta.N75
