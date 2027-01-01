module

public import MockTheta.N77AA3Side
import Mathlib.Tactic

/-!
# v284 Theorem 327 (a): the bilateral series at a generic point `|α| < ½`

`B(z; ζe^{−t}) = (2π/(m²tβ))^{1/2}e^{V_α(X*)/(m²t)}(𝔤(y)A(h/m; z) + O(t))`, hence exact
exponential decay at the rate `Φ*(|α|)/(m²t)` on `a₀ < |α| < ½`.

Proof: `B = I₀ + I₊ + I₋` (`n77_aa3_decomp` at the height `y*`), `I₀` by
`n77_aa3_line_laplace`, and `|I_±| ≤ Ke^{−π²/(3T)}√(8π/T)` (`n77_aa3_sides`), which is
`O(t)` relative to the main term since `Φ*(|α|) > −π²/3` (Lemma P302 (b) of v231).
-/

@[expose] public section

open Complex Finset Set Filter Topology MeasureTheory intervalIntegral
open scoped Real Interval

noncomputable section

namespace MockTheta.N77

open MockTheta.V231 MockTheta.V189 MockTheta.Z8 MockTheta.Z10 MockTheta.N76 MockTheta.N44
  MockTheta.N9 MockTheta.Z2

/-- `T⁻¹(2πT/β)^{1/2} = (2π/(Tβ))^{1/2}`. -/
lemma n77_aa3_pref_eq {T : ℝ} (hT : 0 < T) {β : ℂ} (hβ : β ≠ 0) :
    ((T : ℝ) : ℂ)⁻¹ * (2 * π * ((T : ℝ) : ℂ) / β) ^ (1 / 2 : ℂ) =
      (2 * π / (((T : ℝ) : ℂ) * β)) ^ (1 / 2 : ℂ) := by
  have hπβ : 2 * π / β ≠ 0 := div_ne_zero (by simp [Real.pi_ne_zero]) hβ
  have e1 : (2 * π * ((T : ℝ) : ℂ) / β) = ((T : ℝ) : ℂ) * (2 * π / β) := by ring
  have e2 : 2 * π / (((T : ℝ) : ℂ) * β) = ((T⁻¹ : ℝ) : ℂ) * (2 * π / β) := by
    push_cast; field_simp
  rw [e1, e2, z10_cpow_half_mul hT hπβ, z10_cpow_half_mul (inv_pos.2 hT) hπβ, ← mul_assoc]
  congr 1
  rw [Real.sqrt_inv]; push_cast
  have : (√T : ℂ) ≠ 0 := by exact_mod_cast (Real.sqrt_pos.2 hT).ne'
  have h2 : ((T : ℝ) : ℂ) = (√T : ℂ) ^ 2 := by
    rw [← ofReal_pow, Real.sq_sqrt hT.le]
  rw [h2]; field_simp

/-- `Re V_α(X*) = Φ*(|α|) > −π²/3` for `|α| < ½`. -/
lemma n77_aa3_Phi_gt {α : ℝ} (hα : |α| < 1 / 2) {w : ℂ}
    (hw : w ^ 2 + w = cexp (-(2 * π * I * α))) (hw1 : ‖w‖ < 1) :
    (z10_V α (z10_Xs w)).re = n44_Phi |α| ∧ -(π ^ 2 / 3) < (z10_V α (z10_Xs w)).re := by
  have h1 : (z10_V α (z10_Xs w)).re = n44_Phi |α| := by
    rw [z10_Phi_eq hα hw hw1, z10_Phi_abs hα, n44_Phi_of_lt hα]
  refine ⟨h1, ?_⟩
  rw [h1, ← n44_Phi_half]
  exact n44_Phi_anti ⟨abs_nonneg α, hα.le⟩ ⟨by norm_num, le_rfl⟩ hα

set_option maxHeartbeats 1000000 in
-- the three integrals are assembled in one context
/-- **Theorem 327 (a)** with `ζ` a primitive `m`-th root of unity and `z^m = e^{2πiα}`. -/
theorem n77_aa3_T327a_aux {m : ℕ} (hodd : Odd m) {ζ : ℂ} (hζ : IsPrimitiveRoot ζ m) {α : ℝ}
    (hα : |α| < 1 / 2) {w : ℂ} (hw : w ^ 2 + w = cexp (-(2 * π * I * α))) (hw1 : ‖w‖ < 1)
    {z : ℂ} (hz : ‖z‖ = 1) (hzm : z ^ m = cexp (2 * π * I * α)) :
    ∃ C t₀ : ℝ, 0 < t₀ ∧ ∀ t : ℝ, 0 < t → t ≤ t₀ → ∃ e : ℂ, ‖e‖ ≤ C * t ∧
      Fz z (ζ * cexp (-(t : ℂ))) + 1 / (2 * z) * n9_f1z z (ζ * cexp (-(t : ℂ))) =
        (2 * π / ((m : ℂ) ^ 2 * t * ((1 + 2 * w) / (1 + w)))) ^ (1 / 2 : ℂ) *
          cexp (z10_V α (z10_Xs w) / ((m : ℂ) ^ 2 * t)) *
          (zf_g m ζ (cexp (-z10_Xs w / m)) * zf_Wc m ζ z (cexp (-z10_Xs w / m)) 0 + e) := by
  have hm := hodd.pos
  have hm' : (0 : ℝ) < m := by exact_mod_cast hm
  have hπ := Real.pi_pos
  obtain ⟨hs0, -, hy3, -, -, -⟩ := z10_Xs_facts hα hw hw1
  obtain ⟨-, hΦgt⟩ := n77_aa3_Phi_gt hα hw hw1
  set Xs := z10_Xs w with hXsd
  have hU1 : z8_U1 Xs = -(2 * π * I * α) := z10_U1_Xs hα hw hw1
  have hy : |Xs.im| ≤ 2 * π / 3 := hy3.le
  have hβ : -z8_U2 Xs = (1 + 2 * w) / (1 + w) := by rw [z10_U2_Xs hα hw hw1, neg_neg]
  have hβre := n77_aa3_beta_re hy
  rw [hβ] at hβre
  set β := (1 + 2 * w) / (1 + w) with hβd
  have hβ0 : β ≠ 0 := fun h ↦ by rw [h, zero_re] at hβre; linarith
  have hβn : 0 < ‖β‖ := norm_pos_iff.2 hβ0
  obtain ⟨C₀, t₁, ht₁, hL⟩ := n77_aa3_line_laplace hodd hζ hU1 hy hz
  obtain ⟨t₂, ht₂, hdec⟩ := n77_aa3_decomp hodd hζ
  obtain ⟨K, t₃, hK, ht₃, hside⟩ := n77_aa3_sides hodd hζ
  set Φ := (z10_V α Xs).re with hΦd
  set g := Φ + π ^ 2 / 3 with hgd
  have hg : 0 < g := by rw [hgd]; linarith
  have hα2 := abs_lt.1 hα
  refine ⟨(|C₀| + 8 * (2 * K) * √‖β‖ / g ^ 2) * (m : ℝ) ^ 2,
    min (min t₁ t₂) (min t₃ (1 / (m : ℝ) ^ 2)),
    lt_min (lt_min ht₁ ht₂) (lt_min ht₃ (by positivity)), fun t ht htt ↦ ?_⟩
  have ht1 : t ≤ t₁ := htt.trans ((min_le_left _ _).trans (min_le_left _ _))
  have ht2 : t ≤ t₂ := htt.trans ((min_le_left _ _).trans (min_le_right _ _))
  have ht3 : t ≤ t₃ := htt.trans ((min_le_right _ _).trans (min_le_left _ _))
  have ht4 : t ≤ 1 / (m : ℝ) ^ 2 := htt.trans ((min_le_right _ _).trans (min_le_right _ _))
  set T := (m : ℝ) ^ 2 * t with hTd
  have hT : 0 < T := by positivity
  have hT1 : T ≤ 1 := by rw [le_div_iff₀ (by positivity)] at ht4; rw [hTd]; linarith
  have hTc : (m : ℂ) ^ 2 * (t : ℂ) = ((T : ℝ) : ℂ) := by rw [hTd]; push_cast; ring
  obtain ⟨e₀, he₀, hI₀⟩ := hL t ht ht1
  have hD := hdec t ht ht2 z hz α hzm Xs.im hy
  obtain ⟨hP, hM, -⟩ := hside t ht ht3 hT1 z hz α
  rw [hβ] at hI₀
  rw [hI₀] at hD
  set P := ((T : ℝ) : ℂ)⁻¹ * (2 * π * ((T : ℝ) : ℂ) / β) ^ (1 / 2 : ℂ) *
    cexp (z10_V α Xs / ((T : ℝ) : ℂ)) with hPd
  have hPn : ‖P‖ = T⁻¹ * √(2 * π * T / ‖β‖) * Real.exp (Φ / T) := n77_aa3_norm_pref hT hβ0 _
  have hP0 : P ≠ 0 := by
    intro h0; rw [h0, norm_zero] at hPn
    have : 0 < T⁻¹ * √(2 * π * T / ‖β‖) * Real.exp (Φ / T) := by
      have := Real.sqrt_pos.2 (show 0 < 2 * π * T / ‖β‖ by positivity)
      positivity
    linarith
  set Ip := ∫ x : ℝ, n77_aa3_F m ζ t z α (x + ((2 * π / 3 / T : ℝ) : ℂ) * I) *
    (cexp (2 * π * I * ((x : ℂ) + ((2 * π / 3 / T : ℝ) : ℂ) * I)) /
      (1 - cexp (2 * π * I * ((x : ℂ) + ((2 * π / 3 / T : ℝ) : ℂ) * I))))
  set Im := ∫ x : ℝ, n77_aa3_F m ζ t z α (x + ((-(2 * π / 3 / T)) : ℝ) * I) *
    (cexp (-(2 * π * I * ((x : ℂ) + ((-(2 * π / 3 / T)) : ℝ) * I))) /
      (1 - cexp (-(2 * π * I * ((x : ℂ) + ((-(2 * π / 3 / T)) : ℝ) * I)))))
  have hR : ‖Ip + Im‖ ≤ 2 * K * Real.exp ((Φ - g) / T) * √(8 * π / T) := by
    refine (norm_add_le _ _).trans ?_
    have hc : (Φ - g) / T = -(π ^ 2 / 3) / T := by rw [hgd]; ring_nf
    have h1 : K * Real.exp ((-(π ^ 2 / 3) - 4 * π ^ 2 / 3 * (1 / 2 + α)) / T) *
        √(8 * π / T) ≤ K * Real.exp ((Φ - g) / T) * √(8 * π / T) := by
      rw [hc]; gcongr; nlinarith
    have h2 : K * Real.exp ((-(π ^ 2 / 3) - 4 * π ^ 2 / 3 * (1 / 2 - α)) / T) *
        √(8 * π / T) ≤ K * Real.exp ((Φ - g) / T) * √(8 * π / T) := by
      rw [hc]; gcongr; nlinarith
    linarith [hP.trans h1, hM.trans h2]
  have hRP := n77_aa3_ratio hT hT1 hg hβn (by positivity : (0 : ℝ) ≤ 2 * K) hR
  rw [← hPn] at hRP
  refine ⟨e₀ + (Ip + Im) / P, ?_, ?_⟩
  · refine (norm_add_le _ _).trans ?_
    rw [norm_div]
    have h1 : ‖e₀‖ ≤ |C₀| * T := he₀.trans (by gcongr; exact le_abs_self _)
    have : (|C₀| + 8 * (2 * K) * √‖β‖ / g ^ 2) * (m : ℝ) ^ 2 * t =
        |C₀| * T + 8 * (2 * K) * √‖β‖ / g ^ 2 * T := by rw [hTd]; ring
    rw [this]; linarith
  · rw [hD, hTc, ← n77_aa3_pref_eq hT hβ0, ← z10_sum_a hodd hζ z hs0 (by linarith)]
    change P * (z10_aS m ζ z Xs 0 + e₀) + Ip + Im = _
    have e3 : z10_aS m ζ z Xs 0 = ∑ r ∈ range m, z ^ r * z8_a m ζ r Xs := by
      simp [z10_aS]
    have hfin : P * (z10_aS m ζ z Xs 0 + e₀) + Ip + Im =
        P * (z10_aS m ζ z Xs 0 + (e₀ + (Ip + Im) / P)) := by
      rw [mul_add P _ (e₀ + _), mul_add P e₀, mul_div_cancel₀ _ hP0, mul_add]; ring
    rw [hfin, e3, hPd]

end MockTheta.N77
