module

public import MockTheta.N77RM102
public import MockTheta.Z10Thm241c
public import MockTheta.N76CCor109Z
import Mathlib.Tactic

/-!
# v254 Observation M102 (2) for `F` without the condition `c_X(a) ≠ 0` for `X ≤ 501`

`N77RM102.n77_rr_m102` proves part 2 of Observation M102 for `F` under `c_X(a) ≠ 0` or `z = ζ`.
The growth of `F` in the sector `|θ| < θ_c` is also v231 Theorem 241 (b) at `h = 1`
(`Z10.theorem241_b_text`), whose only condition is that the amplitude `A(1/X; z)` does not vanish.
By v234 Observation M97 (a) (`N76.n76_cm97`: proved for odd `X ≤ 501`, odd prime powers and
`5pᵃ`, `3pᵃ`, `p ≥ 7`) the only zero of `A(1/X; z)` on `|z| = 1` (with `|w| < 1`) is `z = ζ`,
where `n77_rr_m102_zeta` applies. So part 2 holds for `F` for these `X` and every `a`.

The two thresholds agree: `σ(θ) = Φ*(θ/2π)/2` for `0 ≤ θ < π` (`n77_j8_sigma_eq`), with `σ` of
v257 Lemma P347 (`n50_p347_sigma`) and `Φ*` of v231 (`z10_Phi`), since `S_θ(X/2) = V_α(X)/2`
at `θ = 2πα` and the saddle `Y₊(θ)` is `1/w` (`X* = −log w = log Y₊`); so `θ_c = 2π·a₀`.
-/

@[expose] public section

open Complex Set Filter Topology
open scoped Real

noncomputable section

namespace MockTheta.N77

open MockTheta.N21 MockTheta.N45 MockTheta.N47 MockTheta.N50 MockTheta.N53 MockTheta.N56
  MockTheta.N59 MockTheta.N76 MockTheta.V231 MockTheta.V189 MockTheta.Z2 MockTheta.Z8
  MockTheta.Z10

/-- `S_θ(X/2) = V_{θ/2π}(X)/2`. -/
lemma n77_j8_S_eq_V (θ : ℝ) (X : ℂ) :
    n50_p348_S θ (X / 2) = z10_V (θ / (2 * π)) X / 2 := by
  have hpi : (π : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
  unfold n50_p348_S z10_V z8_U
  rw [show -2 * (X / 2) = -X by ring]
  push_cast
  field_simp
  ring

/-- **The two thresholds agree**: `σ(θ) = Φ*(θ/2π)/2` for `0 ≤ θ < π`. -/
theorem n77_j8_sigma_eq {θ : ℝ} (h0 : 0 ≤ θ) (hπ : θ < π) :
    n50_p347_sigma θ = z10_Phi (θ / (2 * π)) / 2 := by
  have hpi := Real.pi_pos
  have hθ : |θ| ≤ π := abs_le.2 ⟨by linarith, hπ.le⟩
  obtain ⟨hY0, -, harg, -, -⟩ := n50_p347_arg h0 hπ.le
  have hα : |θ / (2 * π)| < 1 / 2 := by
    rw [abs_of_nonneg (by positivity), div_lt_iff₀ (by positivity)]; linarith
  set Y := n45_Yp θ
  have hn1 : 1 < ‖Y‖ := lt_of_le_of_ne (n45_one_le_norm_Yp θ hθ)
    (fun h ↦ by have := n45_norm_Yp_eq_one h0 hπ.le h.symm; linarith)
  have hw : Y⁻¹ ^ 2 + Y⁻¹ = cexp (-(2 * π * I * ((θ / (2 * π) : ℝ) : ℂ))) := by
    have hsq := n45_Yp_sq θ
    have he : cexp (-(2 * π * I * ((θ / (2 * π) : ℝ) : ℂ))) = (cexp (θ * I))⁻¹ := by
      rw [← Complex.exp_neg]; congr 1; push_cast
      field_simp
    rw [he]
    have hE : cexp (θ * I) ≠ 0 := Complex.exp_ne_zero _
    field_simp
    linear_combination (-1 : ℂ) * hsq
  have hw1 : ‖Y⁻¹‖ < 1 := by rw [norm_inv]; exact inv_lt_one_of_one_lt₀ hn1
  have hXs : z10_Xs Y⁻¹ = Complex.log Y := by
    rw [z10_Xs, Complex.log_inv _ (by linarith : arg Y ≠ π)]; ring
  have h := z10_Phi_eq hα hw hw1
  rw [hXs] at h
  have hS := n77_j8_S_eq_V θ (Complex.log Y)
  simp only [n50_p347_sigma, n50_p347_up]
  change (n50_p348_S θ (Complex.log Y / 2)).re = _
  rw [hS, Complex.div_ofNat_re, h]

/-- `|θ| < θ_c` gives `|α| < a₀` for `θ = 2πα`, `|α| ≤ ½`. -/
lemma n77_j8_alpha_lt {α : ℝ} (_hα : |α| ≤ 1 / 2) (hθ : |2 * π * α| < n53_h_thetac) :
    |α| < z10_a0 := by
  have hpi := Real.pi_pos
  obtain ⟨⟨hc0, hcπ⟩, -, hpos, -⟩ := n53_h_thetac_spec
  have habs : |2 * π * α| = 2 * π * |α| := by rw [abs_mul, abs_of_pos (by positivity)]
  rw [habs] at hθ
  have hlt : 2 * π * |α| < π := hθ.trans hcπ
  have hs := hpos (2 * π * |α|) ⟨by positivity, hlt.le⟩ hθ
  rw [n77_j8_sigma_eq (by positivity) hlt] at hs
  have hα2 : |2 * π * |α| / (2 * π)| < 1 / 2 := by
    rw [mul_div_cancel_left₀ _ (by positivity), abs_abs]
    nlinarith
  have := ((z10_Phi_sign hα2).1).1 (by linarith)
  rwa [mul_div_cancel_left₀ _ (by positivity), abs_abs] at this

/-- `θ = arg z^X = 2πα` with `α = X·a − N ∈ (−½, ½]`, `N = ⌈X·a − ½⌉`. -/
lemma n77_j8_theta_eq (X : ℕ) (a : ℝ) :
    -(1 / 2) < X * a - ⌈X * a - 1 / 2⌉ ∧ X * a - ⌈X * a - 1 / 2⌉ ≤ 1 / 2 ∧
      n59_th X a = 2 * π * (X * a - ⌈X * a - 1 / 2⌉) := by
  have h1 := Int.le_ceil (X * a - 1 / 2)
  have h2 := Int.ceil_lt_add_one (X * a - 1 / 2)
  refine ⟨by linarith, by linarith, ?_⟩
  have hpi := Real.pi_pos
  unfold n59_th
  rw [← Complex.exp_nat_mul]
  have e : (X : ℂ) * (2 * π * I * (a : ℂ)) =
      ((2 * π * (X * a - ⌈X * a - 1 / 2⌉) : ℝ) : ℂ) * I +
        ((⌈X * a - 1 / 2⌉ : ℤ) : ℂ) * (2 * π * I) := by push_cast; ring
  rw [e, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]
  exact n50_p347_arg_exp (by nlinarith) (by nlinarith)

/-- **Growth of `F` in the sector `|θ| < θ_c`**, for odd `X ≤ 501` or `X` in the class of v246
Theorems 267, 268 (`n76_cm97_cls`), and every `a`. -/
theorem n77_j8_m102_F {X : ℕ} (hX : Odd X) (hcls : X ≤ 501 ∨ n76_cm97_cls X) (a : ℝ)
    (hθ : |n59_th X a| < n53_h_thetac) :
    ∃ c : ℝ, 0 < c ∧ ∀ᶠ s in 𝓝[>] (0 : ℝ), Real.exp (c / s) ≤ ‖n59_F X a s‖ := by
  set z := cexp (2 * π * I * a) with hzd
  by_cases hzζ : z = n47_q0 X
  · exact n77_rr_m102_zeta hX hzζ
  have hpi := Real.pi_pos
  have hXpos := hX.pos
  have hXr : (0 : ℝ) < X := by exact_mod_cast hXpos
  obtain ⟨hα1, hα2, hth⟩ := n77_j8_theta_eq X a
  set N : ℤ := ⌈X * a - 1 / 2⌉
  set α : ℝ := X * a - N with hαd
  have hαabs : |α| ≤ 1 / 2 := abs_le.2 ⟨by linarith, hα2⟩
  rw [hth] at hθ
  have hαa := n77_j8_alpha_lt hαabs hθ
  obtain ⟨ha0, ha1, -⟩ := z10_a0_spec
  have hα12 : |α| < 1 / 2 := by linarith
  obtain ⟨hw, hw1⟩ := z10_wα_spec hα12
  set w := z10_wα α
  have hζ : n47_q0 X = cexp (2 * Real.pi * Complex.I * (((1 : ℕ) : ℂ) / (X : ℂ))) := by
    unfold n47_q0; congr 1; push_cast; ring
  have hcop : (1 : ℕ).Coprime X := Nat.coprime_one_left X
  -- the amplitude `A(1/X; z) ≠ 0`
  have hw0 : w ≠ 0 := by
    intro h; rw [h] at hw; simp at hw; exact Complex.exp_ne_zero _ hw.symm
  have hzX : z ^ X = cexp (2 * π * I * α) := by
    rw [hzd, ← Complex.exp_nat_mul, hαd]
    have e : (X : ℂ) * (2 * π * I * (a : ℂ)) =
        2 * π * I * (((X * a - N : ℝ)) : ℂ) + (N : ℂ) * (2 * π * I) := by push_cast; ring
    rw [e, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]
  have hwz : w ^ 2 + w = (z ^ X)⁻¹ := by rw [hw, hzX, Complex.exp_neg]
  have hXc : (X : ℂ) ≠ 0 := by exact_mod_cast hXpos.ne'
  have hy : cexp (-z10_Xs w / X) ^ X = w := by
    rw [← Complex.exp_nat_mul, z10_Xs, show (X : ℂ) * (-(-Complex.log w) / X) = Complex.log w by
      field_simp, Complex.exp_log hw0]
  have hz1 : ‖z‖ = 1 := by
    rw [hzd, show 2 * π * I * (a : ℂ) = ((2 * π * a : ℝ) : ℂ) * I by push_cast; ring]
    exact Complex.norm_exp_ofReal_mul_I _
  have hA : zf_Wc X (n47_q0 X) z (cexp (-z10_Xs w / X)) 0 ≠ 0 := by
    rcases Nat.lt_or_ge X 3 with h3 | h3
    · have hX1 : X = 1 := by obtain ⟨k, hk⟩ := hX; omega
      subst hX1; simp [zf_Wc, zf_cc]
    have hc : n76_cm97_cls X ∨ (3 ≤ X ∧ X ≤ 501) := by
      rcases hcls with h | h
      · exact Or.inr ⟨h3, h⟩
      · exact Or.inl h
    intro h0
    have := ((n76_cm97.1 hX hc hcop hζ hz1 hwz hy hw1).1 h0).2
    rcases this with ⟨-, h⟩ | ⟨hz, -⟩
    · simp at h
    · exact hzζ hz
  -- Theorem 241 (b)
  obtain ⟨-, hre, hgrow, -, -⟩ := theorem241_b_text hX hcop hζ (a := a) (N := N) hα1 hα2
  obtain ⟨C, t₀, ht₀, hb⟩ := hgrow hαa w hw hw1 hA
  have hRe := hre w hw hw1
  set Φ := z10_Phi |α|
  have hΦ : 0 < Φ :=
    ((z10_Phi_sign (α := |α|) (by rwa [abs_abs])).1).2 (by rwa [abs_abs])
  set L := Real.log (z10_cL X (n47_q0 X) z w)
  set K := |L| + |C| * t₀ + 1
  have hK : 0 < K := by positivity
  refine ⟨Φ / (2 * X ^ 2), by positivity, ?_⟩
  have hδ : 0 < min (min t₀ 1) (Φ / (2 * X ^ 2 * K)) := by
    refine lt_min (lt_min ht₀ one_pos) (by positivity)
  filter_upwards [Ioc_mem_nhdsGT hδ] with s hs
  obtain ⟨hs0, hs1⟩ := hs
  have hst : s ≤ t₀ := hs1.trans ((min_le_left _ _).trans (min_le_left _ _))
  have hs1' : s ≤ 1 := hs1.trans ((min_le_left _ _).trans (min_le_right _ _))
  have hsK : s ≤ Φ / (2 * X ^ 2 * K) := hs1.trans (min_le_right _ _)
  have h := (hb s hs0 hst).2
  rw [hRe] at h
  have hF : n59_F X a s = Fz z (n47_q0 X * cexp (-(s : ℂ))) := n77_rr_F_eq X a s
  have hlog0 : 0 ≤ 1 / 2 * Real.log (1 / s) := by
    have : 0 ≤ Real.log (1 / s) := Real.log_nonneg (by rw [le_div_iff₀ hs0]; linarith)
    positivity
  have hCt : |C * s| ≤ |C| * t₀ := by
    rw [abs_mul, abs_of_pos hs0]; gcongr
  -- `log‖F‖ ≥ Φ/(X²s) − K ≥ Φ/(2X²s)`
  have hmain : Φ / (2 * X ^ 2) / s ≤ Real.log ‖n59_F X a s‖ := by
    rw [hF]
    have h1 := (abs_le.1 h).1
    have hL := neg_abs_le L
    have hC := (abs_le.1 hCt).2
    have hKs : K ≤ Φ / (2 * X ^ 2) / s := by
      rw [le_div_iff₀ hs0, le_div_iff₀ (by positivity)]
      rw [le_div_iff₀ (by positivity)] at hsK
      calc K * s * (2 * X ^ 2) = s * (2 * X ^ 2 * K) := by ring
        _ ≤ Φ := hsK
    have hsplit : Φ / ((X : ℝ) ^ 2 * s) = 2 * (Φ / (2 * X ^ 2) / s) := by
      field_simp
    have hle : C * s ≤ |C| * t₀ := (le_abs_self _).trans hCt
    rw [hsplit] at h1
    linarith
  have hpos : 0 < ‖n59_F X a s‖ := by
    rcases (norm_nonneg (n59_F X a s)).lt_or_eq with h | h
    · exact h
    · rw [← h, Real.log_zero] at hmain
      have : 0 < Φ / (2 * X ^ 2) / s := by positivity
      linarith
  calc Real.exp (Φ / (2 * X ^ 2) / s) ≤ Real.exp (Real.log ‖n59_F X a s‖) :=
        Real.exp_le_exp.2 hmain
    _ = ‖n59_F X a s‖ := Real.exp_log hpos

/-- **v254 Observation M102** with part 2 for `F` under `c_X(a) ≠ 0`, `z = ζ`, `X ≤ 501` or `X`
in the class of v246 Theorems 267, 268: the statement of `N77.n77_rr_m102`, with the growth of
`F` in `|θ| < θ_c` added for every `a` when `X ≤ 501` or `X` is an odd prime power, `5pᵃ` or
`3pᵃ` (`p ≥ 7` prime).

Scope: notation of `N59G.lean` as in `n76_m102`; `z = ζ` is `e^{2πia} = n47_q0 X`. For these `X`
the growth comes from v231 Theorem 241 (b) at `h = 1` (`Z10.theorem241_b_text`), whose amplitude
`A(1/X; z)` vanishes on `|z| = 1` only at `z = ζ` by v234 Observation M97 (a) (`N76.n76_cm97`),
and at `z = ζ` from `n77_rr_m102_zeta`; the thresholds agree (`θ_c = 2π·a₀`, `n77_j8_sigma_eq`).
Not formalised: the growth of `F` for the other odd `X` at the zeros of `c_X(a)` in `|θ| < θ_c`
other than `z = ζ` (none are known; it needs Observation M97 (a) for all odd `X`, open).
[formalises: v254 Observation M102 (1, and 2 for F given c_X(a) ≠ 0 or z = ζ or X ≤ 501)] -/
theorem n77_j8_m102 {X : ℕ} (hX : Odd X) (a : ℝ) :
    (n53_h_thetac ∈ Ioo 0 π ∧ n50_p347_sigma n53_h_thetac = 0 ∧
      (∀ θ ∈ Icc 0 π, θ < n53_h_thetac → 0 < n50_p347_sigma θ) ∧
      (∀ θ ∈ Icc 0 π, n53_h_thetac < θ → n50_p347_sigma θ < 0) ∧
      n50_p347_sigma 0 = π ^ 2 / 120) ∧
    (n53_h_thetac < |n59_th X a| →
      Tendsto (n59_F X a) (𝓝[>] 0)
        (𝓝 (n50_t282_S X (cexp (2 * π * I * a)) / (1 - 2 * cexp (2 * π * I * a) ^ X))) ∧
      Tendsto (n59_W1 X a) (𝓝[>] 0) (𝓝 (1 / (1 - 2 * cexp (2 * π * I * a) ^ X))) ∧
      Tendsto (n59_W2 X a) (𝓝[>] 0) (𝓝 (1 / (1 - 2 * cexp (2 * π * I * a) ^ X)))) ∧
    (|n59_th X a| < n53_h_thetac →
      (∃ c : ℝ, 0 < c ∧ ∀ᶠ s in 𝓝[>] (0 : ℝ), Real.exp (c / s) ≤ ‖n59_W1 X a s‖) ∧
      (∃ c : ℝ, 0 < c ∧ ∀ᶠ s in 𝓝[>] (0 : ℝ), Real.exp (c / s) ≤ ‖n59_W2 X a s‖) ∧
      (n56_cX (π / 18) X a ≠ 0 ∨ cexp (2 * π * I * a) = n47_q0 X ∨ X ≤ 501 ∨
          n76_cm97_cls X →
        ∃ c : ℝ, 0 < c ∧ ∀ᶠ s in 𝓝[>] (0 : ℝ), Real.exp (c / s) ≤ ‖n59_F X a s‖)) := by
  obtain ⟨h1, h2, h3⟩ := n77_rr_m102 hX a
  refine ⟨h1, h2, fun hθ ↦ ?_⟩
  obtain ⟨hW1, hW2, hF⟩ := h3 hθ
  refine ⟨hW1, hW2, ?_⟩
  rintro (hc | hz | h5 | hcl)
  · exact hF (Or.inl hc)
  · exact hF (Or.inr hz)
  · exact n77_j8_m102_F hX (Or.inl h5) a hθ
  · exact n77_j8_m102_F hX (Or.inr hcl) a hθ

end MockTheta.N77

end
