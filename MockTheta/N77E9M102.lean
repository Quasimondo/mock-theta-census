module

public import MockTheta.N77J8M102
public import MockTheta.N77E9Kd
import Mathlib.Tactic

/-!
# v254 Observation M102 (2) for `F` with the larger class of `X` of `N77E9Kd`

`N77J8M102.n77_j8_m102_F` proves the growth of `F` in the sector `|θ| < θ_c` for every `a` when
`X ≤ 501` or `X ∈ n76_cm97_cls`, through Observation M97 (a) of v234 for `h = 1`. Here the
proof is restated with M97 (a) at `ζ = e(1/X)` as a hypothesis (`n77_e9_m102_F`), which also
holds for the class `n77_e9_cls` (`X = pᵃ r`, `r ∈ {7, 9, 11, 13}`, `p ≥ 7` prime outside
finitely many exceptions, `N77E9Kd`).
-/

@[expose] public section

open Complex Set Filter Topology
open scoped Real

noncomputable section

namespace MockTheta.N77

open MockTheta.N21 MockTheta.N45 MockTheta.N47 MockTheta.N50 MockTheta.N53 MockTheta.N56
  MockTheta.N59 MockTheta.N76 MockTheta.V231 MockTheta.V189 MockTheta.Z2 MockTheta.Z8
  MockTheta.Z10

/-- **Growth of `F` in the sector `|θ| < θ_c`** for odd `X` and every `a`, given Observation
M97 (a) at `ζ = e(1/X)`: the zeros of `A(1/X; z)` on `|z| = 1` with `|w| < 1` lie in `{1, ζ}`.
(The proof of `n77_j8_m102_F`.) -/
theorem n77_e9_m102_F {X : ℕ} (hX : Odd X)
    (hA97 : ∀ {z w y : ℂ}, ‖z‖ = 1 → w ^ 2 + w = (z ^ X)⁻¹ → y ^ X = w → ‖w‖ < 1 →
      zf_Wc X (n47_q0 X) z y 0 = 0 → z = 1 ∨ z = n47_q0 X) (a : ℝ)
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
    intro h0
    have := ((MockTheta.Z3.z3_M97_iff hX hcop hζ (fun hz hw hy hw1 hW ↦ hA97 hz hw hy hw1 hW)
      hz1 hwz hy hw1).1 h0).2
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


/-- Observation M97 (a) at `ζ = e(1/X)` for odd `X ≤ 501`, `X ∈ n76_cm97_cls` or
`X ∈ n77_e9_cls`. -/
lemma n77_e9_hA97 {X : ℕ} (hX : Odd X) (hc : X ≤ 501 ∨ n76_cm97_cls X ∨ n77_e9_cls X)
    {z w y : ℂ} (hz : ‖z‖ = 1) (hw : w ^ 2 + w = (z ^ X)⁻¹) (hy : y ^ X = w) (hw1 : ‖w‖ < 1)
    (hW : zf_Wc X (n47_q0 X) z y 0 = 0) : z = 1 ∨ z = n47_q0 X := by
  have hζd : n47_q0 X = cexp (2 * Real.pi * Complex.I * (((1 : ℕ) : ℂ) / (X : ℂ))) := by
    unfold n47_q0; congr 1; push_cast; ring
  have hζ : IsPrimitiveRoot (n47_q0 X) X :=
    hζd ▸ Complex.isPrimitiveRoot_exp_of_coprime 1 X hX.pos.ne' (Nat.coprime_one_left X)
  rcases hc with h | h | h
  · rcases Nat.lt_or_ge X 3 with h3 | h3
    · have hX1 : X = 1 := by obtain ⟨k, hk⟩ := hX; omega
      subst hX1
      simp [zf_Wc, zf_cc] at hW
    · exact n76_cm97_hA_le hX h3 h hζ hz hw hy hw1 hW
  · exact n76_cm97_hA_cls h hζ hz hw hy hw1 hW
  · exact n77_e9_cls_hA h hζ hz hw hy hW

/-- **v254 Observation M102** with part 2 for `F` under `c_X(a) ≠ 0`, `z = ζ`, `X ≤ 501`,
`X ∈ n76_cm97_cls` (odd prime powers, `5pᵃ`, `3pᵃ`, `p ≥ 7`) or `X ∈ n77_e9_cls`
(`pᵃ r`, `r ∈ {7, 9, 11, 13}`, `p ≥ 7` prime, `p ∤ r D₁ D₂`): the statement of
`N77.n77_j8_m102` with the larger class.

Scope: as `n77_j8_m102`; supersedes it. The growth of `F` in `|θ| < θ_c` at the zeros of
`c_X(a)` other than `z = ζ` is proved for the `X` above through Observation M97 (a) at
`ζ = e(1/X)` (`n77_e9_hA97`), not for the other odd `X` (M97 (a) for all odd `X` is open).
[formalises: v254 Observation M102 (1, 2 for F given c_X(a) ≠ 0 or z = ζ or X in a class)] -/
theorem n77_e9_m102 {X : ℕ} (hX : Odd X) (a : ℝ) :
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
          n76_cm97_cls X ∨ n77_e9_cls X →
        ∃ c : ℝ, 0 < c ∧ ∀ᶠ s in 𝓝[>] (0 : ℝ), Real.exp (c / s) ≤ ‖n59_F X a s‖)) := by
  obtain ⟨h1, h2, h3⟩ := n77_rr_m102 hX a
  refine ⟨h1, h2, fun hθ ↦ ?_⟩
  obtain ⟨hW1, hW2, hF⟩ := h3 hθ
  refine ⟨hW1, hW2, ?_⟩
  rintro (hc | hz | hcl)
  · exact hF (Or.inl hc)
  · exact hF (Or.inr hz)
  · exact n77_e9_m102_F hX (fun hz hw hy hw1 hW ↦ n77_e9_hA97 hX hcl hz hw hy hw1 hW) a hθ

end MockTheta.N77

end
