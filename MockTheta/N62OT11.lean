module

public import MockTheta.N62OR2
public import MockTheta.N62OT12Pre
public import MockTheta.N50T282
import Mathlib.Tactic

/-!
# v21 Theorem 11: ψ₁\*, ψ₀\* at odd roots of unity

Notation of v21 (as in `N47T9.lean`, `N62OT12Pre.lean`): `X` odd, `q₀ = e^{2πi/X}`, `x₀ = 1/X`,
`b = x₀^{1/2}`, `P = n33_P x₀`, `I`, `J` = `n29_FI (π/18)`, `n29_FJ (π/18)` at real `x₀`,
`A = n62_o_A X`, `A₀ = n62_o_A0 X`.

* `n62_o_path_limits`: along `x = 1/X + iε` (so `q = e^{−2πε}q₀`), Theorem Z of v18 (strip form,
  `T = 1`), Lemma R2′ (`n62_o_lemmaR2b`) and Lemma R3 (`n47_lemmaR3`) give
  `ψ₁*(q) → P·[J(1/(2b)) − ⅓I(1/(2b)) − ⅓I(−1/(2b))]` and the analogue for `ψ₀*`;
* `n62_o_thm11` (**Theorem 11**): `lim_{r→1⁻} ψ₁*(rq₀) = A/3 = P·[J − ⅓I(+) − ⅓I(−)]` and
  `lim_{r→1⁻} ψ₀*(rq₀) = A₀/3 = e^{πi/X}P·[…]`. The values `A/3`, `A₀/3` of the brackets are
  Theorem 282 of v254 (`n62_o_ident`); the existence and value of the radial limits then follow
  from the right sides, so the odd-root rule of v3 §1 is not needed (it is a consequence).
* `n62_o_thm12` (**Theorem 12**): the radial limits and the asymptotics of `n62_o_t12_values`.
-/

@[expose] public section

open Complex Finset Filter Topology Set
open scoped QTheory Real

noncomputable section

namespace MockTheta.N62

open MockTheta.N21 MockTheta.Z9 MockTheta.N29 MockTheta.N33 MockTheta.N47 MockTheta.N50
  MockTheta.N51 QSeries.Modular

/-- From the path `q = e^{−2πε}q₀` to radial limits `r → 1⁻`. -/
lemma n62_o_radial_of_path {f : ℂ → ℂ} {q L : ℂ}
    (h : Tendsto (fun ε : ℝ ↦ f ((Real.exp (-(2 * π * ε)) : ℂ) * q)) (𝓝[>] 0) (𝓝 L)) :
    Tendsto (fun r : ℝ ↦ f (r * q)) (𝓝[<] 1) (𝓝 L) := by
  have hpi := Real.pi_pos
  set g : ℝ → ℝ := fun r ↦ -Real.log r / (2 * π) with hg
  have hgt : Tendsto g (𝓝[<] 1) (𝓝[>] 0) := by
    refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
    · have hc : ContinuousAt g 1 :=
        ((Real.continuousAt_log one_ne_zero).neg).div_const _
      have := hc.tendsto
      simp only [hg, Real.log_one, neg_zero, zero_div] at this
      exact this.mono_left nhdsWithin_le_nhds
    · filter_upwards [Ioo_mem_nhdsLT (show (0 : ℝ) < 1 by norm_num)] with r hr
      simp only [hg, Set.mem_Ioi]
      have := Real.log_neg hr.1 hr.2
      apply div_pos (by linarith) (by positivity)
  refine (h.comp hgt).congr' ?_
  filter_upwards [Ioo_mem_nhdsLT (show (0 : ℝ) < 1 by norm_num)] with r hr
  simp only [Function.comp_apply, hg]
  have : -(2 * π * (-Real.log r / (2 * π))) = Real.log r := by field_simp
  rw [this, Real.exp_log hr.1]

/-- The limits along the path `x = 1/X + iε` (Theorem Z, Lemmas R2′ and R3). -/
lemma n62_o_path_limits {X : ℕ} (hX : Odd X) :
    Tendsto (fun ε : ℝ ↦ n47_psi1s ((Real.exp (-(2 * π * ε)) : ℂ) * n47_q0 X)) (𝓝[>] 0)
      (𝓝 (n62_o_A X / 3)) ∧
    Tendsto (fun ε : ℝ ↦ n47_psi0s ((Real.exp (-(2 * π * ε)) : ℂ) * n47_q0 X)) (𝓝[>] 0)
      (𝓝 (n62_o_A0 X / 3)) := by
  have hpi := Real.pi_pos
  have hX0 : 0 < X := hX.pos
  have hx0 := n50_t282_x0_pos hX0
  set x₀ : ℂ := ((1 / X : ℝ) : ℂ) with hx₀
  have hx := n47_xe_tendsto (1 / X)
  have R3 := n47_lemmaR3 hx0
  have hP := ((n33_differentiableAt_P (n50_t282_x0_slit hX0)).continuousAt.tendsto).comp hx
  simp only [n50_t282_x0] at hP
  obtain ⟨-, -, -, -, hW, hW3⟩ := n62_o_lemmaR2b hX
  have hq : ∀ ε, qOf (n47_xe (1 / X) ε) = (Real.exp (-(2 * π * ε)) : ℂ) * n47_q0 X :=
    n50_t282_qOf_xe X
  obtain ⟨T1, T0⟩ := n62_o_ident hX
  -- the pointwise identities on the path
  have key : ∀ᶠ ε in 𝓝[>] (0 : ℝ),
      n21_F (qOf (n47_xe (1 / X) ε)) (-1) =
        n33_P (n47_xe (1 / X) ε) *
          (n29_FJ (π / 18) (n47_xe (1 / X) ε) (1 / (2 * z9_b (n47_xe (1 / X) ε))) -
            n29_FI (π / 18) (n47_xe (1 / X) ε) (-(1 / (2 * z9_b (n47_xe (1 / X) ε)))) *
              n21_W (n21_p (n47_xe (1 / X) ε)) 1 +
            n29_FI (π / 18) (n47_xe (1 / X) ε) (1 / (2 * z9_b (n47_xe (1 / X) ε))) *
              (n21_p (n47_xe (1 / X) ε) * n21_W (n21_p (n47_xe (1 / X) ε))
                (n21_p (n47_xe (1 / X) ε) ^ 2))) ∧
      qOf (n47_xe (1 / X) ε) * n21_F (qOf (n47_xe (1 / X) ε)) (-qOf (n47_xe (1 / X) ε)) =
        cexp (π * I * n47_xe (1 / X) ε) * n33_P (n47_xe (1 / X) ε) *
          (n29_FJ (π / 18) (n47_xe (1 / X) ε)
              (z9_b (n47_xe (1 / X) ε) + 1 / (2 * z9_b (n47_xe (1 / X) ε))) -
            n29_FI (π / 18) (n47_xe (1 / X) ε)
              (z9_b (n47_xe (1 / X) ε) - 1 / (2 * z9_b (n47_xe (1 / X) ε))) *
              n21_W (n21_p (n47_xe (1 / X) ε)) 1 +
            n29_FI (π / 18) (n47_xe (1 / X) ε)
              (z9_b (n47_xe (1 / X) ε) + 1 / (2 * z9_b (n47_xe (1 / X) ε))) *
              (n21_p (n47_xe (1 / X) ε) * n21_W (n21_p (n47_xe (1 / X) ε))
                (n21_p (n47_xe (1 / X) ε) ^ 2))) := by
    filter_upwards [n50_t282_ev_path hx0] with ε ⟨him, hδ'⟩
    set x := n47_xe (1 / X) ε with hxdef
    have hx0' : x ≠ 0 := fun h ↦ by rw [h, zero_im] at him; exact lt_irrefl _ him
    have hδ : (0 : ℝ) < π / 18 := by positivity
    have hsq : z9_b x ^ 2 = x := z9_b_sq him
    have hPP : n21_P x = n33_P x := n21_m_P him
    simp only [n29_FI, n29_FJ, if_pos him]
    set b := z9_b x with hbdef
    constructor
    · have h := n47_strip_T1 him hδ hδ' (n47_T_half hx0')
      rw [show 2 * π * I * (1 / 2 : ℂ) = π * I by ring, Complex.exp_pi_mul_I,
        n47_exp_neg_half, hPP, show (1 / 2 : ℂ) / b = 1 / (2 * b) by ring,
        show ((1 / 2 : ℂ) - 1) / b = -(1 / (2 * b)) by ring] at h
      rw [h]
      linear_combination (-(n33_P x * (n21_J x (π / 18) (1 / (2 * b)) -
        n21_I x (π / 18) (-(1 / (2 * b))) * n21_W (n21_p x) 1 +
        n21_I x (π / 18) (1 / (2 * b)) * (n21_p x * n21_W (n21_p x) (n21_p x ^ 2))))) * I_sq
    · have h := n47_strip_T1 him hδ hδ' (n47_T_half_add hx0')
      have e1 : (1 / 2 + x) / b = b + 1 / (2 * b) := by
        calc (1 / 2 + x) / b = (1 / 2 + b ^ 2) / b := by rw [hsq]
          _ = b + 1 / (2 * b) := by field_simp; ring
      have e2 : (1 / 2 + x - 1) / b = b - 1 / (2 * b) := by
        calc (1 / 2 + x - 1) / b = (1 / 2 + b ^ 2 - 1) / b := by rw [hsq]
          _ = b - 1 / (2 * b) := by field_simp; ring
      have e3 : cexp (2 * π * I * (1 / 2 + x)) = -qOf x := by
        rw [qOf, show 2 * π * I * (1 / 2 + x) = π * I + 2 * π * I * x by ring, Complex.exp_add,
          Complex.exp_pi_mul_I]
        ring
      have h1 : cexp (-(π * I * (1 / 2 + x))) = -I * cexp (-(π * I * x)) := by
        rw [← n47_exp_neg_half, ← Complex.exp_add]; ring_nf
      have h2 : qOf x = cexp (π * I * x) * cexp (π * I * x) := by
        rw [qOf, ← Complex.exp_add]; ring_nf
      have h3 : cexp (π * I * x) * cexp (-(π * I * x)) = 1 := by
        rw [← Complex.exp_add]; simp
      rw [e1, e2, e3, h1, hPP] at h
      rw [h, h2]
      set B := n21_J x (π / 18) (b + 1 / (2 * b)) -
        n21_I x (π / 18) (b - 1 / (2 * b)) * n21_W (n21_p x) 1 +
        n21_I x (π / 18) (b + 1 / (2 * b)) * (n21_p x * n21_W (n21_p x) (n21_p x ^ 2))
      linear_combination (cexp (π * I * x) * n33_P x * B) * h3 -
        (cexp (π * I * x) ^ 2 * cexp (-(π * I * x)) * n33_P x * B) * I_sq
  -- the limits of the right sides
  have hu1 : ContinuousAt (fun x ↦ 1 / (2 * z9_b x)) x₀ := R3.2.1
  have hJ1 := ((R3.1 _ hu1).2.tendsto).comp hx
  have hIp := ((R3.1 _ hu1).1.tendsto).comp hx
  have hIm := ((R3.1 _ R3.2.2.1).1.tendsto).comp hx
  have hJ0 := ((R3.1 _ R3.2.2.2.1).2.tendsto).comp hx
  have hIp0 := ((R3.1 _ R3.2.2.2.1).1.tendsto).comp hx
  have hIm0 := ((R3.1 _ R3.2.2.2.2).1.tendsto).comp hx
  have hc : Tendsto (fun ε ↦ cexp (π * I * n47_xe (1 / X) ε)) (𝓝[>] 0)
      (𝓝 (cexp (π * I * x₀))) :=
    ((Continuous.tendsto (f := fun z : ℂ ↦ cexp (π * I * z)) (by fun_prop) _).comp hx)
  constructor
  · have hR := hP.mul ((hJ1.sub (hIm.mul hW)).add (hIp.mul hW3))
    have hL := (hR.congr' (key.mono fun ε h ↦ h.1.symm)).congr
      (f₂ := fun ε : ℝ ↦ n47_psi1s ((Real.exp (-(2 * π * ε)) : ℂ) * n47_q0 X))
      (fun ε ↦ by simp only [n47_psi1s_eq, hq])
    rw [T1]
    convert hL using 2
    ring
  · have hR := (hc.mul hP).mul ((hJ0.sub (hIm0.mul hW)).add (hIp0.mul hW3))
    have hL := (hR.congr' (key.mono fun ε h ↦ h.2.symm)).congr
      (f₂ := fun ε : ℝ ↦ n47_psi0s ((Real.exp (-(2 * π * ε)) : ℂ) * n47_q0 X))
      (fun ε ↦ by simp only [n47_psi0s_eq, hq])
    rw [T0]
    convert hL using 2
    ring

/-- **Theorem 11** of v21 (ψ₁\*, ψ₀\* at odd roots of unity). Let `X ≥ 1` be odd,
`q₀ = e^{2πi/X}`, `x₀ = 1/X`, `b = x₀^{1/2}`, `A = Σ_{n<X} (−1)ⁿq₀^{n(n+1)/2}(−q₀; q₀)_n`,
`A₀ = Σ_{n<X} (−1)ⁿq₀^{(n+1)(n+2)/2}(−q₀; q₀)_n`. Then
`lim_{r→1⁻} ψ₁*(rq₀) = A/3 = P·[J(1/(2b)) − ⅓I(1/(2b)) − ⅓I(−1/(2b))]` and
`lim_{r→1⁻} ψ₀*(rq₀) = A₀/3 = e^{πi/X}·P·[J(b + 1/(2b)) − ⅓I(b + 1/(2b)) − ⅓I(b − 1/(2b))]`.

Scope: every odd `X ≥ 1` (the text: `X ≥ 5`; v25 Theorem 18 adds `X = 1, 3`). `P = n33_P x₀`,
`I`, `J` = `n29_FI (π/18)`, `n29_FJ (π/18)` at real `x₀` (integrals over `e^{−iδ}ℝ`, `δ = 10°`,
with Faddeev's `Φ_b`), `A = n62_o_A X`, `A₀ = n62_o_A0 X`. The second equalities are Theorem 282
of v254 at `a = ½`, `½ + x₀` (`n62_o_ident`); the radial limits are obtained along the path of
the text from the right sides (Lemma R2′, Lemma R3), so the odd-root rule of v3 is not used.
[formalises: v21 Theorem 11] -/
theorem n62_o_thm11 {X : ℕ} (hX : Odd X) :
    Tendsto (fun r : ℝ ↦ n47_psi1s (r * n47_q0 X)) (𝓝[<] 1) (𝓝 (n62_o_A X / 3)) ∧
    n62_o_A X / 3 = n33_P ((1 / X : ℝ) : ℂ) *
      (n29_FJ (π / 18) ((1 / X : ℝ) : ℂ) (1 / (2 * z9_b ((1 / X : ℝ) : ℂ))) -
        1 / 3 * n29_FI (π / 18) ((1 / X : ℝ) : ℂ) (1 / (2 * z9_b ((1 / X : ℝ) : ℂ))) -
        1 / 3 * n29_FI (π / 18) ((1 / X : ℝ) : ℂ) (-(1 / (2 * z9_b ((1 / X : ℝ) : ℂ))))) ∧
    Tendsto (fun r : ℝ ↦ n47_psi0s (r * n47_q0 X)) (𝓝[<] 1) (𝓝 (n62_o_A0 X / 3)) ∧
    n62_o_A0 X / 3 = cexp (π * I * ((1 / X : ℝ) : ℂ)) * n33_P ((1 / X : ℝ) : ℂ) *
      (n29_FJ (π / 18) ((1 / X : ℝ) : ℂ)
          (z9_b ((1 / X : ℝ) : ℂ) + 1 / (2 * z9_b ((1 / X : ℝ) : ℂ))) -
        1 / 3 * n29_FI (π / 18) ((1 / X : ℝ) : ℂ)
          (z9_b ((1 / X : ℝ) : ℂ) + 1 / (2 * z9_b ((1 / X : ℝ) : ℂ))) -
        1 / 3 * n29_FI (π / 18) ((1 / X : ℝ) : ℂ)
          (z9_b ((1 / X : ℝ) : ℂ) - 1 / (2 * z9_b ((1 / X : ℝ) : ℂ)))) := by
  obtain ⟨L1, L0⟩ := n62_o_path_limits hX
  obtain ⟨T1, T0⟩ := n62_o_ident hX
  exact ⟨n62_o_radial_of_path L1, T1, n62_o_radial_of_path L0, T0⟩

/-- **Theorem 12** of v21: as `X → ∞` through odd integers, the radial limits
`lim_{r→1⁻} ψ₁*(rq₀) = A/3` and `lim_{r→1⁻} ψ₀*(rq₀) = A₀/3` satisfy
`A/3 = ⅓·3^{−1/4}(X/2)^{1/2}e^{Cl·X/2π}e^{2πi/3 − iπX/6}·(1 + O(1/X))` and
`A₀/3 = e^{2πi/3}·(the same)`, `Cl = Cl₂(π/3)`.

Scope: the main term is `n51_Lead (1/X)/3` (`Lead` of Theorem 10 of v20) and the error is stated
as `|A/3 − main| ≤ (K/X)·|Lead(1/X)|` for odd `X ≥ X₀`; the radial limits are those of
Theorem 11 (`n62_o_thm11`). Theorem 6 of v19 is used at real `x` (`n51_thm6`), `|P·J| ≤ 1` is
Lemma J of v23 (`n51_PJ_bounds`). The remark of the summary on `W(±1)` is not formalised.
[formalises: v21 Theorem 12] -/
theorem n62_o_thm12 :
    ∃ K : ℝ, ∃ X₀ : ℕ, ∀ X : ℕ, Odd X → X₀ ≤ X →
      Tendsto (fun r : ℝ ↦ n47_psi1s (r * n47_q0 X)) (𝓝[<] 1) (𝓝 (n62_o_A X / 3)) ∧
      Tendsto (fun r : ℝ ↦ n47_psi0s (r * n47_q0 X)) (𝓝[<] 1) (𝓝 (n62_o_A0 X / 3)) ∧
      ‖n62_o_A X / 3 - n51_Lead (1 / X) / 3‖ ≤ K / X * ‖n51_Lead (1 / X)‖ ∧
      ‖n62_o_A0 X / 3 - cexp (2 * π * I / 3) * n51_Lead (1 / X) / 3‖ ≤
        K / X * ‖n51_Lead (1 / X)‖ := by
  obtain ⟨K, X₀, h⟩ := n62_o_t12_values
  exact ⟨K, X₀, fun X hX hXX ↦ ⟨(n62_o_thm11 hX).1, (n62_o_thm11 hX).2.2.1,
    (h X hX hXX).1, (h X hX hXX).2⟩⟩

end MockTheta.N62
