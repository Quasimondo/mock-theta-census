module

public import MockTheta.N50T282A
public import MockTheta.N47T9
public import QSeries.Analytic.IdentityPreconnected
import Mathlib.Analysis.Normed.Module.Connected
import Mathlib.LinearAlgebra.Complex.FiniteDimensional
import Mathlib.Tactic

/-!
# v254 Theorem 282: `F(z; q)` at the odd roots of unity as three integrals

Notation of v254 §2: `X ≥ 1` odd, `x₀ = 1/X` (`n50_t282_x0 X`), `b = x₀^{1/2} = X^{−1/2}`
(`z9_b x₀`), `ζ = e^{2πi/X}` (`n47_q0 X`), `z = e^{2πia}`,
`S_X(z) = Σ_{n<X} zⁿζ^{n(n+1)/2}(−ζ; ζ)_n` (`n50_t282_S`), `P = n33_P x₀`
(`2^{−1/2}e^{π²/(12t) + t/6}/b`, `t = −2πix₀`), and `I(u)`, `J(u)` the integrals of v12 over
`L = e^{−iδ}ℝ`, `δ = 10° = π/18`, at real `x₀` with Faddeev's `Φ_b`: `n29_FI (π/18) x₀ u`,
`n29_FJ (π/18) x₀ u` (as in `N47T9.lean`).

* `n50_t282_disc`: the identity for `|2z^X| < 1`, from Theorem Z of v18 (strip form) along
  `x = 1/X + iε`, `ε → 0⁺`: the left side by `n50_t282_radial`, the dual series by
  `n50_t282_dual_tendsto` (`p → −1`, `T → −z^X`), the integrals by Lemma R3 (`n47_lemmaR3`);
* `n50_t282`: **Theorem 282**, the identity for every `a` with `2z^X ≠ 1` (identity theorem in
  `a`: both sides are holomorphic off the countable set `2z^X = 1`, whose complement is
  connected), and the radial limit `F(z; ζe^{−s}) → S_X(z)/(1 − 2z^X)` for `|2z^X| < 1`.
-/

@[expose] public section

open Complex Finset Filter Topology Set
open scoped QTheory Real

noncomputable section

namespace MockTheta.N50

open MockTheta.N21 MockTheta.Z9 MockTheta.N29 MockTheta.N33 MockTheta.N47 QSeries.Modular

/-- The real point `x₀ = 1/X`. -/
def n50_t282_x0 (X : ℕ) : ℂ := ((1 / X : ℝ) : ℂ)

lemma n50_t282_x0_pos {X : ℕ} (hX : 0 < X) : (0 : ℝ) < 1 / X := by
  have : (0 : ℝ) < X := by exact_mod_cast hX
  positivity

lemma n50_t282_x0_slit {X : ℕ} (hX : 0 < X) : n50_t282_x0 X ∈ slitPlane :=
  Or.inl (by simpa [n50_t282_x0] using n50_t282_x0_pos hX)

lemma n50_t282_x0_ne {X : ℕ} (hX : 0 < X) : n50_t282_x0 X ≠ 0 :=
  slitPlane_ne_zero (n50_t282_x0_slit hX)

/-- `q = e^{2πix}` on the path `x = 1/X + iε` is `e^{−2πε}·ζ`. -/
lemma n50_t282_qOf_xe (X : ℕ) (ε : ℝ) :
    qOf (n47_xe (1 / X) ε) = (Real.exp (-(2 * π * ε)) : ℂ) * n47_q0 X := by
  simp only [qOf, n47_xe, n47_q0, ofReal_exp]
  rw [← Complex.exp_add]
  congr 1
  push_cast
  ring_nf
  rw [I_sq]; ring

/-- Eventually on the path `x = x₀ + iε`, `Im x > 0` and `δ = π/18 < π/2 − arg b`. -/
lemma n50_t282_ev_path {x₀ : ℝ} (hx₀ : 0 < x₀) : ∀ᶠ ε in 𝓝[>] (0 : ℝ),
    0 < (n47_xe x₀ ε).im ∧ π / 18 < π / 2 - arg (z9_b (n47_xe x₀ ε)) := by
  have hpi := Real.pi_pos
  have hslit : ((x₀ : ℝ) : ℂ) ∈ slitPlane := Or.inl (by simpa using hx₀)
  have hc := (n33_continuousAt_arg_b hslit).tendsto.comp (n47_xe_tendsto x₀)
  have h0 : arg (z9_b (x₀ : ℂ)) = 0 := n29_arg_b_real hx₀
  rw [h0] at hc
  have hlt : (0 : ℝ) < π / 3 := by positivity
  filter_upwards [n47_ev_pos, hc (gt_mem_nhds hlt)] with ε hε ha
  refine ⟨by rw [n47_xe_im]; exact hε, ?_⟩
  simp only [Set.mem_preimage, Function.comp_apply, Set.mem_ofPred_eq] at ha
  linarith

lemma n50_t282_p_cont {X : ℕ} (hX : 0 < X) : ContinuousAt n21_p (n50_t282_x0 X) := by
  change ContinuousAt (fun x : ℂ ↦ cexp (2 * π * I * (-1 / x / 2))) _
  exact (continuousAt_const.mul
    ((continuousAt_const.div continuousAt_id (n50_t282_x0_ne hX)).div_const (2 : ℂ))).cexp

/-- At `x₀ = 1/X`, `X` odd: `p = e^{−πiX} = −1`. -/
lemma n50_t282_p_x0 {X : ℕ} (hX : Odd X) : n21_p (n50_t282_x0 X) = -1 := by
  obtain ⟨m, rfl⟩ := hX
  simp only [n21_p, qOf, n50_t282_x0]
  have hm : (2 * (m : ℂ) + 1) ≠ 0 := by
    have : ((2 * m + 1 : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.2 (Nat.succ_ne_zero _)
    simpa using this
  have : 2 * π * I * (-1 / ((1 / ((2 * m + 1 : ℕ) : ℝ) : ℝ) : ℂ) / 2) =
      π * I + ((-((m : ℤ) + 1) : ℤ) : ℂ) * (2 * π * I) := by
    push_cast; field_simp; ring
  rw [this, Complex.exp_add, Complex.exp_pi_mul_I, Complex.exp_int_mul_two_pi_mul_I]
  ring

/-- At `x₀ = 1/X`, `X` odd: `T = p·e^{2πia/x₀} = −z^X`. -/
lemma n50_t282_T_x0 {X : ℕ} (hX : Odd X) (a : ℂ) :
    n21_p (n50_t282_x0 X) * cexp (2 * π * I * a / n50_t282_x0 X) =
      -cexp (2 * π * I * a) ^ X := by
  rw [n50_t282_p_x0 hX, ← Complex.exp_nat_mul]
  have : 2 * π * I * a / n50_t282_x0 X = (X : ℂ) * (2 * π * I * a) := by
    simp only [n50_t282_x0]; push_cast; rw [div_div_eq_mul_div, div_one]; ring
  rw [this]; ring

lemma n50_t282_ne_of_norm {w : ℂ} (hw : ‖2 * w‖ < 1) : 1 - 2 * w ≠ 0 := fun h ↦ by
  rw [show 2 * w = 1 by linear_combination -h, norm_one] at hw
  exact lt_irrefl _ hw

/-- **The identity of v254 Theorem 282 for `|2z^X| < 1`.** -/
theorem n50_t282_disc {X : ℕ} (hX : Odd X) {a : ℂ} (ha : ‖2 * cexp (2 * π * I * a) ^ X‖ < 1) :
    n50_t282_S X (cexp (2 * π * I * a)) / (1 - 2 * cexp (2 * π * I * a) ^ X) =
      I * n33_P (n50_t282_x0 X) * cexp (-(π * I * a)) *
        (n29_FJ (π / 18) (n50_t282_x0 X) (a / z9_b (n50_t282_x0 X)) -
          (n29_FI (π / 18) (n50_t282_x0 X) ((a - 1) / z9_b (n50_t282_x0 X)) -
            cexp (2 * π * I * a) ^ X * n29_FI (π / 18) (n50_t282_x0 X) (a / z9_b (n50_t282_x0 X)))
            / (1 - 2 * cexp (2 * π * I * a) ^ X)) := by
  have hpi := Real.pi_pos
  have hX0 : 0 < X := hX.pos
  have hx0 := n50_t282_x0_pos hX0
  set z := cexp (2 * π * I * a) with hz
  set w := z ^ X with hw
  set x₀ := n50_t282_x0 X with hx₀
  have hx : Tendsto (fun ε ↦ n47_xe (1 / X) ε) (𝓝[>] 0) (𝓝 x₀) := n47_xe_tendsto _
  -- the left side
  have hL : Tendsto (fun ε ↦ n21_F (qOf (n47_xe (1 / X) ε)) z) (𝓝[>] 0)
      (𝓝 (n50_t282_S X z / (1 - 2 * w))) :=
    ((n50_t282_radial hX ha).comp n47_rho_tendsto).congr fun ε ↦ by
      simp only [Function.comp_apply, n50_t282_qOf_xe]
  -- the dual parameters
  have hp : Tendsto (fun ε ↦ n21_p (n47_xe (1 / X) ε)) (𝓝[>] 0) (𝓝 (-1)) := by
    have := (n50_t282_p_cont hX0).tendsto.comp hx
    rwa [n50_t282_p_x0 hX] at this
  have hTc : ContinuousAt (fun x ↦ n21_p x * cexp (2 * π * I * a / x)) x₀ :=
    (n50_t282_p_cont hX0).mul
      ((continuousAt_const.div continuousAt_id (n50_t282_x0_ne hX0)).cexp)
  have hT : Tendsto (fun ε ↦ n21_p (n47_xe (1 / X) ε) *
      cexp (2 * π * I * a / n47_xe (1 / X) ε)) (𝓝[>] 0) (𝓝 (-w)) := by
    have := hTc.tendsto.comp hx
    rwa [n50_t282_T_x0 hX] at this
  have hT2 : Tendsto (fun ε ↦ n21_p (n47_xe (1 / X) ε) ^ 2 * (n21_p (n47_xe (1 / X) ε) *
      cexp (2 * π * I * a / n47_xe (1 / X) ε))) (𝓝[>] 0) (𝓝 (-w)) := by
    have := (hp.pow 2).mul hT
    simpa using this
  have hpT : Tendsto (fun ε ↦ n21_p (n47_xe (1 / X) ε) * (n21_p (n47_xe (1 / X) ε) *
      cexp (2 * π * I * a / n47_xe (1 / X) ε))) (𝓝[>] 0) (𝓝 w) := by
    have := hp.mul hT
    simpa using this
  have hp1 : ∀ᶠ ε in 𝓝[>] (0 : ℝ), ‖n21_p (n47_xe (1 / X) ε)‖ ≤ 1 := by
    filter_upwards [n50_t282_ev_path hx0] with ε h
    exact (n21_p_norm_lt h.1).le
  have hW1 := n50_t282_dual_tendsto hp hp1 hT ha
  have hW2 := n50_t282_dual_tendsto hp hp1 hT2 ha
  -- the integrals and `P`
  have R3 := (n47_lemmaR3 hx0).1
  have hu0 : ContinuousAt (fun x ↦ a / z9_b x) x₀ :=
    continuousAt_const.div (n47_b_cont hx0) (n47_b_ne hx0)
  have hu1 : ContinuousAt (fun x ↦ (a - 1) / z9_b x) x₀ :=
    continuousAt_const.div (n47_b_cont hx0) (n47_b_ne hx0)
  have hJ := ((R3 _ hu0).2.tendsto).comp hx
  have hI0 := ((R3 _ hu0).1.tendsto).comp hx
  have hI1 := ((R3 _ hu1).1.tendsto).comp hx
  have hP := ((n33_differentiableAt_P (n50_t282_x0_slit hX0)).continuousAt.tendsto).comp hx
  have hR := ((tendsto_const_nhds (x := I)).mul hP).mul
    (tendsto_const_nhds (x := cexp (-(π * I * a)))) |>.mul
    ((hJ.sub (hI1.mul hW1)).add ((hpT.mul hI0).mul hW2))
  -- Theorem Z (strip form) on the path
  have key : ∀ᶠ ε in 𝓝[>] (0 : ℝ), n21_F (qOf (n47_xe (1 / X) ε)) z =
      I * n33_P (n47_xe (1 / X) ε) * cexp (-(π * I * a)) *
        (n29_FJ (π / 18) (n47_xe (1 / X) ε) (a / z9_b (n47_xe (1 / X) ε)) -
          n29_FI (π / 18) (n47_xe (1 / X) ε) ((a - 1) / z9_b (n47_xe (1 / X) ε)) *
            n21_W (n21_p (n47_xe (1 / X) ε))
              (n21_p (n47_xe (1 / X) ε) * cexp (2 * π * I * a / n47_xe (1 / X) ε)) +
          n21_p (n47_xe (1 / X) ε) * (n21_p (n47_xe (1 / X) ε) *
              cexp (2 * π * I * a / n47_xe (1 / X) ε)) *
            n29_FI (π / 18) (n47_xe (1 / X) ε) (a / z9_b (n47_xe (1 / X) ε)) *
            n21_W (n21_p (n47_xe (1 / X) ε)) (n21_p (n47_xe (1 / X) ε) ^ 2 *
              (n21_p (n47_xe (1 / X) ε) * cexp (2 * π * I * a / n47_xe (1 / X) ε)))) := by
    filter_upwards [n50_t282_ev_path hx0] with ε ⟨him, hδ'⟩
    have hδ : (0 : ℝ) < π / 18 := by positivity
    rw [(n21_thmZ him hδ hδ' a).2.2.1]
    simp only [n29_FI, n29_FJ, him, ↓reduceIte]
    rw [show n21_P (n47_xe (1 / X) ε) = n33_P (n47_xe (1 / X) ε) from n21_m_P him]
  have := tendsto_nhds_unique hL (hR.congr' (key.mono fun ε h ↦ h.symm))
  rw [this]
  simp only [hx₀, n50_t282_x0]
  ring

/-! ### Analytic continuation in `a` -/

lemma n50_t282_int_diff {X : ℕ} (hX : 0 < X) {v : ℂ → ℂ} (hv : Differentiable ℂ v) (a : ℂ) :
    DifferentiableAt ℂ (fun a ↦ n29_FI (π / 18) (n50_t282_x0 X) (v a)) a ∧
      DifferentiableAt ℂ (fun a ↦ n29_FJ (π / 18) (n50_t282_x0 X) (v a)) a := by
  have hpi := Real.pi_pos
  obtain ⟨U, hU, hmem, hI, hJ, -⟩ := n29_propE (δ := π / 18) (by positivity) (by linarith)
  have hn : U ×ˢ (univ : Set ℂ) ∈ 𝓝 (n50_t282_x0 X, v a) :=
    (hU.prod isOpen_univ).mem_nhds ⟨hmem _ (n50_t282_x0_pos hX), mem_univ _⟩
  have hpair : DifferentiableAt ℂ (fun a ↦ (n50_t282_x0 X, v a)) a :=
    (differentiableAt_const _).prodMk (hv a)
  exact ⟨DifferentiableAt.comp (g := fun p : ℂ × ℂ ↦ n29_FI (π / 18) p.1 p.2) a
    (hI.differentiableAt hn) hpair,
    DifferentiableAt.comp (g := fun p : ℂ × ℂ ↦ n29_FJ (π / 18) p.1 p.2) a
    (hJ.differentiableAt hn) hpair⟩

lemma n50_t282_countable {X : ℕ} (hX : 0 < X) :
    {a : ℂ | 1 - 2 * cexp (2 * π * I * a) ^ X = 0}.Countable := by
  have hpi := Real.pi_pos
  refine (Set.countable_range fun k : ℤ ↦
    (Complex.log (1 / 2) + k * (2 * π * I)) / ((X : ℂ) * (2 * π * I))).mono ?_
  intro a ha
  simp only [Set.mem_ofPred_eq] at ha
  have h1 : cexp ((X : ℂ) * (2 * π * I * a)) = cexp (Complex.log (1 / 2)) := by
    rw [Complex.exp_nat_mul, Complex.exp_log (by norm_num)]
    linear_combination -ha / 2
  obtain ⟨k, hk⟩ := Complex.exp_eq_exp_iff_exists_int.1 h1
  refine ⟨k, ?_⟩
  have hX' : (X : ℂ) ≠ 0 := Nat.cast_ne_zero.2 hX.ne'
  have hpi' : (π : ℂ) ≠ 0 := ofReal_ne_zero.2 hpi.ne'
  simp only
  rw [← hk]
  field_simp

lemma n50_t282_I_mem {X : ℕ} (hX : 0 < X) : ‖2 * cexp (2 * π * I * I) ^ X‖ < 1 := by
  have hpi := Real.pi_pos
  have e : 2 * π * I * I = ((-(2 * π) : ℝ) : ℂ) := by push_cast; ring_nf; rw [I_sq]; ring
  rw [e, ← ofReal_exp, ← ofReal_pow, norm_mul, Complex.norm_real, Complex.norm_two,
    Real.norm_of_nonneg (by positivity)]
  have h1 : Real.exp (-(2 * π)) ^ X ≤ Real.exp (-(2 * π)) :=
    pow_le_of_le_one (Real.exp_pos _).le (Real.exp_le_one_iff.2 (by linarith)) hX.ne'
  have h2 : Real.exp (-(2 * π)) < 1 / 2 := by
    rw [Real.exp_neg, inv_lt_comm₀ (Real.exp_pos _) (by norm_num)]
    have := Real.add_one_le_exp (2 * π)
    have h3 := Real.pi_gt_three
    norm_num
    linarith
  linarith

lemma n50_t282_exp_tendsto :
    Tendsto (fun s : ℝ ↦ Real.exp (-s)) (𝓝[>] 0) (𝓝[<] 1) := by
  refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
  · have : Continuous (fun s : ℝ ↦ Real.exp (-s)) := by fun_prop
    have h := this.tendsto 0
    simp only [neg_zero, Real.exp_zero] at h
    exact h.mono_left nhdsWithin_le_nhds
  · filter_upwards [self_mem_nhdsWithin] with s hs
    exact Real.exp_lt_one_iff.2 (by simp only [Set.mem_Ioi] at hs; linarith)

/-- **Theorem 282** of v254 (`F(z; q)` at the odd roots of unity: the odd counterpart of
Theorem 14 of v22). Let `X ≥ 1` be odd, `x₀ = 1/X`, `b = X^{−1/2}`, `ζ = e^{2πi/X}`,
`P = n33_P x₀`, `S_X(z) = Σ_{n<X} zⁿζ^{n(n+1)/2}(−ζ; ζ)_n`. For every `a ∈ ℂ` with `2z^X ≠ 1`,
`z = e^{2πia}`: `S_X(z)/(1 − 2z^X) =
i·P·e^{−πia}·[J(a/b) − (I((a−1)/b) − z^X·I(a/b))/(1 − 2z^X)]`; and if `|2z^X| < 1`, then
`F(z; ζe^{−s}) → S_X(z)/(1 − 2z^X)` as `s → 0⁺`.
[formalises: v254 Theorem 282]

Scope: normalisation as in `N47T9.lean`: `I`, `J` at real `x₀` are `n29_FI (π/18)`,
`n29_FJ (π/18)` (the integrals over `e^{−iδ}ℝ`, `δ = 10°`, with Faddeev's `Φ_b`), `P` is
`n33_P x₀`, `b` is `z9_b x₀ = √(1/X)`, `F(z; q)` is `n21_F q z`. The continuity of the integrals
in `x` at `x₀` is `n47_lemmaR3` (Proposition E of v30), in place of Lemma R3′ of v25 cited in
the text; their holomorphy in `a` at `x₀` is again Proposition E. The left-side limit uses the
additive block bound `‖B_j‖ ≤ 2 + X²2^X(1 − ρ)` (`n50_t282_block_le`) instead of the
multiplicative bound with `sin(π/X)` of the text, so `X = 1` needs no separate case. -/
theorem n50_t282 {X : ℕ} (hX : Odd X) :
    (∀ a : ℂ, 1 - 2 * cexp (2 * π * I * a) ^ X ≠ 0 →
      n50_t282_S X (cexp (2 * π * I * a)) / (1 - 2 * cexp (2 * π * I * a) ^ X) =
        I * n33_P (n50_t282_x0 X) * cexp (-(π * I * a)) *
          (n29_FJ (π / 18) (n50_t282_x0 X) (a / z9_b (n50_t282_x0 X)) -
            (n29_FI (π / 18) (n50_t282_x0 X) ((a - 1) / z9_b (n50_t282_x0 X)) -
              cexp (2 * π * I * a) ^ X *
                n29_FI (π / 18) (n50_t282_x0 X) (a / z9_b (n50_t282_x0 X))) /
              (1 - 2 * cexp (2 * π * I * a) ^ X))) ∧
    (∀ a : ℂ, ‖2 * cexp (2 * π * I * a) ^ X‖ < 1 →
      Tendsto (fun s : ℝ ↦ n21_F ((Real.exp (-s) : ℂ) * n47_q0 X) (cexp (2 * π * I * a)))
        (𝓝[>] 0)
        (𝓝 (n50_t282_S X (cexp (2 * π * I * a)) / (1 - 2 * cexp (2 * π * I * a) ^ X)))) := by
  have hX0 : 0 < X := hX.pos
  refine ⟨fun a ha ↦ ?_, fun a ha ↦ (n50_t282_radial hX ha).comp n50_t282_exp_tendsto⟩
  set x₀ := n50_t282_x0 X
  set U : Set ℂ := {a | 1 - 2 * cexp (2 * π * I * a) ^ X ≠ 0} with hUdef
  have hUo : IsOpen U := isOpen_ne_fun (by fun_prop) continuous_const
  have hUc : Uᶜ.Countable := by
    refine (n50_t282_countable hX0).mono fun b hb ↦ ?_
    simpa [U] using hb
  have hUp : IsPreconnected U := by
    have := (hUc.isConnected_compl_of_one_lt_rank (by simp)).isPreconnected
    rwa [compl_compl] at this
  have hb : Differentiable ℂ fun a : ℂ ↦ a / z9_b x₀ := by fun_prop
  have hb1 : Differentiable ℂ fun a : ℂ ↦ (a - 1) / z9_b x₀ := by fun_prop
  have hS : Differentiable ℂ fun a : ℂ ↦ n50_t282_S X (cexp (2 * π * I * a)) := by
    unfold n50_t282_S; fun_prop
  have hf : DifferentiableOn ℂ (fun a ↦ n50_t282_S X (cexp (2 * π * I * a)) /
      (1 - 2 * cexp (2 * π * I * a) ^ X)) U := fun a ha ↦
    ((hS a).div (by fun_prop) ha).differentiableWithinAt
  have hg : DifferentiableOn ℂ (fun a ↦ I * n33_P x₀ * cexp (-(π * I * a)) *
      (n29_FJ (π / 18) x₀ (a / z9_b x₀) -
        (n29_FI (π / 18) x₀ ((a - 1) / z9_b x₀) -
          cexp (2 * π * I * a) ^ X * n29_FI (π / 18) x₀ (a / z9_b x₀)) /
          (1 - 2 * cexp (2 * π * I * a) ^ X))) U := fun a ha ↦ by
    have h0 := n50_t282_int_diff hX0 hb a
    have h1 := n50_t282_int_diff hX0 hb1 a
    refine DifferentiableAt.differentiableWithinAt ?_
    refine ((differentiableAt_const _).mul (by fun_prop)).mul (h0.2.sub ?_)
    exact (h1.1.sub ((by fun_prop : DifferentiableAt ℂ
      (fun a : ℂ ↦ cexp (2 * π * I * a) ^ X) a).mul h0.1)).div (by fun_prop) ha
  have hV : IsOpen {a : ℂ | ‖2 * cexp (2 * π * I * a) ^ X‖ < 1} :=
    isOpen_lt (by fun_prop) continuous_const
  have hIV := n50_t282_I_mem hX0
  have hfg := Filter.eventually_of_mem (hV.mem_nhds hIV) fun a' ha' ↦ n50_t282_disc hX ha'
  have hIU : I ∈ U := n50_t282_ne_of_norm hIV
  exact (QSeries.Analytic.eventuallyEq_of_isPreconnected hUo subset_rfl hUp hf hg hIU ha
    hfg).eq_of_nhds

end MockTheta.N50
