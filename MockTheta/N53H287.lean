module

public import MockTheta.N53H286C
public import MockTheta.N50T282
import Mathlib.Tactic

/-!
# v257 Theorem 287: the radial limit of `F` at odd roots of unity for `θ_c < |θ| ≤ π`

Notation of `N50T282.lean` (v254 §2): `X ≥ 1` odd, `ζ = e^{2πi/X}` (`n47_q0 X`), `a ∈ ℝ`,
`z = e^{2πia}`, `S_X(z)` (`n50_t282_S`), `P`, `b` and the state integrals `I`, `J` at `x₀ = 1/X`.

On the path `x = 1/X + iε` (`n47_xe`) put `τ = πi(1/x − X) = πX²ε/(1 + iXε)` (`n53_h_tau`).
Then `τ ∈ 𝒯_{1/π}` and `τ → 0` as `ε → 0⁺` (`n53_h_tau_tendsto`), and the dual series of
Theorem Z are `W(p, T) = H(θ, 2 − 2a; τ)`, `W(p, p²T) = H(θ, 4 − 2a; τ)` with `e^{iθ} = z^X`
(`n53_h_W_eq`: `p = −e^{−τ}`, `−T = e^{iθ}e^{(2a−1)τ}`). Theorem 286 (1) gives the limits of both,
and the argument of `n50_t282_disc` (Theorem Z in strip form, Lemma R3 for the integrals) gives
**Theorem 287** (`n53_h287`).
-/

@[expose] public section

open Complex Finset Filter Topology Set
open scoped QTheory Real

noncomputable section

namespace MockTheta.N53

open MockTheta.N21 MockTheta.Z9 MockTheta.N29 MockTheta.N33 MockTheta.N47 MockTheta.N50
  QSeries.Modular

/-- **The dual series as `H`**: if `p = −e^{−τ}` and `−T = e^{iθ}e^{(1−c)τ}`, then
`W(p, T) = H(θ, c; τ)`. -/
lemma n53_h_W_eq {θ : ℝ} {c τ p T : ℂ} (hp : p = -cexp (-τ))
    (hT : -T = cexp (θ * I) * cexp ((1 - c) * τ)) : n21_W p T = n53_h_H θ c τ := by
  rw [n21_W, n53_h_H]
  congr 1
  ext k
  have hev : Even (k ^ 2 + k) := by
    rw [show k ^ 2 + k = k * (k + 1) by ring]; exact Nat.even_mul_succ_self k
  have hq : qPochhammer p (p ^ 2) k =
      ∏ j ∈ Finset.range k, (1 + cexp (-((2 * j + 1) * τ))) := by
    rw [qPochhammer]
    refine Finset.prod_congr rfl fun j _ ↦ ?_
    rw [hp, neg_sq, ← pow_mul, ← Complex.exp_nat_mul, neg_mul, sub_neg_eq_add, ← Complex.exp_add]
    congr 2; push_cast; ring
  rw [n53_h_term, hq, hT, hp, neg_pow, hev.neg_one_pow, one_mul, mul_pow, ← Complex.exp_nat_mul,
    ← Complex.exp_nat_mul, ← Complex.exp_nat_mul, ← Complex.exp_add, ← Complex.exp_add]
  congr 2
  push_cast; ring

/-- `τ = πi(1/x − X)`. -/
def n53_h_tau (X : ℕ) (x : ℂ) : ℂ := π * I * (1 / x - X)

lemma n53_h_tau_xe {X : ℕ} (hX : 0 < X) (ε : ℝ) :
    n53_h_tau X (n47_xe (1 / X) ε) = π * X ^ 2 * ε / (1 + I * X * ε) := by
  have hX' : (X : ℂ) ≠ 0 := Nat.cast_ne_zero.2 hX.ne'
  have h1 : (1 : ℂ) + I * X * ε ≠ 0 := by
    intro h
    have := congrArg Complex.re h
    simp at this
  have hx : n47_xe (1 / X) ε = (1 + I * X * ε) / X := by
    rw [n47_xe]; push_cast; field_simp
  rw [n53_h_tau, hx]
  field_simp
  ring_nf
  rw [I_sq]; ring

lemma n53_h_tau_mem {X : ℕ} (hX : 0 < X) {ε : ℝ} (hε : 0 < ε) :
    n53_h_tau X (n47_xe (1 / X) ε) ∈ n53_h_T (1 / π) := by
  have hpi := Real.pi_pos
  have hX1 : (1 : ℝ) ≤ X := by exact_mod_cast hX
  set D : ℝ := 1 + X ^ 2 * ε ^ 2 with hD
  have hD0 : 0 < D := by positivity
  have he : n53_h_tau X (n47_xe (1 / X) ε) =
      ((π * X ^ 2 * ε / D : ℝ) : ℂ) + ((-(π * X ^ 3 * ε ^ 2) / D : ℝ) : ℂ) * I := by
    rw [n53_h_tau_xe hX]
    have h1 : (1 : ℂ) + I * X * ε ≠ 0 := by
      intro h
      have := congrArg Complex.re h
      simp at this
    have hD' : (1 : ℂ) + X ^ 2 * ε ^ 2 ≠ 0 := by
      have : (((1 + X ^ 2 * ε ^ 2 : ℝ)) : ℂ) ≠ 0 := ofReal_ne_zero.2 hD0.ne'
      push_cast at this; exact this
    rw [div_eq_iff h1]
    simp only [hD]
    push_cast
    field_simp
    ring_nf
    rw [I_sq]; ring
  rw [he]
  refine ⟨by rw [add_re, ofReal_re, re_ofReal_mul, I_re, mul_zero, add_zero]; positivity, ?_⟩
  have hn : ‖((π * X ^ 2 * ε / D : ℝ) : ℂ) + ((-(π * X ^ 3 * ε ^ 2) / D : ℝ) : ℂ) * I‖ ^ 2 =
      π ^ 2 * X ^ 4 * ε ^ 2 / D := by
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_add_mul_I]
    field_simp
    rw [hD]
  rw [hn]
  simp only [add_im, ofReal_im, mul_im, ofReal_re, I_im, mul_one, I_re, mul_zero, add_zero,
    zero_add]
  rw [abs_div, abs_neg, abs_of_pos hD0, abs_of_pos (by positivity)]
  rw [show 1 / π * (π ^ 2 * X ^ 4 * ε ^ 2 / D) = π * X ^ 4 * ε ^ 2 / D by field_simp]
  refine div_le_div_of_nonneg_right ?_ hD0.le
  have : (X : ℝ) ^ 3 ≤ X ^ 4 := pow_le_pow_right₀ hX1 (by norm_num)
  have h2 : 0 < π * ε ^ 2 := by positivity
  nlinarith

lemma n53_h_tau_tendsto {X : ℕ} (hX : 0 < X) :
    Tendsto (fun ε : ℝ ↦ n53_h_tau X (n47_xe (1 / X) ε)) (𝓝[>] 0) (𝓝[n53_h_T (1 / π)] 0) := by
  refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
  · have hc : Continuous fun ε : ℝ ↦ (π : ℂ) * X ^ 2 * ε / (1 + I * X * ε) := by
      refine Continuous.div (by fun_prop) (by fun_prop) fun ε h ↦ ?_
      have := congrArg Complex.re h
      simp at this
    have := (hc.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Ioi 0))
    simp only [ofReal_zero, mul_zero, zero_div] at this
    exact this.congr fun ε ↦ (n53_h_tau_xe hX ε).symm
  · filter_upwards [self_mem_nhdsWithin] with ε hε using n53_h_tau_mem hX hε

/-- On the path, `p = −e^{−τ}` (`X` odd). -/
lemma n53_h_p_eq {X : ℕ} (hX : Odd X) {x : ℂ} :
    n21_p x = -cexp (-n53_h_tau X x) := by
  obtain ⟨m, rfl⟩ := hX
  rw [n21_p, qOf, n53_h_tau]
  have : 2 * π * I * (-1 / x / 2) = -(π * I * (1 / x - ((2 * m + 1 : ℕ) : ℂ))) +
      π * I + ((-(m : ℤ) - 1 : ℤ) : ℂ) * (2 * π * I) := by
    push_cast; ring
  rw [this, Complex.exp_add, Complex.exp_add, Complex.exp_pi_mul_I,
    Complex.exp_int_mul_two_pi_mul_I]
  ring

/-- On the path, `T = p·e^{2πia/x}` satisfies `−T = e^{iθ}e^{(2a−1)τ}` when `e^{iθ} = z^X`. -/
lemma n53_h_T_eq {X : ℕ} (hX : Odd X) {x : ℂ} (a : ℂ) {θ : ℝ}
    (hθ : cexp (θ * I) = cexp (2 * π * I * a) ^ X) :
    -(n21_p x * cexp (2 * π * I * a / x)) =
      cexp (θ * I) * cexp ((1 - (2 - 2 * a)) * n53_h_tau X x) := by
  rw [n53_h_p_eq hX, hθ, ← Complex.exp_nat_mul, neg_mul, neg_neg, ← Complex.exp_add,
    ← Complex.exp_add, n53_h_tau]
  congr 1
  ring

/-- **Theorem 287**: for `X` odd, `a ∈ ℝ`, `z = e^{2πia}`, `θ = arg z^X` with `θ_c < |θ|`,
`F(z; ζe^{−s}) → S_X(z)/(1 − 2z^X)` as `s → 0⁺`, and this limit equals
`iPe^{−πia}[J(a/b) − (I((a−1)/b) − z^X I(a/b))/(1 − 2z^X)]` at `x = 1/X`.

[formalises: v257 Theorem 287]

Scope: as stated (`|θ| ≤ π` holds for `θ = arg z^X`); `θ_c` is `n53_h_thetac`, the state
integrals are those of `n50_t282` (v254 Theorem 282). -/
theorem n53_h287 {X : ℕ} (hX : Odd X) (a : ℝ)
    (hθ : n53_h_thetac < |arg (cexp (2 * π * I * a) ^ X)|) :
    Tendsto (fun s : ℝ ↦ n21_F ((Real.exp (-s) : ℂ) * n47_q0 X) (cexp (2 * π * I * a)))
      (𝓝[>] 0)
      (𝓝 (n50_t282_S X (cexp (2 * π * I * a)) / (1 - 2 * cexp (2 * π * I * a) ^ X))) ∧
    n50_t282_S X (cexp (2 * π * I * a)) / (1 - 2 * cexp (2 * π * I * a) ^ X) =
      I * n33_P (n50_t282_x0 X) * cexp (-(π * I * a)) *
        (n29_FJ (π / 18) (n50_t282_x0 X) (a / z9_b (n50_t282_x0 X)) -
          (n29_FI (π / 18) (n50_t282_x0 X) ((a - 1) / z9_b (n50_t282_x0 X)) -
            cexp (2 * π * I * a) ^ X * n29_FI (π / 18) (n50_t282_x0 X) (a / z9_b (n50_t282_x0 X)))
            / (1 - 2 * cexp (2 * π * I * a) ^ X)) := by
  have hpi := Real.pi_pos
  have hX0 : 0 < X := hX.pos
  have hx0 := n50_t282_x0_pos hX0
  set z := cexp (2 * π * I * (a : ℂ)) with hz
  set w := z ^ X with hw
  set θ := arg w with hθdef
  have hz1 : ‖z‖ = 1 := by
    rw [hz, show 2 * π * I * (a : ℂ) = ((2 * π * a : ℝ) : ℂ) * I by push_cast; ring,
      Complex.norm_exp_ofReal_mul_I]
  have hw1 : ‖w‖ = 1 := by rw [hw, norm_pow, hz1, one_pow]
  have hθw : cexp (θ * I) = w := by
    have := Complex.norm_mul_exp_arg_mul_I w
    rwa [hw1, ofReal_one, one_mul] at this
  have hθw' : cexp (θ * I) = cexp (2 * π * I * a) ^ X := hθw
  have hθ1 : |θ| ≤ π := abs_le.2 ⟨(Complex.neg_pi_lt_arg w).le, Complex.arg_le_pi w⟩
  have hw2 : 1 - 2 * w ≠ 0 := fun h ↦ by
    have : ‖2 * w‖ = 2 := by rw [norm_mul, hw1]; norm_num
    rw [show 2 * w = 1 by linear_combination -h, norm_one] at this; norm_num at this
  have hid := (n50_t282 hX).1 a hw2
  refine ⟨?_, hid⟩
  set x₀ := n50_t282_x0 X with hx₀
  have hx : Tendsto (fun ε ↦ n47_xe (1 / X) ε) (𝓝[>] 0) (𝓝 x₀) := n47_xe_tendsto _
  -- the dual series
  have hH := fun c : ℂ ↦ (n53_h286_1 (K := 1 / π) (by positivity) c hθ hθ1).comp
    (n53_h_tau_tendsto hX0)
  rw [hθw] at hH
  have hW1 : Tendsto (fun ε ↦ n21_W (n21_p (n47_xe (1 / X) ε))
      (n21_p (n47_xe (1 / X) ε) * cexp (2 * π * I * a / n47_xe (1 / X) ε))) (𝓝[>] 0)
      (𝓝 (1 / (1 - 2 * w))) := by
    refine (hH (2 - 2 * a)).congr fun ε ↦ ?_
    rw [Function.comp_apply, eq_comm, n53_h_W_eq (n53_h_p_eq hX) (n53_h_T_eq hX a hθw')]
  have hW2 : Tendsto (fun ε ↦ n21_W (n21_p (n47_xe (1 / X) ε)) (n21_p (n47_xe (1 / X) ε) ^ 2 *
      (n21_p (n47_xe (1 / X) ε) * cexp (2 * π * I * a / n47_xe (1 / X) ε)))) (𝓝[>] 0)
      (𝓝 (1 / (1 - 2 * w))) := by
    refine (hH (4 - 2 * a)).congr fun ε ↦ ?_
    rw [Function.comp_apply, eq_comm]
    refine n53_h_W_eq (n53_h_p_eq hX) ?_
    rw [show -(n21_p (n47_xe (1 / X) ε) ^ 2 *
        (n21_p (n47_xe (1 / X) ε) * cexp (2 * π * I * a / n47_xe (1 / X) ε))) =
        n21_p (n47_xe (1 / X) ε) ^ 2 *
          -(n21_p (n47_xe (1 / X) ε) * cexp (2 * π * I * a / n47_xe (1 / X) ε)) by ring,
      n53_h_T_eq hX a hθw', n53_h_p_eq hX, neg_sq, ← Complex.exp_nat_mul,
      mul_left_comm, ← Complex.exp_add]
    congr 2; push_cast; ring
  -- the remaining factors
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
  have hpT : Tendsto (fun ε ↦ n21_p (n47_xe (1 / X) ε) * (n21_p (n47_xe (1 / X) ε) *
      cexp (2 * π * I * a / n47_xe (1 / X) ε))) (𝓝[>] 0) (𝓝 w) := by
    have := hp.mul hT
    simpa using this
  have R3 := (n47_lemmaR3 hx0).1
  have hu0 : ContinuousAt (fun x ↦ (a : ℂ) / z9_b x) x₀ :=
    continuousAt_const.div (n47_b_cont hx0) (n47_b_ne hx0)
  have hu1 : ContinuousAt (fun x ↦ ((a : ℂ) - 1) / z9_b x) x₀ :=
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
  have hF : Tendsto (fun ε ↦ n21_F (qOf (n47_xe (1 / X) ε)) z) (𝓝[>] 0)
      (𝓝 (n50_t282_S X z / (1 - 2 * w))) := by
    refine (hR.congr' (key.mono fun ε h ↦ h.symm)).trans_eq (congrArg _ ?_)
    rw [hid]
    simp only [hx₀, n50_t282_x0]
    ring
  -- from `ε` to `s = 2πε`
  have hs : Tendsto (fun s : ℝ ↦ s / (2 * π)) (𝓝[>] 0) (𝓝[>] 0) := by
    refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
    · have := ((continuous_id.div_const (2 * π)).tendsto 0).mono_left
        (nhdsWithin_le_nhds (s := Ioi (0 : ℝ)))
      simpa using this
    · filter_upwards [self_mem_nhdsWithin] with s hs
      exact div_pos hs (by positivity)
  refine (hF.comp hs).congr fun s ↦ ?_
  rw [Function.comp_apply, n50_t282_qOf_xe]
  congr 3
  field_simp

end MockTheta.N53
