module

public import MockTheta.N59F
public import MockTheta.N53H287
public import MockTheta.N56T288
public import MockTheta.N54AR
import Mathlib.Tactic

/-!
# v257 Corollary 119: growth of the dual series and of `F` at odd roots of unity

Notation of v257 §6 and `N53H287.lean`: `X` odd, `ζ = e^{2πi/X}` (`n47_q0 X`), `a ∈ ℝ`,
`z = e^{2πia}`, `θ = arg z^X` (`n59_th X a`), `s > 0`, `q = e^{−s}ζ`, `x = 1/X + is/2π`
(`n59_x X s`), `τ = X²s/(2(1 + iXs/2π))` (`n59_tau X s`), `p`, `T = p·e^{2πia/x}`,
`𝒲(T; p)`, `𝒲(p²T; p)` (`n59_W1`, `n59_W2`), `F(z; q)` (`n59_F`), `𝔖(θ, c; τ)` (`n59_fS`),
`σ(θ)` (`n50_p347_sigma`), `c_X(a)` (`N56.n56_cX (π/18) X a`).

* `n59_logfS`: `log|𝔖(θ, c; τ)| = 2σ(|θ|)/(X²s) + ½·log(1/s) + O(1)` (for `σ ≥ 0`);
* `n59_c119_a`, `n59_c119_b`, `n59_c119_c`: **v257 Corollary 119** (a), (b), (c);
* `n59_c119`: the whole corollary.
-/

@[expose] public section

open Complex Set Filter Topology
open scoped Real

noncomputable section

namespace MockTheta.N59

open MockTheta.N21 MockTheta.Z9 MockTheta.N29 MockTheta.N33 MockTheta.N45 MockTheta.N47
  MockTheta.N50 MockTheta.N53 MockTheta.N54 MockTheta.N56 QSeries.Modular

/-- `θ = arg z^X`, `z = e^{2πia}`. -/
def n59_th (X : ℕ) (a : ℝ) : ℝ := arg (cexp (2 * π * I * a) ^ X)

/-- `x = 1/X + is/(2π)`. -/
def n59_x (X : ℕ) (s : ℝ) : ℂ := n47_xe (1 / X) (s / (2 * π))

/-- `τ = X²s/(2(1 + iXs/2π))`. -/
def n59_tau (X : ℕ) (s : ℝ) : ℂ := X ^ 2 * s / (2 * (1 + I * X * s / (2 * π)))

/-- `𝒲(T; p)` on the path. -/
def n59_W1 (X : ℕ) (a s : ℝ) : ℂ :=
  n21_W (n21_p (n59_x X s)) (n21_p (n59_x X s) * cexp (2 * π * I * a / n59_x X s))

/-- `𝒲(p²T; p)` on the path. -/
def n59_W2 (X : ℕ) (a s : ℝ) : ℂ :=
  n21_W (n21_p (n59_x X s))
    (n21_p (n59_x X s) ^ 2 * (n21_p (n59_x X s) * cexp (2 * π * I * a / n59_x X s)))

/-- `F(z; e^{−s}ζ)`. -/
def n59_F (X : ℕ) (a s : ℝ) : ℂ :=
  n21_F ((Real.exp (-s) : ℂ) * n47_q0 X) (cexp (2 * π * I * a))

lemma n59_th_spec (X : ℕ) (a : ℝ) : cexp (n59_th X a * I) = cexp (2 * π * I * a) ^ X := by
  have hz1 : ‖cexp (2 * π * I * a)‖ = 1 := by
    rw [show 2 * π * I * (a : ℂ) = ((2 * π * a : ℝ) : ℂ) * I by push_cast; ring,
      Complex.norm_exp_ofReal_mul_I]
  have hw1 : ‖cexp (2 * π * I * a) ^ X‖ = 1 := by rw [norm_pow, hz1, one_pow]
  have := Complex.norm_mul_exp_arg_mul_I (cexp (2 * π * I * a) ^ X)
  rwa [hw1, ofReal_one, one_mul] at this

lemma n59_th_le (X : ℕ) (a : ℝ) : |n59_th X a| ≤ π :=
  abs_le.2 ⟨(Complex.neg_pi_lt_arg _).le, Complex.arg_le_pi _⟩

lemma n59_one_add_ne (r : ℝ) : (1 : ℂ) + (r : ℂ) * I ≠ 0 := by
  intro h; have := congrArg Complex.re h; simp at this

lemma n59_tau_eq {X : ℕ} (hX : 0 < X) (s : ℝ) : n53_h_tau X (n59_x X s) = n59_tau X s := by
  have hpi := Real.pi_pos
  have hX' : (X : ℂ) ≠ 0 := Nat.cast_ne_zero.2 hX.ne'
  have h1 : (1 : ℂ) + I * X * (s / (2 * π) : ℝ) ≠ 0 := by
    rw [show (1 : ℂ) + I * X * (s / (2 * π) : ℝ) = 1 + ((X * (s / (2 * π)) : ℝ) : ℂ) * I by
      push_cast; ring]
    exact n59_one_add_ne _
  have h2 : (1 : ℂ) + I * X * s / (2 * π) ≠ 0 := by
    rw [show (1 : ℂ) + I * X * s / (2 * π) = 1 + ((X * s / (2 * π)) : ℝ) * I by
      push_cast; ring]
    exact n59_one_add_ne _
  rw [n59_x, n53_h_tau_xe hX, n59_tau, div_eq_div_iff h1 (mul_ne_zero two_ne_zero h2)]
  push_cast
  field_simp

lemma n59_q_eq (X : ℕ) (s : ℝ) : qOf (n59_x X s) = (Real.exp (-s) : ℂ) * n47_q0 X := by
  rw [n59_x, n50_t282_qOf_xe]
  congr 3
  field_simp

lemma n59_hs : Tendsto (fun s : ℝ ↦ s / (2 * π)) (𝓝[>] 0) (𝓝[>] 0) := by
  refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
  · have := ((continuous_id.div_const (2 * π)).tendsto 0).mono_left
      (nhdsWithin_le_nhds (s := Ioi (0 : ℝ)))
    simpa using this
  · filter_upwards [self_mem_nhdsWithin] with s hs
    exact div_pos hs (by positivity)

lemma n59_tau_tendsto {X : ℕ} (hX : 0 < X) :
    Tendsto (n59_tau X) (𝓝[>] 0) (𝓝[n53_h_T (1 / π)] 0) :=
  ((n53_h_tau_tendsto hX).comp n59_hs).congr fun s ↦ n59_tau_eq hX s

lemma n59_x_tendsto (X : ℕ) : Tendsto (n59_x X) (𝓝[>] 0) (𝓝 (n50_t282_x0 X)) :=
  (n47_xe_tendsto _).comp n59_hs

lemma n59_W1_eq {X : ℕ} (hX : Odd X) (a s : ℝ) :
    n59_W1 X a s = n53_h_H (n59_th X a) (2 - 2 * a) (n59_tau X s) := by
  rw [← n59_tau_eq hX.pos, n59_W1]
  exact n53_h_W_eq (n53_h_p_eq hX) (n53_h_T_eq hX a (n59_th_spec X a))

lemma n59_W2_eq {X : ℕ} (hX : Odd X) (a s : ℝ) :
    n59_W2 X a s = n53_h_H (n59_th X a) (4 - 2 * a) (n59_tau X s) := by
  rw [← n59_tau_eq hX.pos, n59_W2]
  refine n53_h_W_eq (n53_h_p_eq hX) ?_
  rw [show -(n21_p (n59_x X s) ^ 2 *
      (n21_p (n59_x X s) * cexp (2 * π * I * a / n59_x X s))) =
      n21_p (n59_x X s) ^ 2 * -(n21_p (n59_x X s) * cexp (2 * π * I * a / n59_x X s)) by ring,
    n53_h_T_eq hX a (n59_th_spec X a), n53_h_p_eq hX, neg_sq, ← Complex.exp_nat_mul,
    mul_left_comm, ← Complex.exp_add]
  congr 2; push_cast; ring

lemma n59_Yp_ne {θ : ℝ} (hθ : |θ| ≤ π) : n45_Yp θ ≠ 0 := fun h ↦ by
  have := n45_one_le_norm_Yp θ hθ; rw [h, norm_zero] at this; linarith

/-- `𝔖(θ, c + 2; τ) = 𝔖(θ, c; τ)/Y₊(θ)`. -/
lemma n59_fS_add_two {θ : ℝ} (hθ : |θ| ≤ π) (c τ : ℂ) :
    n59_fS θ (c + 2) τ = n59_fS θ c τ / n45_Yp θ := by
  have hY := n59_Yp_ne hθ
  have e : cexp (-((c + 2) * n50_p347_up θ)) = cexp (-(c * n50_p347_up θ)) / n45_Yp θ := by
    rw [show -((c + 2) * n50_p347_up θ) = -(c * n50_p347_up θ) + -Complex.log (n45_Yp θ) by
      rw [n50_p347_up]; ring, Complex.exp_add, Complex.exp_neg (Complex.log (n45_Yp θ)),
      Complex.exp_log hY, div_eq_mul_inv]
  rw [n59_fS, n59_fS, e]; ring

/-- `|τ| = (X²s/2)/√(1 + (Xs/2π)²)`. -/
lemma n59_norm_tau (X : ℕ) (s : ℝ) :
    ‖n59_tau X s‖ = |X ^ 2 * s / 2| / Real.sqrt (1 ^ 2 + (X * s / (2 * π)) ^ 2) := by
  have hpi := Real.pi_pos
  have e : n59_tau X s =
      ((X ^ 2 * s / 2 : ℝ) : ℂ) / (((1 : ℝ) : ℂ) + ((X * s / (2 * π) : ℝ) : ℂ) * I) := by
    rw [n59_tau]; push_cast; field_simp
  rw [e, norm_div, Complex.norm_real, Real.norm_eq_abs, Complex.norm_add_mul_I]

set_option maxHeartbeats 1600000 in
-- many real-arithmetic side conditions in one context
/-- `log |𝔖(θ, c; τ)| = 2σ(|θ|)/(X²s) + ½·log(1/s) + O(1)` as `s → 0⁺`, for `σ(|θ|) ≥ 0`. -/
theorem n59_logfS {X : ℕ} (hX : 0 < X) (c : ℂ) {θ : ℝ} (hθ : |θ| < π)
    (hσ : 0 ≤ n50_p347_sigma |θ|) :
    ∃ C : ℝ, ∀ᶠ s in 𝓝[>] (0 : ℝ), |Real.log ‖n59_fS θ c (n59_tau X s)‖ -
      2 * n50_p347_sigma |θ| / (X ^ 2 * s) - 1 / 2 * Real.log (1 / s)| ≤ C := by
  have hpi := Real.pi_pos
  obtain ⟨C, hb, hC⟩ := n59_fS_norm_abs (K := 1 / π) c hθ
  set σ := n50_p347_sigma |θ| with hσdef
  set b := ‖n59_b |θ|‖ with hbdef
  have hX1 : (1 : ℝ) ≤ X := by exact_mod_cast hX
  have hX0 : (0 : ℝ) < X := by linarith
  set Q : ℝ := 1 + X ^ 2 with hQ
  set A := Real.exp (-|C|) * Real.sqrt (2 * π / (b * X ^ 2)) with hA
  set B := Real.exp |C| * Real.sqrt (2 * π * Q / (b * X ^ 2)) * Real.exp σ with hB
  have hA0 : 0 < A := mul_pos (Real.exp_pos _) (Real.sqrt_pos.2 (by positivity))
  have hAB : A ≤ B := by
    rw [hA, hB]
    have h1 : Real.exp (-|C|) ≤ Real.exp |C| * Real.exp σ := by
      rw [← Real.exp_add]; exact Real.exp_le_exp.2 (by linarith [abs_nonneg C])
    have h2 : Real.sqrt (2 * π / (b * X ^ 2)) ≤ Real.sqrt (2 * π * Q / (b * X ^ 2)) :=
      Real.sqrt_le_sqrt (div_le_div_of_nonneg_right (by nlinarith) (by positivity))
    calc Real.exp (-|C|) * Real.sqrt (2 * π / (b * X ^ 2))
        ≤ Real.exp |C| * Real.exp σ * Real.sqrt (2 * π * Q / (b * X ^ 2)) :=
          mul_le_mul h1 h2 (Real.sqrt_nonneg _) (by positivity)
      _ = _ := by ring
  refine ⟨|Real.log A| + |Real.log B|, ?_⟩
  have hs1 : ∀ᶠ s in 𝓝[>] (0 : ℝ), s < 1 :=
    nhdsWithin_le_nhds (Iio_mem_nhds one_pos)
  filter_upwards [hs1, self_mem_nhdsWithin] with s hs1 hs0
  have hs0 : 0 < s := hs0
  set u := X * s / (2 * π) with hu
  set m := X ^ 2 * s / 2 with hm
  set q := Real.sqrt (1 ^ 2 + u ^ 2) with hq
  have hm0 : 0 < m := by positivity
  have hq1 : 1 ≤ q := by
    rw [hq]; exact Real.le_sqrt_of_sq_le (by nlinarith)
  have hq2 : q ≤ 1 + u ^ 2 / 2 := by
    rw [hq]; exact Real.sqrt_le_iff.2 ⟨by positivity, by nlinarith⟩
  have hu2 : u ^ 2 / 2 / m ≤ 1 := by
    rw [div_le_one hm0, hu, hm]
    have : (X * s / (2 * π)) ^ 2 / 2 = X ^ 2 * s / 2 * (s / (4 * π ^ 2)) := by
      field_simp; ring
    rw [this]
    have : s / (4 * π ^ 2) ≤ 1 := by
      rw [div_le_one (by positivity)]; nlinarith [Real.pi_gt_three]
    exact mul_le_of_le_one_right (by positivity) this
  have hu0 : 0 ≤ u := by positivity
  have huX1 : u ≤ X := by
    rw [hu, div_le_iff₀ (by positivity)]; nlinarith [Real.pi_gt_three]
  have huX : u ^ 2 ≤ X ^ 2 := pow_le_pow_left₀ hu0 huX1 2
  have hqQ : q ≤ Q := by rw [hQ]; nlinarith [hq2, huX]
  have hL : ‖n59_tau X s‖ = m / q := by
    rw [n59_norm_tau, abs_of_pos hm0]
  have hT : n59_tau X s ∈ n53_h_T (1 / π) := by
    rw [← n59_tau_eq hX]; exact n53_h_tau_mem hX (div_pos hs0 (by positivity))
  obtain ⟨hlo, hhi⟩ := hC _ hT
  rw [hL] at hlo hhi
  have hq0 : 0 < q := by linarith
  have hb0 : b ≠ 0 := hb.ne'
  have hq0' : q ≠ 0 := hq0.ne'
  have hs0' : s ≠ 0 := hs0.ne'
  have hX0' : (X : ℝ) ≠ 0 := hX0.ne'
  have e1 : π / (b * (m / q)) = 2 * π * q / (b * X ^ 2) * (1 / s) := by
    rw [hm]; field_simp
  have e2 : σ / (m / q) = 2 * σ / (X ^ 2 * s) + σ * ((q - 1) / m) := by
    rw [hm]; field_simp; ring
  rw [e1, e2, Real.sqrt_mul (show (0 : ℝ) ≤ 2 * π * q / (b * X ^ 2) by positivity)] at hlo hhi
  set E := 2 * σ / (X ^ 2 * s) with hE
  have hgap : 0 ≤ σ * ((q - 1) / m) ∧ σ * ((q - 1) / m) ≤ σ := by
    refine ⟨mul_nonneg hσ (div_nonneg (by linarith) hm0.le), ?_⟩
    have : (q - 1) / m ≤ 1 := by
      calc (q - 1) / m ≤ u ^ 2 / 2 / m := div_le_div_of_nonneg_right (by linarith) hm0.le
        _ ≤ 1 := hu2
    exact mul_le_of_le_one_right hσ this
  have hsq1 : Real.sqrt (2 * π / (b * X ^ 2)) ≤ Real.sqrt (2 * π * q / (b * X ^ 2)) :=
    Real.sqrt_le_sqrt (div_le_div_of_nonneg_right (by nlinarith) (by positivity))
  have hsq2 : Real.sqrt (2 * π * q / (b * X ^ 2)) ≤ Real.sqrt (2 * π * Q / (b * X ^ 2)) :=
    Real.sqrt_le_sqrt (div_le_div_of_nonneg_right (by nlinarith [hqQ, hpi]) (by positivity))
  have hss : 0 ≤ Real.sqrt (1 / s) := Real.sqrt_nonneg _
  have hlow : A * Real.sqrt (1 / s) * Real.exp E ≤ ‖n59_fS θ c (n59_tau X s)‖ := by
    refine le_trans ?_ hlo
    rw [hA, Real.exp_add]
    have h3 : Real.exp E ≤ Real.exp E * Real.exp (σ * ((q - 1) / m)) :=
      le_mul_of_one_le_right (Real.exp_nonneg _) (Real.one_le_exp hgap.1)
    have hCl : Real.exp (-|C|) ≤ Real.exp (-C) := Real.exp_le_exp.2 (by
      linarith [le_abs_self C])
    have a1 := mul_le_mul hCl hsq1 (Real.sqrt_nonneg _) (Real.exp_nonneg _)
    have a2 := mul_le_mul_of_nonneg_right a1 hss
    have a3 := mul_le_mul a2 h3 (Real.exp_nonneg _) (by positivity)
    refine a3.trans (le_of_eq ?_)
    ring
  have hupp : ‖n59_fS θ c (n59_tau X s)‖ ≤ B * Real.sqrt (1 / s) * Real.exp E := by
    refine hhi.trans ?_
    rw [hB, Real.exp_add]
    have h3 : Real.exp (σ * ((q - 1) / m)) ≤ Real.exp σ := Real.exp_le_exp.2 hgap.2
    have hCu : Real.exp C ≤ Real.exp |C| := Real.exp_le_exp.2 (le_abs_self C)
    have a1 := mul_le_mul hCu (mul_le_mul_of_nonneg_right hsq2 hss) (by positivity)
      (Real.exp_nonneg _)
    have a3 := mul_le_mul a1 (mul_le_mul_of_nonneg_left h3 (Real.exp_nonneg E))
      (by positivity) (by positivity)
    refine a3.trans (le_of_eq ?_)
    ring
  have hpos : 0 < A * Real.sqrt (1 / s) * Real.exp E :=
    mul_pos (mul_pos hA0 (Real.sqrt_pos.2 (by positivity))) (Real.exp_pos _)
  have hl1 := Real.log_le_log hpos hlow
  have hl2 := Real.log_le_log (hpos.trans_le hlow) hupp
  have hlogA : Real.log (A * Real.sqrt (1 / s) * Real.exp E) =
      Real.log A + 1 / 2 * Real.log (1 / s) + E := by
    rw [Real.log_mul (by positivity) (Real.exp_pos _).ne', Real.log_exp,
      Real.log_mul hA0.ne' (Real.sqrt_pos.2 (by positivity)).ne', Real.log_sqrt (by positivity)]
    ring
  have hB0 : 0 < B := hA0.trans_le hAB
  have hlogB : Real.log (B * Real.sqrt (1 / s) * Real.exp E) =
      Real.log B + 1 / 2 * Real.log (1 / s) + E := by
    rw [Real.log_mul (by positivity) (Real.exp_pos _).ne', Real.log_exp,
      Real.log_mul hB0.ne' (Real.sqrt_pos.2 (by positivity)).ne', Real.log_sqrt (by positivity)]
    ring
  rw [hlogA] at hl1
  rw [hlogB] at hl2
  rw [abs_le]
  constructor <;> linarith [neg_abs_le (Real.log A), le_abs_self (Real.log B),
    abs_nonneg (Real.log A), abs_nonneg (Real.log B)]

/-- The two dual series on the path, for `|θ| < θ_c`. -/
lemma n59_W_asym {X : ℕ} (hX : Odd X) (a : ℝ) (hθ : |n59_th X a| < n53_h_thetac) :
    ∃ ε₁ ε₂ : ℝ → ℂ, Tendsto ε₁ (𝓝[>] 0) (𝓝 0) ∧ Tendsto ε₂ (𝓝[>] 0) (𝓝 0) ∧
      ∀ᶠ s in 𝓝[>] (0 : ℝ),
        n59_W1 X a s = n59_fS (n59_th X a) (2 - 2 * a) (n59_tau X s) * (1 + ε₁ s) ∧
        n59_W2 X a s =
          n59_fS (n59_th X a) (2 - 2 * a) (n59_tau X s) / n45_Yp (n59_th X a) * (1 + ε₂ s) := by
  have hpi := Real.pi_pos
  have hτ := n59_tau_tendsto hX.pos
  obtain ⟨ε₁, h1, e1⟩ := ((n59_h286_3 (K := 1 / π) (by positivity) (2 - 2 * a)).1 _ hθ).1
  obtain ⟨ε₂, h2, e2⟩ := ((n59_h286_3 (K := 1 / π) (by positivity) (4 - 2 * a)).1 _ hθ).1
  refine ⟨fun s ↦ ε₁ (n59_tau X s), fun s ↦ ε₂ (n59_tau X s), h1.comp hτ, h2.comp hτ, ?_⟩
  filter_upwards [hτ.eventually e1, hτ.eventually e2] with s h1 h2
  refine ⟨by rw [n59_W1_eq hX, h1], ?_⟩
  rw [n59_W2_eq hX, h2, show (4 - 2 * (a : ℂ)) = (2 - 2 * a) + 2 by ring,
    n59_fS_add_two (n59_th_le X a)]

lemma n59_sigma_pos {θ : ℝ} (hθ : |θ| < n53_h_thetac) : 0 < n50_p347_sigma |θ| := by
  obtain ⟨⟨-, hcπ⟩, -, hpos, -⟩ := n53_h_thetac_spec
  exact hpos _ ⟨abs_nonneg θ, by linarith⟩ hθ

/-- `|𝔖| → ∞` along the path, for `|θ| < θ_c`. -/
lemma n59_fS_path_atTop {X : ℕ} (hX : Odd X) (a : ℝ) (hθ : |n59_th X a| < n53_h_thetac) :
    Tendsto (fun s ↦ ‖n59_fS (n59_th X a) (2 - 2 * a) (n59_tau X s)‖) (𝓝[>] 0) atTop := by
  have hpi := Real.pi_pos
  have hτ := n59_tau_tendsto hX.pos
  obtain ⟨ε₁, h1, e1⟩ := ((n59_h286_3 (K := 1 / π) (by positivity) (2 - 2 * a)).1 _ hθ).1
  have hH := (((n59_h286_3 (K := 1 / π) (by positivity) (2 - 2 * a)).1 _ hθ).2.comp hτ)
  have hsm : ∀ᶠ s in 𝓝[>] (0 : ℝ), ‖ε₁ (n59_tau X s)‖ < 1 := by
    have := (h1.comp hτ).norm
    rw [norm_zero] at this
    exact this.eventually (gt_mem_nhds one_pos)
  refine tendsto_atTop_mono' _ ?_ (hH.atTop_div_const two_pos)
  filter_upwards [hτ.eventually e1, hsm] with s h hs
  simp only [Function.comp_apply]
  rw [h, norm_mul]
  have : ‖1 + ε₁ (n59_tau X s)‖ ≤ 2 := (norm_add_le _ _).trans (by rw [norm_one]; linarith)
  have h0 := norm_nonneg (n59_fS (n59_th X a) (2 - 2 * a) (n59_tau X s))
  rw [div_le_iff₀ two_pos]
  nlinarith

/-- Scope: `X` odd, `a ∈ ℝ`, `θ = arg z^X`, along `s → 0⁺`. `𝒲(T; p) = 𝔖(θ, 2 − 2a; τ)(1 + o(1))`
is written with an explicit `ε₁ → 0`; `|𝒲(T; p)| = (πX²ε)^{−1/2}e^{σ/(πX²ε)}e^{O(1)}` (with
`s = 2πε`) is written as `log|𝒲| = 2σ(|θ|)/(X²s) + ½·log(1/s) + O(1)`; `σ(θ)` is used at `|θ|`
(`σ` is even). For `θ_c < |θ| ≤ π` both series tend to `1/(1 − 2z^X)`.

[formalises: v257 Corollary 119 (a)] -/
theorem n59_c119_a {X : ℕ} (hX : Odd X) (a : ℝ) :
    (|n59_th X a| < n53_h_thetac →
      (∃ ε₁ : ℝ → ℂ, Tendsto ε₁ (𝓝[>] 0) (𝓝 0) ∧ ∀ᶠ s in 𝓝[>] (0 : ℝ),
        n59_W1 X a s = n59_fS (n59_th X a) (2 - 2 * a) (n59_tau X s) * (1 + ε₁ s)) ∧
      Tendsto (fun s ↦ n59_W2 X a s / n59_W1 X a s) (𝓝[>] 0)
        (𝓝 (1 / n45_Yp (n59_th X a))) ∧
      (∃ C : ℝ, ∀ᶠ s in 𝓝[>] (0 : ℝ), |Real.log ‖n59_W1 X a s‖ -
        2 * n50_p347_sigma |n59_th X a| / (X ^ 2 * s) - 1 / 2 * Real.log (1 / s)| ≤ C) ∧
      Tendsto (fun s ↦ ‖n59_W1 X a s‖) (𝓝[>] 0) atTop) ∧
    (n53_h_thetac < |n59_th X a| →
      Tendsto (n59_W1 X a) (𝓝[>] 0) (𝓝 (1 / (1 - 2 * cexp (2 * π * I * a) ^ X))) ∧
      Tendsto (n59_W2 X a) (𝓝[>] 0) (𝓝 (1 / (1 - 2 * cexp (2 * π * I * a) ^ X)))) := by
  have hpi := Real.pi_pos
  have hτ := n59_tau_tendsto hX.pos
  refine ⟨fun hθ ↦ ?_, fun hθ ↦ ?_⟩
  · obtain ⟨ε₁, ε₂, h1, h2, he⟩ := n59_W_asym hX a hθ
    have hY := n59_Yp_ne (n59_th_le X a)
    have hσ := n59_sigma_pos hθ
    have hθπ : |n59_th X a| < π := by
      obtain ⟨⟨-, hcπ⟩, -⟩ := n53_h_thetac_spec; linarith
    have hat := n59_fS_path_atTop hX a hθ
    have hsm : ∀ᶠ s in 𝓝[>] (0 : ℝ), ‖ε₁ s‖ < 1 / 2 := by
      have := h1.norm; rw [norm_zero] at this
      exact this.eventually (gt_mem_nhds (by norm_num))
    have hne : ∀ᶠ s in 𝓝[>] (0 : ℝ), n59_fS (n59_th X a) (2 - 2 * a) (n59_tau X s) ≠ 0 := by
      filter_upwards [hat.eventually (eventually_gt_atTop 0)] with s hs
      exact norm_pos_iff.1 hs
    have h1' : ∀ s, ‖ε₁ s‖ < 1 / 2 → 1 / 2 ≤ ‖1 + ε₁ s‖ ∧ ‖1 + ε₁ s‖ ≤ 2 := by
      intro s hs
      constructor
      · have := norm_sub_norm_le (1 : ℂ) (-ε₁ s)
        rw [norm_one, norm_neg, sub_neg_eq_add] at this; linarith
      · exact (norm_add_le _ _).trans (by rw [norm_one]; linarith)
    refine ⟨⟨ε₁, h1, he.mono fun s h ↦ h.1⟩, ?_, ?_, ?_⟩
    · have hlim : Tendsto (fun s ↦ (1 + ε₂ s) / (n45_Yp (n59_th X a) * (1 + ε₁ s)))
          (𝓝[>] 0) (𝓝 (1 / n45_Yp (n59_th X a))) := by
        have := ((tendsto_const_nhds (x := (1 : ℂ))).add h2).div
          ((tendsto_const_nhds (x := n45_Yp (n59_th X a))).mul
            ((tendsto_const_nhds (x := (1 : ℂ))).add h1)) (by rw [add_zero, mul_one]; exact hY)
        simp only [add_zero, mul_one] at this
        exact this
      refine hlim.congr' ?_
      filter_upwards [he, hne, hsm] with s h hn hs
      set S := n59_fS (n59_th X a) (2 - 2 * a) (n59_tau X s) with hS
      have h0 : 1 + ε₁ s ≠ 0 := fun h0 ↦ by
        have := (h1' s hs).1; rw [h0, norm_zero] at this; norm_num at this
      rw [h.1, h.2]
      field_simp
    · obtain ⟨C, hC⟩ := n59_logfS hX.pos (2 - 2 * a) hθπ hσ.le
      refine ⟨C + Real.log 2, ?_⟩
      filter_upwards [hC, he, hne, hsm] with s hc h hn hs
      obtain ⟨l1, l2⟩ := h1' s hs
      rw [h.1, norm_mul, Real.log_mul (norm_ne_zero_iff.2 hn) (by
        intro h0; rw [h0] at l1; norm_num at l1)]
      have g1 := Real.log_le_log (by norm_num) l1
      have g2 := Real.log_le_log (by linarith) l2
      rw [one_div, Real.log_inv] at g1
      rw [abs_le] at hc ⊢
      constructor <;> linarith
    · refine tendsto_atTop_mono' _ ?_ (hat.atTop_div_const two_pos)
      filter_upwards [he, hsm] with s h hs
      rw [h.1, norm_mul]
      have := (h1' s hs).1
      have h0 := norm_nonneg (n59_fS (n59_th X a) (2 - 2 * a) (n59_tau X s))
      rw [div_le_iff₀ two_pos]
      nlinarith
  · have hH := fun c : ℂ ↦ (n53_h286_1 (K := 1 / π) (by positivity) c hθ (n59_th_le X a)).comp hτ
    rw [n59_th_spec] at hH
    exact ⟨(hH (2 - 2 * a)).congr fun s ↦ (n59_W1_eq hX a s).symm,
      (hH (4 - 2 * a)).congr fun s ↦ (n59_W2_eq hX a s).symm⟩

/-- Theorem Z of v18 on the path. -/
lemma n59_key {X : ℕ} (hX : Odd X) (a : ℝ) : ∀ᶠ s in 𝓝[>] (0 : ℝ), n59_F X a s =
    I * n33_P (n59_x X s) * cexp (-(π * I * a)) *
      (n29_FJ (π / 18) (n59_x X s) (a / z9_b (n59_x X s)) -
        n29_FI (π / 18) (n59_x X s) ((a - 1) / z9_b (n59_x X s)) * n59_W1 X a s +
        n21_p (n59_x X s) * (n21_p (n59_x X s) * cexp (2 * π * I * a / n59_x X s)) *
          n29_FI (π / 18) (n59_x X s) (a / z9_b (n59_x X s)) * n59_W2 X a s) := by
  have hx0 := n50_t282_x0_pos hX.pos
  filter_upwards [n59_hs.eventually (n50_t282_ev_path hx0)] with s ⟨him, hδ'⟩
  have hδ : (0 : ℝ) < π / 18 := by positivity
  have := (n21_thmZ him hδ hδ' a).2.2.1
  rw [show n47_xe (1 / X) (s / (2 * π)) = n59_x X s from rfl, n59_q_eq] at this
  rw [n59_F, this, n59_W1, n59_W2]
  simp only [n29_FI, n29_FJ, show 0 < (n59_x X s).im from him, ↓reduceIte]
  rw [show n21_P (n59_x X s) = n33_P (n59_x X s) from n21_m_P him]

/-- The core of (b): `F = iPe^{−πia}𝔖(c_X + o(1)) + O(1)`, the `O(1)` term with `C ≥ 0`. -/
lemma n59_c119_core {X : ℕ} (hX : Odd X) (a : ℝ) (hθ : |n59_th X a| < n53_h_thetac) :
    ∃ o : ℝ → ℂ, Tendsto o (𝓝[>] 0) (𝓝 0) ∧ ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ s in 𝓝[>] (0 : ℝ),
      ‖n59_F X a s - I * n33_P (n50_t282_x0 X) * cexp (-(π * I * a)) *
        n59_fS (n59_th X a) (2 - 2 * a) (n59_tau X s) * (n56_cX (π / 18) X a + o s)‖ ≤ C := by
  have hX0 := hX.pos
  have hx0 := n50_t282_x0_pos hX0
  obtain ⟨ε₁, ε₂, h1, h2, he⟩ := n59_W_asym hX a hθ
  set x₀ := n50_t282_x0 X with hx₀
  set Y := n45_Yp (n59_th X a) with hYdef
  have hY : Y ≠ 0 := n59_Yp_ne (n59_th_le X a)
  have hP0 : n33_P x₀ ≠ 0 := n54_a_P_ne hx0
  have hx := n59_x_tendsto X
  have R3 := (n47_lemmaR3 hx0).1
  have hu0 : ContinuousAt (fun x ↦ (a : ℂ) / z9_b x) x₀ :=
    continuousAt_const.div (n47_b_cont hx0) (n47_b_ne hx0)
  have hu1 : ContinuousAt (fun x ↦ ((a : ℂ) - 1) / z9_b x) x₀ :=
    continuousAt_const.div (n47_b_cont hx0) (n47_b_ne hx0)
  have hJ := ((R3 _ hu0).2.tendsto).comp hx
  have hI0 := ((R3 _ hu0).1.tendsto).comp hx
  have hI1 := ((R3 _ hu1).1.tendsto).comp hx
  have hP := ((n33_differentiableAt_P (n50_t282_x0_slit hX0)).continuousAt.tendsto).comp hx
  have hp : Tendsto (fun s ↦ n21_p (n59_x X s)) (𝓝[>] 0) (𝓝 (-1)) := by
    have := (n50_t282_p_cont hX0).tendsto.comp hx
    rwa [n50_t282_p_x0 hX] at this
  have hTc : ContinuousAt (fun x ↦ n21_p x * cexp (2 * π * I * a / x)) x₀ :=
    (n50_t282_p_cont hX0).mul
      ((continuousAt_const.div continuousAt_id (n50_t282_x0_ne hX0)).cexp)
  have hT : Tendsto (fun s ↦ n21_p (n59_x X s) * cexp (2 * π * I * a / n59_x X s)) (𝓝[>] 0)
      (𝓝 (-cexp (2 * π * I * a) ^ X)) := by
    have := hTc.tendsto.comp hx
    rwa [n50_t282_T_x0 hX] at this
  have hpT := hp.mul hT
  rw [show (-1 : ℂ) * -cexp (2 * π * I * a) ^ X = cexp (2 * π * I * a) ^ X by ring] at hpT
  set Bf : ℝ → ℂ := fun s ↦
    -n29_FI (π / 18) (n59_x X s) ((a - 1) / z9_b (n59_x X s)) * (1 + ε₁ s) +
      n21_p (n59_x X s) * (n21_p (n59_x X s) * cexp (2 * π * I * a / n59_x X s)) *
        n29_FI (π / 18) (n59_x X s) (a / z9_b (n59_x X s)) * (1 + ε₂ s) / Y with hBf
  have hB : Tendsto Bf (𝓝[>] 0) (𝓝 (n56_cX (π / 18) X a)) := by
    have := ((hI1.neg).mul ((tendsto_const_nhds (x := (1 : ℂ))).add h1)).add
      (((hpT.mul hI0).mul ((tendsto_const_nhds (x := (1 : ℂ))).add h2)).div_const Y)
    convert this using 1
    · funext s; rfl
    · simp only [n56_cX, add_zero, mul_one, hYdef, n59_th, hx₀, n50_t282_x0]
  set o : ℝ → ℂ := fun s ↦ n33_P (n59_x X s) / n33_P x₀ * Bf s - n56_cX (π / 18) X a with ho
  have hoT : Tendsto o (𝓝[>] 0) (𝓝 0) := by
    have := ((hP.div_const (n33_P x₀)).mul hB).sub_const (n56_cX (π / 18) X a)
    rw [div_self hP0, one_mul, sub_self] at this
    exact this
  set Lm := I * n33_P x₀ * cexp (-(π * I * a)) *
    n29_FJ (π / 18) x₀ (a / z9_b x₀) with hLm
  have hJl : Tendsto (fun s ↦ I * n33_P (n59_x X s) * cexp (-(π * I * a)) *
      n29_FJ (π / 18) (n59_x X s) (a / z9_b (n59_x X s))) (𝓝[>] 0) (𝓝 Lm) :=
    ((tendsto_const_nhds.mul hP).mul tendsto_const_nhds).mul hJ
  refine ⟨o, hoT, ‖Lm‖ + 1, by positivity, ?_⟩
  filter_upwards [n59_key hX a, he, hJl.eventually (Metric.ball_mem_nhds _ one_pos)]
    with s hk h hb
  rw [dist_eq_norm] at hb
  have e : n59_F X a s - I * n33_P x₀ * cexp (-(π * I * a)) *
      n59_fS (n59_th X a) (2 - 2 * a) (n59_tau X s) * (n56_cX (π / 18) X a + o s) =
      I * n33_P (n59_x X s) * cexp (-(π * I * a)) *
        n29_FJ (π / 18) (n59_x X s) (a / z9_b (n59_x X s)) := by
    rw [hk, h.1, h.2]
    simp only [ho, hBf]
    field_simp
    ring
  rw [e]
  calc _ = ‖(I * n33_P (n59_x X s) * cexp (-(π * I * a)) *
        n29_FJ (π / 18) (n59_x X s) (a / z9_b (n59_x X s)) - Lm) + Lm‖ := by ring_nf
    _ ≤ _ := (norm_add_le _ _).trans (by linarith)

/-- Scope: `X` odd, `a ∈ ℝ`, `|θ| < θ_c` with `θ = arg z^X`, along `s → 0⁺`; `c_X(a)` is
`N56.n56_cX (π/18) X a` (`= −I((a−1)/b) + z^X·I(a/b)/Y₊(θ)` at `x = 1/X`). The `o(1)` is an
explicit `o(s) → 0`, the `O(1)` a constant bound; `P` is taken at `x = 1/X` (the text leaves
open whether at `x` or at `1/X`; the difference is in `o(1)`). "No radial limit" is
`¬∃ L, F → L`.

[formalises: v257 Corollary 119 (b)] -/
theorem n59_c119_b {X : ℕ} (hX : Odd X) (a : ℝ) (hθ : |n59_th X a| < n53_h_thetac) :
    (∃ o : ℝ → ℂ, Tendsto o (𝓝[>] 0) (𝓝 0) ∧ ∃ C : ℝ, ∀ᶠ s in 𝓝[>] (0 : ℝ),
      ‖n59_F X a s - I * n33_P (n50_t282_x0 X) * cexp (-(π * I * a)) *
        n59_fS (n59_th X a) (2 - 2 * a) (n59_tau X s) * (n56_cX (π / 18) X a + o s)‖ ≤ C) ∧
    (n56_cX (π / 18) X a ≠ 0 →
      (∃ C : ℝ, ∀ᶠ s in 𝓝[>] (0 : ℝ), |Real.log ‖n59_F X a s‖ -
        2 * n50_p347_sigma |n59_th X a| / (X ^ 2 * s) - 1 / 2 * Real.log (1 / s)| ≤ C) ∧
      ¬ ∃ L : ℂ, Tendsto (n59_F X a) (𝓝[>] 0) (𝓝 L)) := by
  obtain ⟨o, ho, C, hC0, hC⟩ := n59_c119_core hX a hθ
  refine ⟨⟨o, ho, C, hC⟩, fun hc ↦ ?_⟩
  have hx0 := n50_t282_x0_pos hX.pos
  have hP0 : n33_P (n50_t282_x0 X) ≠ 0 := n54_a_P_ne hx0
  have hσ := n59_sigma_pos hθ
  have hθπ : |n59_th X a| < π := by
    obtain ⟨⟨-, hcπ⟩, -⟩ := n53_h_thetac_spec; linarith
  set k := ‖n33_P (n50_t282_x0 X)‖ * ‖n56_cX (π / 18) X a‖ with hk
  have hk0 : 0 < k := mul_pos (norm_pos_iff.2 hP0) (norm_pos_iff.2 hc)
  have he1 : ‖cexp (-(π * I * a))‖ = 1 := by
    rw [show -((π : ℂ) * I * a) = ((-(π * a)) : ℝ) * I by push_cast; ring,
      Complex.norm_exp_ofReal_mul_I]
  have hat := n59_fS_path_atTop hX a hθ
  have hsm : ∀ᶠ s in 𝓝[>] (0 : ℝ), ‖o s‖ < ‖n56_cX (π / 18) X a‖ / 2 := by
    have := ho.norm; rw [norm_zero] at this
    exact this.eventually (gt_mem_nhds (by positivity))
  -- two-sided bound `k|𝔖|/4 ≤ |F| ≤ 2k|𝔖|`
  have hbd : ∀ᶠ s in 𝓝[>] (0 : ℝ),
      k * ‖n59_fS (n59_th X a) (2 - 2 * a) (n59_tau X s)‖ / 4 ≤ ‖n59_F X a s‖ ∧
      ‖n59_F X a s‖ ≤ 2 * k * ‖n59_fS (n59_th X a) (2 - 2 * a) (n59_tau X s)‖ := by
    filter_upwards [hC, hsm, hat.eventually (eventually_ge_atTop (4 * C / k))] with s h hs hl
    set S := ‖n59_fS (n59_th X a) (2 - 2 * a) (n59_tau X s)‖ with hS
    set M := I * n33_P (n50_t282_x0 X) * cexp (-(π * I * a)) *
      n59_fS (n59_th X a) (2 - 2 * a) (n59_tau X s) * (n56_cX (π / 18) X a + o s) with hM
    have hMn : ‖M‖ = ‖n33_P (n50_t282_x0 X)‖ * S * ‖n56_cX (π / 18) X a + o s‖ := by
      rw [hM, norm_mul, norm_mul, norm_mul, norm_mul, norm_I, he1]; ring
    have hc1 : ‖n56_cX (π / 18) X a‖ / 2 ≤ ‖n56_cX (π / 18) X a + o s‖ := by
      have := norm_sub_norm_le (n56_cX (π / 18) X a) (-o s)
      rw [norm_neg, sub_neg_eq_add] at this; linarith
    have hc2 : ‖n56_cX (π / 18) X a + o s‖ ≤ 3 / 2 * ‖n56_cX (π / 18) X a‖ :=
      (norm_add_le _ _).trans (by linarith)
    have hPn := norm_nonneg (n33_P (n50_t282_x0 X))
    have hS0 : 0 ≤ S := norm_nonneg _
    have hkS : 4 * C ≤ k * S := by
      rw [div_le_iff₀ hk0] at hl; linarith [mul_comm S k]
    have l1 : k * S / 2 ≤ ‖M‖ := by
      rw [hMn, hk]
      have := mul_le_mul_of_nonneg_left hc1 (mul_nonneg hPn hS0)
      nlinarith
    have l2 : ‖M‖ ≤ 3 / 2 * (k * S) := by
      rw [hMn, hk]
      have := mul_le_mul_of_nonneg_left hc2 (mul_nonneg hPn hS0)
      nlinarith
    have t1 : ‖M‖ ≤ ‖n59_F X a s‖ + ‖n59_F X a s - M‖ := by
      have := norm_le_insert' M (n59_F X a s); rwa [norm_sub_rev] at this
    have t2 : ‖n59_F X a s‖ ≤ ‖M‖ + ‖n59_F X a s - M‖ := norm_le_insert' _ _
    constructor <;> linarith
  refine ⟨?_, ?_⟩
  · obtain ⟨C', hC'⟩ := n59_logfS hX.pos (2 - 2 * a) hθπ hσ.le
    refine ⟨C' + |Real.log (k / 4)| + |Real.log (2 * k)|, ?_⟩
    filter_upwards [hC', hbd, hat.eventually (eventually_gt_atTop 0)] with s hc' h hpos
    set S := ‖n59_fS (n59_th X a) (2 - 2 * a) (n59_tau X s)‖ with hS
    have hkS : 0 < k * S / 4 := div_pos (mul_pos hk0 hpos) (by norm_num)
    have g1 := Real.log_le_log hkS h.1
    have g2 := Real.log_le_log (hkS.trans_le h.1) h.2
    rw [show k * S / 4 = k / 4 * S by ring,
      Real.log_mul (div_pos hk0 (by norm_num)).ne' hpos.ne'] at g1
    rw [Real.log_mul (mul_pos two_pos hk0).ne' hpos.ne'] at g2
    rw [abs_le] at hc' ⊢
    constructor <;> linarith [neg_abs_le (Real.log (k / 4)), le_abs_self (Real.log (2 * k)),
      abs_nonneg (Real.log (k / 4)), abs_nonneg (Real.log (2 * k))]
  · rintro ⟨L, hL⟩
    have hF : Tendsto (fun s ↦ ‖n59_F X a s‖) (𝓝[>] 0) atTop := by
      refine tendsto_atTop_mono' _ (hbd.mono fun s h ↦ h.1) ?_
      exact (hat.const_mul_atTop hk0).atTop_div_const (by norm_num)
    exact not_tendsto_nhds_of_tendsto_atTop hF _ hL.norm

/-- Scope: as stated, `c_X(a) = N56.n56_cX (π/18) X a`; it is `N56.n56_thm288` with `K = {a}`.

[formalises: v257 Corollary 119 (c)] -/
theorem n59_c119_c {a : ℝ} (h0 : 0 < a) (h1 : a < 1) :
    ∃ X₁ : ℕ, ∀ X : ℕ, Odd X → X₁ ≤ X → n56_cX (π / 18) X a ≠ 0 := by
  have hpi := Real.pi_pos
  obtain ⟨mK, -, -, -, X₀, h⟩ := n56_thm288 h0 h1 le_rfl
  refine ⟨X₀, fun X hX hX0 ↦ ?_⟩
  obtain ⟨ρ, -, -, -, -, -, hne, -⟩ :=
    h X hX hX0 a ⟨le_rfl, le_rfl⟩ (π / 18) (by positivity) (by linarith)
  exact hne

/-- Scope: the conjunction of `n59_c119_a`, `n59_c119_b` (for `|θ| < θ_c`) and `n59_c119_c`, with
the scope notes there.

[formalises: v257 Corollary 119] -/
theorem n59_c119 {X : ℕ} (hX : Odd X) (a : ℝ) :
    ((|n59_th X a| < n53_h_thetac →
      (∃ ε₁ : ℝ → ℂ, Tendsto ε₁ (𝓝[>] 0) (𝓝 0) ∧ ∀ᶠ s in 𝓝[>] (0 : ℝ),
        n59_W1 X a s = n59_fS (n59_th X a) (2 - 2 * a) (n59_tau X s) * (1 + ε₁ s)) ∧
      Tendsto (fun s ↦ n59_W2 X a s / n59_W1 X a s) (𝓝[>] 0)
        (𝓝 (1 / n45_Yp (n59_th X a))) ∧
      (∃ C : ℝ, ∀ᶠ s in 𝓝[>] (0 : ℝ), |Real.log ‖n59_W1 X a s‖ -
        2 * n50_p347_sigma |n59_th X a| / (X ^ 2 * s) - 1 / 2 * Real.log (1 / s)| ≤ C) ∧
      Tendsto (fun s ↦ ‖n59_W1 X a s‖) (𝓝[>] 0) atTop) ∧
    (n53_h_thetac < |n59_th X a| →
      Tendsto (n59_W1 X a) (𝓝[>] 0) (𝓝 (1 / (1 - 2 * cexp (2 * π * I * a) ^ X))) ∧
      Tendsto (n59_W2 X a) (𝓝[>] 0) (𝓝 (1 / (1 - 2 * cexp (2 * π * I * a) ^ X))))) ∧
    (|n59_th X a| < n53_h_thetac →
      (∃ o : ℝ → ℂ, Tendsto o (𝓝[>] 0) (𝓝 0) ∧ ∃ C : ℝ, ∀ᶠ s in 𝓝[>] (0 : ℝ),
        ‖n59_F X a s - I * n33_P (n50_t282_x0 X) * cexp (-(π * I * a)) *
          n59_fS (n59_th X a) (2 - 2 * a) (n59_tau X s) * (n56_cX (π / 18) X a + o s)‖ ≤ C) ∧
      (n56_cX (π / 18) X a ≠ 0 →
        (∃ C : ℝ, ∀ᶠ s in 𝓝[>] (0 : ℝ), |Real.log ‖n59_F X a s‖ -
          2 * n50_p347_sigma |n59_th X a| / (X ^ 2 * s) - 1 / 2 * Real.log (1 / s)| ≤ C) ∧
        ¬ ∃ L : ℂ, Tendsto (n59_F X a) (𝓝[>] 0) (𝓝 L))) ∧
    (0 < a → a < 1 → ∃ X₁ : ℕ, ∀ Y : ℕ, Odd Y → X₁ ≤ Y → n56_cX (π / 18) Y a ≠ 0) :=
  ⟨n59_c119_a hX a, n59_c119_b hX a, fun h0 h1 ↦ n59_c119_c h0 h1⟩

end MockTheta.N59
