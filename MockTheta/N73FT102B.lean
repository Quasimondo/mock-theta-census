module

public import MockTheta.N73FT101C
public import MockTheta.N73FT102
public import MockTheta.N73EM4
import Mathlib.Tactic

/-!
# v96 Theorem 102 (b): the period relation below the axis

Notation of `MockTheta.N73FT101C` and `MockTheta.N73EM4`: `Im x < 0`, `Q = e^{−2πix}`,
`Q^{1/4} = e^{−πix/2}`, `P = e^{πi/x}`, `Q̃ = P² = e^{2πi/x}`. The lattice values `u_k = Ĝ(−Qᵏ)` of
v85 are taken as the values of the solution `Ĝ^{(1)}` of v86 (`n73e_G4a`) at `z = −Qᵏ`
(by v90 §0 item 2 the common value of the three solutions there), and
`g(x) = (Q^{−11/60}u₀, Q^{−59/60}u₋₁)` (`n73f_gB1`, `n73f_gB2`).

* `n73f_G4a_rec`: the three-term relation `u₋₂ = Q²(u₀ − 1) + Q·u₋₁` (`L₋₁𝒰_{−r} = 1` at `z = −1`);
* `n73f_theorem102b`: **Theorem 102 (b)**, `g(x) = x⁻¹N·g(−1/x) + ψ(x)`, from Observation M4 at
  `a = ½`, `½ + x`, the splitting of the law and the coefficients of Theorem 101.
-/

@[expose] public section

open Complex Set Filter Topology
open scoped Real

noncomputable section

namespace MockTheta.N73

open MockTheta.Z9 MockTheta.N20 MockTheta.N21 MockTheta.N33 MockTheta.N34 MockTheta.N55
  QSeries.AppellLerch QSeries.Modular

variable {x : ℂ}

/-- `j(−s^{2+4m}·…)`: the values `θ_{s⁴}(−s²·z)` at `z = −s^{−4m}` do not vanish. -/
lemma n73f_theta_lat {s : ℂ} (hs0 : s ≠ 0) (hs : ‖s‖ < 1) (m : ℕ) :
    n20_theta (s ^ 4) (-s ^ 2 * (-1 / (s ^ 4) ^ m)) ≠ 0 := by
  unfold n20_theta
  have hz : -(-s ^ 2 * (-1 / (s ^ 4) ^ m)) = -(s ^ 2 / s ^ (4 * m)) := by
    rw [← pow_mul]; ring
  rw [hz]
  have hz0 : -(s ^ 2 / s ^ (4 * m)) ≠ 0 := by
    exact neg_ne_zero.2 (div_ne_zero (pow_ne_zero _ hs0) (pow_ne_zero _ hs0))
  have hB : ‖s ^ 4‖ < 1 := by
    rw [norm_pow]; exact pow_lt_one₀ (norm_nonneg s) hs (by norm_num)
  refine jTheta_ne_zero (pow_ne_zero _ hs0) hB hz0 ?_
  refine n55_ne_zpow hs0 hs (m := 2 - 4 * m) (n := 4) ?_ (by simp) (fun k h ↦ by omega)
  rw [norm_neg, norm_div, norm_pow, norm_pow, zpow_sub₀ (norm_ne_zero_iff.2 hs0)]
  norm_cast

lemma n73f_G4a_U {s : ℂ} (hs0 : s ≠ 0) (hs : ‖s‖ < 1) (m : ℕ) :
    n73e_G4a s (-1 / (s ^ 4) ^ m) = n20_U (s ^ 4) (-s ^ 2) (-1 / (s ^ 4) ^ m) := by
  have hz : (-1 / (s ^ 4) ^ m : ℂ) ≠ 0 := div_ne_zero (by norm_num) (pow_ne_zero _ (by simpa))
  have h := n55_G1_eq hs0 hs (n73e_zeta_ne hz) (by rw [n73e_sq_half]; exact n73f_theta_lat hs0 hs m)
  rw [n73e_G4a, h, n73e_sq_half]

/-- The three-term relation of the lattice values of `Ĝ^{(1)}` at the nome `B = s⁴`:
`Ĝ(−B^{−2}) = B²(Ĝ(−1) − 1) + B·Ĝ(−B^{−1})`. -/
lemma n73f_G4a_rec {s : ℂ} (hs0 : s ≠ 0) (hs : ‖s‖ < 1) :
    n73e_G4a s (-1 / (s ^ 4) ^ 2) =
      (s ^ 4) ^ 2 * (n73e_G4a s (-1) - 1) + s ^ 4 * n73e_G4a s (-1 / s ^ 4) := by
  have hB0 : s ^ 4 ≠ 0 := pow_ne_zero _ hs0
  have hB : ‖s ^ 4‖ < 1 := by rw [norm_pow]; exact pow_lt_one₀ (norm_nonneg s) hs (by norm_num)
  have hμ : ∀ k : ℤ, -s ^ 2 ≠ (s ^ 4) ^ k :=
    n55_ne_zpow hs0 hs (m := 2) (n := 4) (by simp) (by simp) (fun k h ↦ by omega)
  have h0 := n73f_G4a_U hs0 hs 0
  have h1 := n73f_G4a_U hs0 hs 1
  have h2 := n73f_G4a_U hs0 hs 2
  simp only [pow_zero, div_one, pow_one] at h0 h1
  have hθ := n73f_theta_lat hs0 hs 0
  simp only [pow_zero, div_one] at hθ
  have hL := n20c_L_U hB0 hB (neg_ne_zero.2 (pow_ne_zero _ hs0)) hμ (by norm_num : (-1 : ℂ) ≠ 0) hθ
  unfold MockTheta.V89.ve_L at hL
  rw [h0, h1, h2]
  set U0 := n20_U (s ^ 4) (-s ^ 2) (-1)
  set U1 := n20_U (s ^ 4) (-s ^ 2) (-1 / s ^ 4)
  set U2 := n20_U (s ^ 4) (-s ^ 2) (-1 / (s ^ 4) ^ 2)
  have hL' : U2 = (s ^ 4) ^ 2 * (U0 - 1 + U1 / s ^ 4) := by
    field_simp at hL ⊢
    linear_combination -hL
  rw [hL']
  field_simp

/-- `a = c + kx ∉ x/2 + ℤ + xℤ` for real `c` (below the axis). -/
lemma n73f_notL_half (hx : x.im < 0) {c : ℂ} (hc : c.im = 0) (k : ℤ) :
    c + k * x ∉ n73d_L x (x / 2) := by
  rintro ⟨m, n, h⟩
  have h1 := congrArg Complex.im h
  simp only [add_im, hc, mul_im, intCast_re, intCast_im, zero_mul, add_zero,
    div_ofNat_im, zero_add] at h1
  have h2 : ((2 * k - 2 * n : ℤ) : ℝ) * x.im = x.im := by push_cast; linarith
  have h3 : ((2 * k - 2 * n : ℤ) : ℝ) = 1 := by
    have := mul_right_cancel₀ hx.ne (h2.trans (one_mul _).symm)
    exact this
  have h4 : (2 * k - 2 * n : ℤ) = 1 := by exact_mod_cast h3
  omega

/-- `g₁(x) = Q^{−11/60}·Ĝ(−1)`, `Q = e^{−2πix}`, `Ĝ = Ĝ^{(1)}` at `Q^{1/4} = e^{−πix/2}`. -/
def n73f_gB1 (x : ℂ) : ℂ := qOf (11 / 60 * x) * n73e_G4a (cexp (-(π * I * x / 2))) (-1)

/-- `g₂(x) = Q^{−59/60}·Ĝ(−Q^{−1})`, `−Q^{−1} = e^{2πi(½ + x)}`. -/
def n73f_gB2 (x : ℂ) : ℂ :=
  qOf (59 / 60 * x) * n73e_G4a (cexp (-(π * I * x / 2))) (cexp (2 * π * I * (1 / 2 + x)))

/-- `ψ₁(x) = Q^{−11/60}·ψ^{raw}(½)` below the axis, along the line `(δ, h₀)`. -/
def n73f_psiB1 (x : ℂ) (δ h₀ : ℝ) : ℂ := qOf (11 / 60 * x) * n73f_psiraw x δ h₀ (1 / 2)

/-- `ψ₂(x) = Q^{−59/60}·ψ^{raw}(½ + x)` below the axis. -/
def n73f_psiB2 (x : ℂ) (δ h₀ : ℝ) : ℂ := qOf (59 / 60 * x) * n73f_psiraw x δ h₀ (1 / 2 + x)

/-- **v96 Theorem 102 (b)** (the period relation below the axis): for `Im x < 0`,
`g(x) = x⁻¹N·g(−1/x) + ψ(x)`, `N = (2/√5)·[−s₂, s₁; s₁, s₂]`, `s_j = sin(jπ/5)`.

Scope: `g = (n73f_gB1, n73f_gB2)` with the lattice values `Ĝ(−Qᵏ)` taken as the values of
`Ĝ^{(1)} = n73e_G4a` (at `Q^{1/4} = e^{−πix/2}`; v90 §0 item 2 says the three solutions agree
there, which is not formalised, nor the identification with the double sums `n73f_uA`);
`ψ = (n73f_psiB1, n73f_psiB2)` built from `ψ^{raw} = ν₀^♭·{ℬ₀′(½) − (2πi/x)I(v)}`
(`n73f_psiraw`, `ν₀^♭ = ν₀^{el}` by `n73f_N91_eq`) along any line `(δ, h₀)` admissible for the
strip `0` at `c₀ = ½` (such lines exist).
[formalises: v96 Theorem 102 (b)] -/
theorem n73f_theorem102b (hx : x.im < 0) :
    (∃ δ h₀ : ℝ, n34_l_adm x (1 / 2) 0 δ h₀) ∧
    ∀ δ h₀ : ℝ, n34_l_adm x (1 / 2) 0 δ h₀ →
      n73f_gB1 x = x⁻¹ * (-(2 / (√5 : ℝ) * Real.sin (2 * π / 5)) * n73f_gB1 (-1 / x) +
          2 / (√5 : ℝ) * Real.sin (π / 5) * n73f_gB2 (-1 / x)) + n73f_psiB1 x δ h₀ ∧
      n73f_gB2 x = x⁻¹ * (2 / (√5 : ℝ) * Real.sin (π / 5) * n73f_gB1 (-1 / x) +
          2 / (√5 : ℝ) * Real.sin (2 * π / 5) * n73f_gB2 (-1 / x)) + n73f_psiB2 x δ h₀ := by
  refine ⟨n73e_half_adm_lower hx, fun δ h₀ hadm ↦ ?_⟩
  have hx0 := slitPlane_ne_zero (n33_lower_slit hx)
  set sP := cexp (π * I / (2 * x)) with hsP
  have hsP4 : sP ^ 4 = n73e_P x ^ 2 := by
    rw [hsP, n73d_P2_eq, ← Complex.exp_nat_mul]; congr 1; push_cast; field_simp; norm_num
  have hsP0 : sP ≠ 0 := Complex.exp_ne_zero _
  have hsPn : ‖sP‖ < 1 := by
    have h := n73d_norm_P2 hx
    rw [← hsP4, norm_pow] at h
    exact (pow_lt_one_iff_of_nonneg (norm_nonneg _) (by norm_num)).1 h
  -- the relation at the nome `P²`
  have hrec := n73f_G4a_rec hsP0 hsPn
  rw [hsP4, ← pow_mul] at hrec
  norm_num at hrec
  -- Observation M4 at `a = ½`, `½ + x`
  have M := n73e_obsM4_line hx hadm
  have m1 := (M (1 / 2)).1 (by simpa using n73f_notL_half hx (c := 1 / 2) (by simp) 0)
  have m2 := (M (1 / 2 + x)).1 (by simpa using n73f_notL_half hx (c := 1 / 2) (by simp) 1)
  rw [n73f_L91_split n73f_T_half (by rw [← hsP]; exact hrec)] at m1
  rw [n73f_L91_split (n73f_T_half_x hx0) (by rw [← hsP]; exact hrec)] at m2
  rw [show 2 * π * I * (1 / 2 : ℂ) = π * I by ring, Complex.exp_pi_mul_I] at m1
  obtain ⟨cA1, cB1, cA2, cB2⟩ := n73f_obsM10_coeff hx
  -- the values at `−1/x`
  have hs' : cexp (-(π * I * (-1 / x) / 2)) = sP := by rw [hsP]; congr 1; field_simp
  have hz' : cexp (2 * π * I * (1 / 2 + -1 / x)) = -1 / n73e_P x ^ 2 := by
    rw [n73d_P2_eq, show 2 * π * I * (1 / 2 + -1 / x) = π * I + -(2 * π * I / x) by ring,
      Complex.exp_add, Complex.exp_pi_mul_I, Complex.exp_neg]
    ring
  have g1' : n73f_gB1 (-1 / x) = qOf (-(11 / 60) / x) * n73e_G4a sP (-1) := by
    rw [n73f_gB1, hs']; congr 2; ring
  have g2' : n73f_gB2 (-1 / x) = qOf (-(59 / 60) / x) * n73e_G4a sP (-1 / n73e_P x ^ 2) := by
    rw [n73f_gB2, hs', hz']; congr 2; ring
  have q1 := n73f_qOf_mul_neg (11 / 60 * x)
  have q2 := n73f_qOf_mul_neg (59 / 60 * x)
  rw [show -(11 / 60 * x) = -(11 / 60) * x by ring] at q1
  rw [show -(59 / 60 * x) = -(59 / 60) * x by ring] at q2
  rw [g1', g2']
  have inv : ∀ {A R : ℂ}, x * A = R → A = x⁻¹ * R := fun h ↦ by rw [← h]; field_simp
  set u0 := n73e_G4a sP (-1)
  set u1 := n73e_G4a sP (-1 / n73e_P x ^ 2)
  constructor
  · rw [n73f_gB1, n73f_psiB1, m1, inv cA1, inv cB1]
    linear_combination (x⁻¹ * (-(2 / (√5 : ℝ) * Real.sin (2 * π / 5)) * qOf (-(11 / 60) / x) * u0 +
      2 / (√5 : ℝ) * Real.sin (π / 5) * qOf (-(59 / 60) / x) * u1)) * q1
  · rw [n73f_gB2, n73f_psiB2, m2, inv cA2, inv cB2]
    linear_combination (x⁻¹ * (2 / (√5 : ℝ) * Real.sin (π / 5) * qOf (-(11 / 60) / x) * u0 +
      2 / (√5 : ℝ) * Real.sin (2 * π / 5) * qOf (-(59 / 60) / x) * u1)) * q2

/-- The lattice recursion at `z = −Q`: `u₁ = 1 − u₀ + u₋₁/Q` (`Q = s⁴`, `u_k = Ĝ^{(1)}(−Qᵏ)`). -/
lemma n73f_G4a_rec1 {s : ℂ} (hs0 : s ≠ 0) (hs : ‖s‖ < 1) :
    n73e_G4a s (-(s ^ 4)) = 1 - n73e_G4a s (-1) + n73e_G4a s (-1 / s ^ 4) / s ^ 4 := by
  have hB0 : s ^ 4 ≠ 0 := pow_ne_zero _ hs0
  have hB : ‖s ^ 4‖ < 1 := by rw [norm_pow]; exact pow_lt_one₀ (norm_nonneg s) hs (by norm_num)
  have hμ : ∀ k : ℤ, -s ^ 2 ≠ (s ^ 4) ^ k :=
    n55_ne_zpow hs0 hs (m := 2) (n := 4) (by simp) (by simp) (fun k h ↦ by omega)
  have hθ : n20_theta (s ^ 4) (-s ^ 2 * -(s ^ 4)) ≠ 0 := by
    unfold n20_theta
    rw [show -(-s ^ 2 * -(s ^ 4)) = -s ^ 6 by ring]
    refine jTheta_ne_zero hB0 hB (neg_ne_zero.2 (pow_ne_zero _ hs0)) ?_
    exact n55_ne_zpow hs0 hs (m := 6) (n := 4) (by simp) (by simp) (fun k h ↦ by omega)
  have hz : (-(s ^ 4) : ℂ) ≠ 0 := neg_ne_zero.2 hB0
  have hG : n73e_G4a s (-(s ^ 4)) = n20_U (s ^ 4) (-s ^ 2) (-(s ^ 4)) := by
    have h := n55_G1_eq hs0 hs (n73e_zeta_ne hz) (by rw [n73e_sq_half]; exact hθ)
    rw [n73e_G4a, h, n73e_sq_half]
  have h0 := n73f_G4a_U hs0 hs 0
  have h1 := n73f_G4a_U hs0 hs 1
  simp only [pow_zero, div_one, pow_one] at h0 h1
  have hL := n20c_L_U hB0 hB (neg_ne_zero.2 (pow_ne_zero _ hs0)) hμ hz hθ
  unfold MockTheta.V89.ve_L at hL
  rw [show -(s ^ 4) / s ^ 4 = -1 by field_simp,
    show -(s ^ 4) / (s ^ 4) ^ 2 = -1 / s ^ 4 by field_simp] at hL
  rw [hG, h0, h1]
  set U0 := n20_U (s ^ 4) (-s ^ 2) (-1)
  set U1 := n20_U (s ^ 4) (-s ^ 2) (-1 / s ^ 4)
  set Um := n20_U (s ^ 4) (-s ^ 2) (-(s ^ 4))
  field_simp at hL ⊢
  linear_combination hL

/-- **Observation M10** of v93, whole: below the axis the coefficients of the law at `a = ½`,
`½ + x` are `x·A = N_{j1}Q^{e_j}Q̃^{−e₁}`, `x·B = N_{j2}Q^{e_j}Q̃^{−e₂}`; hence the period relation
`g(x) = x⁻¹N·g(−1/x) + ψ(x)`; and at `a = ½ − x` the lattice value is `u₁ = 1 − u₀ + u₋₁/Q`.

Scope: as in `n73f_obsM10_coeff` (`A`, `B` = `n73f_A10`, `n73f_B10`, read off from the law by
`n73f_L91_split`) and `n73f_theorem102b` (lattice values as values of `Ĝ^{(1)} = n73e_G4a`); the
last clause is stated for `Ĝ^{(1)}` at any nome `Q = s⁴`, `0 < |s| < 1`; "not of this form" is a
remark and not formalised. The numerical verification is not formalised.
[formalises: v93 Observation M10] -/
theorem n73f_obsM10 :
    (∀ x : ℂ, type_of% (n73f_obsM10_coeff (x := x))) ∧
    (∀ x : ℂ, type_of% (n73f_theorem102b (x := x))) ∧
    (∀ s : ℂ, s ≠ 0 → ‖s‖ < 1 →
      n73e_G4a s (-(s ^ 4)) = 1 - n73e_G4a s (-1) + n73e_G4a s (-1 / s ^ 4) / s ^ 4) :=
  ⟨fun _ hx ↦ n73f_obsM10_coeff hx, fun _ hx ↦ n73f_theorem102b hx,
    fun _ hs0 hs ↦ n73f_G4a_rec1 hs0 hs⟩

end MockTheta.N73
