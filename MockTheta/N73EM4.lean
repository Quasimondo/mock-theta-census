module

public import MockTheta.N73ET91c
public import MockTheta.N55AObsM5
import Mathlib.Tactic

/-!
# v86 Observation M4: the law of the integrals permutes the three solutions

Notation of `MockTheta.N73ET91b` and `MockTheta.N55AObsM5`. The three solutions of v86 at the nome
`Q = s⁴` are `Ĝ^{(k)} = n55_G1, n55_G2, n55_G3` (functions of `ζ`, `z = −ζ²`); as functions of
`z` we take `ζ = i·z^{1/2}` (`n73e_G4a`, `n73e_G4b`, `n73e_G4c`; `Ĝ_d` is even in `ζ`).
Below the axis
`Q = e^{−2πix}` with `Q^{1/4} = e^{−πix/2}`, and `P² = e^{2πi/x}` with `(P²)^{1/4} = e^{πi/(2x)}`.

Proof as in the Corollary of v89 §4: `Ĝ^{(1)}, Ĝ^{(2)}, Ĝ^{(3)} = 𝒰_{−Q^{1/2}}, 𝒰_{Q^{1/2}}, 𝒰_{−1}`
(`n55_G1_eq` …, from Theorem 92 of v90), the directions `α = ½ − x/2, −x/2, ½` go to
`ν = e^{2πiα/x} = −P, −1, P`, and Theorem 91 (b) for `𝒰` (`n73e_theorem91_b_U`) is the law.
-/

@[expose] public section

open Complex Set Filter Topology
open scoped Real

noncomputable section

namespace MockTheta.N73

open MockTheta.Z9 MockTheta.N20 MockTheta.N27 MockTheta.N33 MockTheta.N34 MockTheta.N55
  QSeries.AppellLerch

variable {x : ℂ}

/-- `Ĝ^{(1)}` of v86 at the nome `s⁴` as a function of `z`, with `ζ = i·z^{1/2}` (`z = −ζ²`). -/
def n73e_G4a (s z : ℂ) : ℂ := n55_G1 s (I * z ^ (1 / 2 : ℂ))

/-- `Ĝ^{(2)}` of v86 as a function of `z`. -/
def n73e_G4b (s z : ℂ) : ℂ := n55_G2 s (I * z ^ (1 / 2 : ℂ))

/-- `Ĝ^{(3)}` of v86 as a function of `z`. -/
def n73e_G4c (s z : ℂ) : ℂ := n55_G3 s (I * z ^ (1 / 2 : ℂ))

lemma n73e_sq_half (z : ℂ) : -(I * z ^ (1 / 2 : ℂ)) ^ 2 = z := by
  rw [mul_pow, I_sq, one_div, Complex.cpow_ofNat_inv_pow]; ring

lemma n73e_zeta_ne {z : ℂ} (hz : z ≠ 0) : I * z ^ (1 / 2 : ℂ) ≠ 0 :=
  mul_ne_zero I_ne_zero fun h ↦ hz ((Complex.cpow_eq_zero_iff _ _).1 h).1

/-- One step: if `G = 𝒰^Q_μ` and `G_P = 𝒰^{P²}_ν` off the spirals, the law `G = L[G_P]` holds. -/
lemma n73e_M4_step (hx : x.im < 0) {δ h₀ : ℝ} (hadm : n34_l_adm x (1 / 2) 0 δ h₀) {α : ℂ}
    (hα : α ∉ n73d_L x 0) {a : ℂ} (haα : a ∉ n73d_L x (1 / 2 - α)) (G GP : ℂ → ℂ)
    (hG : ∀ z, z ≠ 0 → n20_theta (n73e_Q x) (cexp (2 * π * I * α) * z) ≠ 0 →
      G z = n20_U (n73e_Q x) (cexp (2 * π * I * α)) z)
    (hGP : ∀ w, w ≠ 0 → n20_theta (n73e_P x ^ 2) (cexp (2 * π * I * α / x) * w) ≠ 0 →
      GP w = n20_U (n73e_P x ^ 2) (cexp (2 * π * I * α / x)) w) :
    G (cexp (2 * π * I * a)) = n73e_L91 x δ h₀ GP a := by
  have hθQ : n20_theta (n73e_Q x) (cexp (2 * π * I * α) * cexp (2 * π * I * a)) ≠ 0 := by
    unfold n20_theta; rw [n73d_mu_z]; exact n73d_jQ_ne hx haα
  have hT := n73e_T_ne (x := x) a
  have hP := n73e_P_ne (x := x)
  have hw1 : -n73e_T x a / n73e_P x ^ 2 ≠ 0 := div_ne_zero (neg_ne_zero.2 hT) (pow_ne_zero 2 hP)
  have hw2 : -n73e_T x a / n73e_P x ^ 4 ≠ 0 := div_ne_zero (neg_ne_zero.2 hT) (pow_ne_zero 4 hP)
  rw [hG _ (Complex.exp_ne_zero _) hθQ, n73e_theorem91_b_U hx hadm hα haα]
  unfold n73e_L91 n73e_Ksh
  rw [hGP _ hw1 (by rw [n73e_w1_eq]; exact n73e_thetaP hx haα 1),
    hGP _ hw2 (by rw [n73e_w2_eq]; exact n73e_thetaP hx haα 2)]

/-- `α ∉ ℤ + xℤ` for `α = c + ε·x` with `ε = ±½` (below the axis). -/
lemma n73e_notL_half (hx : x.im < 0) {c : ℂ} (hc : c.im = 0) (ε : ℤ) (hε : ε = 1 ∨ ε = -1) :
    c + ε / 2 * x ∉ n73d_L x 0 := by
  rintro ⟨m, n, h⟩
  have h1 := congrArg Complex.im h
  simp [hc] at h1
  rcases h1 with h3 | h3
  · have h4 : (ε : ℝ) = 2 * n := by linarith
    have h5 : ε = 2 * n := by exact_mod_cast h4
    rcases hε with rfl | rfl <;> omega
  · exact hx.ne h3

/-- Observation M4 along a given admissible line; `n73e_obsM4` is the tagged form. -/
theorem n73e_obsM4_line (hx : x.im < 0) {δ h₀ : ℝ} (hadm : n34_l_adm x (1 / 2) 0 δ h₀) (a : ℂ) :
    (a ∉ n73d_L x (x / 2) →
      n73e_G4a (cexp (-(π * I * x / 2))) (cexp (2 * π * I * a)) =
        n73e_L91 x δ h₀ (n73e_G4a (cexp (π * I / (2 * x)))) a) ∧
    (a ∉ n73d_L x (1 / 2 + x / 2) →
      n73e_G4b (cexp (-(π * I * x / 2))) (cexp (2 * π * I * a)) =
        n73e_L91 x δ h₀ (n73e_G4c (cexp (π * I / (2 * x)))) a) ∧
    (a ∉ n73d_L x 0 →
      n73e_G4c (cexp (-(π * I * x / 2))) (cexp (2 * π * I * a)) =
        n73e_L91 x δ h₀ (n73e_G4b (cexp (π * I / (2 * x)))) a) := by
  have hx0 := n27_x_ne_zero hx
  set sQ := cexp (-(π * I * x / 2)) with hsQ
  set sP := cexp (π * I / (2 * x)) with hsP
  have hsQ4 : sQ ^ 4 = n73e_Q x := by
    rw [hsQ, n73e_Q, ← Complex.exp_nat_mul]; congr 1; push_cast; ring
  have hsP4 : sP ^ 4 = n73e_P x ^ 2 := by
    rw [hsP, n73d_P2_eq, ← Complex.exp_nat_mul]; congr 1; push_cast; field_simp; norm_num
  have hsQ0 : sQ ≠ 0 := Complex.exp_ne_zero _
  have hsP0 : sP ≠ 0 := Complex.exp_ne_zero _
  have hsQn : ‖sQ‖ < 1 := by
    have h := n73d_norm_Q hx
    rw [← hsQ4, norm_pow] at h
    exact (pow_lt_one_iff_of_nonneg (norm_nonneg _) (by norm_num)).1 h
  have hsPn : ‖sP‖ < 1 := by
    have h := n73d_norm_P2 hx
    rw [← hsP4, norm_pow] at h
    exact (pow_lt_one_iff_of_nonneg (norm_nonneg _) (by norm_num)).1 h
  have hpi : cexp (π * I) = -1 := by simp
  -- the directions
  have eQ1 : -sQ ^ 2 = cexp (2 * π * I * (1 / 2 - x / 2)) := by
    rw [hsQ, ← Complex.exp_nat_mul, ← mul_neg_one, ← hpi, ← Complex.exp_add]
    congr 1; push_cast; ring
  have eQ2 : sQ ^ 2 = cexp (2 * π * I * (-x / 2)) := by
    rw [hsQ, ← Complex.exp_nat_mul]; congr 1; push_cast; ring
  have eQ3 : (-1 : ℂ) = cexp (2 * π * I * (1 / 2)) := by
    rw [← hpi]; congr 1; ring
  have sP2 : sP ^ 2 = cexp (π * I / x) := by
    rw [hsP, ← Complex.exp_nat_mul]; congr 1; push_cast; field_simp
  have eP1 : -sP ^ 2 = cexp (2 * π * I * (1 / 2 - x / 2) / x) := by
    rw [sP2, show 2 * π * I * (1 / 2 - x / 2) / x = π * I / x + ((-1 : ℤ) : ℂ) * (2 * π * I) +
      π * I by field_simp; push_cast; ring, Complex.exp_add, Complex.exp_add,
      Complex.exp_int_mul_two_pi_mul_I, hpi]
    ring
  have eP2 : (-1 : ℂ) = cexp (2 * π * I * (-x / 2) / x) := by
    rw [← hpi, show 2 * π * I * (-x / 2) / x = π * I + ((-1 : ℤ) : ℂ) * (2 * π * I) by
      field_simp; push_cast; ring, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]
  have eP3 : sP ^ 2 = cexp (2 * π * I * (1 / 2) / x) := by
    rw [sP2]; congr 1; ring
  have hα1 : (1 / 2 - x / 2 : ℂ) ∉ n73d_L x 0 := by
    have := n73e_notL_half hx (c := 1 / 2) (by simp) (-1) (Or.inr rfl)
    convert this using 1; push_cast; ring_nf
  have hα2 : (-x / 2 : ℂ) ∉ n73d_L x 0 := by
    have := n73e_notL_half hx (c := 0) (by simp) (-1) (Or.inr rfl)
    convert this using 1; push_cast; ring_nf
  have hα3 : (1 / 2 : ℂ) ∉ n73d_L x 0 := by
    rintro ⟨m, n, h⟩
    have h1 := congrArg Complex.im h
    have h2 := congrArg Complex.re h
    simp at h1 h2
    rcases h1 with h1 | h1
    · rw [h1] at h2
      have h3 : (2 * m : ℝ) = 1 := by simp at h2; linarith
      have h4 : (2 * m : ℤ) = 1 := by exact_mod_cast h3
      omega
    · exact hx.ne h1
  refine ⟨fun ha ↦ ?_, fun ha ↦ ?_, fun ha ↦ ?_⟩
  · refine n73e_M4_step hx hadm hα1 (by rwa [show (1 : ℂ) / 2 - (1 / 2 - x / 2) = x / 2 by ring])
      _ _ (fun z hz hθ ↦ ?_) (fun w hw hθ ↦ ?_)
    · have hθ' : n20_theta (sQ ^ 4) (-sQ ^ 2 * -(I * z ^ (1 / 2 : ℂ)) ^ 2) ≠ 0 := by
        rw [n73e_sq_half, hsQ4, eQ1]; exact hθ
      rw [n73e_G4a, n55_G1_eq hsQ0 hsQn (n73e_zeta_ne hz) hθ', n73e_sq_half, hsQ4, eQ1]
    · have hθ' : n20_theta (sP ^ 4) (-sP ^ 2 * -(I * w ^ (1 / 2 : ℂ)) ^ 2) ≠ 0 := by
        rw [n73e_sq_half, hsP4, eP1]; exact hθ
      rw [n73e_G4a, n55_G1_eq hsP0 hsPn (n73e_zeta_ne hw) hθ', n73e_sq_half, hsP4, eP1]
  · refine n73e_M4_step hx hadm hα2 (by rwa [show (1 : ℂ) / 2 - (-x / 2) = 1 / 2 + x / 2 by ring])
      _ _ (fun z hz hθ ↦ ?_) (fun w hw hθ ↦ ?_)
    · have hθ' : n20_theta (sQ ^ 4) (sQ ^ 2 * -(I * z ^ (1 / 2 : ℂ)) ^ 2) ≠ 0 := by
        rw [n73e_sq_half, hsQ4, eQ2]; exact hθ
      rw [n73e_G4b, n55_G2_eq hsQ0 hsQn (n73e_zeta_ne hz) hθ', n73e_sq_half, hsQ4, eQ2]
    · have hθ' : n20_theta (sP ^ 4) (-1 * -(I * w ^ (1 / 2 : ℂ)) ^ 2) ≠ 0 := by
        rw [n73e_sq_half, hsP4, eP2]; exact hθ
      rw [n73e_G4c, n55_G3_eq hsP0 hsPn (n73e_zeta_ne hw) hθ', n73e_sq_half, hsP4, eP2]
  · refine n73e_M4_step hx hadm hα3 (by rwa [show (1 : ℂ) / 2 - 1 / 2 = 0 by ring])
      _ _ (fun z hz hθ ↦ ?_) (fun w hw hθ ↦ ?_)
    · have hθ' : n20_theta (sQ ^ 4) (-1 * -(I * z ^ (1 / 2 : ℂ)) ^ 2) ≠ 0 := by
        rw [n73e_sq_half, hsQ4, eQ3]; exact hθ
      rw [n73e_G4c, n55_G3_eq hsQ0 hsQn (n73e_zeta_ne hz) hθ', n73e_sq_half, hsQ4, eQ3]
    · have hθ' : n20_theta (sP ^ 4) (sP ^ 2 * -(I * w ^ (1 / 2 : ℂ)) ^ 2) ≠ 0 := by
        rw [n73e_sq_half, hsP4, eP3]; exact hθ
      rw [n73e_G4b, n55_G2_eq hsP0 hsPn (n73e_zeta_ne hw) hθ', n73e_sq_half, hsP4, eP3]


/-- **Observation M4** of v86: below the axis, with the functions on the right at the nome `P²`,
`Ĝ^{(1)} = L[Ĝ^{(1)}]`, `Ĝ^{(2)} = L[Ĝ^{(3)}]`, `Ĝ^{(3)} = L[Ĝ^{(2)}]`.

Scope: `Im x < 0`, `z = e^{2πia}`; `Ĝ^{(k)}` at `Q = e^{−2πix}` with `Q^{1/4} = e^{−πix/2}` and at
`P² = e^{2πi/x}` with `(P²)^{1/4} = e^{πi/(2x)}` (`n73e_G4a`, `n73e_G4b`, `n73e_G4c`, built on
`n55_G1`, `n55_G2`, `n55_G3`); `L = n73e_L91` is the `L` of v86 §0 item 4 (`w̃(½) = P`,
`ν₀^♭ = n73e_N91`), with `ℬ₀′(½)` along any line admissible for the strip `0` at `c₀ = ½`
(such lines exist, `n73e_half_adm_lower`). Each identity is stated off the poles of `Ĝ^{(k)}_Q`:
`a ∉ x/2 + ℤ + xℤ`, `a ∉ ½ + x/2 + ℤ + xℤ`, `a ∉ ℤ + xℤ` (`z ∈ Q^{ℤ+1/2}`, `−Q^{ℤ+1/2}`, `Q^ℤ`),
where the Lean functions have junk values.
The text verifies M4 numerically; this is the proof of the Corollary of v89 §4.
[formalises: v86 Observation M4] -/
theorem n73e_obsM4 (hx : x.im < 0) (a : ℂ) :
    (∃ δ h₀ : ℝ, n34_l_adm x (1 / 2) 0 δ h₀) ∧
    ∀ δ h₀ : ℝ, n34_l_adm x (1 / 2) 0 δ h₀ →
      (a ∉ n73d_L x (x / 2) →
        n73e_G4a (cexp (-(π * I * x / 2))) (cexp (2 * π * I * a)) =
          n73e_L91 x δ h₀ (n73e_G4a (cexp (π * I / (2 * x)))) a) ∧
      (a ∉ n73d_L x (1 / 2 + x / 2) →
        n73e_G4b (cexp (-(π * I * x / 2))) (cexp (2 * π * I * a)) =
          n73e_L91 x δ h₀ (n73e_G4c (cexp (π * I / (2 * x)))) a) ∧
      (a ∉ n73d_L x 0 →
        n73e_G4c (cexp (-(π * I * x / 2))) (cexp (2 * π * I * a)) =
          n73e_L91 x δ h₀ (n73e_G4b (cexp (π * I / (2 * x)))) a) :=
  ⟨n73e_half_adm_lower hx, fun _ _ hadm ↦ n73e_obsM4_line hx hadm a⟩

end MockTheta.N73
