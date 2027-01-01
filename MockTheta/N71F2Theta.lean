module

public import MockTheta.N71FDefs
public import MockTheta.N48T227
import Mathlib.Tactic

/-!
# The sector at `q = i` (v218, proof of Theorem 231): the integrand

On `θ = π/2 − tσ` the integrand `θ₄(q)𝒪(q)q^{−n}` of Cauchy's formula for `c(n)`
(`N60.n60d_F`) is `(−i)ⁿθ₄(ie^{−τ})𝒪(ie^{−τ})e^{nτ}`, `τ = t(1 + iσ)` (`n71_f2_F_sub`), since
`g₁(τ − iπ/2) = 𝒪(ie^{−τ})` (`n71_f2_gc_oeF`). The integrand at `2π − θ` is the complex
conjugate of the one at `θ` (`n71_f2_F_conj`). Since `(−i)^{k²}` is `1` for even `k` and `−i`
for odd `k`, `θ₄(ie^{−τ}) = ½(1 − i)θ₃(e^{−τ}) + ½(1 + i)θ₄(e^{−τ})` (`n71_f2_theta4_i`; the
text writes the equivalent `(1 + i)θ₃(e^{−4τ}) − iθ₃(e^{−τ})`), and Lemma P198 gives
`θ₄(ie^{−τ}) = (π/τ)^{1/2}(½(1 − i) + ϑ₄)`, `|ϑ₄| ≤ 6e^{−π²ϰ/4}`, `ϰ = Re(1/τ)`
(`n71_f2_theta4_i_expand`).
-/

@[expose] public section

open Complex Real Set

noncomputable section

namespace MockTheta.N71

open MockTheta.V189 MockTheta.V210 MockTheta.V215 MockTheta.N60

/-- `g₁(τ − iπ/2) = 𝒪(ie^{−τ})`. -/
lemma n71_f2_gc_oeF (τ : ℂ) : gc 1 (τ - π / 2 * I) = oeF (I * cexp (-τ)) := by
  rw [gc, oeF]
  refine tsum_congr fun k ↦ ?_
  have e1 : cexp (-(τ - π / 2 * I)) = I * cexp (-τ) := by
    rw [show -(τ - π / 2 * I) = -τ + π / 2 * I by ring, Complex.exp_add,
      Complex.exp_pi_div_two_mul_I]; ring
  have e2 : cexp (-2 * (τ - π / 2 * I)) = (I * cexp (-τ)) ^ 2 := by
    rw [show -2 * (τ - π / 2 * I) = -τ + -τ + π * I by ring, Complex.exp_add, Complex.exp_add,
      Complex.exp_pi_mul_I, mul_pow, I_sq]; ring
  rw [one_pow, one_mul, cexp_tri, e1, e2, div_eq_mul_inv]

/-- `n60d_F t n (π/2 − tσ) = (−i)ⁿθ₄(ie^{−τ})𝒪(ie^{−τ})e^{nτ}`, `τ = t(1 + iσ)`. -/
lemma n71_f2_F_sub (t : ℝ) (n : ℕ) (σ : ℝ) :
    n60d_F t n (π / 2 - t * σ) = (-I) ^ n * (N14.n14_phi (-(I * cexp (-N44.n44_tau t σ))) *
      oeF (I * cexp (-N44.n44_tau t σ)) * cexp (n * N44.n44_tau t σ)) := by
  set τ := N44.n44_tau t σ
  have e : (t : ℂ) - ((π / 2 - t * σ : ℝ) : ℂ) * I = τ - π / 2 * I := by
    simp only [τ, N44.n44_tau]; push_cast; ring
  have e1 : cexp (-(τ - π / 2 * I)) = I * cexp (-τ) := by
    rw [show -(τ - π / 2 * I) = -τ + π / 2 * I by ring, Complex.exp_add,
      Complex.exp_pi_div_two_mul_I]; ring
  have hI : cexp (-(π / 2 * I)) = -I := by
    rw [Complex.exp_neg, Complex.exp_pi_div_two_mul_I, inv_I]
  have e3 : cexp (n * (τ - π / 2 * I)) = (-I) ^ n * cexp (n * τ) := by
    rw [show (n : ℂ) * (τ - π / 2 * I) = n * τ + n * (-(π / 2 * I)) by ring, Complex.exp_add,
      Complex.exp_nat_mul (-(π / 2 * I)) n, hI]; ring
  rw [n60d_F, cI, e, e1, e3, n71_f2_gc_oeF]
  ring

lemma n71_f2_phi_conj (r : ℂ) :
    N14.n14_phi (starRingEnd ℂ r) = starRingEnd ℂ (N14.n14_phi r) := by
  rw [N14.n14_phi, N14.n14_phi, Complex.conj_tsum]
  exact tsum_congr fun k ↦ by rw [map_pow]

/-- The integrand at `2π − θ` is the complex conjugate of the one at `θ`. -/
lemma n71_f2_F_conj (t : ℝ) (n : ℕ) (θ : ℝ) :
    n60d_F t n (2 * π - θ) = starRingEnd ℂ (n60d_F t n θ) := by
  have e : (t : ℂ) - ((2 * π - θ : ℝ) : ℂ) * I = starRingEnd ℂ ((t : ℂ) - θ * I) + -(2 * π * I) :=
    by simp [Complex.conj_ofReal]; ring
  have e1 : cexp (-(starRingEnd ℂ ((t : ℂ) - θ * I) + -(2 * π * I))) =
      starRingEnd ℂ (cexp (-((t : ℂ) - θ * I))) := by
    rw [neg_add, neg_neg, Complex.exp_add, Complex.exp_two_pi_mul_I, mul_one, ← map_neg,
      Complex.exp_conj]
  have e2 : cexp (n * (starRingEnd ℂ ((t : ℂ) - θ * I) + -(2 * π * I))) =
      starRingEnd ℂ (cexp (n * ((t : ℂ) - θ * I))) := by
    rw [mul_add, Complex.exp_add, show (n : ℂ) * -(2 * π * I) = (-(n : ℤ) : ℤ) * (2 * π * I) by
      push_cast; ring, Complex.exp_int_mul_two_pi_mul_I, mul_one, ← Complex.exp_conj, map_mul,
      Complex.conj_natCast]
  have e3 : gc 1 (starRingEnd ℂ ((t : ℂ) - θ * I) + -(2 * π * I)) =
      starRingEnd ℂ (gc 1 ((t : ℂ) - θ * I)) := by
    have h := gc_add_two_pi_I 1 (starRingEnd ℂ ((t : ℂ) - θ * I) + -(2 * π * I))
    rw [neg_add_cancel_right] at h
    rw [← h, ← gc_conj, map_one]
  rw [n60d_F, n60d_F, cI, cI, e, e1, e2, e3, ← map_neg, n71_f2_phi_conj, map_mul, map_mul]

/-- `(−i)^{m²} = ½(1 − i) + ½(1 + i)(−1)^{m²}`. -/
lemma n71_f2_negI_pow_sq (m : ℕ) :
    (-I) ^ (m ^ 2) = (1 - I) / 2 + (1 + I) / 2 * (-1) ^ (m ^ 2) := by
  have h4 : (-I) ^ 4 = 1 := by
    rw [show (4 : ℕ) = 2 * 2 from rfl, pow_mul, neg_sq, I_sq]; norm_num
  rcases Nat.even_or_odd m with ⟨j, rfl⟩ | ⟨j, rfl⟩
  · have h : (j + j) ^ 2 = 4 * j ^ 2 := by ring
    have h1 : (-1 : ℂ) ^ (4 * j ^ 2) = 1 := Even.neg_one_pow ⟨2 * j ^ 2, by ring⟩
    rw [h, h1, pow_mul, h4, one_pow]; ring
  · have h : (2 * j + 1) ^ 2 = 4 * (j ^ 2 + j) + 1 := by ring
    have h1 : (-1 : ℂ) ^ (4 * (j ^ 2 + j) + 1) = -1 := Odd.neg_one_pow ⟨2 * (j ^ 2 + j), by ring⟩
    rw [h, h1, pow_add, pow_mul, h4, one_pow, pow_one]; ring

/-- `θ₄(ie^{−τ}) = ½(1 − i)θ₃(e^{−τ}) + ½(1 + i)θ₄(e^{−τ})` for `Re τ > 0`. -/
lemma n71_f2_theta4_i {τ : ℂ} (hτ : 0 < τ.re) :
    N14.n14_phi (-(I * cexp (-τ))) = (1 - I) / 2 * N14.n14_phi (cexp (-τ)) +
      (1 + I) / 2 * N14.n14_phi (-cexp (-τ)) := by
  obtain ⟨h3, h4⟩ := N26.n26_p198_summable_phi hτ
  rw [N14.n14_phi, N14.n14_phi, N14.n14_phi, ← tsum_mul_left, ← tsum_mul_left,
    ← (h3.mul_left _).tsum_add (h4.mul_left _)]
  refine tsum_congr fun k ↦ ?_
  rw [show -(I * cexp (-τ)) = (-I) * cexp (-τ) by ring, mul_pow, neg_pow (cexp (-τ)),
    n71_f2_negI_pow_sq]
  ring

lemma n71_f2_norm_half_le (z : ℂ) (hz : ‖z‖ ≤ 1) : ‖(1 + z) / 2‖ ≤ 1 := by
  rw [norm_div, Complex.norm_ofNat, div_le_one (by norm_num)]
  exact (norm_add_le _ _).trans (by rw [norm_one]; linarith)

/-- Lemma P198 at `q = i`: `θ₄(ie^{−τ}) = √πτ^{−1/2}(½(1 − i) + ϑ₄)`, `|ϑ₄| ≤ 6e^{−π²ϰ/4}`,
`ϰ = Re(1/τ) ≥ 1`. -/
lemma n71_f2_theta4_i_expand {τ : ℂ} (hτ : 0 < τ.re) (hy : 1 ≤ (1 / τ).re) :
    ∃ ϑ : ℂ, N14.n14_phi (-(I * cexp (-τ))) =
      ((√π : ℝ) : ℂ) * τ ^ (-(1 / 2 : ℂ)) * ((1 - I) / 2 + ϑ) ∧
      ‖ϑ‖ ≤ 6 * Real.exp (-(π ^ 2 * (1 / τ).re / 4)) := by
  obtain ⟨-, -, hP, -⟩ := N26.n26_lemmaP198 hτ
  obtain ⟨⟨ϑ, h3, hϑ⟩, h4⟩ := hP hy
  set P := ((π : ℂ) / τ) ^ (1 / 2 : ℂ)
  have hτ0 : τ ≠ 0 := fun h ↦ by simp [h] at hτ
  have hP0 : P ≠ 0 := by
    simp only [P]
    rw [Ne, Complex.cpow_eq_zero_iff]
    exact fun h ↦ div_ne_zero (by exact_mod_cast Real.pi_ne_zero) hτ0 h.1
  have hPn : 0 < ‖P‖ := norm_pos_iff.2 hP0
  set r := N14.n14_phi (-cexp (-τ))
  refine ⟨(1 - I) / 2 * ϑ + (1 + I) / 2 * (r / P), ?_, ?_⟩
  · rw [← n60d_pi_div_cpow hτ, n71_f2_theta4_i hτ, h3]
    field_simp
    ring
  · have hk : 0 ≤ π ^ 2 * (1 / τ).re := by positivity
    have he : Real.exp (-(π ^ 2 * (1 / τ).re)) ≤ Real.exp (-(π ^ 2 * (1 / τ).re / 4)) :=
      Real.exp_le_exp.2 (by linarith)
    have hr : ‖r / P‖ ≤ 3 * Real.exp (-(π ^ 2 * (1 / τ).re / 4)) := by
      rw [norm_div, div_le_iff₀ hPn]; linarith
    have h1 : ‖(1 - I) / 2‖ ≤ 1 := by
      rw [sub_eq_add_neg]; exact n71_f2_norm_half_le _ (by simp)
    have h2 : ‖(1 + I) / 2‖ ≤ 1 := n71_f2_norm_half_le _ (by simp)
    refine (norm_add_le _ _).trans ?_
    rw [norm_mul, norm_mul]
    have hϑ0 := norm_nonneg ϑ
    have hr0 := norm_nonneg (r / P)
    nlinarith [mul_le_mul h1 (hϑ.trans (by linarith [he] : 3 * Real.exp (-(π ^ 2 * (1 / τ).re))
      ≤ 3 * Real.exp (-(π ^ 2 * (1 / τ).re / 4)))) hϑ0 zero_le_one,
      mul_le_mul h2 hr hr0 zero_le_one]

end MockTheta.N71
