module

public import MockTheta.N75QK0
public import MockTheta.N64CFourier
import Mathlib.Tactic

/-!
# Fourier coefficients of general `K₀`-series and linear relations between them

For the general `K₀`-series `n75_q_ser c Q` of `MockTheta.N75QK0` whose frequencies lie in
`L⁻¹ℤ`:

* `n75_q_fourier`: `∫₀^L F(u + iv)e(−fu) du = L·√v K₀(2π|f|v)·Σ_{Q_j = f} c_j` for `f ∈ L⁻¹ℤ`;
* `n75_q_rel_coef`: a linear relation `Σ_i a_i F_i = 0` on the upper half-plane between finitely
  many such series gives the same relation `Σ_i a_i c_i(f) = 0` between their coefficients at
  every frequency `f ∈ L⁻¹ℤ`, `f ≠ 0`.
-/

@[expose] public section

open Complex Set Filter Topology QSeries.Analytic MockTheta.N65 MockTheta.N73
open scoped Real

noncomputable section

namespace MockTheta.N75

variable {J : Type*} [Countable J] {c : J → ℂ} {Q : J → ℝ} {κ μ : ℝ}

lemma n75_q_int_freq (a : ℂ) {L : ℕ} (hL : 0 < L) (z : ℤ) :
    ∫ u in (0 : ℝ)..L, a * cexp (2 * π * I * ((z : ℂ) / L) * u) =
      if z = 0 then L * a else 0 := by
  split_ifs with hz
  · subst hz; simp
  · rw [intervalIntegral.integral_const_mul]
    have hL' : (L : ℂ) ≠ 0 := Nat.cast_ne_zero.2 hL.ne'
    have hc : (2 * π * I * ((z : ℂ) / L)) ≠ 0 := by
      have : (z : ℂ) ≠ 0 := Int.cast_ne_zero.2 hz
      have := Real.pi_pos.ne'
      simp_all [I_ne_zero]
    rw [integral_exp_mul_complex hc]
    have h1 : cexp (2 * π * I * ((z : ℂ) / L) * (((L : ℝ)) : ℂ)) = 1 := by
      rw [ofReal_natCast, show 2 * π * I * ((z : ℂ) / L) * L = z * (2 * π * I) by
        field_simp, Complex.exp_int_mul_two_pi_mul_I]
    rw [h1]; simp

/-- The coefficient `Σ_{Q_j = f} c_j` at the frequency `f`. -/
def n75_q_cf (c : J → ℂ) (Q : J → ℝ) (f : ℝ) : ℂ := ∑' j, if Q j = f then c j else 0

/-- **The Fourier coefficients** over the period `L`. -/
lemma n75_q_fourier (h : n75_q_Hyp c Q κ μ) {L : ℕ} (hL : 0 < L)
    (hQL : ∀ j, c j ≠ 0 → ∃ z : ℤ, Q j * L = z) {f : ℝ} (hf : ∃ z : ℤ, f * L = z)
    {v : ℝ} (hv : 0 < v) :
    ∫ u in (0 : ℝ)..L, n75_q_ser c Q (u + v * I) * cexp (-(2 * π * I * f * u)) =
      L * (((sqrtK0 (2 * π * |f|) v : ℝ) : ℂ) * n75_q_cf c Q f) := by
  set S : J → ℂ := fun j ↦ ((sqrtK0 (2 * π * |Q j|) v : ℝ) : ℂ)
  set F : J → C(ℝ, ℂ) := fun j ↦
    ⟨fun u ↦ c j * S j * cexp (2 * π * I * ((Q j - f : ℝ) : ℂ) * u), by fun_prop⟩
  have hτ : 0 < ((v : ℂ) * I).im := by simpa using hv
  have hsn : Summable fun j ↦ ‖n75_q_f c Q j (v * I)‖ :=
    summable_norm_iff.2 (n75_q_summable h hτ)
  have hnf : ∀ j, ‖n75_q_f c Q j (v * I)‖ = ‖c j‖ * ‖S j‖ := fun j ↦ by
    rw [n75_q_f, norm_mul, norm_mul, n75_q_norm_E, one_mul]; simp [S]
  have hF : Summable fun j ↦
      ‖(F j).restrict (⟨uIcc (0 : ℝ) L, isCompact_uIcc⟩ : TopologicalSpace.Compacts ℝ)‖ := by
    refine hsn.of_nonneg_of_le (fun _ ↦ norm_nonneg _) fun j ↦ ?_
    refine (ContinuousMap.norm_le _ (norm_nonneg _)).2 fun u ↦ ?_
    simp only [ContinuousMap.restrict_apply, F, ContinuousMap.coe_mk]
    rw [hnf, norm_mul, show (2 * π * I * ((Q j - f : ℝ) : ℂ) * ((u : ℝ) : ℂ)) =
      ((2 * π * (Q j - f) * u : ℝ) : ℂ) * I by push_cast; ring, Complex.norm_exp_ofReal_mul_I,
      mul_one, norm_mul]
  have hint : ∀ u : ℝ, n75_q_ser c Q (u + v * I) * cexp (-(2 * π * I * f * u)) =
      ∑' j, F j u := fun u ↦ by
    rw [n75_q_ser, ← tsum_mul_right]
    refine tsum_congr fun j ↦ ?_
    simp only [F, ContinuousMap.coe_mk, n75_q_f, S]
    have hre : (u + v * I : ℂ).re = u := by simp
    have him : (u + v * I : ℂ).im = v := by simp
    rw [hre, him]
    rw [show c j * (cexp (2 * π * I * Q j * u) * ((sqrtK0 (2 * π * |Q j|) v : ℝ) : ℂ)) *
      cexp (-(2 * π * I * f * u)) = c j * ((sqrtK0 (2 * π * |Q j|) v : ℝ) : ℂ) *
      (cexp (2 * π * I * Q j * u) * cexp (-(2 * π * I * f * u))) by ring, ← Complex.exp_add]
    congr 2; push_cast; ring
  simp_rw [hint]
  rw [← intervalIntegral.tsum_intervalIntegral_eq_of_summable_norm hF, n75_q_cf,
    ← tsum_mul_left, ← tsum_mul_left]
  refine tsum_congr fun j ↦ ?_
  simp only [F, ContinuousMap.coe_mk]
  by_cases hc : c j = 0
  · simp [hc]
  obtain ⟨z, hz⟩ := hQL j hc
  obtain ⟨z', hz'⟩ := hf
  have hL0 : (L : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hL.ne'
  have key : (Q j - f) * L = ((z - z' : ℤ) : ℝ) := by push_cast; linarith
  have hd : ((Q j - f : ℝ) : ℂ) = ((z - z' : ℤ) : ℂ) / L := by
    rw [eq_div_iff (Nat.cast_ne_zero.2 hL.ne')]
    exact_mod_cast key
  rw [hd, n75_q_int_freq _ hL]
  have e : z - z' = 0 ↔ Q j = f := by
    constructor
    · intro h0
      have : (Q j - f) * L = 0 := by rw [key, h0]; simp
      rcases mul_eq_zero.1 this with h1 | h1
      · linarith
      · exact absurd h1 hL0
    · intro h0
      have : ((z - z' : ℤ) : ℝ) = 0 := by rw [← key, h0, sub_self, zero_mul]
      exact_mod_cast this
  by_cases hq : Q j = f
  · rw [ite_eq_left (e.2 hq), ite_eq_left hq]
    simp only [S, hq]; ring
  · rw [ite_eq_right (mt e.1 hq), ite_eq_right hq, mul_zero, mul_zero]

lemma n75_q_sqrtK0_ne {f : ℝ} (hf : f ≠ 0) : ((sqrtK0 (2 * π * |f|) 1 : ℝ) : ℂ) ≠ 0 := by
  rw [sqrtK0, Real.sqrt_one, one_mul, mul_one, ← n65e_K0_eq]
  exact_mod_cast (N64.K0_pos (by positivity)).ne'

/-- **A linear relation between the series is one between their coefficients.** -/
lemma n75_q_rel_coef {ι : Type*} (s : Finset ι) {cc : ι → J → ℂ} {QQ : ι → J → ℝ}
    {κκ : ι → ℝ} (h : ∀ i, n75_q_Hyp (cc i) (QQ i) (κκ i) μ) {L : ℕ} (hL : 0 < L)
    (hQL : ∀ i j, cc i j ≠ 0 → ∃ z : ℤ, QQ i j * L = z) (a : ι → ℂ)
    (hrel : ∀ τ : ℂ, 0 < τ.im → ∑ i ∈ s, a i * n75_q_ser (cc i) (QQ i) τ = 0)
    {f : ℝ} (hf : ∃ z : ℤ, f * L = z) (hf0 : f ≠ 0) :
    ∑ i ∈ s, a i * n75_q_cf (cc i) (QQ i) f = 0 := by
  have hcont : ∀ i, Continuous fun u : ℝ ↦ n75_q_ser (cc i) (QQ i) (u + (1 : ℝ) * I) :=
    fun i ↦ (n75_q_diff (h i)).continuousOn.comp_continuous (by fun_prop)
      fun u ↦ by simp
  have hint := congrArg (fun F : ℝ → ℂ ↦ ∫ u in (0 : ℝ)..L, F u * cexp (-(2 * π * I * f * u)))
    (funext fun u : ℝ ↦ hrel (u + (1 : ℝ) * I) (by simp))
  simp only [zero_mul, intervalIntegral.integral_zero, Finset.sum_mul] at hint
  rw [intervalIntegral.integral_finsetSum fun i _ ↦ by
    exact (((hcont i).const_smul (a i)).mul (by fun_prop)).intervalIntegrable _ _] at hint
  have hterm : ∀ i, ∫ u in (0 : ℝ)..L, a i * n75_q_ser (cc i) (QQ i) (u + (1 : ℝ) * I) *
      cexp (-(2 * π * I * f * u)) =
      a i * (L * (((sqrtK0 (2 * π * |f|) 1 : ℝ) : ℂ) * n75_q_cf (cc i) (QQ i) f)) := fun i ↦ by
    rw [← n75_q_fourier (h i) hL (hQL i) hf one_pos, ← intervalIntegral.integral_const_mul]
    congr 1; funext u; ring
  simp_rw [hterm] at hint
  have hL' : (L : ℂ) ≠ 0 := Nat.cast_ne_zero.2 hL.ne'
  have hS := n75_q_sqrtK0_ne hf0
  have : (L : ℂ) * ((sqrtK0 (2 * π * |f|) 1 : ℝ) : ℂ) *
      ∑ i ∈ s, a i * n75_q_cf (cc i) (QQ i) f = 0 := by
    rw [Finset.mul_sum, ← hint]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    ring
  rcases mul_eq_zero.1 this with h1 | h1
  · exact absurd h1 (mul_ne_zero hL' hS)
  · exact h1

end MockTheta.N75
