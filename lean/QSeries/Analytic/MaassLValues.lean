module

public import QSeries.Analytic.MaassPeriodExpansion
public import Mathlib.Analysis.SpecialFunctions.Gamma.Deligne
import Mathlib.Tactic

/-!
# The coefficients of the expansion at `0` as values of the Dirichlet series

For K-Bessel data `D` at `s = 1/2` (`ν = 0`) the Mellin transforms `L₀ = 𝓜φ₀`, `L₁ = 𝓜φ₁` of
`QSeries.Analytic.maassL0`, `maassL1` are `γ(ρ)L_0(ρ)` and `γ(ρ + 1)L_1(ρ)` with
`γ(ρ) = Γ_ℝ(ρ)²/4 = π^{−ρ}Γ(ρ/2)²/4` and the Dirichlet series
`L_0(ρ) = Σ_j c_j |λ_j|^{−ρ}`, `L_1(ρ) = Σ_j c_j λ_j |λ_j|^{−ρ−1}`. We define `L_ε` as
`4 L*_ε(ρ)/Γ_ℝ(ρ + ε)²` (entire, since `1/Γ_ℝ` is entire), and:

* `hasSum_maassLD_zero`, `hasSum_maassLD_one`: `L_ε` is the Dirichlet series for large `Re ρ`;
* `maassLD_neg_self`: `L_ε(−k) = 0` for `k ≡ ε mod 2`;
* `maassRes_eq_maassLD`, `maassRes_eq_maassDPlus`: the coefficients `R_k` of
  `maass_period_expansion` are `½((2πi)^k/k!)L_{k+1}(−k) = ((2πi)^k/k!)D⁺(−k)`,
  `D⁺ = ½(L_0 + L_1)`.
-/

@[expose] public section

noncomputable section

namespace QSeries.Analytic

open Complex Set Filter Topology MeasureTheory
open scoped Real

/-! ### Gamma identities -/

lemma cos_nat_mul_pi_cx (m : ℕ) : Complex.cos (m * π) = (-1) ^ m := by
  rw [← ofReal_natCast, ← ofReal_mul, ← ofReal_cos, Real.cos_nat_mul_pi]; push_cast; ring

lemma neg_one_pow_sq (m : ℕ) : ((-1 : ℂ) ^ m) ^ 2 = 1 := by
  rw [← pow_mul, mul_comm, pow_mul]; simp

/-- `Γ(m + 1/2) Γ(1/2 − m) = (−1)^m π`. -/
lemma Gamma_half_refl (m : ℕ) : Gamma ((m : ℂ) + 1 / 2) * Gamma (1 / 2 - m) = (-1) ^ m * π := by
  have h := Complex.Gamma_mul_Gamma_one_sub ((m : ℂ) + 1 / 2)
  rw [show 1 - ((m : ℂ) + 1 / 2) = 1 / 2 - m by ring,
    show (π : ℂ) * ((m : ℂ) + 1 / 2) = m * π + π / 2 by ring, Complex.sin_add_pi_div_two,
    cos_nat_mul_pi_cx] at h
  rw [h, div_eq_iff (pow_ne_zero _ (by norm_num))]
  linear_combination (-(π : ℂ)) * neg_one_pow_sq m

/-- `Γ(m + 3/2) Γ(−1/2 − m) = −(−1)^m π`. -/
lemma Gamma_half_refl_odd (m : ℕ) :
    Gamma ((m : ℂ) + 3 / 2) * Gamma (-1 / 2 - m) = -((-1) ^ m * π) := by
  have h := Complex.Gamma_mul_Gamma_one_sub ((m : ℂ) + 3 / 2)
  rw [show 1 - ((m : ℂ) + 3 / 2) = -1 / 2 - m by ring,
    show (π : ℂ) * ((m : ℂ) + 3 / 2) = m * π + π / 2 + π by ring, Complex.sin_add_pi,
    Complex.sin_add_pi_div_two, cos_nat_mul_pi_cx] at h
  rw [h, div_eq_iff (neg_ne_zero.2 (pow_ne_zero _ (by norm_num)))]
  linear_combination (-(π : ℂ)) * neg_one_pow_sq m

/-- Legendre: `Γ(m + 1/2) m! 4^m = (2m)! √π`. -/
lemma Gamma_dup_even (m : ℕ) :
    Gamma ((m : ℂ) + 1 / 2) * m.factorial * 2 ^ (2 * m) = (2 * m).factorial * ((√π : ℝ) : ℂ) := by
  have h := Complex.Gamma_mul_Gamma_add_half ((m : ℂ) + 1 / 2)
  rw [show (m : ℂ) + 1 / 2 + 1 / 2 = ((m : ℕ) : ℂ) + 1 by ring, Complex.Gamma_nat_eq_factorial,
    show 2 * ((m : ℂ) + 1 / 2) = ((2 * m : ℕ) : ℂ) + 1 by push_cast; ring,
    Complex.Gamma_nat_eq_factorial,
    show (1 : ℂ) - (((2 * m : ℕ) : ℂ) + 1) = -((2 * m : ℕ) : ℂ) by ring, cpow_neg,
    cpow_natCast] at h
  have : (2 : ℂ) ^ (2 * m) ≠ 0 := pow_ne_zero _ two_ne_zero
  rw [h]; field_simp

/-- Legendre: `Γ(m + 3/2) m! 2^{2m+1} = (2m + 1)! √π`. -/
lemma Gamma_dup_odd (m : ℕ) :
    Gamma ((m : ℂ) + 3 / 2) * m.factorial * 2 ^ (2 * m + 1) =
      (2 * m + 1).factorial * ((√π : ℝ) : ℂ) := by
  have h := Complex.Gamma_mul_Gamma_add_half ((m : ℂ) + 1)
  rw [show (m : ℂ) + 1 + 1 / 2 = (m : ℂ) + 3 / 2 by ring, Complex.Gamma_nat_eq_factorial,
    show 2 * ((m : ℂ) + 1) = ((2 * m + 1 : ℕ) : ℂ) + 1 by push_cast; ring,
    Complex.Gamma_nat_eq_factorial,
    show (1 : ℂ) - (((2 * m + 1 : ℕ) : ℂ) + 1) = -((2 * m + 1 : ℕ) : ℂ) by ring, cpow_neg,
    cpow_natCast] at h
  have : (2 : ℂ) ^ (2 * m + 1) ≠ 0 := pow_ne_zero _ two_ne_zero
  calc _ = (m.factorial * Gamma ((m : ℂ) + 3 / 2)) * 2 ^ (2 * m + 1) := by ring
    _ = _ := by rw [h]; field_simp

lemma pi_ne_zero_cx : (π : ℂ) ≠ 0 := ofReal_ne_zero.2 Real.pi_ne_zero

/-- `Γ_ℝ(1 − 2m) = π^m Γ(1/2 − m)/√π`. -/
lemma Gammaℝ_one_sub_even (m : ℕ) :
    Gammaℝ (-((2 * m : ℕ) : ℂ) + 1) = π ^ m * Gamma (1 / 2 - m) / ((√π : ℝ) : ℂ) := by
  rw [Gammaℝ_def, show -(-((2 * m : ℕ) : ℂ) + 1) / 2 = (m : ℂ) + -(1 / 2) by push_cast; ring,
    cpow_add _ _ pi_ne_zero_cx, cpow_natCast, cpow_neg, pi_cpow_half,
    show (-((2 * m : ℕ) : ℂ) + 1) / 2 = 1 / 2 - m by push_cast; ring]
  ring

/-- `Γ_ℝ(−2m − 1) = π^m √π Γ(−1/2 − m)`. -/
lemma Gammaℝ_neg_odd (m : ℕ) :
    Gammaℝ (-((2 * m + 1 : ℕ) : ℂ)) = π ^ m * ((√π : ℝ) : ℂ) * Gamma (-1 / 2 - m) := by
  rw [Gammaℝ_def, show -(-((2 * m + 1 : ℕ) : ℂ)) / 2 = (m : ℂ) + 1 / 2 by push_cast; ring,
    cpow_add _ _ pi_ne_zero_cx, cpow_natCast, pi_cpow_half,
    show (-((2 * m + 1 : ℕ) : ℂ)) / 2 = -1 / 2 - m by push_cast; ring]

lemma two_pi_I_pow_even (m : ℕ) :
    (2 * π * I) ^ (2 * m) = (-1) ^ m * 2 ^ (2 * m) * (π : ℂ) ^ (2 * m) := by
  rw [mul_pow, mul_pow, pow_mul I, I_sq]; ring

lemma two_pi_I_pow_odd (m : ℕ) :
    (2 * π * I) ^ (2 * m + 1) = (-1) ^ m * 2 ^ (2 * m + 1) * (π : ℂ) ^ (2 * m + 1) * I := by
  rw [pow_succ, two_pi_I_pow_even]; ring

/-! ### The Dirichlet series `L_ε` and the coefficients `R_k` -/

section LD

variable {ι J : Type*} [Fintype ι] (D : ι → MaassCoeffs J) (k : ι)

/-- `L_ε(ρ) = 4 L*_ε(ρ)/Γ_ℝ(ρ + ε)²` (`ε = 0, 1` the parity of the index), the Dirichlet series
`Σ c_j |λ_j|^{−ρ}`, resp. `Σ c_j λ_j |λ_j|^{−ρ−1}`, continued to `ℂ`. -/
def maassLD (ε : ℕ) (ρ : ℂ) : ℂ :=
  if ε % 2 = 0 then 4 * maassL0 D (1 / 2) k ρ * ((Gammaℝ ρ)⁻¹) ^ 2
  else 4 * maassL1 D (1 / 2) k ρ * ((Gammaℝ (ρ + 1))⁻¹) ^ 2

/-- `D⁺ = ½(L_0 + L_1)`, the Dirichlet series over the positive frequencies. -/
def maassDPlus (ρ : ℂ) : ℂ := (maassLD D k 0 ρ + maassLD D k 1 ρ) / 2

lemma maassLD_mod (ε : ℕ) : maassLD D k ε = maassLD D k (ε % 2) := by
  funext ρ; simp only [maassLD, Nat.mod_mod]

/-- **`L_ε(−k) = 0` for `k ≡ ε mod 2`.** -/
theorem maassLD_neg_self (j : ℕ) : maassLD D k j (-(j : ℂ)) = 0 := by
  obtain ⟨m, rfl | rfl⟩ := Nat.even_or_odd' j
  · have h1 : 2 * m % 2 = 0 := by omega
    have h0 : Gammaℝ (-((2 * m : ℕ) : ℂ)) = 0 := Gammaℝ_eq_zero_iff.2 ⟨m, by push_cast; ring⟩
    simp only [maassLD, h1, ite_true, h0, inv_zero]; ring
  · have h1 : (2 * m + 1) % 2 = 1 := by omega
    have h0 : Gammaℝ (-((2 * m + 1 : ℕ) : ℂ) + 1) = 0 :=
      Gammaℝ_eq_zero_iff.2 ⟨m, by push_cast; ring⟩
    simp only [maassLD, h1, one_ne_zero, if_false, h0, inv_zero]; ring

/-- **`R_k = ½((2πi)^k/k!) L_{k+1}(−k)`.** -/
theorem maassRes_eq_maassLD (j : ℕ) :
    maassRes D k j = 1 / 2 * ((2 * π * I) ^ j / j.factorial) * maassLD D k (j + 1) (-(j : ℂ)) := by
  have hs := sqrt_pi_ne_zero
  have hs2 := sqrt_pi_mul_self
  have hπ := pi_ne_zero_cx
  obtain ⟨m, rfl | rfl⟩ := Nat.even_or_odd' j
  · have h1 : (2 * m + 1) % 2 = 1 := by omega
    simp only [maassLD, h1, one_ne_zero, if_false]
    rw [maassRes_even, Gammaℝ_one_sub_even, two_pi_I_pow_even]
    have hx : Gamma ((m : ℂ) + 1 / 2) ≠ 0 := Gamma_ne_zero_of_re_pos (by simp; positivity)
    have hy : Gamma (1 / 2 - m) = (-1) ^ m * π / Gamma ((m : ℂ) + 1 / 2) := by
      rw [eq_div_iff hx, ← Gamma_half_refl]; ring
    have hf : ((2 * m).factorial : ℂ) =
        Gamma ((m : ℂ) + 1 / 2) * m.factorial * 2 ^ (2 * m) / ((√π : ℝ) : ℂ) := by
      rw [Gamma_dup_even]; field_simp
    have hm : (m.factorial : ℂ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero m
    rw [hy, hf]
    have hn := neg_one_pow_sq m
    have hn0 : ((-1 : ℂ) ^ m) ≠ 0 := pow_ne_zero _ (by norm_num)
    field_simp
    rw [← hs2]
    linear_combination (Gamma ((2 * (m : ℂ) + 1) / 2) * maassL1 D (1 / 2) k (-((2 * m : ℕ) : ℂ)) *
      ((√π : ℝ) : ℂ) ^ 4 * ((√π : ℝ) : ℂ) ^ (m * 4) * 4) * hn
  · have h1 : (2 * m + 1 + 1) % 2 = 0 := by omega
    simp only [maassLD, h1, ite_true]
    rw [maassRes_odd, Gammaℝ_neg_odd, two_pi_I_pow_odd]
    have hx : Gamma ((m : ℂ) + 3 / 2) ≠ 0 := Gamma_ne_zero_of_re_pos (by simp; positivity)
    have hy : Gamma (-1 / 2 - m) = -((-1) ^ m * π) / Gamma ((m : ℂ) + 3 / 2) := by
      rw [eq_div_iff hx, ← Gamma_half_refl_odd]; ring
    have hf : ((2 * m + 1).factorial : ℂ) =
        Gamma ((m : ℂ) + 3 / 2) * m.factorial * 2 ^ (2 * m + 1) / ((√π : ℝ) : ℂ) := by
      rw [Gamma_dup_odd]; field_simp
    have hm : (m.factorial : ℂ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero m
    rw [hy, hf]
    have hn := neg_one_pow_sq m
    have hn0 : ((-1 : ℂ) ^ m) ≠ 0 := pow_ne_zero _ (by norm_num)
    push_cast
    field_simp
    rw [← hs2]
    linear_combination (Gamma ((2 * (m : ℂ) + 3) / 2) * ((√π : ℝ) : ℂ) ^ 2 *
      ((√π : ℝ) : ℂ) ^ (m * 4) * maassL0 D (1 / 2) k (-(2 * (m : ℂ) + 1)) * 4) * hn

/-- **`R_k = ((2πi)^k/k!) D⁺(−k)`.** -/
theorem maassRes_eq_maassDPlus (j : ℕ) :
    maassRes D k j = (2 * π * I) ^ j / j.factorial * maassDPlus D k (-(j : ℂ)) := by
  rw [maassRes_eq_maassLD, maassDPlus]
  have e0 := maassLD_neg_self D k j
  rcases Nat.mod_two_eq_zero_or_one j with h | h
  · have a : maassLD D k 0 = maassLD D k j := by rw [maassLD_mod D k j, h]
    have b : maassLD D k 1 = maassLD D k (j + 1) := by
      rw [maassLD_mod D k (j + 1)]; congr 1; omega
    rw [a, b, e0]; ring
  · have a : maassLD D k 1 = maassLD D k j := by rw [maassLD_mod D k j, h]
    have b : maassLD D k 0 = maassLD D k (j + 1) := by
      rw [maassLD_mod D k (j + 1)]; congr 1; omega
    rw [a, b, e0]; ring

end LD

/-! ### `L_ε` is the Dirichlet series -/

/-- `(2πa)^{−σ} 𝓜K₀(σ) · 4/Γ_ℝ(σ)² = a^{−σ}` for `a ≥ 0`, `Re σ > 0`. -/
lemma besselKMellin_gammaR (a : ℝ) (ha : 0 ≤ a) {σ : ℂ} (hσ : 0 < σ.re) :
    ((2 * π * a : ℝ) : ℂ) ^ (-σ) * besselKMellin 0 σ * (4 * ((Gammaℝ σ)⁻¹) ^ 2) =
      (a : ℂ) ^ (-σ) := by
  have hG : Gammaℝ σ ≠ 0 := Gammaℝ_ne_zero_of_re_pos hσ
  have hπ := pi_ne_zero_cx
  have h2 : (2 : ℂ) ≠ 0 := two_ne_zero
  rw [show ((2 * π * a : ℝ) : ℂ) = ((2 * π : ℝ) : ℂ) * (a : ℂ) by push_cast; ring,
    mul_cpow_ofReal_nonneg (by positivity) ha,
    show ((2 * π : ℝ) : ℂ) = ((2 : ℝ) : ℂ) * ((π : ℝ) : ℂ) by push_cast; ring,
    mul_cpow_ofReal_nonneg (by norm_num) Real.pi_pos.le]
  simp only [besselKMellin, add_zero, sub_zero, ofReal_ofNat]
  have hpi : (π : ℂ) ^ (-σ) = (π : ℂ) ^ (-σ / 2) * (π : ℂ) ^ (-σ / 2) := by
    rw [← cpow_add _ _ hπ]; ring_nf
  have h22 : (2 : ℂ) ^ (-σ) * 2 ^ (σ - 2) * 4 = 1 := by
    rw [← cpow_add _ _ h2, show -σ + (σ - 2) = -(2 : ℂ) by ring, cpow_neg,
      show (2 : ℂ) = ((2 : ℕ) : ℂ) by norm_num, cpow_natCast]
    norm_num
  rw [Gammaℝ_def] at hG ⊢
  have hΓ : Gamma (σ / 2) ≠ 0 := right_ne_zero_of_mul hG
  have hp : (π : ℂ) ^ (-σ / 2) ≠ 0 := left_ne_zero_of_mul hG
  rw [hpi]
  field_simp
  linear_combination ((a : ℂ) ^ (-σ)) * h22

section Dir

variable {ι J : Type*} [Countable J] (D : ι → MaassCoeffs J) (k : ι)

/-- **`L_0` is the Dirichlet series** `Σ_j c_j |λ_j|^{−ρ}` for `Re ρ > 0`, `Re ρ ≥ M`. -/
theorem hasSum_maassLD_zero {ρ : ℂ} (h1 : 0 < ρ.re) (h2 : (D k).M ≤ ρ.re) :
    HasSum (fun j ↦ (D k).c j * ((|(D k).lam j| : ℝ) : ℂ) ^ (-ρ)) (maassLD D k 0 ρ) := by
  have h := ((D k).hasSum_mellin_besselSum (fun _ ↦ (1 : ℂ)) (p := 0) (weight_one_le (D k))
    0 ρ (by simpa using h1) (by simpa using h2)).mul_right (4 * ((Gammaℝ ρ)⁻¹) ^ 2)
  have e : maassLD D k 0 ρ =
      mellin (fun t : ℝ ↦ (D k).besselSum (fun _ ↦ (1 : ℂ)) 0 t) ρ *
        (4 * ((Gammaℝ ρ)⁻¹) ^ 2) := by
    simp only [maassLD, Nat.zero_mod, ite_true, maassL0, maassPhi0, sub_self]; ring
  rw [e]
  refine h.congr_fun fun j ↦ ?_
  rw [one_mul, mul_assoc, mul_assoc, ← mul_assoc _ (besselKMellin 0 ρ),
    besselKMellin_gammaR _ (abs_nonneg _) h1]

/-- **`L_1` is the Dirichlet series** `Σ_j c_j λ_j |λ_j|^{−ρ−1}` for `Re ρ > −1`,
`Re ρ ≥ M`. -/
theorem hasSum_maassLD_one {ρ : ℂ} (h1 : 0 < ρ.re + 1) (h2 : (D k).M ≤ ρ.re) :
    HasSum (fun j ↦ (D k).c j * (D k).lam j * ((|(D k).lam j| : ℝ) : ℂ) ^ (-(ρ + 1)))
      (maassLD D k 1 ρ) := by
  have h := ((D k).hasSum_mellin_besselSum (fun j ↦ (((D k).lam j : ℝ) : ℂ)) (p := 1)
    (weight_lam_le (D k)) 0 (ρ + 1) (by simpa using h1) (by simp; linarith)).mul_right
    (4 * ((Gammaℝ (ρ + 1))⁻¹) ^ 2)
  have hf : (fun t : ℝ ↦ maassPhi1 D (1 / 2 - 1 / 2) k t) =
      fun t : ℝ ↦ (t : ℂ) ^ (1 : ℂ) • (D k).besselSum (fun j ↦ (((D k).lam j : ℝ) : ℂ)) 0 t := by
    funext t; simp [maassPhi1]
  have e : maassLD D k 1 ρ =
      mellin (fun t : ℝ ↦ (D k).besselSum (fun j ↦ (((D k).lam j : ℝ) : ℂ)) 0 t) (ρ + 1) *
        (4 * ((Gammaℝ (ρ + 1))⁻¹) ^ 2) := by
    simp only [maassLD, Nat.one_mod, one_ne_zero, ite_false, maassL1]
    rw [hf, mellin_cpow_smul]; ring
  rw [e]
  refine h.congr_fun fun j ↦ ?_
  have := besselKMellin_gammaR _ (abs_nonneg ((D k).lam j)) (σ := ρ + 1) (by simpa using h1)
  linear_combination (-((D k).lam j * (D k).c j)) * this

end Dir

end QSeries.Analytic
