module

public import MockTheta.N77N9Thm309
import Mathlib.Tactic

/-!
# v277 Corollary 144: the sum of Observation M72 and `Δ_e` at `e(−1/N)`, `N` even

From Theorem 309 with `σ(ζ) = −2Σ_{i<M}(−ζ; ζ)_i` (Lemma P378 (e)) and
`Δ_e = −2(−1)^{M+k}M^{1/2}e(−(M − 1)/8)σ(ζ)` (`e = 2k + 1`; Theorem 194 and Lemma P183 (c) of
v187, `n77_d9_Delta_sigma`):

* (a) `Σ_{i<M}(−ζ; ζ)_i = (N/√2)e(−N/48 + 1/(24N)) − ½σ̂_J(τ) + O(N^{−J})`, in particular
  `= (N/√2)e(−N/48) − 1 + (πi/(12√2))e(−N/48) + O(1/N)`;
* (b) `Δ_e = (−1)^{(e+1)/2}[−2wN^{3/2}e^{iπN/3}e(1/(24N)) +
  (−1)^M(2N)^{1/2}e(−(M − 1)/8)σ̂_J(τ)] + O(N^{1/2−J})`.
-/

@[expose] public section

open Filter Topology Finset Complex Metric QSeries.Analytic
open scoped QTheory Real Nat

noncomputable section

namespace MockTheta.N77

open MockTheta.N6 MockTheta.N55 MockTheta.N75 MockTheta.RK

lemma n77_n9_half_sqrt (x : ℝ) : ((√2 * x : ℝ) : ℂ) / 2 = ((x / √2 : ℝ) : ℂ) := by
  have h : √2 * x / 2 = x / √2 := by
    have hs : (0 : ℝ) < √2 := by positivity
    field_simp; rw [Real.sq_sqrt (by norm_num)]; ring
  rw [← h]; push_cast; ring

/-- **Corollary 144 (a)**: `Σ_{i<M}(−ζ; ζ)_i = (N/√2)e(−N/48 + 1/(24N)) − ½σ̂_J(τ) + O(N^{−J})`. -/
theorem n77_n9_cor144a (J : ℕ) : ∃ C : ℝ, ∀ M : ℕ, 0 < M →
    ‖∑ i ∈ range M, qPochhammer (-cexp (-(2 * π * I) / (2 * M))) (cexp (-(2 * π * I) / (2 * M))) i -
        ((((2 * M : ℕ) : ℝ) / √2 : ℝ) : ℂ) * cexp (-(2 * π * I * (2 * M : ℕ) / 48)) *
          cexp (2 * π * I / (24 * (2 * M : ℕ))) +
        n77_n9_sigHat J (2 * π * I / (2 * M)) / 2‖ ≤ C / ((2 * M : ℕ) : ℝ) ^ J := by
  obtain ⟨C, hC⟩ := n77_n9_thm309_est J
  refine ⟨C / 2, fun M hM ↦ ?_⟩
  have hs := n77_d9_sum_eq_neg_sigma (n77_n9_prim hM) hM
  rw [hs, ← n77_n9_half_sqrt]
  have e : -n6_sigM (cexp (-(2 * π * I) / (2 * M))) (2 * M) / 2 -
      ((√2 * ((2 * M : ℕ) : ℝ) : ℝ) : ℂ) / 2 * cexp (-(2 * π * I * (2 * M : ℕ) / 48)) *
        cexp (2 * π * I / (24 * (2 * M : ℕ))) + n77_n9_sigHat J (2 * π * I / (2 * M)) / 2 =
      -(1 / 2) * (n6_sigM (cexp (-(2 * π * I) / (2 * M))) (2 * M) +
        ((√2 * (2 * M : ℕ) : ℝ) : ℂ) * cexp (-(2 * π * I * (2 * M : ℕ) / 48)) *
          cexp (2 * π * I / (24 * (2 * M : ℕ))) - n77_n9_sigHat J (2 * π * I / (2 * M))) := by
    ring
  rw [e, norm_mul, norm_neg, norm_div, norm_one, Complex.norm_two]
  have h := hC M hM
  linarith [mul_le_mul_of_nonneg_left h (by norm_num : (0 : ℝ) ≤ 1 / 2),
    show C / 2 / ((2 * M : ℕ) : ℝ) ^ J = 1 / 2 * (C / ((2 * M : ℕ) : ℝ) ^ J) by ring]

/-- **Corollary 144 (a)** at `J = 1`:
`Σ_{i<M}(−ζ; ζ)_i = (N/√2)e(−N/48) − 1 + (πi/(12√2))e(−N/48) + O(1/N)`. -/
theorem n77_n9_cor144a_one : ∃ C : ℝ, ∀ M : ℕ, 0 < M →
    ‖∑ i ∈ range M, qPochhammer (-cexp (-(2 * π * I) / (2 * M))) (cexp (-(2 * π * I) / (2 * M))) i -
        ((((2 * M : ℕ) : ℝ) / √2 : ℝ) : ℂ) * cexp (-(2 * π * I * (2 * M : ℕ) / 48)) + 1 -
        π * I / (12 * √2) * cexp (-(2 * π * I * (2 * M : ℕ) / 48))‖ ≤
      C / ((2 * M : ℕ) : ℝ) := by
  obtain ⟨C, hC⟩ := n77_n9_thm309_one
  refine ⟨C / 2, fun M hM ↦ ?_⟩
  have hs := n77_d9_sum_eq_neg_sigma (n77_n9_prim hM) hM
  rw [hs, ← n77_n9_half_sqrt]
  have hs2 : (√2 : ℂ) ≠ 0 := by
    rw [show (√2 : ℂ) = ((√2 : ℝ) : ℂ) from rfl]; exact ofReal_ne_zero.2 (by positivity)
  have hs22 : (√2 : ℂ) * √2 = 2 := by
    rw [← ofReal_mul, Real.mul_self_sqrt (by norm_num)]; norm_num
  have e : -n6_sigM (cexp (-(2 * π * I) / (2 * M))) (2 * M) / 2 -
      ((√2 * ((2 * M : ℕ) : ℝ) : ℝ) : ℂ) / 2 * cexp (-(2 * π * I * (2 * M : ℕ) / 48)) + 1 -
      π * I / (12 * √2) * cexp (-(2 * π * I * (2 * M : ℕ) / 48)) =
      -(1 / 2) * (n6_sigM (cexp (-(2 * π * I) / (2 * M))) (2 * M) +
        ((√2 * (2 * M : ℕ) : ℝ) : ℂ) * cexp (-(2 * π * I * (2 * M : ℕ) / 48)) - 2 +
        (√2 : ℂ) * π * I / 12 * cexp (-(2 * π * I * (2 * M : ℕ) / 48))) := by
    field_simp
    linear_combination (π * I * cexp (-(2 * π * I * (2 * M : ℕ) / 48))) * hs22
  rw [e, norm_mul, norm_neg, norm_div, norm_one, Complex.norm_two]
  have h := hC M hM
  linarith [mul_le_mul_of_nonneg_left h (by norm_num : (0 : ℝ) ≤ 1 / 2),
    show C / 2 / ((2 * M : ℕ) : ℝ) = 1 / 2 * (C / ((2 * M : ℕ) : ℝ)) by ring]

/-- The phase: `(−1)^M e(−(M − 1)/8)e(−N/48) = w·e^{iπN/3}`. -/
lemma n77_n9_phase2 (M : ℕ) :
    (-1) ^ M * cexp (2 * π * I * (-((M : ℂ) - 1) / 8)) * cexp (-(2 * π * I * (2 * M : ℕ) / 48)) =
      cexp (π * I / 4) * cexp (π * I * (2 * M : ℕ) / 3) := by
  have hm : ((-1 : ℂ)) ^ M = cexp (M * (π * I)) := by
    rw [Complex.exp_nat_mul, Complex.exp_pi_mul_I]
  rw [hm]
  simp only [← Complex.exp_add]
  congr 1
  push_cast; ring

/-- **Corollary 144 (b)**: for `e = 2k + 1`,
`Δ_e = (−1)^{(e+1)/2}[−2wN^{3/2}e^{iπN/3}e(1/(24N)) + (−1)^M(2N)^{1/2}e(−(M−1)/8)σ̂_J(τ)]
+ O(N^{1/2−J})`. -/
theorem n77_n9_cor144b (J : ℕ) : ∃ C : ℝ, ∀ M : ℕ, 0 < M → ∀ k : ℤ,
    ‖n75_e_Delta (cexp (-(2 * π * I) / (2 * M))) M k -
        (-1) ^ (k + 1) * (-2 * cexp (π * I / 4) * (((2 * M : ℕ) * √((2 * M : ℕ) : ℝ) : ℝ) : ℂ) *
          cexp (π * I * (2 * M : ℕ) / 3) * cexp (2 * π * I / (24 * (2 * M : ℕ))) +
          (-1) ^ M * ((√(2 * (2 * M : ℕ)) : ℝ) : ℂ) * cexp (2 * π * I * (-((M : ℂ) - 1) / 8)) *
            n77_n9_sigHat J (2 * π * I / (2 * M)))‖ ≤
      C * √((2 * M : ℕ) : ℝ) / ((2 * M : ℕ) : ℝ) ^ J := by
  obtain ⟨C, hC⟩ := n77_n9_thm309_est J
  refine ⟨2 * |C|, fun M hM k ↦ ?_⟩
  have hD := (n77_d9_Delta_sigma).2.2 hM k
  rw [hD]
  set σ := n6_sigM (cexp (-(2 * π * I) / (2 * M))) (2 * M)
  set E := cexp (2 * π * I / (24 * (2 * M : ℕ)))
  set e48 := cexp (-(2 * π * I * (2 * M : ℕ) / 48))
  set e8 := cexp (2 * π * I * (-((M : ℂ) - 1) / 8))
  set w := cexp (π * I / 4)
  set u := cexp (π * I * (2 * M : ℕ) / 3)
  set S := n77_n9_sigHat J (2 * π * I / (2 * M))
  set Y := σ + ((√2 * (2 * M : ℕ) : ℝ) : ℂ) * e48 * E - S with hY
  have hph := n77_n9_phase2 M
  have hk : (-1 : ℂ) ^ ((M : ℤ) + k) = (-1) ^ M * (-1) ^ k := by
    rw [zpow_add₀ (by norm_num), zpow_natCast]
  have hk1 : (-1 : ℂ) ^ (k + 1) = -(-1) ^ k := by
    rw [zpow_add₀ (by norm_num), zpow_one]; ring
  have hM' : (0 : ℝ) ≤ M := Nat.cast_nonneg M
  have hq1 : ((√(M : ℝ) : ℝ) : ℂ) * ((√2 * (2 * M : ℕ) : ℝ) : ℂ) =
      (((2 * M : ℕ) * √((2 * M : ℕ) : ℝ) : ℝ) : ℂ) := by
    rw [← ofReal_mul]; congr 1; push_cast
    rw [Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 2)]; ring
  have hq2 : ((√(2 * (2 * M : ℕ)) : ℝ) : ℂ) = 2 * ((√(M : ℝ) : ℝ) : ℂ) := by
    have : √(2 * ((2 * M : ℕ) : ℝ)) = 2 * √(M : ℝ) := by
      push_cast
      rw [show 2 * (2 * (M : ℝ)) = 2 ^ 2 * M by ring, Real.sqrt_mul (by norm_num),
        Real.sqrt_sq (by norm_num)]
    exact_mod_cast this
  have e : -2 * (-1) ^ ((M : ℤ) + k) * ((√(M : ℝ) : ℝ) : ℂ) * e8 * σ -
      (-1) ^ (k + 1) * (-2 * w * (((2 * M : ℕ) * √((2 * M : ℕ) : ℝ) : ℝ) : ℂ) * u * E +
        (-1) ^ M * ((√(2 * (2 * M : ℕ)) : ℝ) : ℂ) * e8 * S) =
      -2 * (-1) ^ ((M : ℤ) + k) * ((√(M : ℝ) : ℝ) : ℂ) * e8 * Y := by
    rw [hY, hk, hk1, hq2, ← hq1]
    linear_combination (2 * (-1) ^ k * ((√(M : ℝ) : ℝ) : ℂ) * ((√2 * (2 * M : ℕ) : ℝ) : ℂ) *
      E) * hph
  rw [show (cexp (-(2 * π * I) / (2 * M))) = cexp (-(2 * Real.pi * I) / (2 * M)) from rfl] at *
  rw [e]
  have he8 : ‖e8‖ = 1 := by
    simp only [e8]; rw [Complex.norm_exp]
    have : (2 * π * I * (-((M : ℂ) - 1) / 8)).re = 0 := by simp
    rw [this, Real.exp_zero]
  have hsgn : ‖(-1 : ℂ) ^ ((M : ℤ) + k)‖ = 1 := by simp
  rw [norm_mul, norm_mul, norm_mul, norm_mul, hsgn, he8, norm_neg, Complex.norm_two,
    Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _)]
  have hy := hC M hM
  have hsq : √(M : ℝ) ≤ √((2 * M : ℕ) : ℝ) := Real.sqrt_le_sqrt (by push_cast; linarith)
  have hN0 : (0 : ℝ) < ((2 * M : ℕ) : ℝ) ^ J := by
    have : (0 : ℝ) < ((2 * M : ℕ) : ℝ) := by exact_mod_cast (show 0 < 2 * M by omega)
    positivity
  calc 2 * 1 * √(M : ℝ) * 1 * ‖Y‖ ≤ 2 * √((2 * M : ℕ) : ℝ) * (|C| / ((2 * M : ℕ) : ℝ) ^ J) := by
        have : ‖Y‖ ≤ |C| / ((2 * M : ℕ) : ℝ) ^ J := hy.trans (by gcongr; exact le_abs_self _)
        have h0 : 0 ≤ ‖Y‖ := norm_nonneg _
        calc 2 * 1 * √(M : ℝ) * 1 * ‖Y‖ = 2 * √(M : ℝ) * ‖Y‖ := by ring
          _ ≤ _ := by gcongr
    _ = _ := by ring

/-- **v277 Corollary 144**. At `ζ = e(−1/N)`, `N = 2M`, `τ = 2πi/N`, `w = e^{iπ/4}`, for every `J`:
(a) `Σ_{i<M}(−ζ; ζ)_i = (N/√2)e(−N/48 + 1/(24N)) − ½σ̂_J(τ) + O(N^{−J})`, in particular
`= (N/√2)e(−N/48) − 1 + (πi/(12√2))e(−N/48) + O(1/N)`; (b) for odd `e = 2k + 1`,
`Δ_e = (−1)^{(e+1)/2}[−2wN^{3/2}e^{iπN/3}e(1/(24N)) + (−1)^M(2N)^{1/2}e(−(M − 1)/8)σ̂_J(τ)]
+ O(N^{1/2−J})`; hence `Δ₋₁ = −2wN^{3/2}e^{iπN/3} + O(N^{1/2})` and
`Δ_e = (−1)^{(e+1)/2}·2NΨ(ζ)(1 + O(N^{−1/2}))`, `Ψ(ζ) = 2Σ_{i<M}(−1)^i(−ζ; ζ)_i`.

Scope: `Δ_e = N75.n75_e_Delta ζ M k`; `σ̂_J = n77_n9_sigHat J`; `O(N^{1/2−J})` as
`C·N^{1/2}/N^J`; the two "hence" clauses are `n77_c9_Delta_m1` and `n77_c9_Delta_rel` (proved
earlier without Theorem 309), `Ψ(ζ)` the radial limit by `n77_c9_obsM72`. Uses Theorem 194 and
Lemma P183 (c) of v187 and Corollary 54 (b) of v193 (formalised).
[formalises: v277 Corollary 144] -/
theorem n77_n9_cor144 :
    (∀ J : ℕ, ∃ C : ℝ, ∀ M : ℕ, 0 < M →
      ‖∑ i ∈ range M, qPochhammer (-cexp (-(2 * π * I) / (2 * M)))
            (cexp (-(2 * π * I) / (2 * M))) i -
          ((((2 * M : ℕ) : ℝ) / √2 : ℝ) : ℂ) * cexp (-(2 * π * I * (2 * M : ℕ) / 48)) *
            cexp (2 * π * I / (24 * (2 * M : ℕ))) +
          n77_n9_sigHat J (2 * π * I / (2 * M)) / 2‖ ≤ C / ((2 * M : ℕ) : ℝ) ^ J) ∧
    (∃ C : ℝ, ∀ M : ℕ, 0 < M →
      ‖∑ i ∈ range M, qPochhammer (-cexp (-(2 * π * I) / (2 * M)))
            (cexp (-(2 * π * I) / (2 * M))) i -
          ((((2 * M : ℕ) : ℝ) / √2 : ℝ) : ℂ) * cexp (-(2 * π * I * (2 * M : ℕ) / 48)) + 1 -
          π * I / (12 * √2) * cexp (-(2 * π * I * (2 * M : ℕ) / 48))‖ ≤
        C / ((2 * M : ℕ) : ℝ)) ∧
    (∀ J : ℕ, ∃ C : ℝ, ∀ M : ℕ, 0 < M → ∀ k : ℤ,
      ‖n75_e_Delta (cexp (-(2 * π * I) / (2 * M))) M k -
          (-1) ^ (k + 1) * (-2 * cexp (π * I / 4) *
            (((2 * M : ℕ) * √((2 * M : ℕ) : ℝ) : ℝ) : ℂ) *
            cexp (π * I * (2 * M : ℕ) / 3) * cexp (2 * π * I / (24 * (2 * M : ℕ))) +
            (-1) ^ M * ((√(2 * (2 * M : ℕ)) : ℝ) : ℂ) *
              cexp (2 * π * I * (-((M : ℂ) - 1) / 8)) * n77_n9_sigHat J (2 * π * I / (2 * M)))‖ ≤
        C * √((2 * M : ℕ) : ℝ) / ((2 * M : ℕ) : ℝ) ^ J) ∧
    (∃ C : ℝ, ∀ M : ℕ, 0 < M →
      ‖n75_e_Delta (cexp (-(2 * π * I) / (2 * M))) M (-1) -
          (-2 * cexp (π * I / 4) * (((2 * M : ℕ) * √((2 * M : ℕ) : ℝ) : ℝ) : ℂ) *
            cexp (π * I * (2 * M : ℕ) / 3))‖ ≤ C * √((2 * M : ℕ) : ℝ)) ∧
    (∃ C : ℝ, ∃ M₀ : ℕ, 0 < M₀ ∧ ∀ M : ℕ, M₀ ≤ M → ∀ k : ℤ,
      ‖n75_e_Delta (cexp (-(2 * π * I) / (2 * M))) M k -
          (-1) ^ (k + 1) * (2 * (2 * M : ℕ)) * (2 * ∑ i ∈ range M, (-1) ^ i *
            qPochhammer (-cexp (-(2 * π * I) / (2 * M))) (cexp (-(2 * π * I) / (2 * M))) i)‖ ≤
        C / √((2 * M : ℕ) : ℝ) * ‖2 * ((2 * M : ℕ) : ℂ) * (2 * ∑ i ∈ range M, (-1) ^ i *
            qPochhammer (-cexp (-(2 * π * I) / (2 * M))) (cexp (-(2 * π * I) / (2 * M))) i)‖) :=
  ⟨n77_n9_cor144a, n77_n9_cor144a_one, n77_n9_cor144b, n77_c9_Delta_m1, n77_c9_Delta_rel⟩

end MockTheta.N77
