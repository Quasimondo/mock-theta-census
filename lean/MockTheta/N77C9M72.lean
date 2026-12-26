module

public import MockTheta.N77C9Delta
import Mathlib.Tactic

/-!
# v187 Observation M72 at even order: the size of `Δ_e` and of `Σ_{i<M}(−ζ; ζ)_i`

From the exact formula `Δ_e = (−1)^{(e+1)/2}·2N·(Ψ(ζ) − R)` (`n77_c9_Delta_eq`), `R = 2/3 +
O(N^{−1/2})` (`n77_c9_R_bound`) and `Ψ(ζ) = −wN^{1/2}e^{iπN/3} + 2/3 + O(N^{−1/2})`
(`n75_obsM72_size`), at `ζ = e(−1/N)`, `N = 2M`, `w = e^{iπ/4}`:

* `Δ₋₁ = −2wN^{3/2}e^{iπN/3} + O(N^{1/2})` (`n77_c9_Delta_m1`);
* `Δ_e = (−1)^{(e+1)/2}·2NΨ(ζ)·(1 + O(N^{−1/2}))` (`n77_c9_Delta_rel`);
* `Σ_{i<M}(−ζ; ζ)_i = (N/√2)e(−N/48) + O(1)` and Cohen's `σ(e(−1/N)) = −√2N·e(−N/48) + O(1)`
  (`n77_c9_A_size`, `n77_c9_sigma_size`);
* `n77_c9_obsM72`: these together with `n77_h8_obsM72`.
-/

@[expose] public section

open Filter Topology Finset Complex
open scoped Real

noncomputable section

namespace MockTheta.N77

open MockTheta.RK MockTheta.N75 MockTheta.N6

/-- The size of `Ψ` in the notation of this file. -/
lemma n77_c9_Psi_size : ∃ C : ℝ, ∀ M : ℕ, 0 < M →
    ‖2 * n77_c9_B M - (-cexp (π * I / 4) * ((√((2 * M : ℕ) : ℝ) : ℝ) : ℂ) *
      cexp (π * I * (2 * M : ℕ) / 3) + 2 / 3)‖ ≤ C / √((2 * M : ℕ) : ℝ) := by
  obtain ⟨C, hC⟩ := n75_obsM72_size
  refine ⟨C, fun M hM ↦ ?_⟩
  have h := hC M hM
  rwa [← n77_c9_z_eq] at h

/-- `R` in terms of `N`. -/
lemma n77_c9_R_size : ∃ C : ℝ, 0 ≤ C ∧ ∀ M : ℕ, 0 < M →
    ‖n77_c9_R M - 2 / 3‖ ≤ C / √((2 * M : ℕ) : ℝ) := by
  obtain ⟨C, hC⟩ := n77_c9_R_bound
  refine ⟨√2 * |C|, by positivity, fun M hM ↦ ?_⟩
  have hM' : (0 : ℝ) < M := by exact_mod_cast hM
  have e : √((2 * M : ℕ) : ℝ) = √2 * √M := by push_cast; rw [Real.sqrt_mul (by norm_num)]
  refine (hC M hM).trans ?_
  rw [e, mul_div_mul_left _ _ (by positivity)]
  gcongr
  exact le_abs_self C

/-- **`Δ₋₁ = −2wN^{3/2}e^{iπN/3} + O(N^{1/2})`** at `ζ = e(−1/N)`, `N = 2M`. -/
theorem n77_c9_Delta_m1 : ∃ C : ℝ, ∀ M : ℕ, 0 < M →
    ‖n75_e_Delta (cexp (-(2 * π * I) / (2 * M))) M (-1) -
        (-2 * cexp (π * I / 4) * (((2 * M : ℕ) * √((2 * M : ℕ) : ℝ) : ℝ) : ℂ) *
          cexp (π * I * (2 * M : ℕ) / 3))‖ ≤ C * √((2 * M : ℕ) : ℝ) := by
  obtain ⟨C₁, hC₁⟩ := n77_c9_Psi_size
  obtain ⟨C₂, -, hC₂⟩ := n77_c9_R_size
  refine ⟨2 * (C₁ + C₂), fun M hM ↦ ?_⟩
  set N : ℕ := 2 * M with hN
  have hN0 : (0 : ℝ) < N := by rw [hN]; push_cast; exact_mod_cast (by omega : 0 < 2 * M)
  have hsq : (0 : ℝ) < √(N : ℝ) := Real.sqrt_pos.2 hN0
  have hNs : (N : ℝ) = √(N : ℝ) * √(N : ℝ) := (Real.mul_self_sqrt hN0.le).symm
  rw [show cexp (-(2 * π * I) / (2 * M)) = n77_c9_z M from rfl, n77_c9_Delta_eq hM]
  set w := cexp (π * I / 4)
  set e := cexp (π * I * (N : ℕ) / 3)
  have key : -(2 * (N : ℂ)) * (-1 : ℂ) ^ (-1 : ℤ) * (2 * n77_c9_B M - n77_c9_R M) -
      (-2 * w * (((N : ℝ) * √(N : ℝ) : ℝ) : ℂ) * e) =
      2 * (N : ℂ) * ((2 * n77_c9_B M - (-w * ((√(N : ℝ) : ℝ) : ℂ) * e + 2 / 3)) +
        (2 / 3 - n77_c9_R M)) := by
    rw [zpow_neg_one]; push_cast; ring
  rw [show ((2 * M : ℕ) : ℂ) = (N : ℂ) from rfl, key, norm_mul, norm_mul, Complex.norm_two,
    Complex.norm_natCast]
  have h1 := hC₁ M hM
  have h2 := hC₂ M hM
  rw [norm_sub_rev] at h2
  have h3 := norm_add_le (2 * n77_c9_B M - (-w * ((√(N : ℝ) : ℝ) : ℂ) * e + 2 / 3))
    (2 / 3 - n77_c9_R M)
  calc 2 * (N : ℝ) * ‖2 * n77_c9_B M - (-w * ((√(N : ℝ) : ℝ) : ℂ) * e + 2 / 3) +
        (2 / 3 - n77_c9_R M)‖ ≤ 2 * N * (C₁ / √(N : ℝ) + C₂ / √(N : ℝ)) := by
        gcongr; linarith
    _ = 2 * (C₁ + C₂) * ((N : ℝ) / √(N : ℝ)) := by ring
    _ = 2 * (C₁ + C₂) * √(N : ℝ) := by
        rw [show (N : ℝ) / √(N : ℝ) = √(N : ℝ) by rw [div_eq_iff hsq.ne']; exact hNs]

lemma n77_c9_sqrt_N_ge_one {M : ℕ} (hM : 0 < M) : 1 ≤ √((2 * M : ℕ) : ℝ) := by
  rw [Real.le_sqrt (by norm_num) (by positivity)]
  have : (1 : ℝ) ≤ M := by exact_mod_cast hM
  push_cast; linarith

lemma n77_c9_norm_lead (M : ℕ) :
    ‖-cexp (π * I / 4) * ((√((2 * M : ℕ) : ℝ) : ℝ) : ℂ) * cexp (π * I * (2 * M : ℕ) / 3)‖ =
      √((2 * M : ℕ) : ℝ) := by
  rw [norm_mul, norm_mul, norm_neg, Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _)]
  have h1 : ‖cexp (π * I / 4)‖ = 1 := by
    rw [show (π : ℂ) * I / 4 = ((π / 4 : ℝ) : ℂ) * I by push_cast; ring,
      Complex.norm_exp_ofReal_mul_I]
  have h2 : ‖cexp (π * I * (2 * M : ℕ) / 3)‖ = 1 := by
    rw [show (π : ℂ) * I * (2 * M : ℕ) / 3 = ((π * (2 * M : ℕ) / 3 : ℝ) : ℂ) * I by
      push_cast; ring, Complex.norm_exp_ofReal_mul_I]
  rw [h1, h2]; ring

/-- **`Δ_e = (−1)^{(e+1)/2}·2NΨ(ζ)(1 + O(N^{−1/2}))`** at `ζ = e(−1/N)`, `N = 2M`, `e = 2k + 1`,
`Ψ(ζ) = 2Σ_{i<M}(−1)^i(−ζ; ζ)_i`. -/
theorem n77_c9_Delta_rel : ∃ C : ℝ, ∃ M₀ : ℕ, 0 < M₀ ∧ ∀ M : ℕ, M₀ ≤ M → ∀ k : ℤ,
    ‖n75_e_Delta (cexp (-(2 * π * I) / (2 * M))) M k -
        (-1) ^ (k + 1) * (2 * (2 * M : ℕ)) * (2 * ∑ i ∈ range M, (-1) ^ i *
          qPochhammer (-cexp (-(2 * π * I) / (2 * M))) (cexp (-(2 * π * I) / (2 * M))) i)‖ ≤
      C / √((2 * M : ℕ) : ℝ) * ‖2 * ((2 * M : ℕ) : ℂ) * (2 * ∑ i ∈ range M, (-1) ^ i *
          qPochhammer (-cexp (-(2 * π * I) / (2 * M))) (cexp (-(2 * π * I) / (2 * M))) i)‖ := by
  obtain ⟨C₁, hC₁⟩ := n77_c9_Psi_size
  obtain ⟨C₂, hC₂0, hC₂⟩ := n77_c9_R_size
  set X₀ : ℝ := 4 / 3 + 2 * |C₁| + 2
  refine ⟨2 * (2 / 3 + C₂), ⌈X₀ ^ 2⌉₊ + 1, by omega, fun M hM k ↦ ?_⟩
  have hM0 : 0 < M := by omega
  set N : ℕ := 2 * M with hN
  have hN0 : (0 : ℝ) < N := by rw [hN]; push_cast; exact_mod_cast (by omega : 0 < 2 * M)
  have hsq : (0 : ℝ) < √(N : ℝ) := Real.sqrt_pos.2 hN0
  have hs1 := n77_c9_sqrt_N_ge_one hM0
  have hX : X₀ ≤ √(N : ℝ) := by
    rw [Real.le_sqrt (by positivity) hN0.le]
    have h1 := Nat.le_ceil (X₀ ^ 2)
    have h2 : (⌈X₀ ^ 2⌉₊ : ℝ) + 1 ≤ M := by exact_mod_cast hM
    rw [hN]; push_cast; linarith
  rw [show cexp (-(2 * π * I) / (2 * M)) = n77_c9_z M from rfl, n77_c9_Delta_eq hM0,
    show ∑ i ∈ range M, (-1) ^ i * qPochhammer (-n77_c9_z M) (n77_c9_z M) i = n77_c9_B M
      from rfl]
  have e : -(2 * ((N : ℕ) : ℂ)) * (-1 : ℂ) ^ k * (2 * n77_c9_B M - n77_c9_R M) -
      (-1) ^ (k + 1) * (2 * (N : ℂ)) * (2 * n77_c9_B M) =
      (-1) ^ k * (2 * (N : ℂ)) * n77_c9_R M := by
    rw [zpow_add_one₀ (by norm_num)]; ring
  rw [show ((2 * M : ℕ) : ℂ) = (N : ℂ) from rfl, e]
  have hnk : ‖(-1 : ℂ) ^ k‖ = 1 := by rw [norm_zpow, norm_neg, norm_one, one_zpow]
  have hn2 : ‖(2 * (N : ℂ))‖ = 2 * N := by rw [norm_mul, Complex.norm_two, Complex.norm_natCast]
  rw [norm_mul, norm_mul, hnk, hn2, one_mul, norm_mul (2 * (N : ℂ)), hn2]
  -- `‖R‖ ≤ 2/3 + C₂`
  have hR : ‖n77_c9_R M‖ ≤ 2 / 3 + C₂ := by
    have h := hC₂ M hM0
    have h' : C₂ / √(N : ℝ) ≤ C₂ := div_le_self hC₂0 hs1
    have := norm_sub_norm_le (n77_c9_R M) (2 / 3)
    have n23 : ‖(2 / 3 : ℂ)‖ = 2 / 3 := by norm_num
    linarith
  -- `‖2B‖ ≥ √N/2`
  have hB : √(N : ℝ) / 2 ≤ ‖2 * n77_c9_B M‖ := by
    have h := hC₁ M hM0
    have hl := n77_c9_norm_lead M
    have t1 := norm_sub_norm_le (-cexp (π * I / 4) * ((√((2 * M : ℕ) : ℝ) : ℝ) : ℂ) *
      cexp (π * I * (2 * M : ℕ) / 3) + 2 / 3) (2 * n77_c9_B M)
    have t2 := norm_add_le (-cexp (π * I / 4) * ((√((2 * M : ℕ) : ℝ) : ℝ) : ℂ) *
      cexp (π * I * (2 * M : ℕ) / 3)) (2 / 3)
    have t3 := norm_sub_norm_le (-cexp (π * I / 4) * ((√((2 * M : ℕ) : ℝ) : ℝ) : ℂ) *
      cexp (π * I * (2 * M : ℕ) / 3)) (-(2 / 3))
    rw [sub_neg_eq_add, norm_neg] at t3
    rw [norm_sub_rev] at t1
    have n23 : ‖(2 / 3 : ℂ)‖ = 2 / 3 := by norm_num
    have hc : C₁ / √(N : ℝ) ≤ |C₁| :=
      (div_le_self (abs_nonneg _) hs1).trans' (by gcongr; exact le_abs_self _)
    rw [hl] at t3
    have : ‖2 * n77_c9_B M - (-cexp (π * I / 4) * ((√((2 * M : ℕ) : ℝ) : ℝ) : ℂ) *
      cexp (π * I * (2 * M : ℕ) / 3) + 2 / 3)‖ ≤ |C₁| := h.trans hc
    simp only [← hN] at this t1 t3 hl
    have hX0 : X₀ = 4 / 3 + 2 * |C₁| + 2 := rfl
    linarith
  calc 2 * (N : ℝ) * ‖n77_c9_R M‖ ≤ (2 / 3 + C₂) * (2 * N) := by rw [mul_comm]; gcongr
    _ = 2 * (2 / 3 + C₂) / √(N : ℝ) * (2 * N * (√(N : ℝ) / 2)) := by
        field_simp
    _ ≤ 2 * (2 / 3 + C₂) / √(N : ℝ) * (2 * N * ‖2 * n77_c9_B M‖) := by gcongr

/-- The phase: `(−1)^M e((M + 1)/4)·e(−(M − 1)/8)·(−w)·e^{iπN/3} = e(−N/48)`. -/
lemma n77_c9_phase (M : ℕ) :
    (-1) ^ M * cexp (π * I * (M + 1) / 2) * cexp (2 * π * I * (-((M : ℂ) - 1) / 8)) *
        (-cexp (π * I / 4) * cexp (π * I * (2 * M : ℕ) / 3)) =
      cexp (-(2 * π * I * (2 * M : ℕ) / 48)) := by
  have hm : ((-1 : ℂ)) ^ M = cexp (M * (π * I)) := by
    rw [Complex.exp_nat_mul, Complex.exp_pi_mul_I]
  have hn : (-1 : ℂ) = cexp (π * I) := by rw [Complex.exp_pi_mul_I]
  rw [hm, show -cexp (π * I / 4) = cexp (π * I) * cexp (π * I / 4) by rw [← hn]; ring]
  simp only [← Complex.exp_add]
  have e : (M : ℂ) * (π * I) + π * I * (M + 1) / 2 + 2 * π * I * (-((M : ℂ) - 1) / 8) +
      (π * I + π * I / 4 + π * I * (2 * M : ℕ) / 3) =
      -(2 * π * I * (2 * M : ℕ) / 48) + ((M + 1 : ℕ) : ℂ) * (2 * π * I) := by
    push_cast; ring
  rw [e, Complex.exp_add, Complex.exp_nat_mul_two_pi_mul_I, mul_one]

/-- **`Σ_{i<M}(−ζ; ζ)_i = (N/√2)e(−N/48) + O(1)`** at `ζ = e(−1/N)`, `N = 2M`. -/
theorem n77_c9_A_size : ∃ C : ℝ, ∀ M : ℕ, 0 < M →
    ‖∑ i ∈ range M, qPochhammer (-cexp (-(2 * π * I) / (2 * M))) (cexp (-(2 * π * I) / (2 * M))) i -
        (((2 * M : ℕ) / √2 : ℝ) : ℂ) * cexp (-(2 * π * I * (2 * M : ℕ) / 48))‖ ≤ C := by
  obtain ⟨C₁, hC₁⟩ := n77_c9_Psi_size
  obtain ⟨C₂, -, hC₂⟩ := n77_c9_R_size
  refine ⟨C₁ + C₂, fun M hM ↦ ?_⟩
  have hM' : (0 : ℝ) < M := by exact_mod_cast hM
  set N : ℕ := 2 * M with hN
  have hN0 : (0 : ℝ) < N := by rw [hN]; push_cast; positivity
  have hsq : (0 : ℝ) < √(N : ℝ) := Real.sqrt_pos.2 hN0
  have hA := n77_c9_A_eq hM
  rw [n77_c9_poch_top, show ∏ j ∈ range (M - 1), (1 + n77_c9_z M ^ (j + 1)) =
    ∏ j ∈ range (M - 1), (1 + cexp (-(2 * π * I) / (2 * M)) ^ (j + 1)) from rfl,
    rk_P183c_value hM] at hA
  rw [show ∑ i ∈ range M, qPochhammer (-cexp (-(2 * π * I) / (2 * M)))
    (cexp (-(2 * π * I) / (2 * M))) i = n77_c9_A M from rfl, hA]
  set w := cexp (π * I / 4)
  set e := cexp (π * I * (N : ℕ) / 3)
  set s : ℂ := (-1) ^ M * cexp (π * I * (M + 1) / 2) * cexp (2 * π * I * (-((M : ℂ) - 1) / 8))
  have hs : ‖s‖ = 1 := by
    simp only [s, norm_mul, norm_pow, norm_neg, norm_one, one_pow, one_mul, Complex.norm_exp]
    simp
  have hph := n77_c9_phase M
  -- `√M·√N = N/√2`
  have hmn : √(M : ℝ) * √(N : ℝ) = (N : ℝ) / √2 := by
    have h2 : (0 : ℝ) < √2 := by positivity
    have h22 : √2 * √2 = 2 := Real.mul_self_sqrt (by norm_num)
    rw [← Real.sqrt_mul hM'.le, hN, eq_div_iff h2.ne']
    push_cast
    rw [show (M : ℝ) * (2 * M) = (M * √2) ^ 2 by rw [mul_pow, Real.sq_sqrt (by norm_num)]; ring,
      Real.sqrt_sq (by positivity)]
    linear_combination (M : ℝ) * h22
  have key : (-1) ^ M * cexp (π * I * (M + 1) / 2) *
        ((√(M : ℝ) : ℂ) * cexp (2 * π * I * (-((M : ℂ) - 1) / 8))) *
        (2 * n77_c9_B M - n77_c9_R M) -
      (((N : ℝ) / √2 : ℝ) : ℂ) * cexp (-(2 * π * I * (N : ℕ) / 48)) =
      (√(M : ℝ) : ℂ) * s * ((2 * n77_c9_B M - (-w * ((√(N : ℝ) : ℝ) : ℂ) * e + 2 / 3)) +
        (2 / 3 - n77_c9_R M)) := by
    rw [← hph, ← hmn]; simp only [s, e, w, hN]; push_cast; ring
  rw [show ((2 * M : ℕ) : ℝ) = (N : ℝ) from rfl, key, norm_mul, norm_mul, hs, mul_one,
    Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _)]
  have h1 := hC₁ M hM
  have h2 := hC₂ M hM
  rw [norm_sub_rev] at h2
  have h3 := norm_add_le (2 * n77_c9_B M - (-w * ((√(N : ℝ) : ℝ) : ℂ) * e + 2 / 3))
    (2 / 3 - n77_c9_R M)
  have hle : √(M : ℝ) ≤ √(N : ℝ) := Real.sqrt_le_sqrt (by rw [hN]; push_cast; linarith)
  rw [← hN] at h1 h2
  have hX : ‖2 * n77_c9_B M - (-w * ((√(N : ℝ) : ℝ) : ℂ) * e + 2 / 3) +
      (2 / 3 - n77_c9_R M)‖ ≤ (C₁ + C₂) / √(N : ℝ) := by rw [add_div]; linarith
  calc √(M : ℝ) * ‖2 * n77_c9_B M - (-w * ((√(N : ℝ) : ℝ) : ℂ) * e + 2 / 3) +
        (2 / 3 - n77_c9_R M)‖ ≤ √(N : ℝ) * ((C₁ + C₂) / √(N : ℝ)) :=
        mul_le_mul hle hX (norm_nonneg _) (Real.sqrt_nonneg _)
    _ = C₁ + C₂ := by field_simp

/-- **Cohen's `σ(e(−1/N)) = −√2N·e(−N/48) + O(1)`** for even `N = 2M`. -/
theorem n77_c9_sigma_size : ∃ C : ℝ, ∀ M : ℕ, 0 < M →
    ‖n6_sigM (cexp (-(2 * π * I) / (2 * M))) (2 * M) +
        ((√2 * (2 * M : ℕ) : ℝ) : ℂ) * cexp (-(2 * π * I * (2 * M : ℕ) / 48))‖ ≤ C := by
  obtain ⟨C, hC⟩ := n77_c9_A_size
  refine ⟨2 * C, fun M hM ↦ ?_⟩
  have hprim : IsPrimitiveRoot (cexp (-(2 * π * I) / (2 * M))) (2 * M) := by
    have h := n75_zeta_prim (N := 2 * M) (by omega)
    convert h using 2; push_cast; ring
  have hs := n77_d9_sum_eq_neg_sigma hprim hM
  have h := hC M hM
  rw [hs] at h
  have e : n6_sigM (cexp (-(2 * π * I) / (2 * M))) (2 * M) +
      ((√2 * (2 * M : ℕ) : ℝ) : ℂ) * cexp (-(2 * π * I * (2 * M : ℕ) / 48)) =
      -2 * (-n6_sigM (cexp (-(2 * π * I) / (2 * M))) (2 * M) / 2 -
        (((2 * M : ℕ) / √2 : ℝ) : ℂ) * cexp (-(2 * π * I * (2 * M : ℕ) / 48))) := by
    have h2 : (√2 : ℝ) ≠ 0 := by positivity
    have : (√2 * (2 * M : ℕ) : ℝ) = 2 * ((2 * M : ℕ) / √2) := by
      field_simp; rw [Real.sq_sqrt (by norm_num)]
    rw [this]; push_cast; ring
  rw [e, norm_mul, norm_neg, Complex.norm_two]
  linarith

end MockTheta.N77
