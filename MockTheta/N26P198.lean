module

public import MockTheta.N14P22
public import Mathlib.NumberTheory.ModularForms.JacobiTheta.TwoVariable
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Tactic

/-!
# Lemma P198 (v192): `θ₃`, `θ₄` at `e^{−τ}`, `Re τ > 0` (Jacobi's transformation)

`θ₃(q) = Σ_{k∈ℤ} q^{k²}` is `MockTheta.N14.n14_phi`, and `θ₄(q) = θ₃(−q)`.

* `n26_p198_theta3`, `n26_p198_theta4`: for `Re τ > 0`, with the principal root,
  `θ₃(e^{−τ}) = (π/τ)^{1/2}Σ_k e^{−π²k²/τ}`, `θ₄(e^{−τ}) = (π/τ)^{1/2}Σ_k e^{−π²(k+½)²/τ}`
  (Mathlib's `jacobiTheta₂_functional_equation` at `z = 0` and `z = ½`, modulus `iτ/π`);
* `n26_p198_two_tails`: two sequences bounded by `c·rⁿ`, `r ≤ ⅓`, have sums of norm `≤ 3c` in
  all;
* `n26_lemmaP198`: Lemma P198 with the two bounds for `y = Re(1/τ) ≥ 1`.
-/

@[expose] public section

open Complex
open scoped Real

noncomputable section

namespace MockTheta.N26

open MockTheta.N14

/-- `k.natAbs² = k²` in `ℂ`. -/
theorem n26_p198_natAbs_sq (k : ℤ) : ((k.natAbs ^ 2 : ℕ) : ℂ) = (k : ℂ) ^ 2 := by
  rw [Nat.cast_pow, ← Int.cast_natCast (R := ℂ), Int.natCast_natAbs, ← Int.cast_pow, sq_abs,
    Int.cast_pow]

/-- The terms of `θ₃(e^{−τ})` are those of `jacobiTheta₂ 0 (iτ/π)`. -/
theorem n26_p198_term3 (τ : ℂ) (k : ℤ) :
    cexp (-τ) ^ k.natAbs ^ 2 = jacobiTheta₂_term k 0 (I * τ / π) := by
  have hπ : (π : ℂ) ≠ 0 := ofReal_ne_zero.2 Real.pi_ne_zero
  rw [jacobiTheta₂_term, ← Complex.exp_nat_mul, n26_p198_natAbs_sq]
  congr 1
  field_simp
  linear_combination (-(k : ℂ) ^ 2 * τ) * I_sq

/-- The terms of `θ₃(−e^{−τ})` are those of `jacobiTheta₂ ½ (iτ/π)`. -/
theorem n26_p198_term4 (τ : ℂ) (k : ℤ) :
    (-cexp (-τ)) ^ k.natAbs ^ 2 = jacobiTheta₂_term k (1 / 2) (I * τ / π) := by
  have hπ : (π : ℂ) ≠ 0 := ofReal_ne_zero.2 Real.pi_ne_zero
  have hpar : (-1 : ℂ) ^ (k.natAbs ^ 2) = cexp (π * I * k) := by
    rw [show (π : ℂ) * I * k = k * (π * I) by ring, Complex.exp_int_mul, Complex.exp_pi_mul_I]
    rcases Int.even_or_odd k with h | h
    · rw [h.neg_one_zpow, Even.neg_one_pow]
      exact (Int.natAbs_even.2 h).pow_of_ne_zero two_ne_zero
    · rw [h.neg_one_zpow, Odd.neg_one_pow]
      exact (Int.natAbs_odd.2 h).pow
  rw [jacobiTheta₂_term, neg_eq_neg_one_mul (cexp (-τ)), mul_pow, hpar, ← Complex.exp_nat_mul,
    n26_p198_natAbs_sq, ← Complex.exp_add]
  congr 1
  field_simp
  linear_combination (-(k : ℂ) ^ 2 * τ) * I_sq

/-- `θ₃(e^{−τ}) = jacobiTheta₂ 0 (iτ/π)`. -/
theorem n26_p198_phi_eq (τ : ℂ) : n14_phi (cexp (-τ)) = jacobiTheta₂ 0 (I * τ / π) := by
  rw [n14_phi, jacobiTheta₂]
  exact tsum_congr fun k ↦ n26_p198_term3 τ k

/-- `θ₄(e^{−τ}) = θ₃(−e^{−τ}) = jacobiTheta₂ ½ (iτ/π)`. -/
theorem n26_p198_phi_neg_eq (τ : ℂ) :
    n14_phi (-cexp (-τ)) = jacobiTheta₂ (1 / 2) (I * τ / π) := by
  rw [n14_phi, jacobiTheta₂]
  exact tsum_congr fun k ↦ n26_p198_term4 τ k

/-- `1/(−i·(iτ/π))^{1/2} = (π/τ)^{1/2}` for `Re τ > 0`. -/
theorem n26_p198_pref {τ : ℂ} (hτ : 0 < τ.re) :
    1 / (-I * (I * τ / π)) ^ (1 / 2 : ℂ) = ((π : ℂ) / τ) ^ (1 / 2 : ℂ) := by
  have hπ : (π : ℂ) ≠ 0 := ofReal_ne_zero.2 Real.pi_ne_zero
  have h1 : -I * (I * τ / π) = τ / π := by
    field_simp
    linear_combination (-τ) * I_sq
  have h2 : (π : ℂ) / τ = (τ / π)⁻¹ := by rw [inv_div]
  have hre : 0 < (τ / π).re := by
    rw [div_ofReal_re]
    exact div_pos hτ Real.pi_pos
  have harg : (τ / π).arg ≠ π := fun h ↦ by
    have := Complex.arg_eq_pi_iff.1 h
    linarith [this.1]
  rw [h1, h2, Complex.inv_cpow _ _ harg, one_div]

/-- `Im(−1/(iτ/π)) > 0` for `Re τ > 0`. -/
theorem n26_p198_im_pos {τ : ℂ} (hτ : 0 < τ.re) : 0 < (-1 / (I * τ / π)).im := by
  have hτ0 : τ ≠ 0 := fun h ↦ by simp [h] at hτ
  have hπ : (π : ℂ) ≠ 0 := ofReal_ne_zero.2 Real.pi_ne_zero
  have h : -1 / (I * τ / π) = I * ((π : ℂ) * τ⁻¹) := by
    field_simp
    linear_combination (-1 : ℂ) * I_sq
  rw [h, Complex.I_mul_im, Complex.re_ofReal_mul, Complex.inv_re]
  exact mul_pos Real.pi_pos (div_pos hτ (Complex.normSq_pos.2 hτ0))

/-- `Im(iτ/π) > 0` for `Re τ > 0`. -/
theorem n26_p198_im_pos_left {τ : ℂ} (hτ : 0 < τ.re) : 0 < (I * τ / π).im := by
  rw [div_ofReal_im, Complex.I_mul_im]
  exact div_pos hτ Real.pi_pos

/-- The series of `θ₃(e^{−τ})`, `θ₄(e^{−τ})` converge for `Re τ > 0`. -/
theorem n26_p198_summable_phi {τ : ℂ} (hτ : 0 < τ.re) :
    Summable (fun k : ℤ ↦ cexp (-τ) ^ k.natAbs ^ 2) ∧
      Summable (fun k : ℤ ↦ (-cexp (-τ)) ^ k.natAbs ^ 2) :=
  have him := n26_p198_im_pos_left hτ
  ⟨(hasSum_jacobiTheta₂_term 0 him).summable.congr fun k ↦ (n26_p198_term3 τ k).symm,
    (hasSum_jacobiTheta₂_term (1 / 2) him).summable.congr fun k ↦ (n26_p198_term4 τ k).symm⟩

/-- The Gaussian series of `θ₃` on the dual side. -/
theorem n26_p198_hasSum3 {τ : ℂ} (hτ : 0 < τ.re) :
    HasSum (fun k : ℤ ↦ cexp (-(π ^ 2 * (k : ℂ) ^ 2) / τ))
      (jacobiTheta₂ 0 (-1 / (I * τ / π))) := by
  have hτ0 : τ ≠ 0 := fun h ↦ by simp [h] at hτ
  have hπ : (π : ℂ) ≠ 0 := ofReal_ne_zero.2 Real.pi_ne_zero
  convert hasSum_jacobiTheta₂_term 0 (n26_p198_im_pos hτ) using 1
  funext k
  rw [jacobiTheta₂_term]
  congr 1
  field_simp
  ring

/-- The Gaussian series of `θ₄` on the dual side. -/
theorem n26_p198_hasSum4 {τ : ℂ} (hτ : 0 < τ.re) :
    HasSum (fun k : ℤ ↦ cexp (-(π ^ 2 * ((k : ℂ) + 1 / 2) ^ 2) / τ))
      (cexp (-π * I * (1 / 2) ^ 2 / (I * τ / π)) *
        jacobiTheta₂ (1 / 2 / (I * τ / π)) (-1 / (I * τ / π))) := by
  have hτ0 : τ ≠ 0 := fun h ↦ by simp [h] at hτ
  have hπ : (π : ℂ) ≠ 0 := ofReal_ne_zero.2 Real.pi_ne_zero
  have h := (hasSum_jacobiTheta₂_term (1 / 2 / (I * τ / π)) (n26_p198_im_pos hτ)).mul_left
    (cexp (-π * I * (1 / 2) ^ 2 / (I * τ / π)))
  rw [← (Equiv.neg ℤ).hasSum_iff] at h
  convert h using 1
  funext k
  simp only [Function.comp_apply, Equiv.neg_apply]
  rw [jacobiTheta₂_term, ← Complex.exp_add]
  congr 1
  push_cast
  field_simp
  ring

/-- `θ₃(e^{−τ}) = (π/τ)^{1/2}·Σ_k e^{−π²k²/τ}` for `Re τ > 0`. -/
theorem n26_p198_theta3 {τ : ℂ} (hτ : 0 < τ.re) :
    n14_phi (cexp (-τ)) =
      ((π : ℂ) / τ) ^ (1 / 2 : ℂ) * ∑' k : ℤ, cexp (-(π ^ 2 * (k : ℂ) ^ 2) / τ) := by
  rw [n26_p198_phi_eq, jacobiTheta₂_functional_equation, n26_p198_pref hτ,
    (n26_p198_hasSum3 hτ).tsum_eq]
  simp

/-- `θ₄(e^{−τ}) = (π/τ)^{1/2}·Σ_k e^{−π²(k+½)²/τ}` for `Re τ > 0`. -/
theorem n26_p198_theta4 {τ : ℂ} (hτ : 0 < τ.re) :
    n14_phi (-cexp (-τ)) =
      ((π : ℂ) / τ) ^ (1 / 2 : ℂ) * ∑' k : ℤ, cexp (-(π ^ 2 * ((k : ℂ) + 1 / 2) ^ 2) / τ) := by
  rw [n26_p198_phi_neg_eq, jacobiTheta₂_functional_equation, n26_p198_pref hτ,
    (n26_p198_hasSum4 hτ).tsum_eq, mul_assoc]

/-- Two sequences bounded by `c·rⁿ` with `0 ≤ r ≤ ⅓`: their sums have norm `≤ 3c` in all. -/
theorem n26_p198_two_tails {g₁ g₂ : ℕ → ℂ} {c r : ℝ} (hc : 0 ≤ c) (hr0 : 0 ≤ r)
    (hr : r ≤ 1 / 3) (h1 : ∀ n, ‖g₁ n‖ ≤ c * r ^ n) (h2 : ∀ n, ‖g₂ n‖ ≤ c * r ^ n) :
    ‖∑' n, g₁ n + ∑' n, g₂ n‖ ≤ 3 * c := by
  have hs : HasSum (fun n : ℕ ↦ c * r ^ n) (c * (1 - r)⁻¹) :=
    (hasSum_geometric_of_lt_one hr0 (by linarith)).mul_left c
  have b1 := tsum_of_norm_bounded hs h1
  have b2 := tsum_of_norm_bounded hs h2
  have h3 : (1 - r)⁻¹ ≤ 3 / 2 := by
    rw [inv_le_comm₀ (by linarith) (by norm_num)]
    linarith
  calc _ ≤ ‖∑' n, g₁ n‖ + ‖∑' n, g₂ n‖ := norm_add_le _ _
    _ ≤ c * (1 - r)⁻¹ + c * (1 - r)⁻¹ := add_le_add b1 b2
    _ ≤ 3 * c := by nlinarith [mul_le_mul_of_nonneg_left h3 hc]

/-- `|e^{−π²w²/τ}| = e^{−π²w²·Re(1/τ)}` for real `w`. -/
theorem n26_p198_norm (w : ℝ) (τ : ℂ) :
    ‖cexp (-(π ^ 2 * (w : ℂ) ^ 2) / τ)‖ = Real.exp (-(π ^ 2 * w ^ 2 * (1 / τ).re)) := by
  rw [Complex.norm_exp]
  congr 1
  have : -((π : ℂ) ^ 2 * (w : ℂ) ^ 2) / τ = ((-(π ^ 2 * w ^ 2) : ℝ) : ℂ) * (1 / τ) := by
    push_cast; ring
  rw [this, Complex.re_ofReal_mul]
  ring

/-- `e^{−π²w²y} ≤ e^{−π²ya}·(e^{−π²y})ⁿ` for `w² ≥ a + n`, `y ≥ 0`. -/
theorem n26_p198_exp_le {y a w : ℝ} (hy : 0 ≤ y) (n : ℕ) (hw : a + n ≤ w ^ 2) :
    Real.exp (-(π ^ 2 * w ^ 2 * y)) ≤
      Real.exp (-(π ^ 2 * y * a)) * Real.exp (-(π ^ 2 * y)) ^ n := by
  rw [← Real.exp_nat_mul, ← Real.exp_add, Real.exp_le_exp]
  nlinarith [mul_le_mul_of_nonneg_left hw (mul_nonneg (sq_nonneg π) hy)]

/-- `e^{−π²y} ≤ ⅓` for `y ≥ 1`. -/
theorem n26_p198_r_le {y : ℝ} (hy : 1 ≤ y) : Real.exp (-(π ^ 2 * y)) ≤ 1 / 3 := by
  have h1 : (2 : ℝ) ≤ π ^ 2 * y := by nlinarith [Real.pi_gt_three]
  have h2 : (3 : ℝ) ≤ Real.exp 2 := by linarith [Real.add_one_le_exp (2 : ℝ)]
  calc Real.exp (-(π ^ 2 * y)) ≤ Real.exp (-2) := Real.exp_le_exp.2 (by linarith)
    _ = (Real.exp 2)⁻¹ := Real.exp_neg 2
    _ ≤ 1 / 3 := by
      rw [one_div]
      exact inv_anti₀ (by norm_num) h2

/-- **Lemma P198** (v192): for `Re τ > 0`, with the principal root,
`θ₃(e^{−τ}) = (π/τ)^{1/2}·Σ_{k∈ℤ} e^{−π²k²/τ}`, `θ₄(e^{−τ}) = (π/τ)^{1/2}·Σ_{k∈ℤ} e^{−π²(k+½)²/τ}`.
Hence, with `y = Re(1/τ) ≥ 1`: `θ₃(e^{−τ}) = (π/τ)^{1/2}·(1 + ϑ)` with `|ϑ| ≤ 3e^{−π²y}`, and
`|θ₄(e^{−τ})| ≤ 3·|π/τ|^{1/2}·e^{−π²y/4}`. For `τ = t(1 + iσ)`: `y = 1/(t(1 + σ²))`.

Scope: `τ ∈ ℂ`, `Re τ > 0`. `θ₃(q) = Σ_{k∈ℤ} q^{k²}` is `MockTheta.N14.n14_phi q` and
`θ₄(q) = θ₃(−q)` is `n14_phi (-q)`, both at `q = e^{−τ}` (their series converge:
`n26_p198_summable_phi`); `(π/τ)^{1/2}` is the principal power `Complex.cpow`, and
`|π/τ|^{1/2}` is its norm; the sums over `ℤ` are `∑'` of families whose summability is part of
the statement. The last clause for all real `t > 0`, `σ`. Proof by Mathlib's
`jacobiTheta₂_functional_equation` (Poisson summation) at `z = 0`, `z = ½`.

[formalises: v192 Lemma P198] -/
theorem n26_lemmaP198 {τ : ℂ} (hτ : 0 < τ.re) :
    (Summable (fun k : ℤ ↦ cexp (-(π ^ 2 * (k : ℂ) ^ 2) / τ)) ∧
      n14_phi (cexp (-τ)) =
        ((π : ℂ) / τ) ^ (1 / 2 : ℂ) * ∑' k : ℤ, cexp (-(π ^ 2 * (k : ℂ) ^ 2) / τ)) ∧
    (Summable (fun k : ℤ ↦ cexp (-(π ^ 2 * ((k : ℂ) + 1 / 2) ^ 2) / τ)) ∧
      n14_phi (-cexp (-τ)) = ((π : ℂ) / τ) ^ (1 / 2 : ℂ) *
        ∑' k : ℤ, cexp (-(π ^ 2 * ((k : ℂ) + 1 / 2) ^ 2) / τ)) ∧
    (1 ≤ (1 / τ).re →
      (∃ ϑ : ℂ, n14_phi (cexp (-τ)) = ((π : ℂ) / τ) ^ (1 / 2 : ℂ) * (1 + ϑ) ∧
        ‖ϑ‖ ≤ 3 * Real.exp (-(π ^ 2 * (1 / τ).re))) ∧
      ‖n14_phi (-cexp (-τ))‖ ≤
        3 * ‖((π : ℂ) / τ) ^ (1 / 2 : ℂ)‖ * Real.exp (-(π ^ 2 * (1 / τ).re / 4))) ∧
    ∀ t σ : ℝ, 0 < t → τ = t * (1 + I * σ) → (1 / τ).re = 1 / (t * (1 + σ ^ 2)) := by
  have hs3 := (n26_p198_hasSum3 hτ).summable
  have hs4 := (n26_p198_hasSum4 hτ).summable
  refine ⟨⟨hs3, n26_p198_theta3 hτ⟩, ⟨hs4, n26_p198_theta4 hτ⟩, fun hy ↦ ⟨?_, ?_⟩, ?_⟩
  · -- θ₃
    set f : ℤ → ℂ := fun k ↦ cexp (-(π ^ 2 * (k : ℂ) ^ 2) / τ) with hf
    have hn : Summable fun n : ℕ ↦ f n := hs3.comp_injective Nat.cast_injective
    have hm : Summable fun n : ℕ ↦ f (-((n : ℤ) + 1)) :=
      hs3.comp_injective fun a b h ↦ by simpa using h
    have h0 : f 0 = 1 := by simp [hf]
    have hsplit : ∑' k : ℤ, f k =
        1 + (∑' n : ℕ, f ((n : ℤ) + 1) + ∑' n : ℕ, f (-((n : ℤ) + 1))) := by
      rw [tsum_of_nat_of_neg_add_one hn hm, hn.tsum_eq_zero_add]
      simp only [Nat.cast_zero, h0, Nat.cast_add, Nat.cast_one]
      ring
    refine ⟨∑' n : ℕ, f ((n : ℤ) + 1) + ∑' n : ℕ, f (-((n : ℤ) + 1)), ?_, ?_⟩
    · rw [n26_p198_theta3 hτ, hsplit]
    · have hr := n26_p198_r_le hy
      refine n26_p198_two_tails (Real.exp_nonneg _) (Real.exp_nonneg _) hr (fun n ↦ ?_) fun n ↦ ?_
      · have := n26_p198_norm ((n : ℝ) + 1) τ
        simp only [hf]
        push_cast at this ⊢
        rw [this]
        have h := n26_p198_exp_le (y := (1 / τ).re) (a := 1) (w := (n : ℝ) + 1) (by linarith) n
          (by nlinarith [Nat.cast_nonneg (α := ℝ) n])
        simpa [mul_one] using h
      · have := n26_p198_norm (-((n : ℝ) + 1)) τ
        simp only [hf]
        push_cast at this ⊢
        rw [this]
        have h := n26_p198_exp_le (y := (1 / τ).re) (a := 1) (w := -((n : ℝ) + 1))
          (by linarith) n (by nlinarith [Nat.cast_nonneg (α := ℝ) n])
        simpa [mul_one] using h
  · -- θ₄
    set f : ℤ → ℂ := fun k ↦ cexp (-(π ^ 2 * ((k : ℂ) + 1 / 2) ^ 2) / τ) with hf
    have hn : Summable fun n : ℕ ↦ f n := hs4.comp_injective Nat.cast_injective
    have hm : Summable fun n : ℕ ↦ f (-((n : ℤ) + 1)) :=
      hs4.comp_injective fun a b h ↦ by simpa using h
    rw [n26_p198_theta4 hτ, norm_mul, tsum_of_nat_of_neg_add_one hn hm, mul_comm 3, mul_assoc]
    refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
    have hr := n26_p198_r_le hy
    have hc : Real.exp (-(π ^ 2 * (1 / τ).re / 4)) =
        Real.exp (-(π ^ 2 * (1 / τ).re * (1 / 4))) := by
      congr 1; ring
    rw [hc]
    refine n26_p198_two_tails (Real.exp_nonneg _) (Real.exp_nonneg _) hr (fun n ↦ ?_) fun n ↦ ?_
    · have := n26_p198_norm ((n : ℝ) + 1 / 2) τ
      simp only [hf]
      push_cast at this ⊢
      rw [this]
      exact n26_p198_exp_le (by linarith) n (by nlinarith [Nat.cast_nonneg (α := ℝ) n])
    · have := n26_p198_norm (-((n : ℝ) + 1) + 1 / 2) τ
      simp only [hf]
      push_cast at this ⊢
      rw [this]
      exact n26_p198_exp_le (by linarith) n (by nlinarith [Nat.cast_nonneg (α := ℝ) n])
  · intro t σ ht h
    have h1 : (1 : ℂ) + I * σ ≠ 0 := fun h0 ↦ by
      have := congrArg Complex.re h0
      simp at this
    have ht' : (t : ℂ) ≠ 0 := ofReal_ne_zero.2 ht.ne'
    have h2 : (1 : ℂ) / τ = ((1 / (t * (1 + σ ^ 2)) : ℝ) : ℂ) * (1 - I * σ) := by
      have h3 : (1 : ℂ) + (σ : ℂ) ^ 2 ≠ 0 := by
        have : (1 : ℂ) + (σ : ℂ) ^ 2 = ((1 + σ ^ 2 : ℝ) : ℂ) := by push_cast; ring
        rw [this]
        exact ofReal_ne_zero.2 (by positivity)
      rw [h]
      push_cast
      field_simp
      linear_combination ((σ : ℂ) ^ 2) * I_sq
    rw [h2, Complex.re_ofReal_mul]
    simp

end MockTheta.N26
