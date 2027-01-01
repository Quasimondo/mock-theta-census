module

public import MockTheta.Z2Gauss
public import MockTheta.G3Fermat
import Mathlib.Tactic

/-!
# v253 Corollary 114: the `m`-th power of the Gauss sum `g`

Given Baxter's summation formula (2.1) for `s(a; z)^m` (cited) and Lemma P326 (a) of v242
(formalised, `G3.lemmaP326_a`), Theorem 281 gives
`g^m = (−1)^{m(m+3)/2} q₀^{2(m−1)m(m+1)/3} (m^m/D_m) u^{m(m+1)/2}` (2.2); and given (2.1),
P326 (a) and (2.2) are equivalent.
-/

@[expose] public section

open Finset
open scoped QTheory

noncomputable section

namespace MockTheta.Z2

variable {m : ℕ} {q : ℂ}

/-- `Π_{1 ≤ j < m} f_j^j = Π_{j < m} f_j^j`. -/
lemma zf_prod_Ico_pow (f : ℕ → ℂ) (m : ℕ) :
    ∏ j ∈ Ico 1 m, f j ^ j = ∏ j ∈ range m, f j ^ j := by
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · simp
  · rw [range_eq_Ico, prod_eq_prod_Ico_succ_bot hm, pow_zero, one_mul]

lemma zf_three_mul_sum (m : ℕ) : 3 * ∑ j ∈ range m, j * (j + 1) = (m - 1) * m * (m + 1) := by
  induction m with
  | zero => simp
  | succ n ih =>
    rw [sum_range_succ, mul_add, ih]
    rcases n with _ | n
    · simp
    · simp only [Nat.add_sub_cancel]; ring

lemma zf_two_mul_sum (m : ℕ) : 2 * ∑ j ∈ range m, j = m * (m - 1) := by
  induction m with
  | zero => simp
  | succ n ih =>
    rw [sum_range_succ, mul_add, ih]
    rcases n with _ | n
    · simp
    · simp only [Nat.add_sub_cancel]; ring

/-- **(I1)**: `Π_{j<m} (1 − q^jγ)^j (1 − q^j q/γ)^j = (−1)^M q^N γ^{−M} (1 − γ^m)^{m−1}`,
`M = Σ_{j<m} j`, `N = Σ_{j<m} j(j+1)`. -/
lemma zf_I1 (hm : 0 < m) (hq : IsPrimitiveRoot q m) {γ : ℂ} (hγ : γ ≠ 0) :
    ∏ j ∈ range m, (1 - q ^ j * γ) ^ j * (1 - q ^ j * (q / γ)) ^ j =
      (-1) ^ (∑ j ∈ range m, j) * q ^ (∑ j ∈ range m, j * (j + 1)) *
        (γ ^ (∑ j ∈ range m, j))⁻¹ * (1 - γ ^ m) ^ (m - 1) := by
  have e : ∀ j ∈ range m, (1 - q ^ j * (q / γ)) =
      (-(q ^ (j + 1) / γ)) * (1 - γ * q ^ (m - 1 - j)) := fun j hj ↦ by
    have hj := mem_range.1 hj
    have : q ^ (j + 1) * q ^ (m - 1 - j) = 1 := by
      rw [← pow_add, show j + 1 + (m - 1 - j) = m by omega, hq.pow_eq_one]
    field_simp
    linear_combination (-γ) * this
  have h2 : ∏ j ∈ range m, (1 - q ^ j * (q / γ)) ^ j = (∏ j ∈ range m, (-(q ^ (j + 1) / γ)) ^ j) *
      ∏ j ∈ range m, (1 - γ * q ^ (m - 1 - j)) ^ j := by
    rw [← prod_mul_distrib]; exact prod_congr rfl fun j hj ↦ by rw [e j hj, mul_pow]
  rw [prod_mul_distrib, h2]
  have hrefl : ∏ j ∈ range m, (1 - γ * q ^ (m - 1 - j)) ^ j =
      ∏ i ∈ range m, (1 - γ * q ^ i) ^ (m - 1 - i) := by
    rw [← prod_range_reflect]
    refine prod_congr rfl fun i hi ↦ ?_
    have := mem_range.1 hi
    rw [show m - 1 - (m - 1 - i) = i by omega]
  have hcomb : (∏ j ∈ range m, (1 - q ^ j * γ) ^ j) *
      ∏ i ∈ range m, (1 - γ * q ^ i) ^ (m - 1 - i) = (1 - γ ^ m) ^ (m - 1) := by
    rw [← prod_mul_distrib, ← G3.g3_poch_root hm hq, qPochhammer, ← prod_pow]
    refine prod_congr rfl fun i hi ↦ ?_
    have := mem_range.1 hi
    rw [mul_comm (q ^ i) γ, ← pow_add, show i + (m - 1 - i) = m - 1 by omega]
  have hpre : ∏ j ∈ range m, (-(q ^ (j + 1) / γ)) ^ j = (-1) ^ (∑ j ∈ range m, j) *
      q ^ (∑ j ∈ range m, j * (j + 1)) * (γ ^ (∑ j ∈ range m, j))⁻¹ := by
    rw [← prod_pow_eq_pow_sum, ← prod_pow_eq_pow_sum, ← prod_pow_eq_pow_sum, ← prod_inv_distrib,
      ← prod_mul_distrib, ← prod_mul_distrib]
    refine prod_congr rfl fun j _ ↦ ?_
    rw [neg_pow, div_pow, ← pow_mul, mul_comm (j + 1) j]; ring
  rw [hrefl, hpre, ← hcomb]
  ring

/-- **(I2)**: `Π_{j<m} (1 − q^jx₁)^j (1 − q^j qx₂)^j · (1 − x₂^m) = P_m(x₁, x₂)`. -/
lemma zf_I2 (hm : 0 < m) (hq : IsPrimitiveRoot q m) (x₁ x₂ : ℂ) :
    (∏ j ∈ range m, (1 - q ^ j * x₁) ^ j * (1 - q ^ j * (q * x₂)) ^ j) * (1 - x₂ ^ m) =
      G3.g3_P2 m q x₁ x₂ := by
  have h : ∏ i ∈ range m, (1 - x₂ * q ^ (i + 1)) = 1 - x₂ ^ m := by
    have := G3.g3_poch_root hm hq (x₂ * q)
    rw [qPochhammer, mul_pow, hq.pow_eq_one, mul_one] at this
    rw [← this]
    exact prod_congr rfl fun i _ ↦ by ring
  rw [G3.g3_P2, ← h, ← prod_mul_distrib]
  refine prod_congr rfl fun i _ ↦ ?_
  rw [pow_succ]; ring

/-- The exponents, with `M = Σ_{j<m} j`, `N = Σ_{j<m} j(j+1)`. -/
lemma zf_exps (hm : 0 < m) :
    m * (m - 1) / 2 = ∑ j ∈ range m, j ∧
    (m - 1) * m * (m + 1) / 3 = ∑ j ∈ range m, j * (j + 1) ∧
    m * (m - 1) = 2 * ∑ j ∈ range m, j ∧
    m * (m + 1) / 2 = ∑ j ∈ range m, j + m ∧
    m * (m + 3) / 2 = ∑ j ∈ range m, j + 2 * m ∧
    m * (m + 1) * (2 * m + 1) / 6 = ∑ j ∈ range m, j * (j + 1) + (∑ j ∈ range m, j + m) ∧
    (m : ℤ) * (m - 3) / 2 = (∑ j ∈ range m, j : ℕ) - m := by
  have h2 := zf_two_mul_sum m
  have h3 := zf_three_mul_sum m
  set M := ∑ j ∈ range m, j
  set N := ∑ j ∈ range m, j * (j + 1)
  obtain ⟨n, rfl⟩ : ∃ n, m = n + 1 := ⟨m - 1, by omega⟩
  simp only [Nat.add_sub_cancel] at h2 h3 ⊢
  have e6 : (n + 1) * (n + 1 + 1) * (2 * (n + 1) + 1) = 6 * (N + (M + (n + 1))) := by
    zify at h2 h3 ⊢; linear_combination -2 * h3 - 3 * h2
  refine ⟨by omega, by omega, by omega, ?_, ?_, ?_, ?_⟩
  · have : (n + 1) * (n + 1 + 1) = 2 * (M + (n + 1)) := by
      zify at h2 ⊢; linear_combination -h2
    omega
  · have : (n + 1) * (n + 1 + 3) = 2 * (M + 2 * (n + 1)) := by
      zify at h2 ⊢; linear_combination -h2
    omega
  · rw [e6, Nat.mul_div_cancel_left _ (by norm_num)]
  · have : ((n + 1 : ℕ) : ℤ) * ((n + 1 : ℕ) - 3) = 2 * ((M : ℤ) - (n + 1 : ℕ)) := by
      zify at h2; push_cast; linear_combination -h2
    rw [this, Int.mul_ediv_cancel_left _ two_ne_zero]

lemma zf_one_sub_ne {c y : ℂ} (hc : c ^ m = 1) (hy : y ^ m ≠ 1) : 1 - c * y ≠ 0 := fun e ↦ by
  have h1 : c * y = 1 := (sub_eq_zero.1 e).symm
  have := congrArg (· ^ m) h1
  simp only [mul_pow, hc, one_mul, one_pow] at this
  exact hy this

lemma zf_prod_ratio (a b c d : ℕ → ℂ) :
    (∏ j ∈ range m, (a j / b j) ^ j) * ∏ j ∈ range m, (c j / d j) ^ j =
      (∏ j ∈ range m, a j ^ j * c j ^ j) / ∏ j ∈ range m, b j ^ j * d j ^ j := by
  rw [← prod_mul_distrib, ← prod_div_distrib]
  exact prod_congr rfl fun j _ ↦ by rw [div_pow, div_pow, div_mul_div_comm]

/-- **Corollary 114** (v253): on the Fermat curve, with `γ^m = 1/(1 − x₁^m)`, `u`, `g` as in
Theorem 281 and `D_m = Π_{j=1}^{m−1} (1 − q₀^j)^j`:
(2.2) `g^m = (−1)^{m(m+3)/2} q₀^{2(m−1)m(m+1)/3} (m^m/D_m) u^{m(m+1)/2}`; and, given (2.1),
Lemma P326 (a) is equivalent to (2.2).

Scope: (2.1), Baxter's summation formula in the limit `β → 0`
`s(a; z)^m = (−1)^{(m−1)(m+2)/2} q₀^{−(m−1)m(m+1)/3} D_m z^{−m(m−1)/2}
Π_{j=1}^{m−1} ((1 − q₀^j z)/(1 − q₀^j a))^j` for `z^m(1 − a^m) = 1`, `a ≠ 0`, is a cited
hypothesis `H21` (sources: Au-Yang–Perk (32) at `β → 0`; McPhail-Snyder, Theorem 1.2;
Kashaev–Mangazeev–Stroganov (C.7) at `x → 0`); it is used only at `(x₁, γ)` and
`(q₀x₂, q₀/γ)`. Lemma P326 (a) is `G3.lemmaP326_a` (formalised). The exponent
`2(m−1)m(m+1)/3` is written `2·((m−1)m(m+1)/3)` (exact division). Nothing else omitted.

[formalises: v253 Corollary 114] -/
theorem corollary114 (hm : 0 < m) (hq : IsPrimitiveRoot q m) {x₁ x₂ γ : ℂ} (h₁ : x₁ ≠ 0)
    (h₂ : x₂ ≠ 0) (hC : (1 - x₁ ^ m) * (1 - x₂ ^ m) = 1) (hγ : γ ^ m = 1 / (1 - x₁ ^ m))
    (H21 : ∀ a z : ℂ, a ≠ 0 → z ^ m * (1 - a ^ m) = 1 →
      zf_s m q a z ^ m = (-1) ^ ((m - 1) * (m + 2) / 2) * (q ^ ((m - 1) * m * (m + 1) / 3))⁻¹ *
        (∏ j ∈ Ico 1 m, (1 - q ^ j) ^ j) * (z ^ (m * (m - 1) / 2))⁻¹ *
          ∏ j ∈ Ico 1 m, ((1 - q ^ j * z) / (1 - q ^ j * a)) ^ j) :
    let u := -(q * x₂) / (x₁ * γ)
    let g := ∑ k ∈ range m, u ^ k * q ^ (-((k : ℤ) * (k - 1) / 2))
    let D := ∏ j ∈ Ico 1 m, (1 - q ^ j) ^ j
    g ^ m = (-1) ^ (m * (m + 3) / 2) * q ^ (2 * ((m - 1) * m * (m + 1) / 3)) *
      ((m : ℂ) ^ m / D) * u ^ (m * (m + 1) / 2) ∧
    (G3.g3_T2 m q x₁ x₂ ^ m * G3.g3_P2 m q x₁ x₂ =
      (-1) ^ (m * (m + 1) / 2) * q ^ (m * (m + 1) * (2 * m + 1) / 6) * D *
        x₁ ^ ((m : ℤ) * (m - 3) / 2) * x₂ ^ (m * (m + 1) / 2) ↔
      g ^ m = (-1) ^ (m * (m + 3) / 2) * q ^ (2 * ((m - 1) * m * (m + 1) / 3)) *
        ((m : ℂ) ^ m / D) * u ^ (m * (m + 1) / 2)) := by
  intro u g D
  obtain ⟨eM, eN, e2M, eK, eJ, eF, e1⟩ := zf_exps hm
  set M := ∑ j ∈ range m, j
  set N := ∑ j ∈ range m, j * (j + 1)
  have hq0 : q ≠ 0 := hq.ne_zero hm.ne'
  have hx1 : 1 - x₁ ^ m ≠ 0 := fun e ↦ by rw [e, zero_mul] at hC; exact zero_ne_one hC
  have hγ' : γ ^ m * (1 - x₁ ^ m) = 1 := by rw [hγ, one_div, inv_mul_cancel₀ hx1]
  have hγ0 : γ ≠ 0 := by rintro rfl; rw [zero_pow hm.ne', zero_mul] at hγ'; exact zero_ne_one hγ'
  have hm0 : (m : ℂ) ≠ 0 := by exact_mod_cast hm.ne'
  have hx2 : 1 - x₂ ^ m = γ ^ m := by
    rw [hγ, eq_div_iff hx1]; linear_combination hC
  have hγm : 1 - γ ^ m = -(x₁ ^ m * γ ^ m) := by linear_combination -hγ'
  have c2 : (q / γ) ^ m * (1 - (q * x₂) ^ m) = 1 := by
    rw [div_pow, mul_pow, hq.pow_eq_one, one_mul, hx2, div_mul_cancel₀ _ (pow_ne_zero _ hγ0)]
  have hD : D = ∏ j ∈ range m, (1 - q ^ j) ^ j := zf_prod_Ico_pow _ m
  have hC0 := G3.g3_Cm_norm hm hq
  have hD0 : D ≠ 0 := by
    intro h0
    rw [G3.g3_Cm_eq] at hC0
    change ‖_ * _ * D‖ = _ at hC0
    rw [h0] at hC0
    simp only [mul_zero, norm_zero] at hC0
    exact (Real.rpow_pos_of_pos (Nat.cast_pos.2 hm) _).ne' hC0.symm
  -- the two applications of (2.1)
  have hS1 := H21 x₁ γ h₁ hγ'
  have hS2 := H21 (q * x₂) (q / γ) (mul_ne_zero hq0 h₂) c2
  rw [eM, eN] at hS1 hS2
  simp only [zf_prod_Ico_pow] at hS1 hS2
  set E := (-1 : ℂ) ^ ((m - 1) * (m + 2) / 2) * (q ^ N)⁻¹
  have hE2 : E ^ 2 = ((q ^ N) ^ 2)⁻¹ := by
    simp only [E]
    rw [mul_pow, ← pow_mul, mul_comm _ 2, pow_mul, neg_one_sq, one_pow, one_mul, inv_pow]
  set Den := ∏ j ∈ range m, (1 - q ^ j * x₁) ^ j * (1 - q ^ j * (q * x₂)) ^ j
  have hDen : Den ≠ 0 := by
    have hn1 : x₁ ^ m ≠ 1 := fun e ↦ hx1 (by rw [e, sub_self])
    have hn2 : (q * x₂) ^ m ≠ 1 := by
      rw [mul_pow, hq.pow_eq_one, one_mul]
      intro e
      rw [e, sub_self] at hx2
      exact pow_ne_zero m hγ0 hx2.symm
    have hqj : ∀ j, (q ^ j) ^ m = 1 := fun j ↦ by
      rw [← pow_mul, mul_comm, pow_mul, hq.pow_eq_one, one_pow]
    exact prod_ne_zero_iff.2 fun j _ ↦ mul_ne_zero (pow_ne_zero _ (zf_one_sub_ne (hqj j) hn1))
      (pow_ne_zero _ (zf_one_sub_ne (hqj j) hn2))
  have hSS : zf_s m q x₁ γ ^ m * zf_s m q (q * x₂) (q / γ) ^ m * Den =
      E ^ 2 * D ^ 2 * (γ ^ M)⁻¹ * ((q / γ) ^ M)⁻¹ *
        ∏ j ∈ range m, (1 - q ^ j * γ) ^ j * (1 - q ^ j * (q / γ)) ^ j := by
    rw [hS1, hS2, ← hD]
    have := zf_prod_ratio (m := m) (fun j ↦ 1 - q ^ j * γ) (fun j ↦ 1 - q ^ j * x₁)
      (fun j ↦ 1 - q ^ j * (q / γ)) (fun j ↦ 1 - q ^ j * (q * x₂))
    calc _ = E ^ 2 * D ^ 2 * (γ ^ M)⁻¹ * ((q / γ) ^ M)⁻¹ *
          (((∏ j ∈ range m, ((1 - q ^ j * γ) / (1 - q ^ j * x₁)) ^ j) *
            ∏ j ∈ range m, ((1 - q ^ j * (q / γ)) / (1 - q ^ j * (q * x₂))) ^ j) * Den) := by
          simp only [E]; ring
      _ = _ := by rw [this, div_mul_cancel₀ _ hDen]
  -- the key identity
  have hqM : q ^ M = (-1) ^ (m - 1) := by rw [← eM]; exact zf_q_tri hm hq
  have hT := (theorem281 hm hq h₁ h₂ hC hγ).1
  have key : G3.g3_T2 m q x₁ x₂ ^ m * G3.g3_P2 m q x₁ x₂ =
      (g / m) ^ m * (D ^ 2 * (q ^ N)⁻¹ * (-1) ^ M * (x₁ ^ M) ^ 2 * γ ^ M * γ ^ m) := by
    rw [← zf_I2 hm hq, hT]
    have e : (g / ↑m * zf_s m q x₁ γ * zf_s m q (q * x₂) (q / γ)) ^ m * (Den * (1 - x₂ ^ m)) =
        (g / m) ^ m * ((zf_s m q x₁ γ ^ m * zf_s m q (q * x₂) (q / γ) ^ m * Den) *
          (1 - x₂ ^ m)) := by ring
    rw [e, hSS, zf_I1 hm hq hγ0, hγm, hx2, hE2]
    congr 1
    have hpow : (-(x₁ ^ m * γ ^ m)) ^ (m - 1) =
        (-1) ^ (m - 1) * (x₁ ^ M) ^ 2 * (γ ^ M) ^ 2 := by
      rw [neg_pow, mul_pow, ← pow_mul, ← pow_mul, show m * (m - 1) = M * 2 by omega, pow_mul,
        pow_mul]; ring
    rw [hpow, div_pow, ← hqM]
    field_simp
    ring
  -- (2.2) ⟺ P326 (a)
  set B := D ^ 2 * (q ^ N)⁻¹ * (-1) ^ M * (x₁ ^ M) ^ 2 * γ ^ M * γ ^ m
  have hB : B ≠ 0 := by
    simp only [B]
    have : ((-1 : ℂ) ^ M) ≠ 0 := pow_ne_zero _ (by norm_num)
    have := pow_ne_zero N hq0
    have := pow_ne_zero M h₁
    have := pow_ne_zero M hγ0
    have := pow_ne_zero m hγ0
    positivity
  have hsq : ((-1 : ℂ) ^ M) ^ 2 = 1 := by rw [← pow_mul, mul_comm, pow_mul]; simp
  have hid : ((-1) ^ (m * (m + 3) / 2) * q ^ (2 * ((m - 1) * m * (m + 1) / 3)) *
      ((m : ℂ) ^ m / D) * u ^ (m * (m + 1) / 2)) / (m : ℂ) ^ m * B =
      (-1) ^ (m * (m + 1) / 2) * q ^ (m * (m + 1) * (2 * m + 1) / 6) * D *
        x₁ ^ ((m : ℤ) * (m - 3) / 2) * x₂ ^ (m * (m + 1) / 2) := by
    rw [eK, eJ, eF, e1, eN, zpow_sub₀ h₁, zpow_natCast, zpow_natCast]
    simp only [B, u, div_pow, neg_pow (q * x₂), mul_pow, pow_add]
    rw [show (-1 : ℂ) ^ (2 * m) = 1 by rw [pow_mul]; simp,
      show q ^ (2 * N) = (q ^ N) ^ 2 by rw [← pow_mul, mul_comm]]
    field_simp
    linear_combination hsq
  have hiff : G3.g3_T2 m q x₁ x₂ ^ m * G3.g3_P2 m q x₁ x₂ =
      (-1) ^ (m * (m + 1) / 2) * q ^ (m * (m + 1) * (2 * m + 1) / 6) * D *
        x₁ ^ ((m : ℤ) * (m - 3) / 2) * x₂ ^ (m * (m + 1) / 2) ↔
      g ^ m = (-1) ^ (m * (m + 3) / 2) * q ^ (2 * ((m - 1) * m * (m + 1) / 3)) *
        ((m : ℂ) ^ m / D) * u ^ (m * (m + 1) / 2) := by
    rw [key, ← hid, mul_left_inj' hB, div_pow, div_left_inj₀ (pow_ne_zero _ hm0)]
  exact ⟨hiff.1 (G3.lemmaP326_a hm hq h₁ h₂ hC).1, hiff⟩

end MockTheta.Z2

end
