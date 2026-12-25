module

public import MockTheta.Z2SchurRoot
public import MockTheta.G3Unify
public import MockTheta.Z2Gauss
public import MockTheta.Z2Rogers
public import Mathlib.Analysis.Complex.Basic
import Mathlib.Tactic

/-!
# v234 Lemma P308 and Theorem 245 (b), (c), (e): the cyclic system

`m` odd, `ζ` a primitive `m`-th root of unity, `z ≠ 0`, `x = 1/z`, `w² + w = z^{−m}`, `y^m = w`.
`c₀ = 1`, `c_{r+1} = c_r z y ζ^{r+1} (1 + ζ^{r+1} y)`, `W_j = Σ_{r<m} c_r ζ^{jr}`,
`V_j = (zy)^j ζ^{j(j+1)/2} W_j`. The amplitude is `A = W₀`.
-/

@[expose] public section

open Finset

noncomputable section

namespace MockTheta.Z2

/-! ### Solutions of `P_k = P_{k−1} + x q^{k−1} P_{k−2}` -/

lemma zf_P_lin (q x a b : ℂ) : ∀ n, zf_P q x a b n = b * zf_P q x 0 1 n + a * zf_P q x 1 0 n
  | 0 => by simp [zf_P]
  | 1 => by simp [zf_P]
  | n + 2 => by
    simp only [zf_P]
    rw [zf_P_lin q x a b (n + 1), zf_P_lin q x a b n]; ring

/-- (★): a sequence `P : ℤ → ℂ` with `P_j = P_{j+1} + x ξ^{−(j+1)} P_{j+2}` and `P_{j+m} = ν P_j`
satisfies `P₀ = ν (S_m P₀ + T_m P₁)` and `P₁ = ν (S_{m−1} P₀ + T_{m−1} P₁)` (at `q = ξ`). -/
lemma zf_star {m : ℕ} (hm : 1 ≤ m) {ξ x ν : ℂ} (hξ : ξ ^ m = 1) (P : ℤ → ℂ)
    (hrec : ∀ j : ℤ, P j = P (j + 1) + x * ξ ^ (-(j + 1)) * P (j + 2))
    (hper : ∀ j : ℤ, P (j + m) = ν * P j) :
    P 0 = ν * (zf_S ξ x m * P 0 + zf_T ξ x m * P 1) ∧
      P 1 = ν * (zf_S ξ x (m - 1) * P 0 + zf_T ξ x (m - 1) * P 1) := by
  have hξ0 : ξ ≠ 0 := by rintro rfl; rw [zero_pow (by omega)] at hξ; exact zero_ne_one hξ
  set F := zf_P ξ x (P (m + 1)) (P m)
  have key : ∀ n : ℕ, P (m + 1 - n) = F n ∧ P (m + 1 - (n + 1 : ℕ)) = F (n + 1) := by
    intro n
    induction n with
    | zero => exact ⟨by simp [F, zf_P], by simp [F, zf_P]⟩
    | succ n ih =>
      refine ⟨ih.2, ?_⟩
      have e := hrec (m - 1 - n)
      have h1 : (m : ℤ) - 1 - n + 1 = m + 1 - (n + 1 : ℕ) := by push_cast; ring
      have h2 : (m : ℤ) - 1 - n + 2 = m + 1 - n := by ring
      have h3 : ξ ^ (-((m : ℤ) - 1 - n + 1)) = ξ ^ n := by
        rw [show -((m : ℤ) - 1 - n + 1) = n + (m : ℤ) * (-1) by ring, zpow_add₀ hξ0, zpow_mul,
          zpow_natCast, zpow_natCast, hξ, one_zpow, mul_one]
      rw [h3, h1, h2, ih.1, ih.2] at e
      rw [show (m : ℤ) + 1 - ((n + 1 + 1 : ℕ) : ℤ) = m - 1 - n by push_cast; ring, e]
      simp only [F, zf_P]
  obtain ⟨d, rfl⟩ : ∃ d, m = d + 1 := ⟨m - 1, by omega⟩
  have k0 := (key (d + 2)).1
  have k1 := (key (d + 1)).1
  rw [show ((d + 1 : ℕ) : ℤ) + 1 - ((d + 2 : ℕ) : ℤ) = 0 by push_cast; ring] at k0
  rw [show ((d + 1 : ℕ) : ℤ) + 1 - ((d + 1 : ℕ) : ℤ) = 1 by push_cast; ring] at k1
  have A : P 0 = P ((d + 1 : ℕ) : ℤ) * zf_P ξ x 0 1 (d + 2) +
      P (((d + 1 : ℕ) : ℤ) + 1) * zf_P ξ x 1 0 (d + 2) := by
    rw [k0]; simp only [F]; rw [zf_P_lin]
  have B : P 1 = P ((d + 1 : ℕ) : ℤ) * zf_P ξ x 0 1 (d + 1) +
      P (((d + 1 : ℕ) : ℤ) + 1) * zf_P ξ x 1 0 (d + 1) := by
    rw [k1]; simp only [F]; rw [zf_P_lin]
  have hm0 := hper 0
  have hm1 := hper 1
  rw [zero_add] at hm0
  rw [add_comm] at hm1
  rw [hm0, hm1] at A B
  simp only [Nat.add_sub_cancel, zf_S, zf_T]
  exact ⟨by linear_combination A, by linear_combination B⟩

/-- Two eigenvectors of a non-scalar `2 × 2` matrix with trace `1` for the eigenvalue `λ`,
`2λ ≠ 1`, are proportional. -/
lemma zf_prop {S T S' T' l P₀ P₁ Q₀ Q₁ : ℂ} (htr : S + T' = 1) (hl : 2 * l ≠ 1)
    (hP1 : (S - l) * P₀ + T * P₁ = 0) (hP2 : S' * P₀ + (T' - l) * P₁ = 0)
    (hQ1 : (S - l) * Q₀ + T * Q₁ = 0) (hQ2 : S' * Q₀ + (T' - l) * Q₁ = 0) :
    P₀ * Q₁ = P₁ * Q₀ := by
  by_contra hne
  have hd : P₀ * Q₁ - P₁ * Q₀ ≠ 0 := sub_ne_zero.2 hne
  have a1 : (S - l) * (P₀ * Q₁ - P₁ * Q₀) = 0 := by linear_combination Q₁ * hP1 - P₁ * hQ1
  have a2 : (T' - l) * (P₀ * Q₁ - P₁ * Q₀) = 0 := by linear_combination P₀ * hQ2 - Q₀ * hP2
  have e1 := (mul_eq_zero.1 a1).resolve_right hd
  have e2 := (mul_eq_zero.1 a2).resolve_right hd
  exact hl (by linear_combination -e1 - e2 + htr)

/-! ### The cyclic system -/

/-- `c_r`: `c₀ = 1`, `c_{r+1} = c_r z y ζ^{r+1} (1 + ζ^{r+1} y)`. -/
def zf_cc (ζ z y : ℂ) : ℕ → ℂ
  | 0 => 1
  | r + 1 => zf_cc ζ z y r * (z * y * ζ ^ (r + 1) * (1 + ζ ^ (r + 1) * y))

/-- `W_j = Σ_{r<m} c_r ζ^{jr}`, `j ∈ ℤ`. -/
def zf_Wc (m : ℕ) (ζ z y : ℂ) (j : ℤ) : ℂ := ∑ r ∈ range m, zf_cc ζ z y r * ζ ^ (j * r)

/-- `V_j = (zy)^j ζ^{j(j+1)/2} W_j`, `j ∈ ℤ`. -/
def zf_Vc (m : ℕ) (ζ z y : ℂ) (j : ℤ) : ℂ :=
  (z * y) ^ j * ζ ^ (j * (j + 1) / 2) * zf_Wc m ζ z y j

lemma zf_T_add (j k : ℤ) :
    (j + k) * (j + k + 1) / 2 = j * (j + 1) / 2 + k * (k + 1) / 2 + j * k := by
  obtain ⟨A, hA⟩ := Int.even_mul_succ_self j
  obtain ⟨B, hB⟩ := Int.even_mul_succ_self k
  have e : (j + k) * (j + k + 1) = 2 * (A + B + j * k) := by linear_combination hA + hB
  rw [e, hA, hB, Int.mul_ediv_cancel_left _ two_ne_zero, ← two_mul, ← two_mul,
    Int.mul_ediv_cancel_left _ two_ne_zero, Int.mul_ediv_cancel_left _ two_ne_zero]

/-- A product over a period of an `m`-periodic sequence does not depend on the start. -/
lemma zf_prod_shift {m : ℕ} (g : ℕ → ℂ) (hg : ∀ k, g (k + m) = g k) (s : ℕ) :
    ∏ k ∈ range m, g (s + k) = ∏ k ∈ range m, g k := by
  induction s with
  | zero => simp
  | succ s ih =>
    rw [← ih]
    have h1 := prod_range_succ (fun k ↦ g (s + k)) m
    have h2 := prod_range_succ' (fun k ↦ g (s + k)) m
    simp only [add_zero, hg] at h1 h2
    rw [h1] at h2
    have e : ∀ k, g (s + (k + 1)) = g (s + 1 + k) := fun k ↦ by rw [add_assoc, add_comm 1 k]
    simp only [e] at h2
    by_cases hs : g s = 0
    · rcases Nat.eq_zero_or_pos m with hm | hm
      · subst hm; simp
      have hz1 : ∏ k ∈ range m, g (s + 1 + k) = 0 :=
        prod_eq_zero (mem_range.2 (by omega : m - 1 < m))
          (by rw [show s + 1 + (m - 1) = s + m by omega, hg, hs])
      have hz2 : ∏ k ∈ range m, g (s + k) = 0 :=
        prod_eq_zero (mem_range.2 hm) (by rw [add_zero, hs])
      rw [hz1, hz2]
    · exact (mul_right_cancel₀ hs (by rw [mul_comm] at h2; linear_combination h2)).symm

section System

variable {m : ℕ} {ζ z y w : ℂ}

lemma zf_cc_add (r n : ℕ) : zf_cc ζ z y (r + n) =
    zf_cc ζ z y r * ∏ k ∈ range n, (z * y * ζ ^ (r + 1 + k) * (1 + ζ ^ (r + 1 + k) * y)) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [← add_assoc, zf_cc, ih, prod_range_succ, show r + n + 1 = r + 1 + n by ring]; ring

/-- **Lemma P308 (a)**: `c_{r+m} = c_r`. -/
lemma zf_cc_period (hζ : IsPrimitiveRoot ζ m) (hodd : Odd m) (hw : w ^ 2 + w = (z ^ m)⁻¹)
    (hz : z ≠ 0) (hy : y ^ m = w) (r : ℕ) : zf_cc ζ z y (r + m) = zf_cc ζ z y r := by
  have hm : 0 < m := hodd.pos
  rw [zf_cc_add, prod_mul_distrib, prod_mul_distrib, prod_const, card_range,
    prod_pow_eq_pow_sum]
  have h1 : ∏ k ∈ range m, (1 + ζ ^ (r + 1 + k) * y) = 1 + w := by
    rw [zf_prod_shift (fun k ↦ 1 + ζ ^ k * y) (fun k ↦ by rw [pow_add, hζ.pow_eq_one, mul_one])]
    have := G3.g3_poch_root hm hζ (-y)
    rw [hodd.neg_pow, hy, qPochhammer] at this
    rw [show (1 : ℂ) + w = 1 - -w by ring, ← this]
    exact prod_congr rfl fun k _ ↦ by ring
  have h2 : ζ ^ (∑ k ∈ range m, (r + 1 + k)) = 1 := by
    obtain ⟨d, hd⟩ := hodd
    have hs := sum_range_id_mul_two m
    rw [sum_add_distrib, sum_const, card_range, smul_eq_mul, pow_add]
    have : ∑ k ∈ range m, k = m * d := by
      rw [hd] at hs ⊢; simp only [Nat.add_sub_cancel] at hs; nlinarith
    rw [this, pow_mul, pow_mul, hζ.pow_eq_one, one_pow, one_pow, one_mul]
  rw [h1, h2, mul_pow, hy]
  have : z ^ m * (w ^ 2 + w) = 1 := by rw [hw, mul_inv_cancel₀ (pow_ne_zero _ hz)]
  linear_combination zf_cc ζ z y r * this

lemma zf_zeta_ne (hζ : IsPrimitiveRoot ζ m) (hm : 0 < m) : ζ ≠ 0 := hζ.ne_zero hm.ne'

/-- **Lemma P308 (b)**: `W_j = z y ζ^{j+1} W_{j+1} + z y² ζ^{j+2} W_{j+2}`, and `W ≠ 0`. -/
lemma zf_W_rec (hζ : IsPrimitiveRoot ζ m) (hodd : Odd m) (hw : w ^ 2 + w = (z ^ m)⁻¹)
    (hz : z ≠ 0) (hy : y ^ m = w) (j : ℤ) :
    zf_Wc m ζ z y j = z * y * ζ ^ (j + 1) * zf_Wc m ζ z y (j + 1) +
      z * y ^ 2 * ζ ^ (j + 2) * zf_Wc m ζ z y (j + 2) := by
  have hm := hodd.pos
  have h0 := zf_zeta_ne hζ hm
  set F : ℕ → ℂ := fun r ↦ zf_cc ζ z y r * ζ ^ (j * r)
  have hF : F m = F 0 := by
    simp only [F]
    rw [← zero_add m, zf_cc_period hζ hodd hw hz hy, zero_add, mul_comm j, zpow_mul,
      zpow_natCast, hζ.pow_eq_one, one_zpow]
    simp
  have hshift : ∑ r ∈ range m, F (r + 1) = ∑ r ∈ range m, F r := by
    have a := sum_range_succ F m
    have b := sum_range_succ' F m
    rw [hF] at a
    linear_combination b.symm.trans a
  rw [zf_Wc, ← hshift]
  simp only [zf_Wc, F, mul_sum, ← sum_add_distrib]
  refine sum_congr rfl fun r _ ↦ ?_
  rw [zf_cc]
  have e1 : ζ ^ (r + 1) * ζ ^ (j * ((r + 1 : ℕ) : ℤ)) = ζ ^ (j + 1) * ζ ^ ((j + 1) * r) := by
    rw [← zpow_natCast, ← zpow_add₀ h0, ← zpow_add₀ h0]; congr 1; push_cast; ring
  have e2 : ζ ^ (r + 1) * ζ ^ (r + 1) * ζ ^ (j * ((r + 1 : ℕ) : ℤ)) =
      ζ ^ (j + 2) * ζ ^ ((j + 2) * r) := by
    rw [← zpow_natCast, ← zpow_add₀ h0, ← zpow_add₀ h0, ← zpow_add₀ h0]; congr 1; push_cast; ring
  linear_combination zf_cc ζ z y r * z * y * e1 + zf_cc ζ z y r * z * y ^ 2 * e2

lemma zf_W_sum (hζ : IsPrimitiveRoot ζ m) (hm : 0 < m) :
    ∑ j ∈ range m, zf_Wc m ζ z y j = m := by
  simp only [zf_Wc]
  rw [sum_comm]
  have : ∀ r ∈ range m, ∑ j ∈ range m, zf_cc ζ z y r * ζ ^ ((j : ℕ) * (r : ℤ)) =
      zf_cc ζ z y r * if r = 0 then (m : ℂ) else 0 := fun r hr ↦ by
    rw [← mul_sum]
    congr 1
    have e : ∀ j : ℕ, ζ ^ ((j : ℤ) * (r : ℤ)) = (ζ ^ r) ^ j := fun j ↦ by
      rw [← Nat.cast_mul, zpow_natCast, ← pow_mul, mul_comm]
    simp only [e]
    split_ifs with h
    · subst h; simp
    · have hne : ζ ^ r ≠ 1 := hζ.pow_ne_one_of_pos_of_lt h (mem_range.1 hr)
      rw [geom_sum_eq hne, ← pow_mul, mul_comm, pow_mul, hζ.pow_eq_one, one_pow, sub_self,
        zero_div]
  rw [sum_congr rfl this, sum_eq_single 0 (fun r _ h ↦ by simp [h]) (by simp [hm])]
  simp [zf_cc]

/-- `W` is not the zero vector. -/
lemma zf_W_ne (hζ : IsPrimitiveRoot ζ m) (hm : 0 < m) :
    ∃ j : ℕ, j < m ∧ zf_Wc m ζ z y j ≠ 0 := by
  by_contra h
  push Not at h
  have := zf_W_sum (z := z) (y := y) hζ hm
  rw [sum_eq_zero fun j hj ↦ h j (mem_range.1 hj)] at this
  exact (Nat.cast_ne_zero.2 hm.ne') this.symm

end System

section System2

variable {m : ℕ} {ζ z y w : ℂ}

lemma zf_W_period (hζ : IsPrimitiveRoot ζ m) (hm : 0 < m) (j : ℤ) :
    zf_Wc m ζ z y (j + m) = zf_Wc m ζ z y j := by
  have h0 := zf_zeta_ne hζ hm
  refine sum_congr rfl fun r _ ↦ ?_
  have : ζ ^ ((m : ℤ) * r) = 1 := by
    rw [zpow_mul, zpow_natCast, zpow_natCast, hζ.pow_eq_one, one_pow]
  rw [add_mul, zpow_add₀ h0, this, mul_one]

/-- **Lemma P308 (c)**: `V_j = V_{j+1} + x ζ^{−(j+1)} V_{j+2}`, `V_{j+m} = z^m w V_j`,
`(z^m w)(1 + w) = 1`, and `(V₀, V₁) ≠ (0, 0)`. -/
lemma zf_V_rec (hζ : IsPrimitiveRoot ζ m) (hodd : Odd m) (hw : w ^ 2 + w = (z ^ m)⁻¹)
    (hz : z ≠ 0) (hy : y ^ m = w) (j : ℤ) :
    zf_Vc m ζ z y j = zf_Vc m ζ z y (j + 1) + z⁻¹ * ζ ^ (-(j + 1)) * zf_Vc m ζ z y (j + 2) := by
  have hm := hodd.pos
  have h0 := zf_zeta_ne hζ hm
  have hy0 : y ≠ 0 := by
    rintro rfl; rw [zero_pow hm.ne'] at hy; subst hy
    rw [zero_pow two_ne_zero, add_zero] at hw
    exact inv_ne_zero (pow_ne_zero m hz) hw.symm
  have hzy : z * y ≠ 0 := mul_ne_zero hz hy0
  have e1 : (j + 1) * (j + 1 + 1) / 2 = j * (j + 1) / 2 + (j + 1) := by
    rw [zf_T_add]; norm_num; ring
  have e2 : (j + 2) * (j + 2 + 1) / 2 = j * (j + 1) / 2 + (j + 1) + (j + 2) := by
    rw [zf_T_add]; norm_num; ring
  simp only [zf_Vc]
  rw [e1, e2, zf_W_rec hζ hodd hw hz hy j]
  simp only [zpow_add₀ hzy, zpow_add₀ h0, zpow_neg, zpow_one, zpow_two]
  field_simp

lemma zf_y_ne (hodd : Odd m) (hw : w ^ 2 + w = (z ^ m)⁻¹) (hz : z ≠ 0) (hy : y ^ m = w) :
    y ≠ 0 := by
  rintro rfl; rw [zero_pow hodd.pos.ne'] at hy; subst hy
  rw [zero_pow two_ne_zero, add_zero] at hw
  exact inv_ne_zero (pow_ne_zero m hz) hw.symm

lemma zf_V_period (hζ : IsPrimitiveRoot ζ m) (hodd : Odd m) (hw : w ^ 2 + w = (z ^ m)⁻¹)
    (hz : z ≠ 0) (hy : y ^ m = w) (j : ℤ) :
    zf_Vc m ζ z y (j + m) = z ^ m * w * zf_Vc m ζ z y j := by
  have hm := hodd.pos
  have h0 := zf_zeta_ne hζ hm
  have hzy : z * y ≠ 0 := mul_ne_zero hz (zf_y_ne hodd hw hz hy)
  obtain ⟨d, hd⟩ := hodd
  simp only [zf_Vc]
  rw [zf_W_period hζ hm, zf_T_add, zpow_add₀ hzy, zpow_natCast, mul_pow, hy]
  have hT : (m : ℤ) * (m + 1) / 2 = m * (d + 1) := by
    rw [hd]; push_cast
    rw [show (2 * (d : ℤ) + 1) * (2 * d + 1 + 1) = 2 * ((2 * d + 1) * (d + 1)) by ring,
      Int.mul_ediv_cancel_left _ two_ne_zero]
  have hz1 : ζ ^ ((m : ℤ) * (d + 1)) = 1 := by
    rw [zpow_mul, zpow_natCast, hζ.pow_eq_one, one_zpow]
  have hz2 : ζ ^ (j * m) = 1 := by
    rw [mul_comm, zpow_mul, zpow_natCast, hζ.pow_eq_one, one_zpow]
  rw [hT, zpow_add₀ h0, zpow_add₀ h0, hz1, hz2]
  ring

end System2

section System3

variable {m : ℕ} {ζ z y w : ℂ}

lemma zf_V_ne (hζ : IsPrimitiveRoot ζ m) (hodd : Odd m) (hw : w ^ 2 + w = (z ^ m)⁻¹)
    (hz : z ≠ 0) (hy : y ^ m = w) : zf_Vc m ζ z y 0 ≠ 0 ∨ zf_Vc m ζ z y 1 ≠ 0 := by
  have hm := hodd.pos
  have h0 := zf_zeta_ne hζ hm
  have hzy : z * y ≠ 0 := mul_ne_zero hz (zf_y_ne hodd hw hz hy)
  by_contra h
  push Not at h
  have key : ∀ n : ℕ, zf_Vc m ζ z y n = 0 ∧ zf_Vc m ζ z y (n + 1) = 0 := by
    intro n
    induction n with
    | zero => simpa using h
    | succ n ih =>
      refine ⟨by push_cast; exact ih.2, ?_⟩
      have e := zf_V_rec hζ hodd hw hz hy n
      rw [ih.1, ih.2, zero_add] at e
      have hc : z⁻¹ * ζ ^ (-((n : ℤ) + 1)) ≠ 0 := mul_ne_zero (inv_ne_zero hz) (zpow_ne_zero _ h0)
      push_cast
      rw [show (n : ℤ) + 1 + 1 = n + 2 by ring]
      exact ((mul_eq_zero.1 e.symm).resolve_left hc)
  obtain ⟨j, -, hj⟩ := zf_W_ne (z := z) (y := y) hζ hm
  have := (key j).1
  simp only [zf_Vc] at this
  exact hj ((mul_eq_zero.1 this).resolve_left (mul_ne_zero (zpow_ne_zero _ hzy)
    (zpow_ne_zero _ h0)))

/-- **Lemma P308 (c)**, whole. -/
lemma zf_P308_c (hζ : IsPrimitiveRoot ζ m) (hodd : Odd m) (hw : w ^ 2 + w = (z ^ m)⁻¹)
    (hz : z ≠ 0) (hy : y ^ m = w) :
    (∀ j : ℤ, zf_Vc m ζ z y j =
      zf_Vc m ζ z y (j + 1) + z⁻¹ * ζ ^ (-(j + 1)) * zf_Vc m ζ z y (j + 2)) ∧
    (∀ j : ℤ, zf_Vc m ζ z y (j + m) = z ^ m * w * zf_Vc m ζ z y j) ∧
    z ^ m * w * (1 + w) = 1 ∧ (zf_Vc m ζ z y 0 ≠ 0 ∨ zf_Vc m ζ z y 1 ≠ 0) :=
  ⟨zf_V_rec hζ hodd hw hz hy, zf_V_period hζ hodd hw hz hy,
    by linear_combination z ^ m * hw + (mul_inv_cancel₀ (pow_ne_zero m hz)),
    zf_V_ne hζ hodd hw hz hy⟩

/-- `U_j = (−z)^j ζ^{−j(j−1)/2} V_{1−j}`. -/
def zf_Uc (m : ℕ) (ζ z y : ℂ) (j : ℤ) : ℂ :=
  (-z) ^ j * ζ ^ (-(j * (j - 1) / 2)) * zf_Vc m ζ z y (1 - j)

/-- **Lemma P308 (d)**: `U_j = U_{j+1} + x ζ^{j+1} U_{j+2}` and `U_{j+m} = z^m w′ U_j`,
`w′ = −1 − w`. -/
lemma zf_P308_d (hζ : IsPrimitiveRoot ζ m) (hodd : Odd m) (hw : w ^ 2 + w = (z ^ m)⁻¹)
    (hz : z ≠ 0) (hy : y ^ m = w) :
    (∀ j : ℤ, zf_Uc m ζ z y j =
      zf_Uc m ζ z y (j + 1) + z⁻¹ * ζ ^ (j + 1) * zf_Uc m ζ z y (j + 2)) ∧
    (∀ j : ℤ, zf_Uc m ζ z y (j + m) = z ^ m * (-1 - w) * zf_Uc m ζ z y j) := by
  have hm := hodd.pos
  have h0 := zf_zeta_ne hζ hm
  have hnz : -z ≠ 0 := neg_ne_zero.2 hz
  refine ⟨fun j ↦ ?_, fun j ↦ ?_⟩
  · have e := zf_V_rec hζ hodd hw hz hy (-1 - j)
    rw [show -1 - j + 1 = -j by ring, show -1 - j + 2 = 1 - j by ring, neg_neg] at e
    have e1 : -((j + 1) * (j + 1 - 1) / 2) = -(j * (j - 1) / 2) + -j := by
      rw [zf_tri_add]; norm_num; ring
    have e2 : -((j + 2) * (j + 2 - 1) / 2) = -(j * (j - 1) / 2) + -j + -j + -1 := by
      rw [zf_tri_add]; norm_num; ring
    simp only [zf_Uc]
    rw [e1, e2, show 1 - (j + 1) = -j by ring, show 1 - (j + 2) = -1 - j by ring]
    simp only [zpow_add₀ hnz, zpow_add₀ h0, zpow_neg, zpow_one, zpow_two]
    field_simp
    linear_combination (-z) * e - ζ ^ j * zf_Vc m ζ z y (1 - j) * (mul_inv_cancel₀ hz)
  · have hV := zf_V_period hζ hodd hw hz hy (1 - j - m)
    rw [show 1 - j - (m : ℤ) + m = 1 - j by ring] at hV
    obtain ⟨d, hd⟩ := hodd
    have eT : -((j + m) * (j + m - 1) / 2) = -(j * (j - 1) / 2) + (m : ℤ) * (-(d : ℤ) - j) := by
      rw [zf_tri_add]
      have : (m : ℤ) * (m - 1) / 2 = m * d := by
        rw [hd]; push_cast
        rw [show (2 * (d : ℤ) + 1) * (2 * d + 1 - 1) = 2 * ((2 * d + 1) * d) by ring,
          Int.mul_ediv_cancel_left _ two_ne_zero]
      rw [this]; ring
    have hzm : ζ ^ ((m : ℤ) * (-(d : ℤ) - j)) = 1 := by
      rw [zpow_mul, zpow_natCast, hζ.pow_eq_one, one_zpow]
    have hneg : (-z) ^ (m : ℤ) = -z ^ m := by
      rw [zpow_natCast, Odd.neg_pow ⟨d, hd⟩]
    have hμ : z ^ m * w * (1 + w) = 1 := by
      linear_combination z ^ m * hw + (mul_inv_cancel₀ (pow_ne_zero m hz))
    simp only [zf_Uc]
    rw [eT, zpow_add₀ hnz, zpow_add₀ h0, hzm, hneg, show 1 - (j + m) = 1 - j - m by ring, hV]
    linear_combination (-z) ^ j * ζ ^ (-(j * (j - 1) / 2)) * z ^ m *
      zf_Vc m ζ z y (1 - j - m) * hμ

end System3

section Thm245

variable {m : ℕ} {ζ z y w : ℂ}

/-- The eigenvector equations from (★): `(S_m − λ)P₀ + T_m P₁ = 0`,
`S_{m−1}P₀ + (T_{m−1} − λ)P₁ = 0` when `νλ = 1`. -/
lemma zf_eig {ξ x ν l : ℂ} (hm : 1 ≤ m) (hξ : ξ ^ m = 1) (P : ℤ → ℂ)
    (hrec : ∀ j : ℤ, P j = P (j + 1) + x * ξ ^ (-(j + 1)) * P (j + 2))
    (hper : ∀ j : ℤ, P (j + m) = ν * P j) (hl : ν * l = 1) :
    (zf_S ξ x m - l) * P 0 + zf_T ξ x m * P 1 = 0 ∧
      zf_S ξ x (m - 1) * P 0 + (zf_T ξ x (m - 1) - l) * P 1 = 0 := by
  obtain ⟨h1, h2⟩ := zf_star hm hξ P hrec hper
  constructor
  · linear_combination -l * h1 - (zf_S ξ x m * P 0 + zf_T ξ x m * P 1) * hl
  · linear_combination -l * h2 - (zf_S ξ x (m - 1) * P 0 + zf_T ξ x (m - 1) * P 1) * hl

lemma zf_V0 : zf_Vc m ζ z y 0 = zf_Wc m ζ z y 0 := by simp [zf_Vc]

lemma zf_V1 : zf_Vc m ζ z y 1 = z * y * ζ * zf_Wc m ζ z y 1 := by simp [zf_Vc]

/-- **Theorem 245 (b)**: `tr N = 1`, `det N = −z^{−m}`, the eigenvalues `1 + w`, `−w` are the roots
of `λ² − λ − z^{−m}`, and `N (V₀, V₁)ᵀ = (1 + w)(V₀, V₁)ᵀ` (`x = 1/z`). -/
theorem zf_thm245_b (hζ : IsPrimitiveRoot ζ m) (hodd : Odd m) (hw : w ^ 2 + w = (z ^ m)⁻¹)
    (hz : z ≠ 0) (hy : y ^ m = w) :
    zf_S ζ z⁻¹ m + zf_T ζ z⁻¹ (m - 1) = 1 ∧
    zf_S ζ z⁻¹ m * zf_T ζ z⁻¹ (m - 1) - zf_T ζ z⁻¹ m * zf_S ζ z⁻¹ (m - 1) = -(z ^ m)⁻¹ ∧
    (∀ l : ℂ, l = 1 + w ∨ l = -w → l ^ 2 - l - (z ^ m)⁻¹ = 0) ∧
    zf_S ζ z⁻¹ m * zf_Vc m ζ z y 0 + zf_T ζ z⁻¹ m * zf_Vc m ζ z y 1 =
      (1 + w) * zf_Vc m ζ z y 0 ∧
    zf_S ζ z⁻¹ (m - 1) * zf_Vc m ζ z y 0 + zf_T ζ z⁻¹ (m - 1) * zf_Vc m ζ z y 1 =
      (1 + w) * zf_Vc m ζ z y 1 := by
  have hm := hodd.pos
  obtain ⟨hrec, hper, hμ, -⟩ := zf_P308_c hζ hodd hw hz hy
  obtain ⟨e1, e2⟩ := zf_eig (l := 1 + w) hm hζ.pow_eq_one _ hrec hper (by linear_combination hμ)
  refine ⟨zf_S_add_T hζ hm _, ?_, ?_, by linear_combination e1, by linear_combination e2⟩
  · have := zf_det_root hζ hodd z⁻¹
    rw [inv_pow] at this; linear_combination this
  · rintro l (rfl | rfl) <;> linear_combination hw

/-- **Theorem 245 (c)**: for `w ≠ −1/2`, `W₀ = 0` iff `T_m(1/z; ζ) = 0` and `S_m(1/z; ζ) = −w`;
and `T_m(x; ζ)/x` is a polynomial of degree `(m − 1)/2` with constant term `1`. -/
theorem zf_thm245_c (hζ : IsPrimitiveRoot ζ m) (hodd : Odd m) (hw : w ^ 2 + w = (z ^ m)⁻¹)
    (hz : z ≠ 0) (hy : y ^ m = w) (hw2 : 1 + 2 * w ≠ 0) :
    (zf_Wc m ζ z y 0 = 0 ↔ zf_T ζ z⁻¹ m = 0 ∧ zf_S ζ z⁻¹ m = -w) ∧
    ∃ a : ℕ → ℂ, a 0 = 1 ∧ a ((m - 1) / 2) ≠ 0 ∧
      ∀ x : ℂ, zf_T ζ x m = x * ∑ i ∈ range ((m - 1) / 2 + 1), a i * x ^ i := by
  have hm := hodd.pos
  obtain ⟨-, -, -, e1, e2⟩ := zf_thm245_b hζ hodd hw hz hy
  have hne := zf_V_ne hζ hodd hw hz hy
  have htr := zf_S_add_T hζ hm z⁻¹
  refine ⟨⟨fun h0 ↦ ?_, fun ⟨hT, hS⟩ ↦ ?_⟩, ?_⟩
  · rw [← zf_V0] at h0
    have hV1 : zf_Vc m ζ z y 1 ≠ 0 := hne.resolve_left (not_not.2 h0)
    rw [h0] at e1 e2
    have hT : zf_T ζ z⁻¹ m = 0 := by
      have : zf_T ζ z⁻¹ m * zf_Vc m ζ z y 1 = 0 := by linear_combination e1
      exact (mul_eq_zero.1 this).resolve_right hV1
    have hT' : zf_T ζ z⁻¹ (m - 1) = 1 + w := by
      have : (zf_T ζ z⁻¹ (m - 1) - (1 + w)) * zf_Vc m ζ z y 1 = 0 := by linear_combination e2
      exact sub_eq_zero.1 ((mul_eq_zero.1 this).resolve_right hV1)
    exact ⟨hT, by linear_combination htr - hT'⟩
  · rw [hT, hS] at e1
    rw [← zf_V0]
    have : (1 + 2 * w) * zf_Vc m ζ z y 0 = 0 := by linear_combination -e1
    exact (mul_eq_zero.1 this).resolve_left hw2
  · obtain ⟨d, rfl⟩ := hodd
    have hd : (2 * d + 1 - 1) / 2 = d := by omega
    rw [hd]
    refine ⟨fun i ↦ ζ ^ (i ^ 2 + i) * qChoose ζ (2 * d - i) i, by simp [qChoose_zero], ?_, ?_⟩
    · simp only
      rw [show 2 * d - d = d by omega, qChoose_self, mul_one]
      exact pow_ne_zero _ (zf_zeta_ne hζ (by omega))
    · intro x
      rw [zf_T_sum, mul_sum, ← sum_range_add_sum_Ico _ (show d + 1 ≤ 2 * d + 1 by omega)]
      rw [sum_eq_zero (s := Ico (d + 1) (2 * d + 1)) (fun i hi ↦ by
        rw [mem_Ico] at hi
        rw [qChoose_eq_zero_of_lt (by omega)]; ring), add_zero]
      refine sum_congr rfl fun i _ ↦ ?_
      ring

/-- **Theorem 245 (e)**: for `w ≠ −1/2`, `w′ = −1 − w` and any `y′` with `y′^m = w′`,
`W₁` formed with `(ζ, w, y)` vanishes iff `W₀` formed with `(ζ⁻¹, w′, y′)` vanishes. -/
theorem zf_thm245_e (hζ : IsPrimitiveRoot ζ m) (hodd : Odd m) (hw : w ^ 2 + w = (z ^ m)⁻¹)
    (hz : z ≠ 0) (hy : y ^ m = w) (hw2 : 1 + 2 * w ≠ 0) {y' : ℂ} (hy' : y' ^ m = -1 - w) :
    zf_Wc m ζ z y 1 = 0 ↔ zf_Wc m ζ⁻¹ z y' 0 = 0 := by
  have hm := hodd.pos
  have h0 := zf_zeta_ne hζ hm
  have hζ' := hζ.inv
  have hw' : (-1 - w) ^ 2 + (-1 - w) = (z ^ m)⁻¹ := by linear_combination hw
  -- the two sequences of the recurrence of `ζ⁻¹` with the factor `z^m w′`
  obtain ⟨hUrec, hUper⟩ := zf_P308_d hζ hodd hw hz hy
  obtain ⟨hVrec, hVper, hμ', hV'ne⟩ := zf_P308_c hζ' hodd hw' hz hy'
  have hUrec' : ∀ j : ℤ, zf_Uc m ζ z y j = zf_Uc m ζ z y (j + 1) +
      z⁻¹ * ζ⁻¹ ^ (-(j + 1)) * zf_Uc m ζ z y (j + 2) := fun j ↦ by
    rw [inv_zpow', neg_neg]; exact hUrec j
  have hl : z ^ m * (-1 - w) * (1 + (-1 - w)) = 1 := hμ'
  obtain ⟨u1, u2⟩ := zf_eig hm hζ'.pow_eq_one _ hUrec' hUper hl
  obtain ⟨v1, v2⟩ := zf_eig hm hζ'.pow_eq_one _ hVrec hVper hl
  have hprop := zf_prop (zf_S_add_T hζ' hm z⁻¹) (by
    intro h; apply hw2; linear_combination -h) u1 u2 v1 v2
  -- `U₀ = V₁ = zyζ W₁`, `U₁ = −z V₀`
  have hU0 : zf_Uc m ζ z y 0 = z * y * ζ * zf_Wc m ζ z y 1 := by
    simp [zf_Uc, zf_V1]
  have hU1 : zf_Uc m ζ z y 1 = -z * zf_Vc m ζ z y 0 := by simp [zf_Uc]
  have hy0 := zf_y_ne hodd hw hz hy
  have hzyζ : z * y * ζ ≠ 0 := mul_ne_zero (mul_ne_zero hz hy0) h0
  have hVne := zf_V_ne hζ hodd hw hz hy
  rw [← zf_V0 (ζ := ζ⁻¹)]
  constructor
  · intro h1
    have hU0z : zf_Uc m ζ z y 0 = 0 := by rw [hU0, h1, mul_zero]
    have hV0 : zf_Vc m ζ z y 0 ≠ 0 := by
      rcases hVne with h | h
      · exact h
      · exfalso; apply h; rw [zf_V1, h1, mul_zero]
    rw [hU0z, zero_mul, hU1] at hprop
    have := hprop.symm
    rcases mul_eq_zero.1 this with h | h
    · exact absurd h (mul_ne_zero (neg_ne_zero.2 hz) hV0)
    · exact h
  · intro h1
    have hV1' : zf_Vc m ζ⁻¹ z y' 1 ≠ 0 := hV'ne.resolve_left (not_not.2 h1)
    rw [h1, mul_zero] at hprop
    have hU0z := (mul_eq_zero.1 hprop).resolve_right hV1'
    rw [hU0] at hU0z
    exact (mul_eq_zero.1 hU0z).resolve_left hzyζ

/-- **Lemma P308** (v234): the cyclic system. With `m` odd, `ζ` a primitive `m`-th root of unity,
`z ≠ 0`, `x = 1/z`, `w² + w = z^{−m}`, `y^m = w`:
(a) `c_{r+m} = c_r`; (b) `W_j = zyζ^{j+1}W_{j+1} + zy²ζ^{j+2}W_{j+2}`, `W ≠ 0`;
(c) `V_j = V_{j+1} + xζ^{−(j+1)}V_{j+2}`, `V_{j+m} = μV_j`, `μ = z^m w = 1/(1 + w)`,
`(V₀, V₁) ≠ (0, 0)`; (d) `U_j = U_{j+1} + xζ^{j+1}U_{j+2}`, `U_{j+m} = z^m w′ U_j`.

Scope: `c_r` (`zf_cc`) is defined for `r ∈ ℕ` by the forward recurrence, and (a) is stated for
`r ∈ ℕ` (the extension to `r < 0` by the backward recurrence is the periodic one); `W_j`,
`V_j`, `U_j` are defined for all `j ∈ ℤ` (`zf_Wc`, `zf_Vc`, `zf_Uc`), and "`W ≠ 0`" is
`W_j ≠ 0` for some `0 ≤ j < m`. Nothing omitted.

[formalises: v234 Lemma P308] -/
theorem lemmaP308 (hζ : IsPrimitiveRoot ζ m) (hodd : Odd m) (hw : w ^ 2 + w = (z ^ m)⁻¹)
    (hz : z ≠ 0) (hy : y ^ m = w) :
    (∀ r : ℕ, zf_cc ζ z y (r + m) = zf_cc ζ z y r) ∧
    ((∀ j : ℤ, zf_Wc m ζ z y j = z * y * ζ ^ (j + 1) * zf_Wc m ζ z y (j + 1) +
      z * y ^ 2 * ζ ^ (j + 2) * zf_Wc m ζ z y (j + 2)) ∧
      ∃ j : ℕ, j < m ∧ zf_Wc m ζ z y j ≠ 0) ∧
    ((∀ j : ℤ, zf_Vc m ζ z y j =
      zf_Vc m ζ z y (j + 1) + z⁻¹ * ζ ^ (-(j + 1)) * zf_Vc m ζ z y (j + 2)) ∧
      (∀ j : ℤ, zf_Vc m ζ z y (j + m) = z ^ m * w * zf_Vc m ζ z y j) ∧
      z ^ m * w * (1 + w) = 1 ∧ (zf_Vc m ζ z y 0 ≠ 0 ∨ zf_Vc m ζ z y 1 ≠ 0)) ∧
    ((∀ j : ℤ, zf_Uc m ζ z y j =
      zf_Uc m ζ z y (j + 1) + z⁻¹ * ζ ^ (j + 1) * zf_Uc m ζ z y (j + 2)) ∧
      (∀ j : ℤ, zf_Uc m ζ z y (j + m) = z ^ m * (-1 - w) * zf_Uc m ζ z y j)) :=
  ⟨zf_cc_period hζ hodd hw hz hy, ⟨zf_W_rec hζ hodd hw hz hy, zf_W_ne hζ hodd.pos⟩,
    zf_P308_c hζ hodd hw hz hy, zf_P308_d hζ hodd hw hz hy⟩

/-- **Theorem 245 (b), (c), (e)** (v234). `N = (S_m T_m; S_{m−1} T_{m−1})` at `q = ζ`, `x = 1/z`.
(b) `tr N = 1`, `det N = −z^{−m}`, the eigenvalues `1 + w`, `−w` are the roots of the
characteristic polynomial `λ² − λ − z^{−m}`, and `N(V₀, V₁)ᵀ = (1 + w)(V₀, V₁)ᵀ`.
(c) For `w ≠ −1/2`: `W₀ = 0` iff `T_m(1/z; ζ) = 0` and `S_m(1/z; ζ) = −w`; `T_m(x; ζ)/x` is a
polynomial of degree `(m − 1)/2` with constant term `1`.
(e) For `w ≠ −1/2`: `W₁` formed with `(ζ, w)` vanishes iff `W₀` formed with `(ζ⁻¹, w′)`
vanishes, for any `m`-th roots `y`, `y′` of `w`, `w′`.

Scope: parts (b), (c), (e). Not formalised: (a) (`𝒜^m = 1` through the `q`-binomial theorem for
`YX = ζXY`, and the solutions of `𝒜f = f` form a line, by the projector `Π = Σ 𝒜^d`) and (d)
(the product `W₀W̃₀`, which uses the projector of (a)). `w ≠ −1/2` is the addendum's `z^m ≠ −4`;
"`T_m/x` of degree `(m−1)/2` with constant term 1" is stated with explicit coefficients
`a_i = ζ^{i²+i}[m−1−i; i]_ζ`.

[formalises: v234 Theorem 245 (b, c and e)] -/
theorem theorem245_bce (hζ : IsPrimitiveRoot ζ m) (hodd : Odd m) (hw : w ^ 2 + w = (z ^ m)⁻¹)
    (hz : z ≠ 0) (hy : y ^ m = w) :
    (zf_S ζ z⁻¹ m + zf_T ζ z⁻¹ (m - 1) = 1 ∧
      zf_S ζ z⁻¹ m * zf_T ζ z⁻¹ (m - 1) - zf_T ζ z⁻¹ m * zf_S ζ z⁻¹ (m - 1) = -(z ^ m)⁻¹ ∧
      (∀ l : ℂ, l = 1 + w ∨ l = -w → l ^ 2 - l - (z ^ m)⁻¹ = 0) ∧
      zf_S ζ z⁻¹ m * zf_Vc m ζ z y 0 + zf_T ζ z⁻¹ m * zf_Vc m ζ z y 1 =
        (1 + w) * zf_Vc m ζ z y 0 ∧
      zf_S ζ z⁻¹ (m - 1) * zf_Vc m ζ z y 0 + zf_T ζ z⁻¹ (m - 1) * zf_Vc m ζ z y 1 =
        (1 + w) * zf_Vc m ζ z y 1) ∧
    (1 + 2 * w ≠ 0 →
      (zf_Wc m ζ z y 0 = 0 ↔ zf_T ζ z⁻¹ m = 0 ∧ zf_S ζ z⁻¹ m = -w) ∧
      ∃ a : ℕ → ℂ, a 0 = 1 ∧ a ((m - 1) / 2) ≠ 0 ∧
        ∀ x : ℂ, zf_T ζ x m = x * ∑ i ∈ range ((m - 1) / 2 + 1), a i * x ^ i) ∧
    (1 + 2 * w ≠ 0 → ∀ y' : ℂ, y' ^ m = -1 - w →
      (zf_Wc m ζ z y 1 = 0 ↔ zf_Wc m ζ⁻¹ z y' 0 = 0)) :=
  ⟨zf_thm245_b hζ hodd hw hz hy, fun h ↦ zf_thm245_c hζ hodd hw hz hy h,
    fun h _ hy' ↦ zf_thm245_e hζ hodd hw hz hy h hy'⟩

end Thm245

section Thm245d

variable {m : ℕ} {ζ z y w : ℂ}

lemma zf_one_add_ne (hodd : Odd m) (hw : w ^ 2 + w = (z ^ m)⁻¹) (hz : z ≠ 0) (hy : y ^ m = w)
    (hζm : ζ ^ m = 1) (k : ℕ) : 1 + ζ ^ k * y ≠ 0 := by
  intro h
  have : (ζ ^ k * y) ^ m = (-1) ^ m := by rw [show ζ ^ k * y = -1 by linear_combination h]
  have hk : (ζ ^ k) ^ m = 1 := by rw [← pow_mul, mul_comm, pow_mul, hζm, one_pow]
  rw [mul_pow, hk, one_mul, hy, hodd.neg_one_pow] at this
  rw [this] at hw
  norm_num at hw
  exact pow_ne_zero m hz hw.symm

lemma zf_cc_ne (hζ : IsPrimitiveRoot ζ m) (hodd : Odd m) (hw : w ^ 2 + w = (z ^ m)⁻¹)
    (hz : z ≠ 0) (hy : y ^ m = w) (r : ℕ) : zf_cc ζ z y r ≠ 0 := by
  have h0 := zf_zeta_ne hζ hodd.pos
  have hy0 := zf_y_ne hodd hw hz hy
  induction r with
  | zero => simp [zf_cc]
  | succ r ih =>
    rw [zf_cc]
    exact mul_ne_zero ih (mul_ne_zero (mul_ne_zero (mul_ne_zero hz hy0) (pow_ne_zero _ h0))
      (zf_one_add_ne hodd hw hz hy hζ.pow_eq_one _))

/-- `c̃_{m−1−s} c_s · zy(1 + y) = 1` for `s < m`, `c̃` formed with `ζ⁻¹`. -/
lemma zf_cc_inv (hζ : IsPrimitiveRoot ζ m) (hodd : Odd m) (hw : w ^ 2 + w = (z ^ m)⁻¹)
    (hz : z ≠ 0) (hy : y ^ m = w) :
    ∀ s : ℕ, s < m → zf_cc ζ⁻¹ z y (m - 1 - s) * zf_cc ζ z y s * (z * y * (1 + y)) = 1 := by
  have hm := hodd.pos
  have h0 := zf_zeta_ne hζ hm
  have hy0 := zf_y_ne hodd hw hz hy
  have hper := zf_cc_period hζ.inv hodd hw hz hy 0
  rw [zero_add] at hper
  intro s
  induction s with
  | zero =>
    intro _
    obtain ⟨d, hd⟩ : ∃ d, m = d + 1 := ⟨m - 1, by omega⟩
    rw [hd] at hper
    simp only [zf_cc] at hper
    rw [inv_pow, ← hd, hζ.pow_eq_one, inv_one, one_mul] at hper
    rw [show m - 1 - 0 = d by omega]
    simp only [zf_cc]
    linear_combination hper
  | succ s ih =>
    intro hs
    have ih := ih (by omega)
    rw [show m - 1 - s = (m - 1 - (s + 1)) + 1 by omega, zf_cc] at ih
    have e : ζ⁻¹ ^ (m - 1 - (s + 1) + 1) = ζ ^ (s + 1) := by
      rw [inv_pow, inv_eq_iff_eq_inv, ← mul_eq_one_iff_eq_inv₀ (pow_ne_zero _ h0), ← pow_add,
        show m - 1 - (s + 1) + 1 + (s + 1) = m by omega, hζ.pow_eq_one]
    rw [e] at ih
    rw [zf_cc]
    linear_combination ih

/-- `Σ_{d<m} c_{s+d} = Σ_{r<m} c_r`. -/
lemma zf_cc_sum_shift (hζ : IsPrimitiveRoot ζ m) (hodd : Odd m) (hw : w ^ 2 + w = (z ^ m)⁻¹)
    (hz : z ≠ 0) (hy : y ^ m = w) (s : ℕ) :
    ∑ d ∈ range m, zf_cc ζ z y (s + d) = ∑ r ∈ range m, zf_cc ζ z y r := by
  induction s with
  | zero => simp
  | succ s ih =>
    rw [← ih]
    have a := sum_range_succ (fun d ↦ zf_cc ζ z y (s + d)) m
    have b := sum_range_succ' (fun d ↦ zf_cc ζ z y (s + d)) m
    simp only [add_zero, zf_cc_period hζ hodd hw hz hy] at a b
    have e : ∀ d, zf_cc ζ z y (s + (d + 1)) = zf_cc ζ z y (s + 1 + d) := fun d ↦ by
      rw [add_assoc, add_comm 1 d]
    simp only [e] at b
    linear_combination b.symm.trans a

/-- `Σ_{s<m} ζ^{ns} = m [m ∣ n]`. -/
lemma zf_geom_sum (hζ : IsPrimitiveRoot ζ m) (n : ℕ) :
    ∑ s ∈ range m, (ζ ^ n) ^ s = if m ∣ n then (m : ℂ) else 0 := by
  split_ifs with h
  · obtain ⟨t, rfl⟩ := h
    simp [pow_mul, hζ.pow_eq_one]
  · have hne : ζ ^ n ≠ 1 := fun e ↦ h (hζ.dvd_of_pow_eq_one n e)
    rw [geom_sum_eq hne, ← pow_mul, mul_comm, pow_mul, hζ.pow_eq_one, one_pow, sub_self,
      zero_div]

/-- `c_{s+d}/c_s` by the `q`-binomial theorem. -/
lemma zf_ratio (hζ : IsPrimitiveRoot ζ m) (hodd : Odd m) (hw : w ^ 2 + w = (z ^ m)⁻¹)
    (hz : z ≠ 0) (hy : y ^ m = w) (s d : ℕ) :
    zf_cc ζ z y (s + d) / zf_cc ζ z y s = ∑ i ∈ range (d + 1), qChoose ζ d i * (z * y) ^ d *
      y ^ i * ζ ^ (∑ k ∈ range d, (k + 1) + (i + i.choose 2)) * (ζ ^ (d + i)) ^ s := by
  rw [zf_cc_add, mul_div_cancel_left₀ _ (zf_cc_ne hζ hodd hw hz hy s), prod_mul_distrib,
    prod_mul_distrib, prod_const, card_range, prod_pow_eq_pow_sum]
  have hP : ∏ k ∈ range d, (1 + ζ ^ (s + 1 + k) * y) = qPochhammer (-(ζ ^ (s + 1) * y)) ζ d := by
    rw [qPochhammer]; exact prod_congr rfl fun k _ ↦ by rw [pow_add]; ring
  rw [hP, qPochhammer_eq_sum_qChoose, mul_sum]
  refine sum_congr rfl fun i _ ↦ ?_
  have e : ∑ k ∈ range d, (s + 1 + k) = d * s + ∑ k ∈ range d, (k + 1) := by
    rw [sum_add_distrib, sum_add_distrib, sum_const, card_range, smul_eq_mul, sum_add_distrib]
    ring
  rw [e, neg_neg]
  simp only [mul_pow, ← pow_mul, pow_add]
  ring

/-- The average of `c_{s+d}/c_s` over `s`: `1` for `d = 0`, `z^d w ζ^{(m−d)²}[d; m − d]_ζ`
for `0 < d < m`. -/
lemma zf_ratio_sum (hζ : IsPrimitiveRoot ζ m) (hodd : Odd m) (hw : w ^ 2 + w = (z ^ m)⁻¹)
    (hz : z ≠ 0) (hy : y ^ m = w) {d : ℕ} (hd : d < m) :
    ∑ s ∈ range m, zf_cc ζ z y (s + d) / zf_cc ζ z y s = m * (if d = 0 then 1 else
      z ^ d * w * ζ ^ ((m - d) ^ 2) * qChoose ζ d (m - d)) := by
  simp only [zf_ratio hζ hodd hw hz hy]
  rw [sum_comm]
  simp only [← mul_sum, zf_geom_sum hζ]
  split_ifs with hd0
  · subst hd0
    simp
  · have hcases : ∀ i ∈ range (d + 1), i ≠ m - d → ¬ m ∣ d + i := fun i hi hne hdv ↦ by
      have := mem_range.1 hi
      obtain ⟨t, ht⟩ := hdv
      have : t = 1 := by
        rcases t with _ | _ | t
        · omega
        · rfl
        · nlinarith
      subst this; omega
    by_cases hle : m - d ≤ d
    · rw [sum_eq_single (m - d) (fun i hi hne ↦ by simp [hcases i hi hne])
        (fun h ↦ absurd (mem_range.2 (by omega)) h)]
      rw [ite_eq_left_iff.2 (fun h ↦ absurd ⟨1, by omega⟩ h)]
      -- the exponent
      obtain ⟨e, he⟩ := hodd
      set k := m - d with hk
      have hA : 2 * ∑ j ∈ range d, (j + 1) = d * (d + 1) := by
        have := sum_range_id_mul_two d
        rw [sum_add_distrib, sum_const, card_range, smul_eq_mul, mul_one]
        rcases d with _ | d
        · simp
        · simp only [Nat.add_sub_cancel] at this; nlinarith
      have hB : 2 * k.choose 2 = k * (k - 1) := by
        rw [Nat.choose_two_right]
        exact Nat.mul_div_cancel' (even_iff_two_dvd.1 (Nat.even_mul_pred_self k))
      have hexp : ∑ j ∈ range d, (j + 1) + (k + k.choose 2) + m * k = m * (e + 1) + k ^ 2 := by
        have hdk : d + k = m := by omega
        zify [show 1 ≤ k by omega] at hA hB hdk he ⊢
        nlinarith
      set A := ∑ j ∈ range d, (j + 1)
      set B := k + k.choose 2
      have hz1 : ζ ^ (A + B) = ζ ^ (k ^ 2) := by
        have := congrArg (ζ ^ ·) hexp
        rw [pow_add ζ (A + B) (m * k), pow_add ζ (m * (e + 1)) (k ^ 2), pow_mul, pow_mul,
          hζ.pow_eq_one, one_pow, one_pow, mul_one, one_mul] at this
        exact this
      have hyk : y ^ d * y ^ k = w := by rw [← pow_add, show d + k = m by omega, hy]
      rw [hz1]
      linear_combination (qChoose ζ d k * z ^ d * ζ ^ (k ^ 2) * m) * hyk
    · rw [sum_eq_zero (fun i hi ↦ by
        rw [ite_eq_right_iff.2 (fun h ↦ absurd h
          (hcases i hi (by have := mem_range.1 hi; omega))), mul_zero])]
      rw [qChoose_eq_zero_of_lt (by omega)]; ring

/-- `Σ_{d<m} (average of c_{s+d}/c_s) = 1 + μ(S_m(x) − 1)`, `μ = z^m w`, `x = 1/z`. -/
lemma zf_avg_total (hζ : IsPrimitiveRoot ζ m) (hodd : Odd m) (hz : z ≠ 0) :
    ∑ d ∈ range m, (if d = 0 then (1 : ℂ) else
      z ^ d * w * ζ ^ ((m - d) ^ 2) * qChoose ζ d (m - d)) =
      1 + z ^ m * w * (zf_S ζ z⁻¹ m - 1) := by
  obtain ⟨n, rfl⟩ : ∃ n, m = n + 1 := ⟨m - 1, by have := hodd.pos; omega⟩
  rw [sum_range_succ', ite_eq_left_iff.2 (fun h ↦ absurd rfl h)]
  simp only [Nat.succ_ne_zero, ite_false]
  rw [zf_S_sum ζ z⁻¹ (n + 1) (n + 2) (by omega), sum_range_succ, sum_range_succ',
    zf_a_zero]
  have htop : zf_a ζ z⁻¹ (n + 1) (n + 1) = 0 := by
    simp [zf_a]
  rw [htop, add_zero, add_sub_cancel_right, ← sum_range_reflect, mul_sum]
  rw [add_comm]
  congr 1
  refine sum_congr rfl fun i hi ↦ ?_
  have hi := mem_range.1 hi
  rw [show n - 1 - i + 1 = n - i by omega, show n + 1 - (n - i) = i + 1 by omega, zf_a,
    show n + 1 - (i + 1) = n - i by omega]
  rw [show z ^ (n + 1) = z ^ (n - i) * z ^ (i + 1) by rw [← pow_add]; congr 1; omega, inv_pow]
  field_simp

/-- **Theorem 245 (d)**: `W₀ W̃₀ = m (w + S_m(1/z; ζ)) / ((1 + w) z y (1 + y))`, `W̃₀` formed with
`ζ⁻¹` and the same `z`, `w`, `y`. -/
theorem zf_thm245_d (hζ : IsPrimitiveRoot ζ m) (hodd : Odd m) (hw : w ^ 2 + w = (z ^ m)⁻¹)
    (hz : z ≠ 0) (hy : y ^ m = w) :
    zf_Wc m ζ z y 0 * zf_Wc m ζ⁻¹ z y 0 =
      m * (w + zf_S ζ z⁻¹ m) / ((1 + w) * z * y * (1 + y)) := by
  have hm := hodd.pos
  have hy0 := zf_y_ne hodd hw hz hy
  have h1y : 1 + y ≠ 0 := by
    have := zf_one_add_ne hodd hw hz hy hζ.pow_eq_one 0; rwa [pow_zero, one_mul] at this
  set K := z * y * (1 + y) with hKdef
  have hK : K ≠ 0 := mul_ne_zero (mul_ne_zero hz hy0) h1y
  have hμ : z ^ m * w * (1 + w) = 1 := (zf_P308_c hζ hodd hw hz hy).2.2.1
  have h1w : 1 + w ≠ 0 := fun h ↦ by rw [h, mul_zero] at hμ; exact zero_ne_one hμ
  have hW0 : zf_Wc m ζ z y 0 = ∑ r ∈ range m, zf_cc ζ z y r := by simp [zf_Wc]
  have hW0' : zf_Wc m ζ⁻¹ z y 0 = ∑ s ∈ range m, (K * zf_cc ζ z y s)⁻¹ := by
    simp only [zf_Wc, zero_mul, zpow_zero, mul_one]
    rw [← sum_range_reflect]
    refine sum_congr rfl fun s hs ↦ ?_
    have := zf_cc_inv hζ hodd hw hz hy s (mem_range.1 hs)
    exact eq_inv_of_mul_eq_one_left (by rw [← this]; ring)
  have hprod : zf_Wc m ζ z y 0 * zf_Wc m ζ⁻¹ z y 0 =
      K⁻¹ * ∑ d ∈ range m, ∑ s ∈ range m, zf_cc ζ z y (s + d) / zf_cc ζ z y s := by
    rw [hW0, hW0', mul_sum, sum_comm, mul_sum]
    refine sum_congr rfl fun s _ ↦ ?_
    rw [← zf_cc_sum_shift hζ hodd hw hz hy s, sum_mul, mul_sum]
    refine sum_congr rfl fun d _ ↦ ?_
    rw [mul_inv]; ring
  rw [hprod, sum_congr rfl fun d hd ↦ zf_ratio_sum hζ hodd hw hz hy (mem_range.1 hd), ← mul_sum,
    zf_avg_total hζ hodd hz]
  set S := zf_S ζ z⁻¹ m
  have e : 1 + z ^ m * w * (S - 1) = (w + S) / (1 + w) := by
    rw [eq_div_iff h1w]; linear_combination (S - 1) * hμ
  rw [e, hKdef]
  field_simp

end Thm245d

section Thm245a

variable {m : ℕ} {ζ z y w : ℂ}

/-- The operator `𝒜 = X + Y`: `(𝒜f)_j = z y ζ^{j+1} f_{j+1} + z y² ζ^{j+2} f_{j+2}`. -/
def zf_A (ζ z y : ℂ) (f : ℤ → ℂ) : ℤ → ℂ :=
  fun j ↦ z * y * ζ ^ (j + 1) * f (j + 1) + z * y ^ 2 * ζ ^ (j + 2) * f (j + 2)

/-- The Fourier coefficients `â_r = Σ_{k<m} f_k ζ^{−kr}`. -/
def zf_coef (m : ℕ) (ζ : ℂ) (f : ℤ → ℂ) (r : ℤ) : ℂ :=
  ∑ k ∈ range m, f k * ζ ^ (-((k : ℤ) * r))

lemma zf_per_mul {f : ℤ → ℂ} (hf : ∀ j, f (j + m) = f j) (a t : ℤ) : f (a + m * t) = f a := by
  induction t using Int.induction_on with
  | zero => simp
  | succ t ih => rw [mul_add, mul_one, ← add_assoc, hf, ih]
  | pred t ih =>
    rw [← ih, show a + m * (-(t : ℤ) - 1) = a + m * (-t) - m by ring]
    conv_rhs => rw [show a + m * -(t : ℤ) = (a + m * (-t) - m) + m by ring]
    rw [hf]

lemma zf_A_per (hζ : IsPrimitiveRoot ζ m) {f : ℤ → ℂ} (hf : ∀ j, f (j + m) = f j) (j : ℤ) :
    zf_A ζ z y f (j + m) = zf_A ζ z y f j := by
  have hζm := hζ.pow_eq_one
  simp only [zf_A]
  rw [show j + m + 1 = j + 1 + m by ring, show j + m + 2 = j + 2 + m by ring, hf, hf,
    zf_zpow_congr hζm 1 (show j + 1 + m = (j + 1) + m * 1 by ring),
    zf_zpow_congr hζm 1 (show j + 2 + m = (j + 2) + m * 1 by ring)]

lemma zf_coef_A (hζ : IsPrimitiveRoot ζ m) (hm : 0 < m) {f : ℤ → ℂ}
    (hf : ∀ j, f (j + m) = f j) (r : ℤ) :
    zf_coef m ζ (zf_A ζ z y f) (r + 1) =
      z * y * ζ ^ (r + 1) * (1 + ζ ^ (r + 1) * y) * zf_coef m ζ f r := by
  have hζm := hζ.pow_eq_one
  have h0 := zf_zeta_ne hζ hm
  set G : ℤ → ℂ := fun k ↦ z * y * ζ ^ k * f k * ζ ^ (-((k - 1) * (r + 1)))
  set H : ℤ → ℂ := fun k ↦ z * y ^ 2 * ζ ^ k * f k * ζ ^ (-((k - 2) * (r + 1)))
  have hG : ∀ k, G (k + m) = G k := fun k ↦ by
    simp only [G]
    rw [hf, zf_zpow_congr hζm 1 (show k + m = k + m * 1 by ring),
      zf_zpow_congr hζm (-(r + 1)) (show -((k + m - 1) * (r + 1)) =
        -((k - 1) * (r + 1)) + m * (-(r + 1)) by ring)]
  have hH : ∀ k, H (k + m) = H k := fun k ↦ by
    simp only [H]
    rw [hf, zf_zpow_congr hζm 1 (show k + m = k + m * 1 by ring),
      zf_zpow_congr hζm (-(r + 1)) (show -((k + m - 2) * (r + 1)) =
        -((k - 2) * (r + 1)) + m * (-(r + 1)) by ring)]
  have e1 := zf_sum_shift G hG 1
  have e2 := zf_sum_shift H hH 2
  have hsplit : zf_coef m ζ (zf_A ζ z y f) (r + 1) =
      ∑ k ∈ range m, G ((1 : ℕ) + k) + ∑ k ∈ range m, H ((2 : ℕ) + k) := by
    simp only [zf_coef, zf_A, G, H, ← sum_add_distrib]
    refine sum_congr rfl fun k _ ↦ ?_
    push_cast
    rw [show (1 : ℤ) + k - 1 = k by ring, show (2 : ℤ) + k - 2 = k by ring, add_comm (1 : ℤ),
      add_comm (2 : ℤ)]
    ring
  rw [hsplit, e1, e2, zf_coef, mul_sum, ← sum_add_distrib]
  refine sum_congr rfl fun k _ ↦ ?_
  simp only [G, H]
  have a1 : ζ ^ (k : ℤ) * ζ ^ (-(((k : ℤ) - 1) * (r + 1))) =
      ζ ^ (r + 1) * ζ ^ (-((k : ℤ) * r)) := by
    rw [← zpow_add₀ h0, ← zpow_add₀ h0]; congr 1; ring
  have a2 : ζ ^ (k : ℤ) * ζ ^ (-(((k : ℤ) - 2) * (r + 1))) =
      ζ ^ (r + 1) * ζ ^ (r + 1) * ζ ^ (-((k : ℤ) * r)) := by
    rw [← zpow_add₀ h0, ← zpow_add₀ h0, ← zpow_add₀ h0]; congr 1; ring
  linear_combination z * y * f k * a1 + z * y ^ 2 * f k * a2

lemma zf_coef_per (hζ : IsPrimitiveRoot ζ m) (f : ℤ → ℂ) (r : ℤ) :
    zf_coef m ζ f (r + m) = zf_coef m ζ f r := by
  refine sum_congr rfl fun k _ ↦ ?_
  rw [zf_zpow_congr hζ.pow_eq_one (-(k : ℤ)) (show -((k : ℤ) * (r + m)) = -(k * r) + m * (-k) by
    ring)]

/-- `Σ_{r<m} ζ^{nr} = m [m ∣ n]`, `n ∈ ℤ`. -/
lemma zf_geom_int (hζ : IsPrimitiveRoot ζ m) (hm : 0 < m) (n : ℤ) :
    ∑ r ∈ range m, ζ ^ (n * r) = if (m : ℤ) ∣ n then (m : ℂ) else 0 := by
  have h0 := zf_zeta_ne hζ hm
  have e : ∀ r : ℕ, ζ ^ (n * r) = (ζ ^ n) ^ r := fun r ↦ by rw [zpow_mul, zpow_natCast]
  simp only [e]
  split_ifs with h
  · rw [(hζ.zpow_eq_one_iff_dvd n).2 h]; simp
  · have hne : ζ ^ n ≠ 1 := fun e ↦ h ((hζ.zpow_eq_one_iff_dvd n).1 e)
    rw [geom_sum_eq hne, ← zpow_natCast, ← zpow_mul, mul_comm, zpow_mul, zpow_natCast,
      hζ.pow_eq_one, one_zpow, sub_self, zero_div]

/-- Fourier inversion for an `m`-periodic `f`. -/
lemma zf_dft (hζ : IsPrimitiveRoot ζ m) (hm : 0 < m) {f : ℤ → ℂ} (hf : ∀ j, f (j + m) = f j)
    (j : ℤ) : f j = (m : ℂ)⁻¹ * ∑ r ∈ range m, zf_coef m ζ f r * ζ ^ (j * r) := by
  have h0 := zf_zeta_ne hζ hm
  have hm0 : (m : ℂ) ≠ 0 := by exact_mod_cast hm.ne'
  simp only [zf_coef, sum_mul]
  rw [sum_comm]
  have : ∀ k ∈ range m, ∑ r ∈ range m, f k * ζ ^ (-((k : ℤ) * r)) * ζ ^ (j * r) =
      f k * if (m : ℤ) ∣ j - k then (m : ℂ) else 0 := fun k _ ↦ by
    rw [← zf_geom_int hζ hm, mul_sum]
    refine sum_congr rfl fun r _ ↦ ?_
    rw [mul_assoc, ← zpow_add₀ h0]; congr 2; ring
  rw [sum_congr rfl this]
  set k₀ := (j % m).toNat
  have hk₀ : (k₀ : ℤ) = j % m := Int.toNat_of_nonneg (Int.emod_nonneg _ (by exact_mod_cast hm.ne'))
  have hk₀m : k₀ < m := by
    have := Int.emod_lt_of_pos j (by exact_mod_cast hm : (0 : ℤ) < m); omega
  rw [sum_eq_single k₀ (fun k hk hne ↦ ?_) (fun h ↦ absurd (mem_range.2 hk₀m) h)]
  · have hdm := Int.mul_ediv_add_emod j m
    rw [ite_eq_left_iff.2 (fun h ↦ absurd ⟨j / m, by rw [hk₀]; linarith⟩ h)]
    have : f k₀ = f j := by
      rw [hk₀]
      have := zf_per_mul hf (j % m) (j / m)
      rw [show j % m + m * (j / m) = j by linarith] at this; exact this.symm
    rw [this]; field_simp
  · rw [ite_eq_right_iff.2 (fun h ↦ absurd h ?_), mul_zero]
    rintro ⟨t, ht⟩
    apply hne
    have hk := mem_range.1 hk
    have hj : j = k + m * t := by linarith
    have : j % m = k := by
      rw [hj, Int.add_mul_emod_self_left]
      exact Int.emod_eq_of_lt (by omega) (by exact_mod_cast hk)
    omega

lemma zf_iter_per (hζ : IsPrimitiveRoot ζ m) {f : ℤ → ℂ} (hf : ∀ j, f (j + m) = f j) (n : ℕ) :
    ∀ j, (zf_A ζ z y)^[n] f (j + m) = (zf_A ζ z y)^[n] f j := by
  induction n with
  | zero => exact hf
  | succ n ih =>
    intro j
    simp only [Function.iterate_succ_apply']
    exact zf_A_per hζ ih j

lemma zf_coef_iter (hζ : IsPrimitiveRoot ζ m) (hm : 0 < m) {f : ℤ → ℂ}
    (hf : ∀ j, f (j + m) = f j) (r : ℤ) (n : ℕ) :
    zf_coef m ζ ((zf_A ζ z y)^[n] f) (r + n) = (∏ k ∈ range n,
      (z * y * ζ ^ (r + 1 + k) * (1 + ζ ^ (r + 1 + k) * y))) * zf_coef m ζ f r := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Function.iterate_succ_apply', show r + ((n + 1 : ℕ) : ℤ) = (r + n) + 1 by push_cast; ring,
      zf_coef_A hζ hm (zf_iter_per hζ hf n), ih, prod_range_succ,
      show r + (n : ℤ) + 1 = r + 1 + n by ring]
    ring

/-- **Theorem 245 (a)**: on `m`-periodic functions, `𝒜^m = 1`, `W` solves `𝒜W = W`, and every
`m`-periodic solution of `𝒜f = f` is a multiple of `W`. -/
theorem zf_thm245_a (hζ : IsPrimitiveRoot ζ m) (hodd : Odd m) (hw : w ^ 2 + w = (z ^ m)⁻¹)
    (hz : z ≠ 0) (hy : y ^ m = w) :
    (∀ f : ℤ → ℂ, (∀ j, f (j + m) = f j) → (zf_A ζ z y)^[m] f = f) ∧
    (∀ j, zf_Wc m ζ z y (j + m) = zf_Wc m ζ z y j) ∧ zf_A ζ z y (zf_Wc m ζ z y) = zf_Wc m ζ z y ∧
    ∀ f : ℤ → ℂ, (∀ j, f (j + m) = f j) → zf_A ζ z y f = f →
      ∃ c : ℂ, ∀ j, f j = c * zf_Wc m ζ z y j := by
  have hm := hodd.pos
  have h0 := zf_zeta_ne hζ hm
  -- the product over a period is `1`
  have hprod : ∀ r : ℕ, ∏ k ∈ range m, (z * y * ζ ^ ((r : ℤ) + 1 + k) *
      (1 + ζ ^ ((r : ℤ) + 1 + k) * y)) = 1 := fun r ↦ by
    have := zf_cc_period hζ hodd hw hz hy r
    rw [zf_cc_add] at this
    have hc := zf_cc_ne hζ hodd hw hz hy r
    have e : ∏ k ∈ range m, (z * y * ζ ^ (r + 1 + k) * (1 + ζ ^ (r + 1 + k) * y)) = 1 := by
      have := mul_left_cancel₀ hc (this.trans (mul_one _).symm); exact this
    refine Eq.trans (prod_congr rfl fun k _ ↦ ?_) e
    rw [show (r : ℤ) + 1 + k = ((r + 1 + k : ℕ) : ℤ) by push_cast; ring, zpow_natCast]
  refine ⟨fun f hf ↦ ?_, zf_W_period hζ hm, ?_, fun f hf hA ↦ ?_⟩
  · funext j
    rw [zf_dft hζ hm (zf_iter_per hζ hf m) j, zf_dft hζ hm hf j]
    congr 1
    refine sum_congr rfl fun r _ ↦ ?_
    rw [← zf_coef_per hζ, zf_coef_iter hζ hm hf, hprod, one_mul]
  · funext j
    simp only [zf_A]
    rw [← zf_W_rec hζ hodd hw hz hy j]
  · refine ⟨(m : ℂ)⁻¹ * zf_coef m ζ f 0, fun j ↦ ?_⟩
    have hc : ∀ r : ℕ, zf_coef m ζ f r = zf_cc ζ z y r * zf_coef m ζ f 0 := by
      intro r
      induction r with
      | zero => simp [zf_cc]
      | succ r ih =>
        have := zf_coef_A (z := z) (y := y) hζ hm hf r
        rw [hA] at this
        push_cast
        rw [this, ih, zf_cc, show (r : ℤ) + 1 = ((r + 1 : ℕ) : ℤ) by push_cast; ring,
          zpow_natCast]
        ring
    rw [zf_dft hζ hm hf j, zf_Wc, mul_sum, mul_sum]
    refine sum_congr rfl fun r _ ↦ ?_
    rw [hc]; ring

end Thm245a

section Thm245

variable {m : ℕ} {ζ z y w : ℂ}

/-- **Theorem 245** (v234). `m` odd, `ζ` a primitive `m`-th root of unity, `z ≠ 0`,
`w² + w = z^{−m}`, `y^m = w`, `x = 1/z`, `N = (S_m T_m; S_{m−1} T_{m−1})` at `q = ζ`.
(a) `𝒜^m = 1`, and the solutions of `𝒜f = f` form the line `ℂ·W`.
(b) `tr N = 1`, `det N = −z^{−m}`, the eigenvalues are `1 + w`, `−w`, and
`N(V₀, V₁)ᵀ = (1 + w)(V₀, V₁)ᵀ`.
(c) For `z^m ≠ −4` (`w ≠ −1/2`): `W₀ = 0` iff `T_m(1/z; ζ) = 0` and `S_m(1/z; ζ) = −w`;
`T_m(x; ζ)/x` is a polynomial of degree `(m − 1)/2` with constant term `1`.
(d) `W₀ W̃₀ = m (w + S_m(1/z; ζ))/((1 + w) z y (1 + y))`.
(e) For `w ≠ −1/2`: `W₁(ζ, w) = 0` iff `W₀(ζ⁻¹, w′) = 0`, for any `m`-th roots `y`, `y′`.

Scope: functions on `ℤ/m` are the `m`-periodic `f : ℤ → ℂ`, `𝒜` is `zf_A`. The proofs of
(a) and (d) are not the addendum's (`q`-binomial theorem for `YX = ζXY` and the projector
`Π = Σ 𝒜^d`) but the same computation in the Fourier basis: `𝒜` multiplies the Fourier
coefficients `â_r` by `z y ζ^{r+1}(1 + ζ^{r+1}y)` and shifts `r` by one, the product of these
factors over a period is `1` (Lemma P308 (a)), and `W₀W̃₀ = (zy(1+y))⁻¹ Σ_{s,d} c_{s+d}/c_s` is
evaluated with the commutative `q`-binomial theorem. `w ≠ −1/2` is stated as `1 + 2w ≠ 0`;
the eigenvalue statement is that `1 + w` and `−w` are the roots of `λ² − λ − z^{−m}`; the
degree statement is given with explicit coefficients. Nothing omitted.

[formalises: v234 Theorem 245] -/
theorem theorem245 (hζ : IsPrimitiveRoot ζ m) (hodd : Odd m) (hw : w ^ 2 + w = (z ^ m)⁻¹)
    (hz : z ≠ 0) (hy : y ^ m = w) :
    ((∀ f : ℤ → ℂ, (∀ j, f (j + m) = f j) → (zf_A ζ z y)^[m] f = f) ∧
      (∀ j, zf_Wc m ζ z y (j + m) = zf_Wc m ζ z y j) ∧
      zf_A ζ z y (zf_Wc m ζ z y) = zf_Wc m ζ z y ∧
      ∀ f : ℤ → ℂ, (∀ j, f (j + m) = f j) → zf_A ζ z y f = f →
        ∃ c : ℂ, ∀ j, f j = c * zf_Wc m ζ z y j) ∧
    (zf_S ζ z⁻¹ m + zf_T ζ z⁻¹ (m - 1) = 1 ∧
      zf_S ζ z⁻¹ m * zf_T ζ z⁻¹ (m - 1) - zf_T ζ z⁻¹ m * zf_S ζ z⁻¹ (m - 1) = -(z ^ m)⁻¹ ∧
      (∀ l : ℂ, l = 1 + w ∨ l = -w → l ^ 2 - l - (z ^ m)⁻¹ = 0) ∧
      zf_S ζ z⁻¹ m * zf_Vc m ζ z y 0 + zf_T ζ z⁻¹ m * zf_Vc m ζ z y 1 =
        (1 + w) * zf_Vc m ζ z y 0 ∧
      zf_S ζ z⁻¹ (m - 1) * zf_Vc m ζ z y 0 + zf_T ζ z⁻¹ (m - 1) * zf_Vc m ζ z y 1 =
        (1 + w) * zf_Vc m ζ z y 1) ∧
    (1 + 2 * w ≠ 0 →
      (zf_Wc m ζ z y 0 = 0 ↔ zf_T ζ z⁻¹ m = 0 ∧ zf_S ζ z⁻¹ m = -w) ∧
      ∃ a : ℕ → ℂ, a 0 = 1 ∧ a ((m - 1) / 2) ≠ 0 ∧
        ∀ x : ℂ, zf_T ζ x m = x * ∑ i ∈ range ((m - 1) / 2 + 1), a i * x ^ i) ∧
    zf_Wc m ζ z y 0 * zf_Wc m ζ⁻¹ z y 0 =
      m * (w + zf_S ζ z⁻¹ m) / ((1 + w) * z * y * (1 + y)) ∧
    (1 + 2 * w ≠ 0 → ∀ y' : ℂ, y' ^ m = -1 - w →
      (zf_Wc m ζ z y 1 = 0 ↔ zf_Wc m ζ⁻¹ z y' 0 = 0)) :=
  ⟨zf_thm245_a hζ hodd hw hz hy, zf_thm245_b hζ hodd hw hz hy,
    fun h ↦ zf_thm245_c hζ hodd hw hz hy h, zf_thm245_d hζ hodd hw hz hy,
    fun h _ hy' ↦ zf_thm245_e hζ hodd hw hz hy h hy'⟩

end Thm245

end MockTheta.Z2

end
