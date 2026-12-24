module

public import MockTheta.M5K01
public import MockTheta.M5K02
public import MockTheta.M5K03
public import MockTheta.M5K04
public import MockTheta.M5K05
public import MockTheta.M5K06
public import MockTheta.M5K07
public import MockTheta.M5K08
public import MockTheta.M5K09
public import MockTheta.M5K10
public import MockTheta.M5K11
public import MockTheta.M5K12
public import QSeries.Modular.ThetaSign
import Mathlib.Tactic

/-!
# v108 Theorem 119 (Observation M16): `m(z)W₁ = W₂m(−1/z)`

`m(z) = C·ϑ(z)/η(z)` is the `6 × 2` matrix of v108 §0 item 1 (the theta form of `𝒜*`, `ℬ*` of
Theorems 116, 117 of v106, with the signs `ε_a` and the fractional powers of `Q` cancelled; the
array `C` is `MockTheta.M5.m5_cAt`), `ϑ_c(z) = Σ_s (−1)^s e(z(70s + c)²/280)`
(`QSeries.Modular.thetaSgn 70 c`), `η` Dedekind's eta function (Mathlib's `ModularForm.eta`),
`W₁ = (2/√5)cos(παα′/10)` and `W₂ = (4/√35)cos(παα′/14)cos(πββ′/10)` the matrices of v99.

The proof is that of v108: the `S`-laws of `ϑ_a` and `η` (`QSeries.Modular.thetaSgn_div_eta_S`:
Poisson summation, Mathlib's `jacobiTheta₂_functional_equation`, and Mathlib's `η(−1/z)`) give
`m(−1/z) = C·S·ϑ(z)/η(z)` with `S[b, k] = (2/√35)cos(πbk/70)`, so the claim follows from the 204
identities `Σ_{j′} C[a,j′,k]W₁[j′,j] = Σ_{a′,b} W₂[a,a′]C[a′,j,b]S[b,k]` in `ℚ(ζ₁₄₀)`, checked by
the kernel modulo `Φ₁₄₀` (`MockTheta.M5.m5_kron00` … `m5_kron51`, polynomial arithmetic on
integer lists, `decide +kernel`). The linear independence of the `ϑ_k` is not needed for this
direction.
-/

@[expose] public section

open Complex
open scoped Real

noncomputable section

namespace MockTheta.M5

open QSeries.Modular

/-- `m(z)_{ij} = Σ_{k<17} C[i, j, 2k+1]·ϑ_{2k+1}(z)/η(z)`. -/
def m5_m (i j : ℕ) (z : ℂ) : ℂ :=
  ∑ k ∈ Finset.range 17, (m5_cAt i j (2 * k + 1) : ℂ) *
    (thetaSgn 70 (2 * k + 1) z / ModularForm.eta z)

/-- `W₁[j′, j] = (2/√5)cos(πα_{j′}α_j/10)` (`α ∈ {3, 1}`, the factor `cos(π/6)` of `β = 1`
included in the normalisation of v99). -/
def m5_W1f (j' j : ℕ) : ℂ := 2 / (Real.sqrt 5 : ℂ) * (Real.cos (π * m5_alc j' * m5_alc j / 10) : ℂ)

/-- `W₂[i, i′] = (4/√35)cos(πα_iα_{i′}/14)cos(πβ_iβ_{i′}/10)`. -/
def m5_W2f (i i' : ℕ) : ℂ :=
  4 / (Real.sqrt 35 : ℂ) * (Real.cos (π * m5_al i * m5_al i' / 14) : ℂ) *
    (Real.cos (π * m5_be i * m5_be i' / 10) : ℂ)

/-- `S[b, k] = (2/√35)cos(π(2b+1)(2k+1)/70)`. -/
def m5_S (b k : ℕ) : ℂ :=
  2 / (Real.sqrt 35 : ℂ) * (Real.cos (π * (2 * b + 1) * (2 * k + 1) / 70) : ℂ)

/-- The matrix `m(z)`. -/
def m5_mat (z : ℂ) : Matrix (Fin 6) (Fin 2) ℂ := Matrix.of fun i j ↦ m5_m i j z

/-- The matrix `W₁` of `k = 1`. -/
def m5_W1 : Matrix (Fin 2) (Fin 2) ℂ := Matrix.of fun j' j ↦ m5_W1f j' j

/-- The matrix `W₂` of `k = 2`. -/
def m5_W2 : Matrix (Fin 6) (Fin 6) ℂ := Matrix.of fun i i' ↦ m5_W2f i i'

/-! ## The constant identities -/

lemma m5_cyEv_flatMap_range (ζ : ℂ) (n : ℕ) (F : ℕ → List (ℤ × ℤ)) :
    cyEv ζ ((List.range n).flatMap F) = ∑ b ∈ Finset.range n, cyEv ζ (F b) := by
  induction n with
  | zero => simp
  | succ n ih => rw [List.range_succ, List.flatMap_append, cyEv_append, ih,
      Finset.sum_range_succ]; simp

lemma m5_cos_arg (x : ℝ) (q : ℤ) (n d : ℝ) (hd : d ≠ 0) (h : (q : ℝ) = n * x * 70 / d) :
    Real.cos (π * q / 70) = Real.cos (π * x * n / d) := by
  congr 1; rw [h]; field_simp

lemma m5_ev_L (i j : ℕ) (c : ℤ) : cyEv zeta140 (m5_L i j c) =
    2 * ∑ j' ∈ Finset.range 2, (m5_cAt i j' c : ℂ) *
      (Real.cos (π * m5_alc j' * m5_alc j / 10) : ℂ) := by
  rw [m5_L, m5_cyEv_flatMap_range, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j' _ ↦ ?_
  rw [cyEv_scale, cyEv_cos140]
  have : Real.cos (π * ((7 * m5_alc j' * m5_alc j : ℤ) : ℝ) / 70) =
      Real.cos (π * m5_alc j' * m5_alc j / 10) := by congr 1; push_cast; ring
  rw [this]; ring

lemma m5_ev_Sb (i' j : ℕ) (c : ℤ) : cyEv zeta140 (m5_Sb i' j c) =
    2 * ∑ b ∈ Finset.range 17, (m5_cAt i' j (2 * b + 1) : ℂ) *
      (Real.cos (π * (2 * b + 1) * c / 70) : ℂ) := by
  rw [m5_Sb, m5_cyEv_flatMap_range, Finset.mul_sum]
  refine Finset.sum_congr rfl fun b _ ↦ ?_
  split_ifs with h
  · rw [h]; simp
  · have hcos : Real.cos (π * (((2 * (b : ℤ) + 1) * c : ℤ) : ℝ) / 70) =
        Real.cos (π * (2 * b + 1) * c / 70) := by congr 1; push_cast; ring
    rw [cyEv_scale, cyEv_cos140, hcos]; push_cast; ring

lemma m5_ev_R (i j : ℕ) (c : ℤ) : cyEv zeta140 (m5_R i j c) =
    8 * ∑ i' ∈ Finset.range 6, (Real.cos (π * m5_al i * m5_al i' / 14) : ℂ) *
      (Real.cos (π * m5_be i * m5_be i' / 10) : ℂ) *
      ∑ b ∈ Finset.range 17, (m5_cAt i' j (2 * b + 1) : ℂ) *
        (Real.cos (π * (2 * b + 1) * c / 70) : ℂ) := by
  rw [m5_R, m5_cyEv_flatMap_range, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i' _ ↦ ?_
  rw [cyEv_mul140, cyEv_mul140, cyEv_cos140, cyEv_cos140, m5_ev_Sb]
  have h1 : Real.cos (π * ((5 * m5_al i * m5_al i' : ℤ) : ℝ) / 70) =
      Real.cos (π * m5_al i * m5_al i' / 14) := by congr 1; push_cast; ring
  have h2 : Real.cos (π * ((7 * m5_be i * m5_be i' : ℤ) : ℝ) / 70) =
      Real.cos (π * m5_be i * m5_be i' / 10) := by congr 1; push_cast; ring
  rw [h1, h2]; ring

lemma m5_checkRow_true {i j : ℕ} (hi : i < 6) (hj : j < 2) : m5_checkRow i j = true := by
  interval_cases i <;> interval_cases j
  exacts [m5_kron00, m5_kron01, m5_kron10, m5_kron11, m5_kron20, m5_kron21, m5_kron30,
    m5_kron31, m5_kron40, m5_kron41, m5_kron50, m5_kron51]

/-- **The 204 identities in `ℚ(ζ₁₄₀)`**: `Σ_{j′} C[i,j′,k]W₁[j′,j] = Σ_{i′,b}
W₂[i,i′]C[i′,j,b]S[b,k]`. -/
theorem m5_const {i j k : ℕ} (hi : i < 6) (hj : j < 2) (hk : k < 17) :
    ∑ j' ∈ Finset.range 2, (m5_cAt i j' (2 * k + 1) : ℂ) * m5_W1f j' j =
      ∑ i' ∈ Finset.range 6, m5_W2f i i' *
        ∑ b ∈ Finset.range 17, (m5_cAt i' j (2 * b + 1) : ℂ) * m5_S b k := by
  have hc : m5_check i j (2 * k + 1) = true := by
    have h := m5_checkRow_true hi hj
    rw [m5_checkRow, List.all_eq_true] at h
    exact_mod_cast h k (List.mem_range.2 hk)
  have h0 := cyEv_eq_zero_of_check zeta140 (n := 140) (by norm_num) zeta140_pow_140
    cyPev_phi140 hc
  rw [m5_poly, cyEv_append, cyEv_scale, cyEv_scale, cyEv_mul140, cyEv_sqrt5, m5_ev_L,
    m5_ev_R] at h0
  set X := ∑ j' ∈ Finset.range 2, (m5_cAt i j' (2 * k + 1) : ℂ) *
    (Real.cos (π * m5_alc j' * m5_alc j / 10) : ℂ) with hX
  set Y := ∑ i' ∈ Finset.range 6, (Real.cos (π * m5_al i * m5_al i' / 14) : ℂ) *
      (Real.cos (π * m5_be i * m5_be i' / 10) : ℂ) *
      ∑ b ∈ Finset.range 17, (m5_cAt i' j (2 * b + 1) : ℂ) *
        (Real.cos (π * (2 * b + 1) * ((2 * (k : ℤ) + 1 : ℤ) : ℝ) / 70) : ℂ) with hY
  set s5 : ℂ := (Real.sqrt 5 : ℂ)
  set s35 : ℂ := (Real.sqrt 35 : ℂ)
  have h5 : s5 * s5 = 5 := by
    rw [← ofReal_mul, Real.mul_self_sqrt (by norm_num)]; norm_num
  have h35 : s35 * s35 = 35 := by
    rw [← ofReal_mul, Real.mul_self_sqrt (by norm_num)]; norm_num
  have h5ne : s5 ≠ 0 := fun h ↦ by rw [h, zero_mul] at h5; norm_num at h5
  have hL : ∑ j' ∈ Finset.range 2, (m5_cAt i j' (2 * k + 1) : ℂ) * m5_W1f j' j = 2 / s5 * X := by
    rw [hX, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j' _ ↦ ?_
    rw [m5_W1f]; ring
  have hR : ∑ i' ∈ Finset.range 6, m5_W2f i i' *
      ∑ b ∈ Finset.range 17, (m5_cAt i' j (2 * b + 1) : ℂ) * m5_S b k = 8 / 35 * Y := by
    rw [hY, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i' _ ↦ ?_
    have hS : ∑ b ∈ Finset.range 17, (m5_cAt i' j (2 * b + 1) : ℂ) * m5_S b k =
        2 / s35 * ∑ b ∈ Finset.range 17, (m5_cAt i' j (2 * b + 1) : ℂ) *
          (Real.cos (π * (2 * b + 1) * ((2 * (k : ℤ) + 1 : ℤ) : ℝ) / 70) : ℂ) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun b _ ↦ ?_
      rw [m5_S]; push_cast; ring
    rw [hS, m5_W2f]
    have hinv : 4 / s35 * (2 / s35) = 8 / 35 := by rw [div_mul_div_comm, h35]; norm_num
    calc _ = (4 / s35 * (2 / s35)) * ((Real.cos (π * m5_al i * m5_al i' / 14) : ℂ) *
          (Real.cos (π * m5_be i * m5_be i' / 10) : ℂ) *
          ∑ b ∈ Finset.range 17, (m5_cAt i' j (2 * b + 1) : ℂ) *
            (Real.cos (π * (2 * b + 1) * ((2 * (k : ℤ) + 1 : ℤ) : ℝ) / 70) : ℂ)) := by ring
      _ = _ := by rw [hinv]
  rw [hL, hR]
  have h0' : 70 * s5 * X = 40 * Y := by
    linear_combination h0
  have hY' : Y = 7 / 4 * s5 * X := by linear_combination -h0' / 40
  have hinv : 2 / s5 = 2 * s5 / 5 := by
    rw [div_eq_div_iff h5ne (by norm_num)]; linear_combination (-2 : ℂ) * h5
  rw [hinv, hY']; ring

/-! ## The transformation of `m` -/

lemma m5_m_neg_inv {i j : ℕ} {z : ℂ} (hz : 0 < z.im) :
    m5_m i j (-1 / z) = ∑ k ∈ Finset.range 17,
      (∑ b ∈ Finset.range 17, (m5_cAt i j (2 * b + 1) : ℂ) * m5_S b k) *
        (thetaSgn 70 (2 * k + 1) z / ModularForm.eta z) := by
  have h70 : (70 : ℕ) = 2 * (2 * 17 + 1) := by norm_num
  rw [m5_m]
  simp_rw [h70]
  have hS : ∀ b : ℕ, thetaSgn (2 * (2 * 17 + 1)) (2 * b + 1) (-1 / z) /
      ModularForm.eta (-1 / z) = ∑ k ∈ Finset.range 17, m5_S b k *
        (thetaSgn (2 * (2 * 17 + 1)) (2 * k + 1) z / ModularForm.eta z) := by
    intro b
    rw [thetaSgn_div_eta_S (M := 17) (a := 2 * b + 1) ⟨b, rfl⟩ hz, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [m5_S, show ((2 * 17 + 1 : ℕ) : ℝ) = 35 by norm_num]
    have : Real.cos (π * ((2 * b + 1 : ℤ) : ℝ) * (2 * k + 1) / (2 * (2 * (17 : ℕ) + 1))) =
        Real.cos (π * (2 * b + 1) * (2 * k + 1) / 70) := by congr 1; push_cast; ring
    rw [this]; ring
  simp_rw [hS, Finset.mul_sum, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun b _ ↦ ?_
  ring

lemma m5_entry {i j : ℕ} (hi : i < 6) (hj : j < 2) {z : ℂ} (hz : 0 < z.im) :
    ∑ j' ∈ Finset.range 2, m5_m i j' z * m5_W1f j' j =
      ∑ i' ∈ Finset.range 6, m5_W2f i i' * m5_m i' j (-1 / z) := by
  set T : ℕ → ℂ := fun k ↦ thetaSgn 70 (2 * k + 1) z / ModularForm.eta z with hT
  calc _ = ∑ k ∈ Finset.range 17,
        (∑ j' ∈ Finset.range 2, (m5_cAt i j' (2 * k + 1) : ℂ) * m5_W1f j' j) * T k := by
        simp only [m5_m, Finset.sum_mul]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun j' _ ↦ ?_
        simp only [hT]; ring
    _ = ∑ k ∈ Finset.range 17, (∑ i' ∈ Finset.range 6, m5_W2f i i' *
          ∑ b ∈ Finset.range 17, (m5_cAt i' j (2 * b + 1) : ℂ) * m5_S b k) * T k :=
        Finset.sum_congr rfl fun k hk ↦ by rw [m5_const hi hj (Finset.mem_range.1 hk)]
    _ = _ := by
        simp only [m5_m_neg_inv hz, Finset.mul_sum, Finset.sum_mul]
        conv_rhs => rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun i' _ ↦
          Finset.sum_congr rfl fun b _ ↦ ?_
        simp only [hT]; ring

/-- **Theorem 119** (v108; Observation M16): `m(z)·W₁ = W₂·m(−1/z)` for all `z` in the upper
half plane.

Scope: `m(z) = C·ϑ(z)/η(z)` (`m5_mat`), the theta form of v108 §0 item 1:
`m_{a,(3,1)} = −ε_a e((Q₁(3,1) − Q₂(a))z)𝒜*_a`, `m_{a,(1,1)} = −ε_a e((Q₁(1,1) + 1 − Q₂(a))z)ℬ*_a`,
with `(Q)∞𝒜*`, `(Q)∞ℬ*` the theta series of Theorems 116, 117 of v106 (formalised as identities
of formal series, `theorem116`, `theorem117`) written as `±ϑ_c/η` (array `m5_cAt`; the powers of
`Q` cancel). `ϑ_c(z) = Σ_s (−1)^s e(z(70s + c)²/280)` (`thetaSgn 70 c`), `η = ModularForm.eta`,
`W₁ = (2/√5)cos(παα′/10)`, `W₂ = (4/√35)cos(παα′/14)cos(πββ′/10)` (rows `(5,3), (5,1), (3,3),
(3,1), (1,3), (1,1)`, columns `(3,1), (1,1)`). The two transformation formulas (`ϑ_a` by Poisson
summation, `η` from Mathlib) are proved, and the 204 identities in `ℚ(ζ₁₄₀)` are checked by the
kernel modulo `Φ₁₄₀` (`m5_const`). The `T`-relation `m(z + 1) = D₂m(z)D₁⁻¹` of Observation M16 is
not part of Theorem 119.

[formalises: v108 Theorem 119] -/
theorem theorem119 {z : ℂ} (hz : 0 < z.im) : m5_mat z * m5_W1 = m5_W2 * m5_mat (-1 / z) := by
  ext i j
  rw [Matrix.mul_apply, Matrix.mul_apply]
  simp only [m5_mat, m5_W1, m5_W2, Matrix.of_apply]
  rw [Fin.sum_univ_eq_sum_range (fun j' ↦ m5_m i j' z * m5_W1f j' j) 2,
    Fin.sum_univ_eq_sum_range (fun i' ↦ m5_W2f i i' * m5_m i' j (-1 / z)) 6]
  exact m5_entry i.2 j.2 hz

end MockTheta.M5
