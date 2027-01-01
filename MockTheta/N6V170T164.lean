module

public import MockTheta.N6V170P164
public import Mathlib.NumberTheory.LegendreSymbol.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.RingTheory.RootsOfUnity.Complex
import Mathlib.Tactic

/-!
# v170 Theorem 164 and v169 Observation M46: the limits `ρ(ζ) = Λ₂/Λ₀` at roots of even order

From Lemma P164: the second row of `T p₀ = φ p₀` is `e_{N+1} Λ₀ = −(D_{N+1} + 1/φ) Λ₂`.
(i) For `5 ∤ N`, `e_{N+1}` is a root of unity and `D_{N+1} ∈ {0, 1}`, so `ρ = Λ₂/Λ₀` is explicit.
(ii) For `5 | N`, `e_{N+1} = 0`, `δ = D_{N+1} = ζ^{N/10} + ζ^{−N/10} ∈ {φ, −1/φ}`, and the two
eigenvector relations of Lemma P164 (b) force `D_N = 0` and the vanishing of `Λ₂` or `Λ₀`.
With `T J 𝑴 = J` (`J = diag(−1, 1)`, v170 §2 Remark 2), the monodromy `𝑴` of v169 is diagonal.
-/

@[expose] public section

open Finset Matrix Complex

namespace MockTheta.N6

open MockTheta.RK

section General

variable {F : Type*} [Field F] {ζ x φ : F} {M : ℕ}
variable (hM : 0 < M) (hζ : IsPrimitiveRoot ζ (2 * M)) (hφ : φ ^ 2 = φ + 1)
  (hx : x ^ (2 * M) * φ = 1)

omit hM hζ hx in
include hφ in
lemma n6_v170_phi_inv (hφ0 : φ ≠ 0) : φ⁻¹ = φ - 1 := by
  field_simp; linear_combination -hφ

include hM hζ hφ hx in
/-- The second row of `T p₀ = φ p₀`: `e_{N+1} Λ₀ = −(D_{N+1} + 1/φ) Λ₂`. -/
lemma n6_v170_row2 :
    n6_v170_e ζ (2 * M + 1) * rk_lam163 ζ x (2 * M) 0 =
      -(n6_v170_D ζ (2 * M + 1) + φ⁻¹) * rk_lam163 ζ x (2 * M) 1 := by
  have h := congrFun (n6_v170_T_fix hM hζ hφ hx) 1
  rw [n6_v170_T_eq hζ] at h
  simp only [mulVec, dotProduct, Fin.isValue, of_apply, cons_val', cons_val_fin_one,
    cons_val_one, Fin.sum_univ_two, cons_val_zero, mul_neg, Nat.succ_eq_add_one, Nat.reduceAdd,
    Pi.smul_apply, smul_eq_mul] at h
  have he := (n6_v170_T_eig hM hζ hφ hx).2.2
  rw [n6_v170_phi_inv hφ (rk_phi163_ne hx)]
  rw [he] at h
  linear_combination -h

include hM hζ hφ hx in
lemma n6_v170_v_ne :
    ¬ (rk_lam163 ζ x (2 * M) 0 = 0 ∧ rk_lam163 ζ x (2 * M) 1 = 0) := by
  rintro ⟨h0, h1⟩
  apply rk_v163_ne hM hζ hφ hx
  ext i; fin_cases i <;> simp [h0, h1]

include hM hζ hφ hx in
/-- Theorem 164 (i), general form: if `e_{N+1} ≠ 0` and `D_{N+1} + 1/φ ≠ 0` then
`Λ₀ Λ₂ ≠ 0` and `ρ = Λ₂/Λ₀ = −e_{N+1}/(D_{N+1} + 1/φ)`. -/
lemma n6_v170_rho (he : n6_v170_e ζ (2 * M + 1) ≠ 0)
    (hd : n6_v170_D ζ (2 * M + 1) + φ⁻¹ ≠ 0) :
    rk_lam163 ζ x (2 * M) 0 ≠ 0 ∧ rk_lam163 ζ x (2 * M) 1 ≠ 0 ∧
      rk_lam163 ζ x (2 * M) 1 / rk_lam163 ζ x (2 * M) 0 =
        -n6_v170_e ζ (2 * M + 1) / (n6_v170_D ζ (2 * M + 1) + φ⁻¹) := by
  have h := n6_v170_row2 hM hζ hφ hx
  have hv := n6_v170_v_ne hM hζ hφ hx
  have h0 : rk_lam163 ζ x (2 * M) 0 ≠ 0 := by
    intro h0
    rw [h0, mul_zero] at h
    exact hv ⟨h0, (mul_eq_zero.1 h.symm).resolve_left (neg_ne_zero.2 hd)⟩
  have h1 : rk_lam163 ζ x (2 * M) 1 ≠ 0 := by
    intro h1
    rw [h1, mul_zero] at h
    exact hv ⟨(mul_eq_zero.1 h).resolve_left he, h1⟩
  refine ⟨h0, h1, ?_⟩
  rw [div_eq_div_iff h0 hd]
  linear_combination h

/-- `A_k J S_k = −J` with `J = diag(−1, 1)` and `S_k` the step matrix of v169; hence
`T J 𝑴 = J` for `N` even (v170 §2 Remark 2, `T = J 𝑴⁻¹ J`). -/
lemma n6_v170_SJM (hz : ζ ≠ 0) (n : ℕ) :
    n6_v170_S ζ n * !![-1, 0; 0, 1] * rk_M163 ζ n = (-1 : F) ^ n • !![-1, 0; 0, 1] := by
  induction n with
  | zero => simp [n6_v170_S, rk_M163]
  | succ n ih =>
    have hA : n6_v170_A ζ n * !![-1, 0; 0, 1] * rk_S163 ζ n = -!![(-1 : F), 0; 0, 1] := by
      have : ζ ^ (n + 1) * (ζ ^ (n + 1))⁻¹ = 1 := mul_inv_cancel₀ (pow_ne_zero _ hz)
      ext i j; fin_cases i <;> fin_cases j <;>
        simp [n6_v170_A, rk_S163, Matrix.mul_apply, Fin.sum_univ_two, this]
    rw [n6_v170_S, rk_M163, show n6_v170_S ζ n * n6_v170_A ζ n * !![-1, 0; 0, 1] *
      (rk_S163 ζ n * rk_M163 ζ n) = n6_v170_S ζ n * (n6_v170_A ζ n * !![-1, 0; 0, 1] *
        rk_S163 ζ n) * rk_M163 ζ n by simp only [Matrix.mul_assoc], hA, Matrix.mul_neg,
      Matrix.neg_mul, ih, pow_succ]
    ext i j; fin_cases i <;> fin_cases j <;> simp

include hM hζ in
/-- `δ = ζ^{N/10} + ζ^{−N/10}` is a root of `t² − t − 1` for `N = 10m`. -/
lemma n6_v170_delta_sq (m : ℕ) (hm : 2 * M = 10 * m) :
    (ζ ^ m + (ζ ^ m)⁻¹) ^ 2 = (ζ ^ m + (ζ ^ m)⁻¹) + 1 := by
  have hm0 : m ≠ 0 := by omega
  have hw : IsPrimitiveRoot (ζ ^ m) 10 := by
    have := hζ.pow_of_dvd hm0 ⟨10, by omega⟩
    rwa [hm, Nat.mul_div_cancel 10 (by omega)] at this
  have hw5 : (ζ ^ m) ^ 5 = -1 := rk_zetaM163 (M := 5) (by norm_num) hw
  have hw1 : ζ ^ m + 1 ≠ 0 := by
    intro h
    have h2 : (ζ ^ m) ^ 2 = 1 := by rw [eq_neg_of_add_eq_zero_left h]; norm_num
    exact hw.pow_ne_one_of_pos_of_lt (by norm_num) (by norm_num) h2
  have hz : ζ ^ m ≠ 0 := pow_ne_zero _ (rk_zeta163_ne hM hζ)
  have hphi : (ζ ^ m) ^ 4 - (ζ ^ m) ^ 3 + (ζ ^ m) ^ 2 - ζ ^ m + 1 = 0 := by
    have : (ζ ^ m + 1) * ((ζ ^ m) ^ 4 - (ζ ^ m) ^ 3 + (ζ ^ m) ^ 2 - ζ ^ m + 1) = 0 := by
      linear_combination hw5
    exact (mul_eq_zero.1 this).resolve_left hw1
  field_simp
  linear_combination hphi

include hM hζ hφ hx in
/-- Case `δ = φ` (Theorem 164 (ii)): `Λ₂ = 0`, `Λ₀ ≠ 0`, and `D_N(ζ⁻¹) = 0`. -/
lemma n6_v170_caseA (h5 : (5 : F) ≠ 0) (m : ℕ) (hm : 2 * M = 10 * m)
    (hδ : ζ ^ m + (ζ ^ m)⁻¹ = φ) :
    rk_lam163 ζ x (2 * M) 1 = 0 ∧ rk_lam163 ζ x (2 * M) 0 ≠ 0 ∧
      n6_v170_D ζ⁻¹ (2 * M) = 0 := by
  obtain ⟨hD, he⟩ := n6_v170_c0 hM hζ m hm
  have heN := (n6_v170_T_eig hM hζ hφ hx).2.2
  have h := congrFun (n6_v170_T_fix hM hζ hφ hx) 1
  rw [n6_v170_T_eq hζ] at h
  simp only [mulVec, dotProduct, hD, hδ, he, heN, Fin.isValue, of_apply, cons_val',
    cons_val_fin_one, cons_val_one, Fin.sum_univ_two, cons_val_zero, mul_neg, zero_mul, neg_zero,
    zero_add, Nat.succ_eq_add_one, Nat.reduceAdd, Pi.smul_apply, smul_eq_mul,
    mul_eq_mul_right_iff] at h
  have h12 : 1 - 2 * φ ≠ 0 := by
    intro h0
    exact h5 (by linear_combination (1 - 2 * φ) * h0 - 4 * hφ)
  have h1 : rk_lam163 ζ x (2 * M) 1 = 0 :=
    h.resolve_left fun h' ↦ h12 (by linear_combination h')
  have h0 : rk_lam163 ζ x (2 * M) 0 ≠ 0 := fun h0 ↦ n6_v170_v_ne hM hζ hφ hx ⟨h0, h1⟩
  refine ⟨h1, h0, ?_⟩
  have g := congrFun (n6_v170_T_inv_fix hM hζ hφ hx) 0
  rw [n6_v170_T_eq hζ.inv] at g
  simp [mulVec, dotProduct, Fin.sum_univ_two, h1] at g
  exact g.resolve_right h0

include hM hζ hφ hx in
/-- Case `δ = 1 − φ = −1/φ` (Theorem 164 (ii)): `Λ₀ = 0`, `Λ₂ ≠ 0`, and `D_N(ζ) = 0`. -/
lemma n6_v170_caseB (h5 : (5 : F) ≠ 0) (m : ℕ) (hm : 2 * M = 10 * m)
    (hδ : ζ ^ m + (ζ ^ m)⁻¹ = 1 - φ) :
    rk_lam163 ζ x (2 * M) 0 = 0 ∧ rk_lam163 ζ x (2 * M) 1 ≠ 0 ∧
      n6_v170_D ζ (2 * M) = 0 := by
  have hφ0 := rk_phi163_ne hx
  obtain ⟨hD', he'⟩ := n6_v170_c0 hM hζ.inv m hm
  have hδ' : ζ⁻¹ ^ m + (ζ⁻¹ ^ m)⁻¹ = 1 - φ := by rw [inv_pow, inv_inv, add_comm, hδ]
  have heN' := (n6_v170_T_eig hM hζ.inv hφ hx).2.2
  have g := congrFun (n6_v170_T_inv_fix hM hζ hφ hx) 1
  rw [n6_v170_T_eq hζ.inv] at g
  simp only [mulVec, dotProduct, hD', inv_pow, inv_inv, he', heN', Fin.isValue, of_apply,
    cons_val', cons_val_fin_one, cons_val_one, Fin.sum_univ_two, cons_val_zero, zero_mul, zero_add,
    Nat.succ_eq_add_one, Nat.reduceAdd, Pi.smul_apply, smul_eq_mul, neg_mul] at g
  have h2 : φ + φ⁻¹ ≠ 0 := by
    rw [n6_v170_phi_inv hφ hφ0]
    intro h0
    exact h5 (by linear_combination (2 * φ - 1) * h0 - 4 * hφ)
  have hδ'' : (ζ ^ m)⁻¹ + ζ ^ m = 1 - φ := by rw [add_comm]; exact hδ
  have h0 : rk_lam163 ζ x (2 * M) 0 = 0 :=
    (mul_eq_zero.1 (by linear_combination g + rk_lam163 ζ x (2 * M) 0 * hδ'' :
      (φ + φ⁻¹) * rk_lam163 ζ x (2 * M) 0 = 0)).resolve_left h2
  have h1 : rk_lam163 ζ x (2 * M) 1 ≠ 0 := fun h1 ↦ n6_v170_v_ne hM hζ hφ hx ⟨h0, h1⟩
  refine ⟨h0, h1, ?_⟩
  have f := congrFun (n6_v170_T_fix hM hζ hφ hx) 0
  rw [n6_v170_T_eq hζ] at f
  simp [mulVec, dotProduct, Fin.sum_univ_two, h0] at f
  exact f.resolve_right h1

include hM hζ hφ hx in
/-- Theorem 164 (ii), general form: for `N = 10m`, `T = diag(δ, 1 − δ)` with
`δ = ζ^m + ζ^{−m} ∈ {φ, 1 − φ}`; `Λ₂ = 0 ≠ Λ₀` if `δ = φ`, `Λ₀ = 0 ≠ Λ₂` if `δ = 1 − φ`;
the monodromy `𝑴` of v169 is diagonal. -/
lemma n6_v170_div5 (h5 : (5 : F) ≠ 0) (m : ℕ) (hm : 2 * M = 10 * m) :
    let δ := ζ ^ m + (ζ ^ m)⁻¹
    (δ = φ ∨ δ = 1 - φ) ∧ n6_v170_S ζ (2 * M) = !![δ, 0; 0, 1 - δ] ∧
      (δ = φ → rk_lam163 ζ x (2 * M) 1 = 0 ∧ rk_lam163 ζ x (2 * M) 0 ≠ 0) ∧
      (δ = 1 - φ → rk_lam163 ζ x (2 * M) 0 = 0 ∧ rk_lam163 ζ x (2 * M) 1 ≠ 0) ∧
      rk_M163 ζ (2 * M) 0 1 = 0 ∧ rk_M163 ζ (2 * M) 1 0 = 0 := by
  intro δ
  have hφ0 := rk_phi163_ne hx
  have hroot : δ = φ ∨ δ = 1 - φ := by
    have h := n6_v170_delta_sq hM hζ m hm
    have : (δ - φ) * (δ - (1 - φ)) = 0 := by linear_combination h - hφ
    rcases mul_eq_zero.1 this with h | h
    · exact Or.inl (sub_eq_zero.1 h)
    · exact Or.inr (sub_eq_zero.1 h)
  have hDN : n6_v170_D ζ (2 * M) = 0 := by
    rcases hroot with h | h
    · have hδ' : ζ⁻¹ ^ m + (ζ⁻¹ ^ m)⁻¹ = φ := by rw [inv_pow, inv_inv, add_comm]; exact h
      have := (n6_v170_caseA hM hζ.inv hφ hx h5 m hm hδ').2.2
      rwa [inv_inv] at this
    · exact (n6_v170_caseB hM hζ hφ hx h5 m hm h).2.2
  obtain ⟨hD, he⟩ := n6_v170_c0 hM hζ m hm
  have heN := (n6_v170_T_eig hM hζ hφ hx).2.2
  have hT : n6_v170_S ζ (2 * M) = !![δ, 0; 0, 1 - δ] := by
    rw [n6_v170_T_eq hζ, hD, he, hDN, heN, hD]
  have h1φ : 1 - φ ≠ 0 := fun h0 ↦ one_ne_zero (by linear_combination -hφ - φ * h0 : (1 : F) = 0)
  have hd0 : δ ≠ 0 := by
    rcases hroot with h | h <;> rw [h]
    · exact hφ0
    · exact h1φ
  have hd1 : 1 - δ ≠ 0 := by
    rcases hroot with h | h <;> rw [h]
    · exact h1φ
    · intro h0; exact hφ0 (by linear_combination h0)
  have hJ := n6_v170_SJM (rk_zeta163_ne hM hζ) (2 * M)
  rw [hT, pow_mul, neg_one_sq, one_pow, one_smul] at hJ
  have e01 := congrFun (congrFun hJ 0) 1
  have e10 := congrFun (congrFun hJ 1) 0
  simp [Matrix.mul_apply, Fin.sum_univ_two] at e01 e10
  refine ⟨hroot, hT, fun h ↦ (n6_v170_caseA hM hζ hφ hx h5 m hm h).1.symm ▸
    ⟨rfl, (n6_v170_caseA hM hζ hφ hx h5 m hm h).2.1⟩,
    fun h ↦ ⟨(n6_v170_caseB hM hζ hφ hx h5 m hm h).1, (n6_v170_caseB hM hζ hφ hx h5 m hm h).2.1⟩,
    ?_, ?_⟩
  · exact e01.resolve_left hd0
  · exact e10.resolve_left hd1

end General

/-- `5` is prime (a local instance for `legendreSym 5`). -/
theorem n6_v170_fact5 : Fact (Nat.Prime 5) := ⟨Nat.prime_five⟩

attribute [local instance] n6_v170_fact5

/-- The Legendre symbol `(a/5)`. -/
lemma n6_v170_leg (a : ℤ) : (a % 5 = 1 ∨ a % 5 = 4 → legendreSym 5 a = 1) ∧
    (a % 5 = 2 ∨ a % 5 = 3 → legendreSym 5 a = -1) := by
  rw [legendreSym.mod 5 a]
  push_cast
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩ <;> rcases h with h | h <;> rw [h]
  · rw [legendreSym.eq_one_iff _ (by decide)]; decide
  · rw [legendreSym.eq_one_iff _ (by decide)]; decide
  · rw [legendreSym.eq_neg_one_iff]; decide
  · rw [legendreSym.eq_neg_one_iff]; decide

/-- If `ρ = −φ^{−χ} u` with `|u| = 1`, `u^N = 1`, then `|ρ| = φ^{−χ}` and `(ρ φ^χ)^N = 1`. -/
lemma n6_v170_normroot (N : ℕ) (χ : ℤ) (u ρ : ℂ) (hu : ‖u‖ = 1) (hu2 : u ^ (2 * N) = 1)
    (hρ : ρ = -(Real.goldenRatio : ℂ) ^ (-χ) * u) :
    ‖ρ‖ = Real.goldenRatio ^ (-χ) ∧ (ρ * (Real.goldenRatio : ℂ) ^ χ) ^ (2 * N) = 1 := by
  have hg := Real.goldenRatio_pos
  have hg0 : (Real.goldenRatio : ℂ) ≠ 0 := by exact_mod_cast hg.ne'
  refine ⟨?_, ?_⟩
  · rw [hρ, norm_mul, norm_neg, norm_zpow, Complex.norm_of_nonneg hg.le, hu, mul_one]
  · have : ρ * (Real.goldenRatio : ℂ) ^ χ = -u := by
      rw [hρ, zpow_neg, neg_mul, neg_mul, mul_comm _ u, mul_assoc,
        inv_mul_cancel₀ (zpow_ne_zero _ hg0), mul_one]
    rw [this, neg_pow, hu2, pow_mul, neg_one_sq, one_pow, mul_one]

/-- `2 cos(πh/5)` for odd `h` prime to `5`: `φ` for `h ≡ ±1`, `1 − φ = −1/φ` for `h ≡ ±2 mod 5`. -/
lemma n6_v170_two_cos (h : ℕ) (hodd : h % 2 = 1) :
    ((h % 5 = 1 ∨ h % 5 = 4) → 2 * Real.cos (Real.pi * h / 5) = Real.goldenRatio) ∧
    ((h % 5 = 2 ∨ h % 5 = 3) → 2 * Real.cos (Real.pi * h / 5) = 1 - Real.goldenRatio) := by
  obtain ⟨k, r, hr, rfl⟩ : ∃ k r, r < 10 ∧ h = r + 10 * k :=
    ⟨h / 10, h % 10, Nat.mod_lt _ (by norm_num), by omega⟩
  have hred : Real.cos (Real.pi * ((r + 10 * k : ℕ) : ℝ) / 5) = Real.cos (Real.pi * r / 5) := by
    rw [show Real.pi * ((r + 10 * k : ℕ) : ℝ) / 5 = Real.pi * r / 5 + k * (2 * Real.pi) by
      push_cast; ring]
    exact Real.cos_add_nat_mul_two_pi _ k
  rw [hred]
  have c1 : Real.cos (Real.pi / 5) = (1 + √5) / 4 := Real.cos_pi_div_five
  have s5 : √5 ^ 2 = 5 := Real.sq_sqrt (by norm_num)
  have g1 : 2 * Real.cos (Real.pi / 5) = Real.goldenRatio := by
    rw [c1, Real.goldenRatio]; ring
  have g3 : 2 * Real.cos (3 * Real.pi / 5) = 1 - Real.goldenRatio := by
    rw [show 3 * Real.pi / 5 = Real.pi - 2 * (Real.pi / 5) by ring, Real.cos_pi_sub,
      Real.cos_two_mul, c1, Real.goldenRatio]
    linear_combination (-1 / 4 : ℝ) * s5
  have key1 : r = 1 ∨ r = 9 → 2 * Real.cos (Real.pi * r / 5) = Real.goldenRatio := by
    rintro (rfl | rfl)
    · rw [← g1]; norm_num
    · rw [← g1, show Real.pi * ((9 : ℕ) : ℝ) / 5 = 2 * Real.pi - Real.pi / 5 by push_cast; ring,
        Real.cos_two_pi_sub]
  have key2 : r = 3 ∨ r = 7 → 2 * Real.cos (Real.pi * r / 5) = 1 - Real.goldenRatio := by
    rintro (rfl | rfl)
    · rw [← g3]; push_cast; ring_nf
    · rw [← g3, show Real.pi * ((7 : ℕ) : ℝ) / 5 = 2 * Real.pi - 3 * Real.pi / 5 by
        push_cast; ring, Real.cos_two_pi_sub]
  exact ⟨fun h ↦ key1 (by omega), fun h ↦ key2 (by omega)⟩

/-- `ζ^{N/10} + ζ^{−N/10} = 2 cos(πh/5)` for `ζ = e(h/N)`, `N = 10m`. -/
lemma n6_v170_exp_delta (M h m : ℕ) (hm : 2 * M = 10 * m) (hm0 : 0 < m) :
    (Complex.exp (2 * (Real.pi : ℂ) * Complex.I * ((h : ℂ) / ((2 * M : ℕ) : ℂ)))) ^ m +
      ((Complex.exp (2 * (Real.pi : ℂ) * Complex.I * ((h : ℂ) / ((2 * M : ℕ) : ℂ)))) ^ m)⁻¹ =
      ((2 * Real.cos (Real.pi * h / 5) : ℝ) : ℂ) := by
  have hz : (Complex.exp (2 * (Real.pi : ℂ) * Complex.I * ((h : ℂ) / ((2 * M : ℕ) : ℂ)))) ^ m =
      Complex.exp (((Real.pi * h / 5 : ℝ) : ℂ) * Complex.I) := by
    rw [← Complex.exp_nat_mul]
    congr 1
    rw [hm]
    have : (m : ℂ) ≠ 0 := by exact_mod_cast hm0.ne'
    push_cast
    field_simp
    ring
  rw [hz, ← Complex.exp_neg, Complex.ofReal_mul, Complex.ofReal_ofNat, Complex.ofReal_cos,
    Complex.two_cos, neg_mul]

/-- **Theorem 164 (i)** (v170).

[formalises: v170 Theorem 164 (i)]

Scope: `ζ ∈ ℂ` a primitive root of unity of even order `N = 2M` with `5 ∤ N`, `φ = (1 + √5)/2`,
`x = φ^{−1/N}`, `Λ₀ = λ₀`, `Λ₂ = λ₁` the finite sums of v169 (`rk_lam163`); `ρ(ζ)` is taken as
`Λ₂/Λ₀`, its definition in the notation of v170 (that it is the limit of `f₁/f₀` is v169
Theorem 162 with v168 Theorem 161, not used and not formalised). The claims: `Λ₀, Λ₂ ≠ 0` (the
remark in the proof), `ρ = −e_{N+1}/(D_{N+1} + 1/φ)`, the four closed forms written with
`N = 10m + r` (`ζ^{(N−2)/10} = ζ^m`, `ζ^{−(N+1)/5} = (ζ^{2m+1})⁻¹`, `ζ^{(N−1)/5} = ζ^{2m+1}`,
`ζ^{−(N+2)/10} = (ζ^{m+1})⁻¹`), `|ρ| = φ^{−(N/5)}` with `(N/5) = legendreSym 5 N`, and
`ρ φ^{(N/5)}` an `N`-th root of unity, as `(ρ φ^{(N/5)})^N = 1`. -/
theorem n6_v170_theorem164_i (M : ℕ) (hM : 0 < M) (ζ : ℂ) (hζ : IsPrimitiveRoot ζ (2 * M))
    (h5 : ¬ 5 ∣ 2 * M) :
    let φ : ℂ := Real.goldenRatio
    let x : ℂ := ((Real.goldenRatio ^ (-1 / (2 * M : ℝ)) : ℝ) : ℂ)
    let ρ := rk_lam163 ζ x (2 * M) 1 / rk_lam163 ζ x (2 * M) 0
    let χ := legendreSym 5 ((2 * M : ℕ) : ℤ)
    rk_lam163 ζ x (2 * M) 0 ≠ 0 ∧ rk_lam163 ζ x (2 * M) 1 ≠ 0 ∧
    ρ = -n6_v170_e ζ (2 * M + 1) / (n6_v170_D ζ (2 * M + 1) + φ⁻¹) ∧
    (∀ m, 2 * M = 10 * m + 2 → ρ = -φ * ζ ^ m) ∧
    (∀ m, 2 * M = 10 * m + 4 → ρ = -(ζ ^ (2 * m + 1))⁻¹ / φ) ∧
    (∀ m, 2 * M = 10 * m + 6 → ρ = -ζ ^ (2 * m + 1) / φ) ∧
    (∀ m, 2 * M = 10 * m + 8 → ρ = -φ * (ζ ^ (m + 1))⁻¹) ∧
    ‖ρ‖ = Real.goldenRatio ^ (-χ) ∧ (ρ * φ ^ χ) ^ (2 * M) = 1 := by
  intro φ x ρ χ
  obtain ⟨hφ, hx⟩ := rk_P163_C M hM
  have hφ0 : φ ≠ 0 := rk_phi163_ne hx
  have hinv : φ⁻¹ = φ - 1 := n6_v170_phi_inv hφ hφ0
  have hz0 : ζ ≠ 0 := rk_zeta163_ne hM hζ
  have hn1 : ‖ζ‖ = 1 := hζ.norm'_eq_one (by omega)
  have hleg := n6_v170_leg ((2 * M : ℕ) : ℤ)
  have pw : ∀ k, ‖ζ ^ k‖ = 1 ∧ (ζ ^ k) ^ (2 * M) = 1 := fun k ↦
    ⟨by rw [norm_pow, hn1, one_pow], by rw [← pow_mul, mul_comm, pow_mul, hζ.pow_eq_one, one_pow]⟩
  have pwi : ∀ k, ‖(ζ ^ k)⁻¹‖ = 1 ∧ ((ζ ^ k)⁻¹) ^ (2 * M) = 1 := fun k ↦
    ⟨by rw [norm_inv, (pw k).1, inv_one], by rw [inv_pow, (pw k).2, inv_one]⟩
  have gen := fun he hd ↦ n6_v170_rho hM hζ hφ hx (x := x) he hd
  have hr : 2 * M % 10 = 2 ∨ 2 * M % 10 = 4 ∨ 2 * M % 10 = 6 ∨ 2 * M % 10 = 8 := by omega
  rcases hr with hr | hr | hr | hr
  · obtain ⟨hD, he⟩ := n6_v170_c2 hM hζ (2 * M / 10) (by omega)
    obtain ⟨h0, h1, hρ⟩ := gen (by rw [he]; exact pow_ne_zero _ hz0)
      (by rw [hD, zero_add]; exact inv_ne_zero hφ0)
    have hc : ρ = -φ * ζ ^ (2 * M / 10) := by
      change _ / _ = _ at hρ; change _ / _ = _
      rw [hρ, hD, he, zero_add]; field_simp; rfl
    have hχ : χ = -1 := hleg.2 (by push_cast; omega)
    obtain ⟨n1, n2⟩ := pw (2 * M / 10)
    refine ⟨h0, h1, hρ, fun m hm ↦ ?_, fun m hm ↦ by omega, fun m hm ↦ by omega,
      fun m hm ↦ by omega, n6_v170_normroot M χ _ ρ n1 n2 ?_⟩
    · rw [hc, show 2 * M / 10 = m by omega]
    · rw [hc, hχ, neg_neg, zpow_one]
  · obtain ⟨hD, he⟩ := n6_v170_c4 hM hζ (2 * M / 10) (by omega)
    obtain ⟨h0, h1, hρ⟩ := gen (by rw [he]; exact inv_ne_zero (pow_ne_zero _ hz0))
      (by rw [hD, hinv]; simpa using hφ0)
    have hc : ρ = -(ζ ^ (2 * (2 * M / 10) + 1))⁻¹ / φ := by
      change _ / _ = _ at hρ; change _ / _ = _
      rw [hρ, hD, he, hinv]; ring
    have hχ : χ = 1 := hleg.1 (by push_cast; omega)
    obtain ⟨n1, n2⟩ := pwi (2 * (2 * M / 10) + 1)
    refine ⟨h0, h1, hρ, fun m hm ↦ by omega, fun m hm ↦ ?_, fun m hm ↦ by omega,
      fun m hm ↦ by omega, n6_v170_normroot M χ _ ρ n1 n2 ?_⟩
    · rw [hc, show 2 * M / 10 = m by omega]
    · rw [hc, hχ, zpow_neg, zpow_one]; ring
  · obtain ⟨hD, he⟩ := n6_v170_c6 hM hζ (2 * M / 10) (by omega)
    obtain ⟨h0, h1, hρ⟩ := gen (by rw [he]; exact pow_ne_zero _ hz0)
      (by rw [hD, hinv]; simpa using hφ0)
    have hc : ρ = -ζ ^ (2 * (2 * M / 10) + 1) / φ := by
      change _ / _ = _ at hρ; change _ / _ = _
      rw [hρ, hD, he, hinv]; ring
    have hχ : χ = 1 := hleg.1 (by push_cast; omega)
    obtain ⟨n1, n2⟩ := pw (2 * (2 * M / 10) + 1)
    refine ⟨h0, h1, hρ, fun m hm ↦ by omega, fun m hm ↦ by omega, fun m hm ↦ ?_,
      fun m hm ↦ by omega, n6_v170_normroot M χ _ ρ n1 n2 ?_⟩
    · rw [hc, show 2 * M / 10 = m by omega]
    · rw [hc, hχ, zpow_neg, zpow_one]; ring
  · obtain ⟨hD, he⟩ := n6_v170_c8 hM hζ (2 * M / 10) (by omega)
    obtain ⟨h0, h1, hρ⟩ := gen (by rw [he]; exact inv_ne_zero (pow_ne_zero _ hz0))
      (by rw [hD, zero_add]; exact inv_ne_zero hφ0)
    have hc : ρ = -φ * (ζ ^ (2 * M / 10 + 1))⁻¹ := by
      change _ / _ = _ at hρ; change _ / _ = _
      rw [hρ, hD, he, zero_add]; field_simp; rfl
    have hχ : χ = -1 := hleg.2 (by push_cast; omega)
    obtain ⟨n1, n2⟩ := pwi (2 * M / 10 + 1)
    refine ⟨h0, h1, hρ, fun m hm ↦ by omega, fun m hm ↦ by omega, fun m hm ↦ by omega,
      fun m hm ↦ ?_, n6_v170_normroot M χ _ ρ n1 n2 ?_⟩
    · rw [hc, show 2 * M / 10 = m by omega]
    · rw [hc, hχ, neg_neg, zpow_one]

/-- The primitive root `e(h/N)` and the parity facts of `h`. -/
lemma n6_v170_exp_prim (M h : ℕ) (hM : 0 < M) (hh : h.Coprime (2 * M)) :
    IsPrimitiveRoot (Complex.exp (2 * (Real.pi : ℂ) * Complex.I * ((h : ℂ) / ((2 * M : ℕ) : ℂ))))
      (2 * M) ∧ h % 2 = 1 := by
  refine ⟨Complex.isPrimitiveRoot_exp_of_coprime h (2 * M) (by omega) hh, ?_⟩
  by_contra h2
  have : 2 ∣ Nat.gcd h (2 * M) := Nat.dvd_gcd (by omega) (dvd_mul_right 2 M)
  rw [hh.gcd_eq_one] at this
  omega

lemma n6_v170_not_five (M h : ℕ) (h5 : 5 ∣ 2 * M) (hh : h.Coprime (2 * M)) : h % 5 ≠ 0 := by
  intro h0
  have : 5 ∣ Nat.gcd h (2 * M) := Nat.dvd_gcd (by omega) h5
  rw [hh.gcd_eq_one] at this
  omega

/-- **Theorem 164 (ii)** (v170).

[formalises: v170 Theorem 164 (ii)]

Scope: `N = 2M` with `5 ∣ N`, `ζ = e(h/N) = exp(2πih/N)` with `h` prime to `N` (every primitive
`N`-th root of unity in `ℂ` has this form, `Complex.isPrimitiveRoot_iff`), `φ`, `x`, `Λ₀ = λ₀`,
`Λ₂ = λ₁` as in `n6_v170_lemmaP164`, `δ = 2cos(πh/5)`. The claims: `δ = ζ^{N/10} + ζ^{−N/10}`
(as `ζ^m + (ζ^m)⁻¹` for `N = 10m`), `T(ζ) = diag(δ, 1 − δ)`; for `h ≡ ±1 mod 5`, `δ = φ` and
`Λ₂ = 0` (and `Λ₀ ≠ 0`, from the proof); for `h ≡ ±2 mod 5`, `δ = −1/φ` and `Λ₀ = 0` (and
`Λ₂ ≠ 0`). The closing sentence ("this is Observation M46 of v169, and with Theorem 162 it is
Observation M45 (a) of v168") is commentary: M46 is `n6_v170_observationM46`; M45 is not
formalised here. -/
theorem n6_v170_theorem164_ii (M h : ℕ) (hM : 0 < M) (h5 : 5 ∣ 2 * M)
    (hh : h.Coprime (2 * M)) :
    let ζ : ℂ := Complex.exp (2 * (Real.pi : ℂ) * Complex.I * ((h : ℂ) / ((2 * M : ℕ) : ℂ)))
    let φ : ℂ := Real.goldenRatio
    let x : ℂ := ((Real.goldenRatio ^ (-1 / (2 * M : ℝ)) : ℝ) : ℂ)
    let δ : ℂ := ((2 * Real.cos (Real.pi * h / 5) : ℝ) : ℂ)
    (∀ m, 2 * M = 10 * m → δ = ζ ^ m + (ζ ^ m)⁻¹) ∧
    n6_v170_S ζ (2 * M) = !![δ, 0; 0, 1 - δ] ∧
    ((h % 5 = 1 ∨ h % 5 = 4) →
      δ = φ ∧ rk_lam163 ζ x (2 * M) 1 = 0 ∧ rk_lam163 ζ x (2 * M) 0 ≠ 0) ∧
    ((h % 5 = 2 ∨ h % 5 = 3) →
      δ = -φ⁻¹ ∧ rk_lam163 ζ x (2 * M) 0 = 0 ∧ rk_lam163 ζ x (2 * M) 1 ≠ 0) := by
  intro ζ φ x δ
  obtain ⟨hφ, hx⟩ := rk_P163_C M hM
  have hφ0 : φ ≠ 0 := rk_phi163_ne hx
  obtain ⟨hζ, hodd⟩ := n6_v170_exp_prim M h hM hh
  obtain ⟨m, hm⟩ : ∃ m, 2 * M = 10 * m := ⟨2 * M / 10, by omega⟩
  have hδ : δ = ζ ^ m + (ζ ^ m)⁻¹ := (n6_v170_exp_delta M h m hm (by omega)).symm
  have hδm : ∀ m', 2 * M = 10 * m' → δ = ζ ^ m' + (ζ ^ m')⁻¹ := fun m' hm' ↦ by
    rw [show m' = m by omega]; exact hδ
  obtain ⟨_, hT, hA, hB, _⟩ := n6_v170_div5 hM hζ hφ hx (by norm_num) m hm
  rw [← hδ] at hT hA hB
  have hc := n6_v170_two_cos h hodd
  refine ⟨hδm, hT, fun h1 ↦ ?_, fun h2 ↦ ?_⟩
  · have e1 : δ = φ := by simp only [δ, φ, hc.1 h1]
    exact ⟨e1, hA e1⟩
  · have e2 : δ = 1 - φ := by simp only [δ, φ, hc.2 h2]; push_cast; rfl
    refine ⟨by rw [e2, n6_v170_phi_inv hφ hφ0]; ring, hB e2⟩

/-- **Theorem 164** (v170), whole: (i) and (ii).

[formalises: v170 Theorem 164]

Scope: the conjunction of `n6_v170_theorem164_i` (`5 ∤ N`, any primitive `ζ` of order `N`) and
`n6_v170_theorem164_ii` (`5 ∣ N`, `ζ = e(h/N)`), with their scope notes; `ρ = Λ₂/Λ₀` by
definition. Nothing is assumed: Lemma P164 is `n6_v170_lemmaP164`, proved outright. -/
theorem n6_v170_theorem164 (M : ℕ) (hM : 0 < M) :
    let φ : ℂ := Real.goldenRatio
    let x : ℂ := ((Real.goldenRatio ^ (-1 / (2 * M : ℝ)) : ℝ) : ℂ)
    (∀ ζ : ℂ, IsPrimitiveRoot ζ (2 * M) → ¬ 5 ∣ 2 * M →
      let ρ := rk_lam163 ζ x (2 * M) 1 / rk_lam163 ζ x (2 * M) 0
      let χ := legendreSym 5 ((2 * M : ℕ) : ℤ)
      rk_lam163 ζ x (2 * M) 0 ≠ 0 ∧ rk_lam163 ζ x (2 * M) 1 ≠ 0 ∧
      ρ = -n6_v170_e ζ (2 * M + 1) / (n6_v170_D ζ (2 * M + 1) + φ⁻¹) ∧
      (∀ m, 2 * M = 10 * m + 2 → ρ = -φ * ζ ^ m) ∧
      (∀ m, 2 * M = 10 * m + 4 → ρ = -(ζ ^ (2 * m + 1))⁻¹ / φ) ∧
      (∀ m, 2 * M = 10 * m + 6 → ρ = -ζ ^ (2 * m + 1) / φ) ∧
      (∀ m, 2 * M = 10 * m + 8 → ρ = -φ * (ζ ^ (m + 1))⁻¹) ∧
      ‖ρ‖ = Real.goldenRatio ^ (-χ) ∧ (ρ * φ ^ χ) ^ (2 * M) = 1) ∧
    (∀ h : ℕ, h.Coprime (2 * M) → 5 ∣ 2 * M →
      let ζ : ℂ := Complex.exp (2 * (Real.pi : ℂ) * Complex.I * ((h : ℂ) / ((2 * M : ℕ) : ℂ)))
      let δ : ℂ := ((2 * Real.cos (Real.pi * h / 5) : ℝ) : ℂ)
      (∀ m, 2 * M = 10 * m → δ = ζ ^ m + (ζ ^ m)⁻¹) ∧
      n6_v170_S ζ (2 * M) = !![δ, 0; 0, 1 - δ] ∧
      ((h % 5 = 1 ∨ h % 5 = 4) →
        δ = φ ∧ rk_lam163 ζ x (2 * M) 1 = 0 ∧ rk_lam163 ζ x (2 * M) 0 ≠ 0) ∧
      ((h % 5 = 2 ∨ h % 5 = 3) →
        δ = -φ⁻¹ ∧ rk_lam163 ζ x (2 * M) 0 = 0 ∧ rk_lam163 ζ x (2 * M) 1 ≠ 0)) :=
  ⟨fun ζ hζ h5 ↦ n6_v170_theorem164_i M hM ζ hζ h5,
    fun h hh h5 ↦ n6_v170_theorem164_ii M h hM h5 hh⟩

/-- **Observation M46** (v169).

[formalises: v169 Observation M46]

Scope: `N = 2M`, `φ`, `x`, `Λ₀ = λ₀`, `Λ₂ = λ₁` as in `RK.lemmaP163`, `ρ = Λ₂/Λ₀` (its value;
that it is the limit of `f₁/f₀` is v169 Theorem 162 (i), not used). (a) for `5 ∤ N` and every
primitive `ζ` of order `N`: `|ρ| = φ^{−(N/5)}` (`legendreSym 5 N`) and `(ρ φ^{(N/5)})^N = 1`.
(b) for `5 ∣ N` and `ζ = e(h/N)`, `h` prime to `N`: the monodromy `𝑴(ζ) = S_{N−1} ⋯ S₀` of v169
(`rk_M163`) has both off-diagonal entries `0` (diagonal, so in particular triangular), `Λ₂ = 0`
for `h ≡ ±1 mod 5` and `Λ₀ = 0` for `h ≡ ±2 mod 5`. Proved for all `N`, not only `N ≤ 40`; the
"classical" comparison with Schur's theorem is commentary. -/
theorem n6_v170_observationM46 (M : ℕ) (hM : 0 < M) :
    let φ : ℂ := Real.goldenRatio
    let x : ℂ := ((Real.goldenRatio ^ (-1 / (2 * M : ℝ)) : ℝ) : ℂ)
    (∀ ζ : ℂ, IsPrimitiveRoot ζ (2 * M) → ¬ 5 ∣ 2 * M →
      let ρ := rk_lam163 ζ x (2 * M) 1 / rk_lam163 ζ x (2 * M) 0
      let χ := legendreSym 5 ((2 * M : ℕ) : ℤ)
      ‖ρ‖ = Real.goldenRatio ^ (-χ) ∧ (ρ * φ ^ χ) ^ (2 * M) = 1) ∧
    (∀ h : ℕ, h.Coprime (2 * M) → 5 ∣ 2 * M →
      let ζ : ℂ := Complex.exp (2 * (Real.pi : ℂ) * Complex.I * ((h : ℂ) / ((2 * M : ℕ) : ℂ)))
      rk_M163 ζ (2 * M) 0 1 = 0 ∧ rk_M163 ζ (2 * M) 1 0 = 0 ∧
      ((h % 5 = 1 ∨ h % 5 = 4) → rk_lam163 ζ x (2 * M) 1 = 0) ∧
      ((h % 5 = 2 ∨ h % 5 = 3) → rk_lam163 ζ x (2 * M) 0 = 0)) := by
  intro φ x
  refine ⟨fun ζ hζ h5 ↦ (n6_v170_theorem164_i M hM ζ hζ h5).2.2.2.2.2.2.2,
    fun h hh h5 ↦ ?_⟩
  intro ζ
  obtain ⟨hφ, hx⟩ := rk_P163_C M hM
  obtain ⟨hζ, -⟩ := n6_v170_exp_prim M h hM hh
  obtain ⟨m, hm⟩ : ∃ m, 2 * M = 10 * m := ⟨2 * M / 10, by omega⟩
  obtain ⟨-, -, -, -, h01, h10⟩ := n6_v170_div5 hM hζ hφ hx (by norm_num) m hm
  obtain ⟨-, -, hA, hB⟩ := n6_v170_theorem164_ii M h hM h5 hh
  exact ⟨h01, h10, fun h1 ↦ (hA h1).2.1, fun h2 ↦ (hB h2).2.1⟩

end MockTheta.N6
