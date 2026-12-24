module

public import MockTheta.Z2Schur
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Tactic

/-!
# v234 Lemma P310: Schur's polynomials at a root of unity

At a primitive `m`-th root of unity `ζ`, `m` odd: `S_m(1; ζ) = 1, 0, −(ε² + ε³)` for
`m ≡ ±1, ±2 (mod 5)`, `5 ∣ m` (`ε = ζ^{m/5}`), and `T_m(1; ζ) = ±ζ^k` for `5 ∤ m`, `0` for `5 ∣ m`.
-/

@[expose] public section

open Finset Function
open scoped Real

noncomputable section

namespace MockTheta.Z2

variable {K : Type*} [Field K]

/-- `(ζ; ζ)_j ≠ 0` for `j < m`. -/
lemma zf_qPoch_ne_zero {ζ : K} {m : ℕ} (hζ : IsPrimitiveRoot ζ m) {j : ℕ} (hj : j < m) :
    qPochhammer ζ ζ j ≠ 0 := by
  rw [qPochhammer, prod_ne_zero_iff]
  intro i hi
  rw [← pow_succ']
  exact sub_ne_zero.2 (Ne.symm (hζ.pow_ne_one_of_pos_of_lt (by omega)
    (by rw [mem_range] at hi; omega)))

/-- `[m; c]_ζ = 0` for `0 < c < m`. -/
lemma zf_gb_root {ζ : K} {m : ℕ} (hζ : IsPrimitiveRoot ζ m) {c : ℤ} (h0 : 0 < c)
    (h1 : c < m) : V107.gb ζ m c = 0 := by
  rw [V107.gb]; simp only [h0.le, ite_true]
  set k := c.toNat
  have hk : 0 < k ∧ k < m := by omega
  have h := qChoose_mul_qPochhammer_mul_qPochhammer (q := ζ) (n := m) (k := k) (by omega)
  have hm0 : qPochhammer ζ ζ m = 0 := by
    obtain ⟨j, hj⟩ : ∃ j, m = j + 1 := ⟨m - 1, by omega⟩
    rw [hj, qPochhammer_succ', ← pow_succ', ← hj, hζ.pow_eq_one, sub_self, mul_zero]
  rw [hm0] at h
  rcases mul_eq_zero.1 h with h | h
  · exact (mul_eq_zero.1 h).resolve_right (zf_qPoch_ne_zero hζ hk.2)
  · exact absurd h (zf_qPoch_ne_zero hζ (by omega))

/-- A term of `X_s(m)` at `ζ` vanishes unless its index is `0` or `m`. -/
lemma zf_T_root_zero {ζ : K} {m : ℕ} (hζ : IsPrimitiveRoot ζ m) (s : ℕ) (n : ℤ)
    (h0 : V107.idx s m n ≠ 0) (hm : V107.idx s m n ≠ m) : V107.T ζ s m n = 0 := by
  rw [V107.T]
  rcases lt_trichotomy (V107.idx s m n) 0 with h | h | h
  · rw [V107.gb_of_lt ζ m (Or.inl h), mul_zero]
  · exact absurd h h0
  rcases lt_or_gt_of_ne hm with h' | h'
  · rw [zf_gb_root hζ h h', mul_zero]
  · rw [V107.gb_of_lt ζ m (Or.inr h'), mul_zero]

lemma zf_cS_eq (s : ℕ) (n e : ℤ) (h : n * (5 * n + 1) - 4 * s * n = 2 * e) : V107.cS s n = e := by
  have := V107.cS_two s n
  omega

/-- **Lemma P310**, the values of `S_m(1; ζ)`. -/
lemma zf_S_one_root {ζ : K} {m : ℕ} (hζ : IsPrimitiveRoot ζ m) (hodd : Odd m) :
    (m % 5 = 1 ∨ m % 5 = 4 → zf_S ζ 1 m = 1) ∧ (m % 5 = 2 ∨ m % 5 = 3 → zf_S ζ 1 m = 0) ∧
      (m % 5 = 0 → zf_S ζ 1 m = -(ζ ^ (m / 5 * 2) + ζ ^ (m / 5 * 3))) := by
  have hζ0 : ζ ≠ 0 := hζ.ne_zero (by obtain ⟨d, rfl⟩ := hodd; omega)
  have hS : zf_S ζ 1 m = V107.XS ζ 0 m := (zf_ST_one ζ hζ0 m).1
  have hzp : ∀ a : ℤ, ζ ^ ((m : ℤ) * a) = 1 := fun a ↦ by
    rw [zpow_mul, zpow_natCast, hζ.pow_eq_one, one_zpow]
  obtain ⟨d, rfl⟩ := hodd
  refine ⟨fun h ↦ ?_, fun h ↦ ?_, fun h ↦ ?_⟩
  · rcases h with h | h
    · obtain ⟨l, hl⟩ : ∃ l : ℕ, 2 * d + 1 = 10 * l + 1 := ⟨d / 5, by omega⟩
      rw [hS, V107.XS, finsum_eq_single _ (2 * l : ℤ) fun n hn ↦
        zf_T_root_zero hζ 0 n (by unfold V107.idx; omega) (by unfold V107.idx; omega)]
      have hc : V107.cS 0 (2 * l) = ((2 * d + 1 : ℕ) : ℤ) * l := by
        have hlZ : (2 * d + 1 : ℤ) = 10 * l + 1 := by exact_mod_cast hl
        apply zf_cS_eq; push_cast; linear_combination (-2 * (l : ℤ)) * hlZ
      rw [V107.T, show V107.idx 0 (2 * d + 1) (2 * l) = 0 by unfold V107.idx; omega,
        V107.gb_zero, hc, hzp, Even.neg_one_zpow ⟨l, by ring⟩]
      ring
    · obtain ⟨l, hl⟩ : ∃ l : ℕ, 2 * d + 1 = 10 * l + 9 := ⟨d / 5, by omega⟩
      rw [hS, V107.XS, finsum_eq_single _ (-2 * (l + 1) : ℤ) fun n hn ↦
        zf_T_root_zero hζ 0 n (by unfold V107.idx; omega) (by unfold V107.idx; omega)]
      have hc : V107.cS 0 (-2 * (l + 1)) = ((2 * d + 1 : ℕ) : ℤ) * (l + 1) := by
        have hlZ : (2 * d + 1 : ℤ) = 10 * l + 9 := by exact_mod_cast hl
        apply zf_cS_eq; push_cast; linear_combination (-2 * ((l : ℤ) + 1)) * hlZ
      rw [V107.T, show V107.idx 0 (2 * d + 1) (-2 * (l + 1)) = (2 * d + 1 : ℕ) by
          unfold V107.idx; omega, V107.gb_self, hc, hzp,
        Even.neg_one_zpow ⟨-(l + 1 : ℤ), by ring⟩]
      ring
  · rw [hS, V107.XS, finsum_eq_zero_of_forall_eq_zero fun n ↦
      zf_T_root_zero hζ 0 n (by unfold V107.idx; omega) (by unfold V107.idx; omega)]
  · obtain ⟨l, hl⟩ : ∃ l : ℕ, 2 * d + 1 = 10 * l + 5 := ⟨d / 5, by omega⟩
    have hsupp : support (V107.T ζ 0 (2 * d + 1)) ⊆ (({(2 * l + 1 : ℤ), -(2 * (l : ℤ) + 1)} :
        Finset ℤ) : Set ℤ) := fun n hn ↦ by
      by_contra hc
      simp only [coe_insert, coe_singleton, Set.mem_insert_iff, Set.mem_singleton_iff,
        not_or] at hc
      exact hn (zf_T_root_zero hζ 0 n (by unfold V107.idx; omega) (by unfold V107.idx; omega))
    rw [hS, V107.XS, finsum_eq_sum_of_support_subset _ hsupp,
      sum_pair (by omega), V107.T, V107.T,
      show V107.idx 0 (2 * d + 1) (2 * l + 1) = 0 by unfold V107.idx; omega,
      show V107.idx 0 (2 * d + 1) (-(2 * (l : ℤ) + 1)) = (2 * d + 1 : ℕ) by unfold V107.idx; omega,
      V107.gb_zero, V107.gb_self,
      zf_cS_eq 0 (2 * l + 1) ((2 * l + 1) * (5 * l + 3)) (by ring),
      zf_cS_eq 0 (-(2 * (l : ℤ) + 1)) ((2 * l + 1) * (5 * l + 2)) (by ring),
      Odd.neg_one_zpow ⟨l, rfl⟩, Odd.neg_one_zpow ⟨-l - 1, by ring⟩,
      show (2 * d + 1) / 5 = 2 * l + 1 by omega]
    have hε : (ζ ^ (2 * l + 1)) ^ 5 = 1 := by
      rw [← pow_mul, show (2 * l + 1) * 5 = 2 * d + 1 by omega, hζ.pow_eq_one]
    have e1 : ζ ^ ((2 * l + 1 : ℤ) * (5 * l + 3)) = ζ ^ ((2 * l + 1) * 3) := by
      rw [show ((2 * l + 1 : ℤ) * (5 * l + 3)) = (((2 * l + 1) * 5 * l + (2 * l + 1) * 3 : ℕ) : ℤ)
        by push_cast; ring, zpow_natCast, pow_add, mul_assoc (2 * l + 1) 5 l, pow_mul, pow_mul,
        hε, one_pow, one_mul]
    have e2 : ζ ^ ((2 * l + 1 : ℤ) * (5 * l + 2)) = ζ ^ ((2 * l + 1) * 2) := by
      rw [show ((2 * l + 1 : ℤ) * (5 * l + 2)) = (((2 * l + 1) * 5 * l + (2 * l + 1) * 2 : ℕ) : ℤ)
        by push_cast; ring, zpow_natCast, pow_add, mul_assoc (2 * l + 1) 5 l, pow_mul, pow_mul,
        hε, one_pow, one_mul]
    rw [e1, e2]
    ring

/-- **Lemma P310**, the values of `T_m(1; ζ)`. -/
lemma zf_T_one_root {ζ : K} {m : ℕ} (hζ : IsPrimitiveRoot ζ m) (hodd : Odd m) :
    (m % 5 ≠ 0 → ∃ k : ℤ, zf_T ζ 1 m = ζ ^ k ∨ zf_T ζ 1 m = -ζ ^ k) ∧
      (m % 5 = 0 → zf_T ζ 1 m = 0) := by
  have hζ0 : ζ ≠ 0 := hζ.ne_zero (by obtain ⟨d, rfl⟩ := hodd; omega)
  have hT : zf_T ζ 1 m = V107.XS ζ 1 m := (zf_ST_one ζ hζ0 m).2
  obtain ⟨d, rfl⟩ := hodd
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · have key : ∀ n : ℤ, (V107.idx 1 (2 * d + 1) n = 0 ∨
        V107.idx 1 (2 * d + 1) n = (2 * d + 1 : ℕ)) →
        (∀ n', n' ≠ n → V107.T ζ 1 (2 * d + 1) n' = 0) →
        ∃ k : ℤ, zf_T ζ 1 (2 * d + 1) = ζ ^ k ∨ zf_T ζ 1 (2 * d + 1) = -ζ ^ k := by
      intro n hn huniq
      rw [hT, V107.XS, finsum_eq_single _ n huniq, V107.T]
      refine ⟨V107.cS 1 n, ?_⟩
      have hg : V107.gb ζ (2 * d + 1) (V107.idx 1 (2 * d + 1) n) = 1 := by
        rcases hn with hn | hn
        · rw [hn, V107.gb_zero]
        · rw [hn, V107.gb_self]
      rw [hg, mul_one]
      rcases Int.even_or_odd n with he | he
      · left; rw [he.neg_one_zpow, one_mul]
      · right; rw [he.neg_one_zpow, neg_one_mul]
    rcases (by omega : (2 * d + 1) % 5 = 1 ∨ (2 * d + 1) % 5 = 2 ∨ (2 * d + 1) % 5 = 3 ∨
        (2 * d + 1) % 5 = 4) with h' | h' | h' | h'
    · obtain ⟨l, hl⟩ : ∃ l : ℕ, 2 * d + 1 = 10 * l + 1 := ⟨d / 5, by omega⟩
      exact key (-2 * l) (Or.inr (by unfold V107.idx; omega)) fun n' hn' ↦
        zf_T_root_zero hζ 1 n' (by unfold V107.idx; omega) (by unfold V107.idx; omega)
    · obtain ⟨l, hl⟩ : ∃ l : ℕ, 2 * d + 1 = 10 * l + 7 := ⟨d / 5, by omega⟩
      exact key (-2 * l - 1) (Or.inr (by unfold V107.idx; omega)) fun n' hn' ↦
        zf_T_root_zero hζ 1 n' (by unfold V107.idx; omega) (by unfold V107.idx; omega)
    · obtain ⟨l, hl⟩ : ∃ l : ℕ, 2 * d + 1 = 10 * l + 3 := ⟨d / 5, by omega⟩
      exact key (2 * l + 1) (Or.inl (by unfold V107.idx; omega)) fun n' hn' ↦
        zf_T_root_zero hζ 1 n' (by unfold V107.idx; omega) (by unfold V107.idx; omega)
    · obtain ⟨l, hl⟩ : ∃ l : ℕ, 2 * d + 1 = 10 * l + 9 := ⟨d / 5, by omega⟩
      exact key (2 * l + 2) (Or.inl (by unfold V107.idx; omega)) fun n' hn' ↦
        zf_T_root_zero hζ 1 n' (by unfold V107.idx; omega) (by unfold V107.idx; omega)
  · rw [hT, V107.XS, finsum_eq_zero_of_forall_eq_zero fun n ↦
      zf_T_root_zero hζ 1 n (by unfold V107.idx; omega) (by unfold V107.idx; omega)]

open Complex in
/-- `e(2h/5) + e(3h/5) = 2 cos(4πh/5)`, `e(a) = exp(2πia)`. -/
lemma zf_e25_add_e35 (h : ℤ) :
    cexp (2 * π * I * (2 * h / 5)) + cexp (2 * π * I * (3 * h / 5)) =
      2 * (Real.cos (4 * π * h / 5) : ℂ) := by
  have e3 : cexp (2 * π * I * (3 * h / 5)) = cexp (-(((4 * π * h / 5 : ℝ) : ℂ) * I)) := by
    rw [Complex.exp_eq_exp_iff_exists_int]
    exact ⟨h, by push_cast; ring⟩
  have e2 : cexp (2 * π * I * (2 * h / 5)) = cexp (((4 * π * h / 5 : ℝ) : ℂ) * I) := by
    congr 1; push_cast; ring
  rw [e2, e3, ofReal_cos, Complex.cos]
  ring_nf

/-- `cos(4πh/5)` by `h mod 5`. -/
lemma zf_cos_four_pi_h_div_five (h : ℤ) :
    ((h % 5 = 1 ∨ h % 5 = 4) → Real.cos (4 * π * h / 5) = -((1 + √5) / 4)) ∧
      ((h % 5 = 2 ∨ h % 5 = 3) → Real.cos (4 * π * h / 5) = (√5 - 1) / 4) := by
  have hc : Real.cos (π / 5) = (1 + √5) / 4 := Real.cos_pi_div_five
  have h45 : Real.cos (4 * π / 5) = -((1 + √5) / 4) := by
    rw [show 4 * π / 5 = π - π / 5 by ring, Real.cos_pi_sub, hc]
  have h25 : Real.cos (2 * π / 5) = (√5 - 1) / 4 := by
    rw [show 2 * π / 5 = 2 * (π / 5) by ring, Real.cos_two_mul, hc]
    have : √5 ^ 2 = 5 := Real.sq_sqrt (by norm_num)
    nlinarith [this]
  have key : Real.cos (4 * π * h / 5) = Real.cos (4 * π * ((h % 5 : ℤ) : ℝ) / 5) := by
    have hh : (h : ℝ) = ((h % 5 : ℤ) : ℝ) + 5 * ((h / 5 : ℤ) : ℝ) := by
      have := Int.mul_ediv_add_emod h 5
      exact_mod_cast (by linarith : h = h % 5 + 5 * (h / 5))
    rw [hh, show 4 * π * (((h % 5 : ℤ) : ℝ) + 5 * ((h / 5 : ℤ) : ℝ)) / 5 =
      4 * π * ((h % 5 : ℤ) : ℝ) / 5 + ((2 * (h / 5) : ℤ) : ℝ) * (2 * π) by push_cast; ring,
      Real.cos_add_int_mul_two_pi]
  have c4 : Real.cos (4 * π * 4 / 5) = Real.cos (4 * π / 5) := by
    rw [show 4 * π * 4 / 5 = -(4 * π / 5) + ((2 : ℤ) : ℝ) * (2 * π) by push_cast; ring,
      Real.cos_add_int_mul_two_pi, Real.cos_neg]
  have c2 : Real.cos (4 * π * 2 / 5) = Real.cos (2 * π / 5) := by
    rw [show 4 * π * 2 / 5 = -(2 * π / 5) + ((1 : ℤ) : ℝ) * (2 * π) by push_cast; ring,
      Real.cos_add_int_mul_two_pi, Real.cos_neg]
  have c3 : Real.cos (4 * π * 3 / 5) = Real.cos (2 * π / 5) := by
    rw [show 4 * π * 3 / 5 = 2 * π / 5 + ((1 : ℤ) : ℝ) * (2 * π) by push_cast; ring,
      Real.cos_add_int_mul_two_pi]
  refine ⟨fun hh ↦ ?_, fun hh ↦ ?_⟩
  · rcases hh with e | e <;> rw [key, e] <;> push_cast
    · rw [mul_one, h45]
    · rw [c4, h45]
  · rcases hh with e | e <;> rw [key, e] <;> push_cast
    · rw [c2, h25]
    · rw [c3, h25]

open Complex in
/-- For `ζ = e^{2πih/m}`, `5 ∣ m`: `−(ε² + ε³) = −2cos(4πh/5)`, `ε = ζ^{m/5}`, which is
`φ = (1 + √5)/2` for `h ≡ ±1` and `−1/φ = −(√5 − 1)/2` for `h ≡ ±2 (mod 5)`. -/
lemma zf_eps_value (h : ℤ) {m : ℕ} (hm : 0 < m) (h5 : m % 5 = 0) :
    let ζ := cexp (2 * π * I * (h / m))
    ((h % 5 = 1 ∨ h % 5 = 4) → -(ζ ^ (m / 5 * 2) + ζ ^ (m / 5 * 3)) = ((1 + √5) / 2 : ℝ)) ∧
      ((h % 5 = 2 ∨ h % 5 = 3) →
        -(ζ ^ (m / 5 * 2) + ζ ^ (m / 5 * 3)) = (-((√5 - 1) / 2) : ℝ)) := by
  intro ζ
  obtain ⟨k, rfl⟩ : ∃ k, m = 5 * k := ⟨m / 5, by omega⟩
  have hk : (k : ℂ) ≠ 0 := by exact_mod_cast (by omega : k ≠ 0)
  have hpow : ∀ c : ℕ, ζ ^ (5 * k / 5 * c) = cexp (2 * π * I * (c * h / 5)) := fun c ↦ by
    rw [show 5 * k / 5 = k by omega, ← Complex.exp_nat_mul]
    congr 1
    push_cast
    field_simp
  rw [hpow 2, hpow 3]
  simp only [Nat.cast_ofNat]
  rw [zf_e25_add_e35 h]
  obtain ⟨h1, h2⟩ := zf_cos_four_pi_h_div_five h
  refine ⟨fun hh ↦ ?_, fun hh ↦ ?_⟩
  · rw [h1 hh]; push_cast; ring
  · rw [h2 hh]; push_cast; ring

/-- **Lemma P310** (v234): Schur's polynomials at a root of unity. Let `ζ` be a primitive `m`-th
root of unity, `m` odd, and for `5 ∣ m` let `ε = ζ^{m/5}`. Then `S_m(1; ζ) = 1` for
`m ≡ ±1 (mod 5)`, `0` for `m ≡ ±2`, `−(ε² + ε³)` for `5 ∣ m`; `T_m(1; ζ) = ±ζ^k` for some `k` if
`5 ∤ m`, and `0` if `5 ∣ m`. For `ζ = e^{2πih/m}`, `−(ε² + ε³) = −2cos(4πh/5)`, which is `φ` for
`h ≡ ±1` and `−1/φ` for `h ≡ ±2 (mod 5)`.

Scope: in a field `K` (the last statement in `ℂ`, with `φ = (1 + √5)/2`, `1/φ = (√5 − 1)/2`, and
`2cos(4πh/5)` shown equal to `ε² + ε³`); `k ∈ ℤ`. Proved from Lemma P309 (c), that is from
Lemma P88 of v107 (formalised), and `[m; k]_ζ = 0` for `0 < k < m`.

[formalises: v234 Lemma P310] -/
theorem lemmaP310 {ζ : K} {m : ℕ} (hζ : IsPrimitiveRoot ζ m) (hodd : Odd m) :
    ((m % 5 = 1 ∨ m % 5 = 4) → zf_S ζ 1 m = 1) ∧ ((m % 5 = 2 ∨ m % 5 = 3) → zf_S ζ 1 m = 0) ∧
    (m % 5 = 0 → zf_S ζ 1 m = -(ζ ^ (m / 5 * 2) + ζ ^ (m / 5 * 3))) ∧
    (m % 5 ≠ 0 → ∃ k : ℤ, zf_T ζ 1 m = ζ ^ k ∨ zf_T ζ 1 m = -ζ ^ k) ∧
    (m % 5 = 0 → zf_T ζ 1 m = 0) ∧
    (∀ (h : ℤ) {n : ℕ}, 0 < n → n % 5 = 0 →
      let ξ := Complex.exp (2 * π * Complex.I * (h / n))
      ((h % 5 = 1 ∨ h % 5 = 4) → -(ξ ^ (n / 5 * 2) + ξ ^ (n / 5 * 3)) = ((1 + √5) / 2 : ℝ)) ∧
      ((h % 5 = 2 ∨ h % 5 = 3) →
        -(ξ ^ (n / 5 * 2) + ξ ^ (n / 5 * 3)) = (-((√5 - 1) / 2) : ℝ))) :=
  ⟨(zf_S_one_root hζ hodd).1, (zf_S_one_root hζ hodd).2.1, (zf_S_one_root hζ hodd).2.2,
    (zf_T_one_root hζ hodd).1, (zf_T_one_root hζ hodd).2, fun h _ hn h5 ↦ zf_eps_value h hn h5⟩

end MockTheta.Z2

end
