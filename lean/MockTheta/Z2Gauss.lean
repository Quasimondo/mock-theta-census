module

public import MockTheta.G3P326
public import MockTheta.G3Unify
import Mathlib.Tactic

/-!
# v253 Theorem 281: the cyclic sum `T_m` as a Gauss sum times two sums `s(a; z)`

`q₀` a primitive `m`-th root of unity, `T_m(x₁, x₂) = Σ_{r<m} q₀^r (x₁; q₀)_r (q₀x₂; q₀)_r`
(`g3_T2`), `s(a; z) = Σ_{l<m} (a; q₀)_l z^l` (`zf_s`). On the Fermat curve
`(1 − x₁^m)(1 − x₂^m) = 1`, with `γ^m = 1/(1 − x₁^m)`:
`T_m = (g/m) s(x₁; γ) s(q₀x₂; q₀/γ)`, `g = Σ_k u^k q₀^{−k(k−1)/2}`, `u = −q₀x₂/(x₁γ)`.
-/

@[expose] public section

open Finset
open scoped QTheory

noncomputable section

namespace MockTheta.Z2

/-- `s(a; z) = Σ_{l<m} (a; q)_l z^l`. -/
def zf_s (m : ℕ) (q a z : ℂ) : ℂ := ∑ l ∈ range m, (a; q)_l * z ^ l

variable {m : ℕ} {q : ℂ}

/-- **Step (i)**: on `z^m(1 − a^m) = 1`, `z a s(a; qz) = (z − 1) s(a; z)`. -/
lemma zf_s_shift (hm : 0 < m) (hq : IsPrimitiveRoot q m) {a z : ℂ}
    (hc : z ^ m * (1 - a ^ m) = 1) : z * a * zf_s m q a (q * z) = (z - 1) * zf_s m q a z := by
  set c : ℕ → ℂ := fun l ↦ (a; q)_l * z ^ l
  have hcm : c m = c 0 := by
    change (a; q)_m * z ^ m = (a; q)_0 * z ^ 0
    rw [G3.g3_poch_root hm hq]
    simp only [qPochhammer, range_zero, prod_empty, pow_zero]
    linear_combination hc
  have hsum : ∑ l ∈ range m, c (l + 1) = ∑ l ∈ range m, c l := by
    have := sum_range_succ' c m
    rw [sum_range_succ, hcm] at this
    linear_combination this.symm
  have hstep : ∀ l, c (l + 1) = z * c l - z * a * ((a; q)_l * (q * z) ^ l) := fun l ↦ by
    simp only [c, qPochhammer_succ', mul_pow]; ring
  simp only [hstep, sum_sub_distrib, ← mul_sum] at hsum
  simp only [zf_s]
  linear_combination -hsum

/-- Orthogonality: `Σ_{k<m} (q^l q^{−l'})^k = m [l = l']` for `l, l' < m`. -/
lemma zf_orth (hm : 0 < m) (hq : IsPrimitiveRoot q m) {l l' : ℕ} (hl : l < m) (hl' : l' < m) :
    ∑ k ∈ range m, (q ^ l * (q⁻¹) ^ l') ^ k = if l = l' then (m : ℂ) else 0 := by
  have hq0 : q ≠ 0 := hq.ne_zero hm.ne'
  split_ifs with h
  · subst h; simp [mul_inv_cancel₀ (pow_ne_zero l hq0)]
  · have hw : q ^ l * (q⁻¹) ^ l' ≠ 1 := by
      intro e
      rw [inv_pow, mul_inv_eq_one₀ (pow_ne_zero _ hq0)] at e
      exact h (hq.pow_inj hl hl' e)
    rw [geom_sum_eq hw, mul_pow, ← pow_mul, ← pow_mul, mul_comm l m, mul_comm l' m, pow_mul,
      pow_mul, hq.pow_eq_one, inv_pow, hq.pow_eq_one]
    simp

/-- **Step (ii)** (Parseval for period `m`). -/
lemma zf_parseval (hm : 0 < m) (hq : IsPrimitiveRoot q m) (A B : ℕ → ℂ) :
    (m : ℂ) * ∑ l ∈ range m, A l * B l = ∑ k ∈ range m,
      (∑ l ∈ range m, A l * (q ^ k) ^ l) * (∑ l ∈ range m, B l * ((q⁻¹) ^ k) ^ l) := by
  simp only [sum_mul_sum]
  rw [sum_comm]
  have : ∀ l ∈ range m, ∀ l' ∈ range m, ∑ k ∈ range m, A l * (q ^ k) ^ l * (B l' * (q⁻¹ ^ k) ^ l')
      = A l * B l' * ∑ k ∈ range m, (q ^ l * (q⁻¹) ^ l') ^ k := fun l _ l' _ ↦ by
    rw [mul_sum]; refine sum_congr rfl fun k _ ↦ ?_; rw [mul_pow, ← pow_mul, ← pow_mul,
      ← pow_mul, ← pow_mul, mul_comm l k, mul_comm l' k]; ring
  rw [sum_congr rfl fun l hl ↦ sum_comm]
  rw [sum_congr rfl fun l hl ↦ sum_congr rfl fun l' hl' ↦ this l hl l' hl']
  rw [mul_sum]
  refine sum_congr rfl fun l hl ↦ ?_
  rw [sum_eq_single l (fun l' hl' hne ↦ by
      rw [zf_orth hm hq (mem_range.1 hl) (mem_range.1 hl')]; simp [Ne.symm hne])
    (fun h ↦ absurd hl h), zf_orth hm hq (mem_range.1 hl) (mem_range.1 hl)]
  simp only [ite_true]
  ring

/-- The terms `t_k = u^k q^{−k(k−1)/2}` of the Gauss sum, for `k ∈ ℤ`. -/
def zf_t (q u : ℂ) (k : ℤ) : ℂ := u ^ k * q ^ (-(k * (k - 1) / 2))

lemma zf_t_succ (hq0 : q ≠ 0) (u : ℂ) (hu : u ≠ 0) (k : ℤ) :
    zf_t q u (k + 1) = zf_t q u k * (u * q ^ (-k)) := by
  have e : -((k + 1) * (k + 1 - 1) / 2) = -(k * (k - 1) / 2) + -k := by
    have : (k + 1) * (k + 1 - 1) = k * (k - 1) + 2 * k := by ring
    rw [this, Int.add_mul_ediv_left _ _ two_ne_zero]; ring
  rw [zf_t, zf_t, e, zpow_add₀ hq0, zpow_add₀ hu, zpow_one]
  ring

/-- **Step (iii)**: `s(x₁; q^kγ) s(qx₂; q^{1−k}/γ) = s(x₁; γ) s(qx₂; q/γ) t_k`. -/
lemma zf_iter (hm : 0 < m) (hq : IsPrimitiveRoot q m) {x₁ x₂ γ : ℂ} (h₁ : x₁ ≠ 0)
    (h₂ : x₂ ≠ 0) (hC : (1 - x₁ ^ m) * (1 - x₂ ^ m) = 1) (hγ : γ ^ m * (1 - x₁ ^ m) = 1)
    (k : ℕ) :
    zf_s m q x₁ (q ^ k * γ) * zf_s m q (q * x₂) (q / γ * (q⁻¹) ^ k) =
      zf_s m q x₁ γ * zf_s m q (q * x₂) (q / γ) * zf_t q (-(q * x₂) / (x₁ * γ)) k := by
  have hq0 : q ≠ 0 := hq.ne_zero hm.ne'
  have hγ0 : γ ≠ 0 := by rintro rfl; rw [zero_pow hm.ne', zero_mul] at hγ; exact zero_ne_one hγ
  have hqk : ∀ k : ℕ, (q ^ k) ^ m = 1 := fun k ↦ by rw [← pow_mul, mul_comm, pow_mul,
    hq.pow_eq_one, one_pow]
  have hγm1 : ∀ k : ℕ, q ^ k * γ - 1 ≠ 0 := fun k e ↦ by
    have : (q ^ k * γ) ^ m = 1 := by rw [sub_eq_zero.1 e, one_pow]
    rw [mul_pow, hqk, one_mul] at this
    rw [this, one_mul] at hγ
    have : x₁ ^ m = 0 := by linear_combination -hγ
    exact h₁ (pow_eq_zero_iff hm.ne' |>.1 this)
  induction k with
  | zero => simp [zf_t]
  | succ k ih =>
    -- the first factor
    have c1 : (q ^ k * γ) ^ m * (1 - x₁ ^ m) = 1 := by rw [mul_pow, hqk, one_mul, hγ]
    have s1 := zf_s_shift hm hq c1
    rw [show q * (q ^ k * γ) = q ^ (k + 1) * γ by ring] at s1
    -- the second factor
    set z := q / γ * (q⁻¹) ^ (k + 1)
    have hz : q * z = q / γ * (q⁻¹) ^ k := by simp only [z, pow_succ]; field_simp
    have c2 : z ^ m * (1 - (q * x₂) ^ m) = 1 := by
      have : z ^ m = (γ ^ m)⁻¹ := by
        simp only [z]
        rw [mul_pow, div_pow, hq.pow_eq_one, ← pow_mul, inv_pow, mul_comm (k + 1) m, pow_mul,
          hq.pow_eq_one, one_pow, inv_one, mul_one, one_div]
      rw [this, mul_pow, hq.pow_eq_one, one_mul]
      have : γ ^ m = (1 - x₁ ^ m)⁻¹ := eq_inv_of_mul_eq_one_left hγ
      rw [this, inv_inv]; linear_combination hC
    have s2 := zf_s_shift hm hq c2
    rw [hz] at s2
    have hzk : (q ^ k * γ) * z = 1 := by
      simp only [z, inv_pow, pow_succ]; field_simp
    have hz1 : z - 1 ≠ 0 := by
      intro e
      rw [sub_eq_zero.1 e, mul_one] at hzk
      exact hγm1 k (by rw [hzk, sub_self])
    have hk0 : q ^ k * γ ≠ 0 := mul_ne_zero (pow_ne_zero _ hq0) hγ0
    have e1 : zf_s m q x₁ (q ^ (k + 1) * γ) =
        (q ^ k * γ - 1) / (q ^ k * γ * x₁) * zf_s m q x₁ (q ^ k * γ) := by
      rw [div_mul_eq_mul_div, eq_div_iff (mul_ne_zero hk0 h₁)]
      linear_combination s1
    have e2 : zf_s m q (q * x₂) z =
        z * (q * x₂) / (z - 1) * zf_s m q (q * x₂) (q / γ * q⁻¹ ^ k) := by
      rw [div_mul_eq_mul_div, eq_div_iff hz1]
      linear_combination -s2
    push_cast
    rw [e1, e2, zf_t_succ hq0 _ (div_ne_zero (neg_ne_zero.2 (mul_ne_zero hq0 h₂))
      (mul_ne_zero h₁ hγ0)) k]
    have hγk : 1 - q ^ k * γ ≠ 0 := fun e ↦ hγm1 k (by linear_combination -e)
    have : (q ^ k * γ - 1) / (q ^ k * γ * x₁) * (z * (q * x₂) / (z - 1)) =
        -(q * x₂) / (x₁ * γ) * q ^ (-(k : ℤ)) := by
      have hz' : z = (q ^ k * γ)⁻¹ := eq_inv_of_mul_eq_one_right hzk
      rw [hz', zpow_neg, zpow_natCast]
      field_simp
      ring
    calc _ = (q ^ k * γ - 1) / (q ^ k * γ * x₁) * (z * (q * x₂) / (z - 1)) *
          (zf_s m q x₁ (q ^ k * γ) * zf_s m q (q * x₂) (q / γ * q⁻¹ ^ k)) := by ring
      _ = _ := by rw [this, ih]; ring

/-- `(l+d)(l+d−1)/2 = l(l−1)/2 + d(d−1)/2 + ld`. -/
lemma zf_tri_add (l d : ℤ) :
    (l + d) * (l + d - 1) / 2 = l * (l - 1) / 2 + d * (d - 1) / 2 + l * d := by
  obtain ⟨A, hA⟩ := Int.even_mul_pred_self l
  obtain ⟨D, hD⟩ := Int.even_mul_pred_self d
  have e : (l + d) * (l + d - 1) = 2 * (A + D + l * d) := by linear_combination hA + hD
  rw [e, hA, hD, Int.mul_ediv_cancel_left _ two_ne_zero, ← two_mul, ← two_mul,
    Int.mul_ediv_cancel_left _ two_ne_zero, Int.mul_ediv_cancel_left _ two_ne_zero]

lemma zf_t_add (hq0 : q ≠ 0) {u : ℂ} (hu : u ≠ 0) (l d : ℤ) :
    zf_t q u (l + d) = zf_t q u l * zf_t q u d * q ^ (-(l * d)) := by
  simp only [zf_t]
  rw [zf_tri_add, zpow_add₀ hu, neg_add, neg_add, zpow_add₀ hq0, zpow_add₀ hq0]
  ring

/-- `q^{m(m−1)/2} = (−1)^{m−1}` for a primitive `m`-th root of unity. -/
lemma zf_q_tri (hm : 0 < m) (hq : IsPrimitiveRoot q m) :
    q ^ (m * (m - 1) / 2) = (-1) ^ (m - 1) := by
  rcases Nat.even_or_odd m with ⟨n, hn⟩ | ⟨n, hn⟩
  · have hn0 : 0 < n := by omega
    have hqn : q ^ n = -1 := by
      have h2 : q ^ n * q ^ n = 1 := by
        rw [← pow_add, show n + n = m by omega, hq.pow_eq_one]
      rcases mul_self_eq_one_iff.1 h2 with h | h
      · exact absurd h (hq.pow_ne_one_of_pos_of_lt hn0.ne' (by omega))
      · exact h
    rw [show m * (m - 1) / 2 = n * (m - 1) by
      rw [show m * (m - 1) = 2 * (n * (m - 1)) by rw [hn]; ring,
        Nat.mul_div_cancel_left _ two_pos], pow_mul, hqn]
  · rw [show m * (m - 1) / 2 = m * n by
      rw [show m - 1 = 2 * n by omega, show m * (2 * n) = 2 * (m * n) by ring,
        Nat.mul_div_cancel_left _ two_pos], pow_mul, hq.pow_eq_one, one_pow,
      show m - 1 = 2 * n by omega, pow_mul, neg_one_sq, one_pow]

/-- A sum over a period of a sequence of period `m` on `ℤ` does not depend on the start. -/
lemma zf_sum_shift (f : ℤ → ℂ) (hf : ∀ k, f (k + m) = f k) (a : ℕ) :
    ∑ k ∈ range m, f (a + k) = ∑ k ∈ range m, f k := by
  induction a with
  | zero => simp
  | succ a ih =>
    rw [← ih]
    have h1 := sum_range_succ (fun k : ℕ ↦ f (a + k)) m
    have h2 := sum_range_succ' (fun k : ℕ ↦ f (a + k)) m
    have e : f (a + (m : ℕ)) = f (a + (0 : ℕ)) := by
      rw [Nat.cast_zero, add_zero]; exact hf a
    have e' : ∀ k : ℕ, f (↑a + ↑(k + 1)) = f (↑(a + 1) + ↑k) := fun k ↦ by push_cast; ring_nf
    simp only [e'] at h2
    rw [e] at h1
    linear_combination h1 - h2

/-- **Theorem 281** (v253): let `q₀` be a primitive `m`-th root of unity,
`(x₁, x₂) ∈ (ℂ^×)²` with `(1 − x₁^m)(1 − x₂^m) = 1`, and `γ^m = 1/(1 − x₁^m)`. Then
`T_m(x₁, x₂) = (g/m) s(x₁; γ) s(q₀x₂; q₀/γ)` with `g = Σ_{k<m} u^k q₀^{−k(k−1)/2}`,
`u = −q₀x₂/(x₁γ)`; and `u^m = (−1)^{m−1}`, `|g|² = m`.

Scope: `T_m` is `G3.g3_T2`, `s` is `zf_s`; `k(k−1)/2` is computed in `ℤ` (exact, since
`k(k−1)` is even). Proved by the addendum's steps (i)–(iv) (period-`m` shift relation,
Parseval, the product of the step factors, periodicity of `t_k`). Nothing omitted.

[formalises: v253 Theorem 281] -/
theorem theorem281 (hm : 0 < m) (hq : IsPrimitiveRoot q m) {x₁ x₂ γ : ℂ} (h₁ : x₁ ≠ 0)
    (h₂ : x₂ ≠ 0) (hC : (1 - x₁ ^ m) * (1 - x₂ ^ m) = 1) (hγ : γ ^ m = 1 / (1 - x₁ ^ m)) :
    let u := -(q * x₂) / (x₁ * γ)
    let g := ∑ k ∈ range m, u ^ k * q ^ (-((k : ℤ) * (k - 1) / 2))
    G3.g3_T2 m q x₁ x₂ = g / m * zf_s m q x₁ γ * zf_s m q (q * x₂) (q / γ) ∧
      u ^ m = (-1) ^ (m - 1) ∧ ‖g‖ ^ 2 = m := by
  intro u g
  have hq0 : q ≠ 0 := hq.ne_zero hm.ne'
  have hx1 : 1 - x₁ ^ m ≠ 0 := fun e ↦ by rw [e, zero_mul] at hC; exact zero_ne_one hC
  have hγ' : γ ^ m * (1 - x₁ ^ m) = 1 := by rw [hγ, one_div, inv_mul_cancel₀ hx1]
  have hγ0 : γ ≠ 0 := by rintro rfl; rw [zero_pow hm.ne', zero_mul] at hγ'; exact zero_ne_one hγ'
  have hu0 : u ≠ 0 := div_ne_zero (neg_ne_zero.2 (mul_ne_zero hq0 h₂)) (mul_ne_zero h₁ hγ0)
  have hm0 : (m : ℂ) ≠ 0 := by exact_mod_cast hm.ne'
  have hgt : g = ∑ k ∈ range m, zf_t q u k := rfl
  -- u^m
  have hum : u ^ m = (-1) ^ (m - 1) := by
    have hx2 : x₂ ^ m * (1 - x₁ ^ m) = -x₁ ^ m := by linear_combination -hC
    have hx1m : x₁ ^ m ≠ 0 := pow_ne_zero _ h₁
    have : u ^ m = -1 * (-1) ^ m := by
      simp only [u]
      rw [div_pow, neg_pow, mul_pow, mul_pow, hq.pow_eq_one, hγ]
      field_simp
      linear_combination hx2
    rw [this]
    obtain ⟨n, rfl⟩ : ∃ n, m = n + 1 := ⟨m - 1, by omega⟩
    rw [pow_succ, Nat.add_sub_cancel]; ring
  refine ⟨?_, hum, ?_⟩
  · -- steps (ii) and (iii)
    set A : ℕ → ℂ := fun l ↦ (x₁; q)_l * γ ^ l
    set B : ℕ → ℂ := fun l ↦ (q * x₂; q)_l * (q / γ) ^ l
    have hT : (m : ℂ) * G3.g3_T2 m q x₁ x₂ = (m : ℂ) * ∑ l ∈ range m, A l * B l := by
      congr 1
      refine sum_congr rfl fun l _ ↦ ?_
      simp only [A, B, div_pow]
      field_simp
    rw [zf_parseval hm hq A B] at hT
    have hk : ∀ k ∈ range m, (∑ l ∈ range m, A l * (q ^ k) ^ l) *
        (∑ l ∈ range m, B l * ((q⁻¹) ^ k) ^ l) =
        zf_s m q x₁ γ * zf_s m q (q * x₂) (q / γ) * zf_t q u k := fun k _ ↦ by
      rw [← zf_iter hm hq h₁ h₂ hC hγ' k]
      simp only [zf_s, A, B]
      congr 1 <;> refine sum_congr rfl fun l _ ↦ ?_ <;> rw [mul_pow] <;> ring
    rw [sum_congr rfl hk, ← mul_sum, ← hgt] at hT
    field_simp
    linear_combination hT
  · -- |g|² = m
    have hqn : ‖q‖ = 1 := hq.norm'_eq_one hm.ne'
    have hun : ‖u‖ = 1 := by
      have : ‖u‖ ^ m = 1 := by rw [← norm_pow, hum, norm_pow, norm_neg, norm_one, one_pow]
      exact (pow_eq_one_iff_of_nonneg (norm_nonneg _) hm.ne').1 this
    have htn : ∀ k : ℤ, ‖zf_t q u k‖ = 1 := fun k ↦ by
      rw [zf_t, norm_mul, norm_zpow, norm_zpow, hun, hqn, one_zpow, one_zpow, one_mul]
    have hconj : ∀ k : ℤ, (starRingEnd ℂ) (zf_t q u k) = (zf_t q u k)⁻¹ := fun k ↦ by
      rw [Complex.inv_def, Complex.normSq_eq_norm_sq, htn]; simp
    have ht0 : ∀ k : ℤ, zf_t q u k ≠ 0 := fun k e ↦ by
      have := htn k; rw [e, norm_zero] at this; exact zero_ne_one this
    -- t_m = 1 and periodicity
    have htm : zf_t q u m = 1 := by
      have e : ((m : ℤ) * (m - 1) / 2) = ((m * (m - 1) / 2 : ℕ) : ℤ) := by
        rcases Nat.even_mul_pred_self m with ⟨c, hc⟩
        have : (m : ℤ) * (m - 1) = ((m * (m - 1) : ℕ) : ℤ) := by
          rw [Nat.cast_mul, Nat.cast_sub (by omega)]; push_cast; ring
        rw [this, hc]; push_cast; omega
      rw [zf_t, e, zpow_neg, zpow_natCast, zpow_natCast, zf_q_tri hm hq, hum]
      exact mul_inv_cancel₀ (pow_ne_zero _ (neg_ne_zero.2 one_ne_zero))
    have hper : ∀ k : ℤ, zf_t q u (k + m) = zf_t q u k := fun k ↦ by
      rw [zf_t_add hq0 hu0, htm, mul_one, zpow_neg, mul_comm k, zpow_mul, zpow_natCast,
        hq.pow_eq_one, one_zpow, inv_one, mul_one]
    have hgg : g * (starRingEnd ℂ) g = m := by
      rw [hgt, map_sum, sum_mul_sum, sum_comm]
      simp only [hconj]
      have e1 : ∀ k' ∈ range m, ∑ k ∈ range m, zf_t q u k * (zf_t q u k')⁻¹ =
          ∑ d ∈ range m, zf_t q u d * (q⁻¹ ^ d) ^ k' := fun k' _ ↦ by
        rw [← sum_mul, ← zf_sum_shift (fun k ↦ zf_t q u k) hper k', sum_mul]
        refine sum_congr rfl fun d _ ↦ ?_
        rw [zf_t_add hq0 hu0, zpow_neg, ← Nat.cast_mul, zpow_natCast, ← inv_pow,
          ← pow_mul, mul_comm d k']
        field_simp [ht0 k']
      rw [sum_congr rfl e1, sum_comm]
      have e2 : ∀ d ∈ range m, ∑ k' ∈ range m, zf_t q u d * (q⁻¹ ^ d) ^ k' =
          zf_t q u d * (if 0 = d then (m : ℂ) else 0) := fun d hd ↦ by
        rw [← mul_sum, ← zf_orth hm hq hm (mem_range.1 hd), pow_zero, one_mul]
      rw [sum_congr rfl e2]
      simp [zf_t, mem_range.2 hm]
    have := Complex.mul_conj g
    rw [hgg, Complex.normSq_eq_norm_sq] at this
    exact_mod_cast this.symm

end MockTheta.Z2

end
