module

public import MockTheta.N77AC2P406a
public import QSeries.Modular.ThetaOddChar
import Mathlib.Tactic

/-!
# v287 Lemma P406 (2): the level-`12p` sine transform of `χ_j^{(p)}`

For a prime `p ≥ 5`, `1 ≤ j ≤ ℓ_p` and every integer `m`, with
`M_{jk} = (2/√p)(−1)^{j+k}(12/p) sin(6πjk/p)` (`n77_ac2_Mp`):

  `χ̂_j(m) = (2/√p)(12/m) sin(πmj/p) = Σ_{k=1}^{ℓ_p} M_{jk} χ_k(m)`,

where `χ̂` is `QSeries.Modular.oddCharHat (12p)`, `ĉ(m) = (−i/√M)Σ_{a mod M} c(a)e^{2πima/M}`,
which for odd `c` is the text's sine transform `(2/√(12p))Σ_{a=1}^{6p−1} c(a) sin(πma/(6p))`
(`QSeries.Modular.oddCharHat_eq_sin`). The proof is the text's.
-/

@[expose] public section

open Complex QSeries.Modular Finset
open scoped Real

noncomputable section

namespace MockTheta.N77

/-- `M_{jk}^{(p)} = (2/√p)(−1)^{j+k}(12/p) sin(6πjk/p)`. -/
def n77_ac2_Mp (p j k : ℕ) : ℂ :=
  ((2 / √(p : ℝ) * (-1) ^ (j + k) * n77_ac2_k12 p * Real.sin (6 * π * j * k / p) : ℝ) : ℂ)

/-- `χ_j^{(p)}` as a complex-valued function. -/
def n77_ac2_chiC (p j : ℕ) (n : ℤ) : ℂ := (n77_ac2_chiP p j n : ℂ)

lemma n77_ac2_ind_periodic (M a n : ℤ) : n77_ac2_ind M a (n + M) = n77_ac2_ind M a n := by
  simp only [n77_ac2_ind, Int.ModEq, Int.add_emod_right]
  rfl

lemma n77_ac2_chiP_periodic (p j : ℕ) (n : ℤ) :
    n77_ac2_chiP p j (n + 12 * p) = n77_ac2_chiP p j n := by
  simp only [n77_ac2_chiP, n77_ac2_psiM, n77_ac2_ind_periodic]

lemma n77_ac2_chiC_periodic (p j : ℕ) :
    Function.Periodic (n77_ac2_chiC p j) ((12 * p : ℕ) : ℤ) := fun n ↦ by
  simp only [n77_ac2_chiC]; push_cast; rw [n77_ac2_chiP_periodic]

lemma n77_ac2_chiC_odd (p j : ℕ) (n : ℤ) : n77_ac2_chiC p j (-n) = -n77_ac2_chiC p j n := by
  simp only [n77_ac2_chiC, n77_ac2_chiP_neg]; push_cast; ring

/-- `Σ_{a mod M} [a ≡ b]·f(a) = f(b)` for an `M`-periodic `f`. -/
lemma n77_ac2_sum_ind {M : ℕ} (hM : 0 < M) (b : ℤ) (f : ℤ → ℝ)
    (hf : Function.Periodic f (M : ℤ)) :
    ∑ a ∈ range M, (n77_ac2_ind M b a : ℝ) * f a = f b := by
  have hM' : (0 : ℤ) < M := by exact_mod_cast hM
  have hb0 := Int.emod_nonneg b hM'.ne'
  have hb1 := Int.emod_lt_of_pos b hM'
  rw [sum_eq_single (b % M).toNat]
  · rw [n77_ac2_ind, ite_eq_left, Int.toNat_of_nonneg hb0]
    · simp only [Int.cast_one, one_mul]
      have key : f (b % M + (b / M) * M) = f (b % M) := by simpa using hf.int_mul (b / M) (b % M)
      rw [← key]
      congr 1
      have := Int.emod_add_mul_ediv b M
      linarith
    · rw [Int.toNat_of_nonneg hb0]; exact Int.mod_modEq b M
  · intro a ha hne
    rw [n77_ac2_ind, ite_eq_right, Int.cast_zero, zero_mul]
    intro h
    apply hne
    have ha' : (a : ℤ) < M := by exact_mod_cast mem_range.mp ha
    have : (a : ℤ) % M = b % M := h
    rw [Int.emod_eq_of_lt (by positivity) ha'] at this
    omega
  · intro h; exact absurd (mem_range.mpr (by omega)) h

lemma n77_ac2_sin_periodic (M : ℕ) (hM : 0 < M) (m : ℤ) :
    Function.Periodic (fun a : ℤ ↦ Real.sin (2 * π * m * a / M)) (M : ℤ) := fun a ↦ by
  have hM' : (M : ℝ) ≠ 0 := by exact_mod_cast hM.ne'
  simp only
  rw [show 2 * π * (m : ℝ) * ((a + M : ℤ) : ℝ) / M = 2 * π * m * a / M + (m : ℤ) * (2 * π) by
    push_cast; field_simp, Real.sin_add_int_mul_two_pi]

/-- `Σ_{a mod M} ψ_M^{(b)}(a) sin(2πma/M) = 2 sin(2πmb/M)`. -/
lemma n77_ac2_sum_psi {M : ℕ} (hM : 0 < M) (b m : ℤ) :
    ∑ a ∈ range M, (n77_ac2_psiM M b a : ℝ) * Real.sin (2 * π * m * a / M) =
      2 * Real.sin (2 * π * m * b / M) := by
  simp only [n77_ac2_psiM, Int.cast_sub, sub_mul, sum_sub_distrib]
  have h1 := n77_ac2_sum_ind hM b _ (n77_ac2_sin_periodic M hM m)
  have h2 := n77_ac2_sum_ind hM (-b) _ (n77_ac2_sin_periodic M hM m)
  simp only [Int.cast_natCast] at h1 h2
  rw [h1, h2]
  push_cast
  rw [show 2 * π * (m : ℝ) * -(b : ℝ) / M = -(2 * π * m * b / M) by ring, Real.sin_neg]
  ring

lemma n77_ac2_neg_one_zpow (m : ℤ) : ((-1 : ℝ) ^ m) = if m % 2 = 0 then 1 else -1 := by
  rcases Int.even_or_odd m with h | h
  · rw [h.neg_one_zpow, ite_eq_left (by obtain ⟨r, hr⟩ := h; omega)]
  · rw [h.neg_one_zpow, ite_eq_right (by obtain ⟨r, hr⟩ := h; omega)]

/-- `(1 − (−1)^m)·cos(πm/6) = √3·(12/m)`. -/
lemma n77_ac2_cos_k12 (m : ℤ) :
    (1 - (-1 : ℝ) ^ m) * Real.cos (m * π / 6) = √3 * n77_ac2_k12 m := by
  have hc : Real.cos (m * π / 6) = Real.sin (((m + 3 : ℤ) : ℝ) * π / 6) := by
    rw [← Real.sin_add_pi_div_two]; push_cast; ring_nf
  rw [hc, sin_int_mul_pi_div_six, n77_ac2_neg_one_zpow, n77_ac2_k12, sinSixA, sinSixB]
  have hr0 := Int.emod_nonneg m (show (12 : ℤ) ≠ 0 by norm_num)
  have hr1 := Int.emod_lt_of_pos m (show (0 : ℤ) < 12 by norm_num)
  have e1 : (m + 3) % 12 = (m % 12 + 3) % 12 := by omega
  have e2 : m % 2 = m % 12 % 2 := by omega
  rw [e1, e2]
  generalize m % 12 = r at *
  interval_cases r <;> norm_num <;> ring

/-- The four-term sine sum: `Σ_r sin(2πm a_r/(12p)) = 2√3(12/m) sin(πmj/p)`. -/
lemma n77_ac2_sin_four {p : ℕ} (hp : 0 < p) (j : ℕ) (m : ℤ) :
    Real.sin (2 * π * m * ((6 * j - p : ℤ) : ℝ) / ((12 * p : ℕ) : ℝ)) +
      Real.sin (2 * π * m * ((7 * p - 6 * j : ℤ) : ℝ) / ((12 * p : ℕ) : ℝ)) +
      Real.sin (2 * π * m * ((6 * j + p : ℤ) : ℝ) / ((12 * p : ℕ) : ℝ)) +
      Real.sin (2 * π * m * ((5 * p - 6 * j : ℤ) : ℝ) / ((12 * p : ℕ) : ℝ)) =
      2 * (√3 * n77_ac2_k12 m) * Real.sin (π * m * j / p) := by
  have hp' : (p : ℝ) ≠ 0 := by exact_mod_cast hp.ne'
  set x : ℝ := π * m * j / p with hx
  set y : ℝ := m * π / 6 with hy
  have e1 : 2 * π * m * ((6 * j - p : ℤ) : ℝ) / ((12 * p : ℕ) : ℝ) = x - y := by
    rw [hx, hy]; push_cast; field_simp; ring
  have e3 : 2 * π * m * ((6 * j + p : ℤ) : ℝ) / ((12 * p : ℕ) : ℝ) = x + y := by
    rw [hx, hy]; push_cast; field_simp; ring
  have e2 : 2 * π * m * ((7 * p - 6 * j : ℤ) : ℝ) / ((12 * p : ℕ) : ℝ) = (y - x) + m * π := by
    rw [hx, hy]; push_cast; field_simp; ring
  have e4 : 2 * π * m * ((5 * p - 6 * j : ℤ) : ℝ) / ((12 * p : ℕ) : ℝ) = (-y - x) + m * π := by
    rw [hx, hy]; push_cast; field_simp; ring
  rw [e1, e2, e3, e4, Real.sin_add_int_mul_pi, Real.sin_add_int_mul_pi, ← n77_ac2_cos_k12 m,
    ← hy, show -y - x = -(x + y) by ring, Real.sin_neg]
  simp only [Real.sin_sub, Real.sin_add]
  ring

/-- `χ̂_j(m) = (2/√p)(12/m) sin(πmj/p)`. -/
lemma n77_ac2_hat_chi {p : ℕ} (hp : 0 < p) (j : ℕ) (m : ℤ) :
    oddCharHat (12 * p) (n77_ac2_chiC p j) m =
      ((2 / √(p : ℝ) * n77_ac2_k12 m * Real.sin (π * m * j / p) : ℝ) : ℂ) := by
  have hM : 0 < 12 * p := by omega
  rw [oddCharHat_eq_sin (n77_ac2_chiC_periodic p j) (n77_ac2_chiC_odd p j)]
  have hR : ∑ a ∈ range (12 * p), (n77_ac2_chiP p j a : ℝ) *
      Real.sin (2 * π * m * a / ((12 * p : ℕ) : ℝ)) =
      2 * (2 * (√3 * n77_ac2_k12 m) * Real.sin (π * m * j / p)) := by
    rw [← n77_ac2_sin_four hp j m]
    simp only [n77_ac2_chiP]
    rw [show (12 * (p : ℤ)) = ((12 * p : ℕ) : ℤ) by push_cast; ring]
    simp only [Int.cast_add, add_mul, sum_add_distrib, n77_ac2_sum_psi hM]
    ring
  have hsum : ∑ a ∈ range (12 * p), n77_ac2_chiC p j a *
      ((Real.sin (2 * π * m * a / ((12 * p : ℕ) : ℝ)) : ℝ) : ℂ) =
      ((2 * (2 * (√3 * n77_ac2_k12 m) * Real.sin (π * m * j / p)) : ℝ) : ℂ) := by
    rw [← hR]; simp only [n77_ac2_chiC]; push_cast; rfl
  rw [hsum]
  have hp0 : (0 : ℝ) < p := by exact_mod_cast hp
  have hs : √((12 * p : ℕ) : ℝ) = 2 * √3 * √(p : ℝ) := by
    push_cast
    rw [show (12 : ℝ) * p = 2 ^ 2 * 3 * p by ring, Real.sqrt_mul (by positivity),
      Real.sqrt_mul (by positivity), Real.sqrt_sq (by norm_num)]
  rw [hs]
  have h3 : (0 : ℝ) < √3 := by positivity
  have hpp : (0 : ℝ) < √(p : ℝ) := Real.sqrt_pos.mpr hp0
  push_cast
  field_simp

section prime

variable {p : ℕ} (hp : p.Prime) (hp5 : 5 ≤ p)
include hp hp5

lemma n77_ac2_k12_sq : n77_ac2_k12 p * n77_ac2_k12 p = 1 := by
  have h2 := n77_ac2_p2 hp hp5
  have h3 := n77_ac2_p3 hp hp5
  unfold n77_ac2_k12
  split_ifs <;> omega

/-- `Σ_k M_{jk} χ_k(m) = (2/√p)(12/m) sin(πmj/p)`. -/
lemma n77_ac2_sum_M {j : ℕ} (hj : 1 ≤ j) (hj2 : 2 * j < p) (m : ℤ) :
    ∑ k ∈ Icc 1 ((p - 1) / 2), n77_ac2_Mp p j k * n77_ac2_chiC p k m =
      ((2 / √(p : ℝ) * n77_ac2_k12 m * Real.sin (π * m * j / p) : ℝ) : ℂ) := by
  have hp0 : 0 < p := hp.pos
  by_cases hpm : (p : ℤ) ∣ m
  · obtain ⟨t, rfl⟩ := hpm
    have hs : Real.sin (π * ((p * t : ℤ) : ℝ) * j / p) = 0 := by
      have hp' : (p : ℝ) ≠ 0 := by exact_mod_cast hp0.ne'
      rw [show π * ((p * t : ℤ) : ℝ) * j / p = ((t * j : ℤ) : ℝ) * π by
        push_cast; field_simp, Real.sin_int_mul_pi]
    rw [hs, mul_zero]
    refine sum_eq_zero fun k hk ↦ ?_
    simp only [mem_Icc] at hk
    rw [n77_ac2_chiC, n77_ac2_chiP_dvd hp hp5 hk.1 (by omega) (dvd_mul_right _ _)]
    simp
  · obtain ⟨k0, ε, hε, hk0, hk02, hm⟩ := n77_ac2_exists_keps hp hp5 hpm
    have hterm : ∀ k ∈ Icc 1 ((p - 1) / 2), n77_ac2_Mp p j k * n77_ac2_chiC p k m =
        if k = k0 then n77_ac2_Mp p j k0 *
          ((ε * (-1) ^ k0 * n77_ac2_k12 p * n77_ac2_k12 m : ℤ) : ℂ) else 0 := by
      intro k hk
      simp only [mem_Icc] at hk
      rw [n77_ac2_chiC, n77_ac2_chiP_eq hp hp5 hε hk0 hk02 hk.1 (by omega) hm]
      split_ifs with h
      · subst h; rfl
      · simp
    rw [sum_congr rfl hterm, sum_ite_eq' (Icc 1 ((p - 1) / 2)) k0,
      ite_eq_left (mem_Icc.mpr ⟨hk0, by omega⟩)]
    -- the sine
    obtain ⟨t, ht⟩ := (Int.modEq_iff_dvd.1 hm.symm)
    by_cases hk12 : n77_ac2_k12 m = 0
    · rw [hk12]; simp
    have hmodd : m % 2 = 1 := by
      by_contra h
      exact hk12 (n77_ac2_k12_zero (Or.inl (by omega)))
    have hp2 := n77_ac2_p2 hp hp5
    have htodd : t % 2 = 1 := by
      have : (p : ℤ) * t = m - 6 * ε * k0 := by linarith
      rcases hε with rfl | rfl
      · have h1 : ((p : ℤ) * t) % 2 = 1 := by omega
        rw [Int.mul_emod] at h1
        rcases Int.emod_two_eq_zero_or_one t with h | h <;> simp_all
      · have h1 : ((p : ℤ) * t) % 2 = 1 := by omega
        rw [Int.mul_emod] at h1
        rcases Int.emod_two_eq_zero_or_one t with h | h <;> simp_all
    have hp' : (p : ℝ) ≠ 0 := by exact_mod_cast hp0.ne'
    have hsin : Real.sin (π * m * j / p) =
        (-1) ^ j * ε * Real.sin (6 * π * j * k0 / p) := by
      have hmt : (m : ℝ) = 6 * ε * k0 + p * t := by
        have : m = 6 * ε * k0 + p * t := by linarith
        exact_mod_cast this
      rw [hmt, show π * (6 * (ε : ℝ) * k0 + p * t) * j / p =
        ε * (6 * π * j * k0 / p) + ((t * j : ℤ) : ℝ) * π by push_cast; field_simp,
        Real.sin_add_int_mul_pi]
      have hpow : ((-1 : ℝ) ^ (t * j : ℤ)) = (-1) ^ j := by
        rw [zpow_mul, show ((-1 : ℝ) ^ t) = -1 by
          rw [n77_ac2_neg_one_zpow, ite_eq_right (by omega)], zpow_natCast]
      rw [hpow]
      rcases hε with rfl | rfl
      · simp
      · push_cast; rw [neg_one_mul, Real.sin_neg]; ring
    have hk := n77_ac2_k12_sq hp hp5
    have hkR : (n77_ac2_k12 p : ℝ) * n77_ac2_k12 p = 1 := by exact_mod_cast hk
    have hpow2 : ((-1 : ℝ) ^ k0) * (-1) ^ k0 = 1 := by rw [← mul_pow]; simp
    have hreal : (2 / √(p : ℝ) * (-1) ^ (j + k0) * n77_ac2_k12 p * Real.sin (6 * π * j * k0 / p)) *
        ((ε * (-1) ^ k0 * n77_ac2_k12 p * n77_ac2_k12 m : ℤ) : ℝ) =
        2 / √(p : ℝ) * n77_ac2_k12 m * ((-1) ^ j * ε * Real.sin (6 * π * j * k0 / p)) := by
      push_cast
      rw [pow_add]
      linear_combination (2 / √(p : ℝ) * (-1) ^ j * Real.sin (6 * π * j * k0 / p) * ε *
        n77_ac2_k12 m) * ((-1) ^ k0 * (-1) ^ k0 * hkR + hpow2)
    rw [hsin, n77_ac2_Mp, ← Complex.ofReal_intCast, ← Complex.ofReal_mul, hreal]

/-- **v287 Lemma P406 (2)**: for a prime `p ≥ 5`, `1 ≤ j ≤ ℓ_p` and every integer `m`,
`χ̂_j(m) = (2/√p)(12/m) sin(πmj/p) = Σ_{k=1}^{ℓ_p} M_{jk} χ_k(m)`.
Scope: `χ̂` is `QSeries.Modular.oddCharHat (12p)`, equal to the text's sine transform for odd
`12p`-periodic functions (`QSeries.Modular.oddCharHat_eq_sin`); `ℓ_p = (p − 1)/2`.
[formalises: v287 Lemma P406 (2)] -/
theorem n77_ac2_lemmaP406_two {j : ℕ} (hj : 1 ≤ j) (hj2 : 2 * j < p) (m : ℤ) :
    oddCharHat (12 * p) (n77_ac2_chiC p j) m =
        ((2 / √(p : ℝ) * n77_ac2_k12 m * Real.sin (π * m * j / p) : ℝ) : ℂ) ∧
      oddCharHat (12 * p) (n77_ac2_chiC p j) m =
        ∑ k ∈ Icc 1 ((p - 1) / 2), n77_ac2_Mp p j k * n77_ac2_chiC p k m :=
  ⟨n77_ac2_hat_chi hp.pos j m, by rw [n77_ac2_hat_chi hp.pos j m, n77_ac2_sum_M hp hp5 hj hj2]⟩

end prime

end MockTheta.N77
