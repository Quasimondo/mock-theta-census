module

public import MockTheta.N77AD4Grow
import Mathlib.Tactic

/-!
# `Ψ₄(e^{−t}) = 1 + O(t)`

With `u = t/24` and `g(n) = e^{−un²}`, the pentagonal exponents are
`(3m² − m)/2 = ((6m − 1)² − 1)/24` and `(3m² + m)/2 = ((6m + 1)² − 1)/24`, so
`Ψ₄(e^{−t}) = e^u·Σ_{k≥0} ψ_k g(k + 1)` with `ψ` of period `12`, `ψ = 1` at `k ≡ 0, 4`,
`ψ = −1` at `k ≡ 6, 10` and `0` otherwise (`n77_ad4_Psi4_eq`: residue classes mod `12` on one
side, even and odd `m` on the other). Since `Σψ_r = 0` and `L(0, ψ) = 1`,
`QSeries.Analytic.periodic_gauss_expansion` with `K = 1` gives `|Ψ₄(e^{−t}) − 1| ≤ C·t`
(`n77_ad4_Psi4_rate`).
-/

@[expose] public section

open Finset Filter Topology Complex Real QSeries.Analytic QSeries.Modular
open scoped QTheory Nat

noncomputable section

namespace MockTheta.N77

/-- `ψ_k`: `1` for `k ≡ 0, 4`, `−1` for `k ≡ 6, 10 (mod 12)`, else `0`. -/
def n77_ad4_psi (k : ℕ) : ℂ :=
  if k % 12 = 0 ∨ k % 12 = 4 then 1 else if k % 12 = 6 ∨ k % 12 = 10 then -1 else 0

/-- `g(n) = e^{−un²}`. -/
def n77_ad4_g (u : ℝ) (n : ℕ) : ℂ := cexp (-(u : ℂ) * (n : ℂ) ^ 2)

lemma n77_ad4_psi_add (j l : ℕ) : n77_ad4_psi (j + 12 * l) = n77_ad4_psi j := by
  simp [n77_ad4_psi, Nat.add_mul_mod_self_left]

lemma n77_ad4_g_summable {u : ℝ} (hu : 0 < u) (a b : ℕ) (ha : 1 ≤ a) :
    Summable fun l : ℕ ↦ n77_ad4_g u (a * l + b) := by
  have hr : rexp (-u) < 1 := Real.exp_lt_one_iff.2 (by linarith)
  refine Summable.of_norm_bounded (summable_geometric_of_lt_one (Real.exp_pos _).le hr)
    fun l ↦ ?_
  rw [n77_ad4_g, norm_exp, ← Real.exp_nat_mul]
  apply Real.exp_le_exp.2
  have e : (-(u : ℂ) * (((a * l + b : ℕ) : ℂ)) ^ 2).re = -(u * ((a * l + b : ℕ) : ℝ) ^ 2) := by
    rw [show (((a * l + b : ℕ) : ℂ)) = (((a * l + b : ℕ) : ℝ) : ℂ) by push_cast; rfl,
      ← ofReal_pow, ← ofReal_neg, ← ofReal_mul, ofReal_re]; ring
  rw [e]
  have h1 : (l : ℝ) ≤ ((a * l + b : ℕ) : ℝ) := by exact_mod_cast (by nlinarith : l ≤ a * l + b)
  have h2 : ((a * l + b : ℕ) : ℝ) ≤ ((a * l + b : ℕ) : ℝ) ^ 2 := by
    have : (1 : ℝ) ≤ ((a * l + b : ℕ) : ℝ) ∨ ((a * l + b : ℕ) : ℝ) = 0 := by
      rcases Nat.eq_zero_or_pos (a * l + b) with h | h
      · right; rw [h]; simp
      · left; exact_mod_cast h
    rcases this with h | h
    · nlinarith
    · rw [h]; norm_num
  nlinarith

lemma n77_ad4_pent_cast (n : ℕ) :
    (n77_ad1_pent (n + 1) : ℂ) = (((6 * n + 5 : ℕ) : ℂ) ^ 2 - 1) / 24 := by
  have h := n77_ad1_pent_eq n
  have h2 := n77_ad1_choose_two_succ n
  have h2c : ((n + 1).choose 2 : ℂ) * 2 = (n + 1) * n := by exact_mod_cast h2
  rw [h]
  push_cast
  linear_combination (3 / 2 : ℂ) * h2c

lemma n77_ad4_qpow (t : ℝ) (N : ℕ) : (rexp (-t) : ℂ) ^ N = cexp (-(t : ℂ) * N) := by
  rw [ofReal_exp, ← Complex.exp_nat_mul]; push_cast; ring_nf

/-- `Ψ₄(e^{−t}) = e^{t/24}·Σ_k ψ_k e^{−(t/24)(k+1)²}`. -/
theorem n77_ad4_Psi4_eq {t : ℝ} (ht : 0 < t) :
    n77_ad1_Psi4 (rexp (-t) : ℂ) = cexp ((t / 24 : ℝ) : ℂ) *
      ∑' k : ℕ, n77_ad4_psi k * cexp (-((t / 24 : ℝ) : ℂ) * ((k : ℂ) + 1) ^ 2) := by
  set u : ℝ := t / 24 with hu
  have hu0 : 0 < u := by positivity
  set g := n77_ad4_g u
  -- the terms of `Ψ₄`
  have hterm : ∀ n : ℕ, (-1) ^ (n + 1) * (rexp (-t) : ℂ) ^ n77_ad1_pent (n + 1) *
      (1 - (rexp (-t) : ℂ) ^ (n + 1)) =
        cexp (u : ℂ) * ((-1) ^ (n + 1) * (g (6 * n + 5) - g (6 * n + 7))) := by
    intro n
    have e1 : (rexp (-t) : ℂ) ^ n77_ad1_pent (n + 1) = cexp (u : ℂ) * g (6 * n + 5) := by
      rw [n77_ad4_qpow, n77_ad4_pent_cast, show g (6 * n + 5) = n77_ad4_g u (6 * n + 5) from rfl,
        n77_ad4_g, ← Complex.exp_add, hu]
      congr 1; push_cast; ring
    have e2 : (rexp (-t) : ℂ) ^ n77_ad1_pent (n + 1) * (rexp (-t) : ℂ) ^ (n + 1) =
        cexp (u : ℂ) * g (6 * n + 7) := by
      rw [← pow_add, n77_ad4_qpow, show g (6 * n + 7) = n77_ad4_g u (6 * n + 7) from rfl,
        n77_ad4_g, ← Complex.exp_add, hu]
      have := n77_ad4_pent_cast n
      push_cast at this ⊢
      rw [this]; congr 1; ring
    linear_combination (-1) ^ (n + 1) * e1 - (-1) ^ (n + 1) * e2
  have sg : ∀ a b : ℕ, 1 ≤ a → Summable fun l : ℕ ↦ g (a * l + b) :=
    fun a b ha ↦ n77_ad4_g_summable hu0 a b ha
  have hA : Summable fun n : ℕ ↦ (-1 : ℂ) ^ (n + 1) * (g (6 * n + 5) - g (6 * n + 7)) := by
    refine Summable.of_norm_bounded ((sg 6 5 (by norm_num)).norm.add (sg 6 7 (by norm_num)).norm)
      fun n ↦ ?_
    rw [norm_mul, norm_pow, norm_neg, norm_one, one_pow, one_mul]
    exact norm_sub_le _ _
  -- `Ψ₄ = 1 − e^u A`
  have hPsi : n77_ad1_Psi4 (rexp (-t) : ℂ) = 1 - cexp (u : ℂ) *
      ∑' n : ℕ, (-1 : ℂ) ^ (n + 1) * (g (6 * n + 5) - g (6 * n + 7)) := by
    rw [n77_ad1_Psi4, ← tsum_mul_left]
    congr 1
    exact tsum_congr hterm
  -- residue split of `T`
  set S : ℕ → ℂ := fun b ↦ ∑' l : ℕ, g (12 * l + b) with hS
  have hTs : Summable fun k : ℕ ↦ n77_ad4_psi k * g (k + 1) := by
    refine Summable.of_norm_bounded ((sg 1 1 le_rfl).norm) fun k ↦ ?_
    rw [norm_mul, one_mul]
    have : ‖n77_ad4_psi k‖ ≤ 1 := by unfold n77_ad4_psi; split_ifs <;> simp
    exact mul_le_of_le_one_left (norm_nonneg _) this
  have hT : ∑' k : ℕ, n77_ad4_psi k * g (k + 1) = S 1 + S 5 - S 7 - S 11 := by
    have : NeZero 12 := ⟨by norm_num⟩
    rw [Nat.sumByResidueClasses hTs 12,
      sum_zmod_val (fun r ↦ ∑' m : ℕ, n77_ad4_psi (r + 12 * m) * g (r + 12 * m + 1))]
    simp only [n77_ad4_psi_add]
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, tsum_mul_left]
    simp only [hS, n77_ad4_psi]
    norm_num
    simp only [show ∀ x : ℕ, 4 + 12 * x + 1 = 12 * x + 5 from fun x ↦ by ring,
      show ∀ x : ℕ, 6 + 12 * x + 1 = 12 * x + 7 from fun x ↦ by ring,
      show ∀ x : ℕ, 10 + 12 * x + 1 = 12 * x + 11 from fun x ↦ by ring]
    ring
  -- even/odd split of `A`
  have hAeo : ∑' n : ℕ, (-1 : ℂ) ^ (n + 1) * (g (6 * n + 5) - g (6 * n + 7)) =
      -S 5 + S 7 + S 11 - S 13 := by
    rw [← tsum_even_add_odd (f := fun n : ℕ ↦ (-1 : ℂ) ^ (n + 1) * (g (6 * n + 5) -
      g (6 * n + 7))) (hA.comp_injective (mul_right_injective₀ two_ne_zero))
      (hA.comp_injective ((add_left_injective 1).comp (mul_right_injective₀ two_ne_zero)))]
    have ev : ∀ l : ℕ, (-1 : ℂ) ^ (2 * l + 1) * (g (6 * (2 * l) + 5) - g (6 * (2 * l) + 7)) =
        -g (12 * l + 5) + g (12 * l + 7) := by
      intro l
      rw [pow_succ, pow_mul]; norm_num
      ring_nf
    have od : ∀ l : ℕ, (-1 : ℂ) ^ (2 * l + 1 + 1) * (g (6 * (2 * l + 1) + 5) -
        g (6 * (2 * l + 1) + 7)) = g (12 * l + 11) - g (12 * l + 13) := by
      intro l
      rw [show 2 * l + 1 + 1 = 2 * (l + 1) by ring, pow_mul]; norm_num
      ring_nf
    simp only [ev, od]
    rw [((sg 12 5 (by norm_num)).neg).tsum_add (sg 12 7 (by norm_num)),
      (sg 12 11 (by norm_num)).tsum_sub (sg 12 13 (by norm_num)), tsum_neg]
    simp only [hS]; ring
  have hS1 : S 1 = g 1 + S 13 := by
    rw [hS]
    simp only
    rw [(sg 12 1 (by norm_num)).tsum_eq_zero_add]
    congr 1
  have hg1 : cexp (u : ℂ) * g 1 = 1 := by
    rw [show g 1 = n77_ad4_g u 1 from rfl, n77_ad4_g, ← Complex.exp_add]; simp
  have hconv : ∑' k : ℕ, n77_ad4_psi k * cexp (-(u : ℂ) * ((k : ℂ) + 1) ^ 2) =
      ∑' k : ℕ, n77_ad4_psi k * g (k + 1) := by
    refine tsum_congr fun k ↦ ?_
    rw [show g (k + 1) = n77_ad4_g u (k + 1) from rfl, n77_ad4_g]; push_cast; rfl
  rw [hconv, hT, hPsi, hAeo, hS1]
  linear_combination -hg1

lemma n77_ad4_psi_per (k : ℕ) : n77_ad4_psi (k + 12) = n77_ad4_psi k := by
  simpa using n77_ad4_psi_add k 1

lemma n77_ad4_psi_mean : ∑ r ∈ range 12, n77_ad4_psi r = 0 := by
  simp [Finset.sum_range_succ, n77_ad4_psi]

lemma n77_ad4_psi_L0 : periodicL n77_ad4_psi 12 0 = 1 := by
  simp [periodicL, Finset.sum_range_succ, n77_ad4_psi, bernoulliFun_one]
  norm_num

/-- `|Ψ₄(e^{−t}) − 1| ≤ C·t` for `0 < t ≤ 1/2`. -/
theorem n77_ad4_Psi4_rate : ∃ C : ℝ, ∀ t : ℝ, 0 < t → t ≤ 1 / 2 →
    ‖n77_ad1_Psi4 (rexp (-t) : ℂ) - 1‖ ≤ C * t := by
  obtain ⟨C, hC⟩ := periodic_gauss_expansion (by norm_num) n77_ad4_psi_per n77_ad4_psi_mean 1
  refine ⟨(3 * |C| + 3) / 24, fun t ht ht2 ↦ ?_⟩
  have hu0 : 0 < t / 24 := by positivity
  have h := hC (t / 24) hu0 (by linarith)
  simp only [Finset.sum_range_one, pow_zero, Nat.factorial_zero, Nat.cast_one, div_one,
    one_mul, pow_one] at h
  rw [mul_zero, n77_ad4_psi_L0, mul_one] at h
  rw [n77_ad4_Psi4_eq ht]
  set S := ∑' k : ℕ, n77_ad4_psi k * cexp (-((t / 24 : ℝ) : ℂ) * ((k : ℂ) + 1) ^ 2)
  have e : cexp ((t / 24 : ℝ) : ℂ) * S - 1 =
      cexp ((t / 24 : ℝ) : ℂ) * (S - 1) + (cexp ((t / 24 : ℝ) : ℂ) - 1) := by ring
  rw [e]
  refine (norm_add_le _ _).trans ?_
  have hE3 : rexp (t / 24) ≤ 3 := by
    calc rexp (t / 24) ≤ rexp 1 := Real.exp_le_exp.2 (by linarith)
      _ ≤ 3 := by have := Real.exp_one_lt_d9; linarith
  have hexp : ‖cexp ((t / 24 : ℝ) : ℂ)‖ = rexp (t / 24) := by
    rw [← ofReal_exp, norm_real, Real.norm_of_nonneg (Real.exp_pos _).le]
  have hsub : ‖cexp ((t / 24 : ℝ) : ℂ) - 1‖ ≤ 3 * (t / 24) := by
    rw [← ofReal_exp, ← ofReal_one, ← ofReal_sub, norm_real,
      Real.norm_of_nonneg (by linarith [Real.add_one_le_exp (t / 24)])]
    have h1 := Real.add_one_le_exp (-(t / 24))
    have h2 : rexp (t / 24) * rexp (-(t / 24)) = 1 := by rw [← Real.exp_add]; simp
    nlinarith [Real.exp_pos (t / 24)]
  rw [norm_mul, hexp]
  have hC0 : C * (t / 24) ≤ |C| * (t / 24) := by gcongr; exact le_abs_self C
  have hS : ‖S - 1‖ ≤ |C| * (t / 24) := h.trans hC0
  have := mul_le_mul hE3 hS (norm_nonneg _) (by norm_num)
  nlinarith [mul_le_mul_of_nonneg_right hE3 (norm_nonneg (S - 1))]

end MockTheta.N77
