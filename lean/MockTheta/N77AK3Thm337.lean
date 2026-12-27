module

public import MockTheta.N77AK3P411
public import MockTheta.N77AE1Cor158
import Mathlib.Tactic

/-!
# v289 Theorem 337 and Corollary 158 (2) given only Cohen's symmetry

The proofs of `N77AE1Thm337` / `N77AE1Cor158` with the hypothesis `n77_ae1_Hyp` (Lemmas P410 (3)
and P411 (2)) replaced by Cohen's symmetry `n77_ak2_Cohen`: the only use of the hypothesis was
the estimate `n77_ae1_H_est`, which is now `n77_ak3_H_est` (Lemmas P410 (3) and P411 (1)).
-/

@[expose] public section

open Finset Complex QSeries.Analytic
open scoped QTheory Real Nat

noncomputable section

namespace MockTheta.N77

open MockTheta.N6

/-- **Theorem 337 (1)**, first form: for `1 ≤ h ≤ N` and every `J`,
`|f(−h/N) + N/(h√2)·conj f(N/(2h)) − f̂_J(2πih/N)| ≤ C_J(h/N)^J`. -/
theorem n77_ak3_thm337_1f (hyp : n77_ak2_Cohen) (J : ℕ) : ∃ C : ℝ, ∀ N h : ℕ, 0 < h → h ≤ N →
    ‖n77_ae1_f (-(h : ℚ) / N) + (((N : ℝ) / (h * √2) : ℝ) : ℂ) *
        (starRingEnd ℂ) (n77_ae1_f ((N : ℚ) / (2 * h))) -
      n77_ae1_fHat J (2 * π * I * h / N)‖ ≤ C * ((h : ℝ) / N) ^ J := by
  obtain ⟨C, hC⟩ := n77_ak3_H_est hyp J
  refine ⟨C * 2 ^ J, fun N h hh hN ↦ ?_⟩
  have hh0 : (0 : ℝ) < h := by exact_mod_cast hh
  have hN0 : (0 : ℝ) < N := by exact_mod_cast hh.trans_le hN
  have hhN : (h : ℝ) ≤ N := by exact_mod_cast hN
  have hx : (1 / 2 : ℚ) ≤ (N : ℚ) / (2 * h) := by
    rw [div_le_div_iff₀ (by norm_num) (by positivity)]
    have : (h : ℚ) ≤ N := by exact_mod_cast hN
    linarith
  have h1 := hC _ hx
  have e1 : -1 / (2 * ((N : ℚ) / (2 * h))) = -(h : ℚ) / N := by
    have : (N : ℚ) ≠ 0 := by exact_mod_cast (hh.trans_le hN).ne'
    have : (h : ℚ) ≠ 0 := by exact_mod_cast hh.ne'
    field_simp
  have e2 : (√2 * (((N : ℚ) / (2 * h) : ℚ) : ℝ) : ℝ) = (N : ℝ) / (h * √2) := by
    have hs : √2 * √2 = 2 := Real.mul_self_sqrt (by norm_num)
    have hs0 : 0 < √2 := by positivity
    push_cast
    field_simp
    exact Real.sq_sqrt (by norm_num)
  have e3 : π * I / ((((N : ℚ) / (2 * h) : ℚ)) : ℂ) = 2 * π * I * h / N := by
    have : (N : ℂ) ≠ 0 := by exact_mod_cast (hh.trans_le hN).ne'
    have : (h : ℂ) ≠ 0 := by exact_mod_cast hh.ne'
    push_cast
    field_simp
  unfold n77_ae1_H at h1
  rw [e1, e2, e3] at h1
  refine h1.trans (le_of_eq ?_)
  push_cast
  rw [div_pow, div_pow, mul_pow]
  field_simp

/-- **Theorem 337 (1)**, the form for `σ`: for coprime `1 ≤ h ≤ N`, `N = 2hq + r`, `0 ≤ r < 2h`,
`|σ(e(−h/N)) + N/(h√2)·conj f(r/(2h))·e(−(N − r)/(48h) + h/(24N)) − σ̂_J(2πih/N)| ≤
C_J(h/N)^J`. -/
theorem n77_ak3_thm337_1s (hyp : n77_ak2_Cohen) (J : ℕ) : ∃ C : ℝ, ∀ N h : ℕ, 0 < h → h ≤ N →
    Nat.Coprime h N →
    ‖n6_sigM (cexp (-(2 * π * I * h / N))) N +
        (((N : ℝ) / (h * √2) : ℝ) : ℂ) *
          (starRingEnd ℂ) (n77_ae1_f ((N % (2 * h) : ℕ) / (2 * h))) *
          cexp (2 * π * I * (-(((N : ℂ) - (N % (2 * h) : ℕ)) / (48 * h)) + h / (24 * N))) -
      n77_n9_sigHat J (2 * π * I * h / N)‖ ≤ C * ((h : ℝ) / N) ^ J := by
  obtain ⟨C1, hC1⟩ := n77_ak3_thm337_1f hyp J
  obtain ⟨C2, hC20, hC2⟩ := n77_ae1_fHat_sigHat J (r := 2 * π) (by positivity)
  refine ⟨C1 + C2 * (2 * π) ^ J, fun N h hh hN hc ↦ ?_⟩
  have hN0 : 0 < N := hh.trans_le hN
  have h1 := hC1 N h hh hN
  have hNqr : N = 2 * h * (N / (2 * h)) + N % (2 * h) := (Nat.div_add_mod N (2 * h)).symm
  set r := N % (2 * h)
  set q := N / (2 * h)
  have hx : (N : ℚ) / (2 * h) = (r : ℚ) / (2 * h) + q := by
    have : (h : ℚ) ≠ 0 := by exact_mod_cast hh.ne'
    rw [hNqr]; push_cast; field_simp; ring
  have hfx : n77_ae1_f ((N : ℚ) / (2 * h)) =
      cexp (2 * π * I * q / 24) * n77_ae1_f ((r : ℚ) / (2 * h)) := by
    rw [hx, n77_ae1_f_add_nat]
  have hfneg := n77_ae1_f_neg_div hN0 hc
  set τ : ℂ := 2 * π * I * h / N with hτ
  have he1 : cexp (τ / 24) * cexp (-τ / 24) = 1 := by
    rw [← Complex.exp_add, show τ / 24 + -τ / 24 = 0 by ring, Complex.exp_zero]
  have he2 : cexp (τ / 24) * (starRingEnd ℂ) (cexp (2 * π * I * q / 24)) =
      cexp (2 * π * I * (-(((N : ℂ) - r) / (48 * h)) + h / (24 * N))) := by
    rw [← Complex.exp_conj, ← Complex.exp_add]
    congr 1
    have hq : (q : ℂ) = ((N : ℂ) - r) / (2 * h) := by
      have : (h : ℂ) ≠ 0 := by exact_mod_cast hh.ne'
      rw [eq_div_iff (by simpa using this)]
      have := congrArg (fun n : ℕ ↦ (n : ℂ)) hNqr
      push_cast at this
      linear_combination -this
    simp only [map_div₀, map_mul, Complex.conj_ofReal, Complex.conj_I, map_natCast, map_ofNat]
    rw [hq, hτ]
    have : (h : ℂ) ≠ 0 := by exact_mod_cast hh.ne'
    have : (N : ℂ) ≠ 0 := by exact_mod_cast hN0.ne'
    field_simp
    ring
  have hneg : -(2 * π * I * h / N) = -τ := by rw [hτ]
  rw [hneg] at hfneg
  set S := n6_sigM (cexp (-τ)) N
  set c : ℂ := (((N : ℝ) / (h * √2) : ℝ) : ℂ)
  set Fr := (starRingEnd ℂ) (n77_ae1_f ((r : ℚ) / (2 * h)))
  have key : S + c * Fr * cexp (2 * π * I * (-(((N : ℂ) - r) / (48 * h)) + h / (24 * N))) -
      n77_n9_sigHat J τ =
      cexp (τ / 24) * (n77_ae1_f (-(h : ℚ) / N) + c *
        (starRingEnd ℂ) (n77_ae1_f ((N : ℚ) / (2 * h))) - n77_ae1_fHat J τ) +
      (cexp (τ / 24) * n77_ae1_fHat J τ - n77_n9_sigHat J τ) := by
    rw [hfx, map_mul, hfneg]
    linear_combination (-S) * he1 - (c * Fr) * he2
  rw [key]
  have hτn : ‖τ‖ = 2 * π * ((h : ℝ) / N) := n77_ae1_norm_tau h hN0
  have hhN : (h : ℝ) / N ≤ 1 := by
    rw [div_le_one (by exact_mod_cast hN0)]; exact_mod_cast hN
  have hτr : ‖τ‖ ≤ 2 * π := by
    rw [hτn]
    nlinarith [Real.pi_pos, div_nonneg (Nat.cast_nonneg (α := ℝ) h) (Nat.cast_nonneg (α := ℝ) N)]
  refine (norm_add_le _ _).trans ?_
  rw [norm_mul, n77_ae1_norm_exp_tau, one_mul, add_mul]
  refine add_le_add h1 ((hC2 τ hτr).trans (le_of_eq ?_))
  rw [hτn, mul_pow]; ring

/-- **Theorem 337 (2)**: for every `N ≥ 1` (even and odd) and every `J`,
`|σ(e(−1/N)) − (−1)^{N+1}√2·N·e(−N/48 + 1/(24N)) − σ̂_J(2πi/N)| ≤ C_J N^{−J}`. -/
theorem n77_ak3_thm337_2 (hyp : n77_ak2_Cohen) (J : ℕ) : ∃ C : ℝ, ∀ N : ℕ, 0 < N →
    ‖n6_sigM (cexp (-(2 * π * I / N))) N -
        (-1) ^ (N + 1) * ((√2 * N : ℝ) : ℂ) * cexp (2 * π * I * (-(N / 48) + 1 / (24 * N))) -
      n77_n9_sigHat J (2 * π * I / N)‖ ≤ C / (N : ℝ) ^ J := by
  obtain ⟨C, hC⟩ := n77_ak3_thm337_1s hyp J
  refine ⟨C, fun N hN ↦ ?_⟩
  have h1 := hC N 1 one_pos hN (Nat.coprime_one_left N)
  have hR : (((N : ℝ) / ((1 : ℕ) * √2) : ℝ) : ℂ) * 2 = ((√2 * N : ℝ) : ℂ) := by
    have hs : √2 * √2 = 2 := Real.mul_self_sqrt (by norm_num)
    have hs0 : √2 ≠ 0 := by positivity
    have : (N : ℝ) / ((1 : ℕ) * √2) * 2 = √2 * N := by
      field_simp; linear_combination (-1 : ℝ) * hs
    exact_mod_cast this
  set E := cexp (2 * π * I * (-(N / 48) + 1 / (24 * N)))
  set E1 := cexp (2 * π * I * (-(((N : ℂ) - ((N % (2 * 1) : ℕ) : ℂ)) / (48 * ((1 : ℕ) : ℂ))) +
    ((1 : ℕ) : ℂ) / (24 * N)))
  set c : ℂ := (((N : ℝ) / ((1 : ℕ) * √2) : ℝ) : ℂ)
  have hmain : (-1) ^ (N + 1) * ((√2 * N : ℝ) : ℂ) * E =
      -(c * (starRingEnd ℂ) (n77_ae1_f (((N % (2 * 1) : ℕ) : ℚ) / (2 * ((1 : ℕ) : ℚ)))) * E1) := by
    rcases Nat.mod_two_eq_zero_or_one N with h2 | h2
    · have h2' : N % (2 * 1) = 0 := by simpa using h2
      have hp : (-1 : ℂ) ^ (N + 1) = -1 := by
        rw [pow_succ, (Nat.even_iff.2 h2).neg_one_pow]; ring
      have hE : E1 = E := by simp only [E1, E, h2']; congr 1; push_cast; ring
      rw [hE, hp]
      simp only [h2', Nat.cast_zero, zero_div, n77_ae1_f_zero, map_ofNat]
      linear_combination E * hR
    · have h2' : N % (2 * 1) = 1 := by simpa using h2
      have hp : (-1 : ℂ) ^ (N + 1) = 1 := by
        rw [pow_succ, (Nat.odd_iff.2 h2).neg_one_pow]; ring
      have hc : (starRingEnd ℂ) (π * I / 24 : ℂ) = -(π * I / 24) := by
        simp [map_div₀, Complex.conj_ofReal, map_ofNat]; ring
      have hf : (starRingEnd ℂ) (n77_ae1_f (((N % (2 * 1) : ℕ) : ℚ) / (2 * ((1 : ℕ) : ℚ)))) =
          -2 * cexp (-(π * I / 24)) := by
        rw [h2', show (((1 : ℕ) : ℚ) / (2 * ((1 : ℕ) : ℚ))) = 1 / 2 by norm_num,
          n77_ae1_f_half, map_mul, ← Complex.exp_conj, hc]
        simp [map_ofNat]
      have he : cexp (-(π * I / 24)) * E1 = E := by
        simp only [E1, E, h2', ← Complex.exp_add]; congr 1; push_cast; ring
      rw [hf, hp]
      linear_combination (-((√2 * N : ℝ) : ℂ)) * he + (-(cexp (-(π * I / 24)) * E1)) * hR
  calc _ = ‖n6_sigM (cexp (-(2 * π * I * ((1 : ℕ) : ℂ) / N))) N +
        c * (starRingEnd ℂ) (n77_ae1_f (((N % (2 * 1) : ℕ) : ℚ) / (2 * ((1 : ℕ) : ℚ)))) * E1 -
      n77_n9_sigHat J (2 * π * I * ((1 : ℕ) : ℂ) / N)‖ := by
        rw [hmain]; push_cast; ring_nf
    _ ≤ _ := h1
    _ = _ := by push_cast; rw [one_div_pow, mul_one_div]

/-- From Theorem 337 (1) at `J = 0`: `|‖σ(e(−h/N))‖ − N/(h√2)·‖f(r/(2h))‖| ≤ C`. -/
theorem n77_ak3_abs_main (hyp : n77_ak2_Cohen) : ∃ C : ℝ, ∀ N h : ℕ, 0 < h → h ≤ N →
    Nat.Coprime h N →
    |‖n6_sigM (cexp (-(2 * π * I * h / N))) N‖ -
      (N : ℝ) / (h * √2) * ‖n77_ae1_f ((N % (2 * h) : ℕ) / (2 * h))‖| ≤ C := by
  obtain ⟨C, hC⟩ := n77_ak3_thm337_1s hyp 0
  refine ⟨C, fun N h hh hN hc ↦ ?_⟩
  have h1 := hC N h hh hN hc
  have hs0 : n77_n9_sigHat 0 (2 * π * I * h / N) = 0 := by simp [n77_n9_sigHat]
  rw [hs0, sub_zero, pow_zero, mul_one] at h1
  have hE : ‖cexp (2 * π * I * (-(((N : ℂ) - (N % (2 * h) : ℕ)) / (48 * h)) + h / (24 * N)))‖
      = 1 := by
    rw [show 2 * π * I * (-(((N : ℂ) - (N % (2 * h) : ℕ)) / (48 * h)) + h / (24 * N)) =
      ((2 * π * (-(((N : ℝ) - (N % (2 * h) : ℕ)) / (48 * h)) + h / (24 * N)) : ℝ) : ℂ) * I by
      push_cast; ring, Complex.norm_exp_ofReal_mul_I]
  have hc0 : (0 : ℝ) ≤ (N : ℝ) / (h * √2) := by positivity
  set S := n6_sigM (cexp (-(2 * π * I * h / N))) N
  set Mt := (((N : ℝ) / (h * √2) : ℝ) : ℂ) *
    (starRingEnd ℂ) (n77_ae1_f ((N % (2 * h) : ℕ) / (2 * h))) *
    cexp (2 * π * I * (-(((N : ℂ) - (N % (2 * h) : ℕ)) / (48 * h)) + h / (24 * N)))
  have hM : ‖Mt‖ = (N : ℝ) / (h * √2) * ‖n77_ae1_f ((N % (2 * h) : ℕ) / (2 * h))‖ := by
    simp only [Mt]
    rw [norm_mul, norm_mul, hE, mul_one, Complex.norm_conj, Complex.norm_real,
      Real.norm_of_nonneg hc0]
  rw [← hM]
  calc |‖S‖ - ‖Mt‖| = |‖S‖ - ‖-Mt‖| := by rw [norm_neg]
    _ ≤ ‖S - -Mt‖ := abs_norm_sub_norm_le _ _
    _ = ‖S + Mt‖ := by rw [sub_neg_eq_add]
    _ ≤ C := h1

/-- **Theorem 337 (3)**, `h = 2`: `|σ(e(−2/N))| = (√10/2)N + O(1)` for odd `N`
(`√10/2 = √(5/2)`). -/
theorem n77_ak3_thm337_3_h2 (hyp : n77_ak2_Cohen) : ∃ C : ℝ, ∀ N : ℕ, Odd N → 2 ≤ N →
    |‖n6_sigM (cexp (-(2 * π * I * 2 / N))) N‖ - √10 / 2 * N| ≤ C := by
  obtain ⟨C, hC⟩ := n77_ak3_abs_main hyp
  refine ⟨C, fun N hN h2 ↦ ?_⟩
  have h1 := hC N 2 two_pos h2 (Nat.coprime_two_left.2 hN)
  have hr : N % (2 * 2) = 1 ∨ N % (2 * 2) = 3 := by
    rcases hN with ⟨k, rfl⟩; omega
  have hf : ‖n77_ae1_f (((N % (2 * 2) : ℕ) : ℚ) / (2 * ((2 : ℕ) : ℚ)))‖ = 2 * √5 := by
    rcases hr with hr | hr <;> rw [hr]
    · rw [show (((1 : ℕ) : ℚ) / (2 * ((2 : ℕ) : ℚ))) = 1 / 4 by norm_num, n77_ae1_norm_f14]
    · rw [show (((3 : ℕ) : ℚ) / (2 * ((2 : ℕ) : ℚ))) = 1 - 1 / 4 by norm_num,
        n77_ae1_norm_f_one_sub, n77_ae1_norm_f14]
  rw [hf, n77_ae1_sqrt_id (by norm_num)] at h1
  push_cast at h1
  convert h1 using 4
  norm_num

/-- **Theorem 337 (3)**, `h = 3`: `|σ(e(−3/N))| = (√14/3)N + O(1)` for even `N`, and
`(√26/3)N + O(1)` for odd `N`, `3 ∤ N`. -/
theorem n77_ak3_thm337_3_h3 (hyp : n77_ak2_Cohen) : ∃ C : ℝ, ∀ N : ℕ, 3 ≤ N → ¬ 3 ∣ N →
    (Even N → |‖n6_sigM (cexp (-(2 * π * I * 3 / N))) N‖ - √14 / 3 * N| ≤ C) ∧
    (Odd N → |‖n6_sigM (cexp (-(2 * π * I * 3 / N))) N‖ - √26 / 3 * N| ≤ C) := by
  obtain ⟨C, hC⟩ := n77_ak3_abs_main hyp
  refine ⟨C, fun N h3 hd ↦ ?_⟩
  have hcop : Nat.Coprime 3 N := (Nat.Prime.coprime_iff_not_dvd Nat.prime_three).2 hd
  have h1 := hC N 3 (by norm_num) h3 hcop
  have hd' : N % 3 ≠ 0 := fun h ↦ hd (Nat.dvd_of_mod_eq_zero h)
  constructor
  · intro he
    have hr : N % (2 * 3) = 2 ∨ N % (2 * 3) = 4 := by rcases he with ⟨k, rfl⟩; omega
    have hf : ‖n77_ae1_f (((N % (2 * 3) : ℕ) : ℚ) / (2 * ((3 : ℕ) : ℚ)))‖ = 2 * √7 := by
      rcases hr with hr | hr <;> rw [hr]
      · rw [show (((2 : ℕ) : ℚ) / (2 * ((3 : ℕ) : ℚ))) = 1 / 3 by norm_num, n77_ae1_norm_f13]
      · rw [show (((4 : ℕ) : ℚ) / (2 * ((3 : ℕ) : ℚ))) = 1 - 1 / 3 by norm_num,
          n77_ae1_norm_f_one_sub, n77_ae1_norm_f13]
    rw [hf, n77_ae1_sqrt_id (by norm_num)] at h1
    push_cast at h1
    convert h1 using 4
    norm_num
  · intro ho
    have hr : N % (2 * 3) = 1 ∨ N % (2 * 3) = 5 := by rcases ho with ⟨k, rfl⟩; omega
    have hf : ‖n77_ae1_f (((N % (2 * 3) : ℕ) : ℚ) / (2 * ((3 : ℕ) : ℚ)))‖ = 2 * √13 := by
      rcases hr with hr | hr <;> rw [hr]
      · rw [show (((1 : ℕ) : ℚ) / (2 * ((3 : ℕ) : ℚ))) = 1 / 6 by norm_num, n77_ae1_norm_f16]
      · rw [show (((5 : ℕ) : ℚ) / (2 * ((3 : ℕ) : ℚ))) = 1 - 1 / 6 by norm_num,
          n77_ae1_norm_f_one_sub, n77_ae1_norm_f16]
    rw [hf, n77_ae1_sqrt_id (by norm_num)] at h1
    push_cast at h1
    convert h1 using 4
    norm_num

/-- **v289 Theorem 337**. For coprime `N, h ≥ 1`, `N = 2hq + r`, `0 ≤ r < 2h`: (1)
`|f(−h/N) + N/(h√2)·conj f(N/(2h)) − f̂_J(2πih/N)| ≤ C_J(h/N)^J`, equivalently
`σ(e(−h/N)) = −N/(h√2)·conj f(r/(2h))·e(−(N − r)/(48h) + h/(24N)) + σ̂_J(2πih/N) +
O_J((h/N)^J)`; (2) `σ(e(−1/N)) = (−1)^{N+1}√2N·e(−N/48 + 1/(24N)) + σ̂_J(2πi/N) + O_J(N^{−J})`
for every `N ≥ 1`; (3) `σ(±i) = ∓2i − 4`, `σ(e(±1/3)) = 5 ± i√3`, `σ(e(±1/6)) = −5 ∓ 3i√3`, and
`|σ(e(−2/N))| = √(5/2)N + O(1)` (`N` odd), `|σ(e(−3/N))| = (√14/3)N + O(1)` (`N` even) resp.
`(√26/3)N + O(1)` (`N` odd).

Scope: `σ(e(−h/N)) = N6.n6_sigM (exp(−2πih/N)) N`, `f = n77_ae1_f`, `σ̂_J = n77_n9_sigHat J`,
`√(5/2)` written `√10/2`; Cohen's symmetry of his Maass form is assumed (`n77_ak2_Cohen`);
Lemmas P410 (3) and P411 (1) are proved from it (`n77_ak3_P410_three`, `n77_ak3_P411_one`) and
enter through the all-orders estimate `n77_ak3_H_est` (`|H(x) − f̂_J(πi/x)| ≤ C_J/x^J` for
rational `x ≥ 1/2`) instead of the explicit Gevrey bound of P411 (2); (1) and (3) are proved for
`h ≤ N` only, as in the text's proof; in (2) `h = 1 ≤ N` always.
Supersedes `n77_ae1_thm337` (which assumed `n77_ae1_Hyp`).
[formalises: v289 Theorem 337 (given Cohen 1988 symmetry)] -/
theorem n77_ak3_thm337 (hyp : n77_ak2_Cohen) :
    type_of% (n77_ak3_thm337_1f hyp) ∧ type_of% (n77_ak3_thm337_1s hyp) ∧
    type_of% (n77_ak3_thm337_2 hyp) ∧ type_of% n77_ae1_thm337_3_values ∧
    type_of% (n77_ak3_thm337_3_h2 hyp) ∧ type_of% (n77_ak3_thm337_3_h3 hyp) :=
  ⟨n77_ak3_thm337_1f hyp, n77_ak3_thm337_1s hyp, n77_ak3_thm337_2 hyp,
    n77_ae1_thm337_3_values, n77_ak3_thm337_3_h2 hyp, n77_ak3_thm337_3_h3 hyp⟩

/-- **v289 Corollary 158 (2)**: at `ζ = e(−h/N)`, `N = 2M`, `h` coprime to `N`, `r = N mod 2h`:
`Σ_{i<M}(−ζ; ζ)_i = −σ(ζ)/2` and
`|Σ_{i<M}(−ζ; ζ)_i − N/(2h√2)·conj f(r/(2h))·e(−(N − r)/(48h) + h/(24N)) + ½σ̂_J(2πih/N)|
≤ C_J(h/N)^J`.

Scope: the identity is unconditional (Lemma P378 (e) of v277 for every primitive root of even
order); the estimate is Theorem 337 (1) (`n77_ak3_thm337_1s`) and so assumes Cohen's symmetry
(`n77_ak2_Cohen`, from which Lemmas P410 (3) and P411 (1) are proved) and `h ≤ N`; `h` odd is
implied by coprimality. Supersedes `n77_ae1_cor158_2` (which assumed `n77_ae1_Hyp`).
[formalises: v289 Corollary 158 (2, given Cohen 1988 symmetry)] -/
theorem n77_ak3_cor158_2 (hyp : n77_ak2_Cohen) (J : ℕ) : ∃ C : ℝ, ∀ M h : ℕ, 0 < M → 0 < h →
    h ≤ 2 * M → Nat.Coprime h (2 * M) →
    ∑ i ∈ range M, (-cexp (-(2 * π * I * h / (2 * M : ℕ))); cexp (-(2 * π * I * h / (2 * M : ℕ))))_i
        = -n6_sigM (cexp (-(2 * π * I * h / (2 * M : ℕ)))) (2 * M) / 2 ∧
    ‖∑ i ∈ range M,
          (-cexp (-(2 * π * I * h / (2 * M : ℕ))); cexp (-(2 * π * I * h / (2 * M : ℕ))))_i
        - ((((2 * M : ℕ) : ℝ) / (2 * h * √2) : ℝ) : ℂ) *
          (starRingEnd ℂ) (n77_ae1_f ((2 * M % (2 * h) : ℕ) / (2 * h))) *
          cexp (2 * π * I * (-((((2 * M : ℕ) : ℂ) - (2 * M % (2 * h) : ℕ)) / (48 * h)) +
            h / (24 * (2 * M : ℕ)))) +
        n77_n9_sigHat J (2 * π * I * h / (2 * M : ℕ)) / 2‖ ≤
      C * ((h : ℝ) / (2 * M : ℕ)) ^ J := by
  obtain ⟨C, hC⟩ := n77_ak3_thm337_1s hyp J
  refine ⟨C / 2, fun M h hM hh hN hc ↦ ?_⟩
  have hζ := n77_ae1_prim (by omega : 0 < 2 * M) hc
  have hA := (n77_n9_P378e hζ hM).1
  have hS : ∑ i ∈ range M, (-cexp (-(2 * π * I * h / (2 * M : ℕ)));
      cexp (-(2 * π * I * h / (2 * M : ℕ))))_i =
      -n6_sigM (cexp (-(2 * π * I * h / (2 * M : ℕ)))) (2 * M) / 2 := by
    rw [hA]; ring
  refine ⟨hS, ?_⟩
  have h1 := hC (2 * M) h hh hN hc
  rw [hS]
  have hc2 : ((((2 * M : ℕ) : ℝ) / (2 * h * √2) : ℝ) : ℂ) =
      ((((2 * M : ℕ) : ℝ) / (h * √2) : ℝ) : ℂ) / 2 := by
    push_cast; ring
  rw [hc2]
  calc _ = ‖n6_sigM (cexp (-(2 * π * I * h / (2 * M : ℕ)))) (2 * M) +
        ((((2 * M : ℕ) : ℝ) / (h * √2) : ℝ) : ℂ) *
          (starRingEnd ℂ) (n77_ae1_f ((2 * M % (2 * h) : ℕ) / (2 * h))) *
          cexp (2 * π * I * (-((((2 * M : ℕ) : ℂ) - (2 * M % (2 * h) : ℕ)) / (48 * h)) +
            h / (24 * (2 * M : ℕ)))) -
        n77_n9_sigHat J (2 * π * I * h / (2 * M : ℕ))‖ / 2 := by
        rw [← norm_neg, show (2 : ℝ) = ‖(2 : ℂ)‖ by simp, ← norm_div]
        congr 1; ring
    _ ≤ C * ((h : ℝ) / (2 * M : ℕ)) ^ J / 2 := by gcongr
    _ = _ := by ring

end MockTheta.N77
