module

public import MockTheta.N77AK3P411
public import QSeries.Analytic.MaassLValuesFE
import Mathlib.Tactic

/-!
# v289 Lemma P411 (3): critical `L`-values of Cohen's Maass form

`L_even(s) = Σ_n T(n)|n|^{−s}` and `L_odd(s) = Σ_n sgn(n)T(n)|n|^{−s}` (`n ∈ 24ℤ + 1`) are
`(24√2)^{−s}` times the continued Dirichlet series `L_0`, `L_1` (`maassLD`) of the rescaled data
`n77_ak2_DD`, hence entire (`n77_ak4_Leven`, `n77_ak4_Lodd`; the Dirichlet series for `s ≥ 3`:
`n77_ak4_Leven_hasSum`, `n77_ak4_Lodd_hasSum`). The coefficients `R_j = −f̂_j(√2πi)^j` of the
expansion of the period function (`n77_ak3_res_eq`), `R_j = ((2πi)^j/j!)D⁺(−j)`
(`maassRes_eq_maassDPlus`) and `D⁺(−j) = (−1)^{j+1}(2j!²/(2π)^{2j+2})W·L_{j+1}(j + 1)`
(`maassDPlus_neg_nat`) give the closed forms (`n77_ak4_Lval`) and the large-order law
`f̂_m = (−1)^m√2 m!(12/π²)^{m+1}(1 + O(23^{−m}))` (`n77_ak4_fc_large`).
-/

@[expose] public section

open Complex Finset QSeries.Analytic
open scoped Real Nat

noncomputable section

namespace MockTheta.N77

/-- `L_even(s) = (24√2)^{−s}L_0(s)`: the Dirichlet series `Σ T(n)|n|^{−s}`, continued. -/
def n77_ak4_Leven (s : ℂ) : ℂ := (((24 * √2 : ℝ)) : ℂ) ^ (-s) * maassLD n77_ak2_DD 0 0 s

/-- `L_odd(s) = (24√2)^{−s}L_1(s)`: the Dirichlet series `Σ sgn(n)T(n)|n|^{−s}`, continued. -/
def n77_ak4_Lodd (s : ℂ) : ℂ := (((24 * √2 : ℝ)) : ℂ) ^ (-s) * maassLD n77_ak2_DD 0 1 s

lemma n77_ak4_DD0_M : (n77_ak2_DD 0).M = 3 := rfl

lemma n77_ak4_DD0_lam (n : ℤ) : (n77_ak2_DD 0).lam n = (n : ℝ) / (24 * √2) := rfl

lemma n77_ak4_DD0_c (n : ℤ) : (n77_ak2_DD 0).c n = n77_ak2_T n := rfl

lemma n77_ak4_a_pos : (0 : ℝ) < 24 * √2 := by positivity

lemma n77_ak4_cpow_nat (x : ℝ) (s : ℕ) : ((x : ℂ)) ^ (-(s : ℂ)) = ((x ^ s)⁻¹ : ℝ) := by
  rw [cpow_neg, cpow_natCast]; push_cast; rfl

/-- **`L_even` is the Dirichlet series** `Σ_n T(n)/|n|^s` for integers `s ≥ 3`. -/
theorem n77_ak4_Leven_hasSum {s : ℕ} (hs : 3 ≤ s) :
    HasSum (fun n : ℤ ↦ n77_ak2_T n / ((|(n : ℝ)| ^ s : ℝ) : ℂ)) (n77_ak4_Leven s) := by
  have h := (hasSum_maassLD_zero n77_ak2_DD 0 (ρ := (s : ℂ)) (by simp; omega)
    (by rw [n77_ak4_DD0_M]; simp; exact_mod_cast hs)).mul_left
      ((((24 * √2 : ℝ)) : ℂ) ^ (-(s : ℂ)))
  rw [n77_ak4_Leven]
  refine h.congr_fun fun n ↦ ?_
  rw [n77_ak4_DD0_c, n77_ak4_DD0_lam, n77_ak4_cpow_nat, n77_ak4_cpow_nat]
  have ha := n77_ak4_a_pos
  rw [abs_div, abs_of_pos ha, div_pow]
  rcases eq_or_ne n 0 with rfl | hn
  · simp [n77_ak2_T, n77_ak2_T_zero]
  · have : |(n : ℝ)| ≠ 0 := by simpa using hn
    push_cast
    field_simp

/-- **`L_odd` is the Dirichlet series** `Σ_n sgn(n)T(n)/|n|^s` for integers `s ≥ 3`. -/
theorem n77_ak4_Lodd_hasSum {s : ℕ} (hs : 3 ≤ s) :
    HasSum (fun n : ℤ ↦ (n.sign : ℂ) * n77_ak2_T n / ((|(n : ℝ)| ^ s : ℝ) : ℂ))
      (n77_ak4_Lodd s) := by
  have h := (hasSum_maassLD_one n77_ak2_DD 0 (ρ := (s : ℂ)) (by simp; positivity)
    (by rw [n77_ak4_DD0_M]; simp; exact_mod_cast hs)).mul_left
      ((((24 * √2 : ℝ)) : ℂ) ^ (-(s : ℂ)))
  rw [n77_ak4_Lodd]
  refine h.congr_fun fun n ↦ ?_
  rw [n77_ak4_DD0_c, n77_ak4_DD0_lam, n77_ak4_cpow_nat,
    show ((s : ℂ) + 1) = ((s + 1 : ℕ) : ℂ) by push_cast; ring, n77_ak4_cpow_nat]
  have ha := n77_ak4_a_pos
  rw [abs_div, abs_of_pos ha, div_pow]
  rcases eq_or_ne n 0 with rfl | hn
  · simp [n77_ak2_T, n77_ak2_T_zero]
  · have h0 : |(n : ℝ)| ≠ 0 := by simpa using hn
    have hsg : (n : ℝ) = (n.sign : ℝ) * |(n : ℝ)| := by
      rw [← Int.cast_abs, ← Int.cast_mul, Int.sign_mul_abs]
    have key : (n : ℂ) = (n.sign : ℂ) * ((|(n : ℝ)| : ℝ) : ℂ) := by exact_mod_cast hsg
    have h0' : ((|(n : ℝ)| : ℝ) : ℂ) ≠ 0 := by exact_mod_cast h0
    push_cast
    rw [key]
    field_simp
    ring

/-- `L_{j+1}(j + 1) = (−1)^j f̂_j (2π)^{2j+2}/(2·j!·√2^j)` for the continued `L_ε`. -/
theorem n77_ak4_LD_val (h : n77_ak2_Cohen) (j : ℕ) :
    maassLD n77_ak2_DD 0 (j + 1) ((j + 1 : ℕ) : ℂ) =
      (-1) ^ j * n77_ae1_fc j * (2 * π) ^ (2 * j + 2) / (2 * j ! * (√2 : ℂ) ^ j) := by
  have hR := n77_ak3_res_eq h j
  rw [maassRes_eq_maassDPlus, maassDPlus_neg_nat (n77_ak2_maassFE h)] at hR
  simp only [n77_ak2_W, Fin.sum_univ_two, Fin.isValue, Matrix.of_apply, Matrix.cons_val',
    Matrix.cons_val_one, Matrix.cons_val_zero, Matrix.empty_val', Matrix.cons_val_fin_one,
    zero_mul, one_mul, add_zero, Matrix.head_cons] at hR
  set X := maassLD n77_ak2_DD 0 (j + 1) ((j + 1 : ℕ) : ℂ)
  have hs := n77_ak3_sqrt2_ne
  have hpi : (π : ℂ) ≠ 0 := ofReal_ne_zero.2 Real.pi_ne_zero
  have hf : (j ! : ℂ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero j
  have h1 : ((-1 : ℂ)) ^ j * (-1) ^ j = 1 := by rw [← mul_pow]; simp
  rw [eq_div_iff (mul_ne_zero (mul_ne_zero two_ne_zero hf) (pow_ne_zero _ hs))]
  have hI : (I : ℂ) ^ j ≠ 0 := pow_ne_zero _ I_ne_zero
  have h2 : (√2 : ℂ) ^ j * (√2 : ℂ) ^ j = 2 ^ j := by
    rw [← mul_pow]; norm_cast; rw [Real.mul_self_sqrt (by norm_num)]; push_cast; ring
  rw [mul_pow, mul_pow] at hR
  rw [mul_pow]
  field_simp at hR
  have hK : (π : ℂ) ^ j * I ^ j * (√2 : ℂ) ^ j * (-1) ^ j ≠ 0 :=
    mul_ne_zero (mul_ne_zero (mul_ne_zero (pow_ne_zero _ hpi) hI) (pow_ne_zero _ hs))
      (pow_ne_zero _ (by norm_num))
  refine mul_left_cancel₀ hK ?_
  linear_combination (-1 : ℂ) * hR + ((π : ℂ) ^ j * I ^ j * (-1) ^ j * X * 2 * j !) * h2 -
    ((π : ℂ) ^ j * I ^ j * (√2 : ℂ) ^ j * n77_ae1_fc j * (2 ^ (2 * j + 2) * (π : ℂ) ^ (2 * j + 2)))
      * h1

lemma n77_ak4_sqrt2_sq : (√2 : ℂ) ^ 2 = 2 := by
  norm_cast; rw [Real.sq_sqrt (by norm_num)]

/-- The closed forms of Lemma P411 (3). -/
theorem n77_ak4_Lval (h : n77_ak2_Cohen) (k : ℕ) :
    n77_ak4_Lodd ((2 * k + 1 : ℕ) : ℂ) =
        (π : ℂ) ^ (4 * k + 2) / (√2 * 12 ^ (2 * k + 1) * ((2 * k) ! : ℂ)) * n77_ae1_fc (2 * k) ∧
      n77_ak4_Leven ((2 * k + 2 : ℕ) : ℂ) = -((π : ℂ) ^ (4 * k + 4) /
        (√2 * 12 ^ (2 * k + 2) * ((2 * k + 1) ! : ℂ))) * n77_ae1_fc (2 * k + 1) := by
  have hs := n77_ak3_sqrt2_ne
  have hr := n77_ak4_sqrt2_sq
  have hpi : (π : ℂ) ≠ 0 := ofReal_ne_zero.2 Real.pi_ne_zero
  have h24 : ∀ n : ℕ, (24 : ℂ) ^ n = 2 ^ n * 12 ^ n := fun n ↦ by rw [← mul_pow]; norm_num
  constructor
  · have hv := n77_ak4_LD_val h (2 * k)
    have hm : maassLD n77_ak2_DD 0 (2 * k + 1) = maassLD n77_ak2_DD 0 1 := by
      rw [maassLD_mod]; congr 1; omega
    rw [hm] at hv
    rw [n77_ak4_Lodd, n77_ak4_cpow_nat, hv]
    have hf : ((2 * k) ! : ℂ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero _
    have e1 : (√2 : ℂ) ^ (2 * k) = 2 ^ k := by rw [pow_mul, hr]
    have e2 : ((-1 : ℂ)) ^ (2 * k) = 1 := by rw [pow_mul]; simp
    push_cast
    rw [e1, e2, mul_pow, mul_pow, h24, pow_succ (√2 : ℂ), e1]
    field_simp
    ring
  · have hv := n77_ak4_LD_val h (2 * k + 1)
    have hm : maassLD n77_ak2_DD 0 (2 * k + 1 + 1) = maassLD n77_ak2_DD 0 0 := by
      rw [maassLD_mod]; congr 1; omega
    rw [hm, show 2 * k + 1 + 1 = 2 * k + 2 by ring] at hv
    rw [n77_ak4_Leven, n77_ak4_cpow_nat, hv]
    have hf : ((2 * k + 1) ! : ℂ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero _
    have e1 : (√2 : ℂ) ^ (2 * k) = 2 ^ k := by rw [pow_mul, hr]
    have e2 : ((-1 : ℂ)) ^ (2 * k) = 1 := by rw [pow_mul]; simp
    have e3 : (√2 : ℂ) ^ (2 * k + 1) = 2 ^ k * √2 := by rw [pow_succ, e1]
    have e4 : (√2 : ℂ) ^ (2 * k + 2) = 2 ^ (k + 1) := by
      rw [show 2 * k + 2 = 2 * (k + 1) by ring, pow_mul, hr]
    push_cast
    simp only [mul_pow, h24, e3, e4, e2, pow_succ (-1 : ℂ) (2 * k)]
    field_simp
    ring

/-! ### The large-order law -/

lemma n77_ak4_T_one : n77_ak2_T 1 = 1 := by
  have := n77_ak3_T_pos 0
  simp only [Nat.cast_zero, mul_zero, zero_add] at this
  rw [this, n77_ak3_coeff_sigmaQ 0]; simp

lemma n77_ak4_T_far {n : ℤ} (hn : n ≠ 1) (hT : n77_ak2_T n ≠ 0) : (23 : ℝ) ≤ |(n : ℝ)| := by
  have h24 : n % 24 = 1 := by
    by_contra hc
    exact hT (by simp [n77_ak2_T, N75.n75_q_T, hc])
  have : (23 : ℤ) ≤ |n| := by
    rcases le_or_gt 0 n with h0 | h0
    · rw [abs_of_nonneg h0]; omega
    · rw [abs_of_neg h0]; omega
  rw [← Int.cast_abs]; exact_mod_cast this

/-- A Dirichlet series with first term `1` and the other terms supported on `|n| ≥ 23`. -/
lemma n77_ak4_L_sub_one {f : ℤ → ℂ} {L : ℂ} {s : ℕ} (hs : 3 ≤ s) (hf : HasSum f L)
    (h1 : f 1 = 1) (hb : ∀ n, n ≠ 1 → ‖f n‖ ≤ ‖n77_ak2_T n‖ / |(n : ℝ)| ^ s)
    (hz : ∀ n, n77_ak2_T n = 0 → f n = 0) :
    ‖L - 1‖ ≤ n77_ae1_LT 3 / 23 ^ (s - 3) := by
  have hg := (hf.sub (hasSum_ite_eq (1 : ℤ) (1 : ℂ)))
  have hb' := (n77_ak2_LT_hasSum (le_refl 3)).div_const ((23 : ℝ) ^ (s - 3))
  refine hg.norm_le_of_bounded hb' fun n ↦ ?_
  have h0 : 0 ≤ |(N75.n75_q_T n : ℝ)| / |(n : ℝ)| ^ 3 / 23 ^ (s - 3) := by positivity
  by_cases hn : n = 1
  · subst hn; simp only [h1, ite_true, sub_self, norm_zero]; exact h0
  simp only [hn, ite_false, sub_zero]
  by_cases hT : n77_ak2_T n = 0
  · rw [hz n hT, norm_zero]; exact h0
  have h23 := n77_ak4_T_far hn hT
  refine (hb n hn).trans ?_
  rw [n77_ak2_norm_T, div_div]
  gcongr
  calc |(n : ℝ)| ^ 3 * 23 ^ (s - 3) ≤ |(n : ℝ)| ^ 3 * |(n : ℝ)| ^ (s - 3) := by gcongr
    _ = |(n : ℝ)| ^ s := by rw [← pow_add]; congr 1; omega

/-- `M_m = (−1)^m√2·m!·(12/π²)^{m+1}`. -/
def n77_ak4_M (m : ℕ) : ℂ := (-1) ^ m * √2 * (m ! : ℂ) * (12 / (π : ℂ) ^ 2) ^ (m + 1)

/-- **The large-order law** `f̂_m = (−1)^m√2·m!(12/π²)^{m+1}(1 + O(23^{−m}))`:
`|f̂_m − M_m| ≤ 529·L_{|T|}(3)·23^{−m}·|M_m|` for `m ≥ 2` (given Cohen's symmetry). -/
theorem n77_ak4_fc_large (h : n77_ak2_Cohen) {m : ℕ} (hm : 2 ≤ m) :
    ‖n77_ae1_fc m - n77_ak4_M m‖ ≤ 529 * n77_ae1_LT 3 / 23 ^ m * ‖n77_ak4_M m‖ := by
  have hs := n77_ak3_sqrt2_ne
  have hr := n77_ak4_sqrt2_sq
  have hpi : (π : ℂ) ≠ 0 := ofReal_ne_zero.2 Real.pi_ne_zero
  have h23 : (23 : ℝ) ^ m = 23 ^ (m + 1 - 3) * 529 := by
    rw [← show (23 : ℝ) ^ 2 = 529 by norm_num, ← pow_add]; congr 1; omega
  -- `f̂_m = M_m·L`, with `L` the critical value
  obtain ⟨L, hL, hbd⟩ : ∃ L : ℂ, n77_ae1_fc m = n77_ak4_M m * L ∧
      ‖L - 1‖ ≤ n77_ae1_LT 3 / 23 ^ (m + 1 - 3) := by
    obtain ⟨k, rfl | rfl⟩ := Nat.even_or_odd' m
    · refine ⟨n77_ak4_Lodd ((2 * k + 1 : ℕ) : ℂ), ?_, ?_⟩
      · rw [(n77_ak4_Lval h k).1, n77_ak4_M]
        have hf : ((2 * k) ! : ℂ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero _
        have e2 : ((-1 : ℂ)) ^ (2 * k) = 1 := by rw [pow_mul]; simp
        rw [e2, div_pow, show 4 * k + 2 = 2 * (2 * k + 1) by ring, pow_mul]
        field_simp
      · refine n77_ak4_L_sub_one (by omega) (n77_ak4_Lodd_hasSum (by omega)) ?_ ?_ ?_
        · simp [n77_ak4_T_one]
        · intro n _
          rw [norm_div, norm_mul, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
          have : ‖(n.sign : ℂ)‖ ≤ 1 := by
            rcases Int.sign_trichotomy n with h | h | h <;> simp [h]
          calc ‖(n.sign : ℂ)‖ * ‖n77_ak2_T n‖ / |(n : ℝ)| ^ (2 * k + 1) ≤
              1 * ‖n77_ak2_T n‖ / |(n : ℝ)| ^ (2 * k + 1) := by gcongr
            _ = _ := by rw [one_mul]
        · intro n hn; simp [hn]
    · refine ⟨n77_ak4_Leven ((2 * k + 2 : ℕ) : ℂ), ?_, ?_⟩
      · rw [(n77_ak4_Lval h k).2, n77_ak4_M]
        have hf : ((2 * k + 1) ! : ℂ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero _
        have e2 : ((-1 : ℂ)) ^ (2 * k) = 1 := by rw [pow_mul]; simp
        rw [pow_succ (-1 : ℂ), e2, div_pow, show 4 * k + 4 = 2 * (2 * k + 1 + 1) by ring, pow_mul]
        field_simp
      · rw [show 2 * k + 1 + 1 = 2 * k + 2 by ring]
        refine n77_ak4_L_sub_one (by omega) (n77_ak4_Leven_hasSum (by omega)) ?_ ?_ ?_
        · simp [n77_ak4_T_one]
        · intro n _
          rw [norm_div, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
        · intro n hn; simp [hn]
  rw [hL, show n77_ak4_M m * L - n77_ak4_M m = n77_ak4_M m * (L - 1) by ring, norm_mul,
    mul_comm]
  gcongr
  calc ‖L - 1‖ ≤ n77_ae1_LT 3 / 23 ^ (m + 1 - 3) := hbd
    _ = _ := by rw [h23]; field_simp

/-- **Lemma P411 (3)** (given Cohen's symmetry): for every `k ≥ 0`,
`L_odd(2k + 1) = π^{4k+2}/(√2·12^{2k+1}(2k)!)·f̂_{2k}` and
`L_even(2k + 2) = −π^{4k+4}/(√2·12^{2k+2}(2k+1)!)·f̂_{2k+1}`; and the large-order law
`|f̂_m − (−1)^m√2·m!(12/π²)^{m+1}| ≤ 529·L_{|T|}(3)·23^{−m}·|(−1)^m√2·m!(12/π²)^{m+1}|`, `m ≥ 2`.

Scope: `L_odd`, `L_even` are `(24√2)^{−s}` times the continued Dirichlet series `maassLD` of the
rescaled data (entire); they are the Dirichlet series over `n ∈ 24ℤ + 1` for integers `s ≥ 3`
(`n77_ak4_Lodd_hasSum`, `n77_ak4_Leven_hasSum`), so `L_odd(1)` and `L_even(2)` are values of
the continuation (the text calls `L_even(2)` absolutely convergent, which needs a bound on `T(n)`
not formalised here); Cohen's symmetry enters on the imaginary axis (`n77_ak2_Cohen`); `f̂_j` is
`n77_ae1_fc j`; the `O(23^{−m})` of the text is made explicit.
[formalises: v289 Lemma P411 (3, given Cohen 1988 symmetry)] -/
theorem n77_ak4_P411_three (h : n77_ak2_Cohen) :
    (∀ k : ℕ, n77_ak4_Lodd ((2 * k + 1 : ℕ) : ℂ) =
        (π : ℂ) ^ (4 * k + 2) / (√2 * 12 ^ (2 * k + 1) * ((2 * k) ! : ℂ)) * n77_ae1_fc (2 * k) ∧
      n77_ak4_Leven ((2 * k + 2 : ℕ) : ℂ) = -((π : ℂ) ^ (4 * k + 4) /
        (√2 * 12 ^ (2 * k + 2) * ((2 * k + 1) ! : ℂ))) * n77_ae1_fc (2 * k + 1)) ∧
    ∀ m : ℕ, 2 ≤ m →
      ‖n77_ae1_fc m - n77_ak4_M m‖ ≤ 529 * n77_ae1_LT 3 / 23 ^ m * ‖n77_ak4_M m‖ :=
  ⟨n77_ak4_Lval h, fun _ hm ↦ n77_ak4_fc_large h hm⟩

end MockTheta.N77
