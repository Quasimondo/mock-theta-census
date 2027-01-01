module

public import MockTheta.N60DThm201
public import MockTheta.N65DP199c
public import MockTheta.Theorem226
import Mathlib.Tactic

/-!
# v192 Theorem 201, whole: the comparison with the series `C(n)` of Conjecture 2

The last sentence of Theorem 201 of v192 says that the terms of the proved expansion are those
of the series `C(n)` of Conjecture 2 of the note, with `I_{k+1/2}` in place of `I_{−k−1/2}`, the
two differing by a relative `O(e^{−2√(Vn)})`. This is a checkable statement with two parts:
the coefficients agree, `b_k = β_k` (`MockTheta.V213.corollary75`, v213), and
`𝔅^{½}_k(A₁, n) − (A₁/n)^{(2k+1)/4}I_{k+1/2}(2√(A₁n)) = O(e^{−√(Vn)})` (Lemma P199 (c),
`MockTheta.N65.n65d_p199_cK`, `n65d_p199_cO`). Together with the first formula they give the
expansion in the form of the conjecture, `c(n) = C_J(n) + O(n^{−(J+1)/2}e^{√(Vn)})` with
`C_J(n) = (−1)ⁿ√π·Re[(1 + i)(2/√3)^{1/2}Σ_{k<J} β_k(A₁/n)^{(2k+1)/4}I_{k+1/2}(2√(A₁n))]`
(`n69_e_thm201_CJ`).
-/

@[expose] public section

open Complex Real Set Filter Topology MockTheta.N60 MockTheta.N65
open MockTheta.V210

noncomputable section

namespace MockTheta.N69

/-- The coefficients `β_k = 2^k·a_k(½, ¼; e^{−2πi/3})` of the series `C(n)` of Conjecture 2
(the note's notation, through the recipe (S), `V213.aS`). -/
def n69_e_beta (k : ℕ) : ℂ := 2 ^ k * V213.aS (1 / 2) (1 / 4) (cexp (-(2 * π / 3 * I))) k

/-- The term `(A₁/n)^{(2k+1)/4}I_{k+1/2}(2√(A₁n))` of the series `C(n)` of Conjecture 2. -/
def n69_e_Iterm (k : ℕ) (n : ℝ) : ℂ :=
  (AV / n) ^ ((2 * k + 1) / 4 : ℂ) * n65d_besselI ((k : ℂ) + 1 / 2) (2 * (AV * n) ^ (1 / 2 : ℂ))

lemma n69_e_AV_ne : AV ≠ 0 := by
  rw [AV]; have : (0 : ℝ) < Vcl / 2 := by linarith [Vcl_ge]
  exact mul_ne_zero I_ne_zero (by exact_mod_cast this.ne')

/-- `𝔅^{½}_k(A₁, n) − (A₁/n)^{(2k+1)/4}I_{k+1/2}(2√(A₁n)) = O(e^{−√(Vn)})` for `n ≥ 1`. -/
lemma n69_e_B_sub_Iterm (k : ℕ) : ∃ C : ℝ, 0 ≤ C ∧ ∀ n : ℝ, 1 ≤ n →
    ‖n60d_B AV n k - n69_e_Iterm k n‖ ≤ C * Real.exp (-√(Vcl * n)) := by
  obtain ⟨C, hC⟩ := n65d_p199_cO k
  refine ⟨|C|, abs_nonneg _, fun n hn ↦ ?_⟩
  rw [n69_e_Iterm, n65d_p199_cK n69_e_AV_ne (by linarith) k]
  exact (hC n hn).trans (by gcongr; exact le_abs_self C)

/-- `e^{−√(Vn)} ≤ ((J+1)!/(2√V)^{J+1})·n^{−(J+1)/2}·e^{√(Vn)}` for `n > 0`. -/
lemma n69_e_exp_le (J : ℕ) {n : ℝ} (hn : 0 < n) :
    Real.exp (-√(Vcl * n)) ≤ ((J + 1).factorial / (2 * √Vcl) ^ (J + 1)) *
      n ^ (-((J : ℝ) + 1) / 2) * Real.exp (√(Vcl * n)) := by
  have hV : 0 < Vcl := by linarith [Vcl_ge]
  set a : ℝ := √(Vcl * n)
  have ha : a = √Vcl * √n := Real.sqrt_mul hV.le n
  have ha0 : 0 < a := Real.sqrt_pos.2 (mul_pos hV hn)
  have hy := n60d_pow_le_exp (J + 1) (by positivity : (0 : ℝ) ≤ 2 * a)
  have hrp : n ^ (-((J : ℝ) + 1) / 2) = ((√n) ^ (J + 1))⁻¹ := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast, ← Real.rpow_mul hn.le, ← Real.rpow_neg hn.le]
    congr 1; push_cast; ring
  have hya : (2 * a) ^ (J + 1) = (2 * √Vcl) ^ (J + 1) * (√n) ^ (J + 1) := by
    rw [ha, ← mul_pow]; ring
  have hpos : 0 < (2 * a) ^ (J + 1) := by positivity
  rw [hrp, show ((J + 1).factorial / (2 * √Vcl) ^ (J + 1) : ℝ) * ((√n) ^ (J + 1))⁻¹ *
      Real.exp a = (J + 1).factorial * Real.exp a / (2 * a) ^ (J + 1) by
    rw [hya]; field_simp]
  rw [le_div_iff₀ hpos]
  have he : Real.exp (2 * a) = Real.exp a * Real.exp a := by rw [← Real.exp_add]; ring_nf
  have he2 : Real.exp (-a) * Real.exp a = 1 := by rw [← Real.exp_add]; simp
  calc Real.exp (-a) * (2 * a) ^ (J + 1) ≤ Real.exp (-a) * ((J + 1).factorial *
        Real.exp (2 * a)) := by gcongr
    _ = (J + 1).factorial * Real.exp a * (Real.exp (-a) * Real.exp a) := by rw [he]; ring
    _ = _ := by rw [he2, mul_one]

/-- Theorem 201 in the form of Conjecture 2: `c(n) = C_J(n) + O(n^{−(J+1)/2}e^{√(Vn)})`. -/
theorem n69_e_thm201_CJ (J : ℕ) : ∃ C N : ℝ, ∀ n : ℕ, N ≤ n →
    |N55.n55_c n - (-1) ^ n * √π * ((1 + I) * (n60d_s : ℂ) *
        ∑ k ∈ Finset.range J, n69_e_beta k * n69_e_Iterm k n).re| ≤
      C * (n : ℝ) ^ (-((J : ℝ) + 1) / 2) * Real.exp (√(Vcl * n)) := by
  obtain ⟨C₀, N₀, h₀⟩ := n60_theorem201.1 J
  choose Ck hCk0 hCk using n69_e_B_sub_Iterm
  set S : ℝ := ∑ k ∈ Finset.range J, ‖V190.bP k‖ * Ck k
  set W : ℝ := ‖(1 + I) * (n60d_s : ℂ)‖
  set Ke : ℝ := (J + 1).factorial / (2 * √Vcl) ^ (J + 1)
  have hS : 0 ≤ S := Finset.sum_nonneg fun k _ ↦ mul_nonneg (norm_nonneg _) (hCk0 k)
  have hKe : 0 ≤ Ke := by positivity
  refine ⟨C₀ + √π * W * S * Ke, max N₀ 1, fun n hn ↦ ?_⟩
  have hn1 : (1 : ℝ) ≤ n := (le_max_right _ _).trans hn
  have hn0 : (0 : ℝ) < n := by linarith
  have hb := h₀ n ((le_max_left _ _).trans hn)
  set XB := ∑ j ∈ Finset.range J, V190.bP j * n60d_B AV n j
  set XI := ∑ k ∈ Finset.range J, n69_e_beta k * n69_e_Iterm k n
  have hdiff : XB - XI = ∑ k ∈ Finset.range J, V190.bP k * (n60d_B AV n k - n69_e_Iterm k n) := by
    simp only [XB, XI, ← Finset.sum_sub_distrib, mul_sub]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [n69_e_beta, (V213.corollary75 k).2]
  have hnorm : ‖XB - XI‖ ≤ S * Real.exp (-√(Vcl * n)) := by
    rw [hdiff, Finset.sum_mul]
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun k _ ↦ ?_)
    rw [norm_mul, mul_assoc]
    exact mul_le_mul_of_nonneg_left (hCk k n hn1) (norm_nonneg _)
  have hre : |((1 + I) * (n60d_s : ℂ) * XB).re - ((1 + I) * (n60d_s : ℂ) * XI).re| ≤
      W * (S * Real.exp (-√(Vcl * n))) := by
    rw [← Complex.sub_re, ← mul_sub]
    refine (Complex.abs_re_le_norm _).trans ?_
    rw [norm_mul]
    exact mul_le_mul_of_nonneg_left hnorm (norm_nonneg _)
  have hsgn : |((-1 : ℝ) ^ n * √π)| = √π := by
    rw [abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul,
      abs_of_nonneg (Real.sqrt_nonneg _)]
  have hE := n69_e_exp_le J hn0
  have hP : 0 ≤ (n : ℝ) ^ (-((J : ℝ) + 1) / 2) * Real.exp (√(Vcl * n)) := by positivity
  calc |N55.n55_c n - (-1) ^ n * √π * ((1 + I) * (n60d_s : ℂ) * XI).re|
      = |(N55.n55_c n - (-1) ^ n * √π * ((1 + I) * (n60d_s : ℂ) * XB).re) +
          ((-1) ^ n * √π) * (((1 + I) * (n60d_s : ℂ) * XB).re -
            ((1 + I) * (n60d_s : ℂ) * XI).re)| := by ring_nf
    _ ≤ |N55.n55_c n - (-1) ^ n * √π * ((1 + I) * (n60d_s : ℂ) * XB).re| +
          √π * (W * (S * Real.exp (-√(Vcl * n)))) := by
        refine (abs_add_le _ _).trans (add_le_add le_rfl ?_)
        rw [abs_mul, hsgn]
        exact mul_le_mul_of_nonneg_left hre (Real.sqrt_nonneg _)
    _ ≤ C₀ * (n : ℝ) ^ (-((J : ℝ) + 1) / 2) * Real.exp (√(Vcl * n)) +
          √π * (W * (S * (Ke * (n : ℝ) ^ (-((J : ℝ) + 1) / 2) * Real.exp (√(Vcl * n))))) := by
        gcongr
    _ = _ := by ring

/-- **Theorem 201** of v192: for every `J ≥ 1`, as `n → ∞`, `c(n) = (−1)ⁿ√π·Re[(1 + i)·
(2/√3)^{1/2}·Σ_{j<J} b_j𝔅^{½}_j(A₁, n)] + O(n^{−(J+1)/2}e^{√(Vn)})`; for `J = 1`,
`c(n) = (−1)ⁿ3^{−1/4}n^{−1/2}e^{√(Vn)}[cos(√(Vn) + π/4) + O(n^{−1/2})]`; and the terms are those
of the series `C(n)` of Conjecture 2: `b_k = β_k`, and `𝔅^{½}_k(A₁, n)` differs from
`(A₁/n)^{(2k+1)/4}I_{k+1/2}(2√(A₁n))` by `O(e^{−√(Vn)})`, so that
`c(n) = C_J(n) + O(n^{−(J+1)/2}e^{√(Vn)})` with `C_J` the first `J` terms of `C(n)`.

Scope: the first two clauses are `N60.n60_theorem201` (see its Scope for the notation: `c(n)` is
`N55.n55_c`, `V = Vcl`, `A₁ = AV`, `b_j = V190.bP j`, `𝔅^{½}_j = n60d_B`). The comparison clause
is read as mathematical content: `β_k = 2^k·a_k(½, ¼; e^{−2πi/3})` (`n69_e_beta`) equals `b_k`
by Corollary 75 of v213 (proved in Lean, `V213.corollary75`; v192 itself relies on the check
`j ≤ 20` of v190), `I_ν` is the series `N65.n65d_besselI`, the text's "relative
`O(e^{−2√(Vn)})`" is stated as the absolute bound `O(e^{−√(Vn)})` for `n ≥ 1` (the terms being of
size `≍ n^{−(k+1)/2}e^{√(Vn)}`), and the resulting expansion with `C_J(n)` is the fifth clause.
[formalises: v192 Theorem 201] -/
theorem n69_e_theorem201 :
    (∀ J : ℕ, ∃ C N : ℝ, ∀ n : ℕ, N ≤ n →
      |N55.n55_c n - (-1) ^ n * √π * ((1 + I) * (n60d_s : ℂ) *
          ∑ j ∈ Finset.range J, V190.bP j * n60d_B AV n j).re| ≤
        C * (n : ℝ) ^ (-((J : ℝ) + 1) / 2) * Real.exp (√(Vcl * n))) ∧
    (∃ C : ℝ, ∃ N : ℕ, ∀ n : ℕ, N ≤ n → ∃ ε : ℝ, |ε| ≤ C / √n ∧
      N55.n55_c n = (-1) ^ n * ((3 : ℝ) ^ (-(1 / 4 : ℝ)) / √n * Real.exp (√(Vcl * n))) *
        (Real.cos (√(Vcl * n) + π / 4) + ε)) ∧
    (∀ k : ℕ, V190.bP k = n69_e_beta k) ∧
    (∀ k : ℕ, ∃ C : ℝ, ∀ n : ℝ, 1 ≤ n →
      ‖n60d_B AV n k - n69_e_Iterm k n‖ ≤ C * Real.exp (-√(Vcl * n))) ∧
    (∀ J : ℕ, ∃ C N : ℝ, ∀ n : ℕ, N ≤ n →
      |N55.n55_c n - (-1) ^ n * √π * ((1 + I) * (n60d_s : ℂ) *
          ∑ k ∈ Finset.range J, n69_e_beta k * n69_e_Iterm k n).re| ≤
        C * (n : ℝ) ^ (-((J : ℝ) + 1) / 2) * Real.exp (√(Vcl * n))) :=
  ⟨n60_theorem201.1, n60_theorem201.2, fun k ↦ (V213.corollary75 k).2,
    fun k ↦ (n69_e_B_sub_Iterm k).imp fun _ h ↦ h.2, n69_e_thm201_CJ⟩

end MockTheta.N69
