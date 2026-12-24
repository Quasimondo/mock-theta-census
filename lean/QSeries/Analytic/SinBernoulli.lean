module

public import Mathlib.NumberTheory.BernoulliPolynomials
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
public import Mathlib.Analysis.Complex.Exponential
public import Mathlib.Topology.Algebra.Polynomial
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.Tactic

/-!
# The Bernoulli expansion of `θ/sin θ` with a remainder bound

Notation: `B_n(x) = (Polynomial.bernoulli n).eval x` (Mathlib's Bernoulli polynomials),
`c_j = B_{2j}(½)·(−4)^j/(2j)!` (`sb_c`), so that `Σ_j c_j θ^{2j} = Σ_j B_{2j}(½)(2iθ)^{2j}/(2j)!`
is the Taylor series of `θ/sin θ` (from `(t/2)/sinh(t/2) = Σ_n B_n(½)tⁿ/n!`).

* `sb_rec_rat`: `Σ_{j ≤ M} B_{2j}(½)/(2j)!·4^{−(M−j)}/(2(M−j)+1)! = [M = 0]`, the coefficient
  of `X^{2M+1}` in `(Σ B_n(½)Xⁿ/n!)·(e^{X/2} − e^{−X/2}) = X` (from Mathlib's
  `Polynomial.bernoulli_generating_function`);
* `sb_rec`: `Σ_{j ≤ m} c_j·(−1)^{m−j}/(2(m−j)+1)! = [m = 0]`, i.e. `(Σ c_jθ^{2j})·(sin θ/θ) = 1`
  formally;
* `sb_sin_taylor`: `|sin θ − Σ_{k<K} (−1)^kθ^{2k+1}/(2k+1)!| ≤ |θ|^{2K+1}e^{|θ|}`;
* `sb_theta_div_sin`: for every `K` there is `A_K ≥ 0` with
  `|θ/sin θ − Σ_{j<K} c_jθ^{2j}| ≤ A_K·θ^{2K}` for `0 < |θ| ≤ π/2`;
* `sb_div_expansion`: the general step (`u/g(u)` for `g(u) = u·Σ s_k u^{2k} + O(|u|^{2K+1})`
  with `|g(u)| ≥ κ|u|`, `Σ c_jXʲ` the formal inverse of `Σ s_kXᵏ`);
* `sb_sinh_taylor`, `sb_u_div_sinh`: `u/sinh u = Σ_{j<K} B_{2j}(½)·4^j/(2j)!·u^{2j} + O(u^{2K})`
  on `0 < |u| ≤ 1` (`sb_ch j = B_{2j}(½)4^j/(2j)! = (−1)^j c_j`);
* `sb_inv_sinh`: for `K ≥ 1` and all real `u ≠ 0`,
  `|1/sinh u − Σ_{j<K} B_{2j}(½)·4^j/(2j)!·u^{2j}/u| ≤ C_K|u|^{2K−1}`.
-/

@[expose] public section

open Finset PowerSeries
open scoped Real Nat

noncomputable section

namespace QSeries.Analytic

/-- `Σ_{k < 2M+2} f k = Σ_{j < M+1} (f (2j) + f (2j+1))`. -/
lemma sb_sum_range_even_odd {β : Type*} [AddCommMonoid β] (f : ℕ → β) (M : ℕ) :
    ∑ k ∈ range (2 * M + 2), f k = ∑ j ∈ range (M + 1), (f (2 * j) + f (2 * j + 1)) := by
  induction M with
  | zero => simp [sum_range_succ]
  | succ M ih =>
    rw [show 2 * (M + 1) + 2 = 2 * M + 2 + 1 + 1 by ring, sum_range_succ, sum_range_succ, ih,
      sum_range_succ (n := M + 1)]
    rw [show 2 * (M + 1) = 2 * M + 2 by ring]
    abel

/-- The formal identity behind `θ/sin θ`: the coefficient of `X^{2M+1}` in
`(Σ B_n(½)Xⁿ/n!)·(e^{X/2} − e^{−X/2}) = X`. -/
theorem sb_rec_rat (M : ℕ) :
    ∑ j ∈ range (M + 1), (Polynomial.bernoulli (2 * j)).eval (1 / 2 : ℚ) / (2 * j)! *
      ((1 / 4 : ℚ) ^ (M - j) / (2 * (M - j) + 1)!) = if M = 0 then 1 else 0 := by
  set G : ℚ⟦X⟧ := mk fun n ↦ Polynomial.aeval (1 / 2 : ℚ) ((1 / n ! : ℚ) • Polynomial.bernoulli n)
    with hG
  set E : ℚ⟦X⟧ := rescale (1 / 2 : ℚ) (exp ℚ) with hE
  set E' : ℚ⟦X⟧ := rescale (-1 / 2 : ℚ) (exp ℚ) with hE'
  have gen : G * (exp ℚ - 1) = X * E := Polynomial.bernoulli_generating_function (1 / 2 : ℚ)
  have h1 : E * E' = 1 := by
    rw [hE, hE', exp_mul_exp_eq_exp_add]; norm_num
  have h2 : E * E = exp ℚ := by
    rw [hE, exp_mul_exp_eq_exp_add]; norm_num
  have key : G * (E - E') = X := by linear_combination E' * gen + G * E' * h2 + (X - G * E) * h1
  have hc := congrArg (coeff (2 * M + 1)) key
  rw [coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk,
    Nat.succ_eq_add_one, show 2 * M + 1 + 1 = 2 * M + 2 by ring, sb_sum_range_even_odd,
    coeff_X] at hc
  have hr : (if 2 * M + 1 = 1 then (1 : ℚ) else 0) = if M = 0 then 1 else 0 := by
    congr 1; apply propext; omega
  rw [hr] at hc
  rw [← hc]
  refine sum_congr rfl fun j hj ↦ ?_
  have hjM : j ≤ M := Nat.lt_succ_iff.1 (mem_range.1 hj)
  have e1 : 2 * M + 1 - 2 * j = 2 * (M - j) + 1 := by omega
  have e2 : 2 * M + 1 - (2 * j + 1) = 2 * (M - j) := by omega
  simp only [hG, hE, hE', coeff_mk, map_sub, coeff_rescale, coeff_exp, e1, e2]
  simp only [Polynomial.aeval_def, Polynomial.eval₂_smul, Algebra.algebraMap_self,
    Polynomial.eval₂_id, eq_ratCast, Rat.cast_id]
  rw [pow_mul, pow_mul, pow_succ, pow_succ]
  norm_num
  ring_nf
  rw [show (M - j) * 2 = 2 * (M - j) by ring, pow_mul]
  norm_num

/-- The Taylor coefficients of `θ/sin θ`: `c_j = B_{2j}(½)·(−4)^j/(2j)!`. -/
def sb_c (j : ℕ) : ℝ :=
  (Rat.cast ((Polynomial.bernoulli (2 * j)).eval (1 / 2)) : ℝ) * (-4) ^ j / (2 * j)!

/-- The Taylor coefficients of `sin θ/θ`: `s_k = (−1)^k/(2k+1)!`. -/
def sb_s (k : ℕ) : ℝ := (-1) ^ k / (2 * k + 1)!

/-- `Σ_{j ≤ m} c_j·s_{m−j} = [m = 0]`. -/
theorem sb_rec (m : ℕ) :
    ∑ j ∈ range (m + 1), sb_c j * sb_s (m - j) = if m = 0 then 1 else 0 := by
  have h := congrArg (fun q : ℚ ↦ (q : ℝ) * (-4) ^ m) (sb_rec_rat m)
  push_cast at h
  rw [sum_mul] at h
  have hr : (((if m = 0 then (1 : ℚ) else 0 : ℚ) : ℝ) * (-4) ^ m) = if m = 0 then 1 else 0 := by
    split_ifs with hm <;> simp [hm]
  rw [hr] at h
  rw [← h]
  refine sum_congr rfl fun j hj ↦ ?_
  have hjm : j ≤ m := Nat.lt_succ_iff.1 (mem_range.1 hj)
  have e : (-4 : ℝ) ^ m = (-4) ^ j * (-4) ^ (m - j) := by
    rw [← pow_add, Nat.add_sub_cancel' hjm]
  have e2 : (1 / 4 : ℝ) ^ (m - j) * (-4) ^ (m - j) = (-1) ^ (m - j) := by
    rw [← mul_pow]; norm_num
  rw [sb_c, sb_s, e]
  linear_combination (-((Rat.cast ((Polynomial.bernoulli (2 * j)).eval (1 / 2)) : ℝ) * (-4) ^ j /
    (2 * j)! / (2 * (m - j) + 1)!)) * e2

/-- The coefficients of `Σ_{j<K} a_j Xʲ`. -/
lemma sb_coeff_sum (a : ℕ → ℝ) (K i : ℕ) :
    (∑ j ∈ range K, Polynomial.C (a j) * Polynomial.X ^ j).coeff i = if i < K then a i else 0 := by
  rw [Polynomial.finsetSum_coeff]
  simp only [Polynomial.coeff_C_mul_X_pow]
  rw [sum_ite_eq]
  simp [mem_range]

/-- `(Σ_{j<K} c_j Xʲ)·(Σ_{k<K} s_k Xᵏ) = 1 + X^K·Q`. -/
lemma sb_poly_dvd (K : ℕ) :
    Polynomial.X ^ K ∣ (∑ j ∈ range K, Polynomial.C (sb_c j) * Polynomial.X ^ j) *
      (∑ k ∈ range K, Polynomial.C (sb_s k) * Polynomial.X ^ k) - 1 := by
  rw [Polynomial.X_pow_dvd_iff]
  intro d hd
  rw [Polynomial.coeff_sub, Polynomial.coeff_mul, Polynomial.coeff_one,
    Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
  have h := sb_rec d
  rw [← h, sub_eq_zero]
  refine sum_congr rfl fun j hj ↦ ?_
  have hjd : j ≤ d := Nat.lt_succ_iff.1 (mem_range.1 hj)
  simp only [sb_coeff_sum, show j < K by omega, show d - j < K by omega, ↓reduceIte]

/-- The Taylor expansion of `sin` with remainder:
`|sin θ − Σ_{k<K} (−1)^kθ^{2k+1}/(2k+1)!| ≤ |θ|^{2K+1}e^{|θ|}`. -/
theorem sb_sin_taylor (θ : ℝ) (K : ℕ) :
    |Real.sin θ - ∑ k ∈ range K, θ * (sb_s k * (θ ^ 2) ^ k)| ≤
      |θ| ^ (2 * K + 1) * Real.exp |θ| := by
  have h := Complex.norm_exp_sub_sum_le_norm_mul_exp ((θ : ℂ) * Complex.I) (2 * K + 1)
  have hn : ‖(θ : ℂ) * Complex.I‖ = |θ| := by
    rw [norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Real.norm_eq_abs]
  rw [hn] at h
  refine le_trans (le_of_eq ?_) ((Complex.abs_im_le_norm _).trans h)
  congr 1
  rw [Complex.sub_im, Complex.exp_ofReal_mul_I_im]
  congr 1
  rw [Complex.im_sum]
  clear h hn
  induction K with
  | zero => simp
  | succ K ih =>
    rw [show 2 * (K + 1) + 1 = 2 * K + 1 + 1 + 1 by ring, sum_range_succ, sum_range_succ,
      sum_range_succ, ih]
    have e1 : ((θ : ℂ) * Complex.I) ^ (2 * K + 1) =
        (((-1) ^ K * θ ^ (2 * K + 1) : ℝ) : ℂ) * Complex.I := by
      rw [mul_pow, pow_succ Complex.I, pow_mul, Complex.I_sq]; push_cast; ring
    have e2 : ((θ : ℂ) * Complex.I) ^ (2 * K + 1 + 1) =
        (((-1) ^ (K + 1) * θ ^ (2 * K + 2) : ℝ) : ℂ) := by
      rw [mul_pow, show 2 * K + 1 + 1 = 2 * (K + 1) by ring, pow_mul Complex.I, Complex.I_sq]
      push_cast
      ring
    rw [e1, e2]
    have f1 : ((((-1) ^ K * θ ^ (2 * K + 1) : ℝ) : ℂ) * Complex.I / ((2 * K + 1)! : ℂ)).im =
        (-1) ^ K * θ ^ (2 * K + 1) / (2 * K + 1)! := by
      rw [show (((2 * K + 1)! : ℕ) : ℂ) = (((2 * K + 1)! : ℝ) : ℂ) by norm_cast,
        Complex.div_ofReal_im, Complex.mul_I_im, Complex.ofReal_re]
    have f2 : ((((-1) ^ (K + 1) * θ ^ (2 * K + 2) : ℝ) : ℂ) / ((2 * K + 1 + 1)! : ℂ)).im = 0 := by
      rw [show (((2 * K + 1 + 1)! : ℕ) : ℂ) = (((2 * K + 1 + 1)! : ℝ) : ℂ) by norm_cast,
        Complex.div_ofReal_im, Complex.ofReal_im, zero_div]
    rw [f1, f2, sb_s]
    rw [← pow_mul, show 2 * K + 1 = 2 * K + 1 by rfl]
    ring

/-- The Bernoulli expansion of `θ/sin θ` on `(0, π/2]` with an `O(θ^{2K})` remainder. -/
theorem sb_theta_div_sin_pos (K : ℕ) :
    ∃ A : ℝ, 0 ≤ A ∧ ∀ θ : ℝ, 0 < θ → θ ≤ π / 2 →
      |θ / Real.sin θ - ∑ j ∈ range K, sb_c j * θ ^ (2 * j)| ≤ A * θ ^ (2 * K) := by
  obtain ⟨Q, hQ⟩ := sb_poly_dvd K
  set P := ∑ j ∈ range K, Polynomial.C (sb_c j) * Polynomial.X ^ j with hP
  set T := ∑ k ∈ range K, Polynomial.C (sb_s k) * Polynomial.X ^ k with hT
  obtain ⟨CQ, hCQ⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := (π / 2) ^ 2)).exists_bound_of_continuousOn
    (Q.continuous (R := ℝ)).continuousOn
  obtain ⟨CP, hCP⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := (π / 2) ^ 2)).exists_bound_of_continuousOn
    (P.continuous (R := ℝ)).continuousOn
  have hpi := Real.pi_pos
  refine ⟨π / 2 * (max CQ 0 + max CP 0 * Real.exp (π / 2)), by positivity, fun θ h0 h1 ↦ ?_⟩
  set y := θ ^ 2 with hy
  have hys : y ∈ Set.Icc (0 : ℝ) ((π / 2) ^ 2) :=
    ⟨by positivity, pow_le_pow_left₀ h0.le h1 2⟩
  have hev := congrArg (Polynomial.eval y) hQ
  simp only [Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_one, Polynomial.eval_pow,
    Polynomial.eval_X] at hev
  have hPe : P.eval y = ∑ j ∈ range K, sb_c j * θ ^ (2 * j) := by
    rw [hP, Polynomial.eval_finsetSum]
    refine sum_congr rfl fun j _ ↦ ?_
    rw [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X, hy,
      ← pow_mul]
  have hTe : θ * T.eval y = ∑ k ∈ range K, θ * (sb_s k * (θ ^ 2) ^ k) := by
    rw [hT, Polynomial.eval_finsetSum, mul_sum]
    refine sum_congr rfl fun k _ ↦ ?_
    rw [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X]
  have hsin := sb_sin_taylor θ K
  rw [← hTe, abs_of_pos h0] at hsin
  rw [← hPe]
  set p := P.eval y
  set q := Q.eval y
  set ρ := Real.sin θ - θ * T.eval y with hρ
  have hs := Real.mul_le_sin h0.le h1
  have hsp : 0 < Real.sin θ := lt_of_lt_of_le (by positivity) hs
  have key : θ / Real.sin θ - p = (-(θ * y ^ K * q) - p * ρ) / Real.sin θ := by
    field_simp
    rw [hρ]
    linear_combination (-θ) * hev
  have hq : |q| ≤ max CQ 0 := (by simpa using hCQ y hys : |q| ≤ CQ).trans (le_max_left _ _)
  have hp : |p| ≤ max CP 0 := (by simpa using hCP y hys : |p| ≤ CP).trans (le_max_left _ _)
  have hyK : y ^ K = θ ^ (2 * K) := by rw [hy, ← pow_mul]
  have hθK : θ ^ (2 * K + 1) = θ * θ ^ (2 * K) := by rw [pow_succ]; ring
  have he : Real.exp θ ≤ Real.exp (π / 2) := Real.exp_le_exp.2 h1
  have hnum : |-(θ * y ^ K * q) - p * ρ| ≤
      θ * θ ^ (2 * K) * (max CQ 0 + max CP 0 * Real.exp (π / 2)) := by
    have hθ2 : 0 ≤ θ ^ (2 * K) := by positivity
    calc |-(θ * y ^ K * q) - p * ρ| ≤ |θ * y ^ K * q| + |p * ρ| := by
          rw [sub_eq_add_neg]
          exact (abs_add_le _ _).trans (by rw [abs_neg, abs_neg])
      _ ≤ θ * θ ^ (2 * K) * max CQ 0 + max CP 0 * (θ * θ ^ (2 * K) * Real.exp (π / 2)) := by
          rw [abs_mul, abs_mul, abs_mul, abs_of_pos h0, hyK, abs_of_nonneg hθ2]
          gcongr
          calc |ρ| ≤ θ ^ (2 * K + 1) * Real.exp θ := hsin
              _ ≤ θ * θ ^ (2 * K) * Real.exp (π / 2) := by rw [hθK]; gcongr
      _ = _ := by ring
  rw [key, abs_div, abs_of_pos hsp, div_le_iff₀ hsp]
  refine hnum.trans ?_
  have hA : 0 ≤ θ ^ (2 * K) * (max CQ 0 + max CP 0 * Real.exp (π / 2)) := by positivity
  have e : 2 / π * θ * (π / 2) = θ := by field_simp
  calc θ * θ ^ (2 * K) * (max CQ 0 + max CP 0 * Real.exp (π / 2)) =
      (2 / π * θ) * (π / 2) * (θ ^ (2 * K) * (max CQ 0 + max CP 0 * Real.exp (π / 2))) := by
        rw [e]; ring
    _ ≤ Real.sin θ * (π / 2) * (θ ^ (2 * K) * (max CQ 0 + max CP 0 * Real.exp (π / 2))) := by
        gcongr
    _ = _ := by ring

/-- **The Bernoulli expansion of `θ/sin θ`**: for every `K` there is `A_K ≥ 0` such that
`|θ/sin θ − Σ_{j<K} B_{2j}(½)·(−4)^j/(2j)!·θ^{2j}| ≤ A_K·θ^{2K}` for `0 < |θ| ≤ π/2`
(`B_n(x)` = Mathlib's `Polynomial.bernoulli n` evaluated at `x`). -/
theorem sb_theta_div_sin (K : ℕ) :
    ∃ A : ℝ, 0 ≤ A ∧ ∀ θ : ℝ, θ ≠ 0 → |θ| ≤ π / 2 →
      |θ / Real.sin θ - ∑ j ∈ range K,
          (Rat.cast ((Polynomial.bernoulli (2 * j)).eval (1 / 2)) : ℝ) * (-4) ^ j / (2 * j)! *
            θ ^ (2 * j)| ≤ A * θ ^ (2 * K) := by
  obtain ⟨A, hA, h⟩ := sb_theta_div_sin_pos K
  refine ⟨A, hA, fun θ h0 h1 ↦ ?_⟩
  have h2 := h |θ| (abs_pos.2 h0) h1
  simp only [sb_c] at h2
  rcases le_or_gt 0 θ with c | c
  · rwa [abs_of_nonneg c] at h2
  · rw [abs_of_neg c, Real.sin_neg, neg_div_neg_eq] at h2
    simp only [Even.neg_pow (even_two_mul _)] at h2
    exact h2

/-! ### A general division lemma and the hyperbolic companion -/

/-- `(Σ_{j<K} c_j Xʲ)·(Σ_{k<K} s_k Xᵏ) = 1 + X^K·Q` whenever `Σ_{j ≤ m} c_j s_{m−j} = [m = 0]`. -/
lemma sb_poly_dvd_gen {c s : ℕ → ℝ}
    (hrec : ∀ m, ∑ j ∈ range (m + 1), c j * s (m - j) = if m = 0 then 1 else 0) (K : ℕ) :
    Polynomial.X ^ K ∣ (∑ j ∈ range K, Polynomial.C (c j) * Polynomial.X ^ j) *
      (∑ k ∈ range K, Polynomial.C (s k) * Polynomial.X ^ k) - 1 := by
  rw [Polynomial.X_pow_dvd_iff]
  intro d hd
  rw [Polynomial.coeff_sub, Polynomial.coeff_mul, Polynomial.coeff_one,
    Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
  have h := hrec d
  rw [← h, sub_eq_zero]
  refine sum_congr rfl fun j hj ↦ ?_
  have hjd : j ≤ d := Nat.lt_succ_iff.1 (mem_range.1 hj)
  simp only [sb_coeff_sum, show j < K by omega, show d - j < K by omega, ↓reduceIte]

/-- If `g(u) = u·Σ_{k<K} s_k u^{2k} + O(|u|^{2K+1})` and `|g(u)| ≥ κ|u|` on `0 < |u| ≤ L`, and
`Σ c_jX^j` is the formal inverse of `Σ s_kX^k`, then `u/g(u) = Σ_{j<K} c_j u^{2j} + O(u^{2K})`. -/
theorem sb_div_expansion {c s : ℕ → ℝ}
    (hrec : ∀ m, ∑ j ∈ range (m + 1), c j * s (m - j) = if m = 0 then 1 else 0) (K : ℕ)
    {g : ℝ → ℝ} {L κ : ℝ} (hκ : 0 < κ)
    (hg : ∀ u, |u| ≤ L → |g u - ∑ k ∈ range K, u * (s k * (u ^ 2) ^ k)| ≤
      |u| ^ (2 * K + 1) * Real.exp |u|)
    (hlow : ∀ u, u ≠ 0 → |u| ≤ L → κ * |u| ≤ |g u|) :
    ∃ A : ℝ, 0 ≤ A ∧ ∀ u : ℝ, u ≠ 0 → |u| ≤ L →
      |u / g u - ∑ j ∈ range K, c j * u ^ (2 * j)| ≤ A * u ^ (2 * K) := by
  obtain ⟨Q, hQ⟩ := sb_poly_dvd_gen hrec K
  set P := ∑ j ∈ range K, Polynomial.C (c j) * Polynomial.X ^ j with hP
  set T := ∑ k ∈ range K, Polynomial.C (s k) * Polynomial.X ^ k with hT
  obtain ⟨CQ, hCQ⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := L ^ 2)).exists_bound_of_continuousOn
    (Q.continuous (R := ℝ)).continuousOn
  obtain ⟨CP, hCP⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := L ^ 2)).exists_bound_of_continuousOn
    (P.continuous (R := ℝ)).continuousOn
  set B := max CQ 0 + max CP 0 * Real.exp L with hB
  have hB0 : 0 ≤ B := by positivity
  refine ⟨B / κ, by positivity, fun u h0 h1 ↦ ?_⟩
  have hu0 : 0 < |u| := abs_pos.2 h0
  set y := u ^ 2 with hy
  have hys : y ∈ Set.Icc (0 : ℝ) (L ^ 2) := by
    refine ⟨by positivity, ?_⟩
    rw [hy, ← sq_abs]; exact pow_le_pow_left₀ hu0.le h1 2
  have hev := congrArg (Polynomial.eval y) hQ
  simp only [Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_one, Polynomial.eval_pow,
    Polynomial.eval_X] at hev
  have hPe : P.eval y = ∑ j ∈ range K, c j * u ^ (2 * j) := by
    rw [hP, Polynomial.eval_finsetSum]
    refine sum_congr rfl fun j _ ↦ ?_
    rw [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X, hy,
      ← pow_mul]
  have hTe : u * T.eval y = ∑ k ∈ range K, u * (s k * (u ^ 2) ^ k) := by
    rw [hT, Polynomial.eval_finsetSum, mul_sum]
    refine sum_congr rfl fun k _ ↦ ?_
    rw [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X]
  have hgu := hg u h1
  rw [← hTe] at hgu
  rw [← hPe]
  set p := P.eval y
  set q := Q.eval y
  set ρ := g u - u * T.eval y with hρ
  have hgl := hlow u h0 h1
  have hgp : 0 < |g u| := lt_of_lt_of_le (by positivity) hgl
  have hg0 : g u ≠ 0 := abs_pos.1 hgp
  have key : u / g u - p = (-(u * y ^ K * q) - p * ρ) / g u := by
    field_simp
    rw [hρ]
    linear_combination (-u) * hev
  have hq : |q| ≤ max CQ 0 := (by simpa using hCQ y hys : |q| ≤ CQ).trans (le_max_left _ _)
  have hp : |p| ≤ max CP 0 := (by simpa using hCP y hys : |p| ≤ CP).trans (le_max_left _ _)
  have hyK : y ^ K = u ^ (2 * K) := by rw [hy, ← pow_mul]
  have hu2 : 0 ≤ u ^ (2 * K) := by rw [pow_mul]; positivity
  have huK : |u| ^ (2 * K + 1) = |u| * u ^ (2 * K) := by
    rw [pow_succ, pow_abs, abs_of_nonneg hu2]; ring
  have he : Real.exp |u| ≤ Real.exp L := Real.exp_le_exp.2 h1
  have hnum : |-(u * y ^ K * q) - p * ρ| ≤ |u| * u ^ (2 * K) * B := by
    calc |-(u * y ^ K * q) - p * ρ| ≤ |u * y ^ K * q| + |p * ρ| := by
          rw [sub_eq_add_neg]
          exact (abs_add_le _ _).trans (by rw [abs_neg, abs_neg])
      _ ≤ |u| * u ^ (2 * K) * max CQ 0 + max CP 0 * (|u| * u ^ (2 * K) * Real.exp L) := by
          rw [abs_mul, abs_mul, abs_mul, hyK, abs_of_nonneg hu2]
          gcongr
          calc |ρ| ≤ |u| ^ (2 * K + 1) * Real.exp |u| := hgu
            _ ≤ |u| * u ^ (2 * K) * Real.exp L := by rw [huK]; gcongr
      _ = _ := by rw [hB]; ring
  rw [key, abs_div, div_le_iff₀ hgp]
  refine hnum.trans ?_
  calc |u| * u ^ (2 * K) * B = κ * |u| * (B / κ * u ^ (2 * K)) := by field_simp
    _ ≤ |g u| * (B / κ * u ^ (2 * K)) := by gcongr
    _ = B / κ * u ^ (2 * K) * |g u| := by ring

/-- `Σ_{m<2K+1} (uᵐ − (−u)ᵐ)/m! = 2·Σ_{k<K} u^{2k+1}/(2k+1)!`. -/
lemma sb_sum_odd (u : ℝ) (K : ℕ) :
    ∑ m ∈ range (2 * K + 1), (u ^ m / (m.factorial : ℝ) - (-u) ^ m / (m.factorial : ℝ)) =
      2 * ∑ k ∈ range K, u * (1 / (2 * k + 1)! * (u ^ 2) ^ k) := by
  induction K with
  | zero => simp
  | succ K ih =>
    rw [show 2 * (K + 1) + 1 = 2 * K + 1 + 1 + 1 by ring, sum_range_succ, sum_range_succ, ih,
      sum_range_succ]
    have e1 : (-u) ^ (2 * K + 1) = -u ^ (2 * K + 1) := by
      rw [pow_succ, pow_mul, pow_succ u, pow_mul]; ring
    have e2 : (-u) ^ (2 * K + 1 + 1) = u ^ (2 * K + 1 + 1) := by
      rw [show 2 * K + 1 + 1 = 2 * (K + 1) by ring, pow_mul, pow_mul]; ring
    rw [e1, e2, ← pow_mul, show 2 * K + 1 = 2 * K + 1 by rfl]
    rw [show u ^ (2 * K + 1) = u * u ^ (2 * K) by ring]
    ring

/-- `|sinh u − Σ_{k<K} u^{2k+1}/(2k+1)!| ≤ |u|^{2K+1}e^{|u|}`. -/
theorem sb_sinh_taylor (u : ℝ) (K : ℕ) :
    |Real.sinh u - ∑ k ∈ range K, u * (1 / (2 * k + 1)! * (u ^ 2) ^ k)| ≤
      |u| ^ (2 * K + 1) * Real.exp |u| := by
  have hb : ∀ v : ℝ, |Real.exp v - ∑ m ∈ range (2 * K + 1), v ^ m / (m.factorial : ℝ)| ≤
      |v| ^ (2 * K + 1) * Real.exp |v| := by
    intro v
    have h := Complex.norm_exp_sub_sum_le_norm_mul_exp (v : ℂ) (2 * K + 1)
    rw [Complex.norm_real, Real.norm_eq_abs] at h
    have e : Complex.exp (v : ℂ) - ∑ m ∈ range (2 * K + 1), (v : ℂ) ^ m / (m.factorial : ℂ) =
        ((Real.exp v - ∑ m ∈ range (2 * K + 1), v ^ m / (m.factorial : ℝ) : ℝ) : ℂ) := by
      push_cast; rfl
    rw [e, Complex.norm_real, Real.norm_eq_abs] at h
    exact h
  have h1 := hb u
  have h2 := hb (-u)
  rw [abs_neg] at h2
  have e : Real.sinh u - ∑ k ∈ range K, u * (1 / (2 * k + 1)! * (u ^ 2) ^ k) =
      ((Real.exp u - ∑ m ∈ range (2 * K + 1), u ^ m / (m.factorial : ℝ)) -
        (Real.exp (-u) - ∑ m ∈ range (2 * K + 1), (-u) ^ m / (m.factorial : ℝ))) / 2 := by
    rw [Real.sinh_eq]
    have := sb_sum_odd u K
    rw [sum_sub_distrib] at this
    linear_combination (1 / 2 : ℝ) * this
  rw [e, abs_div, abs_two, div_le_iff₀ (by norm_num), sub_eq_add_neg]
  refine (abs_add_le _ _).trans ?_
  rw [abs_neg]
  linarith

/-- The Taylor coefficients of `u/sinh u`: `B_{2j}(½)·4^j/(2j)! = (−1)^j c_j`. -/
def sb_ch (j : ℕ) : ℝ :=
  (Rat.cast ((Polynomial.bernoulli (2 * j)).eval (1 / 2)) : ℝ) * 4 ^ j / (2 * j)!

lemma sb_ch_eq (j : ℕ) : sb_ch j = (-1) ^ j * sb_c j := by
  rw [sb_ch, sb_c]
  have : (4 : ℝ) ^ j = (-1) ^ j * (-4) ^ j := by rw [← mul_pow]; norm_num
  rw [this]; ring

/-- `Σ_{j ≤ m} B_{2j}(½)4^j/(2j)!·1/(2(m−j)+1)! = [m = 0]`. -/
theorem sb_rec_sinh (m : ℕ) :
    ∑ j ∈ range (m + 1), sb_ch j * (1 / (2 * (m - j) + 1)!) = if m = 0 then 1 else 0 := by
  have h := sb_rec m
  have e : ∑ j ∈ range (m + 1), sb_ch j * (1 / (2 * (m - j) + 1)!) =
      (-1) ^ m * ∑ j ∈ range (m + 1), sb_c j * sb_s (m - j) := by
    rw [mul_sum]
    refine sum_congr rfl fun j hj ↦ ?_
    have hjm : j ≤ m := Nat.lt_succ_iff.1 (mem_range.1 hj)
    rw [sb_ch_eq, sb_s]
    have : (-1 : ℝ) ^ m = (-1) ^ j * (-1) ^ (m - j) := by
      rw [← pow_add, Nat.add_sub_cancel' hjm]
    have h2 : ((-1 : ℝ) ^ (m - j)) * (-1) ^ (m - j) = 1 := by
      rw [← mul_pow]; norm_num
    rw [this, show (-1 : ℝ) ^ j * (-1) ^ (m - j) * (sb_c j * ((-1) ^ (m - j) / (2 * (m - j) + 1)!))
      = (-1) ^ j * sb_c j * ((-1) ^ (m - j) * (-1) ^ (m - j)) / (2 * (m - j) + 1)! by ring, h2]
    ring
  rw [e, h]
  split_ifs with hm <;> simp [hm]

/-- `u/sinh u = Σ_{j<K} B_{2j}(½)(2u)^{2j}/(2j)! + O(u^{2K})` for `0 < |u| ≤ 1`. -/
theorem sb_u_div_sinh (K : ℕ) :
    ∃ A : ℝ, 0 ≤ A ∧ ∀ u : ℝ, u ≠ 0 → |u| ≤ 1 →
      |u / Real.sinh u - ∑ j ∈ range K, sb_ch j * u ^ (2 * j)| ≤ A * u ^ (2 * K) := by
  refine sb_div_expansion (s := fun k ↦ 1 / (2 * k + 1)!) sb_rec_sinh K one_pos
    (fun u _ ↦ sb_sinh_taylor u K) fun u _ _ ↦ ?_
  rw [one_mul, Real.abs_sinh]
  exact Real.self_le_sinh_iff.2 (abs_nonneg u)

/-- **The Laurent expansion of `1/sinh`** on the whole real line: for every `K ≥ 1` there is
`C_K ≥ 0` with `|1/sinh u − Σ_{j<K} B_{2j}(½)·4^j/(2j)!·u^{2j}/u| ≤ C_K·|u|^{2K−1}` for all real
`u ≠ 0` (`B_n(x)` = Mathlib's `Polynomial.bernoulli n` at `x`; `4^j B_{2j}(½)/(2j)!` is the
coefficient of `u^{2j−1}` in `1/sinh u`, i.e. `2(1 − 2^{2j−1})B_{2j}/(2j)!`). -/
theorem sb_inv_sinh {K : ℕ} (hK : 1 ≤ K) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ u : ℝ, u ≠ 0 →
      |1 / Real.sinh u - ∑ j ∈ range K,
          (Rat.cast ((Polynomial.bernoulli (2 * j)).eval (1 / 2)) : ℝ) * 4 ^ j / (2 * j)! *
            u ^ (2 * j) / u| ≤ C * |u| ^ (2 * K - 1) := by
  obtain ⟨A, hA0, hA⟩ := sb_u_div_sinh K
  set S := ∑ j ∈ range K, |sb_ch j| with hS
  have hS0 : 0 ≤ S := sum_nonneg fun j _ ↦ abs_nonneg _
  refine ⟨max A (1 + S), le_max_of_le_left hA0, fun u h0 ↦ ?_⟩
  have hu0 : 0 < |u| := abs_pos.2 h0
  have hsum : ∑ j ∈ range K, (Rat.cast ((Polynomial.bernoulli (2 * j)).eval (1 / 2)) : ℝ) *
      4 ^ j / (2 * j)! * u ^ (2 * j) / u = (∑ j ∈ range K, sb_ch j * u ^ (2 * j)) / u := by
    rw [sum_div]; rfl
  rw [hsum]
  have hsh : 0 < |Real.sinh u| := by
    rw [Real.abs_sinh]; exact lt_of_lt_of_le hu0 (Real.self_le_sinh_iff.2 (abs_nonneg u))
  have hK1 : 2 * K = 2 * K - 1 + 1 := by omega
  rcases le_or_gt |u| 1 with h1 | h1
  · have h := hA u h0 h1
    have e : 1 / Real.sinh u - (∑ j ∈ range K, sb_ch j * u ^ (2 * j)) / u =
        (u / Real.sinh u - ∑ j ∈ range K, sb_ch j * u ^ (2 * j)) / u := by
      have : Real.sinh u ≠ 0 := abs_pos.1 hsh
      field_simp
    rw [e, abs_div, div_le_iff₀ hu0]
    have hp : u ^ (2 * K) = |u| ^ (2 * K - 1) * |u| := by
      rw [← pow_succ, ← hK1, pow_mul, pow_mul, sq_abs]
    calc _ ≤ A * u ^ (2 * K) := h
      _ = A * |u| ^ (2 * K - 1) * |u| := by rw [hp]; ring
      _ ≤ max A (1 + S) * |u| ^ (2 * K - 1) * |u| := by gcongr; exact le_max_left _ _
  · have hpow : 1 ≤ |u| ^ (2 * K - 1) := one_le_pow₀ h1.le
    have hinv : |1 / Real.sinh u| ≤ 1 := by
      rw [abs_div, abs_one, div_le_one hsh, Real.abs_sinh]
      exact h1.le.trans (Real.self_le_sinh_iff.2 (abs_nonneg u))
    have hterm : ∀ j ∈ range K, |sb_ch j * u ^ (2 * j) / u| ≤ |sb_ch j| * |u| ^ (2 * K - 1) := by
      intro j hj
      have hjK : j < K := mem_range.1 hj
      rw [abs_div, abs_mul, abs_pow, mul_div_assoc]
      gcongr
      rw [div_le_iff₀ hu0, ← pow_succ, ← hK1]
      exact pow_le_pow_right₀ h1.le (by omega)
    have hT : |(∑ j ∈ range K, sb_ch j * u ^ (2 * j)) / u| ≤ S * |u| ^ (2 * K - 1) := by
      rw [sum_div, hS, sum_mul]
      exact (abs_sum_le_sum_abs _ _).trans (sum_le_sum hterm)
    calc _ ≤ |1 / Real.sinh u| + |(∑ j ∈ range K, sb_ch j * u ^ (2 * j)) / u| := by
          rw [sub_eq_add_neg]; exact (abs_add_le _ _).trans (by rw [abs_neg])
      _ ≤ 1 * |u| ^ (2 * K - 1) + S * |u| ^ (2 * K - 1) := by
          gcongr
          rw [one_mul]; exact hinv.trans hpow
      _ = (1 + S) * |u| ^ (2 * K - 1) := by ring
      _ ≤ _ := by gcongr; exact le_max_right _ _

end QSeries.Analytic
