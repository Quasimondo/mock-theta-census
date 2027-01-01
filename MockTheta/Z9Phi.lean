module

public import MockTheta.Z7P99
public import QSeries.Analytic.QuadCauchy
public import QSeries.Analytic.QPochhammerLower
import Mathlib.Tactic

/-!
# v110: Faddeev's quantum dilogarithm `Φ_b` by its product formula, its poles and residues, and
the bound of Lemma P90 (ii) in the cone of its poles

Notation of v110: `Im x > 0`, `b = x^{1/2}` (principal), `Q = e(x)`, `Q̃ = e(−1/x)`,
`c_b = i(b + 1/b)/2`. `N(y) = (−Q^{1/2}e^{2πby}; Q)_∞`, `D(y) = (−Q̃^{1/2}e^{2πy/b}; Q̃)_∞`,
`Φ_b = N/D`, `F(y) = Φ_b(y)·e^{−πiy²/2 + 2πiuy}`. Points are written in the coordinates
`y = i(Mb + N/b)` (`z9_pt x M N`), `M, N` real; `c_b` is `(½, ½)`, the poles of `Φ_b` are the
points `(m + ½, n + ½)`, `m, n ≥ 0`, and the cone of v110 is `M, N ≥ 0`.

* `z9_D_eq_zero_iff`: `D(i(Mb + N/b)) = 0` iff `N = n + ½`, `M = k − ½` with `n ∈ ℕ`, `k ∈ ℤ`.
* `z9_residue`: at the pole `(m + ½, n + ½)`, `2πi·G/D'` (`G = N·e^{−πiy²/2+2πiuy}`) is
  `−ib·e^{−πic_b²/2+2πiuc_b}·((Q)_∞/(Q̃)_∞)·(−1)^{mn}·[Q^{m²/4}Y^m/(Q)_m]·[Q̃^{n²/4}Ỹⁿ/(Q̃)_n]`,
  `Y = iQ^{1/4}e^{−2πub}`, `Ỹ = −iQ̃^{1/4}e^{−2πu/b}`: the residue formula of the proof of
  Theorem 120.
* `z9_norm_F_le`: Lemma P90 (ii) in region (b), in these coordinates: for `M, N ≥ 0` and
  `0 < δ ≤ 1` below `|1 − w̃Q̃ⁿ|` for all `n`,
  `|F| ≤ K·δ⁻²·exp(−(π/2)·Im x·M² − (λ/4)N² + c₁M + c₂N)`, `λ = 2π·Im x/|x|²`, from Lemma P90 (i).
-/

@[expose] public section

open Complex Set Filter Topology QSeries.Analytic

noncomputable section

namespace MockTheta.Z9

open MockTheta.V118C MockTheta.Z7
open scoped Real

/-! ### Definitions -/

/-- `b = x^{1/2}` (principal). -/
def z9_b (x : ℂ) : ℂ := Complex.sqrt x

/-- `Q = e(x)`. -/
def z9_Q (x : ℂ) : ℂ := cexp (2 * π * I * x)

/-- `Q̃ = e(−1/x)`. -/
def z9_Qt (x : ℂ) : ℂ := cexp (-(2 * π * I / x))

/-- The argument `−Q^{1/2}e^{2πby}` of `N`. -/
def z9_aN (x y : ℂ) : ℂ := -cexp (π * I * x) * cexp (2 * π * z9_b x * y)

/-- The argument `w̃ = −Q̃^{1/2}e^{2πy/b}` of `D`. -/
def z9_aD (x y : ℂ) : ℂ := -cexp (-(π * I / x)) * cexp (2 * π * y / z9_b x)

/-- `N(y) = (−Q^{1/2}e^{2πby}; Q)_∞`. -/
def z9_N (x y : ℂ) : ℂ := qPochhammerInf (z9_aN x y) (z9_Q x)

/-- `D(y) = (−Q̃^{1/2}e^{2πy/b}; Q̃)_∞`. -/
def z9_D (x y : ℂ) : ℂ := qPochhammerInf (z9_aD x y) (z9_Qt x)

/-- **Faddeev's quantum dilogarithm** by its product formula (v109, v110), `Im b² > 0`:
`Φ_b(y) = (−Q^{1/2}e^{2πby}; Q)_∞/(−Q̃^{1/2}e^{2πy/b}; Q̃)_∞`. -/
def z9_Phi (x y : ℂ) : ℂ := z9_N x y / z9_D x y

/-- `e^{−πiy²/2 + 2πiuy}`. -/
def z9_gauss (u y : ℂ) : ℂ := cexp (-(π * I * y ^ 2 / 2) + 2 * π * I * u * y)

/-- The integrand `F(y) = Φ_b(y)·e^{−πiy²/2 + 2πiuy}` of Theorem 120. -/
def z9_F (x u y : ℂ) : ℂ := z9_Phi x y * z9_gauss u y

/-- The point `i(Mb + N/b)`. -/
def z9_pt (x : ℂ) (M N : ℝ) : ℂ := I * (M * z9_b x + N / z9_b x)

/-- `λ = 2π·Im x/|x|² = log(1/|Q̃|)`. -/
def z9_lam (x : ℂ) : ℝ := 2 * π * x.im / normSq x

/-! ### Basic facts -/

variable {x : ℂ}

lemma z9_ne_zero (hx : 0 < x.im) : x ≠ 0 := fun h ↦ by rw [h] at hx; simp at hx

lemma z9_b_ne_zero (hx : 0 < x.im) : z9_b x ≠ 0 := z7_sqrt_ne (z9_ne_zero hx)

lemma z9_b_sq (hx : 0 < x.im) : z9_b x ^ 2 = x := z7_sqrt_sq (z9_ne_zero hx)

lemma z9_lam_pos (hx : 0 < x.im) : 0 < z9_lam x :=
  div_pos (by positivity) (normSq_pos.2 (z9_ne_zero hx))

lemma z9_norm_Q (x : ℂ) : ‖z9_Q x‖ = Real.exp (-(2 * π * x.im)) := by
  rw [z9_Q, norm_exp]; congr 1; simp [mul_re]

lemma z9_norm_Q_lt_one (hx : 0 < x.im) : ‖z9_Q x‖ < 1 := by
  rw [z9_norm_Q, Real.exp_lt_one_iff]; have := Real.pi_pos; nlinarith

lemma z9_im_inv (x : ℂ) : (x⁻¹).im = -(x.im / normSq x) := by simp [inv_im, neg_div]

lemma z9_norm_Qt (x : ℂ) : ‖z9_Qt x‖ = Real.exp (-z9_lam x) := by
  rw [z9_Qt, norm_exp, z9_lam]; congr 1
  rw [div_eq_mul_inv, neg_re, mul_re, mul_re]; simp; ring

lemma z9_norm_Qt_lt_one (hx : 0 < x.im) : ‖z9_Qt x‖ < 1 := by
  rw [z9_norm_Qt, Real.exp_lt_one_iff]; linarith [z9_lam_pos hx]

lemma z9_Q_ne_zero (x : ℂ) : z9_Q x ≠ 0 := exp_ne_zero _

lemma z9_Qt_ne_zero (x : ℂ) : z9_Qt x ≠ 0 := exp_ne_zero _

/-- `N` is entire. -/
lemma z9_differentiable_N (hx : 0 < x.im) : Differentiable ℂ (z9_N x) := by
  have h := differentiable_qPochhammerInf (z9_norm_Q_lt_one hx)
  exact h.comp (by unfold z9_aN; fun_prop)

/-- `D` is entire. -/
lemma z9_differentiable_D (hx : 0 < x.im) : Differentiable ℂ (z9_D x) := by
  have h := differentiable_qPochhammerInf (z9_norm_Qt_lt_one hx)
  exact h.comp (by unfold z9_aD; fun_prop)

lemma z9_differentiable_gauss (u : ℂ) : Differentiable ℂ (z9_gauss u) := by
  unfold z9_gauss; fun_prop

/-! ### Coordinates -/

lemma z9_two_pi_b_pt (hx : 0 < x.im) (M N : ℝ) :
    2 * π * z9_b x * z9_pt x M N = 2 * π * I * (M * x + N) := by
  have hb := z9_b_ne_zero hx
  have h2 := z9_b_sq hx
  rw [z9_pt]; generalize z9_b x = b at hb h2 ⊢; subst h2; field_simp

lemma z9_two_pi_pt_b (hx : 0 < x.im) (M N : ℝ) :
    2 * π * z9_pt x M N / z9_b x = 2 * π * I * (M + N / x) := by
  have hb := z9_b_ne_zero hx
  have h2 := z9_b_sq hx
  rw [z9_pt]; generalize z9_b x = b at hb h2 ⊢; subst h2; field_simp

/-- `w̃Q̃ⁿ = e^{2πi(M + ½) + 2πi(N − n − ½)/x}` at `y = i(Mb + N/b)`. -/
lemma z9_aD_mul_pow (hx : 0 < x.im) (M N : ℝ) (n : ℕ) :
    z9_aD x (z9_pt x M N) * z9_Qt x ^ n =
      cexp (2 * π * I * (M + 1 / 2) + 2 * π * I * (N - n - 1 / 2) / x) := by
  have hx0 := z9_ne_zero hx
  rw [z9_aD, z9_two_pi_pt_b hx, z9_Qt, ← Complex.exp_nat_mul,
    show -cexp (-(π * I / x)) = cexp (π * I) * cexp (-(π * I / x)) by
      rw [Complex.exp_pi_mul_I]; ring, ← Complex.exp_add, ← Complex.exp_add, ← Complex.exp_add]
  congr 1; field_simp; ring

/-- `−Q^{1/2}e^{2πby} = e^{πi(2M + 1)x + 2πi(N + ½)}` at `y = i(Mb + N/b)`. -/
lemma z9_aN_pt (hx : 0 < x.im) (M N : ℝ) :
    z9_aN x (z9_pt x M N) = cexp (π * I * (2 * M + 1) * x + 2 * π * I * (N + 1 / 2)) := by
  rw [z9_aN, z9_two_pi_b_pt hx,
    show -cexp (π * I * x) = cexp (π * I) * cexp (π * I * x) by
      rw [Complex.exp_pi_mul_I]; ring, ← Complex.exp_add, ← Complex.exp_add]
  congr 1; ring

lemma z9_re_div (x : ℂ) (r : ℝ) : (2 * π * I * r / x).re = z9_lam x * r := by
  rw [div_eq_mul_inv, z9_lam]
  simp only [mul_re, mul_im, ofReal_re, ofReal_im, I_re, I_im, z9_im_inv]
  simp; ring

lemma z9_norm_aD_mul_pow (hx : 0 < x.im) (M N : ℝ) (n : ℕ) :
    ‖z9_aD x (z9_pt x M N) * z9_Qt x ^ n‖ = Real.exp (z9_lam x * (N - n - 1 / 2)) := by
  rw [z9_aD_mul_pow hx, norm_exp, add_re,
    show (2 * π * I * (N - n - 1 / 2 : ℂ) / x) = 2 * π * I * ((N - n - 1 / 2 : ℝ) : ℂ) / x by
      push_cast; ring, z9_re_div]
  simp

lemma z9_norm_aD (hx : 0 < x.im) (M N : ℝ) :
    ‖z9_aD x (z9_pt x M N)‖ = Real.exp (z9_lam x * (N - 1 / 2)) := by
  simpa using z9_norm_aD_mul_pow hx M N 0

lemma z9_norm_aN (hx : 0 < x.im) (M N : ℝ) :
    ‖z9_aN x (z9_pt x M N)‖ = Real.exp (-(π * (2 * M + 1) * x.im)) := by
  rw [z9_aN_pt hx, norm_exp]; congr 1; simp [mul_re, mul_im]

/-! ### Lower bounds for the factors `1 − w̃Q̃ⁿ` -/

/-- `|1 − e^ξ| ≥ 1 − e^{−t}` when `|Re ξ| ≥ t ≥ 0`. -/
lemma z9_norm_one_sub_exp_ge {ξ : ℂ} {t : ℝ} (ht : t ≤ |ξ.re|) :
    1 - Real.exp (-t) ≤ ‖1 - cexp ξ‖ := by
  have h1 := norm_sub_norm_le (1 : ℂ) (cexp ξ)
  have h2 := norm_sub_norm_le (cexp ξ) (1 : ℂ)
  rw [norm_one, norm_exp] at h1 h2
  rw [norm_sub_rev] at h2
  rcases le_abs'.1 ht with h | h
  · have : Real.exp ξ.re ≤ Real.exp (-t) := Real.exp_le_exp.2 h
    linarith
  · have : Real.exp t ≤ Real.exp ξ.re := Real.exp_le_exp.2 h
    have : 1 - Real.exp (-t) ≤ Real.exp t - 1 := by
      have := Real.add_one_le_exp t
      have := Real.add_one_le_exp (-t)
      nlinarith [Real.exp_pos t, Real.exp_pos (-t), Real.exp_neg t,
        mul_inv_cancel₀ (Real.exp_pos t).ne']
    linarith

/-- For `0 < α < 1` there is `c > 0` with `|1 − e^{2πiα + 2πiν/x}| ≥ c` for all real `ν`. -/
lemma z9_exists_lower (hx : 0 < x.im) {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1) :
    ∃ c > 0, ∀ ν : ℝ, c ≤ ‖1 - cexp (2 * π * I * α + 2 * π * I * ν / x)‖ := by
  set f : ℝ → ℝ := fun ν ↦ ‖1 - cexp (2 * π * I * α + 2 * π * I * ν / x)‖ with hf
  have hx0 := z9_ne_zero hx
  have hlam := z9_lam_pos hx
  have hre : ∀ ν : ℝ, (2 * π * I * α + 2 * π * I * ν / x).re = z9_lam x * ν := fun ν ↦ by
    rw [add_re, z9_re_div]; simp
  have hcont : Continuous f := by
    simp only [hf]
    refine continuous_norm.comp (continuous_const.sub (Complex.continuous_exp.comp ?_))
    fun_prop
  obtain ⟨ν₀, -, hν₀⟩ := (isCompact_Icc (a := (-1 : ℝ)) (b := 1)).exists_isMinOn
    (nonempty_Icc.2 (by norm_num)) hcont.continuousOn
  have hpos : 0 < f ν₀ := by
    refine norm_pos_iff.2 fun h0 ↦ ?_
    have h1 : cexp (2 * π * I * α + 2 * π * I * ν₀ / x) = 1 := (sub_eq_zero.1 h0).symm
    have h2 := congrArg norm h1
    rw [norm_exp, hre, norm_one, Real.exp_eq_one_iff] at h2
    have hν : ν₀ = 0 := (mul_eq_zero.1 h2).resolve_left hlam.ne'
    rw [hν, ofReal_zero, mul_zero, zero_div, add_zero, Complex.exp_eq_one_iff] at h1
    obtain ⟨k, hk⟩ := h1
    have : (α : ℂ) = k := by
      have hpi : (2 * π * I : ℂ) ≠ 0 := by simp [Real.pi_ne_zero, I_ne_zero]
      apply mul_left_cancel₀ hpi; rw [hk]; ring
    have hk' : α = k := by exact_mod_cast this
    rcases lt_or_ge k 0 with h | h
    · have : (k : ℝ) ≤ -1 := by exact_mod_cast Int.le_sub_one_of_lt h
      linarith
    · rcases h.lt_or_eq with h | h
      · have : (1 : ℝ) ≤ k := by exact_mod_cast h
        linarith
      · rw [← h] at hk'; simp at hk'; linarith
  refine ⟨min (f ν₀) (1 - Real.exp (-z9_lam x)), lt_min hpos (by
    have := Real.exp_lt_one_iff.2 (neg_lt_zero.2 hlam); linarith), fun ν ↦ ?_⟩
  by_cases hν : ν ∈ Icc (-1 : ℝ) 1
  · exact (min_le_left _ _).trans (hν₀ hν)
  · refine (min_le_right _ _).trans (z9_norm_one_sub_exp_ge ?_)
    rw [hre, abs_mul, abs_of_pos hlam]
    have : 1 ≤ |ν| := by
      simp only [mem_Icc, not_and_or, not_le] at hν
      rcases hν with h | h <;> [rw [abs_of_neg (by linarith)]; rw [abs_of_pos (by linarith)]] <;>
        linarith
    nlinarith

/-! ### Lemma P90 (ii) in the cone -/

/-- Lemma P90 (i) for `D`: `|D(y)| ≥ δ²|Q̃|^{1/2}(|Q̃|; |Q̃|)_∞²·exp((log⁺|w̃|)²/(2λ))`,
`log|w̃| = λ(N − ½)`. -/
lemma z9_norm_D_ge (hx : 0 < x.im) {M N δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ ≤ 1)
    (hδ : ∀ n : ℕ, δ ≤ ‖1 - z9_aD x (z9_pt x M N) * z9_Qt x ^ n‖) :
    δ ^ 2 * Real.sqrt ‖z9_Qt x‖ * qPochhammerInf ‖z9_Qt x‖ ‖z9_Qt x‖ ^ 2 *
      Real.exp (max (z9_lam x * (N - 1 / 2)) 0 ^ 2 / (2 * z9_lam x)) ≤ ‖z9_D x (z9_pt x M N)‖ := by
  have h := norm_qPochhammerInf_ge (z9_Qt_ne_zero x) (z9_norm_Qt_lt_one hx) hδ0 hδ1 hδ
  have e1 : Real.log ‖z9_aD x (z9_pt x M N)‖ = z9_lam x * (N - 1 / 2) := by
    rw [z9_norm_aD hx, Real.log_exp]
  have e2 : Real.log ‖z9_Qt x‖⁻¹ = z9_lam x := by
    rw [z9_norm_Qt, ← Real.exp_neg, neg_neg, Real.log_exp]
  rw [e1, e2] at h
  exact h

/-- The real part of the exponent of `e^{−πiy²/2 + 2πiuy}` at `y = i(Mb + N/b)`, `M, N ≥ 0`. -/
lemma z9_re_gauss_le (hx : 0 < x.im) (u : ℂ) {M N : ℝ} (hM : 0 ≤ M) (hN : 0 ≤ N) :
    (-(π * I * z9_pt x M N ^ 2 / 2) + 2 * π * I * u * z9_pt x M N).re ≤
      -(π / 2 * x.im * M ^ 2) + z9_lam x / 4 * N ^ 2 +
        2 * π * ‖u‖ * (M * ‖z9_b x‖ + N / ‖z9_b x‖) := by
  have hb := z9_b_ne_zero hx
  have h2 := z9_b_sq hx
  have hx0 := z9_ne_zero hx
  have e1 : -(π * I * z9_pt x M N ^ 2 / 2) =
      π / 2 * I * (M ^ 2 : ℝ) * x + (π * M * N : ℝ) * I +
        (1 / 4 : ℝ) * (2 * π * I * ((N ^ 2 : ℝ) : ℂ) / x) := by
    rw [z9_pt]; generalize z9_b x = c at hb h2 ⊢; subst h2; push_cast; field_simp; ring_nf
    rw [I_sq]; ring
  have e2 : 2 * π * I * u * z9_pt x M N = -(2 * π * u * (M * z9_b x + N / z9_b x)) := by
    rw [z9_pt]; ring_nf; rw [I_sq]; ring
  rw [add_re, e1, e2]
  have r1 : (π / 2 * I * (M ^ 2 : ℝ) * x).re = -(π / 2 * x.im * M ^ 2) := by
    rw [show (π / 2 * I * (M ^ 2 : ℝ) * x : ℂ) = ((π / 2 * M ^ 2 : ℝ) : ℂ) * (I * x) by
      push_cast; ring, re_ofReal_mul]
    simp; ring
  have r2 : ((π * M * N : ℝ) * I : ℂ).re = 0 := by simp
  have r3 : ((1 / 4 : ℝ) * (2 * π * I * ((N ^ 2 : ℝ) : ℂ) / x)).re = z9_lam x / 4 * N ^ 2 := by
    rw [re_ofReal_mul, z9_re_div]; ring
  rw [add_re, add_re, r1, r2, r3, add_zero]
  have r4 : (-(2 * π * u * (M * z9_b x + N / z9_b x))).re ≤
      2 * π * ‖u‖ * (M * ‖z9_b x‖ + N / ‖z9_b x‖) := by
    refine (neg_re _ ▸ neg_le_abs _).trans ((abs_re_le_norm _).trans ?_)
    rw [norm_mul, norm_mul, norm_mul, Complex.norm_real, Real.norm_of_nonneg Real.pi_pos.le]
    simp only [norm_ofNat]
    gcongr
    refine (norm_add_le _ _).trans_eq ?_
    rw [norm_mul, norm_div, Complex.norm_real, Complex.norm_real, Real.norm_of_nonneg hM,
      Real.norm_of_nonneg hN]
  linarith

/-- The constant `K = e^{1/(1−|Q|)}/(|Q̃|^{1/2}(|Q̃|; |Q̃|)_∞²)` of the bound. -/
def z9_K (x : ℂ) : ℝ :=
  Real.exp (1 / (1 - ‖z9_Q x‖)) /
    (Real.sqrt ‖z9_Qt x‖ * qPochhammerInf ‖z9_Qt x‖ ‖z9_Qt x‖ ^ 2)

/-- **Lemma P90 (ii)** in region (b) (the cone `M, N ≥ 0`): for `0 < δ ≤ 1` below every
`|1 − w̃Q̃ⁿ|`, `|F(i(Mb + N/b))| ≤ Kδ⁻²·exp(−(π/2)Im x·M² − (λ/4)N² + c₁M + c₂N)` with
`c₁ = 2π|u||b|`, `c₂ = λ/2 + 2π|u|/|b|`. -/
theorem z9_norm_F_le (hx : 0 < x.im) (u : ℂ) {M N δ : ℝ} (hM : 0 ≤ M) (hN : 0 ≤ N)
    (hδ0 : 0 < δ) (hδ1 : δ ≤ 1)
    (hδ : ∀ n : ℕ, δ ≤ ‖1 - z9_aD x (z9_pt x M N) * z9_Qt x ^ n‖) :
    ‖z9_F x u (z9_pt x M N)‖ ≤ z9_K x / δ ^ 2 *
      Real.exp (-(π / 2 * x.im * M ^ 2) - z9_lam x / 4 * N ^ 2 +
        2 * π * ‖u‖ * ‖z9_b x‖ * M + (z9_lam x / 2 + 2 * π * ‖u‖ / ‖z9_b x‖) * N) := by
  have hlam := z9_lam_pos hx
  have hQ := z9_norm_Q_lt_one hx
  have hQt := z9_norm_Qt_lt_one hx
  set A := Real.sqrt ‖z9_Qt x‖ * qPochhammerInf ‖z9_Qt x‖ ‖z9_Qt x‖ ^ 2 with hA
  have hApos : 0 < A := by
    have := qPochhammerInf_norm_pos hQt
    have : 0 < Real.sqrt ‖z9_Qt x‖ := Real.sqrt_pos.2 (norm_pos_iff.2 (z9_Qt_ne_zero x))
    positivity
  -- `|N| ≤ e^{1/(1−|Q|)}`
  have hNb : ‖z9_N x (z9_pt x M N)‖ ≤ Real.exp (1 / (1 - ‖z9_Q x‖)) := by
    refine (norm_qPochhammerInf_le _ hQ).trans (Real.exp_le_exp.2 ?_)
    refine div_le_div_of_nonneg_right ?_ (by linarith)
    rw [z9_norm_aN hx]; refine Real.exp_le_one_iff.2 ?_
    have := mul_pos (mul_pos Real.pi_pos (show (0 : ℝ) < 2 * M + 1 by linarith)) hx
    linarith
  -- `|D| ≥ δ²·A·e^{(λ/2)(N² − N)}`
  have hD := z9_norm_D_ge hx hδ0 hδ1 hδ
  have hmax : z9_lam x / 2 * (N ^ 2 - N) ≤
      max (z9_lam x * (N - 1 / 2)) 0 ^ 2 / (2 * z9_lam x) := by
    rw [le_div_iff₀ (by positivity)]
    rcases le_total (z9_lam x * (N - 1 / 2)) 0 with h | h
    · rw [max_eq_right h]
      have : N ^ 2 - N ≤ 0 := by
        have : N ≤ 1 / 2 := by
          by_contra hc; push Not at hc; nlinarith
        nlinarith
      have e : z9_lam x / 2 * (N ^ 2 - N) * (2 * z9_lam x) = z9_lam x ^ 2 * (N ^ 2 - N) := by
        ring
      rw [e]; nlinarith [sq_nonneg (z9_lam x)]
    · rw [max_eq_left h]; nlinarith
  have hD' : δ ^ 2 * A * Real.exp (z9_lam x / 2 * (N ^ 2 - N)) ≤ ‖z9_D x (z9_pt x M N)‖ := by
    refine le_trans ?_ hD
    rw [hA, ← mul_assoc]
    gcongr
  have hDpos : 0 < ‖z9_D x (z9_pt x M N)‖ := lt_of_lt_of_le (by positivity) hD'
  -- the Gaussian factor
  have hg : ‖z9_gauss u (z9_pt x M N)‖ ≤ Real.exp (-(π / 2 * x.im * M ^ 2) +
      z9_lam x / 4 * N ^ 2 + 2 * π * ‖u‖ * (M * ‖z9_b x‖ + N / ‖z9_b x‖)) := by
    rw [z9_gauss, norm_exp]; exact Real.exp_le_exp.2 (z9_re_gauss_le hx u hM hN)
  rw [z9_F, z9_Phi, norm_mul, norm_div, div_mul_eq_mul_div, div_le_iff₀ hDpos]
  calc ‖z9_N x (z9_pt x M N)‖ * ‖z9_gauss u (z9_pt x M N)‖
      ≤ Real.exp (1 / (1 - ‖z9_Q x‖)) * Real.exp (-(π / 2 * x.im * M ^ 2) +
          z9_lam x / 4 * N ^ 2 + 2 * π * ‖u‖ * (M * ‖z9_b x‖ + N / ‖z9_b x‖)) :=
        mul_le_mul hNb hg (norm_nonneg _) (Real.exp_pos _).le
    _ = z9_K x / δ ^ 2 * Real.exp (-(π / 2 * x.im * M ^ 2) - z9_lam x / 4 * N ^ 2 +
          2 * π * ‖u‖ * ‖z9_b x‖ * M + (z9_lam x / 2 + 2 * π * ‖u‖ / ‖z9_b x‖) * N) *
          (δ ^ 2 * A * Real.exp (z9_lam x / 2 * (N ^ 2 - N))) := by
        rw [z9_K, ← hA]
        have : Real.exp (-(π / 2 * x.im * M ^ 2) + z9_lam x / 4 * N ^ 2 +
            2 * π * ‖u‖ * (M * ‖z9_b x‖ + N / ‖z9_b x‖)) =
            Real.exp (-(π / 2 * x.im * M ^ 2) - z9_lam x / 4 * N ^ 2 +
            2 * π * ‖u‖ * ‖z9_b x‖ * M + (z9_lam x / 2 + 2 * π * ‖u‖ / ‖z9_b x‖) * N) *
            Real.exp (z9_lam x / 2 * (N ^ 2 - N)) := by
          rw [← Real.exp_add]; congr 1; ring
        rw [this]; field_simp
    _ ≤ _ := mul_le_mul_of_nonneg_left hD' (by unfold z9_K; positivity)

/-! ### Zeros and residues -/

/-- The zeros of `D`: `D(i(Mb + N/b)) = 0` implies `N = n + ½`, `M = k − ½`. -/
lemma z9_D_eq_zero (hx : 0 < x.im) {M N : ℝ} (h : z9_D x (z9_pt x M N) = 0) :
    ∃ n : ℕ, ∃ k : ℤ, N = n + 1 / 2 ∧ M = k - 1 / 2 := by
  rw [z9_D, qPochhammerInf_eq_zero_iff _ (z9_norm_Qt_lt_one hx)] at h
  obtain ⟨n, hn⟩ := h
  rw [z9_aD_mul_pow hx, Complex.exp_eq_one_iff] at hn
  obtain ⟨k, hk⟩ := hn
  have hx0 := z9_ne_zero hx
  have hpi : (2 * π * I : ℂ) ≠ 0 := by simp [Real.pi_ne_zero, I_ne_zero]
  have e : ((M + 1 / 2 - k : ℝ) : ℂ) + ((N - n - 1 / 2 : ℝ) : ℂ) * x⁻¹ = 0 := by
    apply mul_left_cancel₀ hpi
    push_cast
    rw [mul_zero, ← sub_eq_zero.2 hk]
    field_simp; ring
  have e1 := congrArg Complex.im e
  simp only [add_im, ofReal_im, mul_im, ofReal_re, zero_mul, zero_add, zero_im, z9_im_inv,
    add_zero] at e1
  have hxx : x.im / normSq x ≠ 0 := (div_pos hx (normSq_pos.2 hx0)).ne'
  have hN : N - n - 1 / 2 = 0 := by
    rcases mul_eq_zero.1 e1 with h | h
    · exact h
    · exact absurd (neg_eq_zero.1 h) hxx
  have e2 := congrArg Complex.re e
  simp only [hN, ofReal_zero, zero_mul, add_zero, ofReal_re, zero_re] at e2
  exact ⟨n, k, by linarith, by linarith⟩

/-- At `y = i((m + ½)b + (n + ½)/b)`: `w̃ = Q̃^{−n}`. -/
lemma z9_aD_pole (hx : 0 < x.im) (m n : ℕ) :
    z9_aD x (z9_pt x (m + 1 / 2) (n + 1 / 2)) = (z9_Qt x ^ n)⁻¹ := by
  have h := z9_aD_mul_pow hx (m + 1 / 2) (n + 1 / 2) n
  rw [show (2 * π * I * ((((m + 1 / 2 : ℝ)) : ℂ) + 1 / 2) +
      2 * π * I * (((n + 1 / 2 : ℝ) : ℂ) - n - 1 / 2) / x) = ((m + 1 : ℕ) : ℂ) * (2 * π * I) by
      push_cast; ring, Complex.exp_nat_mul_two_pi_mul_I] at h
  exact eq_inv_of_mul_eq_one_left h

/-- At `y = i((m + ½)b + (n + ½)/b)`: `−Q^{1/2}e^{2πby} = Q^{m+1}`. -/
lemma z9_aN_pole (hx : 0 < x.im) (m n : ℕ) :
    z9_aN x (z9_pt x (m + 1 / 2) (n + 1 / 2)) = z9_Q x * z9_Q x ^ m := by
  rw [z9_aN_pt hx, z9_Q, ← pow_succ', ← Complex.exp_nat_mul,
    show (π * I * (2 * (((m + 1 / 2 : ℝ)) : ℂ) + 1) * x +
      2 * π * I * (((n + 1 / 2 : ℝ) : ℂ) + 1 / 2)) =
      ((m + 1 : ℕ) : ℂ) * (2 * π * I * x) + ((n + 1 : ℕ) : ℂ) * (2 * π * I) by push_cast; ring,
    Complex.exp_add, Complex.exp_nat_mul_two_pi_mul_I, mul_one]

/-- `N` at the pole: `(Q^{m+1}; Q)_∞ = (Q; Q)_∞/(Q; Q)_m`. -/
lemma z9_N_pole (hx : 0 < x.im) (m n : ℕ) :
    z9_N x (z9_pt x (m + 1 / 2) (n + 1 / 2)) * qPochhammer (z9_Q x) (z9_Q x) m =
      qPochhammerInf (z9_Q x) (z9_Q x) := by
  rw [z9_N, z9_aN_pole hx, qPochhammerInf_eq_qPochhammer_mul (z9_Q x) (z9_norm_Q_lt_one hx) m]
  ring

/-- The derivative of `D` at the pole: `−(2π/b)(Q̃^{−n}; Q̃)_n(Q̃; Q̃)_∞`. -/
lemma z9_hasDerivAt_D_pole (hx : 0 < x.im) (m n : ℕ) :
    HasDerivAt (z9_D x) (-(2 * π / z9_b x) * (qPochhammer (z9_Qt x ^ n)⁻¹ (z9_Qt x) n *
      qPochhammerInf (z9_Qt x) (z9_Qt x))) (z9_pt x (m + 1 / 2) (n + 1 / 2)) := by
  set p := z9_pt x (m + 1 / 2) (n + 1 / 2)
  have ha : HasDerivAt (z9_aD x) (z9_aD x p * (2 * π / z9_b x)) p := by
    have h1 : HasDerivAt (fun y ↦ 2 * π * y / z9_b x) (2 * π / z9_b x) p := by
      simpa using ((hasDerivAt_id p).const_mul (2 * π : ℂ)).div_const (z9_b x)
    have h2 : HasDerivAt (z9_aD x) _ p := (h1.cexp).const_mul (-cexp (-(π * I / x)))
    convert h2 using 1; simp only [z9_aD]; ring
  have hP := hasDerivAt_qPochhammerInf_zero (z9_Qt_ne_zero x) (z9_norm_Qt_lt_one hx) n
  rw [← z9_aD_pole hx m n] at hP
  have := hP.comp p ha
  have hq : z9_Qt x ^ n ≠ 0 := pow_ne_zero _ (z9_Qt_ne_zero x)
  convert this using 1
  · rfl
  · rw [show z9_aD x p = (z9_Qt x ^ n)⁻¹ from z9_aD_pole hx m n]
    field_simp

lemma z9_pow_I (k : ℕ) : I ^ k = cexp (k * (π * I / 2)) := by
  rw [Complex.exp_nat_mul, show π * I / 2 = ((π / 2 : ℝ) : ℂ) * I by push_cast; ring,
    Complex.exp_mul_I, ← ofReal_cos, ← ofReal_sin, Real.cos_pi_div_two, Real.sin_pi_div_two]
  simp

lemma z9_pow_neg_I (k : ℕ) : (-I) ^ k = cexp (k * (-(π * I / 2))) := by
  rw [Complex.exp_nat_mul, show -(π * I / 2) = ((-(π / 2) : ℝ) : ℂ) * I by push_cast; ring,
    Complex.exp_mul_I, ← ofReal_cos, ← ofReal_sin, Real.cos_neg, Real.sin_neg,
    Real.cos_pi_div_two, Real.sin_pi_div_two]
  simp

lemma z9_pow_neg_one (k : ℕ) : (-1 : ℂ) ^ k = cexp (k * (π * I)) := by
  rw [Complex.exp_nat_mul, Complex.exp_pi_mul_I]

lemma z9_r_pow_four (x : ℂ) : z7_r x ^ 4 = z9_Q x := by
  rw [z7_r, z9_Q, ← Complex.exp_nat_mul]; congr 1; push_cast; ring

lemma z9_crt_pow_four (x : ℂ) : crt x ^ 4 = z9_Qt x := by
  rw [crt, z9_Qt, ← Complex.exp_nat_mul]; congr 1; push_cast; ring

lemma z9_Pq_eq (hx : 0 < x.im) : z7_Pq x = qPochhammerInf (z9_Q x) (z9_Q x) := by
  rw [qPochhammerInf_eq_tprod _ (z9_norm_Q_lt_one hx), z7_Pq]
  congr 1; ext n
  rw [z9_Q, ← Complex.exp_nat_mul, ← Complex.exp_add]; congr 2; ring

lemma z9_Pqt_eq (hx : 0 < x.im) : z7_Pq (-1 / x) = qPochhammerInf (z9_Qt x) (z9_Qt x) := by
  rw [qPochhammerInf_eq_tprod _ (z9_norm_Qt_lt_one hx), z7_Pq]
  congr 1; ext n
  rw [z9_Qt, ← Complex.exp_nat_mul, ← Complex.exp_add]; congr 2; ring

/-- The Gaussian factor at the pole `c_b + i(mb + n/b)`:
`(−1)ⁿQ̃^{n(n+1)/2}e^{−πip²/2+2πiup} = e^{−πic_b²/2+2πiuc_b}(−1)^{mn}·Q^{m²/4}Y^m·Q̃^{n²/4}Ỹⁿ`. -/
lemma z9_gauss_pole (hx : 0 < x.im) (u : ℂ) (m n : ℕ) :
    (-1) ^ n * z9_Qt x ^ (n + 1).choose 2 * z9_gauss u (z9_pt x (m + 1 / 2) (n + 1 / 2)) =
      cexp (-(π * I * z7_cb x ^ 2 / 2) + 2 * π * I * u * z7_cb x) * (-1) ^ (m * n) *
        (z7_r x ^ (m ^ 2) * z7_Y x u ^ m) * (crt x ^ (n ^ 2) * z7_Yt x u ^ n) := by
  have hb := z9_b_ne_zero hx
  have h2 := z9_b_sq hx
  simp only [z7_Y, z7_Yt, mul_pow, z9_pow_I, z9_pow_neg_I, z9_pow_neg_one, z9_Qt, z7_r, crt,
    z9_gauss, ← Complex.exp_nat_mul, ← Complex.exp_add]
  rw [Complex.exp_eq_exp_iff_exists_int]
  refine ⟨n, ?_⟩
  rw [z9_pt, z7_cb, Nat.cast_choose_two]
  simp only [z9_b] at hb h2 ⊢
  generalize Complex.sqrt x = c at hb h2 ⊢
  subst h2
  push_cast
  field_simp
  ring_nf
  have h3 : I ^ 3 = -I := by rw [pow_succ, I_sq]; ring
  simp only [I_sq, h3]
  ring_nf

/-- The term `(m, n)` of the closed form of Theorem 120:
`−ib·e^{−πic_b²/2+2πiuc_b}·((Q)_∞/(Q̃)_∞)·(−1)^{mn}·[Q^{m²/4}Y^m/(Q)_m]·[Q̃^{n²/4}Ỹⁿ/(Q̃)_n]`. -/
def z9_term (x u : ℂ) (m n : ℕ) : ℂ :=
  -I * z9_b x * cexp (-(π * I * z7_cb x ^ 2 / 2) + 2 * π * I * u * z7_cb x) *
    (z7_Pq x / z7_Pq (-1 / x)) * ((-1) ^ (m * n) *
      (z7_r x ^ (m ^ 2) * z7_Y x u ^ m / qPochhammer (z7_r x ^ 4) (z7_r x ^ 4) m) *
      (crt x ^ (n ^ 2) * z7_Yt x u ^ n / qPochhammer (crt x ^ 4) (crt x ^ 4) n))

/-- **The residues of `F`** (proof of Theorem 120): at the pole `c_b + i(mb + n/b)`,
`2πi·G/D' = z9_term x u m n`, `G = N·e^{−πiy²/2+2πiuy}`. -/
theorem z9_residue (hx : 0 < x.im) (u : ℂ) (m n : ℕ) :
    2 * π * I * (z9_N x (z9_pt x (m + 1 / 2) (n + 1 / 2)) *
      z9_gauss u (z9_pt x (m + 1 / 2) (n + 1 / 2)) /
      (-(2 * π / z9_b x) * (qPochhammer (z9_Qt x ^ n)⁻¹ (z9_Qt x) n *
        qPochhammerInf (z9_Qt x) (z9_Qt x)))) = z9_term x u m n := by
  set p := z9_pt x (m + 1 / 2) (n + 1 / 2)
  have hb := z9_b_ne_zero hx
  have hpi : (π : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
  have hQm := qPochhammer_self_ne_zero (z9_norm_Q_lt_one hx) m
  have hQtn := qPochhammer_self_ne_zero (z9_norm_Qt_lt_one hx) n
  have hQti : qPochhammerInf (z9_Qt x) (z9_Qt x) ≠ 0 :=
    qPochhammerInf_ne_zero _ (z9_norm_Qt_lt_one hx) fun i h ↦ by
      have h1 := congrArg norm h
      rw [norm_mul, norm_pow, norm_one, ← pow_succ'] at h1
      exact absurd h1 (pow_lt_one₀ (norm_nonneg _) (z9_norm_Qt_lt_one hx) (Nat.succ_ne_zero i)).ne
  have hC : z9_Qt x ^ (n + 1).choose 2 ≠ 0 := pow_ne_zero _ (z9_Qt_ne_zero x)
  have hs : ((-1 : ℂ)) ^ n ≠ 0 := pow_ne_zero _ (by norm_num)
  have hss : ((-1 : ℂ)) ^ n * (-1) ^ n = 1 := by rw [← mul_pow]; simp
  have e1 : z9_N x p = qPochhammerInf (z9_Q x) (z9_Q x) / qPochhammer (z9_Q x) (z9_Q x) m :=
    eq_div_of_mul_eq hQm (z9_N_pole hx m n)
  have e2 : qPochhammer (z9_Qt x ^ n)⁻¹ (z9_Qt x) n =
      (-1) ^ n * qPochhammer (z9_Qt x) (z9_Qt x) n / z9_Qt x ^ (n + 1).choose 2 :=
    eq_div_of_mul_eq hC (qPochhammer_inv_pow (z9_Qt_ne_zero x) n)
  have e3 : z9_gauss u p = (cexp (-(π * I * z7_cb x ^ 2 / 2) + 2 * π * I * u * z7_cb x) *
      (-1) ^ (m * n) * (z7_r x ^ (m ^ 2) * z7_Y x u ^ m) * (crt x ^ (n ^ 2) * z7_Yt x u ^ n)) /
      ((-1) ^ n * z9_Qt x ^ (n + 1).choose 2) :=
    eq_div_of_mul_eq (mul_ne_zero hs hC) (by rw [mul_comm]; exact z9_gauss_pole hx u m n)
  rw [e1, e2, e3, z9_term, z9_Pq_eq hx, z9_Pqt_eq hx, z9_r_pow_four, z9_crt_pow_four]
  field_simp
  rw [show ((-1 : ℂ) ^ n) ^ 2 = 1 by rw [sq, hss], mul_one]

end MockTheta.Z9
