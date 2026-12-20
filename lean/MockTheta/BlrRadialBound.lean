module

public import MockTheta.BlrRadialProd
public import Mathlib.Analysis.SpecialFunctions.Complex.LogBounds
public import Mathlib.RingTheory.RootsOfUnity.Complex
import Mathlib

/-!
# BLR `k = 1` paper, Lemma 8.1 (v250 Lemma P339 (1)): the size of `(Qⁿ; Q)_∞` near a root of unity

For a primitive `m`-th root of unity `ζ` and `Q = ζ e^{−t}`, `t > 0`,
`log ‖(Qⁿ; Q)_∞‖ ≤ −e^{−mnt}/(m² t) + C log(1/(1 − e^{−nt}))` for every `n ≥ 1`. As in the
addendum: `log ‖(Qⁿ; Q)_∞‖ = −Re Σ_{d ≥ 1} Q^{nd}/(d (1 − Q^d))`; the terms with `m ∣ d` are
`≥ 0` and the term `d = m` is `≥ e^{−mnt}/(m² t)`; for `m ∤ d`, `‖1 − Q^d‖ ≥ c > 0`.
-/

@[expose] public section

namespace MockTheta.BlrRadial

open Filter Topology Finset

/-- A lower bound for `‖1 − w y‖`, `y ≥ 0`, when `‖w‖ = 1`. -/
noncomputable def bld_cw (w : ℂ) : ℝ := if 0 < w.re then |w.im| else 1

lemma bld_cw_le {w : ℂ} (hw : ‖w‖ = 1) {y : ℝ} (hy : 0 ≤ y) : bld_cw w ≤ ‖1 - w * y‖ := by
  have hw2 : w.re ^ 2 + w.im ^ 2 = 1 := by
    have := Complex.sq_norm w; rw [hw, Complex.normSq_apply] at this; nlinarith
  have hz : ‖1 - w * y‖ ^ 2 = 1 - 2 * y * w.re + y ^ 2 := by
    rw [Complex.sq_norm, Complex.normSq_apply]
    simp only [Complex.sub_re, Complex.one_re, Complex.mul_re, Complex.ofReal_re,
      Complex.ofReal_im, Complex.sub_im, Complex.one_im, Complex.mul_im]
    nlinarith
  unfold bld_cw
  split_ifs with h
  · rw [← sq_le_sq₀ (abs_nonneg _) (norm_nonneg _), sq_abs, hz]
    nlinarith [sq_nonneg (y - w.re)]
  · rw [← sq_le_sq₀ zero_le_one (norm_nonneg _), hz]
    nlinarith

lemma bld_cw_pos {w : ℂ} (hw : ‖w‖ = 1) (h1 : w ≠ 1) : 0 < bld_cw w := by
  have hw2 : w.re ^ 2 + w.im ^ 2 = 1 := by
    have := Complex.sq_norm w; rw [hw, Complex.normSq_apply] at this; nlinarith
  unfold bld_cw
  split_ifs with h
  · refine abs_pos.mpr fun him ↦ h1 ?_
    rw [him] at hw2
    have : w.re = 1 := by nlinarith
    exact Complex.ext (by simpa using this) (by simpa using him)
  · exact one_pos

lemma bld_cw_le_one {w : ℂ} (hw : ‖w‖ = 1) : bld_cw w ≤ 1 := by
  unfold bld_cw
  split_ifs
  · exact hw ▸ Complex.abs_im_le_norm w
  · exact le_rfl

variable {m : ℕ} {ζ : ℂ}

/-- There is `c > 0` with `‖1 − ζ^D y‖ ≥ c` for all `y ≥ 0` and `m ∤ D`. -/
lemma bld_exists_c (hm : 0 < m) (hζ : IsPrimitiveRoot ζ m) :
    ∃ c : ℝ, 0 < c ∧ ∀ D : ℕ, ¬ m ∣ D → ∀ y : ℝ, 0 ≤ y → c ≤ ‖1 - ζ ^ D * y‖ := by
  have hn : ∀ j, ‖ζ ^ j‖ = 1 := fun j ↦ by rw [norm_pow, hζ.norm'_eq_one hm.ne', one_pow]
  refine ⟨∏ j ∈ Ico 1 m, bld_cw (ζ ^ j), prod_pos fun j hj ↦ bld_cw_pos (hn j) ?_, ?_⟩
  · intro h
    have := hζ.dvd_of_pow_eq_one j h
    simp only [mem_Ico] at hj
    exact absurd (Nat.le_of_dvd (by omega) this) (by omega)
  · intro D hD y hy
    have hj : D % m ∈ Ico 1 m := by
      simp only [mem_Ico]
      exact ⟨Nat.pos_of_ne_zero fun h ↦ hD (Nat.dvd_of_mod_eq_zero h), Nat.mod_lt _ hm⟩
    have hpow : ζ ^ D = ζ ^ (D % m) := by
      conv_lhs => rw [← Nat.mod_add_div D m, pow_add, pow_mul, hζ.pow_eq_one, one_pow, mul_one]
    rw [← mul_prod_erase _ _ hj, hpow]
    refine le_trans ?_ (bld_cw_le (hn _) hy)
    refine mul_le_of_le_one_right (bld_cw_pos (hn _) ?_).le
      (prod_le_one₀ (fun j hj' ↦ (bld_cw_pos (hn j) fun h ↦ ?_).le) fun j _ ↦ bld_cw_le_one (hn j))
    · intro h
      have := hζ.dvd_of_pow_eq_one _ h
      exact hD (Nat.dvd_of_mod_eq_zero (Nat.eq_zero_of_dvd_of_lt this (Nat.mod_lt _ hm)))
    · have := hζ.dvd_of_pow_eq_one j h
      have := mem_Ico.mp (mem_of_mem_erase hj')
      exact absurd (Nat.le_of_dvd (by omega) ‹m ∣ j›) (by omega)

/-- `‖(Qⁿ; Q)_∞‖ = exp(Σ_k log ‖1 − Q^{n+k}‖)` for `‖Q‖ < 1`, `n ≥ 1`. -/
lemma bld_norm_pinf_eq_exp {Q : ℂ} (hQ : ‖Q‖ < 1) {n : ℕ} (hn : 1 ≤ n) :
    ‖bld_pinf Q n‖ = Real.exp (∑' k : ℕ, Real.log ‖1 - Q ^ (n + k)‖) := by
  have hpos : ∀ k, 0 < ‖1 - Q ^ (n + k)‖ := fun k ↦ by
    refine norm_pos_iff.mpr (sub_ne_zero.mpr fun h ↦ ?_)
    have : ‖Q ^ (n + k)‖ < 1 := by
      rw [norm_pow]; exact pow_lt_one₀ (norm_nonneg _) hQ (by omega)
    rw [← h, norm_one] at this; exact lt_irrefl _ this
  have hs : Summable fun k : ℕ ↦ Real.log ‖1 - Q ^ (n + k)‖ := by
    have := Summable.summable_log_norm_one_add (f := fun k : ℕ ↦ -Q ^ (n + k))
      (by simpa using bld_summable_norm hQ n)
    simpa [← sub_eq_add_neg] using this
  rw [bld_pinf, Multipliable.norm_tprod (bld_mult hQ n), Real.rexp_tsum_eq_tprod hpos hs]

/-- The main estimate behind Lemma P339 (1), with `C = 1/c`. -/
lemma bld_sum_log_le (hm : 0 < m) (hζ : IsPrimitiveRoot ζ m) {c : ℝ} (hc : 0 < c)
    (hcD : ∀ D : ℕ, ¬ m ∣ D → ∀ y : ℝ, 0 ≤ y → c ≤ ‖1 - ζ ^ D * y‖) {t : ℝ} (ht : 0 < t)
    {n : ℕ} (hn : 1 ≤ n) :
    ∑' k : ℕ, Real.log ‖1 - (ζ * (Real.exp (-t) : ℂ)) ^ (n + k)‖ ≤
      -(Real.exp (-t) ^ (n * m) / (m * (1 - Real.exp (-t) ^ m))) +
        c⁻¹ * -Real.log (1 - Real.exp (-t) ^ n) := by
  set r := Real.exp (-t) with hr
  set Q : ℂ := ζ * (r : ℂ) with hQdef
  have hr0 : 0 < r := Real.exp_pos _
  have hr1 : r < 1 := Real.exp_lt_one_iff.mpr (by linarith)
  have hζn : ‖ζ‖ = 1 := hζ.norm'_eq_one hm.ne'
  have hQn : ‖Q‖ = r := by
    rw [hQdef, norm_mul, hζn, one_mul, Complex.norm_real, Real.norm_of_nonneg hr0.le]
  have hQ : ‖Q‖ < 1 := hQn ▸ hr1
  -- the double series `F k d = Q^{(n+k)(d+1)}/(d+1)`
  set F : ℕ → ℕ → ℂ := fun k d ↦ Q ^ ((n + k) * (d + 1)) / (d + 1) with hF
  have hFle : ∀ k d, ‖F k d‖ ≤ r ^ k * r ^ d := fun k d ↦ by
    simp only [hF, norm_div, norm_pow, hQn]
    have h1 : (1 : ℝ) ≤ ‖((d : ℂ) + 1)‖ := by
      rw [show ((d : ℂ) + 1) = ((d + 1 : ℕ) : ℂ) by push_cast; ring, Complex.norm_natCast]
      exact_mod_cast Nat.succ_pos d
    calc r ^ ((n + k) * (d + 1)) / ‖((d : ℂ) + 1)‖ ≤ r ^ ((n + k) * (d + 1)) :=
          div_le_self (by positivity) h1
      _ ≤ r ^ (k + d) := pow_le_pow_of_le_one hr0.le hr1.le (by nlinarith)
      _ = _ := pow_add _ _ _
  have hg := summable_geometric_of_lt_one hr0.le hr1
  have hFs : Summable (Function.uncurry F) :=
    Summable.of_norm_bounded (hg.mul_of_nonneg hg (fun _ ↦ by positivity) fun _ ↦ by positivity)
      fun p ↦ hFle p.1 p.2
  have hlog : ∀ k, Real.log ‖1 - Q ^ (n + k)‖ = -(∑' d, F k d).re := fun k ↦ by
    have hz : ‖Q ^ (n + k)‖ < 1 := by
      rw [norm_pow]; exact pow_lt_one₀ (norm_nonneg _) hQ (by omega)
    have := (Complex.hasSum_taylorSeries_neg_log' hz).tsum_eq
    simp only [hF, pow_mul]
    rw [this, Complex.neg_re, neg_neg, Complex.log_re]
  -- the inner sums over `k`
  set a : ℕ → ℂ := fun d ↦ Q ^ (n * (d + 1)) / (d + 1) * (1 - Q ^ (d + 1))⁻¹ with ha
  have hQd : ∀ d : ℕ, ‖Q ^ (d + 1)‖ < 1 := fun d ↦ by
    rw [norm_pow]; exact pow_lt_one₀ (norm_nonneg _) hQ (by omega)
  have hinner : ∀ d, ∑' k, F k d = a d := fun d ↦ by
    simp only [ha]
    rw [← tsum_geometric_of_norm_lt_one (hQd d), ← tsum_mul_left]
    congr 1; ext k
    simp only [hF]
    rw [add_mul, pow_add, ← pow_mul, mul_comm k]; ring
  have hsa : Summable a := by
    have := hFs.prod_symm.prod
    simpa [Function.uncurry, hinner] using this
  have hS : ∑' k : ℕ, Real.log ‖1 - Q ^ (n + k)‖ = -∑' d, (a d).re := by
    simp_rw [hlog]
    have hsk : Summable fun k ↦ ∑' d, F k d := hFs.prod
    rw [tsum_neg, ← Complex.re_tsum hsk, ← hFs.tsum_comm]
    simp_rw [hinner]
    rw [Complex.re_tsum hsa]
  rw [hS]
  -- termwise lower bound for `Re a_d`
  set A : ℝ := r ^ (n * m) / (m * (1 - r ^ m)) with hA
  set g : ℕ → ℝ := fun d ↦ (if d = m - 1 then A else 0) - c⁻¹ * ((r ^ n) ^ (d + 1) / (d + 1))
    with hgdef
  have hlogs := Real.hasSum_pow_div_log_of_abs_lt_one
    (x := r ^ n) (by rw [abs_of_pos (by positivity)]; exact pow_lt_one₀ hr0.le hr1 (by omega))
  have hgs : HasSum g (A - c⁻¹ * -Real.log (1 - r ^ n)) :=
    (hasSum_ite_eq (m - 1) A).sub (hlogs.mul_left c⁻¹)
  have hle : ∀ d, g d ≤ (a d).re := by
    intro d
    have hpos : 0 ≤ c⁻¹ * ((r ^ n) ^ (d + 1) / (d + 1)) := by positivity
    by_cases hmd : m ∣ d + 1
    · -- `Q^{d+1} = r^{d+1}` is real
      have hz : ζ ^ (d + 1) = 1 := by
        obtain ⟨j, hj⟩ := hmd; rw [hj, pow_mul, hζ.pow_eq_one, one_pow]
      have hreal : a d = ((r ^ (n * (d + 1)) / (d + 1) * (1 - r ^ (d + 1))⁻¹ : ℝ) : ℂ) := by
        rw [ha]
        simp only [hQdef, mul_pow, mul_comm n (d + 1), pow_mul, hz, one_mul]
        push_cast
        ring
      have h1r : 0 < 1 - r ^ (d + 1) := by
        have := pow_lt_one₀ hr0.le hr1 (by omega : d + 1 ≠ 0); linarith
      rw [hreal, Complex.ofReal_re]
      simp only [hgdef]
      split_ifs with hd
      · have : d + 1 = m := by omega
        rw [hA, ← this]
        push_cast
        simp only [div_eq_mul_inv] at hpos ⊢
        have e : r ^ (n * (d + 1)) * (((d : ℝ) + 1) * (1 - r ^ (d + 1)))⁻¹ =
            r ^ (n * (d + 1)) * ((d : ℝ) + 1)⁻¹ * (1 - r ^ (d + 1))⁻¹ := by rw [mul_inv]; ring
        linarith
      · have : 0 ≤ r ^ (n * (d + 1)) / (d + 1) * (1 - r ^ (d + 1))⁻¹ := by positivity
        linarith
    · have hd : d ≠ m - 1 := fun h ↦ hmd ⟨1, by omega⟩
      simp only [hgdef, hd, ↓reduceIte, zero_sub]
      have hD : c ≤ ‖1 - Q ^ (d + 1)‖ := by
        rw [hQdef, mul_pow, ← Complex.ofReal_pow]; exact hcD _ hmd _ (by positivity)
      have hd1 : ‖((d : ℂ) + 1)‖ = d + 1 := by
        rw [show ((d : ℂ) + 1) = ((d + 1 : ℕ) : ℂ) by push_cast; ring, Complex.norm_natCast]
        push_cast; ring
      have hnorm : ‖a d‖ ≤ c⁻¹ * ((r ^ n) ^ (d + 1) / (d + 1)) := by
        simp only [ha, norm_mul, norm_div, norm_inv, norm_pow, hQn, hd1, ← pow_mul]
        rw [mul_comm c⁻¹]
        gcongr
      linarith [neg_abs_le (a d).re, Complex.abs_re_le_norm (a d)]
  have h2 := hasSum_le hle hgs (Complex.hasSum_re hsa.hasSum)
  rw [← Complex.re_tsum hsa]
  linarith

/-- `exp(−(m n t))/(m² t) ≤ e^{−tnm}/(m (1 − e^{−tm}))`. -/
lemma bld_A_ge (hm : 0 < m) {t : ℝ} (ht : 0 < t) (n : ℕ) :
    Real.exp (-(m * n * t)) / (m ^ 2 * t) ≤
      Real.exp (-t) ^ (n * m) / (m * (1 - Real.exp (-t) ^ m)) := by
  have hm' : (0 : ℝ) < m := by exact_mod_cast hm
  rw [← Real.exp_nat_mul, ← Real.exp_nat_mul]
  have h1 : 0 < 1 - Real.exp (m * -t) := by
    have : Real.exp (m * -t) < 1 := Real.exp_lt_one_iff.mpr (by nlinarith)
    linarith
  have h2 : 1 - Real.exp (m * -t) ≤ m * t := by
    have := Real.add_one_le_exp (m * -t); linarith
  have e : Real.exp (-(m * n * t)) = Real.exp (((n * m : ℕ) : ℝ) * -t) := by
    congr 1; push_cast; ring
  rw [e]
  apply div_le_div_of_nonneg_left (by positivity) (by positivity)
  nlinarith

/-- `‖(Qⁿ; Q)_∞‖ ≤ exp(−e^{−mnt}/(m² t) + C log(1/(1 − e^{−nt})))`, the form of Lemma P339 (1)
used below. -/
lemma bld_norm_pinf_le_exp (hm : 0 < m) (hζ : IsPrimitiveRoot ζ m) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ t : ℝ, 0 < t → ∀ n : ℕ, 1 ≤ n →
      ‖bld_pinf (ζ * (Real.exp (-t) : ℂ)) n‖ ≤ Real.exp (-(Real.exp (-(m * n * t)) / (m ^ 2 * t)) +
        C * Real.log (1 / (1 - Real.exp (-(n * t))))) := by
  obtain ⟨c, hc, hcD⟩ := bld_exists_c hm hζ
  refine ⟨c⁻¹, by positivity, fun t ht n hn ↦ ?_⟩
  have hQ : ‖ζ * (Real.exp (-t) : ℂ)‖ < 1 := by
    rw [norm_mul, hζ.norm'_eq_one hm.ne', one_mul, Complex.norm_real,
      Real.norm_of_nonneg (Real.exp_pos _).le]
    exact Real.exp_lt_one_iff.mpr (by linarith)
  rw [bld_norm_pinf_eq_exp hQ hn]
  gcongr
  refine (bld_sum_log_le hm hζ hc hcD ht hn).trans ?_
  have e : Real.exp (-t) ^ n = Real.exp (-(n * t)) := by
    rw [← Real.exp_nat_mul]; congr 1; ring
  rw [e, one_div, Real.log_inv]
  linarith [bld_A_ge hm ht n]

/-- **Lemma P339 (1)** (v250; paper Lemma 8.1, first statement): for a primitive `m`-th root of
unity `ζ` and `Q = ζ e^{−t}` there is `C ≥ 0` with
`log ‖(Qⁿ; Q)_∞‖ ≤ −e^{−mnt}/(m² t) + C log(1/(1 − e^{−nt}))` for all `n ≥ 1`, `t > 0`.

Scope: `ζ ∈ ℂ`, `(Qⁿ; Q)_∞ = bld_pinf Q n` the convergent product. The constant `C` is shown to
exist (as in the paper, `C = 1/c` with `c = ∏_{0<j<m} c(ζ^j) > 0`); the addendum's explicit
`C = 1/c_m` with `c_m = sin(2π/m)` (`m ≥ 5`), `C = 0` for `m = 1`, is not formalised, nor is part
(2) (the three regimes); the proofs below use part (1) directly.

[formalises: v250 Lemma P339 (1, with an unspecified constant)] -/
theorem lemmaP339_1 (hm : 0 < m) (hζ : IsPrimitiveRoot ζ m) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ t : ℝ, 0 < t → ∀ n : ℕ, 1 ≤ n →
      Real.log ‖bld_pinf (ζ * (Real.exp (-t) : ℂ)) n‖ ≤
        -Real.exp (-(m * n * t)) / (m ^ 2 * t) +
          C * Real.log (1 / (1 - Real.exp (-(n * t)))) := by
  obtain ⟨C, hC, h⟩ := bld_norm_pinf_le_exp hm hζ
  refine ⟨C, hC, fun t ht n hn ↦ ?_⟩
  have hQ : ‖ζ * (Real.exp (-t) : ℂ)‖ < 1 := by
    rw [norm_mul, hζ.norm'_eq_one hm.ne', one_mul, Complex.norm_real,
      Real.norm_of_nonneg (Real.exp_pos _).le]
    exact Real.exp_lt_one_iff.mpr (by linarith)
  have hpos : 0 < ‖bld_pinf (ζ * (Real.exp (-t) : ℂ)) n‖ := by
    rw [bld_norm_pinf_eq_exp hQ hn]; exact Real.exp_pos _
  rw [neg_div]
  exact (Real.log_le_iff_le_exp hpos).mpr (h t ht n hn)

end MockTheta.BlrRadial
