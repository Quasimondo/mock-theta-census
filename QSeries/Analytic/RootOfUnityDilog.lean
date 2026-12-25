module

public import QSeries.Analytic.RootOfUnity
public import QSeries.Analytic.BlochWigner
import Mathlib.Tactic
import Mathlib.Topology.Algebra.InfiniteSum.Field

/-!
# `log ‖(a; Q)_∞‖` near a root of unity, to the dilogarithm

Let `ζ` be a primitive `m`-th root of unity, `Q = ζe^{−t}` with `t > 0`, and `‖a‖ < 1`. Then

  `|log ‖(a; Q)_∞‖ + Re Li₂(a^m)/(m²t)| ≤ (1 + C_m)·log(1/(1 − ‖a‖))`

(`abs_log_norm_qPochhammerInf_add_li2_le`), with `C_m = rootGapConst m` of `RootOfUnity.lean`.
The proof expands `log ‖(a; Q)_∞‖ = −Re Σ_{d≥1} a^d/(d(1 − Q^d))`. For `m ∣ d`,
`Q^d = e^{−td}` and `1/(1 − e^{−td}) = 1/(td) + ρ` with `0 ≤ ρ ≤ 1`; the terms `a^d/(td²)` over
`d ∈ mℕ` sum to `Li₂(a^m)/(m²t)`. For `m ∤ d`, `|1 − Q^d| ≥ c_m`.
-/

@[expose] public section

namespace QSeries.Analytic

open Filter Topology Finset

variable {m : ℕ} {ζ : ℂ}

/-- `0 ≤ 1/(1 − e^{−x}) − 1/x ≤ 1` for `x > 0`. -/
lemma inv_one_sub_exp_neg_sub_inv {x : ℝ} (hx : 0 < x) :
    0 ≤ (1 - Real.exp (-x))⁻¹ - x⁻¹ ∧ (1 - Real.exp (-x))⁻¹ - x⁻¹ ≤ 1 := by
  have h1 : 0 < 1 - Real.exp (-x) := by
    have := Real.exp_lt_one_iff.2 (by linarith : -x < 0); linarith
  have h2 : 1 - Real.exp (-x) ≤ x := by have := Real.add_one_le_exp (-x); linarith
  have h3 := one_div_one_sub_exp_neg_le hx
  rw [one_div] at h3
  refine ⟨sub_nonneg.2 (inv_anti₀ h1 h2), ?_⟩
  rw [one_div] at h3
  linarith

/-- **The logarithm of `‖(a; Q)_∞‖` to the dilogarithm.** For a primitive `m`-th root of unity
`ζ`, `Q = ζe^{−t}`, `t > 0` and `‖a‖ < 1`:
`|log ‖(a; Q)_∞‖ + Re Li₂(a^m)/(m²t)| ≤ (1 + C_m)·log(1/(1 − ‖a‖))`. -/
theorem abs_log_norm_qPochhammerInf_add_li2_le (hm : 0 < m) (hζ : IsPrimitiveRoot ζ m)
    {t : ℝ} (ht : 0 < t) {a : ℂ} (ha : ‖a‖ < 1) :
    |Real.log ‖qPochhammerInf a (ζ * (Real.exp (-t) : ℂ))‖ + (li2 (a ^ m)).re / (m ^ 2 * t)| ≤
      (1 + rootGapConst m) * Real.log (1 / (1 - ‖a‖)) := by
  set r := Real.exp (-t) with hr
  set Q : ℂ := ζ * (r : ℂ) with hQdef
  set C := rootGapConst m with hC
  have hC0 : 0 ≤ C := rootGapConst_nonneg m
  have hr0 : 0 < r := Real.exp_pos _
  have hr1 : r < 1 := Real.exp_lt_one_iff.mpr (by linarith)
  have hζn : ‖ζ‖ = 1 := hζ.norm'_eq_one hm.ne'
  have hQn : ‖Q‖ = r := by
    rw [hQdef, norm_mul, hζn, one_mul, Complex.norm_real, Real.norm_of_nonneg hr0.le]
  have hQ : ‖Q‖ < 1 := hQn ▸ hr1
  set s := ‖a‖ with hs
  have hs0 : 0 ≤ s := norm_nonneg _
  have haQ : ∀ k : ℕ, ‖a * Q ^ k‖ < 1 := fun k ↦ by
    rw [norm_mul, norm_pow]
    calc s * ‖Q‖ ^ k ≤ s * 1 := by gcongr; exact pow_le_one₀ (norm_nonneg _) hQ.le
      _ < 1 := by linarith
  -- the norm as the exponential of a sum of logarithms
  have hpos : ∀ k : ℕ, 0 < ‖1 - a * Q ^ k‖ := fun k ↦ by
    refine norm_pos_iff.mpr (sub_ne_zero.mpr fun h ↦ ?_)
    have := haQ k
    rw [← h, norm_one] at this; exact lt_irrefl _ this
  have hsl : Summable fun k : ℕ ↦ Real.log ‖1 - a * Q ^ k‖ := by
    have := Summable.summable_log_norm_one_add (f := fun k : ℕ ↦ -(a * Q ^ k))
      (by simpa using summable_norm_mul_pow a hQ)
    simpa [← sub_eq_add_neg] using this
  have hnorm : ‖qPochhammerInf a Q‖ = Real.exp (∑' k : ℕ, Real.log ‖1 - a * Q ^ k‖) := by
    rw [qPochhammerInf_eq_tprod a hQ, Multipliable.norm_tprod (multipliable_qPochhammerInf a hQ),
      Real.rexp_tsum_eq_tprod hpos hsl]
  have hlog0 : Real.log ‖qPochhammerInf a Q‖ = ∑' k : ℕ, Real.log ‖1 - a * Q ^ k‖ := by
    rw [hnorm, Real.log_exp]
  -- the double series
  set F : ℕ → ℕ → ℂ := fun k d ↦ (a * Q ^ k) ^ (d + 1) / (d + 1) with hF
  have hd1 : ∀ d : ℕ, ‖((d : ℂ) + 1)‖ = d + 1 := fun d ↦ by
    rw [show ((d : ℂ) + 1) = ((d + 1 : ℕ) : ℂ) by push_cast; ring, Complex.norm_natCast]
    push_cast; ring
  have hFle : ∀ k d, ‖F k d‖ ≤ r ^ k * s ^ d := fun k d ↦ by
    simp only [hF, norm_div, norm_pow, norm_mul, hQn, hd1]
    have h1 : (1 : ℝ) ≤ (d : ℝ) + 1 := by have := d.cast_nonneg (α := ℝ); linarith
    have hs1 : s < 1 := ha
    calc (s * r ^ k) ^ (d + 1) / ((d : ℝ) + 1) ≤ (s * r ^ k) ^ (d + 1) :=
          div_le_self (by positivity) h1
      _ = s ^ (d + 1) * (r ^ k) ^ (d + 1) := mul_pow _ _ _
      _ ≤ s ^ d * r ^ k := by
          have e1 : s ^ (d + 1) ≤ s ^ d := pow_le_pow_of_le_one hs0 hs1.le (by omega)
          have e2 : (r ^ k) ^ (d + 1) ≤ (r ^ k) ^ 1 :=
            pow_le_pow_of_le_one (by positivity) (pow_le_one₀ hr0.le hr1.le) (by omega)
          rw [pow_one] at e2
          exact mul_le_mul e1 e2 (by positivity) (by positivity)
      _ = _ := by ring
  have hgr := summable_geometric_of_lt_one hr0.le hr1
  have hgs := summable_geometric_of_lt_one hs0 ha
  have hFs : Summable (Function.uncurry F) :=
    Summable.of_norm_bounded (hgr.mul_of_nonneg hgs (fun _ ↦ by positivity) fun _ ↦ by positivity)
      fun p ↦ hFle p.1 p.2
  have hlog : ∀ k, Real.log ‖1 - a * Q ^ k‖ = -(∑' d, F k d).re := fun k ↦ by
    have := (Complex.hasSum_taylorSeries_neg_log' (haQ k)).tsum_eq
    simp only [hF]
    rw [this, Complex.neg_re, neg_neg, Complex.log_re]
  set A : ℕ → ℂ := fun d ↦ a ^ (d + 1) / (d + 1) * (1 - Q ^ (d + 1))⁻¹ with hA
  have hQd : ∀ d : ℕ, ‖Q ^ (d + 1)‖ < 1 := fun d ↦ by
    rw [norm_pow]; exact pow_lt_one₀ (norm_nonneg _) hQ (by omega)
  have hinner : ∀ d, ∑' k, F k d = A d := fun d ↦ by
    simp only [hA]
    rw [← tsum_geometric_of_norm_lt_one (hQd d), ← tsum_mul_left]
    congr 1; ext k
    simp only [hF]
    rw [mul_pow, ← pow_mul, ← pow_mul, mul_comm k (d + 1)]; ring
  have hsA : Summable A := by
    have := hFs.prod_symm.prod
    simpa [Function.uncurry, hinner] using this
  have hS : ∑' k : ℕ, Real.log ‖1 - a * Q ^ k‖ = -(∑' d, A d).re := by
    simp_rw [hlog]
    have hsk : Summable fun k ↦ ∑' d, F k d := hFs.prod
    rw [tsum_neg, ← Complex.re_tsum hsk, ← hFs.tsum_comm]
    simp_rw [hinner]
  -- the main part `B`
  set B : ℕ → ℂ := fun d ↦ if m ∣ d + 1 then a ^ (d + 1) / ((t : ℂ) * ((d : ℂ) + 1) ^ 2) else 0
    with hB
  have hBle : ∀ d, ‖B d‖ ≤ s ^ (d + 1) / t := fun d ↦ by
    simp only [hB]
    split_ifs
    · rw [norm_div, norm_mul, norm_pow, norm_pow, hd1, Complex.norm_real,
        Real.norm_of_nonneg ht.le]
      have h1 : (1 : ℝ) ≤ ((d : ℝ) + 1) ^ 2 := by
        have := d.cast_nonneg (α := ℝ); nlinarith
      rw [← hs, div_le_div_iff₀ (by positivity) ht]
      have : 0 ≤ s ^ (d + 1) := by positivity
      have h2 : t ≤ t * ((d : ℝ) + 1) ^ 2 := by nlinarith
      have := mul_le_mul_of_nonneg_left h2 this
      linarith
    · rw [norm_zero]; positivity
  have hsB : Summable B :=
    Summable.of_norm_bounded ((hgs.mul_left s).div_const t) fun d ↦ (hBle d).trans
      (le_of_eq (by rw [pow_succ]; ring))
  -- `Σ B = Li₂(a^m)/(m²t)`
  set g : ℕ → ℕ := fun n ↦ m * (n + 1) - 1 with hg
  have hg1 : ∀ n, g n + 1 = m * (n + 1) := fun n ↦ by
    simp only [hg]; have : 1 ≤ m * (n + 1) := Nat.one_le_iff_ne_zero.2 (by positivity); omega
  have hginj : Function.Injective g := fun n₁ n₂ h ↦ by
    have e1 := hg1 n₁; have e2 := hg1 n₂
    rw [h] at e1
    have : m * (n₁ + 1) = m * (n₂ + 1) := by omega
    have := Nat.eq_of_mul_eq_mul_left hm this
    omega
  have hsupp : Function.support B ⊆ Set.range g := by
    intro d hd
    simp only [Function.mem_support, hB, ne_eq, ite_eq_right_iff, not_forall] at hd
    obtain ⟨⟨j, hj⟩, -⟩ := hd
    have hj0 : 1 ≤ j := by
      rcases Nat.eq_zero_or_pos j with h | h
      · rw [h] at hj; omega
      · exact h
    refine ⟨j - 1, ?_⟩
    have := hg1 (j - 1)
    rw [Nat.sub_add_cancel hj0] at this
    omega
  have hm0 : (m : ℂ) ≠ 0 := by exact_mod_cast hm.ne'
  have ht0 : (t : ℂ) ≠ 0 := by exact_mod_cast ht.ne'
  have hBg : ∀ n, B (g n) = (a ^ m) ^ (n + 1) / ((n : ℂ) + 1) ^ 2 / ((m : ℂ) ^ 2 * t) := by
    intro n
    have hdv : m ∣ g n + 1 := ⟨n + 1, hg1 n⟩
    simp only [hB, hdv, ↓reduceIte]
    have hc : ((g n : ℕ) : ℂ) + 1 = (m : ℂ) * ((n : ℂ) + 1) := by
      exact_mod_cast hg1 n
    rw [hc, hg1, ← pow_mul]
    have hn1 : (n : ℂ) + 1 ≠ 0 := by exact_mod_cast (Nat.succ_ne_zero n)
    field_simp
  have hsumB : ∑' d, B d = li2 (a ^ m) / ((m : ℂ) ^ 2 * t) := by
    rw [← hginj.tsum_eq hsupp]
    simp_rw [hBg]
    rw [tsum_div_const, li2]
  -- the error `E = A − B`
  have hEle : ∀ d, ‖A d - B d‖ ≤ (1 + C) * (s ^ (d + 1) / (d + 1)) := by
    intro d
    by_cases hmd : m ∣ d + 1
    · have hz : ζ ^ (d + 1) = 1 := by
        obtain ⟨j, hj⟩ := hmd; rw [hj, pow_mul, hζ.pow_eq_one, one_pow]
      have hQr : Q ^ (d + 1) = ((Real.exp (-(t * (d + 1))) : ℝ) : ℂ) := by
        rw [hQdef, mul_pow, hz, one_mul, ← Complex.ofReal_pow, hr, ← Real.exp_nat_mul]
        congr 2; push_cast; ring
      have hx : 0 < t * ((d : ℝ) + 1) := by positivity
      obtain ⟨hρ0, hρ1⟩ := inv_one_sub_exp_neg_sub_inv hx
      set ρ := (1 - Real.exp (-(t * ((d : ℝ) + 1))))⁻¹ - (t * ((d : ℝ) + 1))⁻¹ with hρ
      have hE : A d - B d = a ^ (d + 1) / ((d : ℂ) + 1) * (ρ : ℂ) := by
        simp only [hA, hB, hmd, ↓reduceIte, hQr]
        have hd0 : (d : ℂ) + 1 ≠ 0 := by exact_mod_cast (Nat.succ_ne_zero d)
        rw [hρ]
        push_cast
        field_simp
      rw [hE, norm_mul, norm_div, norm_pow, hd1, Complex.norm_real, Real.norm_of_nonneg hρ0]
      have : 0 ≤ s ^ (d + 1) / ((d : ℝ) + 1) := by positivity
      nlinarith
    · have hB0 : B d = 0 := by simp only [hB, hmd, ↓reduceIte]
      rw [hB0, sub_zero]
      have hD : ‖1 - Q ^ (d + 1)‖⁻¹ ≤ C := by
        have hg := rootGap_le_norm_one_sub_pow_mul hm hζ hmd (y := r ^ (d + 1)) (by positivity)
        have hc1 : m ≠ 1 := by rintro rfl; exact hmd (one_dvd _)
        simp only [hC, rootGapConst, hc1, ↓reduceIte]
        rw [hQdef, mul_pow, ← Complex.ofReal_pow]
        exact inv_anti₀ (rootGap_pos hm) hg
      simp only [hA, norm_mul, norm_div, norm_inv, norm_pow, hd1]
      have : 0 ≤ s ^ (d + 1) / ((d : ℝ) + 1) := by positivity
      calc s ^ (d + 1) / ((d : ℝ) + 1) * ‖1 - Q ^ (d + 1)‖⁻¹ ≤
          s ^ (d + 1) / ((d : ℝ) + 1) * C := by gcongr
        _ ≤ _ := by nlinarith
  have hlogs := Real.hasSum_pow_div_log_of_abs_lt_one (x := s) (by rw [abs_of_nonneg hs0]; exact ha)
  have hsE : Summable fun d ↦ ‖A d - B d‖ :=
    Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) hEle (hlogs.summable.mul_left _)
  have hEsum : ∑' d, ‖A d - B d‖ ≤ (1 + C) * Real.log (1 / (1 - s)) := by
    refine (hsE.tsum_le_tsum hEle (hlogs.summable.mul_left _)).trans (le_of_eq ?_)
    rw [tsum_mul_left, hlogs.tsum_eq, one_div, Real.log_inv]
  -- assemble
  rw [hlog0, hS]
  have hre : (li2 (a ^ m)).re / (m ^ 2 * t) = (∑' d, B d).re := by
    rw [hsumB]
    have : ((m : ℂ) ^ 2 * t) = (((m : ℝ) ^ 2 * t : ℝ) : ℂ) := by push_cast; ring
    rw [this, Complex.div_ofReal_re]
  rw [hre]
  have hdiff : -(∑' d, A d).re + (∑' d, B d).re = -(∑' d, (A d - B d)).re := by
    rw [hsA.tsum_sub hsB, Complex.sub_re]; ring
  rw [hdiff, abs_neg]
  refine (Complex.abs_re_le_norm _).trans ((norm_tsum_le_tsum_norm hsE).trans hEsum)

end QSeries.Analytic
