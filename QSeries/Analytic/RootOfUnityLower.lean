module

public import QSeries.Analytic.RootOfUnity
public import Mathlib.NumberTheory.ZetaValues
import Mathlib.Tactic

/-!
# A lower bound for `(Q; Q)_∞` as `Q` tends radially to a root of unity

For a primitive `m`-th root of unity `ζ`, `Q = ζ e^{−t}`, `t > 0`, and `C_m = rootGapConst m`:

* `tsum_log_norm_one_sub_ge`:
  `Σ_{k≥1} log ‖1 − Q^k‖ ≥ −π²/(6m²t) + C_m log(1 − e^{−t})`;
* `norm_qPochhammerInf_self_ge`:
  `‖(Q; Q)_∞‖ ≥ exp(−π²/(6m²t) + C_m log(1 − e^{−t}))`.

This is the counterpart of `log_norm_qPochhammerInf_le` (`RootOfUnity.lean`), with the same
expansion `log ‖(Q; Q)_∞‖ = −Re Σ_{d≥1} Q^d/(d(1 − Q^d))`: the terms with `m ∣ d` are at most
`1/(d²t)` (their sum is `π²/(6m²t)`), and for `m ∤ d` the factor `1/(1 − Q^d)` is at most `C_m`.
-/

@[expose] public section

namespace QSeries.Analytic

open Filter Topology Finset Real

variable {m : ℕ} {ζ : ℂ}

/-- `Σ_{d : m ∣ d+1} 1/((d+1)²t) = π²/(6m²t)`. -/
lemma hasSum_dvd_inv_sq (hm : 0 < m) {t : ℝ} (ht : 0 < t) :
    HasSum (fun d : ℕ ↦ if m ∣ d + 1 then 1 / (((d : ℝ) + 1) ^ 2 * t) else 0)
      (π ^ 2 / (6 * m ^ 2 * t)) := by
  have hmR : (0 : ℝ) < m := by exact_mod_cast hm
  set f : ℕ → ℝ := fun d ↦ if m ∣ d + 1 then 1 / (((d : ℝ) + 1) ^ 2 * t) else 0 with hf
  set u : ℕ → ℕ := fun l ↦ m * (l + 1) - 1 with hu
  have hu1 : ∀ l, u l + 1 = m * (l + 1) := fun l ↦ by
    have : 1 ≤ m * (l + 1) := Nat.mul_pos hm (Nat.succ_pos l)
    simp only [hu]
    omega
  have hinj : Function.Injective u := fun a b hab ↦ by
    have h1 := hu1 a
    have h2 := hu1 b
    rw [hab, h2] at h1
    have := Nat.eq_of_mul_eq_mul_left hm h1
    omega
  have hsupp : ∀ d ∉ Set.range u, f d = 0 := fun d hd ↦ by
    simp only [hf]
    rw [ite_eq_right]
    rintro ⟨j, hj⟩
    refine hd ⟨j - 1, ?_⟩
    have hj0 : 0 < j := Nat.pos_of_ne_zero fun h ↦ by rw [h, mul_zero] at hj; omega
    have := hu1 (j - 1)
    rw [Nat.sub_add_cancel hj0, ← hj] at this
    omega
  rw [← hinj.hasSum_iff hsupp]
  have hz : HasSum (fun l : ℕ ↦ (1 : ℝ) / ((l + 1 : ℕ) : ℝ) ^ 2) (π ^ 2 / 6) := by
    have := (hasSum_nat_add_iff' 1).2 hasSum_zeta_two
    simpa using this
  have h2 := hz.mul_left (1 / ((m : ℝ) ^ 2 * t))
  convert h2 using 1
  · ext l
    simp only [Function.comp, hf, hu1 l, dvd_mul_right, ↓reduceIte]
    have e : ((u l : ℕ) : ℝ) + 1 = (m : ℝ) * ((l + 1 : ℕ) : ℝ) := by
      exact_mod_cast congrArg (Nat.cast (R := ℝ)) (hu1 l)
    rw [e]
    field_simp
  · field_simp

/-- **The lower bound for `Σ_k log ‖1 − Q^{k+1}‖`**, `Q = ζ e^{−t}`:
`Σ_k log ‖1 − Q^{1+k}‖ ≥ −π²/(6m²t) + C_m log(1 − e^{−t})`. -/
theorem tsum_log_norm_one_sub_ge (hm : 0 < m) (hζ : IsPrimitiveRoot ζ m) {t : ℝ} (ht : 0 < t) :
    -(π ^ 2 / (6 * m ^ 2 * t)) + rootGapConst m * Real.log (1 - Real.exp (-t)) ≤
      ∑' k : ℕ, Real.log ‖1 - (ζ * (Real.exp (-t) : ℂ)) ^ (1 + k)‖ := by
  set c := rootGapConst m with hcdef
  have hc : 0 ≤ c := rootGapConst_nonneg m
  have hcD : ∀ D : ℕ, ¬ m ∣ D → ∀ y : ℝ, 0 ≤ y → ‖1 - ζ ^ D * y‖⁻¹ ≤ c := by
    intro D hD y hy
    rw [hcdef]
    unfold rootGapConst
    simp only [show m ≠ 1 by rintro rfl; exact hD (one_dvd D), ↓reduceIte]
    exact inv_anti₀ (rootGap_pos hm) (rootGap_le_norm_one_sub_pow_mul hm hζ hD hy)
  set r := Real.exp (-t) with hr
  set Q : ℂ := ζ * (r : ℂ) with hQdef
  have hr0 : 0 < r := Real.exp_pos _
  have hr1 : r < 1 := Real.exp_lt_one_iff.mpr (by linarith)
  have hζn : ‖ζ‖ = 1 := hζ.norm'_eq_one hm.ne'
  have hQn : ‖Q‖ = r := by
    rw [hQdef, norm_mul, hζn, one_mul, Complex.norm_real, Real.norm_of_nonneg hr0.le]
  have hQ : ‖Q‖ < 1 := hQn ▸ hr1
  -- the double series `F k d = Q^{(1+k)(d+1)}/(d+1)`
  set F : ℕ → ℕ → ℂ := fun k d ↦ Q ^ ((1 + k) * (d + 1)) / (d + 1) with hF
  have hFle : ∀ k d, ‖F k d‖ ≤ r ^ k * r ^ d := fun k d ↦ by
    simp only [hF, norm_div, norm_pow, hQn]
    have h1 : (1 : ℝ) ≤ ‖((d : ℂ) + 1)‖ := by
      rw [show ((d : ℂ) + 1) = ((d + 1 : ℕ) : ℂ) by push_cast; ring, Complex.norm_natCast]
      exact_mod_cast Nat.succ_pos d
    calc r ^ ((1 + k) * (d + 1)) / ‖((d : ℂ) + 1)‖ ≤ r ^ ((1 + k) * (d + 1)) :=
          div_le_self (by positivity) h1
      _ ≤ r ^ (k + d) := pow_le_pow_of_le_one hr0.le hr1.le (by nlinarith)
      _ = _ := pow_add _ _ _
  have hg := summable_geometric_of_lt_one hr0.le hr1
  have hFs : Summable (Function.uncurry F) :=
    Summable.of_norm_bounded (hg.mul_of_nonneg hg (fun _ ↦ by positivity) fun _ ↦ by positivity)
      fun p ↦ hFle p.1 p.2
  have hlog : ∀ k, Real.log ‖1 - Q ^ (1 + k)‖ = -(∑' d, F k d).re := fun k ↦ by
    have hz : ‖Q ^ (1 + k)‖ < 1 := by
      rw [norm_pow]; exact pow_lt_one₀ (norm_nonneg _) hQ (by omega)
    have := (Complex.hasSum_taylorSeries_neg_log' hz).tsum_eq
    simp only [hF, pow_mul]
    rw [this, Complex.neg_re, neg_neg, Complex.log_re]
  -- the inner sums over `k`
  set a : ℕ → ℂ := fun d ↦ Q ^ (d + 1) / (d + 1) * (1 - Q ^ (d + 1))⁻¹ with ha
  have hQd : ∀ d : ℕ, ‖Q ^ (d + 1)‖ < 1 := fun d ↦ by
    rw [norm_pow]; exact pow_lt_one₀ (norm_nonneg _) hQ (by omega)
  have hinner : ∀ d, ∑' k, F k d = a d := fun d ↦ by
    simp only [ha]
    rw [← tsum_geometric_of_norm_lt_one (hQd d), ← tsum_mul_left]
    congr 1; ext k
    simp only [hF]
    rw [add_mul, pow_add, ← pow_mul, mul_comm k, one_mul]; ring
  have hsa : Summable a := by
    have := hFs.prod_symm.prod
    simpa [Function.uncurry, hinner] using this
  have hS : ∑' k : ℕ, Real.log ‖1 - Q ^ (1 + k)‖ = -∑' d, (a d).re := by
    simp_rw [hlog]
    have hsk : Summable fun k ↦ ∑' d, F k d := hFs.prod
    rw [tsum_neg, ← Complex.re_tsum hsk, ← hFs.tsum_comm]
    simp_rw [hinner]
    rw [Complex.re_tsum hsa]
  rw [hS]
  -- termwise upper bound for `Re a_d`
  set g : ℕ → ℝ := fun d ↦ (if m ∣ d + 1 then 1 / (((d : ℝ) + 1) ^ 2 * t) else 0) +
    c * (r ^ (d + 1) / (d + 1)) with hgdef
  have hlogs := Real.hasSum_pow_div_log_of_abs_lt_one (x := r) (by rw [abs_of_pos hr0]; exact hr1)
  have hgs : HasSum g (π ^ 2 / (6 * m ^ 2 * t) + c * -Real.log (1 - r)) :=
    (hasSum_dvd_inv_sq hm ht).add (hlogs.mul_left c)
  have hle : ∀ d, (a d).re ≤ g d := by
    intro d
    have hd0 : (0 : ℝ) < (d : ℝ) + 1 := by positivity
    have hpos : 0 ≤ c * (r ^ (d + 1) / (d + 1)) := by positivity
    by_cases hmd : m ∣ d + 1
    · have hz : ζ ^ (d + 1) = 1 := by
        obtain ⟨j, hj⟩ := hmd; rw [hj, pow_mul, hζ.pow_eq_one, one_pow]
      have hreal : a d = ((r ^ (d + 1) / (d + 1) * (1 - r ^ (d + 1))⁻¹ : ℝ) : ℂ) := by
        rw [ha]
        simp only [hQdef, mul_pow, hz, one_mul]
        push_cast
        ring
      have hE : r ^ (d + 1) = Real.exp (-(((d : ℝ) + 1) * t)) := by
        rw [hr, ← Real.exp_nat_mul]; congr 1; push_cast; ring
      set E := r ^ (d + 1) with hEdef
      have hE0 : 0 < E := by positivity
      have hE1 : E < 1 := pow_lt_one₀ hr0.le hr1 (by omega)
      have key : E * (((d : ℝ) + 1) * t) ≤ 1 - E := by
        have h1 := Real.add_one_le_exp (((d : ℝ) + 1) * t)
        have h2 : E * Real.exp (((d : ℝ) + 1) * t) = 1 := by
          rw [hE, ← Real.exp_add, neg_add_cancel, Real.exp_zero]
        nlinarith
      rw [hreal, Complex.ofReal_re]
      simp only [hgdef, hmd, ↓reduceIte]
      have h3 : E / ((d : ℝ) + 1) * (1 - E)⁻¹ ≤ 1 / (((d : ℝ) + 1) ^ 2 * t) := by
        rw [← div_eq_mul_inv, div_div, div_le_div_iff₀ (by nlinarith) (by positivity)]
        nlinarith [mul_le_mul_of_nonneg_left key hd0.le]
      linarith
    · simp only [hgdef, hmd, ↓reduceIte, zero_add]
      have hD : ‖1 - Q ^ (d + 1)‖⁻¹ ≤ c := by
        rw [hQdef, mul_pow, ← Complex.ofReal_pow]; exact hcD _ hmd _ (by positivity)
      have hd1 : ‖((d : ℂ) + 1)‖ = d + 1 := by
        rw [show ((d : ℂ) + 1) = ((d + 1 : ℕ) : ℂ) by push_cast; ring, Complex.norm_natCast]
        push_cast; ring
      have hnorm : ‖a d‖ ≤ c * (r ^ (d + 1) / (d + 1)) := by
        simp only [ha, norm_mul, norm_div, norm_inv, norm_pow, hQn, hd1]
        rw [mul_comm c]
        gcongr
      linarith [le_abs_self (a d).re, Complex.abs_re_le_norm (a d)]
  have h2 := hasSum_le hle (Complex.hasSum_re hsa.hasSum) hgs
  rw [← Complex.re_tsum hsa]
  linarith

/-- **The lower bound for `(Q; Q)_∞`**, `Q = ζ e^{−t}`, `ζ` a primitive `m`-th root of unity:
`‖(Q; Q)_∞‖ ≥ exp(−π²/(6m²t) + C_m log(1 − e^{−t}))`. -/
theorem norm_qPochhammerInf_self_ge (hm : 0 < m) (hζ : IsPrimitiveRoot ζ m) {t : ℝ}
    (ht : 0 < t) :
    Real.exp (-(π ^ 2 / (6 * m ^ 2 * t)) + rootGapConst m * Real.log (1 - Real.exp (-t))) ≤
      ‖qPochhammerInf (ζ * (Real.exp (-t) : ℂ)) (ζ * (Real.exp (-t) : ℂ))‖ := by
  have hQ : ‖ζ * (Real.exp (-t) : ℂ)‖ < 1 := by
    rw [norm_mul, hζ.norm'_eq_one hm.ne', one_mul, Complex.norm_real,
      Real.norm_of_nonneg (Real.exp_pos _).le]
    exact Real.exp_lt_one_iff.mpr (by linarith)
  have h := norm_qPochhammerInf_pow_eq_exp hQ (n := 1) le_rfl
  rw [pow_one] at h
  rw [h]
  exact Real.exp_le_exp.2 (tsum_log_norm_one_sub_ge hm hζ ht)

end QSeries.Analytic
