module

public import Mathlib.Analysis.Complex.Liouville
public import Mathlib.Analysis.SpecialFunctions.Complex.Log
public import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Tactic

/-!
# `1 + e^ζ` away from the lattice `iπ(2ℤ + 1)`, and the derivatives of `e^ζ/(1 + e^ζ)`

The zeros of `1 + e^ζ` are the points `iπ(2m + 1)`, `m ∈ ℤ`. Write `dist(ζ) ≥ d` for
`|ζ − iπ(2m + 1)| ≥ d` for all `m`.

* `exists_int_of_one_add_exp_eq_zero`: `1 + e^ζ = 0 ⇒ ζ = iπ(2m + 1)`;
* `one_add_exp_mem_slitPlane_of_dist`: `dist(ζ) ≥ d` and `Re ζ < d` give `1 + e^ζ ∉ (−∞, 0]`;
* `exists_pos_le_norm_one_add_exp`: for `d > 0` and `B` there is `c > 0` with `|1 + e^ζ| ≥ c`
  whenever `dist(ζ) ≥ d` and `Re ζ ≤ B` (periodicity and compactness);
* `norm_iteratedDeriv_expRatio_le`: Cauchy's estimate for `h(ζ) = e^ζ/(1 + e^ζ)`: if
  `dist(ζ) ≥ 2R` and `|1 + e^{ζ′}| ≥ c` on `dist(ζ′) ≥ R`, `Re ζ′ ≤ Re ζ + R`, then
  `|h^{(j)}(ζ)| ≤ j!·e^{Re ζ + R}/(c·R^j)`.
-/

@[expose] public section

open Complex Set Metric Filter Topology

noncomputable section

namespace QSeries.Analytic

open scoped Real

/-- The function `h(ζ) = e^ζ/(1 + e^ζ)`. -/
def expRatio (ζ : ℂ) : ℂ := cexp ζ / (1 + cexp ζ)

/-- The zeros of `1 + e^ζ` are the points `iπ(2m + 1)`. -/
theorem exists_int_of_one_add_exp_eq_zero {ζ : ℂ} (h : 1 + cexp ζ = 0) :
    ∃ m : ℤ, ζ = π * I * (2 * m + 1) := by
  have h1 : cexp (ζ - π * I) = 1 := by
    rw [Complex.exp_sub, eq_neg_of_add_eq_zero_right h, Complex.exp_pi_mul_I]; norm_num
  obtain ⟨k, hk⟩ := Complex.exp_eq_one_iff.1 h1
  exact ⟨k, by linear_combination hk⟩

/-- Off the lattice, `1 + e^ζ ≠ 0`. -/
lemma one_add_exp_ne_zero_of_dist {ζ : ℂ} {d : ℝ} (hd : 0 < d)
    (hζ : ∀ m : ℤ, d ≤ ‖ζ - π * I * (2 * m + 1)‖) : 1 + cexp ζ ≠ 0 := fun h ↦ by
  obtain ⟨m, hm⟩ := exists_int_of_one_add_exp_eq_zero h
  have := hζ m
  rw [hm, sub_self, norm_zero] at this
  linarith

/-- **`1 + e^ζ` avoids `(−∞, 0]`** if `dist(ζ) ≥ d` and `Re ζ < d`. -/
theorem one_add_exp_mem_slitPlane_of_dist {ζ : ℂ} {d : ℝ}
    (hζ : ∀ m : ℤ, d ≤ ‖ζ - π * I * (2 * m + 1)‖) (hre : ζ.re < d) :
    1 + cexp ζ ∈ slitPlane := by
  by_contra hs
  rw [Complex.mem_slitPlane_iff, not_or, not_lt, not_not] at hs
  obtain ⟨h1, h2⟩ := hs
  set r : ℝ := -(1 + cexp ζ).re
  have hr : 0 ≤ r := by simp only [r]; linarith
  have he : cexp ζ = cexp ((Real.log (1 + r) : ℂ) + π * I) := by
    rw [Complex.exp_add, Complex.exp_pi_mul_I, ← ofReal_exp, Real.exp_log (by linarith)]
    apply Complex.ext
    · simp only [r, add_re, one_re]; simp
    · have : (cexp ζ).im = 0 := by simpa using h2
      simp [this]
  obtain ⟨k, hk⟩ := Complex.exp_eq_exp_iff_exists_int.1 he
  have hz : ζ - π * I * (2 * k + 1) = (Real.log (1 + r) : ℂ) := by linear_combination hk
  have hre2 : ζ.re = Real.log (1 + r) := by
    have := congrArg Complex.re hz; simpa using this
  have := hζ k
  rw [hz, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (Real.log_nonneg (by linarith))]
    at this
  linarith

/-- **A uniform lower bound for `|1 + e^ζ|`** off the lattice, for `Re ζ` bounded above. -/
theorem exists_pos_le_norm_one_add_exp {d B : ℝ} (hd : 0 < d) :
    ∃ c : ℝ, 0 < c ∧ ∀ ζ : ℂ, (∀ m : ℤ, d ≤ ‖ζ - π * I * (2 * m + 1)‖) → ζ.re ≤ B →
      c ≤ ‖1 + cexp ζ‖ := by
  have hpi := Real.pi_pos
  set S : Set ℂ := {ζ | -1 ≤ ζ.re ∧ ζ.re ≤ B ∧ 0 ≤ ζ.im ∧ ζ.im ≤ 2 * π ∧ d ≤ ‖ζ - π * I‖}
  have hSc : IsCompact S := by
    refine Metric.isCompact_of_isClosed_isBounded ?_ ?_
    · refine (isClosed_le continuous_const continuous_re).inter
        ((isClosed_le continuous_re continuous_const).inter
        ((isClosed_le continuous_const continuous_im).inter
        ((isClosed_le continuous_im continuous_const).inter
        (isClosed_le continuous_const
          (by fun_prop : Continuous fun ζ : ℂ ↦ ‖ζ - π * I‖)))))
    · refine (Metric.isBounded_closedBall (x := (0 : ℂ)) (r := 1 + |B| + 2 * π)).subset ?_
      intro ζ hζ
      obtain ⟨h1, h2, h3, h4, -⟩ := hζ
      rw [mem_closedBall, dist_zero_right]
      refine (Complex.norm_le_abs_re_add_abs_im ζ).trans ?_
      have : |ζ.re| ≤ 1 + |B| := by
        rw [abs_le]; constructor <;> linarith [le_abs_self B, neg_abs_le B]
      have : |ζ.im| ≤ 2 * π := by rw [abs_of_nonneg h3]; exact h4
      linarith
  -- the lower bound on `S`
  obtain ⟨c₀, hc₀, hS⟩ : ∃ c₀ : ℝ, 0 < c₀ ∧ ∀ ζ ∈ S, c₀ ≤ ‖1 + cexp ζ‖ := by
    rcases S.eq_empty_or_nonempty with he | hne
    · exact ⟨1, one_pos, fun ζ hζ ↦ by rw [he] at hζ; exact absurd hζ (notMem_empty _)⟩
    obtain ⟨z, hz, hmin⟩ := hSc.exists_isMinOn hne (by fun_prop : Continuous fun ζ : ℂ ↦
      ‖1 + cexp ζ‖).continuousOn
    refine ⟨‖1 + cexp z‖, norm_pos_iff.2 fun h0 ↦ ?_, fun ζ hζ ↦ hmin hζ⟩
    obtain ⟨m, hm⟩ := exists_int_of_one_add_exp_eq_zero h0
    obtain ⟨-, -, h3, h4, h5⟩ := hz
    have him : z.im = π * (2 * m + 1) := by rw [hm]; simp
    have hm0 : m = 0 := by
      rw [him] at h3 h4
      have a1 : (0 : ℝ) ≤ 2 * m + 1 := by
        by_contra h; push Not at h; nlinarith
      have a2 : (2 * m + 1 : ℝ) ≤ 2 := by
        by_contra h; push Not at h; nlinarith
      have b1 : (-1 : ℤ) < m := by
        by_contra h; push Not at h
        have : (m : ℝ) ≤ -1 := by exact_mod_cast h
        linarith
      have b2 : m < 1 := by
        by_contra h; push Not at h
        have : (1 : ℝ) ≤ m := by exact_mod_cast h
        linarith
      omega
    rw [hm, hm0] at h5
    simp at h5
    linarith
  have he1 : 0 < 1 - Real.exp (-1) := by
    have := Real.exp_lt_one_iff.2 (show (-1 : ℝ) < 0 by norm_num); linarith
  refine ⟨min c₀ (1 - Real.exp (-1)), lt_min hc₀ he1, fun ζ hζ hB ↦ ?_⟩
  rcases lt_or_ge ζ.re (-1) with hlt | hge
  · refine (min_le_right _ _).trans ?_
    have h1 : ‖cexp ζ‖ ≤ Real.exp (-1) := by
      rw [Complex.norm_exp]; exact Real.exp_le_exp.2 hlt.le
    have h2 : 1 - ‖cexp ζ‖ ≤ ‖1 + cexp ζ‖ := by
      have := norm_sub_norm_le (1 : ℂ) (-cexp ζ)
      rw [norm_one, norm_neg, sub_neg_eq_add] at this; exact this
    linarith
  · refine (min_le_left _ _).trans ?_
    set k : ℤ := ⌊ζ.im / (2 * π)⌋
    set ζ' : ℂ := ζ - 2 * π * I * k
    have hk1 : (k : ℝ) ≤ ζ.im / (2 * π) := Int.floor_le _
    have hk2 : ζ.im / (2 * π) < k + 1 := Int.lt_floor_add_one _
    have hpi2 : 0 < 2 * π := by positivity
    have him : ζ'.im = ζ.im - 2 * π * k := by simp [ζ']
    have hre : ζ'.re = ζ.re := by simp [ζ']
    have hmem : ζ' ∈ S := by
      refine ⟨by rw [hre]; exact hge, by rw [hre]; exact hB, ?_, ?_, ?_⟩
      · rw [him]
        have := (le_div_iff₀ hpi2).1 hk1; linarith
      · rw [him]
        have := (div_lt_iff₀ hpi2).1 hk2; linarith
      · have := hζ k
        rw [show ζ' - π * I = ζ - π * I * (2 * k + 1) by simp only [ζ']; ring]
        exact this
    have hex : cexp ζ' = cexp ζ := by
      simp only [ζ']
      rw [Complex.exp_sub, show 2 * π * I * (k : ℂ) = k * (2 * π * I) by ring,
        Complex.exp_int_mul_two_pi_mul_I, div_one]
    rw [← hex]; exact hS _ hmem

/-- **Cauchy's estimate for the derivatives of `e^ζ/(1 + e^ζ)`**: if `dist(ζ) ≥ 2R` (`R > 0`)
and `|1 + e^{ζ′}| ≥ c > 0` whenever `dist(ζ′) ≥ R` and `Re ζ′ ≤ Re ζ + R`, then
`‖h^{(j)}(ζ)‖ ≤ j!·(e^{Re ζ + R}/c)/R^j`. -/
theorem norm_iteratedDeriv_expRatio_le {R c : ℝ} (hR : 0 < R) (hc0 : 0 < c) {ζ : ℂ}
    (hζ : ∀ m : ℤ, 2 * R ≤ ‖ζ - π * I * (2 * m + 1)‖)
    (hc : ∀ ζ' : ℂ, (∀ m : ℤ, R ≤ ‖ζ' - π * I * (2 * m + 1)‖) → ζ'.re ≤ ζ.re + R →
      c ≤ ‖1 + cexp ζ'‖) (j : ℕ) :
    ‖iteratedDeriv j expRatio ζ‖ ≤ j.factorial * (Real.exp (ζ.re + R) / c) / R ^ j := by
  have hdist : ∀ z ∈ closedBall ζ R, ∀ m : ℤ, R ≤ ‖z - π * I * (2 * m + 1)‖ := by
    intro z hz m
    have h1 := hζ m
    have h2 : ‖z - ζ‖ ≤ R := by rw [← dist_eq_norm]; exact hz
    have := norm_sub_norm_le (ζ - π * I * (2 * m + 1)) (ζ - z)
    rw [show ζ - π * I * (2 * m + 1) - (ζ - z) = z - π * I * (2 * m + 1) by ring,
      norm_sub_rev ζ z] at this
    linarith
  have hre : ∀ z ∈ closedBall ζ R, z.re ≤ ζ.re + R := by
    intro z hz
    have h2 : ‖z - ζ‖ ≤ R := by rw [← dist_eq_norm]; exact hz
    have := Complex.re_le_norm (z - ζ)
    rw [sub_re] at this; linarith
  have hdiff : DifferentiableOn ℂ expRatio (closedBall ζ R) := fun z hz ↦
    ((differentiableAt_exp).div ((differentiableAt_const 1).add differentiableAt_exp)
      (one_add_exp_ne_zero_of_dist hR (hdist z hz))).differentiableWithinAt
  have hcl : DiffContOnCl ℂ expRatio (ball ζ R) := by
    refine DifferentiableOn.diffContOnCl ?_
    rw [closure_ball ζ hR.ne']; exact hdiff
  refine norm_iteratedDeriv_le_of_forall_mem_sphere_norm_le j hR hcl fun z hz ↦ ?_
  have hz' : z ∈ closedBall ζ R := sphere_subset_closedBall hz
  have hlow := hc z (hdist z hz') (hre z hz')
  rw [expRatio, norm_div, Complex.norm_exp, div_le_div_iff₀ (hc0.trans_le hlow) hc0]
  have : Real.exp z.re ≤ Real.exp (ζ.re + R) := Real.exp_le_exp.2 (hre z hz')
  have h0 : 0 ≤ Real.exp (ζ.re + R) := (Real.exp_pos _).le
  nlinarith [Real.exp_pos z.re]

end QSeries.Analytic
