module

public import QSeries.Analytic.DawsonAux
import Mathlib.Tactic

/-!
# Gaussian-weighted sums of periodic sequences with mean zero

Let `σ : ℕ → ℂ` have period `P > 0` and `Σ_{r<P} σ_r = 0`. If `E → 0` with `Re E > 0` and
`‖E‖ ≤ 2·Re E`, then

    Σ_{k≥0} σ_k·e^{−E(k+1)²}  →  −(1/P)·Σ_{r<P} r·σ_r

(`tendsto_periodic_gauss`). Proof: Abel summation twice; the partial sums of `σ` and of their
deviation from the mean are periodic and bounded, and the second differences of `e^{−Ex²}`
sum to `O(‖E‖^{1/2})` (`norm_periodic_gauss_sub_le`).
-/

@[expose] public section

open Filter Topology Finset
open scoped Real

noncomputable section

namespace QSeries.Analytic

/-- Partial sums of a sequence with period `P` and zero period sum are `P`-periodic. -/
lemma periodic_partial_sum {σ : ℕ → ℂ} {P : ℕ} (hper : ∀ k, σ (k + P) = σ k)
    (hmean : ∑ r ∈ range P, σ r = 0) (m q : ℕ) :
    ∑ j ∈ range (m + P * q), σ j = ∑ j ∈ range m, σ j := by
  induction q with
  | zero => simp
  | succ q ih =>
    rw [show m + P * (q + 1) = P + (m + P * q) by ring, sum_range_add, hmean, zero_add, ← ih]
    exact sum_congr rfl fun x _ ↦ by rw [add_comm, hper]

lemma norm_periodic_partial_sum_le {σ : ℕ → ℂ} {P : ℕ} (hP : 0 < P)
    (hper : ∀ k, σ (k + P) = σ k) (hmean : ∑ r ∈ range P, σ r = 0) (m : ℕ) :
    ‖∑ j ∈ range m, σ j‖ ≤ ∑ r ∈ range P, ‖∑ j ∈ range r, σ j‖ := by
  rw [← Nat.mod_add_div m P, periodic_partial_sum hper hmean]
  exact single_le_sum (f := fun r ↦ ‖∑ j ∈ range r, σ j‖) (fun _ _ ↦ norm_nonneg _)
    (mem_range.2 (Nat.mod_lt _ hP))

lemma sum_partial_sums_eq (σ : ℕ → ℂ) (n : ℕ) :
    ∑ k ∈ range n, ∑ j ∈ range (k + 1), σ j = ∑ j ∈ range n, ((n : ℂ) - j) * σ j := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [sum_range_succ, ih, sum_range_succ (fun j ↦ (((n + 1 : ℕ) : ℂ) - j) * σ j)]
    push_cast
    rw [show ∑ j ∈ range n, ((n : ℂ) + 1 - j) * σ j =
        ∑ j ∈ range n, ((n : ℂ) - j) * σ j + ∑ j ∈ range n, σ j by
      rw [← sum_add_distrib]; exact sum_congr rfl fun j _ ↦ by ring, sum_range_succ]
    ring

/-! ### Second differences of `e^{−Ex²}` -/

lemma hasDerivAt_gauss (E : ℂ) (y : ℝ) :
    HasDerivAt (fun x : ℝ ↦ Complex.exp (-E * (x : ℂ) ^ 2))
      (-2 * E * (y : ℂ) * Complex.exp (-E * (y : ℂ) ^ 2)) y := by
  have h1 : HasDerivAt (fun x : ℝ ↦ (x : ℂ)) 1 y := (hasDerivAt_id y).ofReal_comp
  have h2 := ((h1.pow 2).const_mul (-E)).cexp
  convert h2 using 1
  simp only [Pi.pow_apply]; push_cast; ring

lemma hasDerivAt_gauss_deriv (E : ℂ) (y : ℝ) :
    HasDerivAt (fun x : ℝ ↦ -2 * E * (x : ℂ) * Complex.exp (-E * (x : ℂ) ^ 2))
      ((-2 * E + 4 * E ^ 2 * (y : ℂ) ^ 2) * Complex.exp (-E * (y : ℂ) ^ 2)) y := by
  have h1 : HasDerivAt (fun x : ℝ ↦ (x : ℂ)) 1 y := (hasDerivAt_id y).ofReal_comp
  have h2 := (h1.const_mul (-2 * E)).mul (hasDerivAt_gauss E y)
  convert h2 using 1
  ring

lemma norm_gauss_deriv2_le {E : ℂ} (hE : 0 ≤ E.re) {x z : ℝ} (hx : 0 ≤ x) (hxz : x ≤ z)
    (hz : z ≤ x + 2) :
    ‖(-2 * E + 4 * E ^ 2 * (z : ℂ) ^ 2) * Complex.exp (-E * (z : ℂ) ^ 2)‖ ≤
      (2 * ‖E‖ + 4 * ‖E‖ ^ 2 * (x + 2) ^ 2) * Real.exp (-E.re * x ^ 2) := by
  rw [norm_mul, norm_cexp_neg_mul_sq]
  apply mul_le_mul _ _ (Real.exp_pos _).le (by positivity)
  · calc ‖-2 * E + 4 * E ^ 2 * (z : ℂ) ^ 2‖ ≤ ‖-2 * E‖ + ‖4 * E ^ 2 * (z : ℂ) ^ 2‖ :=
          norm_add_le _ _
      _ = 2 * ‖E‖ + 4 * ‖E‖ ^ 2 * z ^ 2 := by
          rw [norm_mul, norm_neg, norm_mul, norm_mul, norm_pow, norm_pow, Complex.norm_real,
            Real.norm_eq_abs, sq_abs, Complex.norm_ofNat, Complex.norm_ofNat]
      _ ≤ _ := by
          have : z ^ 2 ≤ (x + 2) ^ 2 := pow_le_pow_left₀ (hx.trans hxz) hz 2
          have := norm_nonneg E
          nlinarith [sq_nonneg ‖E‖]
  · exact Real.exp_le_exp.2 (by have : x ^ 2 ≤ z ^ 2 := pow_le_pow_left₀ hx hxz 2; nlinarith)

lemma norm_gauss_second_diff_le (E : ℂ) (hE : 0 < E.re) {x : ℝ} (hx : 0 ≤ x) :
    ‖Complex.exp (-E * ((x + 2 : ℝ) : ℂ) ^ 2) - 2 * Complex.exp (-E * ((x + 1 : ℝ) : ℂ) ^ 2) +
        Complex.exp (-E * (x : ℂ) ^ 2)‖ ≤
      (2 * ‖E‖ + 4 * ‖E‖ ^ 2 * (x + 2) ^ 2) * Real.exp (-E.re * x ^ 2) := by
  set C := (2 * ‖E‖ + 4 * ‖E‖ ^ 2 * (x + 2) ^ 2) * Real.exp (-E.re * x ^ 2)
  set g : ℝ → ℂ := fun t ↦ Complex.exp (-E * (t : ℂ) ^ 2) with hg
  set g1 : ℝ → ℂ := fun t ↦ -2 * E * (t : ℂ) * Complex.exp (-E * (t : ℂ) ^ 2) with hg1
  have hD : ∀ y ∈ Set.Icc x (x + 1), ‖g1 (y + 1) - g1 y‖ ≤ C := by
    intro y hy
    have h := norm_image_sub_le_of_norm_deriv_le_segment' (f := g1) (a := y) (b := y + 1)
      (C := C) (fun z _ ↦ (hasDerivAt_gauss_deriv E z).hasDerivWithinAt) (fun z hz ↦
        norm_gauss_deriv2_le hE.le hx (hy.1.trans hz.1) (by linarith [hz.2, hy.2]))
      (y + 1) ⟨by linarith, le_rfl⟩
    simpa using h
  have hh : ∀ t : ℝ, HasDerivAt (fun t ↦ g (t + 1) - g t) (g1 (t + 1) - g1 t) t := by
    intro t
    exact ((hasDerivAt_gauss E (t + 1)).comp_add_const t 1).sub (hasDerivAt_gauss E t)
  have h := norm_image_sub_le_of_norm_deriv_le_segment' (f := fun t ↦ g (t + 1) - g t)
    (a := x) (b := x + 1) (C := C) (fun t _ ↦ (hh t).hasDerivWithinAt)
    (fun t ht ↦ hD t ⟨ht.1, ht.2.le⟩) (x + 1) ⟨by linarith, le_rfl⟩
  have e : g (x + 1 + 1) - g (x + 1) - (g (x + 1) - g x) =
      Complex.exp (-E * ((x + 2 : ℝ) : ℂ) ^ 2) - 2 * Complex.exp (-E * ((x + 1 : ℝ) : ℂ) ^ 2) +
        Complex.exp (-E * (x : ℂ) ^ 2) := by
    simp only [hg, show x + 1 + 1 = x + 2 by ring]; ring
  rw [← e]
  simpa using h


/-! ### Gaussian sums -/

lemma sum_exp_succ_sq_le {b : ℝ} (hb : 0 < b) (K : ℕ) :
    ∑ k ∈ range K, Real.exp (-b * ((k : ℝ) + 1) ^ 2) ≤ 1 / √b := by
  have hr : 0 < √b := Real.sqrt_pos.2 hb
  refine (sum_exp_neg_mul_succ_sq_le hb K).trans ?_
  rw [Real.sqrt_div' _ hb.le, div_div, div_le_div_iff₀ (by positivity) hr]
  have : √π ≤ 2 := by
    rw [Real.sqrt_le_left (by norm_num)]; linarith [Real.pi_le_four]
  nlinarith

lemma sum_sq_mul_exp_succ_sq_le {b : ℝ} (hb : 0 < b) (K : ℕ) :
    ∑ k ∈ range K, ((k : ℝ) + 1) ^ 2 * Real.exp (-b * ((k : ℝ) + 1) ^ 2) ≤ 3 / (b * √b) := by
  calc _ ≤ ∑ k ∈ range K, 2 / b * Real.exp (-(b / 2) * ((k : ℝ) + 1) ^ 2) :=
        sum_le_sum fun k _ ↦ sq_mul_exp_neg_mul_sq_le hb _
    _ = 2 / b * ∑ k ∈ range K, Real.exp (-(b / 2) * ((k : ℝ) + 1) ^ 2) := by
        rw [mul_sum]
    _ ≤ 2 / b * (√(π / (b / 2)) / 2) := by
        gcongr; exact sum_exp_neg_mul_succ_sq_le (by positivity) K
    _ ≤ 3 / (b * √b) := by
        have e : π / (b / 2) = (2 * π) / b := by field_simp
        rw [e, Real.sqrt_div' _ hb.le]
        have : √(2 * π) ≤ 3 := by
          rw [Real.sqrt_le_left (by norm_num)]; linarith [Real.pi_le_four]
        rw [show 2 / b * (√(2 * π) / √b / 2) = √(2 * π) / (b * √b) by field_simp]
        exact div_le_div_of_nonneg_right this (by positivity)

lemma gauss_nat_second_diff_le {E : ℂ} (hE : 0 < E.re) (k : ℕ) :
    ‖(Complex.exp (-E * ((k : ℂ) + 1) ^ 2) - Complex.exp (-E * (((k + 1 : ℕ) : ℂ) + 1) ^ 2)) -
        (Complex.exp (-E * (((k + 1 : ℕ) : ℂ) + 1) ^ 2) -
          Complex.exp (-E * (((k + 1 + 1 : ℕ) : ℂ) + 1) ^ 2))‖ ≤
      (2 * ‖E‖ + 4 * ‖E‖ ^ 2 * ((k : ℝ) + 3) ^ 2) * Real.exp (-E.re * ((k : ℝ) + 1) ^ 2) := by
  have h := norm_gauss_second_diff_le E hE (x := (k : ℝ) + 1) (by positivity)
  have e : (Complex.exp (-E * ((k : ℂ) + 1) ^ 2) -
      Complex.exp (-E * (((k + 1 : ℕ) : ℂ) + 1) ^ 2)) -
        (Complex.exp (-E * (((k + 1 : ℕ) : ℂ) + 1) ^ 2) -
          Complex.exp (-E * (((k + 1 + 1 : ℕ) : ℂ) + 1) ^ 2)) =
      Complex.exp (-E * (((k : ℝ) + 1 + 2 : ℝ) : ℂ) ^ 2) -
        2 * Complex.exp (-E * (((k : ℝ) + 1 + 1 : ℝ) : ℂ) ^ 2) +
          Complex.exp (-E * (((k : ℝ) + 1 : ℝ) : ℂ) ^ 2) := by
    push_cast; ring_nf
  rw [e]
  convert h using 3
  ring

lemma gauss_q_le {e b : ℝ} (he : 0 ≤ e) (hb : 0 < b) (heb : e ≤ 2 * b) :
    2 * e / √b + 108 * e ^ 2 / (b * √b) ≤ 400 * √e := by
  set r := √e with hr_def
  set s := √b with hs_def
  have hr0 : 0 ≤ r := Real.sqrt_nonneg e
  have hs : 0 < s := Real.sqrt_pos.2 hb
  have her : e = r ^ 2 := (Real.sq_sqrt he).symm
  have hbs : b = s ^ 2 := (Real.sq_sqrt hb.le).symm
  rw [her, hbs] at heb ⊢
  have hrs : r ≤ 3 / 2 * s := by nlinarith
  have h1 : r ^ 2 ≤ 3 / 2 * s * r := by nlinarith
  have h3 : r ^ 3 ≤ (3 / 2 * s) ^ 3 := pow_le_pow_left₀ hr0 hrs 3
  rw [div_add_div _ _ hs.ne' (by positivity), div_le_iff₀ (by positivity)]
  nlinarith [mul_le_mul_of_nonneg_left h3 hr0, mul_le_mul_of_nonneg_left h1 (sq_nonneg s),
    mul_pos hs hs]

/-! ### The main estimate -/

/-- For `σ` of period `P` with zero period sum there is `B ≥ 0` such that for `Re E > 0`:
`‖Σ_k σ_k e^{−E(k+1)²} + (1/P)Σ_{r<P} rσ_r‖ ≤ B‖e^{−E} − 1‖ + B(2‖E‖/√b + 108‖E‖²/(b√b))`,
`b = Re E`. -/
theorem norm_periodic_gauss_sub_le {σ : ℕ → ℂ} {P : ℕ} (hP : 0 < P)
    (hper : ∀ k, σ (k + P) = σ k) (hmean : ∑ r ∈ range P, σ r = 0) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ E : ℂ, 0 < E.re →
      Summable (fun k : ℕ ↦ σ k * Complex.exp (-E * ((k : ℂ) + 1) ^ 2)) ∧
      ‖∑' k : ℕ, σ k * Complex.exp (-E * ((k : ℂ) + 1) ^ 2) -
          (-(1 / (P : ℂ)) * ∑ r ∈ range P, (r : ℂ) * σ r)‖ ≤
        B * ‖Complex.exp (-E) - 1‖ +
          B * (2 * ‖E‖ / √E.re + 108 * ‖E‖ ^ 2 / (E.re * √E.re)) := by
  set S : ℕ → ℂ := fun m ↦ ∑ j ∈ range m, σ j with hS_def
  set Sbar : ℂ := 1 / (P : ℂ) * ∑ k ∈ range P, S (k + 1) with hSbar_def
  have hP0 : (P : ℂ) ≠ 0 := Nat.cast_ne_zero.2 hP.ne'
  have hSbar : Sbar = -(1 / (P : ℂ)) * ∑ r ∈ range P, (r : ℂ) * σ r := by
    rw [hSbar_def, hS_def]
    simp only
    rw [sum_partial_sums_eq]
    simp only [sub_mul, sum_sub_distrib, ← mul_sum, hmean]
    ring
  set T : ℕ → ℂ := fun k ↦ S (k + 1) - Sbar with hT_def
  have hTper : ∀ k, T (k + P) = T k := by
    intro k
    simp only [hT_def, hS_def]
    rw [show k + P + 1 = (k + 1) + P * 1 by ring, periodic_partial_sum hper hmean]
  have hTmean : ∑ k ∈ range P, T k = 0 := by
    simp only [hT_def, sum_sub_distrib, sum_const, card_range, nsmul_eq_mul, hSbar_def]
    field_simp
    ring
  set U : ℕ → ℂ := fun m ↦ ∑ j ∈ range m, T j with hU_def
  set BS := ∑ r ∈ range P, ‖S r‖
  set BU := ∑ r ∈ range P, ‖U r‖
  have hSb : ∀ m, ‖S m‖ ≤ BS := norm_periodic_partial_sum_le hP hper hmean
  have hUb : ∀ m, ‖U m‖ ≤ BU := norm_periodic_partial_sum_le hP hTper hTmean
  have hBS0 : 0 ≤ BS := sum_nonneg fun _ _ ↦ norm_nonneg _
  have hBU0 : 0 ≤ BU := sum_nonneg fun _ _ ↦ norm_nonneg _
  refine ⟨‖Sbar‖ + BU, by positivity, fun E hE ↦ ?_⟩
  set b := E.re
  set g : ℕ → ℂ := fun k ↦ Complex.exp (-E * ((k : ℂ) + 1) ^ 2) with hg_def
  have hgn : ∀ k, ‖g k‖ = Real.exp (-b * ((k : ℝ) + 1) ^ 2) := by
    intro k
    simp only [hg_def]
    rw [show ((k : ℂ) + 1) = (((k : ℝ) + 1 : ℝ) : ℂ) by push_cast; ring, norm_cexp_neg_mul_sq]
  set ε := Real.exp (-b)
  have hε0 : 0 ≤ ε := (Real.exp_pos _).le
  have hε1 : ε < 1 := Real.exp_lt_one_iff.2 (by linarith)
  have hgε : ∀ k, ‖g k‖ ≤ ε ^ k := by
    intro k
    rw [hgn, ← Real.exp_nat_mul]
    apply Real.exp_le_exp.2
    have hk : (k : ℝ) ≤ ((k : ℝ) + 1) ^ 2 := by nlinarith
    nlinarith
  have hσb : ∀ k, ‖σ k‖ ≤ 2 * BS := by
    intro k
    have : σ k = S (k + 1) - S k := by simp [hS_def, sum_range_succ]
    rw [this]
    exact (norm_sub_le _ _).trans (by linarith [hSb (k + 1), hSb k])
  have hsum : Summable (fun k ↦ σ k * g k) := by
    refine Summable.of_norm_bounded ((summable_geometric_of_lt_one hε0 hε1).mul_left (2 * BS))
      fun k ↦ ?_
    rw [norm_mul]
    exact mul_le_mul (hσb k) (hgε k) (norm_nonneg _) (by positivity)
  refine ⟨hsum, ?_⟩
  -- the finite identity
  set Δ : ℕ → ℂ := fun k ↦ g k - g (k + 1) with hΔ_def
  have hid : ∀ K : ℕ, ∑ k ∈ range K, σ k * g k - Sbar =
      S K * g K + Sbar * (g 0 - 1) - Sbar * g K + U K * Δ K +
        ∑ k ∈ range K, U (k + 1) * (Δ k - Δ (k + 1)) := by
    intro K
    have h1 : ∑ k ∈ range K, σ k * g k = S K * g K + ∑ k ∈ range K, S (k + 1) * Δ k :=
      sum_mul_eq_abel σ g K
    have h2 : ∑ k ∈ range K, S (k + 1) * Δ k =
        ∑ k ∈ range K, Sbar * Δ k + ∑ k ∈ range K, T k * Δ k := by
      rw [← sum_add_distrib]; exact sum_congr rfl fun k _ ↦ by simp only [hT_def]; ring
    have h3 : ∑ k ∈ range K, Sbar * Δ k = Sbar * (g 0 - g K) := by
      rw [← mul_sum, sum_range_sub' g K]
    have h4 : ∑ k ∈ range K, T k * Δ k = U K * Δ K +
        ∑ k ∈ range K, U (k + 1) * (Δ k - Δ (k + 1)) := sum_mul_eq_abel T Δ K
    rw [h1, h2, h3, h4]
    ring
  set Q := 2 * ‖E‖ / √b + 108 * ‖E‖ ^ 2 / (b * √b)
  have hQ : ∀ K, ∑ k ∈ range K, ‖U (k + 1) * (Δ k - Δ (k + 1))‖ ≤ BU * Q := by
    intro K
    calc ∑ k ∈ range K, ‖U (k + 1) * (Δ k - Δ (k + 1))‖
        ≤ ∑ k ∈ range K, BU * ((2 * ‖E‖ + 4 * ‖E‖ ^ 2 * ((k : ℝ) + 3) ^ 2) *
            Real.exp (-b * ((k : ℝ) + 1) ^ 2)) := by
          refine sum_le_sum fun k _ ↦ ?_
          rw [norm_mul]
          exact mul_le_mul (hUb _) (gauss_nat_second_diff_le hE k) (norm_nonneg _) hBU0
      _ ≤ ∑ k ∈ range K, BU * (2 * ‖E‖ * Real.exp (-b * ((k : ℝ) + 1) ^ 2) +
            36 * ‖E‖ ^ 2 * (((k : ℝ) + 1) ^ 2 * Real.exp (-b * ((k : ℝ) + 1) ^ 2))) := by
          refine sum_le_sum fun k _ ↦ mul_le_mul_of_nonneg_left ?_ hBU0
          have hk : ((k : ℝ) + 3) ^ 2 ≤ 9 * ((k : ℝ) + 1) ^ 2 := by
            have := Nat.cast_nonneg (α := ℝ) k; nlinarith
          have he := (Real.exp_pos (-b * ((k : ℝ) + 1) ^ 2)).le
          have := sq_nonneg ‖E‖
          nlinarith [mul_le_mul_of_nonneg_left hk (mul_nonneg this he)]
      _ = BU * (2 * ‖E‖ * ∑ k ∈ range K, Real.exp (-b * ((k : ℝ) + 1) ^ 2) +
            36 * ‖E‖ ^ 2 * ∑ k ∈ range K, ((k : ℝ) + 1) ^ 2 *
              Real.exp (-b * ((k : ℝ) + 1) ^ 2)) := by
          rw [← mul_sum, sum_add_distrib, ← mul_sum, ← mul_sum]
      _ ≤ BU * (2 * ‖E‖ * (1 / √b) + 36 * ‖E‖ ^ 2 * (3 / (b * √b))) := by
          gcongr
          · exact sum_exp_succ_sq_le hE K
          · exact sum_sq_mul_exp_succ_sq_le hE K
      _ = BU * Q := by ring
  have hK : ∀ K : ℕ, ‖∑ k ∈ range K, σ k * g k - Sbar‖ ≤
      (‖Sbar‖ * ‖g 0 - 1‖ + BU * Q) + (BS + ‖Sbar‖ + 2 * BU) * ε ^ K := by
    intro K
    rw [hid K]
    have hΔK : ‖Δ K‖ ≤ 2 * ε ^ K := by
      simp only [hΔ_def]
      refine (norm_sub_le _ _).trans ?_
      have := hgε (K + 1)
      have : ε ^ (K + 1) ≤ ε ^ K := pow_le_pow_of_le_one hε0 hε1.le (Nat.le_succ K)
      linarith [hgε K]
    calc _ ≤ ‖S K * g K‖ + ‖Sbar * (g 0 - 1)‖ + ‖Sbar * g K‖ + ‖U K * Δ K‖ +
          ∑ k ∈ range K, ‖U (k + 1) * (Δ k - Δ (k + 1))‖ := by
          refine (norm_add_le _ _).trans (add_le_add ?_ (norm_sum_le _ _))
          refine (norm_add_le _ _).trans (add_le_add ?_ le_rfl)
          refine (norm_sub_le _ _).trans (add_le_add ?_ le_rfl)
          exact norm_add_le _ _
      _ ≤ BS * ε ^ K + ‖Sbar‖ * ‖g 0 - 1‖ + ‖Sbar‖ * ε ^ K + BU * (2 * ε ^ K) + BU * Q := by
          simp only [norm_mul]
          gcongr
          · exact hSb K
          · exact hgε K
          · exact hgε K
          · exact hUb K
          · simpa only [norm_mul] using hQ K
      _ = _ := by ring
  have hlim1 : Tendsto (fun K ↦ ‖∑ k ∈ range K, σ k * g k - Sbar‖) atTop
      (𝓝 ‖∑' k, σ k * g k - Sbar‖) :=
    ((hsum.hasSum.tendsto_sum_nat).sub_const Sbar).norm
  have hlim2 : Tendsto (fun K : ℕ ↦ (‖Sbar‖ * ‖g 0 - 1‖ + BU * Q) +
      (BS + ‖Sbar‖ + 2 * BU) * ε ^ K) atTop (𝓝 ((‖Sbar‖ * ‖g 0 - 1‖ + BU * Q) +
        (BS + ‖Sbar‖ + 2 * BU) * 0)) :=
    tendsto_const_nhds.add ((tendsto_pow_atTop_nhds_zero_of_lt_one hε0 hε1).const_mul _)
  have hmain := le_of_tendsto_of_tendsto' hlim1 hlim2 hK
  rw [mul_zero, add_zero] at hmain
  rw [← hSbar]
  have hg0 : g 0 = Complex.exp (-E) := by simp [hg_def]
  rw [hg0] at hmain
  have hQ0 : 0 ≤ Q := by positivity
  calc _ ≤ ‖Sbar‖ * ‖Complex.exp (-E) - 1‖ + BU * Q := hmain
    _ ≤ (‖Sbar‖ + BU) * ‖Complex.exp (-E) - 1‖ + (‖Sbar‖ + BU) * Q := by
        gcongr
        · linarith
        · linarith [norm_nonneg Sbar]

/-- **Gaussian Abel limit**: for `σ` of period `P > 0` with `Σ_{r<P} σ_r = 0`, and `E → 0`
along a filter with `Re E > 0` and `‖E‖ ≤ 2·Re E`,
`Σ_{k≥0} σ_k e^{−E(k+1)²} → −(1/P)·Σ_{r<P} r·σ_r`. -/
theorem tendsto_periodic_gauss {σ : ℕ → ℂ} {P : ℕ} (hP : 0 < P)
    (hper : ∀ k, σ (k + P) = σ k) (hmean : ∑ r ∈ range P, σ r = 0)
    {ι : Type*} {l : Filter ι} {E : ι → ℂ} (hE0 : Tendsto E l (𝓝 0))
    (hEs : ∀ᶠ i in l, 0 < (E i).re ∧ ‖E i‖ ≤ 2 * (E i).re) :
    Tendsto (fun i ↦ ∑' k : ℕ, σ k * Complex.exp (-E i * ((k : ℂ) + 1) ^ 2)) l
      (𝓝 (-(1 / (P : ℂ)) * ∑ r ∈ range P, (r : ℂ) * σ r)) := by
  obtain ⟨B, hB0, hB⟩ := norm_periodic_gauss_sub_le hP hper hmean
  rw [tendsto_iff_norm_sub_tendsto_zero]
  have hc1 : Tendsto (fun i ↦ ‖Complex.exp (-E i) - 1‖) l (𝓝 0) := by
    have : Tendsto (fun i ↦ Complex.exp (-E i) - 1) l (𝓝 (Complex.exp (-0) - 1)) :=
      ((Complex.continuous_exp.tendsto _).comp hE0.neg).sub_const 1
    simpa using this.norm
  have hc2 : Tendsto (fun i ↦ √‖E i‖) l (𝓝 0) := by
    have h0 : Tendsto (fun i ↦ ‖E i‖) l (𝓝 0) := by simpa using hE0.norm
    have := (Real.continuous_sqrt.tendsto 0).comp h0
    simpa [Function.comp_def] using this
  have hlim : Tendsto (fun i ↦ B * ‖Complex.exp (-E i) - 1‖ + B * (400 * √‖E i‖)) l
      (𝓝 (B * 0 + B * (400 * 0))) :=
    (hc1.const_mul B).add ((hc2.const_mul 400).const_mul B)
  rw [mul_zero, mul_zero, mul_zero, add_zero] at hlim
  refine squeeze_zero' (Eventually.of_forall fun _ ↦ norm_nonneg _) ?_ hlim
  filter_upwards [hEs] with i hi
  refine (hB (E i) hi.1).2.trans ?_
  gcongr
  exact gauss_q_le (norm_nonneg _) hi.1 hi.2

end QSeries.Analytic
