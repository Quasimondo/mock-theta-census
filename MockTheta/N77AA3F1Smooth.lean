module

public import MockTheta.N9P314
public import QSeries.Analytic.SegmentSmooth
import Mathlib.Tactic

/-!
# `f₁(z; ζe^{−t})` is `C^∞` on `[0, t₀]` with termwise derivatives

For odd `m`, `ζ` a primitive `m`-th root of unity and `|z| = 1`, the terms
`u_n(τ) = z^{−n}q^{n²+n}/(−q; q)_n`, `q = ζe^{−τ}`, are holomorphic near `[0, t₀]` and bounded
by `M_n = 2e^ε(4/7)^{⌊n/m⌋}/c^m` on the discs of radius `ε/(n + 1)²` about `[0, t₀]`
(`n77_aa3_seg`), so `QSeries.Analytic.SegmentData` applies: `t ↦ f₁(z; ζe^{−t})` is `C^∞` on
`[0, t₀]`, the derivatives within `[0, t₀]` are `Σ_n u_n⁽ᵏ⁾(t)`, and Taylor's formula holds at
`0`. The bound on the discs: each factor `1 + q^{j+1}` moves by at most `2(j + 1)|τ − t|` and
has modulus `≥ c` at `τ = t` (`QSeries.Analytic.exists_gap_one_add`), so the product loses at
most the factor `1/2` (Bernoulli), and `QSeries.Analytic.oddRoot_dom` bounds the term at
`τ = t`.
-/

@[expose] public section

open Complex Finset Metric Set
open scoped QTheory Real

noncomputable section

namespace MockTheta.N77

open MockTheta.N9 QSeries.Analytic

/-- The term `u_n(τ) = z^{−n}q^{n²+n}/(−q; q)_n` of `f₁(z; q)`, `q = ζe^{−τ}`. -/
def n77_aa3_U (z ζ : ℂ) (n : ℕ) (τ : ℂ) : ℂ :=
  z⁻¹ ^ n * (ζ * cexp (-τ)) ^ (n ^ 2 + n) / (-(ζ * cexp (-τ)); ζ * cexp (-τ))_n

lemma n77_aa3_f1_eq (z ζ : ℂ) (t : ℝ) :
    n9_f1z z (ζ * cexp (-(t : ℂ))) = ∑' n, n77_aa3_U z ζ n (t : ℂ) := rfl

lemma n77_aa3_poch_eq (q : ℂ) (n : ℕ) : (-q; q)_n = ∏ j ∈ range n, (1 + q ^ (j + 1)) := by
  unfold qPochhammer
  exact prod_congr rfl fun j _ ↦ by ring

/-- `(−q; q)_n` at `q = ζe^{−t}` is `oddRootProd ζ 1 1 (e^{−t}) n`. -/
lemma n77_aa3_poch_real (ζ : ℂ) (t : ℝ) (n : ℕ) :
    (-(ζ * cexp (-(t : ℂ))); ζ * cexp (-(t : ℂ)))_n = oddRootProd ζ 1 1 (Real.exp (-t)) n := by
  rw [← n9_poch11, ofReal_exp, ofReal_neg, mul_comm]

lemma n77_aa3_prod_one_sub {n : ℕ} {x : ℝ} (hx1 : x ≤ 1) (hx : n * x ≤ 1 / 2) :
    1 / 2 ≤ (1 - x) ^ n := by
  have := one_add_mul_le_pow (a := -x) (by linarith) n
  rw [← sub_eq_add_neg] at this
  nlinarith

/-- The factor `1 + q^{j+1}` moves by at most `2(j + 1)|τ − t|`. -/
lemma n77_aa3_fac_diff {ζ : ℂ} (hζ : ‖ζ‖ = 1) {t : ℝ} (ht : 0 ≤ t) {τ : ℂ} (j : ℕ)
    (hj : (j + 1) * ‖τ - t‖ ≤ 1) :
    ‖(1 + (ζ * cexp (-τ)) ^ (j + 1)) - (1 + (ζ * cexp (-(t : ℂ))) ^ (j + 1))‖ ≤
      2 * ((j + 1) * ‖τ - t‖) := by
  have e : (1 + (ζ * cexp (-τ)) ^ (j + 1)) - (1 + (ζ * cexp (-(t : ℂ))) ^ (j + 1)) =
      ζ ^ (j + 1) * cexp (-((j + 1 : ℕ) : ℂ) * t) *
        (cexp (-((j + 1 : ℕ) : ℂ) * (τ - t)) - 1) := by
    have h3 : cexp (-((j + 1 : ℕ) : ℂ) * t) * cexp (-((j + 1 : ℕ) : ℂ) * (τ - t)) =
        cexp (((j + 1 : ℕ) : ℂ) * -τ) := by
      rw [← Complex.exp_add]; congr 1; ring
    have h4 : cexp (-((j + 1 : ℕ) : ℂ) * t) = cexp (((j + 1 : ℕ) : ℂ) * -(t : ℂ)) := by
      congr 1; ring
    rw [mul_pow, mul_pow, ← Complex.exp_nat_mul, ← Complex.exp_nat_mul, mul_assoc (ζ ^ (j + 1)),
      mul_sub, h3, mul_one, h4]
    ring
  rw [e, norm_mul, norm_mul, norm_pow, hζ, one_pow, one_mul]
  have h1 : ‖cexp (-((j + 1 : ℕ) : ℂ) * t)‖ ≤ 1 := by
    rw [Complex.norm_exp]
    apply Real.exp_le_one_iff.2
    simp only [neg_mul, neg_re, mul_re, natCast_re, ofReal_re, natCast_im, ofReal_im, mul_zero,
      sub_zero]
    have : (0 : ℝ) ≤ ((j + 1 : ℕ) : ℝ) * t := by positivity
    linarith
  have hn : ‖-((j + 1 : ℕ) : ℂ) * (τ - t)‖ = (j + 1) * ‖τ - t‖ := by
    rw [norm_mul, norm_neg, Complex.norm_natCast]; push_cast; ring
  have h2 := Complex.norm_exp_sub_one_le (x := -((j + 1 : ℕ) : ℂ) * (τ - t)) (by rw [hn]; exact hj)
  rw [hn] at h2
  calc _ ≤ 1 * (2 * ((j + 1) * ‖τ - t‖)) := by
        gcongr
    _ = _ := one_mul _

/-- Lower bound for `(−q; q)_n` near `q = ζe^{−t}`: at least half of its value at `t`. -/
lemma n77_aa3_poch_ge {m : ℕ} {ζ : ℂ} (hζm : ζ ^ m = 1) (hζ : ‖ζ‖ = 1) {c : ℝ} (hc0 : 0 < c)
    (hc : ∀ w : ℂ, w ^ m = 1 → ∀ y : ℝ, 0 ≤ y → c ≤ ‖1 + (y : ℂ) * w‖) {t : ℝ} (ht : 0 ≤ t)
    (n : ℕ) {τ : ℂ} (hτ : ‖τ - t‖ ≤ c / 4 / ((n : ℝ) + 1) ^ 2) :
    ‖oddRootProd ζ 1 1 (Real.exp (-t)) n‖ / 2 ≤
      ‖(-(ζ * cexp (-τ)); ζ * cexp (-τ))_n‖ := by
  set x : ℝ := 1 / (2 * ((n : ℝ) + 1))
  have hn1 : (0 : ℝ) < (n : ℝ) + 1 := by positivity
  have hx0 : 0 ≤ x := by positivity
  have hnx : (n : ℝ) * x ≤ 1 / 2 := by
    simp only [x]; rw [mul_one_div, div_le_iff₀ (by positivity)]; nlinarith
  have hfac : ∀ j ∈ range n, ‖oddRootFac ζ 1 1 (Real.exp (-t)) j‖ * (1 - x) ≤
      ‖1 + (ζ * cexp (-τ)) ^ (j + 1)‖ := by
    intro j hj
    have hjn : (j : ℝ) + 1 ≤ n := by
      have := mem_range.1 hj; exact_mod_cast this
    have hjt : ((j : ℝ) + 1) * ‖τ - t‖ ≤ c / 4 / ((n : ℝ) + 1) := by
      calc ((j : ℝ) + 1) * ‖τ - t‖ ≤ ((n : ℝ) + 1) * (c / 4 / ((n : ℝ) + 1) ^ 2) :=
            mul_le_mul (by linarith) hτ (norm_nonneg _) (by positivity)
        _ = c / 4 / ((n : ℝ) + 1) := by field_simp
    have hc1 : c ≤ 1 := by
      have := hc 1 (one_pow m) 0 le_rfl; simpa using this
    have hj1 : ((j : ℝ) + 1) * ‖τ - t‖ ≤ 1 := by
      refine hjt.trans ?_
      rw [div_le_one hn1]; nlinarith
    have hd := n77_aa3_fac_diff hζ ht j (by exact_mod_cast hj1)
    have hF : oddRootFac ζ 1 1 (Real.exp (-t)) j = 1 + (ζ * cexp (-(t : ℂ))) ^ (j + 1) := by
      rw [oddRootFac, ofReal_exp, ofReal_neg, mul_comm, one_mul]
    have hg := gap_le_norm_oddRootFac (a := 1) (b := 1) hζm hc (Real.exp_pos (-t)).le j
    rw [hF] at hg ⊢
    have htri := norm_sub_norm_le (1 + (ζ * cexp (-(t : ℂ))) ^ (j + 1))
      (1 + (ζ * cexp (-(t : ℂ))) ^ (j + 1) - (1 + (ζ * cexp (-τ)) ^ (j + 1)))
    rw [sub_sub_cancel, norm_sub_rev] at htri
    have hxc : 2 * (((j : ℝ) + 1) * ‖τ - t‖) ≤ x * c := by
      simp only [x]
      calc 2 * (((j : ℝ) + 1) * ‖τ - t‖) ≤ 2 * (c / 4 / ((n : ℝ) + 1)) := by gcongr
        _ ≤ 1 / (2 * ((n : ℝ) + 1)) * c := by
          exact le_of_eq (by field_simp; ring)
    push_cast at hd
    nlinarith [norm_nonneg (1 + (ζ * cexp (-(t : ℂ))) ^ (j + 1))]
  have hP : ‖oddRootProd ζ 1 1 (Real.exp (-t)) n‖ * (1 - x) ^ n ≤
      ‖(-(ζ * cexp (-τ)); ζ * cexp (-τ))_n‖ := by
    rw [n77_aa3_poch_eq, oddRootProd, norm_prod, norm_prod]
    calc (∏ j ∈ range n, ‖oddRootFac ζ 1 1 (Real.exp (-t)) j‖) * (1 - x) ^ n =
        ∏ j ∈ range n, (‖oddRootFac ζ 1 1 (Real.exp (-t)) j‖ * (1 - x)) := by
          rw [prod_mul_distrib, prod_const, card_range]
      _ ≤ _ := Finset.prod_le_prod₀ (fun j _ ↦ mul_nonneg (norm_nonneg _) (by
          have : x ≤ 1 / 2 := by
            simp only [x]; rw [div_le_div_iff₀ (by positivity) (by norm_num)]; nlinarith
          linarith)) hfac
  have h12 := n77_aa3_prod_one_sub (by simp only [x]; rw [div_le_one (by positivity)]; linarith) hnx
  nlinarith [norm_nonneg (oddRootProd ζ 1 1 (Real.exp (-t)) n)]

/-- The bound on the discs: `‖u_n(τ)‖ ≤ 2e^{c/4}(4/7)^{⌊n/m⌋}/c^m` for `|τ − t| ≤ c/(4(n + 1)²)`. -/
lemma n77_aa3_U_bound {m : ℕ} (hodd : Odd m) {ζ : ℂ} (hζ : IsPrimitiveRoot ζ m) {z : ℂ}
    (hz : ‖z‖ = 1) {c : ℝ} (hc0 : 0 < c) (hc1 : c ≤ 1)
    (hc : ∀ w : ℂ, w ^ m = 1 → ∀ y : ℝ, 0 ≤ y → c ≤ ‖1 + (y : ℂ) * w‖) {t : ℝ} (ht : 0 ≤ t)
    (htρ : 1 - c / (8 * m * (1 * m + 1 + 1)) ≤ Real.exp (-t)) (n : ℕ) {τ : ℂ}
    (hτ : ‖τ - t‖ ≤ c / 4 / ((n : ℝ) + 1) ^ 2) :
    ‖n77_aa3_U z ζ n τ‖ ≤ 2 * Real.exp (c / 4) * (4 / 7) ^ (n / m) / c ^ m := by
  have hm0 := hodd.pos
  have hζn : ‖ζ‖ = 1 := hζ.norm'_eq_one hm0.ne'
  have hζm := hζ.pow_eq_one
  set ρ := Real.exp (-t)
  have hρ1 : ρ ≤ 1 := Real.exp_le_one_iff.2 (by linarith)
  set P := oddRootProd ζ 1 1 ρ n
  have hP0 : 0 < ‖P‖ := norm_pos_iff.2 (oddRootProd_ne_zero hζm hc0 hc (Real.exp_pos _).le n)
  have hdom := oddRoot_dom (a := 1) (b := 1) hζ hodd (Nat.coprime_one_left m) one_le_two hc0 hc1
    hc 0 (by simpa only [Nat.cast_one] using htρ) hρ1 (n := n) (k := n ^ 2 + n)
    (Nat.le_add_right _ _)
  simp only [add_zero] at hdom
  have hpoch := n77_aa3_poch_ge hζm hζn hc0 hc ht n hτ
  have hn1 : (0 : ℝ) < (n : ℝ) + 1 := by positivity
  -- the numerator
  have hnum : ‖z⁻¹ ^ n * (ζ * cexp (-τ)) ^ (n ^ 2 + n)‖ ≤ ρ ^ (n ^ 2 + n) * Real.exp (c / 4) := by
    rw [norm_mul, norm_pow, norm_inv, hz, inv_one, one_pow, one_mul, norm_pow, norm_mul, hζn,
      one_mul, Complex.norm_exp, ← Real.exp_nat_mul, ← Real.exp_nat_mul, ← Real.exp_add]
    apply Real.exp_le_exp.2
    have hre : (-τ).re ≤ -t + ‖τ - t‖ := by
      have := abs_re_le_norm (τ - t)
      simp only [sub_re, ofReal_re, neg_re] at this ⊢
      linarith [neg_abs_le (τ.re - t)]
    have hN : ((n ^ 2 + n : ℕ) : ℝ) * ‖τ - t‖ ≤ c / 4 := by
      calc ((n ^ 2 + n : ℕ) : ℝ) * ‖τ - t‖ ≤ ((n : ℝ) + 1) ^ 2 * (c / 4 / ((n : ℝ) + 1) ^ 2) := by
            refine mul_le_mul ?_ hτ (norm_nonneg _) (by positivity)
            push_cast; nlinarith
        _ = c / 4 := by field_simp
    have h0 : (0 : ℝ) ≤ ((n ^ 2 + n : ℕ) : ℝ) := by positivity
    nlinarith
  unfold n77_aa3_U
  rw [norm_div]
  have hpp : 0 < ‖(-(ζ * cexp (-τ)); ζ * cexp (-τ))_n‖ := by linarith
  rw [div_le_iff₀ hpp]
  have hcm : 0 < c ^ m := pow_pos hc0 m
  have key : ρ ^ (n ^ 2 + n) ≤ (4 / 7) ^ (n / m) * ‖P‖ / c ^ m := by
    rw [le_div_iff₀ hcm]; exact hdom
  calc ‖z⁻¹ ^ n * (ζ * cexp (-τ)) ^ (n ^ 2 + n)‖ ≤ ρ ^ (n ^ 2 + n) * Real.exp (c / 4) := hnum
    _ ≤ (4 / 7) ^ (n / m) * ‖P‖ / c ^ m * Real.exp (c / 4) := by gcongr
    _ = 2 * Real.exp (c / 4) * (4 / 7) ^ (n / m) / c ^ m * (‖P‖ / 2) := by ring
    _ ≤ _ := by gcongr

lemma n77_aa3_summ {m : ℕ} (hm0 : 0 < m) {A ε : ℝ} (hA : 0 ≤ A) (hε : 0 < ε) (k : ℕ) :
    Summable fun n : ℕ ↦ A * (4 / 7 : ℝ) ^ (n / m) / (ε / ((n : ℝ) + 1) ^ 2) ^ k := by
  obtain ⟨r, hr0, hr1, hr⟩ := exists_geom_bound_pow_div (x := 4 / 7) (by norm_num) (by norm_num)
    hm0
  have hg : Summable fun n : ℕ ↦ ((n : ℝ) + 1) ^ (2 * k) * r ^ n := by
    have h1 := summable_pow_mul_geometric_of_norm_lt_one (2 * k)
      (show ‖r‖ < 1 by rw [Real.norm_of_nonneg hr0.le]; exact hr1)
    have h2 := (summable_nat_add_iff 1).2 h1
    refine (h2.mul_left r⁻¹).congr fun n ↦ ?_
    push_cast
    rw [pow_succ]; field_simp
  refine Summable.of_nonneg_of_le (fun n ↦ by positivity) (fun n ↦ ?_)
    (hg.mul_left (A * (4 / 7)⁻¹ / ε ^ k))
  have e : A * (4 / 7 : ℝ) ^ (n / m) / (ε / ((n : ℝ) + 1) ^ 2) ^ k =
      A * (4 / 7) ^ (n / m) * ((n : ℝ) + 1) ^ (2 * k) / ε ^ k := by
    rw [div_pow ε (((n : ℝ) + 1) ^ 2) k, ← pow_mul]; field_simp
  rw [e]
  have h4 := hr n
  calc A * (4 / 7) ^ (n / m) * ((n : ℝ) + 1) ^ (2 * k) / ε ^ k ≤
      A * ((4 / 7)⁻¹ * r ^ n) * ((n : ℝ) + 1) ^ (2 * k) / ε ^ k := by gcongr
    _ = _ := by ring

/-- `QSeries.Analytic.SegmentData` for the terms of `f₁(z; ζe^{−τ})` on `[0, t₀]`. -/
theorem n77_aa3_seg {m : ℕ} (hodd : Odd m) {ζ : ℂ} (hζ : IsPrimitiveRoot ζ m) {z : ℂ}
    (hz : ‖z‖ = 1) : ∃ t₀ : ℝ, 0 < t₀ ∧ ∃ (W : ℕ → Set ℂ) (ρ M : ℕ → ℝ),
      SegmentData (n77_aa3_U z ζ) W ρ M 0 t₀ := by
  have hm0 := hodd.pos
  have hζn : ‖ζ‖ = 1 := hζ.norm'_eq_one hm0.ne'
  have hζm := hζ.pow_eq_one
  obtain ⟨c, hc0, hc1, hc⟩ := exists_gap_one_add hodd
  set ρ₀ := 1 - c / (8 * m * (1 * m + 1 + 1)) with hρ₀
  have hK : (0 : ℝ) < 8 * m * (1 * m + 1 + 1) := by positivity
  have hsmall : c / (8 * m * (1 * m + 1 + 1)) < 1 := by
    rw [div_lt_one hK]
    have : (1 : ℝ) ≤ m := by exact_mod_cast hm0
    nlinarith
  have hρ₀0 : 0 < ρ₀ := by rw [hρ₀]; linarith
  have hρ₀1 : ρ₀ < 1 := by rw [hρ₀]; linarith [div_pos hc0 hK]
  refine ⟨-Real.log ρ₀, by linarith [Real.log_neg hρ₀0 hρ₀1],
    fun n ↦ {τ | (-(ζ * cexp (-τ)); ζ * cexp (-τ))_n ≠ 0},
    fun n ↦ c / 4 / ((n : ℝ) + 1) ^ 2,
    fun n ↦ 2 * Real.exp (c / 4) * (4 / 7) ^ (n / m) / c ^ m, ?_⟩
  have hcont : ∀ n : ℕ, Differentiable ℂ fun τ : ℂ ↦ (-(ζ * cexp (-τ)); ζ * cexp (-τ))_n :=
    fun n ↦ by
      simp only [n77_aa3_poch_eq]
      exact fun τ ↦ DifferentiableAt.fun_finsetProd fun j _ ↦ by fun_prop
  have hρt : ∀ t ∈ Icc (0 : ℝ) (-Real.log ρ₀), ρ₀ ≤ Real.exp (-t) := fun t ht ↦ by
    calc ρ₀ = Real.exp (-(-Real.log ρ₀)) := by rw [neg_neg, Real.exp_log hρ₀0]
      _ ≤ _ := Real.exp_le_exp.2 (by linarith [ht.2])
  refine ⟨fun n ↦ isOpen_ne_fun (hcont n).continuous continuous_const, fun n ↦ ?_,
    fun n ↦ by positivity, fun n t ht y hy ↦ ?_, fun n t ht y hy ↦ ?_, fun k ↦ ?_⟩
  · unfold n77_aa3_U
    exact DifferentiableOn.div (by fun_prop) (hcont n).differentiableOn fun τ hτ ↦ hτ
  · have hpoch := n77_aa3_poch_ge hζm hζn hc0 hc ht.1 n
      (by rw [← dist_eq_norm]; exact mem_closedBall.1 hy)
    have hP0 : 0 < ‖oddRootProd ζ 1 1 (Real.exp (-t)) n‖ :=
      norm_pos_iff.2 (oddRootProd_ne_zero hζm hc0 hc (Real.exp_pos _).le n)
    show _ ≠ 0
    rw [← norm_pos_iff]; linarith
  · exact n77_aa3_U_bound hodd hζ hz hc0 hc1 hc ht.1 (hρt t ht) n
      (by rw [← dist_eq_norm]; exact mem_closedBall.1 hy)
  · have := n77_aa3_summ hm0 (A := 2 * Real.exp (c / 4) / c ^ m) (by positivity)
      (ε := c / 4) (by positivity) k
    refine this.congr fun n ↦ ?_
    ring

end MockTheta.N77
