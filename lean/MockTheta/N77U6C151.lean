module

public import MockTheta.N77U1C151
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Tactic

/-!
# v282 Corollary 151 fails for small `|z|`

The text claims that for every even root of unity `ζ` and every `z ∈ ℂ*`,
`f(z; q) − B₀(z; q)` has a finite radial limit as `q → ζ`. This is false: at `ζ = −1`,
`z = i/10` and `q = −e^{−t}` the function is unbounded as `t → 0⁺`
(`n77_u6_cor151_false`). Writing `f − B₀ = −(2q/z)F(q/z; q)`, the terms of `F(q/z; q)` with
even index are positive reals and those with odd index are purely imaginary, so
`|F| ≥ Re F ≥` the term of index `2m`, which at `t = 1/(2m)` is `≥ e^{−3/2}(25/e²)^m`.

At `ζ = −1` the limit does hold for `|z| > 1/2` (`n77_u6_cor151_k1`): the term `n` of
`F(q/z; q)` is bounded by `(2|z|)^{−n}`, since `r^j(1 − r^j) · r^{j+1}(1 + r^{j+1}) ≤ 1/4`.
The combining theorem `n77_u6_cor151` packages `n77_u1_cor151` (`|z| ≥ 1`), this extension and
the counterexample.
-/

@[expose] public section

open Complex Finset Filter Topology
open scoped QTheory Real

noncomputable section

namespace MockTheta.N77

open MockTheta.N21 MockTheta.V231

/-- The modulus `r^{n(n+1)/2}(10r)ⁿ∏_{i<n}(1 + (−r)^{i+1})` of the `n`-th term of
`F(q/z; q)` at `q = −r`, `z = i/10`. -/
def n77_u6_a (r : ℝ) (n : ℕ) : ℝ :=
  r ^ (n * (n + 1) / 2) * (10 * r) ^ n * ∏ i ∈ range n, (1 + (-r) ^ (i + 1))

lemma n77_u6_fac_nonneg {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r ≤ 1) (j : ℕ) : 0 ≤ 1 + (-r) ^ j := by
  have h1 := neg_abs_le ((-r) ^ j)
  rw [abs_pow, abs_neg, abs_of_nonneg hr0] at h1
  have h2 : r ^ j ≤ 1 := pow_le_one₀ hr0 hr1
  linarith

lemma n77_u6_a_nonneg {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r ≤ 1) (n : ℕ) : 0 ≤ n77_u6_a r n := by
  rw [n77_u6_a]
  exact mul_nonneg (by positivity)
    (prod_nonneg fun i _ ↦ n77_u6_fac_nonneg hr0 hr1 (i + 1))

lemma n77_u6_I_pow_re (n : ℕ) : 0 ≤ (I ^ (n * (n + 2))).re := by
  obtain ⟨l, rfl | rfl⟩ := Nat.even_or_odd' n
  · rw [show 2 * l * (2 * l + 2) = 4 * (l * (l + 1)) by ring, pow_mul, I_pow_four, one_pow]
    norm_num
  · rw [show (2 * l + 1) * (2 * l + 1 + 2) = 4 * (l * l + 2 * l) + 3 by ring, pow_add, pow_mul,
      I_pow_four, one_pow, one_mul, pow_succ, I_sq]
    simp

lemma n77_u6_I_pow_re_even (l : ℕ) : (I ^ (2 * l * (2 * l + 2))).re = 1 := by
  rw [show 2 * l * (2 * l + 2) = 4 * (l * (l + 1)) by ring, pow_mul, I_pow_four, one_pow]
  simp

/-- The `n`-th term of `F(q/z; q)` at `q = −r`, `z = i/10` is `a_n · i^{n(n+2)}`. -/
lemma n77_u6_term (r : ℝ) (n : ℕ) :
    (-(r : ℂ)) ^ (n * (n + 1) / 2) * (-(r : ℂ) / (I / 10)) ^ n * (-(-(r : ℂ)); -(r : ℂ))_n =
      (n77_u6_a r n : ℂ) * I ^ (n * (n + 2)) := by
  have hw : -(r : ℂ) / (I / 10) = 10 * r * I := by
    rw [div_eq_iff (div_ne_zero I_ne_zero (by norm_num))]
    ring_nf
    rw [I_sq]
    ring
  have hp : (-(-(r : ℂ)); -(r : ℂ))_n = ((∏ i ∈ range n, (1 + (-r) ^ (i + 1)) : ℝ) : ℂ) := by
    rw [n77_u1_negpoch]
    push_cast
    rfl
  have hq : (-(r : ℂ)) ^ (n * (n + 1) / 2) = (r : ℂ) ^ (n * (n + 1) / 2) * I ^ (n * (n + 1)) := by
    rw [neg_eq_neg_one_mul, mul_pow, mul_comm, ← I_sq, ← pow_mul,
      Nat.mul_div_cancel' (even_iff_two_dvd.1 (Nat.even_mul_succ_self n))]
  rw [hq, hw, hp, n77_u6_a]
  push_cast
  rw [show n * (n + 2) = n * (n + 1) + n by ring, pow_add]
  ring

/-- `Re F(q/z; q) ≥ a_N` for even `N`, at `q = −r`, `z = i/10`. -/
lemma n77_u6_reF {r : ℝ} (hr0 : 0 < r) (hr1 : r < 1) (l : ℕ) :
    n77_u6_a r (2 * l) ≤ (n21_F (-(r : ℂ)) (-(r : ℂ) / (I / 10))).re := by
  have hq : ‖-(r : ℂ)‖ < 1 := by
    rw [norm_neg, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hr0]; exact hr1
  have hs := Complex.hasSum_re (n77_u1_summable_F' hq (-(r : ℂ) / (I / 10))).hasSum
  rw [n21_F]
  have key := le_hasSum hs (2 * l) fun j _ ↦ by
    rw [n77_u6_term, re_ofReal_mul]
    exact mul_nonneg (n77_u6_a_nonneg hr0.le hr1.le j) (n77_u6_I_pow_re j)
  rw [n77_u6_term, re_ofReal_mul, n77_u6_I_pow_re_even, mul_one] at key
  exact key

lemma n77_u6_prod_pair (g : ℕ → ℝ) (m : ℕ) :
    ∏ i ∈ range (2 * m), g i = ∏ l ∈ range m, (g (2 * l) * g (2 * l + 1)) := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [show 2 * (m + 1) = 2 * m + 1 + 1 by ring, prod_range_succ, prod_range_succ,
      prod_range_succ, ih]
    ring

/-- `1 − e^{−(2l+1)/(2m)} ≥ (l + 1)/(4m)` for `l < m`. -/
lemma n77_u6_fac_ge {m l : ℕ} (hl : l < m) :
    ((l : ℝ) + 1) / (4 * m) ≤ 1 - Real.exp (-(1 / (2 * m))) ^ (2 * l + 1) := by
  have hm : (0 : ℝ) < m := by exact_mod_cast (show 0 < m by omega)
  have hlm : (l : ℝ) + 1 ≤ m := by exact_mod_cast hl
  set y : ℝ := (2 * l + 1) / (2 * m)
  have hy0 : 0 ≤ y := by positivity
  have hy1 : y ≤ 1 := by rw [div_le_one (by positivity)]; linarith
  have he : Real.exp (-(1 / (2 * m))) ^ (2 * l + 1) = Real.exp (-y) := by
    rw [← Real.exp_nat_mul]
    congr 1
    simp only [y]
    push_cast
    field_simp
  rw [he]
  have h1 : 1 + y ≤ Real.exp y := by linarith [Real.add_one_le_exp y]
  have h2 : Real.exp (-y) * Real.exp y = 1 := by rw [← Real.exp_add, neg_add_cancel, Real.exp_zero]
  have h3 : Real.exp (-y) * (1 + y) ≤ 1 := by
    nlinarith [Real.exp_pos (-y)]
  have h4 : y / 2 ≤ 1 - Real.exp (-y) := by
    have : Real.exp (-y) ≤ 1 - y / 2 := by
      by_contra hc
      push Not at hc
      nlinarith
    linarith
  refine le_trans ?_ h4
  have hy2 : y / 2 = (2 * l + 1) / (4 * m) := by simp only [y]; field_simp; ring
  rw [hy2]
  gcongr
  linarith

/-- **Lower bound for the term of index `2m`** at `r = e^{−1/(2m)}`:
`a_{2m} ≥ e^{−3/2}(25/e²)^m`. -/
lemma n77_u6_a_ge {m : ℕ} (hm : 1 ≤ m) :
    Real.exp (-3 / 2) * (25 / Real.exp 2) ^ m ≤ n77_u6_a (Real.exp (-(1 / (2 * m)))) (2 * m) := by
  have hm0 : (0 : ℝ) < m := by exact_mod_cast (show 0 < m by omega)
  set r := Real.exp (-(1 / (2 * m)))
  have hr0 : 0 < r := Real.exp_pos _
  have hr1 : r ≤ 1 := by
    rw [Real.exp_le_one_iff]; have : 0 < 1 / (2 * (m : ℝ)) := by positivity
    linarith
  -- the power part
  have hpow : r ^ (2 * m * (2 * m + 1) / 2) * (10 * r) ^ (2 * m) =
      100 ^ m * (Real.exp (-3 / 2) / Real.exp m) := by
    rw [show 2 * m * (2 * m + 1) / 2 = m * (2 * m + 1) by
      rw [mul_assoc, Nat.mul_div_cancel_left _ two_pos], mul_pow, mul_comm (10 ^ (2 * m) : ℝ),
      ← mul_assoc, ← pow_add, pow_mul, show (10 : ℝ) ^ 2 = 100 by norm_num, mul_comm]
    congr 1
    rw [← Real.exp_nat_mul, ← Real.exp_sub]
    congr 1
    push_cast
    field_simp
    ring
  -- the product part
  have hprod : (m.factorial : ℝ) / (4 * m) ^ m ≤ ∏ i ∈ range (2 * m), (1 + (-r) ^ (i + 1)) := by
    rw [n77_u6_prod_pair]
    have hfac : (m.factorial : ℝ) / (4 * m) ^ m = ∏ l ∈ range m, (((l : ℝ) + 1) / (4 * m)) := by
      rw [prod_div_distrib, prod_const, card_range, ← prod_range_add_one_eq_factorial]
      push_cast
      rfl
    rw [hfac]
    refine Finset.prod_le_prod₀ (fun l _ ↦ by positivity) fun l hl ↦ ?_
    have hl' := mem_range.1 hl
    have e1 : (-r) ^ (2 * l + 1) = -r ^ (2 * l + 1) := Odd.neg_pow ⟨l, rfl⟩ r
    have e2 : (-r) ^ (2 * l + 1 + 1) = r ^ (2 * l + 1 + 1) :=
      Even.neg_pow ⟨l + 1, by ring⟩ r
    rw [e1, e2]
    have hA := n77_u6_fac_ge hl'
    have hB : 0 ≤ ((l : ℝ) + 1) / (4 * m) := by positivity
    have hC : 1 ≤ 1 + r ^ (2 * l + 1 + 1) := by linarith [pow_nonneg hr0.le (2 * l + 1 + 1)]
    calc ((l : ℝ) + 1) / (4 * m) ≤ (1 - r ^ (2 * l + 1)) * 1 := by rw [mul_one]; exact hA
      _ ≤ (1 + -r ^ (2 * l + 1)) * (1 + r ^ (2 * l + 1 + 1)) := by
        rw [← sub_eq_add_neg]; exact mul_le_mul_of_nonneg_left hC (hB.trans hA)
  -- Stirling-type bound `m! ≥ mᵐ/eᵐ`
  have hst : (m : ℝ) ^ m / Real.exp m ≤ m.factorial := by
    have := Real.pow_div_factorial_le_exp (m : ℝ) hm0.le m
    have hf : (0 : ℝ) < m.factorial := by exact_mod_cast m.factorial_pos
    rw [div_le_iff₀ hf] at this
    rw [div_le_iff₀ (Real.exp_pos _)]
    linarith
  have he2 : Real.exp 2 ^ m = Real.exp m * Real.exp m := by
    rw [← Real.exp_nat_mul, ← Real.exp_add]; congr 1; ring
  rw [n77_u6_a, hpow]
  have hP0 : 0 ≤ (m.factorial : ℝ) / (4 * m) ^ m := by positivity
  calc Real.exp (-3 / 2) * (25 / Real.exp 2) ^ m
      = 100 ^ m * (Real.exp (-3 / 2) / Real.exp m) * ((m : ℝ) ^ m / Real.exp m / (4 * m) ^ m) := by
        rw [div_pow, he2, mul_pow, show (100 : ℝ) ^ m = 25 ^ m * 4 ^ m by
          rw [← mul_pow]; norm_num]
        field_simp
    _ ≤ 100 ^ m * (Real.exp (-3 / 2) / Real.exp m) * ((m.factorial : ℝ) / (4 * m) ^ m) := by
        gcongr
    _ ≤ _ := by gcongr

lemma n77_u6_zeta : zeta 1 2 = -1 := by
  rw [zeta, ← exp_pi_mul_I]
  congr 1
  push_cast
  ring

/-- **Explicit growth.** At `ζ = −1`, `z = i/10`, `q = −e^{−t}` with `t = 1/(2m)`, `m ≥ 1`:
`|f(z; q) − B₀(z; q)| ≥ e^{−2}(25/e²)^m`. -/
theorem n77_u6_bound {m : ℕ} (hm : 1 ≤ m) :
    Real.exp (-2) * (25 / Real.exp 2) ^ m ≤
      ‖n77_u1_f (I / 10) (zeta 1 2 * cexp (-((1 / (2 * m) : ℝ) : ℂ))) -
        n77_u1_B0 (I / 10) (zeta 1 2 * cexp (-((1 / (2 * m) : ℝ) : ℂ)))‖ := by
  have hm0 : (0 : ℝ) < m := by exact_mod_cast (show 0 < m by omega)
  set r := Real.exp (-(1 / (2 * m)))
  have hr0 : 0 < r := Real.exp_pos _
  have hr1 : r < 1 := by
    rw [Real.exp_lt_one_iff]; have : 0 < 1 / (2 * (m : ℝ)) := by positivity
    linarith
  have hq : zeta 1 2 * cexp (-((1 / (2 * m) : ℝ) : ℂ)) = -(r : ℂ) := by
    rw [n77_u6_zeta, ← ofReal_neg, ← ofReal_exp]; ring
  rw [hq]
  have hq0 : -(r : ℂ) ≠ 0 := by
    rw [neg_ne_zero, ofReal_ne_zero]; exact hr0.ne'
  have hq1 : ‖-(r : ℂ)‖ < 1 := by
    rw [norm_neg, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hr0]; exact hr1
  have hz0 : I / 10 ≠ 0 := div_ne_zero I_ne_zero (by norm_num)
  have hP := (n77_u1_lemmaP392_1 hq0 hq1 hz0).2.2.1
  have hdiff : n77_u1_f (I / 10) (-(r : ℂ)) - n77_u1_B0 (I / 10) (-(r : ℂ)) =
      -(2 * -(r : ℂ) / (I / 10)) * n21_F (-(r : ℂ)) (-(r : ℂ) / (I / 10)) := by
    rw [hP]; ring
  rw [hdiff, norm_mul]
  have hn : ‖-(2 * -(r : ℂ) / (I / 10))‖ = 20 * r := by
    rw [norm_neg, norm_div, norm_mul, norm_neg, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos hr0, norm_div, norm_I]
    norm_num
    ring
  rw [hn]
  have hF := (n77_u6_reF hr0 hr1 m).trans (re_le_norm _)
  have hA := n77_u6_a_ge hm
  have hr2 : Real.exp (-1 / 2) ≤ r := by
    rw [Real.exp_le_exp, neg_div, neg_le_neg_iff]
    rw [div_le_div_iff₀ (by linarith) (by norm_num)]
    have : (1 : ℝ) ≤ m := by exact_mod_cast hm
    linarith
  have hX : 0 ≤ (25 / Real.exp 2) ^ m := by positivity
  have he : Real.exp (-2) = Real.exp (-1 / 2) * Real.exp (-3 / 2) := by
    rw [← Real.exp_add]; norm_num
  calc Real.exp (-2) * (25 / Real.exp 2) ^ m
      ≤ 20 * r * (Real.exp (-3 / 2) * (25 / Real.exp 2) ^ m) := by
        rw [he, mul_assoc]
        have h0 : 0 ≤ Real.exp (-3 / 2) * (25 / Real.exp 2) ^ m := by positivity
        have : Real.exp (-1 / 2) ≤ 20 * r := by linarith
        exact mul_le_mul_of_nonneg_right this h0
    _ ≤ 20 * r * ‖n21_F (-(r : ℂ)) (-(r : ℂ) / (I / 10))‖ :=
        mul_le_mul_of_nonneg_left (hA.trans hF) (by positivity)

lemma n77_u6_one_lt : 1 < 25 / Real.exp 2 := by
  rw [one_lt_div (Real.exp_pos _), show (2 : ℝ) = 1 + 1 by norm_num, Real.exp_add]
  have := Real.exp_one_lt_d9
  have h0 := Real.exp_pos 1
  nlinarith

/-- **v282 Corollary 151 is false for small `|z|`.** At `ζ = −1` (`k = 1`) and `z = i/10`,
`f(z; ζe^{−t}) − B₀(z; ζe^{−t})` has no limit as `t → 0⁺` (it is unbounded, see
`n77_u6_bound`). -/
theorem n77_u6_cor151_false :
    ¬ ∃ L : ℂ, Tendsto (fun t : ℝ ↦ n77_u1_f (I / 10) (zeta 1 2 * cexp (-t)) -
        n77_u1_B0 (I / 10) (zeta 1 2 * cexp (-t))) (𝓝[>] 0) (𝓝 L) := by
  rintro ⟨L, hL⟩
  set s : ℕ → ℝ := fun m ↦ 1 / (2 * ((m + 1 : ℕ) : ℝ))
  have hs : Tendsto s atTop (𝓝[>] 0) := by
    refine tendsto_nhdsWithin_iff.2 ⟨?_, Eventually.of_forall fun m ↦ ?_⟩
    · have h := (tendsto_one_div_add_atTop_nhds_zero_nat).const_mul (1 / 2 : ℝ)
      rw [mul_zero] at h
      refine h.congr fun m ↦ ?_
      simp only [s]
      push_cast
      field_simp
    · simp only [s, Set.mem_Ioi]; positivity
  have hc := (hL.comp hs).norm
  have hlow : Tendsto (fun m : ℕ ↦ Real.exp (-2) * (25 / Real.exp 2) ^ (m + 1)) atTop atTop :=
    ((tendsto_pow_atTop_atTop_of_one_lt n77_u6_one_lt).comp
      (tendsto_add_atTop_nat 1)).const_mul_atTop (Real.exp_pos _)
  refine not_tendsto_atTop_of_tendsto_nhds hc (tendsto_atTop_mono (fun m ↦ ?_) hlow)
  exact n77_u6_bound (m := m + 1) (by omega)

/-! ### `ζ = −1`: the limit for `|z| > 1/2` -/

lemma n77_u6_tri_prod (r : ℝ) (x : ℕ → ℝ) (n : ℕ) :
    r ^ (n * (n + 1) / 2) * ∏ i ∈ range n, x i = ∏ i ∈ range n, (r ^ (i + 1) * x i) := by
  induction n with
  | zero => simp
  | succ n ih =>
    have e : (n + 1) * (n + 1 + 1) / 2 = n * (n + 1) / 2 + (n + 1) := by
      rw [show (n + 1) * (n + 1 + 1) = n * (n + 1) + (n + 1) * 2 by ring,
        Nat.add_mul_div_right _ _ two_pos]
    rw [e, prod_range_succ, prod_range_succ, pow_add, ← ih]
    ring

/-- `r^{2l+1}(1 − r^{2l+1}) · r^{2l+2}(1 + r^{2l+2}) ≤ 1/4`. -/
lemma n77_u6_pair_le {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r ≤ 1) (l : ℕ) :
    r ^ (2 * l + 1) * (1 + (-r) ^ (2 * l + 1)) *
      (r ^ (2 * l + 1 + 1) * (1 + (-r) ^ (2 * l + 1 + 1))) ≤ 1 / 4 := by
  rw [Odd.neg_pow ⟨l, rfl⟩, Even.neg_pow ⟨l + 1, by ring⟩, pow_succ r (2 * l + 1)]
  set s := r ^ (2 * l + 1)
  have hs0 : 0 ≤ s := pow_nonneg hr0 _
  have hs1 : s ≤ 1 := pow_le_one₀ hr0 hr1
  have hrs : s * r ≤ s := mul_le_of_le_one_right hs0 hr1
  have hrs0 : 0 ≤ s * r := mul_nonneg hs0 hr0
  have h1 : s * r * (1 + s * r) ≤ s * (1 + s) := by nlinarith
  have h2 : 0 ≤ s * (1 + -s) := by nlinarith
  calc s * (1 + -s) * (s * r * (1 + s * r)) ≤ s * (1 + -s) * (s * (1 + s)) :=
        mul_le_mul_of_nonneg_left h1 h2
    _ ≤ 1 / 4 := by nlinarith [sq_nonneg (2 * s ^ 2 - 1)]

/-- `∏_{i<n} r^{i+1}(1 + (−r)^{i+1}) ≤ 2^{−n}` for `0 ≤ r ≤ 1`. -/
lemma n77_u6_W_le {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r ≤ 1) (n : ℕ) :
    ∏ i ∈ range n, (r ^ (i + 1) * (1 + (-r) ^ (i + 1))) ≤ (1 / 2) ^ n := by
  have hg0 : ∀ i, 0 ≤ r ^ (i + 1) * (1 + (-r) ^ (i + 1)) := fun i ↦
    mul_nonneg (pow_nonneg hr0 _) (n77_u6_fac_nonneg hr0 hr1 _)
  have hev : ∀ p : ℕ, ∏ i ∈ range (2 * p), (r ^ (i + 1) * (1 + (-r) ^ (i + 1))) ≤ (1 / 4) ^ p := by
    intro p
    rw [n77_u6_prod_pair]
    calc _ ≤ ∏ _l ∈ range p, (1 / 4 : ℝ) :=
          Finset.prod_le_prod₀ (fun l _ ↦ mul_nonneg (hg0 _) (hg0 _))
            fun l _ ↦ n77_u6_pair_le hr0 hr1 l
      _ = _ := by rw [prod_const, card_range]
  obtain ⟨p, rfl | rfl⟩ := Nat.even_or_odd' n
  · rw [pow_mul]; norm_num; simpa using hev p
  · rw [prod_range_succ]
    have hlast : r ^ (2 * p + 1) * (1 + (-r) ^ (2 * p + 1)) ≤ 1 / 4 := by
      rw [Odd.neg_pow ⟨p, rfl⟩]
      have hs0 : 0 ≤ r ^ (2 * p + 1) := pow_nonneg hr0 _
      nlinarith [sq_nonneg (2 * r ^ (2 * p + 1) - 1)]
    calc _ ≤ (1 / 4) ^ p * (1 / 4) :=
          mul_le_mul (hev p) hlast (hg0 _) (by positivity)
      _ ≤ (1 / 2) ^ (2 * p + 1) := by
          rw [pow_succ, pow_mul]; norm_num

/-- **Radial limit of `F(cq; q)` at `ζ = −1` for `|c| < 2`:** `F(cq; q) → 1`. -/
theorem n77_u6_radial {h : ℕ} (hh : h.Coprime 2) {c : ℂ} (hc : ‖c‖ < 2) :
    Tendsto (fun t : ℝ ↦ Fz (c * (zeta h 2 * cexp (-t))) (zeta h 2 * cexp (-t))) (𝓝[>] 0)
      (𝓝 (∑ n ∈ range 1,
        (c * zeta h 2) ^ n * zeta h 2 ^ (n * (n + 1) / 2) * pochN (zeta h 2) n)) := by
  have hm0 : 0 < 2 := two_pos
  have hζ1 : zeta h 2 = -1 := by simpa using zeta_half hm0 even_two hh
  set ζ := zeta h 2
  set bound : ℕ → ℝ := fun n ↦ (‖c‖ / 2) ^ n
  have hsum : Summable bound :=
    summable_geometric_of_lt_one (by positivity) (by rw [div_lt_one two_pos]; exact hc)
  have hlim : ∀ n : ℕ, (c * ζ) ^ n * ζ ^ (n * (n + 1) / 2) * pochN ζ n =
      if n < 1 then (c * ζ) ^ n * ζ ^ (n * (n + 1) / 2) * pochN ζ n else 0 := fun n ↦ by
    split_ifs with hn
    · rfl
    · rw [n77_u1_pochN_zero hm0 even_two hh (by omega), mul_zero]
  have hg : ∑' n : ℕ, (c * ζ) ^ n * ζ ^ (n * (n + 1) / 2) * pochN ζ n =
      ∑ n ∈ range 1, (c * ζ) ^ n * ζ ^ (n * (n + 1) / 2) * pochN ζ n := by
    rw [tsum_eq_sum (s := range 1) fun n hn ↦ ?_]
    have : ¬ n < 1 := by simpa using hn
    rw [hlim n]; simp [this]
  rw [← hg]
  refine tendsto_tsum_of_dominated_convergence hsum (fun n ↦ ?_) ?_
  · have hcont : Continuous fun t : ℝ ↦
        (c * (ζ * cexp (-t))) ^ n * (ζ * cexp (-t)) ^ (n * (n + 1) / 2) *
          pochN (ζ * cexp (-t)) n := by
      simp only [pochN]
      fun_prop
    have := (hcont.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Set.Ioi 0))
    simpa using this
  · filter_upwards [self_mem_nhdsWithin] with t (ht : 0 < t) n
    set r := Real.exp (-t)
    have hr0 : 0 < r := Real.exp_pos _
    have hr1 : r ≤ 1 := by rw [Real.exp_le_one_iff]; linarith
    have hq : ζ * cexp (-t) = ((-r : ℝ) : ℂ) := by
      rw [hζ1, ofReal_neg, ofReal_exp]; push_cast; ring
    rw [hq]
    have hp : pochN ((-r : ℝ) : ℂ) n = ((∏ i ∈ range n, (1 + (-r) ^ (i + 1)) : ℝ) : ℂ) := by
      rw [pochN]; push_cast; rfl
    have hP0 : 0 ≤ ∏ i ∈ range n, (1 + (-r) ^ (i + 1)) :=
      prod_nonneg fun i _ ↦ n77_u6_fac_nonneg hr0.le hr1 (i + 1)
    rw [hp, mul_pow, norm_mul, norm_mul, norm_mul, norm_pow, norm_pow, norm_pow, Complex.norm_real,
      Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs, abs_neg, abs_of_pos hr0,
      abs_of_nonneg hP0]
    have hW := n77_u6_W_le hr0.le hr1 n
    rw [← n77_u6_tri_prod] at hW
    have hrn : r ^ n ≤ 1 := pow_le_one₀ hr0.le hr1
    have hW0 : 0 ≤ r ^ (n * (n + 1) / 2) * ∏ i ∈ range n, (1 + (-r) ^ (i + 1)) := by positivity
    calc ‖c‖ ^ n * r ^ n * r ^ (n * (n + 1) / 2) * ∏ i ∈ range n, (1 + (-r) ^ (i + 1))
        = ‖c‖ ^ n * (r ^ n * (r ^ (n * (n + 1) / 2) * ∏ i ∈ range n, (1 + (-r) ^ (i + 1)))) := by
          ring
      _ ≤ ‖c‖ ^ n * (1 * (1 / 2) ^ n) := by gcongr
      _ = bound n := by simp only [bound]; rw [one_mul, ← mul_pow]; ring

/-- **v282 Corollary 151 at `ζ = −1` for `|z| > 1/2`.** For odd `h` (so `ζ = e^{πih} = −1`)
and `|z| > 1/2`, `f(z; q) − B₀(z; q) → −(2ζ/z)` as `q = ζe^{−t}`, `t → 0⁺` (the case `k = 1`
of the text's formula). -/
theorem n77_u6_cor151_k1 {h : ℕ} (hh : h.Coprime (2 * 1)) {z : ℂ} (hz : 1 / 2 < ‖z‖) :
    Tendsto (fun t : ℝ ↦ n77_u1_f z (zeta h (2 * 1) * cexp (-t)) -
        n77_u1_B0 z (zeta h (2 * 1) * cexp (-t))) (𝓝[>] 0)
      (𝓝 (-(2 * zeta h (2 * 1) / z) * ∑ n ∈ range 1, (zeta h (2 * 1) / z) ^ n *
        zeta h (2 * 1) ^ (n * (n + 1) / 2) * (-zeta h (2 * 1); zeta h (2 * 1))_n)) := by
  have hm0 : 0 < 2 * 1 := by omega
  have hz0 : z ≠ 0 := by intro h0; rw [h0, norm_zero] at hz; linarith
  have hc : ‖z⁻¹‖ < 2 := by
    rw [norm_inv]
    have hzp : 0 < ‖z‖ := by linarith
    rw [inv_lt_comm₀ hzp two_pos]; linarith
  have hn1 := n77_u1_zq hm0 hh
  rw [show 2 * 1 = 2 by rfl] at hh hn1 ⊢
  set ζ := zeta h 2
  have hR := n77_u6_radial hh hc
  have hq : Tendsto (fun t : ℝ ↦ ζ * cexp (-t)) (𝓝[>] 0) (𝓝 ζ) := by
    have : Continuous fun t : ℝ ↦ ζ * cexp (-t) := by fun_prop
    simpa using (this.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Set.Ioi 0))
  have hT := ((hq.const_mul (-2)).div_const z).mul hR
  have hval : -2 * ζ / z * ∑ n ∈ range 1, (z⁻¹ * ζ) ^ n * ζ ^ (n * (n + 1) / 2) * pochN ζ n =
      -(2 * ζ / z) * ∑ n ∈ range 1, (ζ / z) ^ n * ζ ^ (n * (n + 1) / 2) * (-ζ; ζ)_n := by
    rw [show -2 * ζ / z = -(2 * ζ / z) by ring]
    simp [n77_u1_negpoch, pochN]
  rw [hval] at hT
  refine hT.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with t (ht : 0 < t)
  set q := ζ * cexp (-t)
  have hnq : ‖q‖ = Real.exp (-t) := by
    rw [norm_mul, hn1, one_mul, norm_exp]; simp
  have hq1 : ‖q‖ < 1 := by
    rw [hnq, ← Real.exp_zero]; exact Real.exp_lt_exp.2 (by linarith)
  have hq0 : q ≠ 0 := by
    intro h0; rw [h0, norm_zero] at hnq; exact (Real.exp_pos _).ne' hnq.symm
  have := (n77_u1_lemmaP392_1 hq0 hq1 hz0).2.2.1
  rw [this, n77_u1_F_eq_Fz, show q / z = z⁻¹ * q by ring]
  ring

/-- **v282 Corollary 151, proved range and counterexample.** Let `k ≥ 1`, `gcd(h, 2k) = 1`,
`ζ = e^{2πih/(2k)}`. If `|z| ≥ 1`, or `k = 1` (`ζ = −1`) and `|z| > 1/2`, then
`f(z; q) − B₀(z; q) → −(2ζ/z)Σ_{n<k}(ζ/z)ⁿζ^{n(n+1)/2}(−ζ; ζ)_n` as `q = ζe^{−t}`, `t → 0⁺`;
but at `ζ = −1`, `z = i/10` it has no radial limit (it is unbounded).

Scope: the text claims the limit for all `z ∈ ℂ*`, which is false (last part); proved only
for `|z| ≥ 1` (all `k`) and for `|z| > 1/2` (`k = 1`). Numerically the limit at `ζ = −1` exists
for all `|z| > 0.4303` and fails on `iℝ` below that (the true region is not a disc).
[formalises: v282 Corollary 151 (for |z| ≥ 1 or ζ = −1, |z| > 1/2; false for z = i/10)] -/
theorem n77_u6_cor151 :
    (∀ (k : ℕ), 1 ≤ k → ∀ {h : ℕ}, h.Coprime (2 * k) → ∀ {z : ℂ},
      (1 ≤ ‖z‖ ∨ (k = 1 ∧ 1 / 2 < ‖z‖)) →
      Tendsto (fun t : ℝ ↦ n77_u1_f z (zeta h (2 * k) * cexp (-t)) -
          n77_u1_B0 z (zeta h (2 * k) * cexp (-t))) (𝓝[>] 0)
        (𝓝 (-(2 * zeta h (2 * k) / z) * ∑ n ∈ range k, (zeta h (2 * k) / z) ^ n *
          zeta h (2 * k) ^ (n * (n + 1) / 2) * (-zeta h (2 * k); zeta h (2 * k))_n))) ∧
    ¬ ∃ L : ℂ, Tendsto (fun t : ℝ ↦ n77_u1_f (I / 10) (zeta 1 2 * cexp (-t)) -
        n77_u1_B0 (I / 10) (zeta 1 2 * cexp (-t))) (𝓝[>] 0) (𝓝 L) := by
  refine ⟨fun k hk h hh z hz ↦ ?_, n77_u6_cor151_false⟩
  rcases hz with hz | ⟨rfl, hz⟩
  · exact n77_u1_cor151 k hk hh hz
  · exact n77_u6_cor151_k1 hh hz

end MockTheta.N77
