module

public import QSeries.Ball.Series
public import QSeries.Analytic.BlochWigner
import Mathlib.Analysis.PSeries
import Mathlib.Tactic

/-!
# The dilogarithm in ball arithmetic

Enclosures of `Li₂(z) = Σ_{n≥1} zⁿ/n²` (`QSeries.Analytic.li2`, equal to `polylogSeries 2`) for
`z` in a ball, checked by the kernel as in `QSeries.Ball.Basic`:

* `‖z‖ ≤ ρ < 1`: the series with the geometric tail (`serB … 2`, `mem_serB_li2`);
* `‖z‖ ≤ 1`, `z ≠ 1` (near and on the unit circle): `N` terms and the tail
  `2/((N + 1)²|1 − z|)` by summation by parts (`li2_tail_abel`, `li2AbelB`); `li2B` tries the
  geometric tail first and falls back to this one;
* `‖z‖ ≥ 1/ρ > 1`: the right side `−Li₂(1/z) − π²/6 − ½ℓ²` of the inversion formula
  `Li₂(z) + Li₂(1/z) = −π²/6 − ½log²(−z)` (`li2InvB`), with a ball for `ℓ = log(−z)` supplied
  by the caller (the formula itself is about the analytic continuation of `Li₂`, which is not
  defined in `QSeries`; in the mock theta census it is `V189.Li2c`, and the inversion formula
  and the agreement are `MockTheta.N76.n76_gd_Li2c_inv`, `n76_gd_mem_Li2c_inv`);
* `Li₂(e^{iw})` continued from the upper half plane across the real interval `(0, 2π)`:
  `li2e w` is the series for `Im w ≥ 0` and `−Li₂(e^{−iw}) − π²/6 + (w − π)²/2` for `Im w < 0`
  (the inversion formula with `log(−e^{iw}) = i(w − π)`, so no logarithm of a ball is needed);
  `li2eB` encloses it on any ball, also on balls that meet the real axis (there both formulas
  are evaluated with the tail of summation by parts and the two balls are joined, `hull`).
  In the census this is `N69.n69_f_L`, and on the strip `0 < Re w < 2π` it is the principal
  `Li2c(e^{iw})` (`MockTheta.N76.n76_gd_li2e_eq`, `n76_gd_Li2c_exp_eq`).

Also: a lower bound for the norm of the centre of a ball (`normLo`), the reciprocal of a ball
(`invB`), the join of two balls (`hull`) and `e^z` for any `z` by repeated squaring (`expA`).
-/

@[expose] public section

open Complex Finset Filter Topology

namespace QSeries.Ball

open CBall

/-! ### A lower bound for the norm, the reciprocal, the join -/

/-- A lower bound for `S·‖c‖` of a ball: `max(|re|, |im|, ⌊(|re| + |im|)·181/256⌋)`. -/
def normLo (x : CBall) : ℤ := max (max (nab x.re) (nab x.im)) ((nab x.re + nab x.im) * 181 / 256)

lemma normLo_le (x : CBall) : (normLo x : ℝ) / S ≤ ‖x.c‖ := by
  have hS := S_pos
  have hre : ((nab x.re : ℤ) : ℝ) / S ≤ ‖x.c‖ := by
    have := Complex.abs_re_le_norm x.c
    simpa [c, nab_cast, abs_div, abs_of_pos hS] using this
  have him : ((nab x.im : ℤ) : ℝ) / S ≤ ‖x.c‖ := by
    have := Complex.abs_im_le_norm x.c
    simpa [c, nab_cast, abs_div, abs_of_pos hS] using this
  have h3 : (((nab x.re + nab x.im) * 181 / 256 : ℤ) : ℝ) / S ≤ ‖x.c‖ := by
    set a : ℝ := |(x.re : ℝ)|
    set b : ℝ := |(x.im : ℝ)|
    have ha : 0 ≤ a := abs_nonneg _
    have hb : 0 ≤ b := abs_nonneg _
    obtain ⟨h1, -⟩ := fdiv_bounds ((nab x.re + nab x.im) * 181) 256 (by norm_num)
    have e1 : (((nab x.re + nab x.im) * 181 : ℤ) : ℝ) = (a + b) * 181 := by
      push_cast [nab_cast]; ring
    rw [e1] at h1
    set k : ℝ := (((nab x.re + nab x.im) * 181 / 256 : ℤ) : ℝ)
    rcases le_or_gt k 0 with hk | hk
    · exact (div_nonpos_of_nonpos_of_nonneg hk hS.le).trans (norm_nonneg _)
    have hsq : (k / S) ^ 2 ≤ ‖x.c‖ ^ 2 := by
      rw [Complex.sq_norm, Complex.normSq_apply, div_pow]
      simp only [c]
      have e2 : (x.re : ℝ) ^ 2 = a ^ 2 := (sq_abs _).symm
      have e3 : (x.im : ℝ) ^ 2 = b ^ 2 := (sq_abs _).symm
      have hk2 : k ^ 2 ≤ a ^ 2 + b ^ 2 := by
        have : k ≤ (a + b) * 181 / 256 := h1
        have h0 : k ^ 2 ≤ ((a + b) * 181 / 256) ^ 2 := pow_le_pow_left₀ hk.le this 2
        nlinarith [sq_nonneg (a - b), mul_nonneg ha hb]
      rw [div_le_iff₀ (by positivity)]
      field_simp
      nlinarith
    exact (pow_le_pow_iff_left₀ (div_nonneg hk.le hS.le) (norm_nonneg _) (by norm_num)).1 hsq
  unfold normLo
  rcases max_choice (max (nab x.re) (nab x.im)) ((nab x.re + nab x.im) * 181 / 256) with h | h <;>
    rw [h]
  · rcases max_choice (nab x.re) (nab x.im) with h' | h' <;> rw [h'] <;> assumption
  · exact h3

lemma norm_ge_of_mem {z : ℂ} {x : CBall} (hz : Mem z x) :
    ((normLo x - x.rad : ℤ) : ℝ) / S ≤ ‖z‖ := by
  have h1 := normLo_le x
  have := norm_sub_norm_le x.c (x.c - z)
  rw [sub_sub_cancel, norm_sub_rev] at this
  unfold Mem at hz
  push_cast
  rw [sub_div]
  linarith

/-- An upper bound for `S·‖c‖` of a ball: `a + ⌊b²/(2a)⌋ + 1` with `a = max(|re|, |im|)`,
`b = min(|re|, |im|)`. -/
def normHi (x : CBall) : ℤ :=
  if nab x.re ≤ nab x.im then nab x.im + nab x.re * nab x.re / (2 * nab x.im) + 1
  else nab x.re + nab x.im * nab x.im / (2 * nab x.re) + 1

lemma normHi_spec (x : CBall) : x.re ^ 2 + x.im ^ 2 ≤ normHi x ^ 2 ∧ 0 ≤ normHi x := by
  have key : ∀ a b : ℤ, 0 ≤ b → b ≤ a → a ^ 2 + b ^ 2 ≤ (a + b * b / (2 * a) + 1) ^ 2 ∧
      0 ≤ a + b * b / (2 * a) + 1 := by
    intro a b hb hab
    rcases eq_or_lt_of_le (hb.trans hab) with h0 | h0
    · subst h0
      have : b = 0 := le_antisymm hab hb
      subst this; simp
    · have hq := Int.lt_ediv_add_one_mul_self (b * b) (show 0 < 2 * a by omega)
      have hq0 : 0 ≤ b * b / (2 * a) := Int.ediv_nonneg (mul_nonneg hb hb) (by omega)
      constructor <;> nlinarith
  have e1 : nab x.re ^ 2 = x.re ^ 2 := Int.natAbs_sq x.re
  have e2 : nab x.im ^ 2 = x.im ^ 2 := Int.natAbs_sq x.im
  have n1 : 0 ≤ nab x.re := Int.natCast_nonneg _
  have n2 : 0 ≤ nab x.im := Int.natCast_nonneg _
  unfold normHi
  split_ifs with h
  · obtain ⟨k1, k2⟩ := key (nab x.im) (nab x.re) n1 h
    exact ⟨by nlinarith, k2⟩
  · obtain ⟨k1, k2⟩ := key (nab x.re) (nab x.im) n2 (by omega)
    exact ⟨by nlinarith, k2⟩

lemma norm_c_le_normHi (x : CBall) : ‖x.c‖ ≤ (normHi x : ℝ) / S := by
  obtain ⟨h1, h0⟩ := normHi_spec x
  have hS := S_pos
  have h0' : (0 : ℝ) ≤ normHi x := by exact_mod_cast h0
  have h1' : ((x.re ^ 2 + x.im ^ 2 : ℤ) : ℝ) ≤ ((normHi x ^ 2 : ℤ) : ℝ) := by exact_mod_cast h1
  push_cast at h1'
  have hsq : ‖x.c‖ ^ 2 ≤ ((normHi x : ℝ) / S) ^ 2 := by
    rw [Complex.sq_norm, Complex.normSq_apply, div_pow]
    simp only [c]
    rw [le_div_iff₀ (by positivity)]
    field_simp
    nlinarith
  exact (pow_le_pow_iff_left₀ (norm_nonneg _) (div_nonneg h0' hS.le) two_ne_zero).1 hsq

/-- The product of two balls with the bound `normHi` for the centres. -/
def mulH (x y : CBall) : CBall := mulG x y (normHi x) (normHi y)

lemma mem_mulH {z w : ℂ} {x y : CBall} (hz : Mem z x) (hw : Mem w y) : Mem (z * w) (mulH x y) :=
  mem_mulG hz hw (norm_c_le_normHi x) (norm_c_le_normHi y)

/-- The reciprocal of a ball (`none` unless `0 ≤ rad < normLo x`). -/
def invB (x : CBall) : Option CBall :=
  if 0 ≤ x.rad ∧ x.rad < normLo x then
    some ⟨x.re * S * S / (x.re ^ 2 + x.im ^ 2), -x.im * S * S / (x.re ^ 2 + x.im ^ 2),
      x.rad * S * S / (normLo x * (normLo x - x.rad)) + 3⟩
  else none

lemma mem_invB {z : ℂ} {x y : CBall} (hz : Mem z x) (h : invB x = some y) :
    Mem z⁻¹ y ∧ z ≠ 0 := by
  unfold invB at h
  split_ifs at h with hc
  cases h
  obtain ⟨hr0, hrm⟩ := hc
  have hS := S_pos
  set m := normLo x
  have hm := normLo_le x
  have hzlo := norm_ge_of_mem hz
  have hr0' : (0 : ℝ) ≤ x.rad := by exact_mod_cast hr0
  have hmr : (0 : ℝ) < ((m - x.rad : ℤ) : ℝ) := by exact_mod_cast sub_pos.2 hrm
  have hm0 : (0 : ℝ) < (m : ℝ) := by
    have : (x.rad : ℝ) < m := by exact_mod_cast hrm
    linarith
  have hcpos : 0 < ‖x.c‖ := lt_of_lt_of_le (div_pos hm0 hS) hm
  have hzpos : 0 < ‖z‖ := lt_of_lt_of_le (div_pos hmr hS) hzlo
  have hz0 : z ≠ 0 := norm_pos_iff.1 hzpos
  have hc0 : x.c ≠ 0 := norm_pos_iff.1 hcpos
  refine ⟨?_, hz0⟩
  set n2 : ℤ := x.re ^ 2 + x.im ^ 2
  have hn2 : (0 : ℤ) < n2 := by
    have : x.re ≠ 0 ∨ x.im ≠ 0 := by
      by_contra hh
      push Not at hh
      apply hc0
      apply Complex.ext <;> simp [c, hh.1, hh.2]
    rcases this with h1 | h1
    · have := pow_pos (abs_pos.2 h1) 2
      rw [sq_abs] at this
      positivity
    · have := pow_pos (abs_pos.2 h1) 2
      rw [sq_abs] at this
      positivity
  have hn2' : (0 : ℝ) < n2 := by exact_mod_cast hn2
  -- the exact centre
  have hinv : x.c⁻¹ =
      ⟨((x.re * S * S : ℤ) : ℝ) / (n2 * S), ((-x.im * S * S : ℤ) : ℝ) / (n2 * S)⟩ := by
    have hns : Complex.normSq x.c = (n2 : ℝ) / (S * S) := by
      rw [Complex.normSq_apply]; simp only [c, n2]; push_cast; field_simp
    apply Complex.ext
    · rw [Complex.inv_re, hns]; simp only [c]; push_cast; field_simp
    · rw [Complex.inv_im, hns]; simp only [c]; push_cast; field_simp
  have hr := norm_round (x.re * S * S) (-x.im * S * S) n2 hn2
  rw [← hinv] at hr
  have hyc : (⟨x.re * S * S / n2, -x.im * S * S / n2,
      x.rad * S * S / (m * (m - x.rad)) + 3⟩ : CBall).c =
      ⟨((x.re * S * S / n2 : ℤ) : ℝ) / S, ((-x.im * S * S / n2 : ℤ) : ℝ) / S⟩ := rfl
  rw [← hyc] at hr
  -- the radius
  have hd : ‖z⁻¹ - x.c⁻¹‖ ≤ (x.rad : ℝ) * S / (m * (m - x.rad)) := by
    rw [inv_sub_inv hz0 hc0, norm_div, norm_mul, norm_sub_rev]
    unfold Mem at hz
    have hzl : ((m - x.rad : ℤ) : ℝ) / S ≤ ‖z‖ := hzlo
    have hcl : (m : ℝ) / S ≤ ‖x.c‖ := hm
    rw [div_le_iff₀ (by positivity)]
    calc ‖z - x.c‖ ≤ (x.rad : ℝ) / S := hz
      _ = (x.rad : ℝ) * S / (m * (m - x.rad)) * (((m - x.rad : ℤ) : ℝ) / S * ((m : ℝ) / S)) := by
          have hne : (m : ℝ) - x.rad ≠ 0 := by push_cast at hmr; linarith
          push_cast; field_simp
      _ ≤ (x.rad : ℝ) * S / (m * (m - x.rad)) * (‖z‖ * ‖x.c‖) := by
          have hpos : (0 : ℝ) ≤ (x.rad : ℝ) * S / (m * (m - x.rad)) := by
            have : (0 : ℝ) < (m : ℝ) - x.rad := by push_cast at hmr; linarith
            positivity
          gcongr
  have hpos : (0 : ℤ) < m * (m - x.rad) := mul_pos (by exact_mod_cast hm0) (sub_pos.2 hrm)
  obtain ⟨-, hq⟩ := fdiv_bounds (x.rad * S * S) (m * (m - x.rad)) hpos
  unfold Mem
  calc ‖z⁻¹ - _‖ ≤ ‖z⁻¹ - x.c⁻¹‖ + ‖x.c⁻¹ - _‖ := norm_sub_le_norm_sub_add_norm_sub _ _ _
    _ ≤ (x.rad : ℝ) * S / (m * (m - x.rad)) + 2 / S := add_le_add hd hr
    _ ≤ _ := by
        have e : (x.rad : ℝ) * S / (m * (m - x.rad)) =
            ((x.rad * S * S : ℤ) : ℝ) / ((m * (m - x.rad) : ℤ) : ℝ) / S := by
          push_cast; field_simp
        rw [e, ← add_div, div_le_div_iff_of_pos_right hS]
        push_cast at hq ⊢
        linarith

/-- A ball that contains the two balls `x` and `y`. -/
def hull (x y : CBall) : CBall :=
  ⟨x.re, x.im, max x.rad (nab (x.re - y.re) + nab (x.im - y.im) + y.rad)⟩

lemma mem_hull_left {z : ℂ} {x : CBall} (hz : Mem z x) (y : CBall) : Mem z (hull x y) := by
  unfold Mem at *
  rw [c_rad]
  refine hz.trans ?_
  gcongr
  · exact S_pos.le
  · exact_mod_cast le_max_left _ _

lemma mem_hull_right {z : ℂ} {y : CBall} (x : CBall) (hz : Mem z y) : Mem z (hull x y) := by
  unfold Mem at *
  rw [c_rad]
  have hS := S_pos
  have hd : ‖y.c - x.c‖ ≤ ((nab (x.re - y.re) + nab (x.im - y.im) : ℤ) : ℝ) / S := by
    refine (Complex.norm_le_abs_re_add_abs_im _).trans (le_of_eq ?_)
    simp only [c, sub_re, sub_im, Int.cast_add, nab_cast, add_div]
    rw [← sub_div, ← sub_div, abs_div, abs_div, abs_of_pos hS, abs_sub_comm (y.re : ℝ),
      abs_sub_comm (y.im : ℝ)]
    push_cast; ring
  calc ‖z - x.c‖ ≤ ‖z - y.c‖ + ‖y.c - x.c‖ := norm_sub_le_norm_sub_add_norm_sub _ _ _
    _ ≤ (y.rad : ℝ) / S + ((nab (x.re - y.re) + nab (x.im - y.im) : ℤ) : ℝ) / S :=
        add_le_add hz hd
    _ ≤ _ := by
        rw [← add_div]
        gcongr
        have : ((nab (x.re - y.re) + nab (x.im - y.im) + y.rad : ℤ) : ℝ) ≤
            ((hull x y).rad : ℝ) := by
          simp only [hull]; exact_mod_cast le_max_right _ _
        push_cast at this ⊢
        linarith

/-! ### `e^z` for any `z` -/

/-- `j` squarings. -/
def sqIter : ℕ → CBall → CBall
  | 0, e => e
  | j + 1, e => sqIter j (mul e e)

lemma mem_sqIter : ∀ (j : ℕ) {w : ℂ} {e : CBall}, Mem (cexp w) e →
    Mem (cexp ((2 : ℂ) ^ j * w)) (sqIter j e)
  | 0, w, e, h => by simpa [sqIter] using h
  | j + 1, w, e, h => by
    have h2 := mem_mul h h
    rw [← Complex.exp_add, ← two_mul] at h2
    have := mem_sqIter j h2
    rw [sqIter]
    convert this using 2
    ring

/-- The number of squarings used by `expA`. -/
def expJ (x : CBall) : ℕ := Nat.log2 ((nab x.re + nab x.im + x.rad) / S).toNat + 2

/-- `e^z` on a ball: `(e^{z/2^j})^{2^j}` with `j = expJ x`. -/
def expA (x : CBall) : Option CBall :=
  (expB (divInt x (2 ^ expJ x))).map (sqIter (expJ x))

lemma mem_expA {z : ℂ} {x y : CBall} (hz : Mem z x) (h : expA x = some y) : Mem (cexp z) y := by
  obtain ⟨e, he, rfl⟩ := Option.map_eq_some_iff.1 h
  have h1 := mem_expB (mem_divInt hz (d := 2 ^ expJ x) (by positivity)) he
  have := mem_sqIter (expJ x) h1
  convert this using 2
  push_cast
  field_simp

/-! ### The tail of `Li₂` by summation by parts -/

lemma abel_partial {z : ℂ} (hz : ‖z‖ ≤ 1) {c : ℕ → ℝ} (hc : Antitone c)
    (hc0 : ∀ k, 0 ≤ c k) (p K : ℕ) :
    ‖(1 - z) * ∑ k ∈ range (K + 1), z ^ (k + p) * c k‖ ≤ 2 * c 0 := by
  have key : ∀ K : ℕ, ‖(1 - z) * ∑ k ∈ range (K + 1), z ^ (k + p) * c k +
      z ^ (K + 1 + p) * c K‖ ≤ 2 * c 0 - c K := by
    intro K
    induction K with
    | zero =>
      have e : (1 - z) * ∑ k ∈ range (0 + 1), z ^ (k + p) * (c k : ℂ) +
          z ^ (0 + 1 + p) * c 0 = z ^ p * c 0 := by simp; ring
      rw [e, norm_mul, norm_pow, Complex.norm_real, Real.norm_of_nonneg (hc0 0)]
      have := pow_le_one₀ (norm_nonneg z) hz (n := p)
      nlinarith [hc0 0]
    | succ K ih =>
      have e : (1 - z) * ∑ k ∈ range (K + 1 + 1), z ^ (k + p) * (c k : ℂ) +
          z ^ (K + 1 + 1 + p) * c (K + 1) =
          ((1 - z) * ∑ k ∈ range (K + 1), z ^ (k + p) * (c k : ℂ) + z ^ (K + 1 + p) * c K) +
          z ^ (K + 1 + p) * ((c (K + 1) : ℂ) - c K) := by
        rw [sum_range_succ]; ring
      rw [e]
      refine (norm_add_le _ _).trans ?_
      rw [norm_mul, norm_pow]
      have h1 := pow_le_one₀ (norm_nonneg z) hz (n := K + 1 + p)
      have h2 : ‖((c (K + 1) : ℂ) - c K)‖ = c K - c (K + 1) := by
        rw [← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs,
          abs_of_nonpos (by linarith [hc (Nat.le_succ K)])]
        ring
      rw [h2]
      have h3 : 0 ≤ c K - c (K + 1) := by linarith [hc (Nat.le_succ K)]
      nlinarith
  have := norm_sub_le ((1 - z) * ∑ k ∈ range (K + 1), z ^ (k + p) * (c k : ℂ) +
    z ^ (K + 1 + p) * c K) (z ^ (K + 1 + p) * c K)
  rw [add_sub_cancel_right] at this
  have h5 : ‖z ^ (K + 1 + p) * (c K : ℂ)‖ ≤ c K := by
    rw [norm_mul, norm_pow, Complex.norm_real, Real.norm_of_nonneg (hc0 K)]
    have := pow_le_one₀ (norm_nonneg z) hz (n := K + 1 + p)
    nlinarith [hc0 K]
  linarith [key K]

lemma summable_li2_terms {z : ℂ} (hz : ‖z‖ ≤ 1) :
    Summable fun m : ℕ ↦ z ^ (m + 1) / ((m : ℂ) + 1) ^ 2 := by
  have hs : Summable fun m : ℕ ↦ 1 / ((m : ℝ) + 1) ^ 2 := by
    have := (summable_nat_add_iff 1).2 (Real.summable_one_div_nat_pow.2 one_lt_two)
    simpa using this
  refine hs.of_norm_bounded fun m ↦ ?_
  rw [norm_div, norm_pow, norm_pow]
  have h1 : ‖(m : ℂ) + 1‖ = (m : ℝ) + 1 := by
    rw [show (m : ℂ) + 1 = ((m + 1 : ℕ) : ℂ) by push_cast; ring, Complex.norm_natCast]
    push_cast; ring
  rw [h1]
  exact div_le_div_of_nonneg_right (pow_le_one₀ (norm_nonneg _) hz) (by positivity)

lemma li2_eq_polylogSeries (z : ℂ) : Analytic.li2 z = polylogSeries 2 z := rfl

/-- **Summation by parts**: `|Li₂(z) − Σ_{m<N} z^{m+1}/(m+1)²| ≤ 2/((N + 1)²|1 − z|)` for
`|z| ≤ 1`, `z ≠ 1`. -/
theorem li2_tail_abel {z : ℂ} (hz : ‖z‖ ≤ 1) (hz1 : z ≠ 1) (N : ℕ) :
    ‖polylogSeries 2 z - ∑ m ∈ range N, z ^ (m + 1) / ((m : ℂ) + 1) ^ 2‖ ≤
      2 / (((N : ℝ) + 1) ^ 2 * ‖1 - z‖) := by
  have hs := summable_li2_terms hz
  set c : ℕ → ℝ := fun k ↦ 1 / (((k + N : ℕ) : ℝ) + 1) ^ 2 with hcdef
  have hc : Antitone c := fun a b hab ↦ by
    simp only [c]
    exact one_div_le_one_div_of_le (by positivity) (by gcongr)
  have hc0 : ∀ k, 0 ≤ c k := fun k ↦ by positivity
  have hterm : ∀ k, z ^ (k + N + 1) / (((k + N : ℕ) : ℂ) + 1) ^ 2 = z ^ (k + (N + 1)) * c k := by
    intro k; simp only [c]; push_cast; ring_nf
  rw [polylogSeries, ← hs.sum_add_tsum_nat_add N, add_sub_cancel_left]
  have hz1' : 0 < ‖1 - z‖ := norm_pos_iff.2 (sub_ne_zero.2 (Ne.symm hz1))
  have hc00 : c 0 = 1 / ((N : ℝ) + 1) ^ 2 := by simp [c]
  have aux : ∀ T : ℂ, HasSum (fun k : ℕ ↦ z ^ (k + (N + 1)) * (c k : ℂ)) T →
      ‖T‖ ≤ 2 / (((N : ℝ) + 1) ^ 2 * ‖1 - z‖) := by
    intro T hT
    have hlim : Tendsto (fun K : ℕ ↦ (1 - z) * ∑ k ∈ range (K + 1), z ^ (k + (N + 1)) *
        (c k : ℂ)) atTop (𝓝 ((1 - z) * T)) :=
      (hT.tendsto_sum_nat.comp (tendsto_add_atTop_nat 1)).const_mul _
    have hb : ‖(1 - z) * T‖ ≤ 2 * c 0 :=
      le_of_tendsto' (continuous_norm.tendsto _ |>.comp hlim) fun K ↦
        abel_partial hz hc hc0 (N + 1) K
    rw [norm_mul, hc00] at hb
    rw [le_div_iff₀ (by positivity)]
    calc ‖T‖ * (((N : ℝ) + 1) ^ 2 * ‖1 - z‖) = (‖1 - z‖ * ‖T‖) * ((N : ℝ) + 1) ^ 2 := by ring
      _ ≤ 2 * (1 / ((N : ℝ) + 1) ^ 2) * ((N : ℝ) + 1) ^ 2 := by gcongr
      _ = 2 := by field_simp
  exact aux _ ((((summable_nat_add_iff N).2 hs).hasSum).congr_fun fun k ↦ by
    rw [← hterm k])

/-! ### `Li₂` on balls -/

/-- `Li₂` on a ball inside `‖z‖ ≤ ρ/S < 1` (the geometric tail). -/
lemma mem_serB_li2 {z : ℂ} {x y : CBall} (hz : Mem z x) {ρ : ℤ} {N : ℕ}
    (h : serB x ρ N 2 = some y) : Mem (Analytic.li2 z) y :=
  mem_serB_polylog hz h

/-- A successful `serB` certifies `‖z‖ < 1`. -/
lemma norm_lt_one_of_serB {z : ℂ} {x y : CBall} (hz : Mem z x) {ρ : ℤ} {N e : ℕ}
    (h : serB x ρ N e = some y) : ‖z‖ < 1 := by
  unfold serB at h
  split_ifs at h with hc
  obtain ⟨hr0, hr1, hr2, hr3⟩ := hc
  have hS := S_pos
  have hρS : (ρ : ℝ) < S := by exact_mod_cast hr2
  have hcn : ‖x.c‖ ≤ ((ρ - x.rad : ℤ) : ℝ) / S := by
    have hsq : ‖x.c‖ ^ 2 ≤ (((ρ - x.rad : ℤ) : ℝ) / S) ^ 2 := by
      rw [Complex.sq_norm, Complex.normSq_apply, div_pow]
      have : ((x.re ^ 2 + x.im ^ 2 : ℤ) : ℝ) ≤ ((ρ - x.rad) ^ 2 : ℤ) := by exact_mod_cast hr3
      push_cast at this
      simp only [c]
      rw [le_div_iff₀ (by positivity)]
      field_simp
      push_cast
      nlinarith
    exact (pow_le_pow_iff_left₀ (norm_nonneg _) (div_nonneg (by
      exact_mod_cast sub_nonneg.2 hr1) hS.le) (by norm_num)).1 hsq
  have := norm_add_le (z - x.c) x.c
  rw [sub_add_cancel] at this
  unfold Mem at hz
  have e : ((ρ - x.rad : ℤ) : ℝ) / S + (x.rad : ℝ) / S = (ρ : ℝ) / S := by push_cast; ring
  have : (ρ : ℝ) / S < 1 := by rw [div_lt_one hS]; exact hρS
  linarith

/-- `S` times a lower bound for `|1 − z|` on the ball `x`. -/
def abelM (x : CBall) : ℤ := normLo (add one (neg x)) - x.rad

/-- `Li₂` on a ball with the tail of summation by parts; needs `‖z‖ ≤ 1` at the point (not
checked) and checks `|1 − z| ≥ abelM x/S > 0`. -/
def li2AbelB (x : CBall) (N : ℕ) : Option CBall :=
  if 0 < abelM x then
    some ⟨(serT x (normHi x) 2 N).2.re, (serT x (normHi x) 2 N).2.im,
      (serT x (normHi x) 2 N).2.rad + 2 * S * S / (((N : ℤ) + 1) ^ 2 * abelM x) + 1⟩
  else none

lemma mem_li2AbelB {z : ℂ} {x y : CBall} (hz : Mem z x) (hz1 : ‖z‖ ≤ 1) {N : ℕ}
    (h : li2AbelB x N = some y) : Mem (Analytic.li2 z) y ∧ z ≠ 1 := by
  unfold li2AbelB at h
  split_ifs at h with hm
  cases h
  have hS := S_pos
  set m := abelM x
  have hw : Mem (1 - z) (add one (neg x)) := by
    rw [sub_eq_add_neg]; exact mem_add mem_one (mem_neg hz)
  have h1z : (m : ℝ) / S ≤ ‖1 - z‖ := by
    have := norm_ge_of_mem hw
    simpa [m, abelM, add, one, neg] using this
  have hm' : (0 : ℝ) < (m : ℝ) / S := div_pos (by exact_mod_cast hm) hS
  have hne : z ≠ 1 := fun h ↦ by rw [h, sub_self, norm_zero] at h1z; linarith
  refine ⟨?_, hne⟩
  rw [li2_eq_polylogSeries]
  have ht := li2_tail_abel hz1 hne N
  have hT := (mem_serT hz (norm_c_le_normHi x) 2 N).2
  have hN : (0 : ℤ) < ((N : ℤ) + 1) ^ 2 * m := by positivity
  obtain ⟨-, hq⟩ := fdiv_bounds (2 * S * S) (((N : ℤ) + 1) ^ 2 * m) hN
  have htail : 2 / (((N : ℝ) + 1) ^ 2 * ‖1 - z‖) ≤
      (((2 * S * S / (((N : ℤ) + 1) ^ 2 * m) : ℤ) : ℝ) + 1) / S := by
    calc 2 / (((N : ℝ) + 1) ^ 2 * ‖1 - z‖) ≤ 2 / (((N : ℝ) + 1) ^ 2 * ((m : ℝ) / S)) := by
          gcongr
      _ = ((2 * S * S : ℤ) : ℝ) / ((((N : ℤ) + 1) ^ 2 * m : ℤ) : ℝ) / S := by
          push_cast; field_simp
      _ ≤ _ := by gcongr
  unfold Mem at hT ⊢
  rw [c_rad]
  calc ‖polylogSeries 2 z - (serT x (normHi x) 2 N).2.c‖ ≤
        ‖polylogSeries 2 z - ∑ m ∈ range N, z ^ (m + 1) / ((m : ℂ) + 1) ^ 2‖ +
        ‖∑ m ∈ range N, z ^ (m + 1) / ((m : ℂ) + 1) ^ 2 -
          (serT x (normHi x) 2 N).2.c‖ :=
        norm_sub_le_norm_sub_add_norm_sub _ _ _
    _ ≤ (((2 * S * S / (((N : ℤ) + 1) ^ 2 * m) : ℤ) : ℝ) + 1) / S +
          ((serT x (normHi x) 2 N).2.rad : ℝ) / S := add_le_add (ht.trans htail) hT
    _ = _ := by push_cast; ring

/-- `Li₂` on a ball: the geometric tail (inside `‖z‖ ≤ ρ/S`) if it applies, otherwise
summation by parts. -/
def li2B (x : CBall) (ρ : ℤ) (N : ℕ) : Option CBall :=
  match serB x ρ N 2 with
  | some y => some y
  | none => li2AbelB x N

lemma mem_li2B {z : ℂ} {x y : CBall} (hz : Mem z x) (hz1 : ‖z‖ ≤ 1) {ρ : ℤ} {N : ℕ}
    (h : li2B x ρ N = some y) : Mem (Analytic.li2 z) y := by
  unfold li2B at h
  cases hs : serB x ρ N 2 with
  | some y' =>
    rw [hs] at h
    cases h
    exact mem_serB_li2 hz hs
  | none =>
    rw [hs] at h
    exact (mem_li2AbelB hz hz1 h).1

/-- A check that a ball lies in the closed unit disc. -/
def inDisc (x : CBall) : Bool :=
  decide (0 ≤ x.rad ∧ x.rad ≤ S ∧ x.re ^ 2 + x.im ^ 2 ≤ (S - x.rad) ^ 2)

lemma norm_le_one_of_inDisc {z : ℂ} {x : CBall} (hz : Mem z x) (h : inDisc x = true) :
    ‖z‖ ≤ 1 := by
  simp only [inDisc, decide_eq_true_eq] at h
  obtain ⟨hr0, hr1, hr2⟩ := h
  have hS := S_pos
  have hcn : ‖x.c‖ ≤ ((S - x.rad : ℤ) : ℝ) / S := by
    have hsq : ‖x.c‖ ^ 2 ≤ (((S - x.rad : ℤ) : ℝ) / S) ^ 2 := by
      rw [Complex.sq_norm, Complex.normSq_apply, div_pow]
      have : ((x.re ^ 2 + x.im ^ 2 : ℤ) : ℝ) ≤ ((S - x.rad) ^ 2 : ℤ) := by exact_mod_cast hr2
      push_cast at this
      simp only [c]
      rw [le_div_iff₀ (by positivity)]
      field_simp
      push_cast
      nlinarith
    exact (pow_le_pow_iff_left₀ (norm_nonneg _) (div_nonneg (by
      exact_mod_cast sub_nonneg.2 hr1) hS.le) (by norm_num)).1 hsq
  have := norm_add_le (z - x.c) x.c
  rw [sub_add_cancel] at this
  unfold Mem at hz
  have e : ((S - x.rad : ℤ) : ℝ) / S + (x.rad : ℝ) / S = 1 := by
    push_cast; field_simp; ring
  linarith

/-- `π²/6`. -/
def pi26B : CBall := divInt (mul piB piB) 6

lemma mem_pi26 : Mem ((Real.pi : ℂ) ^ 2 / 6) pi26B := by
  have := mem_divInt (mem_mul mem_pi mem_pi) (d := 6) (by norm_num)
  have e : (Real.pi : ℂ) ^ 2 / 6 = (Real.pi : ℂ) * Real.pi / ((6 : ℤ) : ℂ) := by push_cast; ring
  rw [e]; exact this

/-! ### Outside the unit disc: the inversion formula -/

/-- `−Li₂(1/z) − π²/6 − ℓ²/2` for `z` in `x` and `ℓ` in `lg`, with `‖1/z‖ ≤ ρ/S`: the right side
of the inversion formula `Li₂(z) = −Li₂(1/z) − π²/6 − ½log²(−z)` (`ℓ = log(−z)`). -/
def li2InvB (x lg : CBall) (ρ : ℤ) (N : ℕ) : Option CBall :=
  (invB x).bind fun y ↦ (serB y ρ N 2).map fun L ↦
    add (add (neg L) (neg pi26B)) (neg (divInt (mul lg lg) 2))

lemma mem_li2InvB {z ℓ : ℂ} {x lg y : CBall} (hz : Mem z x) (hl : Mem ℓ lg) {ρ : ℤ} {N : ℕ}
    (h : li2InvB x lg ρ N = some y) :
    Mem (-Analytic.li2 z⁻¹ - (Real.pi : ℂ) ^ 2 / 6 - ℓ ^ 2 / 2) y ∧ ‖z⁻¹‖ < 1 := by
  unfold li2InvB at h
  obtain ⟨v, hv, h⟩ := Option.bind_eq_some_iff.1 h
  obtain ⟨L, hL, rfl⟩ := Option.map_eq_some_iff.1 h
  obtain ⟨hzi, -⟩ := mem_invB hz hv
  refine ⟨?_, norm_lt_one_of_serB hzi hL⟩
  have h1 := mem_serB_li2 hzi hL
  have h2 := mem_divInt (mem_mul hl hl) (d := 2) (by norm_num)
  have := mem_add (mem_add (mem_neg h1) (mem_neg mem_pi26)) (mem_neg h2)
  convert this using 1
  push_cast; ring

/-! ### `Li₂(e^{iw})` continued across `(0, 2π)` -/

/-- `Li₂(e^{iw})` continued from `Im w > 0` across the real interval `(0, 2π)`: the series for
`Im w ≥ 0`, `−Li₂(e^{−iw}) − π²/6 + (w − π)²/2` for `Im w < 0`. -/
noncomputable def li2e (w : ℂ) : ℂ :=
  if 0 ≤ w.im then Analytic.li2 (cexp (I * w))
  else -Analytic.li2 (cexp (-(I * w))) - (Real.pi : ℂ) ^ 2 / 6 + (w - Real.pi) ^ 2 / 2

/-- The lower formula on balls: `−L − π²/6 + (w − π)²/2`. -/
def li2eReflB (wB L : CBall) : CBall :=
  add (add (neg L) (neg pi26B)) (divInt (mul (add wB (neg piB)) (add wB (neg piB))) 2)

lemma mem_li2eReflB {w l : ℂ} {wB L : CBall} (hw : Mem w wB) (hl : Mem l L) :
    Mem (-l - (Real.pi : ℂ) ^ 2 / 6 + (w - Real.pi) ^ 2 / 2) (li2eReflB wB L) := by
  unfold li2eReflB
  have h1 := mem_add hw (mem_neg mem_pi)
  have h2 := mem_divInt (mem_mul h1 h1) (d := 2) (by norm_num)
  have := mem_add (mem_add (mem_neg hl) (mem_neg mem_pi26)) h2
  convert this using 1
  push_cast; ring

/-- `li2e` on a ball: the upper formula if the ball lies in `Im w ≥ 0`, the lower one if it lies
in `Im w < 0`, otherwise both (each with the tail of summation by parts) joined by `hull`.
`ρ`, `N` as in `li2B`. -/
def li2eB (wB : CBall) (ρ : ℤ) (N : ℕ) : Option CBall :=
  let up := (expA (mulI wB)).bind fun e ↦ li2B e ρ N
  let dn := (expA (neg (mulI wB))).bind fun e ↦ (li2B e ρ N).map fun L ↦ li2eReflB wB L
  if 0 ≤ wB.im - wB.rad then up
  else if wB.im + wB.rad < 0 then dn
  else match up, dn with
    | some a, some b => some (hull a b)
    | _, _ => none

lemma norm_exp_I_mul (w : ℂ) : ‖cexp (I * w)‖ = Real.exp (-w.im) := by
  rw [Complex.norm_exp]; simp

lemma norm_exp_neg_I_mul (w : ℂ) : ‖cexp (-(I * w))‖ = Real.exp w.im := by
  rw [Complex.norm_exp]; simp

lemma mem_li2eB_up {w : ℂ} {wB y : CBall} (hw : Mem w wB) (him : 0 ≤ w.im) {ρ : ℤ} {N : ℕ}
    (h : ((expA (mulI wB)).bind fun e ↦ li2B e ρ N) = some y) : Mem (li2e w) y := by
  obtain ⟨e, he, h⟩ := Option.bind_eq_some_iff.1 h
  have hz := mem_expA (mem_mulI hw) he
  have hz1 : ‖cexp (I * w)‖ ≤ 1 := by
    rw [norm_exp_I_mul]; exact Real.exp_le_one_iff.2 (by linarith)
  simp only [li2e, him, ↓reduceIte]
  exact mem_li2B hz hz1 h

lemma mem_li2eB_dn {w : ℂ} {wB y : CBall} (hw : Mem w wB) (him : w.im < 0) {ρ : ℤ} {N : ℕ}
    (h : ((expA (neg (mulI wB))).bind fun e ↦ (li2B e ρ N).map fun L ↦ li2eReflB wB L) =
      some y) : Mem (li2e w) y := by
  obtain ⟨e, he, h⟩ := Option.bind_eq_some_iff.1 h
  obtain ⟨L, hL, rfl⟩ := Option.map_eq_some_iff.1 h
  have hz := mem_expA (mem_neg (mem_mulI hw)) he
  have hz1 : ‖cexp (-(I * w))‖ ≤ 1 := by
    rw [norm_exp_neg_I_mul]; exact Real.exp_le_one_iff.2 him.le
  simp only [li2e, not_le.2 him, ↓reduceIte]
  exact mem_li2eReflB hw (mem_li2B hz hz1 hL)

lemma im_bounds_of_mem {w : ℂ} {wB : CBall} (hw : Mem w wB) :
    ((wB.im - wB.rad : ℤ) : ℝ) / S ≤ w.im ∧ w.im ≤ ((wB.im + wB.rad : ℤ) : ℝ) / S := by
  have hS := S_pos
  unfold Mem at hw
  have h := (Complex.abs_im_le_norm (w - wB.c)).trans hw
  rw [sub_im, abs_le] at h
  simp only [c] at h
  push_cast
  rw [sub_div, add_div]
  constructor <;> linarith [h.1, h.2]

theorem mem_li2eB {w : ℂ} {wB y : CBall} (hw : Mem w wB) {ρ : ℤ} {N : ℕ}
    (h : li2eB wB ρ N = some y) : Mem (li2e w) y := by
  have hS := S_pos
  obtain ⟨hlo, hhi⟩ := im_bounds_of_mem hw
  unfold li2eB at h
  simp only at h
  split_ifs at h with h1 h2
  · refine mem_li2eB_up hw ?_ h
    have : (0 : ℝ) ≤ ((wB.im - wB.rad : ℤ) : ℝ) := by exact_mod_cast h1
    exact (div_nonneg this hS.le).trans hlo
  · refine mem_li2eB_dn hw ?_ h
    have : ((wB.im + wB.rad : ℤ) : ℝ) < 0 := by exact_mod_cast h2
    exact hhi.trans_lt (div_neg_of_neg_of_pos this hS)
  · split at h
    · next a b ha hb =>
      cases h
      rcases le_or_gt 0 w.im with hi | hi
      · exact mem_hull_left (mem_li2eB_up hw hi ha) b
      · exact mem_hull_right a (mem_li2eB_dn hw hi hb)
    · cases h

end QSeries.Ball
