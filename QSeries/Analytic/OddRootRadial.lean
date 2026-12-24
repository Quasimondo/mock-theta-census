module

public import Mathlib.RingTheory.RootsOfUnity.Complex
public import Mathlib.Analysis.Calculus.MeanValue
public import Mathlib.Analysis.Calculus.Deriv.Inv
public import Mathlib.Analysis.Calculus.Deriv.Pow
public import Mathlib.Analysis.Complex.RealDeriv
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Tactic

/-!
# Series with block ratio, and radial continuity at a root of unity of odd order

* `summable_norm_of_block_ratio`, `tsum_of_block_ratio`: if `f (n + m) = c · f n` with `‖c‖ < 1`,
  then `Σ_n f n` converges absolutely to `(Σ_{n<m} f n)/(1 − c)`.
* `prod_one_add_mul_pow`: `Π_{l<m}(1 + x η^l) = 1 + x^m` for a primitive `m`-th root of unity `η`,
  `m` odd; `exists_gap_one_add`: `‖1 + y w‖ ≥ c > 0` for all `w^m = 1`, `y ≥ 0`, `m` odd.
* `oddRoot_radial`: let `ζ` be a primitive `m`-th root of unity, `m` odd, `a ≤ 2` coprime to `m`,
  and `P_n(ρ) = Π_{j<n}(1 + (ρζ)^{aj+b})` (`oddRootProd`). For `‖d_n‖ ≤ 1` and exponents
  `n² ≤ e_n ≤ E(n + 1)²` the series `G(ρ) = Σ_n d_n ρ^{e_n}/P_{n+s}(ρ)` converges absolutely for
  `ρ₀ ≤ ρ ≤ 1` and `‖G(ρ) − G(1)‖ ≤ C(1 − ρ)` there. The proof: a block of `m` consecutive
  factors has modulus `≥ (7/8)(1 + ρ^{am²i})`, so `ρ^{n²}/|P_{n+s}(ρ)| ≤ D(4/7)^{⌊n/m⌋}` uniformly
  (`oddRoot_dom`), the logarithmic derivative of `1/P_N` is `O(N²)`, and the mean value
  inequality is applied term by term.

Source: the block domination in the proof of Lemma P314 (b) of addendum v236 of the mock theta
census (`MockTheta/N9P314.lean`, `N9T248.lean`).
-/

@[expose] public section

namespace QSeries.Analytic

open Finset Complex

noncomputable section

/-! ## Series with block ratio -/

/-- `x^{⌊n/m⌋} ≤ x⁻¹ r^n` with `r = x^{1/m} < 1`. -/
lemma exists_geom_bound_pow_div {x : ℝ} (hx0 : 0 < x) (hx1 : x < 1) {m : ℕ} (hm : 0 < m) :
    ∃ r : ℝ, 0 < r ∧ r < 1 ∧ ∀ n : ℕ, x ^ (n / m) ≤ x⁻¹ * r ^ n := by
  have hm' : (0 : ℝ) < m := by exact_mod_cast hm
  set r := x ^ (1 / (m : ℝ)) with hr
  have hr0 : 0 < r := Real.rpow_pos_of_pos hx0 _
  have hr1 : r < 1 := Real.rpow_lt_one hx0.le hx1 (by positivity)
  have hrm : r ^ m = x := by
    rw [hr, ← Real.rpow_natCast, ← Real.rpow_mul hx0.le, one_div, inv_mul_cancel₀ hm'.ne',
      Real.rpow_one]
  refine ⟨r, hr0, hr1, fun n ↦ ?_⟩
  rw [le_inv_mul_iff₀ hx0]
  calc x * x ^ (n / m) = r ^ (m * (n / m) + m) := by rw [pow_add, pow_mul, hrm]; ring
    _ ≤ r ^ n := pow_le_pow_of_le_one hr0.le hr1.le
        (by have := Nat.div_add_mod n m; have := Nat.mod_lt n hm; omega)

lemma summable_pow_natDiv {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x < 1) {m : ℕ} (hm : 0 < m) :
    Summable fun n : ℕ ↦ x ^ (n / m) := by
  set x' := max x (1 / 2) with hx'
  have h0 : 0 < x' := lt_max_of_lt_right (by norm_num)
  have h1 : x' < 1 := max_lt hx1 (by norm_num)
  obtain ⟨r, hr0, hr1, hr⟩ := exists_geom_bound_pow_div h0 h1 hm
  refine ((summable_geometric_of_lt_one hr0.le hr1).mul_left x'⁻¹).of_nonneg_of_le
    (fun n ↦ pow_nonneg hx0 _) fun n ↦ ?_
  exact (pow_le_pow_left₀ hx0 (le_max_left _ _) _).trans (hr n)

lemma eq_pow_div_mul_mod {f : ℕ → ℂ} {m : ℕ} {c : ℂ} (hf : ∀ n, f (n + m) = c * f n)
    (j r : ℕ) : f (m * j + r) = c ^ j * f r := by
  induction j with
  | zero => simp
  | succ j ih =>
    rw [show m * (j + 1) + r = m * j + r + m by ring, hf, ih, pow_succ]; ring

/-- A series with block ratio `c`, `‖c‖ < 1`, converges absolutely. -/
theorem summable_norm_of_block_ratio {f : ℕ → ℂ} {m : ℕ} (hm : 0 < m) {c : ℂ} (hc : ‖c‖ < 1)
    (hf : ∀ n, f (n + m) = c * f n) : Summable fun n ↦ ‖f n‖ := by
  set M := ∑ r ∈ range m, ‖f r‖
  refine ((summable_pow_natDiv (norm_nonneg c) hc hm).mul_right M).of_nonneg_of_le
    (fun n ↦ norm_nonneg _) fun n ↦ ?_
  have h := eq_pow_div_mul_mod hf (n / m) (n % m)
  rw [Nat.div_add_mod] at h
  rw [h, norm_mul, norm_pow]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  exact single_le_sum (f := fun r ↦ ‖f r‖) (fun _ _ ↦ norm_nonneg _)
    (mem_range.2 (Nat.mod_lt n hm))

/-- A series with block ratio `c`, `‖c‖ < 1`, has the sum `(Σ_{n<m} f n)/(1 − c)`. -/
theorem tsum_of_block_ratio {f : ℕ → ℂ} {m : ℕ} (hm : 0 < m) {c : ℂ} (hc : ‖c‖ < 1)
    (hf : ∀ n, f (n + m) = c * f n) : ∑' n, f n = (∑ n ∈ range m, f n) / (1 - c) := by
  have hs : Summable f := (summable_norm_of_block_ratio hm hc hf).of_norm
  have h1 := hs.sum_add_tsum_nat_add m
  have h2 : ∑' n, f (n + m) = c * ∑' n, f n := by
    rw [← tsum_mul_left]; exact tsum_congr hf
  have hc1 : (1 : ℂ) - c ≠ 0 := by
    intro h
    have : c = 1 := by linear_combination -h
    rw [this, norm_one] at hc
    exact lt_irrefl _ hc
  rw [h2] at h1
  rw [eq_div_iff hc1]
  linear_combination (-1 : ℂ) * h1

/-! ## Products over the roots of unity of odd order -/

/-- `Π_{l<m}(1 + x η^l) = 1 + x^m` for a primitive `m`-th root of unity `η`, `m` odd. -/
lemma prod_one_add_mul_pow {η : ℂ} {m : ℕ} (hη : IsPrimitiveRoot η m) (hm : Odd m) (x : ℂ) :
    ∏ l ∈ range m, (1 + x * η ^ l) = 1 + x ^ m := by
  classical
  have hm0 := hm.pos
  have hinj : Set.InjOn (fun l : ℕ ↦ η ^ l) (range m) := fun i hi j hj hij ↦
    hη.pow_inj (mem_range.1 hi) (mem_range.1 hj) hij
  have hset : Polynomial.nthRootsFinset m (1 : ℂ) = (range m).image (fun l : ℕ ↦ η ^ l) := by
    refine (eq_of_subset_of_card_le (fun y hy ↦ ?_) ?_).symm
    · obtain ⟨l, -, rfl⟩ := mem_image.1 hy
      rw [Polynomial.mem_nthRootsFinset hm0, ← pow_mul, mul_comm, pow_mul, hη.pow_eq_one,
        one_pow]
    · rw [hη.card_nthRootsFinset, card_image_of_injOn hinj, card_range]
  have h := hη.pow_sub_pow_eq_prod_sub_mul (1 : ℂ) (-x) hm0
  rw [hset, prod_image hinj, one_pow, hm.neg_pow] at h
  rw [show (1 : ℂ) + x ^ m = 1 - -x ^ m by ring, h]
  exact prod_congr rfl fun l _ ↦ by ring

/-- `|Im w| ≤ |1 + y w|` for `|w| = 1` and real `y`. -/
lemma abs_im_le_norm_one_add {w : ℂ} (hw : ‖w‖ = 1) (y : ℝ) : |w.im| ≤ ‖1 + (y : ℂ) * w‖ := by
  have hn : w.re ^ 2 + w.im ^ 2 = 1 := by
    have h := Complex.sq_norm w
    rw [hw, Complex.normSq_apply] at h
    nlinarith
  have h : w.im ^ 2 ≤ ‖1 + (y : ℂ) * w‖ ^ 2 := by
    rw [Complex.sq_norm, Complex.normSq_apply]
    simp only [add_re, one_re, mul_re, ofReal_re, ofReal_im, add_im, one_im, mul_im]
    nlinarith [sq_nonneg (y + w.re)]
  exact (sq_le_sq.1 h).trans_eq (abs_norm _)

/-- For odd `m` there is `0 < c ≤ 1` with `c ≤ |1 + y w|` for all `m`-th roots of unity `w` and
all `y ≥ 0`. -/
lemma exists_gap_one_add {m : ℕ} (hm : Odd m) :
    ∃ c : ℝ, 0 < c ∧ c ≤ 1 ∧ ∀ w : ℂ, w ^ m = 1 → ∀ y : ℝ, 0 ≤ y → c ≤ ‖1 + (y : ℂ) * w‖ := by
  classical
  have hm0 := hm.pos
  set S := (Polynomial.nthRootsFinset m (1 : ℂ)).filter (· ≠ 1)
  have hpos : ∀ w ∈ S, 0 < |w.im| := by
    intro w hwS
    obtain ⟨hwr, hw1⟩ := mem_filter.1 hwS
    have hwm : w ^ m = 1 := (Polynomial.mem_nthRootsFinset hm0 _).1 hwr
    refine abs_pos.2 fun him ↦ ?_
    have hn : ‖w‖ = 1 := norm_eq_one_of_pow_eq_one hwm hm0.ne'
    have hre : (w.re - 1) * (w.re + 1) = 0 := by
      have h := Complex.sq_norm w
      rw [hn, Complex.normSq_apply, him] at h
      nlinarith
    rcases mul_eq_zero.1 hre with h | h
    · exact hw1 (Complex.ext (by simp; linarith) (by simp [him]))
    · have : w = -1 := Complex.ext (by simp; linarith) (by simp [him])
      rw [this, hm.neg_one_pow] at hwm
      norm_num at hwm
  obtain ⟨c, hc0, hc⟩ : ∃ c > 0, ∀ w ∈ S, c ≤ |w.im| := by
    rcases S.eq_empty_or_nonempty with hS | hS
    · exact ⟨1, one_pos, by simp [hS]⟩
    · obtain ⟨w0, hw0, hmin⟩ := S.exists_min_image (fun w ↦ |w.im|) hS
      exact ⟨_, hpos w0 hw0, hmin⟩
  refine ⟨min c 1, lt_min hc0 one_pos, min_le_right _ _, fun w hwm y hy ↦ ?_⟩
  by_cases hw1 : w = 1
  · rw [hw1, mul_one, ← ofReal_one, ← ofReal_add, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg (by linarith)]
    exact (min_le_right _ _).trans (by linarith)
  · have hwS : w ∈ S := mem_filter.2 ⟨(Polynomial.mem_nthRootsFinset hm0 _).2 hwm, hw1⟩
    exact (min_le_left _ _).trans ((hc w hwS).trans
      (abs_im_le_norm_one_add (norm_eq_one_of_pow_eq_one hwm hm0.ne') y))

/-! ## The partial products `Π_{j<n}(1 + (ρζ)^{aj+b})` -/

/-- The factor `1 + (ρζ)^{aj+b}`. -/
def oddRootFac (ζ : ℂ) (a b : ℕ) (ρ : ℝ) (j : ℕ) : ℂ := 1 + ((ρ : ℂ) * ζ) ^ (a * j + b)

/-- `P_n(ρ) = Π_{j<n}(1 + (ρζ)^{aj+b})`. -/
def oddRootProd (ζ : ℂ) (a b : ℕ) (ρ : ℝ) (n : ℕ) : ℂ := ∏ j ∈ range n, oddRootFac ζ a b ρ j

lemma oddRootFac_eq (ζ : ℂ) (a b : ℕ) (ρ : ℝ) (j : ℕ) :
    oddRootFac ζ a b ρ j = 1 + ((ρ ^ (a * j + b) : ℝ) : ℂ) * ζ ^ (a * j + b) := by
  rw [oddRootFac, mul_pow, ofReal_pow]

lemma oddRootProd_succ (ζ : ℂ) (a b : ℕ) (ρ : ℝ) (n : ℕ) :
    oddRootProd ζ a b ρ (n + 1) = oddRootProd ζ a b ρ n * oddRootFac ζ a b ρ n :=
  prod_range_succ _ _

section

variable {ζ : ℂ} {m : ℕ} {a b : ℕ} {c : ℝ}

lemma gap_le_norm_oddRootFac (hζ : ζ ^ m = 1)
    (hc : ∀ w : ℂ, w ^ m = 1 → ∀ y : ℝ, 0 ≤ y → c ≤ ‖1 + (y : ℂ) * w‖) {ρ : ℝ} (h0 : 0 ≤ ρ)
    (j : ℕ) : c ≤ ‖oddRootFac ζ a b ρ j‖ := by
  rw [oddRootFac_eq]
  exact hc _ (by rw [← pow_mul, mul_comm, pow_mul, hζ, one_pow]) _ (pow_nonneg h0 _)

lemma gap_pow_le_norm_prod (hζ : ζ ^ m = 1) (hc0 : 0 ≤ c)
    (hc : ∀ w : ℂ, w ^ m = 1 → ∀ y : ℝ, 0 ≤ y → c ≤ ‖1 + (y : ℂ) * w‖) {ρ : ℝ} (h0 : 0 ≤ ρ)
    (f : ℕ → ℕ) (n : ℕ) : c ^ n ≤ ‖∏ x ∈ range n, oddRootFac ζ a b ρ (f x)‖ := by
  rw [norm_prod]
  calc c ^ n = ∏ _x ∈ range n, c := by rw [prod_const, card_range]
    _ ≤ _ := prod_le_prod₀ (fun _ _ ↦ hc0) fun x _ ↦ gap_le_norm_oddRootFac hζ hc h0 (f x)

lemma oddRootProd_ne_zero (hζ : ζ ^ m = 1) (hc0 : 0 < c)
    (hc : ∀ w : ℂ, w ^ m = 1 → ∀ y : ℝ, 0 ≤ y → c ≤ ‖1 + (y : ℂ) * w‖) {ρ : ℝ} (h0 : 0 ≤ ρ)
    (n : ℕ) : oddRootProd ζ a b ρ n ≠ 0 := by
  rw [← norm_pos_iff]
  exact lt_of_lt_of_le (pow_pos hc0 n) (gap_pow_le_norm_prod hζ hc0.le hc h0 id n)

/-- A block of `m` consecutive factors: `≥ (1 + ρ^{am²i})(1 − ε)^m`, `ε = (am + b)(1 − ρ)/c`. -/
lemma norm_block_ge (hζ : IsPrimitiveRoot ζ m) (hm : Odd m) (ha : a.Coprime m) (hc0 : 0 < c)
    (hc : ∀ w : ℂ, w ^ m = 1 → ∀ y : ℝ, 0 ≤ y → c ≤ ‖1 + (y : ℂ) * w‖) {ρ : ℝ} (h0 : 0 ≤ ρ)
    (h1 : ρ ≤ 1) (hε : (a * m + b) * (1 - ρ) / c ≤ 1) (i : ℕ) :
    (1 + ρ ^ (a * m * m * i)) * (1 - (a * m + b) * (1 - ρ) / c) ^ m ≤
      ‖∏ l ∈ range m, oddRootFac ζ a b ρ (m * i + l)‖ := by
  have hζm := hζ.pow_eq_one
  set ε := (a * m + b) * (1 - ρ) / c with hεd
  set yb := ρ ^ (a * m * i) with hyb
  have hyb0 : 0 ≤ yb := pow_nonneg h0 _
  have hyb1 : yb ≤ 1 := pow_le_one₀ h0 h1
  have hw : ∀ l, ζ ^ (a * (m * i + l) + b) = ζ ^ b * (ζ ^ a) ^ l := fun l ↦ by
    rw [show a * (m * i + l) + b = m * (a * i) + (b + a * l) by ring, pow_add, pow_mul, hζm,
      one_pow, one_mul, pow_add, pow_mul]
  have hfac : ∀ l ∈ range m, ‖1 + (yb : ℂ) * ζ ^ (a * (m * i + l) + b)‖ * (1 - ε) ≤
      ‖oddRootFac ζ a b ρ (m * i + l)‖ := fun l hl ↦ by
    have hl' := mem_range.1 hl
    set w := ζ ^ (a * (m * i + l) + b)
    have hwm : w ^ m = 1 := by rw [← pow_mul, mul_comm, pow_mul, hζm, one_pow]
    have hwn : ‖w‖ = 1 := norm_eq_one_of_pow_eq_one hwm hm.pos.ne'
    set y := ρ ^ (a * (m * i + l) + b) with hy
    have hdiff : |y - yb| ≤ c * ε := by
      have hA : y = yb * ρ ^ (a * l + b) := by rw [hy, hyb, ← pow_add]; congr 1; ring
      have hb := one_add_mul_le_pow (a := ρ - 1) (by linarith) (a * l + b)
      rw [add_sub_cancel] at hb
      have hp1 : ρ ^ (a * l + b) ≤ 1 := pow_le_one₀ h0 h1
      have hal : ((a * l + b : ℕ) : ℝ) ≤ a * m + b := by
        have : a * l + b ≤ a * m + b := by gcongr
        exact_mod_cast this
      have hce : c * ε = (a * m + b) * (1 - ρ) := by rw [hεd]; field_simp
      rw [hA, hce, show yb * ρ ^ (a * l + b) - yb = -(yb * (1 - ρ ^ (a * l + b))) by ring,
        abs_neg, abs_of_nonneg (mul_nonneg hyb0 (by linarith))]
      have h1ρ : 0 ≤ 1 - ρ := by linarith
      calc yb * (1 - ρ ^ (a * l + b)) ≤ 1 * (1 - ρ ^ (a * l + b)) :=
            mul_le_mul_of_nonneg_right hyb1 (by linarith)
        _ ≤ ((a * l + b : ℕ) : ℝ) * (1 - ρ) := by linarith
        _ ≤ _ := mul_le_mul_of_nonneg_right hal h1ρ
    have hcb := hc w hwm yb hyb0
    have hε0 : 0 ≤ ε := by
      rw [hεd]; have : 0 ≤ 1 - ρ := by linarith
      positivity
    rw [oddRootFac_eq]
    have hsplit : (1 : ℂ) + (y : ℂ) * w = (1 + (yb : ℂ) * w) + ((y : ℂ) - yb) * w := by ring
    have hn : ‖((y : ℂ) - yb) * w‖ = |y - yb| := by
      rw [norm_mul, hwn, mul_one, ← ofReal_sub, Complex.norm_real, Real.norm_eq_abs]
    have h3 := norm_sub_le_norm_add (1 + (yb : ℂ) * w) (((y : ℂ) - yb) * w)
    rw [hsplit]
    have h4 : |y - yb| ≤ ‖1 + (yb : ℂ) * w‖ * ε :=
      hdiff.trans (mul_le_mul_of_nonneg_right hcb hε0)
    have h5 := norm_sub_norm_le (1 + (yb : ℂ) * w) (-(((y : ℂ) - yb) * w))
    rw [sub_neg_eq_add, norm_neg, hn] at h5
    linarith
  have hprod : ∏ l ∈ range m, (1 + (yb : ℂ) * ζ ^ (a * (m * i + l) + b)) =
      ((1 + yb ^ m : ℝ) : ℂ) := by
    have h := prod_one_add_mul_pow (hζ.pow_of_coprime a ha) hm ((yb : ℂ) * ζ ^ b)
    rw [mul_pow, ← pow_mul, mul_comm b m, pow_mul, hζm, one_pow, mul_one] at h
    push_cast
    rw [← h]
    exact prod_congr rfl fun l _ ↦ by rw [hw]; ring
  have hyp : yb ^ m = ρ ^ (a * m * m * i) := by
    rw [hyb, ← pow_mul]; congr 1; ring
  rw [norm_prod]
  calc (1 + ρ ^ (a * m * m * i)) * (1 - ε) ^ m
      = ∏ l ∈ range m, (‖1 + (yb : ℂ) * ζ ^ (a * (m * i + l) + b)‖ * (1 - ε)) := by
        rw [prod_mul_distrib, prod_const, card_range, ← norm_prod, hprod, Complex.norm_real,
          Real.norm_eq_abs, abs_of_nonneg (by positivity), hyp]
    _ ≤ _ := prod_le_prod₀ (fun l _ ↦ mul_nonneg (norm_nonneg _) (by linarith)) hfac

lemma oddRootProd_blocks (ρ : ℝ) (I : ℕ) :
    oddRootProd ζ a b ρ (m * I) = ∏ i ∈ range I, ∏ l ∈ range m, oddRootFac ζ a b ρ (m * i + l) := by
  unfold oddRootProd
  induction I with
  | zero => simp
  | succ I ih => rw [mul_add, mul_one, prod_range_add, ih, prod_range_succ]

/-- `ρ^{(mI)²} ≤ (4/7)^I Π_{i<I} (7/8)(1 + ρ^{am²i})` for `a ≤ 2`. -/
lemma pow_sq_le_blocks (ha2 : a ≤ 2) {ρ : ℝ} (h0 : 0 ≤ ρ) (h1 : ρ ≤ 1) (I : ℕ) :
    ρ ^ ((m * I) ^ 2) ≤ (4 / 7) ^ I * ∏ i ∈ range I, ((1 + ρ ^ (a * m * m * i)) * (7 / 8)) := by
  induction I with
  | zero => simp
  | succ I ih =>
    set x := ρ ^ (m * m * I) with hx
    have hx0 : 0 ≤ x := pow_nonneg h0 _
    have hx1 : x ≤ 1 := pow_le_one₀ h0 h1
    have e1 : ρ ^ ((m * (I + 1)) ^ 2) = ρ ^ ((m * I) ^ 2) * (x ^ 2 * ρ ^ (m * m)) := by
      rw [hx, ← pow_mul, ← pow_add, ← pow_add]; congr 1; ring
    have e2 : ρ ^ (a * m * m * I) = x ^ a := by rw [hx, ← pow_mul]; congr 1; ring
    have hxa : x ^ 2 ≤ x ^ a := pow_le_pow_of_le_one hx0 hx1 ha2
    have hρm : ρ ^ (m * m) ≤ 1 := pow_le_one₀ h0 h1
    have hstep : x ^ 2 * ρ ^ (m * m) ≤ 4 / 7 * ((1 + x ^ a) * (7 / 8)) := by
      have : x ^ 2 * ρ ^ (m * m) ≤ x ^ 2 := mul_le_of_le_one_right (by positivity) hρm
      nlinarith
    rw [e1, prod_range_succ, pow_succ, e2]
    have hP : 0 ≤ ∏ i ∈ range I, ((1 + ρ ^ (a * m * m * i)) * (7 / 8)) :=
      prod_nonneg fun i _ ↦ by positivity
    calc ρ ^ ((m * I) ^ 2) * (x ^ 2 * ρ ^ (m * m))
        ≤ ((4 / 7) ^ I * ∏ i ∈ range I, ((1 + ρ ^ (a * m * m * i)) * (7 / 8))) *
          (4 / 7 * ((1 + x ^ a) * (7 / 8))) :=
          mul_le_mul ih hstep (by positivity) (by positivity)
      _ = _ := by ring

/-- **Block domination**: `ρ^k c^{m+s} ≤ (4/7)^{⌊n/m⌋} |P_{n+s}(ρ)|` for `k ≥ n²` and
`1 − c/(8m(am + b + 1)) ≤ ρ ≤ 1`. -/
lemma oddRoot_dom (hζ : IsPrimitiveRoot ζ m) (hm : Odd m) (ha : a.Coprime m) (ha2 : a ≤ 2)
    (hc0 : 0 < c) (hc1 : c ≤ 1)
    (hc : ∀ w : ℂ, w ^ m = 1 → ∀ y : ℝ, 0 ≤ y → c ≤ ‖1 + (y : ℂ) * w‖) (s : ℕ) {ρ : ℝ}
    (hρ : 1 - c / (8 * m * (a * m + b + 1)) ≤ ρ) (h1 : ρ ≤ 1) {n k : ℕ} (hk : n ^ 2 ≤ k) :
    ρ ^ k * c ^ (m + s) ≤ (4 / 7) ^ (n / m) * ‖oddRootProd ζ a b ρ (n + s)‖ := by
  have hm0 := hm.pos
  have hm' : (1 : ℝ) ≤ m := by exact_mod_cast hm0
  have hζm := hζ.pow_eq_one
  have hK : (0 : ℝ) < 8 * m * (a * m + b + 1) := by positivity
  have hsmall : c / (8 * m * (a * m + b + 1)) ≤ 1 / 8 := by
    rw [div_le_iff₀ hK]
    have : (1 : ℝ) ≤ m * (a * m + b + 1) := by
      have h2 : (1 : ℝ) ≤ a * m + b + 1 := by
        have : (0 : ℝ) ≤ a * m + b := by positivity
        linarith
      nlinarith
    linarith
  have h0 : 0 ≤ ρ := by linarith
  have h1ρ : 0 ≤ 1 - ρ := by linarith
  set ε := (a * m + b) * (1 - ρ) / c with hεd
  have hε0 : 0 ≤ ε := by rw [hεd]; positivity
  have hεm : m * ε ≤ 1 / 8 := by
    have h2 : (1 - ρ) * (8 * m * (a * m + b + 1)) ≤ c := by
      rw [← le_div_iff₀ hK]; linarith
    have hab : (0 : ℝ) ≤ a * m + b := by positivity
    rw [hεd, ← mul_div_assoc, div_le_iff₀ hc0]
    nlinarith
  have hε1 : ε ≤ 1 := by nlinarith
  have hpow : 7 / 8 ≤ (1 - ε) ^ m := by
    have h := one_add_mul_le_pow (a := -ε) (by linarith) m
    have e : (1 : ℝ) + -ε = 1 - ε := by ring
    rw [e] at h
    linarith
  set I := n / m with hI
  have hnI : n + s = m * I + (n % m + s) := by
    have := Nat.div_add_mod n m
    rw [← hI] at this
    omega
  have hsplit : oddRootProd ζ a b ρ (n + s) = oddRootProd ζ a b ρ (m * I) *
      ∏ x ∈ range (n % m + s), oddRootFac ζ a b ρ (m * I + x) := by
    rw [hnI, oddRootProd, prod_range_add]; rfl
  have htail : c ^ (m + s) ≤ ‖∏ x ∈ range (n % m + s), oddRootFac ζ a b ρ (m * I + x)‖ :=
    (pow_le_pow_of_le_one hc0.le hc1 (by have := Nat.mod_lt n hm0; omega)).trans
      (gap_pow_le_norm_prod hζm hc0.le hc h0 (fun x ↦ m * I + x) _)
  have hblocks : ∏ i ∈ range I, ((1 + ρ ^ (a * m * m * i)) * (7 / 8)) ≤
      ‖oddRootProd ζ a b ρ (m * I)‖ := by
    rw [oddRootProd_blocks, norm_prod]
    refine prod_le_prod₀ (fun i _ ↦ by positivity) fun i _ ↦ ?_
    refine le_trans ?_ (norm_block_ge hζ hm ha hc0 hc h0 h1 hε1 i)
    exact mul_le_mul_of_nonneg_left hpow (by positivity)
  have hρk : ρ ^ k ≤ ρ ^ ((m * I) ^ 2) := by
    refine pow_le_pow_of_le_one h0 h1 (le_trans ?_ hk)
    exact Nat.pow_le_pow_left (Nat.mul_div_le n m) 2
  rw [hsplit, norm_mul, ← mul_assoc]
  refine mul_le_mul ?_ htail (by positivity) (by positivity)
  calc ρ ^ k ≤ ρ ^ ((m * I) ^ 2) := hρk
    _ ≤ (4 / 7) ^ I * ∏ i ∈ range I, ((1 + ρ ^ (a * m * m * i)) * (7 / 8)) :=
        pow_sq_le_blocks ha2 h0 h1 I
    _ ≤ _ := mul_le_mul_of_nonneg_left hblocks (by positivity)

end

/-! ## The derivative of `1/P_N` and the mean value inequality -/

section

variable {ζ : ℂ} {m : ℕ} {a b : ℕ} {c : ℝ}

lemma hasDerivAt_oddRootFac (ζ : ℂ) (a b : ℕ) (ρ : ℝ) (j : ℕ) :
    HasDerivAt (fun x : ℝ ↦ oddRootFac ζ a b x j)
      (((a * j + b : ℕ) : ℂ) * ((ρ : ℂ) * ζ) ^ (a * j + b - 1) * ζ) ρ := by
  have h1 : HasDerivAt (fun x : ℝ ↦ (x : ℂ) * ζ) ζ ρ := by
    simpa using (HasDerivAt.ofReal_comp (hasDerivAt_id ρ)).mul_const ζ
  exact (h1.pow (a * j + b)).const_add 1

/-- `(1/P_N)′ = (1/P_N)·ℓ` with `|ℓ| ≤ N(aN + b)/c` on `0 ≤ ρ ≤ 1`. -/
lemma hasDerivAt_inv_oddRootProd (hζ : ζ ^ m = 1) (hm0 : 0 < m) (hc0 : 0 < c)
    (hc : ∀ w : ℂ, w ^ m = 1 → ∀ y : ℝ, 0 ≤ y → c ≤ ‖1 + (y : ℂ) * w‖) {ρ : ℝ} (h0 : 0 ≤ ρ)
    (h1 : ρ ≤ 1) (N : ℕ) :
    ∃ ℓ : ℂ, ‖ℓ‖ ≤ N * (a * N + b) / c ∧
      HasDerivAt (fun x : ℝ ↦ (oddRootProd ζ a b x N)⁻¹) ((oddRootProd ζ a b ρ N)⁻¹ * ℓ) ρ := by
  have hζn : ‖ζ‖ = 1 := norm_eq_one_of_pow_eq_one hζ hm0.ne'
  induction N with
  | zero => exact ⟨0, by simp, by simpa [oddRootProd] using hasDerivAt_const ρ (1 : ℂ)⟩
  | succ N ih =>
    obtain ⟨ℓ, hℓ, hd⟩ := ih
    set B := oddRootFac ζ a b ρ N with hB
    set B' := ((a * N + b : ℕ) : ℂ) * ((ρ : ℂ) * ζ) ^ (a * N + b - 1) * ζ with hB'
    have hBc : c ≤ ‖B‖ := gap_le_norm_oddRootFac hζ hc h0 N
    have hB0 : B ≠ 0 := norm_pos_iff.1 (lt_of_lt_of_le hc0 hBc)
    have hBd := (hasDerivAt_oddRootFac ζ a b ρ N).inv hB0
    have hprod := hd.mul hBd
    have hB'n : ‖B'‖ ≤ a * N + b := by
      rw [hB', norm_mul, norm_mul, norm_pow, norm_mul, hζn, mul_one, mul_one, Complex.norm_natCast,
        Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg h0]
      have : ρ ^ (a * N + b - 1) ≤ 1 := pow_le_one₀ h0 h1
      push_cast
      exact mul_le_of_le_one_right (by positivity) this
    refine ⟨ℓ - B' / B, ?_, ?_⟩
    · have h2 : ‖B' / B‖ ≤ (a * N + b) / c := by
        rw [norm_div]
        exact div_le_div₀ (by positivity) hB'n hc0 hBc
      have h3 : (N : ℝ) * (a * N + b) / c + (a * N + b) / c ≤
          ((N + 1 : ℕ) : ℝ) * (a * ((N + 1 : ℕ) : ℝ) + b) / c := by
        rw [← add_div]
        refine div_le_div_of_nonneg_right ?_ hc0.le
        push_cast
        have : (0 : ℝ) ≤ a * (N + 1) := by positivity
        nlinarith
      exact (norm_sub_le _ _).trans ((add_le_add hℓ h2).trans h3)
    · have hfun : (fun x : ℝ ↦ (oddRootProd ζ a b x (N + 1))⁻¹) =
          fun x ↦ (oddRootProd ζ a b x N)⁻¹ * (oddRootFac ζ a b x N)⁻¹ := by
        funext x; rw [oddRootProd_succ, mul_inv]
      rw [hfun, oddRootProd_succ, mul_inv]
      convert hprod using 1
      simp only [Pi.inv_apply]
      rw [← hB, ← hB']
      field_simp
      ring

/-- The mean value inequality for one term `d ρ^e/P_{n+s}(ρ)`, `e ≥ n²`. -/
lemma norm_term_sub_le (hζ : IsPrimitiveRoot ζ m) (hm : Odd m) (ha : a.Coprime m) (ha2 : a ≤ 2)
    (hc0 : 0 < c) (hc1 : c ≤ 1)
    (hc : ∀ w : ℂ, w ^ m = 1 → ∀ y : ℝ, 0 ≤ y → c ≤ ‖1 + (y : ℂ) * w‖) (s : ℕ) {ρ₀ : ℝ}
    (hρ₀ : 1 - c / (8 * m * (a * m + b + 1)) ≤ ρ₀) (hρ₀0 : 0 < ρ₀) {ρ : ℝ} (hρ : ρ₀ ≤ ρ)
    (h1 : ρ ≤ 1) {d : ℂ} (hd : ‖d‖ ≤ 1) {n e : ℕ} (he : n ^ 2 ≤ e) :
    ‖d * (ρ : ℂ) ^ e / oddRootProd ζ a b ρ (n + s) -
        d * ((1 : ℝ) : ℂ) ^ e / oddRootProd ζ a b 1 (n + s)‖ ≤
      (4 / 7) ^ (n / m) / c ^ (m + s) *
        (e / ρ₀ + ((n + s : ℕ) : ℝ) * (a * ((n + s : ℕ) : ℝ) + b) / c) * (1 - ρ) := by
  have hm0 := hm.pos
  have hζm := hζ.pow_eq_one
  set N := n + s with hN
  set g : ℝ → ℂ := fun x ↦ d * (x : ℂ) ^ e * (oddRootProd ζ a b x N)⁻¹ with hg
  set Dn := (4 / 7 : ℝ) ^ (n / m) / c ^ (m + s) with hDn
  set L := (N : ℝ) * (a * (N : ℝ) + b) / c with hL
  have hL0 : 0 ≤ L := by rw [hL]; positivity
  have key : ∀ x ∈ Set.Icc ρ₀ 1, ∃ g' : ℂ, HasDerivAt g g' x ∧ ‖g'‖ ≤ Dn * (e / ρ₀ + L) := by
    intro x hx
    have hx0 : 0 ≤ x := hρ₀0.le.trans hx.1
    obtain ⟨ℓ, hℓ, hdP⟩ := hasDerivAt_inv_oddRootProd (a := a) (b := b) hζm hm0 hc0 hc hx0 hx.2 N
    have h1' : HasDerivAt (fun y : ℝ ↦ (y : ℂ) ^ e) ((e : ℂ) * (x : ℂ) ^ (e - 1) * 1) x :=
      (HasDerivAt.ofReal_comp (hasDerivAt_id x)).pow e
    have hgd := ((h1'.const_mul d).mul hdP)
    refine ⟨_, hgd, ?_⟩
    set P := oddRootProd ζ a b x N
    have hP0 : P ≠ 0 := oddRootProd_ne_zero hζm hc0 hc hx0 N
    have hdom := oddRoot_dom hζ hm ha ha2 hc0 hc1 hc s (hρ₀.trans hx.1) hx.2 he
    have hQ : x ^ e * ‖P⁻¹‖ ≤ Dn := by
      rw [norm_inv, hDn, ← div_eq_mul_inv, div_le_div_iff₀ (norm_pos_iff.2 hP0) (pow_pos hc0 _)]
      exact hdom
    have hQ0 : 0 ≤ x ^ e * ‖P⁻¹‖ := by positivity
    have hxe : (e : ℝ) * x ^ (e - 1) ≤ e / ρ₀ * x ^ e := by
      rcases Nat.eq_zero_or_pos e with h | h
      · simp [h]
      · have : x ^ e = x ^ (e - 1) * x := by rw [← pow_succ, Nat.sub_add_cancel h]
        rw [this, div_mul_eq_mul_div, le_div_iff₀ hρ₀0]
        have hp : 0 ≤ (e : ℝ) * x ^ (e - 1) := by positivity
        nlinarith [hx.1]
    have hn1 : ‖d * ((e : ℂ) * (x : ℂ) ^ (e - 1) * 1) * P⁻¹‖ ≤ e / ρ₀ * (x ^ e * ‖P⁻¹‖) := by
      rw [norm_mul, norm_mul, mul_one, norm_mul, norm_pow, Complex.norm_natCast,
        Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hx0]
      calc ‖d‖ * ((e : ℝ) * x ^ (e - 1)) * ‖P⁻¹‖ ≤ 1 * (e / ρ₀ * x ^ e) * ‖P⁻¹‖ := by
            gcongr
        _ = _ := by ring
    have hn2 : ‖d * (x : ℂ) ^ e * (P⁻¹ * ℓ)‖ ≤ x ^ e * ‖P⁻¹‖ * L := by
      rw [norm_mul, norm_mul, norm_mul, norm_pow, Complex.norm_real, Real.norm_eq_abs,
        abs_of_nonneg hx0]
      calc ‖d‖ * x ^ e * (‖P⁻¹‖ * ‖ℓ‖) ≤ 1 * x ^ e * (‖P⁻¹‖ * L) := by gcongr
        _ = _ := by ring
    refine (norm_add_le _ _).trans ((add_le_add hn1 hn2).trans ?_)
    have : 0 ≤ (e : ℝ) / ρ₀ + L := by positivity
    nlinarith
  have hdiff : ∀ x ∈ Set.Icc ρ₀ 1, DifferentiableAt ℝ g x := fun x hx ↦ by
    obtain ⟨g', hg', -⟩ := key x hx
    exact hg'.differentiableAt
  have hbound : ∀ x ∈ Set.Icc ρ₀ 1, ‖deriv g x‖ ≤ Dn * (e / ρ₀ + L) := fun x hx ↦ by
    obtain ⟨g', hg', hb⟩ := key x hx
    rwa [hg'.deriv]
  have hmv := Convex.norm_image_sub_le_of_norm_deriv_le hdiff hbound (convex_Icc ρ₀ 1)
    (Set.mem_Icc.2 ⟨hρ, h1⟩) (Set.mem_Icc.2 ⟨hρ.trans h1, le_rfl⟩)
  have e1 : ∀ x : ℝ, d * (x : ℂ) ^ e / oddRootProd ζ a b x N = g x := fun x ↦ by
    rw [hg, div_eq_mul_inv]
  rw [e1, e1, norm_sub_rev]
  refine hmv.trans (le_of_eq ?_)
  rw [Real.norm_eq_abs, abs_of_nonneg (by linarith)]

/-- **Radial continuity at a root of unity of odd order, with rate.** For a primitive `m`-th
root of unity `ζ`, `m` odd, `a ≤ 2` coprime to `m`, `‖d_n‖ ≤ 1` and `n² ≤ e_n ≤ E(n + 1)²`, the
series `G(ρ) = Σ_n d_n ρ^{e_n}/P_{n+s}(ρ)`, `P_N(ρ) = Π_{j<N}(1 + (ρζ)^{aj+b})`, converges
absolutely for `ρ₀ ≤ ρ ≤ 1`, and `‖G(ρ) − G(1)‖ ≤ C(1 − ρ)` there. -/
theorem oddRoot_radial (hζ : IsPrimitiveRoot ζ m) (hm : Odd m) (ha : a.Coprime m) (ha2 : a ≤ 2)
    (b s : ℕ) {d : ℕ → ℂ} (hd : ∀ n, ‖d n‖ ≤ 1) {e : ℕ → ℕ} (he : ∀ n, n ^ 2 ≤ e n) {E : ℕ}
    (heE : ∀ n, e n ≤ E * (n + 1) ^ 2) :
    ∃ C ρ₀ : ℝ, 0 < ρ₀ ∧ ρ₀ < 1 ∧ ∀ ρ : ℝ, ρ₀ ≤ ρ → ρ ≤ 1 →
      Summable (fun n ↦ ‖d n * (ρ : ℂ) ^ e n / oddRootProd ζ a b ρ (n + s)‖) ∧
      ‖∑' n, d n * (ρ : ℂ) ^ e n / oddRootProd ζ a b ρ (n + s) -
        ∑' n, d n * ((1 : ℝ) : ℂ) ^ e n / oddRootProd ζ a b 1 (n + s)‖ ≤ C * (1 - ρ) := by
  have hm0 := hm.pos
  have hm' : (1 : ℝ) ≤ m := by exact_mod_cast hm0
  have hζm := hζ.pow_eq_one
  obtain ⟨c, hc0, hc1, hc⟩ := exists_gap_one_add hm
  set ρ₀ := 1 - c / (8 * m * (a * m + b + 1)) with hρ₀
  have hK : (0 : ℝ) < 8 * m * (a * m + b + 1) := by positivity
  have hsmall : c / (8 * m * (a * m + b + 1)) ≤ 1 / 8 := by
    rw [div_le_iff₀ hK]
    have h2 : (1 : ℝ) ≤ a * m + b + 1 := by
      have : (0 : ℝ) ≤ a * m + b := by positivity
      linarith
    nlinarith
  have hρ₀0 : 0 < ρ₀ := by rw [hρ₀]; linarith
  have hρ₀1 : ρ₀ < 1 := by rw [hρ₀]; linarith [div_pos hc0 hK]
  obtain ⟨r, hr0, hr1, hr⟩ := exists_geom_bound_pow_div (x := 4 / 7) (by norm_num)
    (by norm_num) hm0
  set B : ℕ → ℝ := fun n ↦ (4 / 7) ^ (n / m) / c ^ (m + s) *
    (e n / ρ₀ + ((n + s : ℕ) : ℝ) * (a * ((n + s : ℕ) : ℝ) + b) / c) with hB
  have hB0 : ∀ n, 0 ≤ B n := fun n ↦ by rw [hB]; positivity
  set K := (4 / 7 : ℝ)⁻¹ / c ^ (m + s) * (E / ρ₀ + (a + b) * (s + 1) ^ 2 / c) * r⁻¹ with hKd
  have hBle : ∀ n, B n ≤ K * (((n + 1 : ℕ) : ℝ) ^ 2 * r ^ (n + 1)) := fun n ↦ by
    have h1 : (e n : ℝ) ≤ E * ((n + 1 : ℕ) : ℝ) ^ 2 := by exact_mod_cast heE n
    have hN : ((n + s : ℕ) : ℝ) ≤ (s + 1) * ((n + 1 : ℕ) : ℝ) := by
      push_cast
      have : (0 : ℝ) ≤ s * n := by positivity
      linarith
    have hN1 : (1 : ℝ) ≤ (s + 1) * ((n + 1 : ℕ) : ℝ) := by
      push_cast
      have : (0 : ℝ) ≤ s * n + s + n := by positivity
      linarith
    have hN0 : (0 : ℝ) ≤ ((n + s : ℕ) : ℝ) := Nat.cast_nonneg _
    have h2 : ((n + s : ℕ) : ℝ) * (a * ((n + s : ℕ) : ℝ) + b) ≤
        (a + b) * (s + 1) ^ 2 * ((n + 1 : ℕ) : ℝ) ^ 2 := by
      have ha0 : (0 : ℝ) ≤ a := Nat.cast_nonneg _
      have hb0 : (0 : ℝ) ≤ b := Nat.cast_nonneg _
      have h3 : a * ((n + s : ℕ) : ℝ) + b ≤ (a + b) * ((s + 1) * ((n + 1 : ℕ) : ℝ)) := by
        nlinarith
      calc ((n + s : ℕ) : ℝ) * (a * ((n + s : ℕ) : ℝ) + b)
          ≤ ((s + 1) * ((n + 1 : ℕ) : ℝ)) * ((a + b) * ((s + 1) * ((n + 1 : ℕ) : ℝ))) :=
            mul_le_mul hN h3 (by positivity) (by positivity)
        _ = _ := by ring
    have h4 : (e n : ℝ) / ρ₀ + ((n + s : ℕ) : ℝ) * (a * ((n + s : ℕ) : ℝ) + b) / c ≤
        (E / ρ₀ + (a + b) * (s + 1) ^ 2 / c) * ((n + 1 : ℕ) : ℝ) ^ 2 := by
      rw [add_mul, div_mul_eq_mul_div, div_mul_eq_mul_div]
      exact add_le_add (div_le_div_of_nonneg_right h1 hρ₀0.le)
        (div_le_div_of_nonneg_right h2 hc0.le)
    rw [hB, hKd]
    calc (4 / 7 : ℝ) ^ (n / m) / c ^ (m + s) *
          (e n / ρ₀ + ((n + s : ℕ) : ℝ) * (a * ((n + s : ℕ) : ℝ) + b) / c)
        ≤ ((4 / 7 : ℝ)⁻¹ * r ^ n) / c ^ (m + s) *
          ((E / ρ₀ + (a + b) * (s + 1) ^ 2 / c) * ((n + 1 : ℕ) : ℝ) ^ 2) := by
          gcongr
          exact hr n
      _ = _ := by rw [pow_succ]; field_simp; ring
  have hBs : Summable B := by
    have h := (summable_nat_add_iff 1).2
      (summable_pow_mul_geometric_of_norm_lt_one 2 (r := r)
        (by rwa [Real.norm_eq_abs, abs_of_pos hr0]))
    exact (h.mul_left K).of_nonneg_of_le hB0 hBle
  refine ⟨∑' n, B n, ρ₀, hρ₀0, hρ₀1, fun ρ hρ h1 ↦ ?_⟩
  have h0 : 0 ≤ ρ := hρ₀0.le.trans hρ
  have hsum : ∀ x : ℝ, ρ₀ ≤ x → x ≤ 1 →
      Summable (fun n ↦ ‖d n * (x : ℂ) ^ e n / oddRootProd ζ a b x (n + s)‖) := by
    intro x hx hx1
    have hx0 : 0 ≤ x := hρ₀0.le.trans hx
    refine ((summable_pow_natDiv (x := 4 / 7) (by norm_num) (by norm_num) hm0).mul_right
      (c ^ (m + s))⁻¹).of_nonneg_of_le (fun n ↦ norm_nonneg _) fun n ↦ ?_
    have hP0 := oddRootProd_ne_zero (a := a) (b := b) hζm hc0 hc hx0 (n + s)
    have hdom := oddRoot_dom hζ hm ha ha2 hc0 hc1 hc s hx hx1 (he n)
    rw [norm_div, norm_mul, norm_pow, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hx0,
      ← div_eq_mul_inv, div_le_div_iff₀ (norm_pos_iff.2 hP0) (pow_pos hc0 _)]
    calc ‖d n‖ * x ^ e n * c ^ (m + s) ≤ 1 * x ^ e n * c ^ (m + s) := by
          gcongr
          exact hd n
      _ ≤ _ := by rw [one_mul]; exact hdom
  refine ⟨hsum ρ hρ h1, ?_⟩
  have hsρ := (hsum ρ hρ h1).of_norm
  have hs1 := (hsum 1 hρ₀1.le le_rfl).of_norm
  rw [← (hsρ.hasSum.sub hs1.hasSum).tsum_eq]
  have hterm : ∀ n, ‖d n * (ρ : ℂ) ^ e n / oddRootProd ζ a b ρ (n + s) -
      d n * ((1 : ℝ) : ℂ) ^ e n / oddRootProd ζ a b 1 (n + s)‖ ≤ B n * (1 - ρ) := fun n ↦
    norm_term_sub_le hζ hm ha ha2 hc0 hc1 hc s le_rfl hρ₀0 hρ h1 (hd n) (he n)
  have hBρ := hBs.mul_right (1 - ρ)
  calc _ ≤ ∑' n, B n * (1 - ρ) := tsum_of_norm_bounded hBρ.hasSum hterm
    _ = _ := tsum_mul_right

end

end

end QSeries.Analytic
