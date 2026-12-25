module

public import QSeries.Analytic.RadialBlocks
public import QSeries.Analytic.RealBounds
public import RogersRamanujan.NumberTheory.QTheory.Defs
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Algebra.Order.Field.GeomSum
import Mathlib.Tactic

/-!
# `(p; p²)ₙ` near a root of unity of odd order

Let `h` be odd, `ζ` a primitive `h`-th root of unity and `p = ζe^{−τ}` with `Re τ > 0`,
`|Im τ| ≤ K|τ|²` and `τ` small. Then `(p; p²)ₙ = O(|τ|)` uniformly in `n ≥ (h + 1)/2`
(`norm_qPochhammer_near_oddRoot_le`).

The proof groups the factors `1 − p^{2j+1}` in blocks of `h`. Since `m ↦ 2m + 1` is a bijection
modulo `h`, `Π_{m<h}(1 − ζ^{2m+1}V) = 1 − V^h` (`prod_one_sub_pow_two_mul_add_one_mul`), and the
`i`-th block is `Π_{m<h}(1 − p^{2m+1}V_i)`, `V_i = p^{2hi}`, which differs from `1 − V_i^h` by
`O(|τ||V_i|)`. The block `i = 0` is `O(|τ|)`; for `i ≥ 1`,
`|1 − V_i^h| ≤ 1 + e^{−Re s}|Im s|` (`s = 2h²iτ`), and the excesses over `1` sum to `O(1)`.

Source: Lemma P353 (a) of addendum v260 of the mock theta census; the proof here compares each
block with `1 − V_i^h` as a polynomial in `V_i` (no logarithms and no lower bound for
`|1 − ωu|`), and needs no splitting into near and far blocks.
-/

@[expose] public section

open Finset Complex
open scoped QTheory

noncomputable section

namespace QSeries.Analytic

/-- `Π_{m<h}(1 − ζ^{2m+1}V) = 1 − V^h` for a primitive `h`-th root of unity `ζ`, `h` odd. -/
theorem prod_one_sub_pow_two_mul_add_one_mul {h : ℕ} {ζ : ℂ} (hζ : IsPrimitiveRoot ζ h)
    (hodd : Odd h) (V : ℂ) : ∏ m ∈ range h, (1 - ζ ^ (2 * m + 1) * V) = 1 - V ^ h := by
  have hh : 0 < h := hodd.pos
  have h2 : IsPrimitiveRoot (ζ ^ 2) h := hζ.pow_of_coprime 2 (Nat.coprime_two_left.2 hodd)
  have hz : ζ ≠ 0 := hζ.ne_zero hh.ne'
  have hinj : Set.InjOn (fun m : ℕ ↦ ζ ^ (2 * m + 1)) (range h) := by
    intro i hi j hj hij
    simp only [coe_range, Set.mem_Iio] at hi hj
    have hij' : ζ ^ (2 * i) * ζ = ζ ^ (2 * j) * ζ := by simpa [pow_succ] using hij
    have : (ζ ^ 2) ^ i = (ζ ^ 2) ^ j := by
      rw [← pow_mul, ← pow_mul]; exact mul_right_cancel₀ hz hij'
    exact h2.pow_inj hi hj this
  have himg : (range h).image (fun m : ℕ ↦ ζ ^ (2 * m + 1)) =
      Polynomial.nthRootsFinset h (1 : ℂ) := by
    refine eq_of_subset_of_card_le ?_ ?_
    · intro μ hμ
      obtain ⟨j, -, rfl⟩ := mem_image.1 hμ
      rw [Polynomial.mem_nthRootsFinset hh, ← pow_mul, mul_comm, pow_mul, hζ.pow_eq_one,
        one_pow]
    · rw [card_image_of_injOn hinj, card_range, hζ.card_nthRootsFinset]
  have key := hζ.pow_sub_pow_eq_prod_sub_mul (1 : ℂ) V hh
  rw [one_pow, ← himg, prod_image hinj] at key
  exact key.symm

/-- `(p; p²)ₙ = Π_{j<n}(1 − p^{2j+1})`. -/
theorem qPochhammer_self_sq_eq_prod (p : ℂ) (n : ℕ) :
    (p; p ^ 2)_n = ∏ j ∈ range n, (1 - p ^ (2 * j + 1)) := by
  rw [qPochhammer]
  refine prod_congr rfl fun j _ ↦ ?_
  ring

/-- A product over `range (hN + r)` as `N` blocks of length `h` and a remainder. -/
theorem prod_range_mul_add_eq_prod_blocks (f : ℕ → ℂ) (h N r : ℕ) :
    ∏ j ∈ range (h * N + r), f j =
      (∏ i ∈ range N, ∏ m ∈ range h, f (h * i + m)) * ∏ m ∈ range r, f (h * N + m) := by
  rw [prod_range_add]
  congr 1
  induction N with
  | zero => simp
  | succ N ih => rw [mul_add, mul_one, prod_range_add, ih, prod_range_succ]

/-- `|1 − e^{−s}| ≤ 1 + e^{−Re s}|Im s|` for `Re s ≥ 0`. -/
theorem norm_one_sub_exp_neg_le_one_add {s : ℂ} (hs : 0 ≤ s.re) :
    ‖1 - cexp (-s)‖ ≤ 1 + Real.exp (-s.re) * |s.im| := by
  have e : 1 - cexp (-s) = (1 - (Real.exp (-s.re) : ℂ)) +
      (Real.exp (-s.re) : ℂ) * (1 - cexp (I * ((-s.im : ℝ) : ℂ))) := by
    have : cexp (-s) = (Real.exp (-s.re) : ℂ) * cexp (I * ((-s.im : ℝ) : ℂ)) := by
      rw [ofReal_exp, ← Complex.exp_add]
      congr 1
      apply Complex.ext <;> simp
    rw [this]; ring
  rw [e]
  have h1 : ‖(1 : ℂ) - (Real.exp (-s.re) : ℂ)‖ = 1 - Real.exp (-s.re) := by
    rw [← ofReal_one, ← ofReal_sub, Complex.norm_real, Real.norm_of_nonneg]
    have := Real.exp_le_one_iff.2 (by linarith : -s.re ≤ 0); linarith
  have h2 : ‖(1 : ℂ) - cexp (I * ((-s.im : ℝ) : ℂ))‖ ≤ |s.im| := by
    rw [norm_sub_rev]
    have := Real.norm_exp_I_mul_ofReal_sub_one_le (x := -s.im)
    rwa [Real.norm_eq_abs, abs_neg] at this
  calc _ ≤ ‖(1 : ℂ) - (Real.exp (-s.re) : ℂ)‖ +
        ‖(Real.exp (-s.re) : ℂ)‖ * ‖(1 : ℂ) - cexp (I * ((-s.im : ℝ) : ℂ))‖ := by
        refine (norm_add_le _ _).trans ?_; rw [norm_mul]
    _ ≤ (1 - Real.exp (-s.re)) + Real.exp (-s.re) * |s.im| := by
        rw [h1, Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le]; gcongr
    _ ≤ _ := by linarith [Real.exp_pos (-s.re)]

/-- `x e^{−x} ≤ 2e^{−x/2}`. -/
theorem mul_exp_neg_le_two_mul_exp_neg_half (x : ℝ) :
    x * Real.exp (-x) ≤ 2 * Real.exp (-(x / 2)) := by
  have h1 := Real.add_one_le_exp (x / 2)
  have h2 : Real.exp (-x) = Real.exp (-(x / 2)) * Real.exp (-(x / 2)) := by
    rw [← Real.exp_add]; ring_nf
  have h3 : Real.exp (x / 2) * Real.exp (-(x / 2)) = 1 := by rw [← Real.exp_add]; simp
  have h4 := Real.exp_pos (-(x / 2))
  rw [h2]
  nlinarith [mul_le_mul_of_nonneg_right h1 (le_of_lt (mul_pos h4 h4))]

/-- `Σ_{i<N} e^{−iρ} ≤ 1 + 1/ρ` for `ρ > 0`. -/
theorem sum_range_exp_neg_pow_le {ρ : ℝ} (hρ : 0 < ρ) (N : ℕ) :
    ∑ i ∈ range N, Real.exp (-ρ) ^ i ≤ 1 + 1 / ρ := by
  have hw1 : Real.exp (-ρ) < 1 := Real.exp_lt_one_iff.2 (by linarith)
  rw [range_eq_Ico]
  calc _ ≤ Real.exp (-ρ) ^ 0 / (1 - Real.exp (-ρ)) :=
        geom_sum_Ico_le_of_lt_one (Real.exp_pos _).le hw1
    _ = 1 / (1 - Real.exp (-ρ)) := by rw [pow_zero]
    _ ≤ _ := one_div_one_sub_exp_neg_le hρ

/-- If `|Im τ| ≤ K|τ|²` and `|τ| ≤ 1/(2K + 1)`, then `|τ| ≤ 2|Re τ|`. -/
theorem norm_le_two_mul_abs_re_of_abs_im_le {K : ℝ} (hK : 0 ≤ K) {τ : ℂ}
    (him : |τ.im| ≤ K * ‖τ‖ ^ 2) (ht : ‖τ‖ ≤ 1 / (2 * K + 1)) : ‖τ‖ ≤ 2 * |τ.re| := by
  have hKt : K * ‖τ‖ ≤ 1 / 2 := by
    have h0 := norm_nonneg τ
    have : (2 * K + 1) * ‖τ‖ ≤ 1 := by
      rw [le_div_iff₀ (by positivity)] at ht; linarith
    nlinarith
  have h1 : |τ.im| ≤ ‖τ‖ / 2 := by
    calc |τ.im| ≤ K * ‖τ‖ ^ 2 := him
      _ = (K * ‖τ‖) * ‖τ‖ := by ring
      _ ≤ 1 / 2 * ‖τ‖ := by gcongr
      _ = ‖τ‖ / 2 := by ring
  have := Complex.norm_le_abs_re_add_abs_im τ
  linarith

/-! ### The blocks -/

section Blocks

variable {h : ℕ} {ζ τ p : ℂ}

/-- A partial block is at most `2^r` in modulus. -/
theorem norm_prod_one_sub_pow_mul_le (hp1 : ‖p‖ ≤ 1) {V : ℂ} (hV : ‖V‖ ≤ 1) (r : ℕ) :
    ‖∏ m ∈ range r, (1 - p ^ (2 * m + 1) * V)‖ ≤ 2 ^ r := by
  rw [norm_prod]
  calc ∏ m ∈ range r, ‖1 - p ^ (2 * m + 1) * V‖ ≤ ∏ _m ∈ range r, (2 : ℝ) := by
        refine prod_le_prod₀ (fun _ _ ↦ norm_nonneg _) fun m _ ↦ ?_
        calc ‖1 - p ^ (2 * m + 1) * V‖ ≤ ‖(1 : ℂ)‖ + ‖p ^ (2 * m + 1) * V‖ := norm_sub_le _ _
          _ ≤ 1 + 1 * 1 := by
              rw [norm_one, norm_mul, norm_pow]
              gcongr
              exact pow_le_one₀ (norm_nonneg _) hp1
          _ = 2 := by norm_num
    _ = 2 ^ r := by simp

/-- A partial block at `p = ζe^{−τ}` differs from the one at `τ = 0` by at most
`4h²2^h|τ||V|`, if `2h|τ| ≤ 1`. -/
theorem norm_prod_one_sub_pow_mul_sub_le (hζn : ‖ζ‖ = 1) (hp : p = ζ * cexp (-τ))
    (hp1 : ‖p‖ ≤ 1) (ht : 2 * h * ‖τ‖ ≤ 1) {V : ℂ} (hV : ‖V‖ ≤ 1) {r : ℕ} (hr : r ≤ h) :
    ‖∏ m ∈ range r, (1 - p ^ (2 * m + 1) * V) - ∏ m ∈ range r, (1 - ζ ^ (2 * m + 1) * V)‖ ≤
      4 * h ^ 2 * 2 ^ h * ‖τ‖ * ‖V‖ := by
  have hfac : ∀ c : ℂ, ‖c‖ ≤ 1 → ‖1 - c * V‖ ≤ 2 := by
    intro c hc
    calc ‖1 - c * V‖ ≤ ‖(1 : ℂ)‖ + ‖c * V‖ := norm_sub_le _ _
      _ ≤ 1 + 1 * 1 := by rw [norm_one, norm_mul]; gcongr
      _ = 2 := by norm_num
  have hpm : ∀ m, ‖p ^ m‖ ≤ 1 := fun m ↦ by rw [norm_pow]; exact pow_le_one₀ (norm_nonneg _) hp1
  have hζm : ∀ m, ‖ζ ^ m‖ ≤ 1 := fun m ↦ by rw [norm_pow, hζn, one_pow]
  have hdiff : ∀ m < r, ‖(1 - p ^ (2 * m + 1) * V) - (1 - ζ ^ (2 * m + 1) * V)‖ ≤
      4 * h * ‖τ‖ * ‖V‖ := by
    intro m hm
    have e : (1 - p ^ (2 * m + 1) * V) - (1 - ζ ^ (2 * m + 1) * V) =
        -(ζ ^ (2 * m + 1) * (cexp (-(((2 * m + 1 : ℕ) : ℂ) * τ)) - 1) * V) := by
      rw [hp, mul_pow, ← Complex.exp_nat_mul]; ring_nf
    have hm' : ((2 * m + 1 : ℕ) : ℝ) ≤ 2 * h := by
      have : 2 * m + 1 ≤ 2 * h := by omega
      exact_mod_cast this
    have hs : ‖-(((2 * m + 1 : ℕ) : ℂ) * τ)‖ = ((2 * m + 1 : ℕ) : ℝ) * ‖τ‖ := by
      rw [norm_neg, norm_mul, Complex.norm_natCast]
    have hs1 : ‖-(((2 * m + 1 : ℕ) : ℂ) * τ)‖ ≤ 1 := by
      rw [hs]; nlinarith [norm_nonneg τ]
    rw [e, norm_neg, norm_mul, norm_mul, norm_pow, hζn, one_pow, one_mul]
    calc ‖cexp (-(((2 * m + 1 : ℕ) : ℂ) * τ)) - 1‖ * ‖V‖ ≤
          2 * (((2 * m + 1 : ℕ) : ℝ) * ‖τ‖) * ‖V‖ := by
          gcongr; rw [← hs]; exact Complex.norm_exp_sub_one_le hs1
      _ ≤ 2 * (2 * h * ‖τ‖) * ‖V‖ := by gcongr
      _ = 4 * h * ‖τ‖ * ‖V‖ := by ring
  have h2r : (2 : ℝ) ^ r ≤ 2 ^ h := pow_le_pow_right₀ (by norm_num) hr
  have hrh : (r : ℝ) ≤ h := by exact_mod_cast hr
  have hS : ∑ m ∈ range r, ‖(1 - p ^ (2 * m + 1) * V) - (1 - ζ ^ (2 * m + 1) * V)‖ ≤
      h * (4 * h * ‖τ‖ * ‖V‖) := by
    calc _ ≤ ∑ _m ∈ range r, 4 * h * ‖τ‖ * ‖V‖ :=
          sum_le_sum fun m hm ↦ hdiff m (mem_range.1 hm)
      _ = r * (4 * h * ‖τ‖ * ‖V‖) := by rw [sum_const, card_range, nsmul_eq_mul]
      _ ≤ h * (4 * h * ‖τ‖ * ‖V‖) := by gcongr
  calc _ ≤ 2 ^ r * ∑ m ∈ range r, ‖(1 - p ^ (2 * m + 1) * V) - (1 - ζ ^ (2 * m + 1) * V)‖ :=
        norm_prod_sub_prod_le_two_pow _ _ r (fun m _ ↦ hfac _ (hpm _))
          (fun m _ ↦ hfac _ (hζm _))
    _ ≤ 2 ^ h * (h * (4 * h * ‖τ‖ * ‖V‖)) :=
        mul_le_mul h2r hS (sum_nonneg fun _ _ ↦ norm_nonneg _) (by positivity)
    _ = _ := by ring

/-- The `i`-th block `Π_{m<h}(1 − p^{2m+1}p^{2hi})` is at most `1 + (4K + D)|τ|e^{−iρ}`,
`D = 4h²2^h`, `ρ = Re τ`, if `|Im τ| ≤ K|τ|²`, `|τ| ≤ 2ρ` and `2h|τ| ≤ 1`. -/
theorem norm_block_near_oddRoot_le (hζ : IsPrimitiveRoot ζ h) (hodd : Odd h) {K : ℝ}
    (hK : 0 ≤ K) (hp : p = ζ * cexp (-τ)) (hre : 0 < τ.re) (him : |τ.im| ≤ K * ‖τ‖ ^ 2)
    (htρ : ‖τ‖ ≤ 2 * τ.re) (ht : 2 * h * ‖τ‖ ≤ 1) (i : ℕ) :
    ‖∏ m ∈ range h, (1 - p ^ (2 * m + 1) * p ^ (2 * h * i))‖ ≤
      1 + (4 * K + 4 * h ^ 2 * 2 ^ h) * ‖τ‖ * Real.exp (-τ.re) ^ i := by
  have hh : 0 < h := hodd.pos
  have hζn : ‖ζ‖ = 1 := hζ.norm'_eq_one hh.ne'
  set ρ := τ.re with hρdef
  set t := ‖τ‖ with htdef
  set w := Real.exp (-ρ) with hwdef
  set D : ℝ := 4 * h ^ 2 * 2 ^ h with hD
  have hw0 : 0 < w := Real.exp_pos _
  have hw1 : w ≤ 1 := Real.exp_le_one_iff.2 (by linarith)
  have hpn : ‖p‖ = w := by rw [hp, norm_mul, hζn, one_mul, Complex.norm_exp, neg_re]
  have hVn : ‖p ^ (2 * h * i)‖ = w ^ (2 * h * i) := by rw [norm_pow, hpn]
  have hV1 : ‖p ^ (2 * h * i)‖ ≤ 1 := by rw [hVn]; exact pow_le_one₀ hw0.le hw1
  have h1 := norm_prod_one_sub_pow_mul_sub_le hζn hp (hpn.le.trans hw1) ht hV1 le_rfl
  rw [prod_one_sub_pow_two_mul_add_one_mul hζ hodd] at h1
  set Q := ∏ m ∈ range h, (1 - p ^ (2 * m + 1) * p ^ (2 * h * i))
  have h2 : ‖Q‖ ≤ ‖1 - (p ^ (2 * h * i)) ^ h‖ + D * t * ‖p ^ (2 * h * i)‖ := by
    have := norm_sub_norm_le Q (1 - (p ^ (2 * h * i)) ^ h)
    linarith
  -- `V^h = e^{−s}`, `s = 2h²iτ`
  set c : ℕ := 2 * h * i * h with hc
  have hVh : (p ^ (2 * h * i)) ^ h = cexp (-((c : ℂ) * τ)) := by
    rw [← pow_mul, hp, mul_pow, ← Complex.exp_nat_mul, hc]
    have : ζ ^ (2 * h * i * h) = 1 := by
      rw [show 2 * h * i * h = h * (2 * h * i) by ring, pow_mul, hζ.pow_eq_one, one_pow]
    rw [this, one_mul]
    congr 1
    ring
  have hsre : ((c : ℂ) * τ).re = c * ρ := by simp [hρdef]
  have hsim : ((c : ℂ) * τ).im = c * τ.im := by simp
  have hc0 : (0 : ℝ) ≤ c := Nat.cast_nonneg _
  have h3 := norm_one_sub_exp_neg_le_one_add (s := (c : ℂ) * τ) (by rw [hsre]; positivity)
  rw [hsre, hsim, abs_mul, abs_of_nonneg hc0] at h3
  -- `e^{−cρ}c|Im τ| ≤ 4Kt·wⁱ`
  have h4 : Real.exp (-(c * ρ)) * (c * |τ.im|) ≤ 4 * K * t * w ^ i := by
    have hi1 : (i : ℝ) * ρ ≤ c * ρ / 2 := by
      have : (2 * i : ℝ) ≤ c := by
        rw [hc]; push_cast
        have hh1 : (1 : ℝ) ≤ h := by exact_mod_cast hh
        have : (1 : ℝ) ≤ h * h := by nlinarith
        nlinarith [(Nat.cast_nonneg i : (0 : ℝ) ≤ i)]
      nlinarith
    have hwi : Real.exp (-(c * ρ / 2)) ≤ w ^ i := by
      rw [hwdef, ← Real.exp_nat_mul]
      exact Real.exp_le_exp.2 (by linarith)
    have hcim : c * |τ.im| ≤ c * ρ * (2 * K * t) := by
      have : |τ.im| ≤ ρ * (2 * K * t) := by
        calc |τ.im| ≤ K * t ^ 2 := him
          _ = K * t * t := by ring
          _ ≤ K * t * (2 * ρ) := by gcongr
          _ = ρ * (2 * K * t) := by ring
      calc c * |τ.im| ≤ c * (ρ * (2 * K * t)) := by gcongr
        _ = _ := by ring
    have hm := mul_exp_neg_le_two_mul_exp_neg_half (c * ρ)
    calc Real.exp (-(c * ρ)) * (c * |τ.im|) ≤
          Real.exp (-(c * ρ)) * (c * ρ * (2 * K * t)) := by gcongr
      _ = (c * ρ * Real.exp (-(c * ρ))) * (2 * K * t) := by ring
      _ ≤ (2 * Real.exp (-(c * ρ / 2))) * (2 * K * t) := by gcongr
      _ ≤ (2 * w ^ i) * (2 * K * t) := by gcongr
      _ = 4 * K * t * w ^ i := by ring
  have h5 : D * t * ‖p ^ (2 * h * i)‖ ≤ D * t * w ^ i := by
    rw [hVn]
    have hD0 : 0 ≤ D * t := by positivity
    exact mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one hw0.le hw1 (by nlinarith)) hD0
  rw [hVh] at h2
  calc ‖Q‖ ≤ 1 + Real.exp (-(c * ρ)) * (c * |τ.im|) + D * t * w ^ i := by linarith
    _ ≤ 1 + 4 * K * t * w ^ i + D * t * w ^ i := by linarith
    _ = _ := by ring

end Blocks

/-- **`(p; p²)ₙ` near a root of unity of odd order.** Let `h` be odd, `ζ` a primitive `h`-th
root of unity and `K ≥ 0`. There is `C ≥ 0` such that for every `τ` with `Re τ > 0`,
`|Im τ| ≤ K|τ|²` and `|τ| ≤ 1/(2h(2K + 1))`, and `p = ζe^{−τ}`:
`|(p; p²)ₙ| ≤ C|τ|` for all `n ≥ (h + 1)/2`. -/
theorem norm_qPochhammer_near_oddRoot_le {h : ℕ} {ζ : ℂ} (hζ : IsPrimitiveRoot ζ h)
    (hodd : Odd h) {K : ℝ} (hK : 0 ≤ K) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ τ : ℂ, 0 < τ.re → |τ.im| ≤ K * ‖τ‖ ^ 2 →
      ‖τ‖ ≤ 1 / (2 * h * (2 * K + 1)) →
      ∀ n, (h + 1) / 2 ≤ n → ‖(ζ * cexp (-τ); (ζ * cexp (-τ)) ^ 2)_n‖ ≤ C * ‖τ‖ := by
  have hh : 0 < h := hodd.pos
  have hh1 : (1 : ℝ) ≤ h := by exact_mod_cast hh
  set D : ℝ := 4 * h ^ 2 * 2 ^ h with hD
  have hD0 : 0 ≤ D := by positivity
  set E : ℝ := Real.exp (4 * (4 * K + D)) with hE
  have hE1 : 1 ≤ E := Real.one_le_exp (by positivity)
  have h2h : (1 : ℝ) ≤ 2 ^ h := one_le_pow₀ (by norm_num)
  refine ⟨D * E * 2 ^ h, by positivity, fun τ hre him ht n hn ↦ ?_⟩
  set t := ‖τ‖ with htdef
  set ρ := τ.re with hρdef
  set p := ζ * cexp (-τ) with hpdef
  set w := Real.exp (-ρ) with hwdef
  have ht0 : 0 ≤ t := norm_nonneg τ
  have hden : (2 * h : ℝ) ≤ 2 * h * (2 * K + 1) := by nlinarith
  have ht2h : 2 * h * t ≤ 1 := by
    have h1 : t ≤ 1 / (2 * h) := ht.trans (one_div_le_one_div_of_le (by positivity) hden)
    rw [le_div_iff₀ (by positivity)] at h1; linarith
  have htK : t ≤ 1 / (2 * K + 1) := by
    refine ht.trans (one_div_le_one_div_of_le (by positivity) ?_)
    nlinarith
  have htρ : t ≤ 2 * ρ := by
    have := norm_le_two_mul_abs_re_of_abs_im_le hK him htK
    rwa [abs_of_pos hre] at this
  have hζn : ‖ζ‖ = 1 := hζ.norm'_eq_one hh.ne'
  have hw0 : 0 < w := Real.exp_pos _
  have hw1 : w ≤ 1 := Real.exp_le_one_iff.2 (by linarith)
  have hpn : ‖p‖ = w := by
    rw [hpdef, norm_mul, hζn, one_mul, Complex.norm_exp, neg_re]
  have hp1 : ‖p‖ ≤ 1 := hpn.le.trans hw1
  have hV1 : ∀ i, ‖p ^ (2 * h * i)‖ ≤ 1 := fun i ↦ by
    rw [norm_pow]; exact pow_le_one₀ (norm_nonneg _) hp1
  set Q : ℕ → ℂ := fun i ↦ ∏ m ∈ range h, (1 - p ^ (2 * m + 1) * p ^ (2 * h * i)) with hQ
  have hQ0 : ‖Q 0‖ ≤ D * t := by
    have := norm_prod_one_sub_pow_mul_sub_le hζn hpdef hp1 ht2h (V := 1) (by simp) le_rfl
    rw [prod_one_sub_pow_two_mul_add_one_mul hζ hodd, one_pow, sub_self, sub_zero, norm_one,
      mul_one] at this
    simpa [hQ] using this
  have hQi : ∀ i, ‖Q i‖ ≤ 1 + (4 * K + D) * t * w ^ i :=
    fun i ↦ norm_block_near_oddRoot_le hζ hodd hK hpdef hre him htρ ht2h i
  -- the product of full blocks
  have hsum : ∀ N', ∑ i ∈ range N', (4 * K + D) * t * w ^ (i + 1) ≤ 4 * (4 * K + D) := by
    intro N'
    rw [← mul_sum]
    have hs : ∑ i ∈ range N', w ^ (i + 1) ≤ 1 + 1 / ρ := by
      calc ∑ i ∈ range N', w ^ (i + 1) ≤ ∑ i ∈ range N', w ^ i :=
            sum_le_sum fun i _ ↦ pow_le_pow_of_le_one hw0.le hw1 (by omega)
        _ ≤ 1 + 1 / ρ := sum_range_exp_neg_pow_le hre N'
    have htr : t * (1 + 1 / ρ) ≤ 4 := by
      have h1 : t / ρ ≤ 2 := by rw [div_le_iff₀ hre]; linarith
      have e : t * (1 + 1 / ρ) = t + t / ρ := by ring
      rw [e]; nlinarith
    calc (4 * K + D) * t * ∑ i ∈ range N', w ^ (i + 1) ≤
          (4 * K + D) * t * (1 + 1 / ρ) := by gcongr
      _ = (4 * K + D) * (t * (1 + 1 / ρ)) := by ring
      _ ≤ (4 * K + D) * 4 := by gcongr
      _ = 4 * (4 * K + D) := by ring
  have hfull : ∀ N, 1 ≤ N → ‖∏ i ∈ range N, Q i‖ ≤ D * t * E := by
    intro N hN
    obtain ⟨N', rfl⟩ : ∃ N', N = N' + 1 := ⟨N - 1, by omega⟩
    rw [prod_range_succ', norm_mul, norm_prod]
    have hprod : ∏ i ∈ range N', ‖Q (i + 1)‖ ≤ E := by
      calc ∏ i ∈ range N', ‖Q (i + 1)‖ ≤
            ∏ i ∈ range N', Real.exp ((4 * K + D) * t * w ^ (i + 1)) := by
            refine prod_le_prod₀ (fun _ _ ↦ norm_nonneg _) fun i _ ↦ ?_
            refine (hQi (i + 1)).trans ?_
            linarith [Real.add_one_le_exp ((4 * K + D) * t * w ^ (i + 1))]
        _ = Real.exp (∑ i ∈ range N', (4 * K + D) * t * w ^ (i + 1)) := by
            rw [Real.exp_sum]
        _ ≤ E := Real.exp_le_exp.2 (hsum N')
    calc (∏ i ∈ range N', ‖Q (i + 1)‖) * ‖Q 0‖ ≤ E * (D * t) :=
          mul_le_mul hprod hQ0 (norm_nonneg _) (by positivity)
      _ = D * t * E := by ring
  -- assemble
  have hnr : n = h * (n / h) + n % h := (Nat.div_add_mod n h).symm
  have hrh : n % h < h := Nat.mod_lt n hh
  have hprod : (p; p ^ 2)_n = (∏ i ∈ range (n / h), Q i) *
      ∏ m ∈ range (n % h), (1 - p ^ (2 * m + 1) * p ^ (2 * h * (n / h))) := by
    conv_lhs => rw [qPochhammer_self_sq_eq_prod, hnr]
    rw [prod_range_mul_add_eq_prod_blocks]
    congr 1
    · refine prod_congr rfl fun i _ ↦ prod_congr rfl fun m _ ↦ ?_
      rw [← pow_add]; ring_nf
    · refine prod_congr rfl fun m _ ↦ ?_
      rw [← pow_add]; ring_nf
  rw [hprod]
  rcases Nat.eq_zero_or_pos (n / h) with hN0 | hN0
  · -- `n < h`: the factor `m = (h − 1)/2` vanishes at `τ = 0`
    rw [hN0, prod_range_zero, one_mul, mul_zero, pow_zero]
    have hrn : (h + 1) / 2 ≤ n % h := by rw [hnr, hN0] at hn; simpa using hn
    have hz : ∏ m ∈ range (n % h), (1 - ζ ^ (2 * m + 1) * 1) = 0 := by
      refine prod_eq_zero (i := (h - 1) / 2) (mem_range.2 (by omega)) ?_
      have : 2 * ((h - 1) / 2) + 1 = h := by obtain ⟨d, rfl⟩ := hodd; omega
      rw [this, hζ.pow_eq_one]; ring
    have := norm_prod_one_sub_pow_mul_sub_le hζn hpdef hp1 ht2h (V := 1) (by simp) hrh.le
    rw [hz, sub_zero, norm_one, mul_one] at this
    calc _ ≤ D * t := this
      _ = D * 1 * 1 * t := by ring
      _ ≤ D * E * 2 ^ h * t := by gcongr
  · rw [norm_mul]
    have hpart := norm_prod_one_sub_pow_mul_le hp1 (hV1 (n / h)) (n % h)
    have h2r : (2 : ℝ) ^ (n % h) ≤ 2 ^ h := pow_le_pow_right₀ (by norm_num) hrh.le
    calc _ ≤ (D * t * E) * 2 ^ h :=
          mul_le_mul (hfull _ hN0) (hpart.trans h2r) (norm_nonneg _) (by positivity)
      _ = _ := by ring

end QSeries.Analytic
