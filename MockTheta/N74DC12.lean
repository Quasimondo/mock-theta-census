module

public import MockTheta.N74DG
public import MockTheta.Clausen
public import MockTheta.N74DP101
import Mathlib.Tactic

/-!
# v118 Corollary 12, given Theorem 122

Notation of v118 (`MockTheta.V118C`): `Im x > 0`, `ε = arg x`, `t = −2πix` (`n74_d_t`),
`p₀ = e^{πix}`, `A_c = W(i·Q^c)`, `B_c = W(−i·Q^c)` (`cA`, `cB`), `B_n = B_{(n+1)/2}`,
`M_c` (`cM`), `Ẽ`, `Õ` at the nome `Q̃`, `Q̃^{1/4} = crt x`, `κ = 2^{1/2}3^{−1/4}`,
`Cl₂ = Cl₂(π/3)`; `ω₀` at the nome `p = −p₀` is `cω p` and `p = n74_d_p x`.

* `n74_d_thm122`: the statement of Theorem 122 of v118 on `0 < arg x ≤ arctan ½` (for every
  real `c`, `M_c = κ·e^{−iπc/3}·exp(i·Cl₂/t)·(1 + O(|t|))` uniformly), used as a hypothesis;
* `n74_d_cωq_tail`, `n74_d_cE_approx`, `n74_d_cO_approx`: `ω(Y; q)` for `|q| ≤ 1/16`,
  `|Y| ≤ 1`: `Ẽ(Y) = 1 + O(|q|)`, `Õ(Y) = q^{1/4}Y/(1 − q) + O(|q|^{9/4})`;
* `n74_d_cω_neg`: `ω₀(Y)` at the nome `−p₀` is `½[(1 + i)·W(iY) + (1 − i)·W(−iY)]`;
* `n74_d_cor12` (part tag): (i) (in the sum form `|B_n| + |B_{n+1}| ≥ 2κ⁻¹·e^{Cl₂ cos ε/|t|}·
  (1 − C|t|)`, which gives the max form), (ii), and the growth statement of (iii).
-/

@[expose] public section

open Complex Filter Topology Finset
open scoped Real

noncomputable section

namespace MockTheta.N74

open MockTheta.V118C MockTheta.V189

/-- `κ = 2^{1/2}·3^{−1/4}`. -/
def n74_d_κ : ℝ := √2 * (3 : ℝ) ^ (-(1 / 4 : ℝ))

/-- `t = −2πix`. -/
def n74_d_t (x : ℂ) : ℂ := -2 * π * I * x

/-- `exp(i·Cl₂(π/3)/t)`. -/
def n74_d_eC (x : ℂ) : ℂ := cexp (I * (Cl2 (π / 3) : ℂ) / n74_d_t x)

lemma n74_d_κ_pos : 0 < n74_d_κ := by unfold n74_d_κ; positivity

lemma n74_d_t_norm (x : ℂ) : ‖n74_d_t x‖ = 2 * π * ‖x‖ := by
  rw [n74_d_t, norm_mul, norm_mul, norm_mul, norm_neg, norm_I, Complex.norm_real,
    Real.norm_of_nonneg Real.pi_pos.le]
  simp

lemma n74_d_re_inv (x : ℂ) (hx : x ≠ 0) : (x⁻¹).re = Real.cos (arg x) / ‖x‖ := by
  have h0 : 0 < ‖x‖ := norm_pos_iff.2 hx
  rw [Complex.inv_re, Complex.normSq_eq_norm_sq, ← Complex.norm_mul_cos_arg]
  field_simp

lemma n74_d_im_inv (x : ℂ) (hx : x ≠ 0) : (x⁻¹).im = -(Real.sin (arg x) / ‖x‖) := by
  have h0 : 0 < ‖x‖ := norm_pos_iff.2 hx
  rw [Complex.inv_im, Complex.normSq_eq_norm_sq, ← Complex.norm_mul_sin_arg]
  field_simp

/-- `|exp(i·a/t)| = exp(−a·cos ε/|t|)`. -/
lemma n74_d_norm_exp_div_t {x : ℂ} (hx : x ≠ 0) (a : ℝ) :
    ‖cexp (I * (a : ℂ) / n74_d_t x)‖ = Real.exp (-(a * Real.cos (arg x) / (2 * π * ‖x‖))) := by
  have hpi := Real.pi_pos
  rw [norm_exp]
  congr 1
  have h1 : I * (a : ℂ) / n74_d_t x = ((-(a / (2 * π)) : ℝ) : ℂ) * x⁻¹ := by
    rw [n74_d_t]
    have : (π : ℂ) ≠ 0 := by exact_mod_cast hpi.ne'
    push_cast
    field_simp
  rw [h1, Complex.re_ofReal_mul, n74_d_re_inv x hx]
  field_simp

lemma n74_d_eC_norm {x : ℂ} (hx : x ≠ 0) :
    ‖n74_d_eC x‖ = Real.exp (-(Cl2 (π / 3) * Real.cos (arg x) / (2 * π * ‖x‖))) :=
  n74_d_norm_exp_div_t hx _

/-- `|Q̃^{1/4}| = exp(−π·sin ε/(2|x|))`. -/
lemma n74_d_crt_norm {x : ℂ} (hx : x ≠ 0) :
    ‖crt x‖ = Real.exp (-(π * Real.sin (arg x) / (2 * ‖x‖))) := by
  rw [crt, norm_exp]
  congr 1
  have h1 : -(π * I / (2 * x)) = ((π / 2 : ℝ) : ℂ) * (-I * x⁻¹) := by
    push_cast; field_simp
  rw [h1, Complex.re_ofReal_mul]
  simp only [neg_mul, neg_re, mul_re, I_re, I_im, zero_mul, one_mul, zero_sub]
  rw [n74_d_im_inv x hx]
  ring

/-- `e^{−a/y} ≤ y/a` for `a, y > 0`. -/
lemma n74_d_exp_neg_div_le {a y : ℝ} (ha : 0 < a) (hy : 0 < y) :
    Real.exp (-(a / y)) ≤ y / a := by
  have h := Real.add_one_le_exp (a / y)
  have h2 : Real.exp (-(a / y)) * Real.exp (a / y) = 1 := by rw [← Real.exp_add]; simp
  rw [le_div_iff₀ ha]
  have hp := Real.exp_pos (-(a / y))
  have h3 : Real.exp (-(a / y)) * (a / y) ≤ 1 := by nlinarith
  calc Real.exp (-(a / y)) * a = Real.exp (-(a / y)) * (a / y) * y := by field_simp
    _ ≤ 1 * y := by gcongr
    _ = y := one_mul y

/-- On `ε₁ ≤ arg x ≤ π/2`: `|Q̃^{1/4}| ≤ 2|x|/(π·sin ε₁)`. -/
lemma n74_d_crt_le {x : ℂ} (hx : x ≠ 0) {ε₁ : ℝ} (h0 : 0 < ε₁) (h1 : ε₁ ≤ arg x)
    (h2 : arg x ≤ π / 2) : ‖crt x‖ ≤ 2 * ‖x‖ / (π * Real.sin ε₁) := by
  have hpi := Real.pi_pos
  have hx0 : 0 < ‖x‖ := norm_pos_iff.2 hx
  have hs1 : 0 < Real.sin ε₁ := Real.sin_pos_of_pos_of_lt_pi h0 (by linarith)
  have hs : Real.sin ε₁ ≤ Real.sin (arg x) :=
    Real.sin_le_sin_of_le_of_le_pi_div_two (by linarith) h2 h1
  rw [n74_d_crt_norm hx]
  calc Real.exp (-(π * Real.sin (arg x) / (2 * ‖x‖)))
      ≤ Real.exp (-((π * Real.sin ε₁ / 2) / ‖x‖)) := by
        apply Real.exp_le_exp.2
        have : (π * Real.sin ε₁ / 2) / ‖x‖ ≤ π * Real.sin (arg x) / (2 * ‖x‖) := by
          rw [div_le_div_iff₀ (by positivity) (by positivity)]
          have := mul_le_mul_of_nonneg_left hs hpi.le
          nlinarith
        linarith
    _ ≤ ‖x‖ / (π * Real.sin ε₁ / 2) := n74_d_exp_neg_div_le (by positivity) hx0
    _ = 2 * ‖x‖ / (π * Real.sin ε₁) := by field_simp

/-! ### `ω(Y; q)` for small `q` -/

/-- `L = (¼; ¼)_∞ > 0`. -/
def n74_d_L : ℝ := qPochhammerInf (1 / 4 : ℝ) (1 / 4)

lemma n74_d_L_pos : 0 < n74_d_L := by
  have h := QSeries.Analytic.qPochhammerInf_norm_pos (q := (1 / 4 : ℝ)) (by norm_num)
  rwa [Real.norm_of_nonneg (by norm_num)] at h

lemma n74_d_cωq_term_le {r Y : ℂ} (hr : ‖r‖ ≤ 1 / 2) (hY : ‖Y‖ ≤ 1) (s : ℕ) :
    ‖r ^ (s ^ 2) * Y ^ s / qPochhammer (r ^ 4) (r ^ 4) s‖ ≤ ‖r‖ ^ (s ^ 2) / n74_d_L := by
  have hr2 : ‖r ^ 2‖ ≤ 1 / 4 := by rw [norm_pow]; nlinarith [norm_nonneg r]
  have hq := n74_d_qp_lower (p := r ^ 2) (R := 1 / 4) (by norm_num) (by norm_num) hr2
    (k := 2) (by norm_num) s
  simp only [← pow_mul, show 2 * 2 = 4 from rfl] at hq
  have hL := n74_d_L_pos
  rw [norm_div, norm_mul, norm_pow, norm_pow]
  rw [div_le_div_iff₀ (lt_of_lt_of_le hL hq) hL]
  have h1 : ‖Y‖ ^ s ≤ 1 := pow_le_one₀ (norm_nonneg _) hY
  calc ‖r‖ ^ s ^ 2 * ‖Y‖ ^ s * n74_d_L ≤ ‖r‖ ^ s ^ 2 * 1 * n74_d_L := by gcongr
    _ ≤ ‖r‖ ^ s ^ 2 * ‖qPochhammer (r ^ 4) (r ^ 4) s‖ := by
        rw [mul_one]; gcongr; exact hq

/-- The tail of `ω(Y; r⁴)` after `N` terms is at most `2|r|^{N²}/L` (`|r| ≤ ½`, `|Y| ≤ 1`). -/
lemma n74_d_cωq_tail {r Y : ℂ} (hr0 : r ≠ 0) (hr : ‖r‖ ≤ 1 / 2) (hY : ‖Y‖ ≤ 1) (N : ℕ) :
    ‖cωq r Y - ∑ s ∈ range N, r ^ (s ^ 2) * Y ^ s / qPochhammer (r ^ 4) (r ^ 4) s‖ ≤
      2 * ‖r‖ ^ (N ^ 2) / n74_d_L := by
  have hr1 : ‖r‖ < 1 := by linarith
  have hs := hasSum_cωq hr0 hr1 Y
  rw [← hs.tsum_eq, ← hs.summable.sum_add_tsum_nat_add N, add_sub_cancel_left]
  have hL := n74_d_L_pos
  have hb : ∀ s : ℕ, ‖r ^ ((s + N) ^ 2) * Y ^ (s + N) / qPochhammer (r ^ 4) (r ^ 4) (s + N)‖ ≤
      ‖r‖ ^ (N ^ 2) / n74_d_L * (1 / 2) ^ s := by
    intro s
    refine (n74_d_cωq_term_le hr hY (s + N)).trans ?_
    rw [div_mul_eq_mul_div]
    gcongr
    calc ‖r‖ ^ (s + N) ^ 2 ≤ ‖r‖ ^ (N ^ 2 + s) :=
          pow_le_pow_of_le_one (norm_nonneg _) hr1.le (by
            have h : (s + N) ^ 2 = N ^ 2 + s * s + 2 * s * N := by ring
            rw [h]; linarith [Nat.le_mul_self s, Nat.zero_le (2 * s * N)])
      _ = ‖r‖ ^ N ^ 2 * ‖r‖ ^ s := pow_add _ _ _
      _ ≤ ‖r‖ ^ N ^ 2 * (1 / 2) ^ s := by gcongr
  have hg := (hasSum_geometric_of_lt_one (r := (1 / 2 : ℝ)) (by norm_num) (by norm_num)).mul_left
    (‖r‖ ^ (N ^ 2) / n74_d_L)
  refine (tsum_of_norm_bounded hg hb).trans (le_of_eq ?_)
  norm_num; ring

lemma n74_d_sum_two (r Y : ℂ) :
    ∑ s ∈ range 2, r ^ (s ^ 2) * Y ^ s / qPochhammer (r ^ 4) (r ^ 4) s =
      1 + r * Y / (1 - r ^ 4) := by
  simp [Finset.sum_range_succ, qPochhammer]

lemma n74_d_sum_three (r Y : ℂ) :
    ∑ s ∈ range 3, r ^ (s ^ 2) * Y ^ s / qPochhammer (r ^ 4) (r ^ 4) s =
      1 + r * Y / (1 - r ^ 4) + r ^ 4 * Y ^ 2 / ((1 - r ^ 4) * (1 - r ^ 4 * r ^ 4)) := by
  simp [Finset.sum_range_succ, qPochhammer, Finset.prod_range_succ]

/-- `|Ẽ(Y) − 1| ≤ 2|r|⁴/L` for the even part of `ω(·; r⁴)`, `0 < |r| ≤ ½`, `|Y| ≤ 1`. -/
lemma n74_d_cE_approx {r Y : ℂ} (hr0 : r ≠ 0) (hr : ‖r‖ ≤ 1 / 2) (hY : ‖Y‖ ≤ 1) :
    ‖cE r Y - 1‖ ≤ 2 * ‖r‖ ^ 4 / n74_d_L := by
  have hY' : ‖-Y‖ ≤ 1 := by rwa [norm_neg]
  have h1 := n74_d_cωq_tail hr0 hr hY 2
  have h2 := n74_d_cωq_tail hr0 hr hY' 2
  rw [n74_d_sum_two] at h1 h2
  have e : cE r Y - 1 = ((cωq r Y - (1 + r * Y / (1 - r ^ 4))) +
      (cωq r (-Y) - (1 + r * -Y / (1 - r ^ 4)))) / 2 := by
    rw [cE]; ring
  rw [e, norm_div, Complex.norm_ofNat]
  have := norm_add_le (cωq r Y - (1 + r * Y / (1 - r ^ 4)))
    (cωq r (-Y) - (1 + r * -Y / (1 - r ^ 4)))
  linarith

/-- `|Õ(Y) − rY/(1 − r⁴)| ≤ 2|r|⁹/L` for the odd part of `ω(·; r⁴)`, `0 < |r| ≤ ½`, `|Y| ≤ 1`. -/
lemma n74_d_cO_approx {r Y : ℂ} (hr0 : r ≠ 0) (hr : ‖r‖ ≤ 1 / 2) (hY : ‖Y‖ ≤ 1) :
    ‖cO r Y - r * Y / (1 - r ^ 4)‖ ≤ 2 * ‖r‖ ^ 9 / n74_d_L := by
  have hY' : ‖-Y‖ ≤ 1 := by rwa [norm_neg]
  have h1 := n74_d_cωq_tail hr0 hr hY 3
  have h2 := n74_d_cωq_tail hr0 hr hY' 3
  rw [n74_d_sum_three] at h1 h2
  set S := fun Z : ℂ ↦ 1 + r * Z / (1 - r ^ 4) + r ^ 4 * Z ^ 2 / ((1 - r ^ 4) * (1 - r ^ 4 * r ^ 4))
  have e : cO r Y - r * Y / (1 - r ^ 4) = ((cωq r Y - S Y) - (cωq r (-Y) - S (-Y))) / 2 := by
    rw [cO]; simp only [S]; ring
  rw [e, norm_div, Complex.norm_ofNat]
  have := norm_sub_le (cωq r Y - S Y) (cωq r (-Y) - S (-Y))
  have h1' : ‖cωq r Y - S Y‖ ≤ 2 * ‖r‖ ^ 9 / n74_d_L := h1
  have h2' : ‖cωq r (-Y) - S (-Y)‖ ≤ 2 * ‖r‖ ^ 9 / n74_d_L := h2
  linarith

/-! ### `ω₀` at the nome `−p₀` -/

lemma n74_d_sign_rec (s : ℕ) :
    ((1 + I) * I ^ (s + 1) + (1 - I) * (-I) ^ (s + 1)) / 2 =
      (-1) ^ (s + 1) * (((1 + I) * I ^ s + (1 - I) * (-I) ^ s) / 2) := by
  rcases Nat.even_or_odd s with ⟨m, rfl⟩ | ⟨m, rfl⟩
  · have e1 : I ^ (m + m) = (-1) ^ m := by rw [← two_mul, pow_mul, I_sq]
    have e2 : (-I) ^ (m + m) = (-1) ^ m := by rw [← two_mul, pow_mul, neg_sq, I_sq]
    have e5 : ((-1 : ℂ)) ^ (m + m + 1) = -1 := by rw [pow_succ, ← two_mul, pow_mul]; norm_num
    rw [pow_succ, pow_succ, e1, e2, e5]
    ring_nf; rw [I_sq]; ring
  · have e1 : I ^ (2 * m + 1 + 1) = (-1) ^ (m + 1) := by
      rw [show 2 * m + 1 + 1 = 2 * (m + 1) by ring, pow_mul, I_sq]
    have e2 : (-I) ^ (2 * m + 1 + 1) = (-1) ^ (m + 1) := by
      rw [show 2 * m + 1 + 1 = 2 * (m + 1) by ring, pow_mul, neg_sq, I_sq]
    have e3 : I ^ (2 * m + 1) = (-1) ^ m * I := by rw [pow_succ, pow_mul, I_sq]
    have e4 : (-I) ^ (2 * m + 1) = -((-1) ^ m * I) := by
      rw [pow_succ, pow_mul, neg_sq, I_sq]; ring
    have e5 : ((-1 : ℂ)) ^ (2 * m + 1 + 1) = 1 := by
      rw [show 2 * m + 1 + 1 = 2 * (m + 1) by ring, pow_mul]; norm_num
    rw [e1, e2, e3, e4, e5, pow_succ]
    ring_nf; rw [I_sq]; ring

lemma n74_d_sign (s : ℕ) :
    ((-1 : ℂ)) ^ (s + 1).choose 2 = ((1 + I) * I ^ s + (1 - I) * (-I) ^ s) / 2 := by
  induction s with
  | zero => simp
  | succ s ih =>
    rw [n74_d_sign_rec, ← ih, ← pow_add, Nat.choose_succ_succ (s + 1), Nat.choose_one_right,
      add_comm]

/-- `ω₀(Y)` at the nome `−p` is `½[(1 + i)·ω₀(iY) + (1 − i)·ω₀(−iY)]` at the nome `p`. -/
theorem n74_d_cω_neg {p : ℂ} (hp : ‖p‖ < 1) (Y : ℂ) :
    cω (-p) Y = ((1 + I) * cω p (I * Y) + (1 - I) * cω p (-I * Y)) / 2 := by
  have h1 := (hasSum_cω hp (I * Y)).mul_left ((1 + I) / 2)
  have h2 := (hasSum_cω hp (-I * Y)).mul_left ((1 - I) / 2)
  have h := h1.add h2
  have hn : ‖-p‖ < 1 := by rwa [norm_neg]
  rw [← (hasSum_cω hn Y).tsum_eq]
  convert h.tsum_eq using 1
  · refine tsum_congr fun s ↦ ?_
    rw [cωt, cωt, cωt, neg_sq, neg_pow, n74_d_sign, mul_pow, mul_pow]
    ring
  · ring

/-! ### The hypothesis: Theorem 122 -/

/-- **Theorem 122 of v118** (used as a hypothesis): for every real `c`, uniformly for
`0 < arg x ≤ arctan ½`, `M_c = κ·e^{−iπc/3}·exp(i·Cl₂/t)·(1 + O(|t|))`. -/
def n74_d_thm122 : Prop :=
  ∀ c : ℝ, ∃ C r₀ : ℝ, 0 < r₀ ∧ ∀ x : ℂ, x ≠ 0 → 0 < arg x → arg x ≤ Real.arctan (1 / 2) →
    ‖x‖ ≤ r₀ → ‖cM x c - n74_d_κ * cexp (-(π * I * c / 3)) * n74_d_eC x‖ ≤
      C * ‖n74_d_t x‖ * ‖n74_d_eC x‖

lemma n74_d_arctan_lt : Real.arctan (1 / 2) < π / 2 := Real.arctan_lt_pi_div_two _

lemma n74_d_norm_exp_c (c : ℝ) : ‖cexp (-(π * I * c / 3))‖ = 1 := by
  rw [norm_exp]
  simp

/-- From Theorem 122: `|M_c| ≤ (κ + C|t|)·|exp(i·Cl₂/t)|`. -/
lemma n74_d_cM_le (h : n74_d_thm122) (c : ℝ) : ∃ C r₀ : ℝ, 0 ≤ C ∧ 0 < r₀ ∧ ∀ x : ℂ, x ≠ 0 →
    0 < arg x → arg x ≤ Real.arctan (1 / 2) → ‖x‖ ≤ r₀ →
      ‖cM x c‖ ≤ (n74_d_κ + C * ‖n74_d_t x‖) * ‖n74_d_eC x‖ := by
  obtain ⟨C, r₀, hr₀, hC⟩ := h c
  refine ⟨|C|, r₀, abs_nonneg _, hr₀, fun x hx h1 h2 h3 ↦ ?_⟩
  have := hC x hx h1 h2 h3
  have hm := norm_sub_norm_le (cM x c) (n74_d_κ * cexp (-(π * I * c / 3)) * n74_d_eC x)
  rw [norm_mul, norm_mul, n74_d_norm_exp_c, Complex.norm_real,
    Real.norm_of_nonneg n74_d_κ_pos.le, mul_one] at hm
  have hC' : C * ‖n74_d_t x‖ * ‖n74_d_eC x‖ ≤ |C| * ‖n74_d_t x‖ * ‖n74_d_eC x‖ := by
    gcongr; exact le_abs_self C
  nlinarith

/-! ### Corollary 12 -/

/-- (i), in the sum form: on `ε₁ ≤ arg x ≤ arctan ½`,
`|B_n| + |B_{n+1}| ≥ 2κ⁻¹·exp(Cl₂·cos ε/|t|)·(1 − C|t|)`. -/
theorem n74_d_cor12_i (h : n74_d_thm122) (n : ℤ) {ε₁ : ℝ} (hε₁ : 0 < ε₁) :
    ∃ C r₀ : ℝ, 0 < r₀ ∧ ∀ x : ℂ, x ≠ 0 → ε₁ ≤ arg x → arg x ≤ Real.arctan (1 / 2) →
      ‖x‖ ≤ r₀ → 2 * n74_d_κ⁻¹ * Real.exp (Cl2 (π / 3) * Real.cos (arg x) / ‖n74_d_t x‖) *
        (1 - C * ‖n74_d_t x‖) ≤ ‖cB x (((n : ℝ) + 1) / 2)‖ + ‖cB x (((n : ℝ) + 2) / 2)‖ := by
  have hpi := Real.pi_pos
  have hκ := n74_d_κ_pos
  have hL := n74_d_L_pos
  set ε₂ := min ε₁ 1
  have hε₂ : 0 < ε₂ := lt_min hε₁ one_pos
  have hs1 : 0 < Real.sin ε₂ :=
    Real.sin_pos_of_pos_of_lt_pi hε₂ (by linarith [min_le_right ε₁ 1, Real.pi_gt_three])
  obtain ⟨C₁, r₁, hC₁, hr₁, h1⟩ := n74_d_cM_le h (((n : ℝ) + 1) / 2)
  obtain ⟨C₂, r₂, hC₂, hr₂, h2⟩ := n74_d_cM_le h (((n : ℝ) + 2) / 2)
  set K := 2 / n74_d_L / (π ^ 2 * Real.sin ε₂)
  have hK : 0 ≤ K := by positivity
  set r₃ := π * Real.sin ε₂ / 4
  refine ⟨K + (C₁ + C₂) / n74_d_κ, min (min r₁ r₂) r₃, lt_min (lt_min hr₁ hr₂) (by positivity),
    fun x hx he1 he2 hxr ↦ ?_⟩
  have hx0 : 0 < ‖x‖ := norm_pos_iff.2 hx
  have ha0 : 0 < arg x := lt_of_lt_of_le hε₁ he1
  have hxr1 : ‖x‖ ≤ r₁ := hxr.trans ((min_le_left _ _).trans (min_le_left _ _))
  have hxr2 : ‖x‖ ≤ r₂ := hxr.trans ((min_le_left _ _).trans (min_le_right _ _))
  have hxr3 : ‖x‖ ≤ r₃ := hxr.trans (min_le_right _ _)
  set T := ‖n74_d_t x‖ with hT
  have hTx : T = 2 * π * ‖x‖ := n74_d_t_norm x
  set e := ‖n74_d_eC x‖
  have he : e = Real.exp (-(Cl2 (π / 3) * Real.cos (arg x) / T)) := by
    rw [show e = ‖n74_d_eC x‖ from rfl, n74_d_eC_norm hx, hTx]
  have he0 : 0 < e := by rw [he]; exact Real.exp_pos _
  have hm1 := h1 x hx ha0 he2 hxr1
  have hm2 := h2 x hx ha0 he2 hxr2
  -- `Ẽ₀`
  have hr := n74_d_crt_le hx hε₂ ((min_le_left _ _).trans he1) (he2.trans n74_d_arctan_lt.le)
  have hrh : ‖crt x‖ ≤ 1 / 2 := by
    refine hr.trans ?_
    rw [div_le_iff₀ (by positivity)]
    have : ‖x‖ ≤ π * Real.sin ε₂ / 4 := hxr3
    linarith
  have hE := n74_d_cE_approx (crt_ne_zero x) hrh
    (by rw [norm_mul, norm_I, one_mul]; linarith : ‖I * crt x‖ ≤ 1)
  have hr4 : ‖crt x‖ ^ 4 ≤ ‖crt x‖ := by
    have := norm_nonneg (crt x)
    have h3 : ‖crt x‖ ^ 3 ≤ 1 := pow_le_one₀ this (by linarith)
    nlinarith
  have hE0 : 1 - K * T ≤ ‖cE (crt x) (I * crt x)‖ := by
    have := norm_sub_norm_le (1 : ℂ) (1 - cE (crt x) (I * crt x))
    rw [norm_one, sub_sub_cancel, norm_sub_rev] at this
    have hKT : 2 * ‖crt x‖ ^ 4 / n74_d_L ≤ K * T := by
      rw [hTx]
      calc 2 * ‖crt x‖ ^ 4 / n74_d_L ≤ 2 * (2 * ‖x‖ / (π * Real.sin ε₂)) / n74_d_L := by
            gcongr; exact hr4.trans hr
        _ = K * (2 * π * ‖x‖) := by simp only [K]; field_simp
    linarith
  -- Lemma P99 (iii)
  have him : 0 < x.im := by
    rw [← Complex.norm_mul_sin_arg]
    exact mul_pos hx0 (Real.sin_pos_of_pos_of_lt_pi ha0
      (by linarith [he2.trans n74_d_arctan_lt.le]))
  have hw := (lemmaP99_iii him n).2
  set C := C₁ + C₂
  set S := ‖cB x (((n : ℝ) + 1) / 2)‖ + ‖cB x (((n : ℝ) + 2) / 2)‖
  have hT0 : 0 ≤ T := norm_nonneg _
  have hm1' : ‖cM x (((n : ℝ) + 1) / 2)‖ ≤ (n74_d_κ + C * T) * e :=
    hm1.trans (by gcongr; linarith)
  have hm2' : ‖cM x (((n : ℝ) + 2) / 2)‖ ≤ (n74_d_κ + C * T) * e :=
    hm2.trans (by gcongr; linarith)
  have key : 2 * (1 - K * T) ≤ (n74_d_κ + C * T) * e * S := by
    have h3 := congrArg norm hw
    rw [norm_mul, Complex.norm_ofNat] at h3
    have h4 := norm_add_le (cM x (((n : ℝ) + 1) / 2) * cB x (((n : ℝ) + 2) / 2))
      (cM x (((n : ℝ) + 2) / 2) * cB x (((n : ℝ) + 1) / 2))
    rw [h3, norm_mul, norm_mul] at h4
    have h5 : ‖cM x (((n : ℝ) + 1) / 2)‖ * ‖cB x (((n : ℝ) + 2) / 2)‖ ≤
        (n74_d_κ + C * T) * e * ‖cB x (((n : ℝ) + 2) / 2)‖ := by gcongr
    have h6 : ‖cM x (((n : ℝ) + 2) / 2)‖ * ‖cB x (((n : ℝ) + 1) / 2)‖ ≤
        (n74_d_κ + C * T) * e * ‖cB x (((n : ℝ) + 1) / 2)‖ := by gcongr
    simp only [S]
    nlinarith
  have hexp : Real.exp (Cl2 (π / 3) * Real.cos (arg x) / T) = e⁻¹ := by
    rw [he, Real.exp_neg, inv_inv]
  rw [hexp]
  have hS0 : 0 ≤ S := by positivity
  have hC0 : 0 ≤ C := by positivity
  have goal : 2 * (1 - (K + C / n74_d_κ) * T) ≤ n74_d_κ * e * S := by
    rcases le_or_gt 2 (n74_d_κ * e * S) with hc | hc
    · have : 0 ≤ (K + C / n74_d_κ) * T := by positivity
      linarith
    · have h7 : C * T * (e * S) ≤ C * T * (2 / n74_d_κ) := by
        gcongr
        rw [le_div_iff₀ hκ]; linarith
      have h8 : (K + C / n74_d_κ) * T = K * T + C * T / n74_d_κ := by ring
      have h9 : C * T * (2 / n74_d_κ) = 2 * (C * T / n74_d_κ) := by ring
      nlinarith
  calc 2 * n74_d_κ⁻¹ * e⁻¹ * (1 - (K + C / n74_d_κ) * T)
      = (2 * (1 - (K + C / n74_d_κ) * T)) / (n74_d_κ * e) := by field_simp
    _ ≤ (n74_d_κ * e * S) / (n74_d_κ * e) := by gcongr
    _ = S := by field_simp

lemma n74_d_Cl2_ge : 1 ≤ Cl2 (π / 3) := by
  rw [← MockTheta.V210.Vcl_eq]; exact MockTheta.V210.Vcl_ge

lemma n74_d_norm_one_add_I : ‖(1 : ℂ) + I‖ = √2 := by
  rw [Complex.norm_eq_sqrt_sq_add_sq]; norm_num

lemma n74_d_norm_one_sub_I : ‖(1 : ℂ) - I‖ = √2 := by
  rw [Complex.norm_eq_sqrt_sq_add_sq]; norm_num

lemma n74_d_B_bound {B u v : ℂ} (h : 2 * I * B = (1 + I) * u - (1 - I) * v) :
    ‖B‖ ≤ (‖u‖ + ‖v‖) / √2 := by
  have h2 : ‖(2 : ℂ) * I * B‖ = 2 * ‖B‖ := by rw [norm_mul, norm_mul, norm_I]; simp
  have h3 := norm_sub_le ((1 + I) * u) ((1 - I) * v)
  rw [norm_mul, norm_mul, n74_d_norm_one_add_I, n74_d_norm_one_sub_I, ← h, h2] at h3
  have hs : 0 < √2 := by positivity
  have hs2 : √2 * √2 = 2 := Real.mul_self_sqrt (by norm_num)
  rw [le_div_iff₀ hs]
  calc ‖B‖ * √2 = 2 * ‖B‖ * √2 / 2 := by ring
    _ ≤ (√2 * ‖u‖ + √2 * ‖v‖) * √2 / 2 := by gcongr
    _ = (‖u‖ + ‖v‖) * (√2 * √2) / 2 := by ring
    _ = ‖u‖ + ‖v‖ := by rw [hs2]; ring

/-- **(ii)**: at `p = −p₀`, `|B_n| ≤ (|ω₀(p^{n+1})| + |ω₀(−p^{n+1})|)/√2`. -/
theorem n74_d_cor12_ii {x : ℂ} (hx : 0 < x.im) (n : ℤ) :
    ‖cB x (((n : ℝ) + 1) / 2)‖ ≤ (‖cω (n74_d_p x) (n74_d_p x ^ (n + 1))‖ +
      ‖cω (n74_d_p x) (-(n74_d_p x ^ (n + 1)))‖) / √2 := by
  set P := cp0 x ^ (n + 1)
  have hA : cA x (((n : ℝ) + 1) / 2) = cω (cp0 x) (I * P) := by rw [cA, cQc_half]
  have hB : cB x (((n : ℝ) + 1) / 2) = cω (cp0 x) (-I * P) := by rw [cB, cQc_half]
  have hp : n74_d_p x = -cp0 x := rfl
  have hneg := n74_d_cω_neg (norm_cp0_lt_one hx)
  have hpow : n74_d_p x ^ (n + 1) = (-1) ^ (n + 1) * P := by
    rw [hp, neg_eq_neg_one_mul, mul_zpow]
  have e1 : cω (n74_d_p x) P = ((1 + I) * cA x (((n : ℝ) + 1) / 2) +
      (1 - I) * cB x (((n : ℝ) + 1) / 2)) / 2 := by rw [hp, hneg, hA, hB]
  have e2 : cω (n74_d_p x) (-P) = ((1 + I) * cB x (((n : ℝ) + 1) / 2) +
      (1 - I) * cA x (((n : ℝ) + 1) / 2)) / 2 := by
    rw [hp, hneg, hA, hB, show I * -P = -I * P by ring, show -I * -P = I * P by ring]
  have key : 2 * I * cB x (((n : ℝ) + 1) / 2) =
      (1 + I) * cω (n74_d_p x) (-P) - (1 - I) * cω (n74_d_p x) P := by
    rw [e1, e2]; ring
  have hb := n74_d_B_bound key
  rcases neg_one_zpow_cases (n + 1) with hs | hs
  · rw [hpow, hs, one_mul]; exact hb.trans (le_of_eq (by rw [add_comm]))
  · rw [hpow, hs, neg_one_mul, neg_neg]; exact hb

/-- `C·y^{−B} ≤ M·e^{η/y}` for `0 < y ≤ 1`. -/
lemma n74_d_absorb (C B : ℝ) {η : ℝ} (hη : 0 < η) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ y : ℝ, 0 < y → y ≤ 1 → C * y ^ (-B) ≤ M * Real.exp (η / y) := by
  obtain ⟨M, hM, hb⟩ := QSeries.Analytic.rpow_le_mul_exp_eta B hη
  refine ⟨|C| * M, by positivity, fun y hy hy1 ↦ ?_⟩
  have h1 : 1 ≤ y⁻¹ := by rw [le_inv_comm₀ one_pos hy, inv_one]; exact hy1
  have h2 := hb y⁻¹ h1
  rw [Real.inv_rpow hy.le, ← Real.rpow_neg hy.le, ← div_eq_mul_inv] at h2
  have h3 : 0 ≤ y ^ (-B) := Real.rpow_nonneg hy.le _
  calc C * y ^ (-B) ≤ |C| * y ^ (-B) := by gcongr; exact le_abs_self C
    _ ≤ |C| * (M * Real.exp (η / y)) := by gcongr
    _ = |C| * M * Real.exp (η / y) := by ring

lemma n74_d_ray_arg {y ε : ℝ} (hy : 0 < y) (h0 : -π < ε) (h1 : ε ≤ π) :
    arg ((y : ℂ) * cexp (ε * I)) = ε := by
  rw [Complex.arg_real_mul _ hy, Complex.arg_exp_mul_I, toIocMod_eq_self]
  constructor <;> linarith

lemma n74_d_ray_norm {y : ℝ} (hy : 0 < y) (ε : ℝ) : ‖(y : ℂ) * cexp (ε * I)‖ = y := by
  rw [norm_mul, Complex.norm_exp_ofReal_mul_I, Complex.norm_real, Real.norm_of_nonneg hy.le,
    mul_one]

lemma n74_d_ray_im (y ε : ℝ) : ((y : ℂ) * cexp (ε * I)).im = y * Real.sin ε := by
  rw [Complex.im_ofReal_mul, Complex.exp_ofReal_mul_I_im]

/-- A ray `0 < ε ≤ arctan ½` with `2D·sin ε < Cl₂·cos ε/(2π)`. -/
lemma n74_d_good_ray (D : ℝ) : ∃ ε : ℝ, 0 < ε ∧ ε ≤ Real.arctan (1 / 2) ∧
    2 * D * Real.sin ε < Cl2 (π / 3) * Real.cos ε / (2 * π) := by
  set f : ℝ → ℝ := fun ε ↦ Cl2 (π / 3) * Real.cos ε / (2 * π) - 2 * D * Real.sin ε
  have hf : Continuous f := by fun_prop
  have h0 : 0 < f 0 := by
    simp only [f, Real.cos_zero, Real.sin_zero, mul_one, mul_zero, sub_zero]
    have := n74_d_Cl2_ge; have := Real.pi_pos
    exact div_pos (by linarith) (by positivity)
  have hev : ∀ᶠ ε in 𝓝[>] (0 : ℝ), 0 < f ε :=
    nhdsWithin_le_nhds (hf.continuousAt.eventually (lt_mem_nhds h0))
  have ha : 0 < Real.arctan (1 / 2) := Real.arctan_pos.2 (by norm_num)
  have hev2 : ∀ᶠ ε in 𝓝[>] (0 : ℝ), ε < Real.arctan (1 / 2) :=
    nhdsWithin_le_nhds (gt_mem_nhds ha)
  obtain ⟨ε, ⟨hf1, hε1⟩, hε0⟩ := ((hev.and hev2).and self_mem_nhdsWithin).exists
  refine ⟨ε, hε0, hε1.le, ?_⟩
  simp only [f] at hf1; linarith

/-- **(iii), the growth statement**: the four functions `ω₀(±p^{n+1})`, `ω₀(±p^{n+2})` of
`x` (`p = −e^{πix}`) do not all have modular growth at the cusp `p = −1`. -/
theorem n74_d_cor12_iii (h : n74_d_thm122) (n : ℤ) :
    ¬ (n74_d_modGrowth (fun x ↦ cω (n74_d_p x) (n74_d_p x ^ (n + 1))) ∧
      n74_d_modGrowth (fun x ↦ cω (n74_d_p x) (-(n74_d_p x ^ (n + 1)))) ∧
      n74_d_modGrowth (fun x ↦ cω (n74_d_p x) (n74_d_p x ^ (n + 2))) ∧
      n74_d_modGrowth (fun x ↦ cω (n74_d_p x) (-(n74_d_p x ^ (n + 2))))) := by
  rintro ⟨⟨D₁, h₁⟩, ⟨D₂, h₂⟩, ⟨D₃, h₃⟩, ⟨D₄, h₄⟩⟩
  have hpi := Real.pi_pos
  have hκ := n74_d_κ_pos
  set D := max (max D₁ D₂) (max D₃ D₄)
  obtain ⟨ε, hε0, hε1, hgood⟩ := n74_d_good_ray D
  have hεπ : ε < π / 2 := hε1.trans_lt n74_d_arctan_lt
  have hsin : 0 ≤ Real.sin ε := Real.sin_nonneg_of_nonneg_of_le_pi hε0.le (by linarith)
  set a := Cl2 (π / 3) * Real.cos ε / (2 * π) - 2 * D * Real.sin ε
  have ha : 0 < a := by simp only [a]; linarith
  obtain ⟨C, r₀, hr₀, hlow⟩ := n74_d_cor12_i h n hε0
  obtain ⟨C₁, B₁, s₁, hs₁, hb₁⟩ := h₁ ε hε0
  obtain ⟨C₂, B₂, s₂, hs₂, hb₂⟩ := h₂ ε hε0
  obtain ⟨C₃, B₃, s₃, hs₃, hb₃⟩ := h₃ ε hε0
  obtain ⟨C₄, B₄, s₄, hs₄, hb₄⟩ := h₄ ε hε0
  obtain ⟨M₁, hM₁, hm₁⟩ := n74_d_absorb C₁ B₁ (half_pos ha)
  obtain ⟨M₂, hM₂, hm₂⟩ := n74_d_absorb C₂ B₂ (half_pos ha)
  obtain ⟨M₃, hM₃, hm₃⟩ := n74_d_absorb C₃ B₃ (half_pos ha)
  obtain ⟨M₄, hM₄, hm₄⟩ := n74_d_absorb C₄ B₄ (half_pos ha)
  set M := M₁ + M₂ + M₃ + M₄
  have hM : 0 ≤ M := by positivity
  set y := min (min r₀ (min (min s₁ s₂) (min s₃ s₄)))
    (min 1 (min (1 / (4 * π * (|C| + 1))) (a / (2 * (n74_d_κ * M + 1)))))
  have hy : 0 < y := by
    refine lt_min (lt_min hr₀ (lt_min (lt_min hs₁ hs₂) (lt_min hs₃ hs₄)))
      (lt_min one_pos (lt_min (by positivity) (div_pos ha (by positivity))))
  have hyr₀ : y ≤ r₀ := (min_le_left _ _).trans (min_le_left _ _)
  have hys : y ≤ min (min s₁ s₂) (min s₃ s₄) := (min_le_left _ _).trans (min_le_right _ _)
  have hy1 : y ≤ 1 := (min_le_right _ _).trans (min_le_left _ _)
  have hyC : y ≤ 1 / (4 * π * (|C| + 1)) :=
    (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))
  have hya : y ≤ a / (2 * (n74_d_κ * M + 1)) :=
    (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _))
  set x : ℂ := (y : ℂ) * cexp (ε * I)
  have hxn : ‖x‖ = y := n74_d_ray_norm hy ε
  have hxa : arg x = ε := n74_d_ray_arg hy (by linarith) (by linarith)
  have hx0 : x ≠ 0 := by rw [← norm_pos_iff, hxn]; exact hy
  have hxim : x.im = y * Real.sin ε := n74_d_ray_im y ε
  have him : 0 < x.im := by
    rw [hxim]; exact mul_pos hy (Real.sin_pos_of_pos_of_lt_pi hε0 (by linarith))
  -- the lower bound
  have hL := hlow x hx0 (by rw [hxa]) (by rw [hxa]; exact hε1) (by rw [hxn]; exact hyr₀)
  rw [n74_d_t_norm, hxn, hxa] at hL
  have hCT : C * (2 * π * y) ≤ 1 / 2 := by
    have h1 : C ≤ |C| + 1 := by linarith [le_abs_self C]
    have h2 : y * (4 * π * (|C| + 1)) ≤ 1 := by
      rw [le_div_iff₀ (by positivity)] at hyC; linarith
    calc C * (2 * π * y) ≤ (|C| + 1) * (2 * π * y) :=
          mul_le_mul_of_nonneg_right h1 (by positivity)
      _ = y * (4 * π * (|C| + 1)) / 2 := by ring
      _ ≤ 1 / 2 := by linarith
  -- the upper bounds
  have hexpD : ∀ Dᵢ : ℝ, Dᵢ ≤ D → Real.exp (2 * Dᵢ * x.im / ‖x‖ ^ 2) ≤
      Real.exp (2 * D * Real.sin ε / y) := fun Dᵢ hD ↦ by
    apply Real.exp_le_exp.2
    rw [hxim, hxn, show 2 * Dᵢ * (y * Real.sin ε) / y ^ 2 = 2 * Dᵢ * Real.sin ε / y by
      field_simp]
    gcongr
  have hD₁ : D₁ ≤ D := (le_max_left _ _).trans (le_max_left _ _)
  have hD₂ : D₂ ≤ D := (le_max_right _ _).trans (le_max_left _ _)
  have hD₃ : D₃ ≤ D := (le_max_left _ _).trans (le_max_right _ _)
  have hD₄ : D₄ ≤ D := (le_max_right _ _).trans (le_max_right _ _)
  have hcone1 : ε ≤ arg x := by rw [hxa]
  have hcone2 : arg x ≤ π - ε := by rw [hxa]; linarith
  set E := Real.exp (a / 2 / y) * Real.exp (2 * D * Real.sin ε / y)
  have hf : ∀ (f : ℂ → ℂ) (Cᵢ Bᵢ sᵢ Dᵢ Mᵢ : ℝ), Dᵢ ≤ D → y ≤ sᵢ →
      (∀ z : ℂ, z ≠ 0 → ε ≤ arg z → arg z ≤ π - ε → ‖z‖ ≤ sᵢ →
        ‖f z‖ ≤ Cᵢ * ‖z‖ ^ (-Bᵢ) * Real.exp (2 * Dᵢ * z.im / ‖z‖ ^ 2)) →
      (Cᵢ * y ^ (-Bᵢ) ≤ Mᵢ * Real.exp (a / 2 / y)) → ‖f x‖ ≤ Mᵢ * E := by
    intro f Cᵢ Bᵢ sᵢ Dᵢ Mᵢ hD hs hb hm
    have h1 := hb x hx0 hcone1 hcone2 (by rw [hxn]; exact hs)
    rw [hxn] at h1
    have h0 : 0 ≤ Cᵢ * y ^ (-Bᵢ) :=
      (mul_nonneg_iff_of_pos_right (Real.exp_pos _)).1 ((norm_nonneg _).trans h1)
    calc ‖f x‖ ≤ Cᵢ * y ^ (-Bᵢ) * Real.exp (2 * Dᵢ * x.im / y ^ 2) := h1
      _ ≤ Mᵢ * Real.exp (a / 2 / y) * Real.exp (2 * D * Real.sin ε / y) := by
          have hE' := hexpD Dᵢ hD
          rw [hxn] at hE'
          exact mul_le_mul hm hE' (Real.exp_pos _).le (h0.trans hm)
      _ = Mᵢ * E := by ring
  have hs' := hys
  have f1 := hf _ C₁ B₁ s₁ D₁ M₁ hD₁ (hs'.trans ((min_le_left _ _).trans (min_le_left _ _))) hb₁
    (hm₁ y hy hy1)
  have f2 := hf _ C₂ B₂ s₂ D₂ M₂ hD₂ (hs'.trans ((min_le_left _ _).trans (min_le_right _ _))) hb₂
    (hm₂ y hy hy1)
  have f3 := hf _ C₃ B₃ s₃ D₃ M₃ hD₃ (hs'.trans ((min_le_right _ _).trans (min_le_left _ _))) hb₃
    (hm₃ y hy hy1)
  have f4 := hf _ C₄ B₄ s₄ D₄ M₄ hD₄
    (hs'.trans ((min_le_right _ _).trans (min_le_right _ _))) hb₄ (hm₄ y hy hy1)
  have hB1 := n74_d_cor12_ii him n
  have hB2 := n74_d_cor12_ii him (n + 1)
  rw [show ((n + 1 : ℤ) : ℝ) + 1 = (n : ℝ) + 2 by push_cast; ring,
    show n + 1 + 1 = n + 2 by ring] at hB2
  have hs2 : 1 ≤ √2 := Real.one_le_sqrt.2 (by norm_num)
  have hE0 : 0 < E := by positivity
  have hup : ‖cB x (((n : ℝ) + 1) / 2)‖ + ‖cB x (((n : ℝ) + 2) / 2)‖ ≤ M * E := by
    beta_reduce at f1 f2 f3 f4
    have g1 : (‖cω (n74_d_p x) (n74_d_p x ^ (n + 1))‖ +
        ‖cω (n74_d_p x) (-(n74_d_p x ^ (n + 1)))‖) / √2 ≤ (M₁ + M₂) * E := by
      refine (div_le_div_of_nonneg_left (by positivity) one_pos hs2).trans ?_
      rw [div_one]; linarith
    have g2 : (‖cω (n74_d_p x) (n74_d_p x ^ (n + 2))‖ +
        ‖cω (n74_d_p x) (-(n74_d_p x ^ (n + 2)))‖) / √2 ≤ (M₃ + M₄) * E := by
      refine (div_le_div_of_nonneg_left (by positivity) one_pos hs2).trans ?_
      rw [div_one]; linarith
    simp only [M]; linarith
  -- compare
  have hlow2 : n74_d_κ⁻¹ * (Real.exp (a / y) * Real.exp (2 * D * Real.sin ε / y)) ≤
      ‖cB x (((n : ℝ) + 1) / 2)‖ + ‖cB x (((n : ℝ) + 2) / 2)‖ := by
    refine le_trans (le_of_eq ?_) (le_trans (mul_le_mul_of_nonneg_left (by linarith :
      (1 / 2 : ℝ) ≤ 1 - C * (2 * π * y)) (by positivity)) hL)
    rw [← Real.exp_add]
    have : a / y + 2 * D * Real.sin ε / y = Cl2 (π / 3) * Real.cos ε / (2 * π * y) := by
      simp only [a]; field_simp; ring
    rw [this]; ring
  have hfin : Real.exp (a / 2 / y) ≤ n74_d_κ * M := by
    have h1 := hlow2.trans hup
    have h2 : Real.exp (a / y) = Real.exp (a / 2 / y) * Real.exp (a / 2 / y) := by
      rw [← Real.exp_add]; ring_nf
    rw [h2] at h1
    have h3 : n74_d_κ⁻¹ * Real.exp (a / 2 / y) * E ≤ M * E := by
      calc n74_d_κ⁻¹ * Real.exp (a / 2 / y) * E = n74_d_κ⁻¹ * (Real.exp (a / 2 / y) *
            Real.exp (a / 2 / y) * Real.exp (2 * D * Real.sin ε / y)) := by simp only [E]; ring
        _ ≤ M * E := h1
    have h4 := le_of_mul_le_mul_right h3 hE0
    rwa [inv_mul_le_iff₀ hκ] at h4
  have hbig : n74_d_κ * M + 1 ≤ a / 2 / y := by
    rw [le_div_iff₀ hy]
    rw [le_div_iff₀ (by positivity)] at hya
    linarith [show (n74_d_κ * M + 1) * y = y * (2 * (n74_d_κ * M + 1)) / 2 by ring]
  have := Real.add_one_le_exp (a / 2 / y)
  linarith

/-- **v118 Corollary 12, given Theorem 122.** Let `n` be an integer. (i) On every sector
`ε₁ ≤ arg x ≤ arctan ½`: `max(|B_n|, |B_{n+1}|) ≥ κ⁻¹·exp(Cl₂·cos ε/|t|)·(1 + O(|t|))`, and the
sum of the moduli of `ω₀(±p^{n+1})`, `ω₀(±p^{n+2})` at `p = −e^{−t/2}` is at least
`(2√2/κ)·exp(Cl₂·cos ε/|t|)·(1 + O(|t|))`. (ii) At `p = −p₀`:
`|B_n| ≤ (|ω₀(p^{n+1})| + |ω₀(−p^{n+1})|)/√2`. (iii) The four functions `ω₀(±p^{n+1})`,
`ω₀(±p^{n+2})` of `x` (`p = −e^{πix}`) do not all have modular growth at the cusp `p = −1`.

Scope: Theorem 122 of v118 is the hypothesis `n74_d_thm122` (on `0 < arg x ≤ arctan ½`);
`t = −2πix`, `B_n = cB x ((n + 1)/2)`, `ω₀ = cω p`, modular growth is `n74_d_modGrowth`
(v121 §2, with `p = −e^{πix}`). The bounds of (i) are proved uniformly on `ε₁ ≤ arg x ≤ arctan ½`
for each `ε₁ > 0`, since `Ẽ₀ = 1 + O(|Q̃|)` is uniform only away from the real axis. Not
formalised: the conclusion of (iii) about the classes of functions, which needs the Lemma of
v28 (those classes have modular growth at every rational cusp).
[formalises: v118 Corollary 12 (i, ii and the growth statement of iii, given Theorem 122)] -/
theorem n74_d_cor12 (h : n74_d_thm122) (n : ℤ) :
    (∀ ε₁ : ℝ, 0 < ε₁ → ∃ C r₀ : ℝ, 0 < r₀ ∧ ∀ x : ℂ, x ≠ 0 → ε₁ ≤ arg x →
      arg x ≤ Real.arctan (1 / 2) → ‖x‖ ≤ r₀ →
      n74_d_κ⁻¹ * Real.exp (Cl2 (π / 3) * Real.cos (arg x) / ‖n74_d_t x‖) *
          (1 - C * ‖n74_d_t x‖) ≤
        max ‖cB x (((n : ℝ) + 1) / 2)‖ ‖cB x (((n : ℝ) + 2) / 2)‖ ∧
      2 * √2 * n74_d_κ⁻¹ * Real.exp (Cl2 (π / 3) * Real.cos (arg x) / ‖n74_d_t x‖) *
          (1 - C * ‖n74_d_t x‖) ≤
        ‖cω (n74_d_p x) (n74_d_p x ^ (n + 1))‖ + ‖cω (n74_d_p x) (-(n74_d_p x ^ (n + 1)))‖ +
          ‖cω (n74_d_p x) (n74_d_p x ^ (n + 2))‖ + ‖cω (n74_d_p x) (-(n74_d_p x ^ (n + 2)))‖) ∧
    (∀ x : ℂ, 0 < x.im → ‖cB x (((n : ℝ) + 1) / 2)‖ ≤
      (‖cω (n74_d_p x) (n74_d_p x ^ (n + 1))‖ +
        ‖cω (n74_d_p x) (-(n74_d_p x ^ (n + 1)))‖) / √2) ∧
    ¬ (n74_d_modGrowth (fun x ↦ cω (n74_d_p x) (n74_d_p x ^ (n + 1))) ∧
      n74_d_modGrowth (fun x ↦ cω (n74_d_p x) (-(n74_d_p x ^ (n + 1)))) ∧
      n74_d_modGrowth (fun x ↦ cω (n74_d_p x) (n74_d_p x ^ (n + 2))) ∧
      n74_d_modGrowth (fun x ↦ cω (n74_d_p x) (-(n74_d_p x ^ (n + 2))))) := by
  refine ⟨fun ε₁ hε₁ ↦ ?_, fun x hx ↦ n74_d_cor12_ii hx n, n74_d_cor12_iii h n⟩
  obtain ⟨C, r₀, hr₀, hb⟩ := n74_d_cor12_i h n hε₁
  refine ⟨C, r₀, hr₀, fun x hx he1 he2 hxr ↦ ?_⟩
  have h1 := hb x hx he1 he2 hxr
  have ha0 : 0 < arg x := lt_of_lt_of_le hε₁ he1
  have him : 0 < x.im := by
    rw [← Complex.norm_mul_sin_arg]
    exact mul_pos (norm_pos_iff.2 hx) (Real.sin_pos_of_pos_of_lt_pi ha0
      (by linarith [he2.trans n74_d_arctan_lt.le, Real.pi_pos]))
  have hB1 := n74_d_cor12_ii him n
  have hB2 := n74_d_cor12_ii him (n + 1)
  rw [show ((n + 1 : ℤ) : ℝ) + 1 = (n : ℝ) + 2 by push_cast; ring,
    show n + 1 + 1 = n + 2 by ring] at hB2
  have hs : 0 < √2 := by positivity
  rw [le_div_iff₀ hs] at hB1 hB2
  set L := 2 * n74_d_κ⁻¹ * Real.exp (Cl2 (π / 3) * Real.cos (arg x) / ‖n74_d_t x‖) *
    (1 - C * ‖n74_d_t x‖)
  constructor
  · have hm1 := le_max_left ‖cB x (((n : ℝ) + 1) / 2)‖ ‖cB x (((n : ℝ) + 2) / 2)‖
    have hm2 := le_max_right ‖cB x (((n : ℝ) + 1) / 2)‖ ‖cB x (((n : ℝ) + 2) / 2)‖
    have : n74_d_κ⁻¹ * Real.exp (Cl2 (π / 3) * Real.cos (arg x) / ‖n74_d_t x‖) *
        (1 - C * ‖n74_d_t x‖) = L / 2 := by simp only [L]; ring
    rw [this]; linarith
  · have : 2 * √2 * n74_d_κ⁻¹ * Real.exp (Cl2 (π / 3) * Real.cos (arg x) / ‖n74_d_t x‖) *
        (1 - C * ‖n74_d_t x‖) = L * √2 := by simp only [L]; ring
    rw [this]
    have h2 := mul_le_mul_of_nonneg_right h1 hs.le
    nlinarith

end MockTheta.N74
