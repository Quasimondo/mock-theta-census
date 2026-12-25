module

public import MockTheta.N63D3
public import QSeries.Ball.Series
public import QSeries.Ball.RatPoly
import Mathlib.Tactic

/-!
# The numerical remarks of v252 Theorem 279 (3): `|K(½)| = 1.5837`, maximum `1.6327` at `0.441`

Notation of `MockTheta.N63D3`: `u = 1 + 2W`, `A = Re u`, `B = Im u`. With
`p = |u + 1|²`, `s = |u|²` and `c = cos 2πa` one has (`n68_k_param`)

  `s² = 17 + 8c`,  `p² − (2s + 2)p + 16 = 0`,  `p ≤ 4` for `a ≤ ½`, `p ≥ 4` for `a ≥ ½`,

  `36D(p)³|K(a)|² = π²p²G(p)`,  `D = p² − 2p + 16`, `G = 5p⁴ − 31p³ + 252p² − 936p + 8320`,

so `|K|²/π²` is a rational function of the single variable `p ∈ [3/2, 21/2]`, increasing in
`a` on `(0, ½]` through `c`. The polynomial inequalities on intervals of `p` are certified by
`QSeries.Ball.RatPoly.check` (exact rational Taylor shifts and bisection, `decide +kernel`), the
values `cos 2πa` at `a = 0.44095, 0.441, 0.44105` by the ball arithmetic of `QSeries.Ball`.

* `n68_k_half`: `|K(½)|² = 247π²/972`, `1.58365 ≤ |K(½)| ≤ 1.58375`;
* `n68_k_le`: `|K(a)| ≤ 1.63275` on `(0, 1)`; `n68_k_ge`: `|K(0.441)| ≥ 1.63265`;
* `n68_k_argmax`: `|K(a)| < |K(0.441)|` for `0 < a < 1`, `|a − 0.441| ≥ 0.00005` (so every
  maximiser lies in `(0.44095, 0.44105)`; numerically `a* = 0.440984…`).
-/

@[expose] public section

open Complex
open scoped Real

noncomputable section

namespace MockTheta.N68

open MockTheta.N46 MockTheta.N63 QSeries.Ball QSeries.Ball.CBall QSeries.Ball.RatPoly

/-- `D(p) = p² − 2p + 16`. -/
def n68_k_D (p : ℝ) : ℝ := p ^ 2 - 2 * p + 16

/-- `G(p) = 5p⁴ − 31p³ + 252p² − 936p + 8320`. -/
def n68_k_G (p : ℝ) : ℝ := 5 * p ^ 4 - 31 * p ^ 3 + 252 * p ^ 2 - 936 * p + 8320

/-! ### Reduction to one real variable -/

/-- The algebra behind `n68_k_param`: `36D(p)³|K|² = π²p²G(p)` from `144s³|K|² = π²pQ`. -/
lemma n68_k_alg {A B c K2 P2 : ℝ} (hre : A ^ 2 - B ^ 2 = 1 + 4 * c)
    (hs2 : (A ^ 2 + B ^ 2) ^ 2 = 17 + 8 * c)
    (hK2 : 144 * (A ^ 2 + B ^ 2) ^ 3 * K2 = P2 * ((A + 1) ^ 2 + B ^ 2) *
      ((5 * (A ^ 2 - B ^ 2) - 11 / 2 * A + 5 / 2) ^ 2 + (B * (10 * A - 11 / 2)) ^ 2)) :
    36 * n68_k_D ((A + 1) ^ 2 + B ^ 2) ^ 3 * K2 =
      P2 * (((A + 1) ^ 2 + B ^ 2) ^ 2 * n68_k_G ((A + 1) ^ 2 + B ^ 2)) := by
  have hpq : ((A + 1) ^ 2 + B ^ 2) * ((A - 1) ^ 2 + B ^ 2) = 16 := by
    linear_combination hs2 - 2 * hre
  have hA : ((A + 1) ^ 2 + B ^ 2) * A = (((A + 1) ^ 2 + B ^ 2) ^ 2 - 16) / 4 := by
    linear_combination (-1 / 4 : ℝ) * hpq
  have hm : ((A + 1) ^ 2 + B ^ 2) * (A ^ 2 + B ^ 2) = (((A + 1) ^ 2 + B ^ 2) ^ 2 -
      2 * ((A + 1) ^ 2 + B ^ 2) + 16) / 2 := by
    linear_combination (1 / 2 : ℝ) * hpq
  have e1 : ((A + 1) ^ 2 + B ^ 2) ^ 4 * ((5 * (A ^ 2 - B ^ 2) - 11 / 2 * A + 5 / 2) ^ 2 +
      (B * (10 * A - 11 / 2)) ^ 2) = (10 * (((A + 1) ^ 2 + B ^ 2) * A) ^ 2 -
      5 * (((A + 1) ^ 2 + B ^ 2) * (A ^ 2 + B ^ 2)) * ((A + 1) ^ 2 + B ^ 2) -
      11 / 2 * (((A + 1) ^ 2 + B ^ 2) * A) * ((A + 1) ^ 2 + B ^ 2) +
      5 / 2 * ((A + 1) ^ 2 + B ^ 2) ^ 2) ^ 2 +
      ((((A + 1) ^ 2 + B ^ 2) * (A ^ 2 + B ^ 2)) * ((A + 1) ^ 2 + B ^ 2) -
        (((A + 1) ^ 2 + B ^ 2) * A) ^ 2) *
      (10 * (((A + 1) ^ 2 + B ^ 2) * A) - 11 / 2 * ((A + 1) ^ 2 + B ^ 2)) ^ 2 := by ring
  have hm2 := hm
  generalize ((A + 1) ^ 2 + B ^ 2) * A = pA at hA e1
  generalize ((A + 1) ^ 2 + B ^ 2) * (A ^ 2 + B ^ 2) = ps at hm e1
  generalize (A + 1) ^ 2 + B ^ 2 = p at hK2 hA hm hm2 e1 ⊢
  generalize A ^ 2 + B ^ 2 = s at hK2 hm2
  generalize (5 * (A ^ 2 - B ^ 2) - 11 / 2 * A + 5 / 2) ^ 2 + (B * (10 * A - 11 / 2)) ^ 2
    = Q at hK2 e1
  have key : p ^ 4 * Q = p ^ 2 * n68_k_G p / 2 := by
    rw [e1, hA, hm, n68_k_G]; ring
  have e2 : 36 * n68_k_D p ^ 3 * K2 = 2 * p ^ 3 * (144 * s ^ 3 * K2) := by
    rw [n68_k_D, show p ^ 2 - 2 * p + 16 = 2 * (p * s) by linarith]; ring
  rw [e2, hK2]
  linear_combination 2 * P2 * key

/-- `|K(a)|` through `p = |u + 1|²`, `s = |u|²`, `u = 1 + 2W`. -/
theorem n68_k_param {a : ℝ} (h0 : 0 < a) (h1 : a < 1) : ∃ p s : ℝ, 0 < p ∧ 0 ≤ s ∧
    s ^ 2 = 17 + 8 * Real.cos (2 * π * a) ∧ p ^ 2 - (2 * s + 2) * p + 16 = 0 ∧
    (a ≤ 1 / 2 → p ≤ 4) ∧ (1 / 2 ≤ a → 4 ≤ p) ∧
    36 * n68_k_D p ^ 3 * ‖n63_d_K a‖ ^ 2 = π ^ 2 * (p ^ 2 * n68_k_G p) := by
  obtain ⟨u, hu⟩ : ∃ u : ℂ, u = 1 + 2 * n46_W a := ⟨_, rfl⟩
  have hu0 : u ≠ 0 := hu ▸ n46_one_add_two_W_ne a
  have hsq : u ^ 2 = 1 + 4 * cexp ((-(2 * π * a) : ℝ) * I) := by
    rw [hu, n46_one_add_two_W_sq]; push_cast; ring_nf
  have hB : 0 < u.im := by
    have : u.im = 2 * (n46_W a).im := by simp [hu]
    rw [this]; linarith [n46_W_im_pos h0 h1]
  have hre : u.re ^ 2 - u.im ^ 2 = 1 + 4 * Real.cos (2 * π * a) := by
    have := congrArg Complex.re hsq
    rw [Complex.add_re, Complex.mul_re, Complex.exp_ofReal_mul_I_re] at this
    simp only [pow_two, Complex.mul_re] at this
    simp [Real.cos_neg] at this
    nlinarith [this]
  have him : 2 * u.re * u.im = -(4 * Real.sin (2 * π * a)) := by
    have := congrArg Complex.im hsq
    rw [Complex.add_im, Complex.mul_im, Complex.exp_ofReal_mul_I_im] at this
    simp only [pow_two, Complex.mul_im] at this
    simp [Real.sin_neg] at this
    nlinarith [this]
  have hcs := Real.sin_sq_add_cos_sq (2 * π * a)
  have hs2 : (u.re ^ 2 + u.im ^ 2) ^ 2 = 17 + 8 * Real.cos (2 * π * a) := by
    linear_combination (u.re ^ 2 - u.im ^ 2 + (1 + 4 * Real.cos (2 * π * a))) * hre +
      (2 * u.re * u.im - 4 * Real.sin (2 * π * a)) * him + 16 * hcs
  -- the norm of `K`
  have hK : ‖n63_d_K a‖ = π * ‖u + 1‖ * ‖5 * u ^ 2 - 11 / 2 * u + 5 / 2‖ / (12 * ‖u‖ ^ 3) := by
    rw [n63_d_K_eq, ← hu, norm_div, norm_neg, norm_mul, norm_mul, norm_mul, norm_mul, norm_pow,
      Complex.norm_real, Complex.norm_I, Real.norm_of_nonneg Real.pi_pos.le]
    norm_num
  have hn1 : ‖u + 1‖ ^ 2 = (u.re + 1) ^ 2 + u.im ^ 2 := by
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]; simp; ring
  have hn0 : ‖u‖ ^ 2 = u.re ^ 2 + u.im ^ 2 := by
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]; ring
  have hn3 : ‖5 * u ^ 2 - 11 / 2 * u + 5 / 2‖ ^ 2 =
      (5 * (u.re ^ 2 - u.im ^ 2) - 11 / 2 * u.re + 5 / 2) ^ 2 +
        (u.im * (10 * u.re - 11 / 2)) ^ 2 := by
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
    simp [pow_two]; ring
  have hun : 0 < ‖u‖ := norm_pos_iff.2 hu0
  have hK2 : 144 * (u.re ^ 2 + u.im ^ 2) ^ 3 * ‖n63_d_K a‖ ^ 2 =
      π ^ 2 * ((u.re + 1) ^ 2 + u.im ^ 2) *
        ((5 * (u.re ^ 2 - u.im ^ 2) - 11 / 2 * u.re + 5 / 2) ^ 2 +
          (u.im * (10 * u.re - 11 / 2)) ^ 2) := by
    rw [hK, div_pow, ← hn0, ← hn1, ← hn3]
    field_simp
    ring
  have hfin := n68_k_alg hre hs2 hK2
  have hpq : ((u.re + 1) ^ 2 + u.im ^ 2) * ((u.re - 1) ^ 2 + u.im ^ 2) = 16 := by
    linear_combination hs2 - 2 * hre
  have hp : 0 < (u.re + 1) ^ 2 + u.im ^ 2 := by positivity
  have hA : ((u.re + 1) ^ 2 + u.im ^ 2) * u.re = (((u.re + 1) ^ 2 + u.im ^ 2) ^ 2 - 16) / 4 := by
    linear_combination (-1 / 4 : ℝ) * hpq
  have hpi := Real.pi_pos
  refine ⟨_, _, hp, by positivity, hs2, by linear_combination -hpq, fun ha => ?_, fun ha => ?_,
    hfin⟩
  · have h2 : 2 * π * a ≤ π := by
      have := mul_le_mul_of_nonneg_left ha (by positivity : (0 : ℝ) ≤ 2 * π); linarith
    have hsn0 : 0 ≤ Real.sin (2 * π * a) :=
      Real.sin_nonneg_of_nonneg_of_le_pi (by positivity) h2
    have hA0 : u.re ≤ 0 := by
      by_contra h; push Not at h
      have := mul_pos (mul_pos two_pos h) hB; linarith
    have h16 : ((u.re + 1) ^ 2 + u.im ^ 2) ^ 2 ≤ 16 := by
      have := mul_nonpos_of_nonneg_of_nonpos hp.le hA0; linarith
    nlinarith only [h16, hp]
  · have h2 : π ≤ 2 * π * a := by
      have := mul_le_mul_of_nonneg_left ha (by positivity : (0 : ℝ) ≤ 2 * π); linarith
    have h3 : 2 * π * a ≤ 2 * π := by
      have := mul_le_mul_of_nonneg_left h1.le (by positivity : (0 : ℝ) ≤ 2 * π); linarith
    have hsn0 : Real.sin (2 * π * a) ≤ 0 := by
      rw [← Real.sin_sub_two_pi]
      exact Real.sin_nonpos_of_nonpos_of_neg_pi_le (by linarith) (by linarith)
    have hA0 : 0 ≤ u.re := by
      by_contra h; push Not at h
      have := mul_neg_of_neg_of_pos (mul_neg_of_pos_of_neg two_pos h) hB; linarith
    have h16 : 16 ≤ ((u.re + 1) ^ 2 + u.im ^ 2) ^ 2 := by
      have := mul_nonneg hp.le hA0; linarith
    nlinarith only [h16, hp]

/-! ### From `cos 2πa` to `p` -/

lemma n68_k_lt_of_cos {p s c r : ℝ} (hp : 0 < p) (hp4 : p ≤ 4) (hs : 0 ≤ s)
    (hsc : s ^ 2 = 17 + 8 * c) (hrel : p ^ 2 - (2 * s + 2) * p + 16 = 0) (hr : 0 < r)
    (hr4 : r ≤ 4) (h : ((r ^ 2 + 16 - 2 * r) / (2 * r)) ^ 2 < 17 + 8 * c) : p < r := by
  by_contra hpr
  push Not at hpr
  have ht : s ≤ (r ^ 2 + 16 - 2 * r) / (2 * r) := by
    rw [le_div_iff₀ (by positivity)]
    have h1 : (p - r) * (p * r - 16) ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos (by linarith) (by nlinarith)
    nlinarith
  have := pow_le_pow_left₀ hs ht 2
  linarith

lemma n68_k_gt_of_cos {p s c r : ℝ} (hp : 0 < p) (hp4 : p ≤ 4) (hs : 0 ≤ s)
    (hsc : s ^ 2 = 17 + 8 * c) (hrel : p ^ 2 - (2 * s + 2) * p + 16 = 0) (hr : 0 < r)
    (hr4 : r ≤ 4) (h : 17 + 8 * c < ((r ^ 2 + 16 - 2 * r) / (2 * r)) ^ 2) : r < p := by
  by_contra hpr
  push Not at hpr
  have ht0 : 0 ≤ (r ^ 2 + 16 - 2 * r) / (2 * r) := by
    apply div_nonneg _ (by positivity); nlinarith
  have ht : (r ^ 2 + 16 - 2 * r) / (2 * r) ≤ s := by
    rw [div_le_iff₀ (by positivity)]
    have h1 : 0 ≤ (r - p) * (16 - p * r) :=
      mul_nonneg (by linarith) (by nlinarith)
    nlinarith
  have := pow_le_pow_left₀ ht0 ht 2
  linarith

lemma n68_k_p_range {p s c : ℝ} (hp : 0 < p) (hs : 0 ≤ s) (hsc : s ^ 2 = 17 + 8 * c)
    (hc : c ≤ 1) (hrel : p ^ 2 - (2 * s + 2) * p + 16 = 0) : 3 / 2 ≤ p ∧ p ≤ 21 / 2 := by
  have hs5 : s ≤ 5 := by nlinarith
  constructor <;> nlinarith

/-! ### `cos 2πa` at three points, by ball arithmetic -/

/-- `pl/ql ≤ Re w ≤ ph/qh` for every `w` of the ball `y`. -/
def n68_k_reIn (o : Option CBall) (pl ql ph qh : ℤ) : Bool :=
  o.elim false fun y ↦
    decide (pl * S ≤ ql * (y.re - y.rad)) && decide (qh * (y.re + y.rad) ≤ ph * S)

lemma n68_k_reIn_spec {w : ℂ} {y : CBall} (hw : Mem w y) {pl ql ph qh : ℤ} (hql : 0 < ql)
    (hqh : 0 < qh) (h : n68_k_reIn (some y) pl ql ph qh = true) :
    (pl : ℝ) / ql ≤ w.re ∧ w.re ≤ (ph : ℝ) / qh := by
  simp only [n68_k_reIn, Option.elim, Bool.and_eq_true, decide_eq_true_eq] at h
  have hre : |w.re - (y.re : ℝ) / S| ≤ (y.rad : ℝ) / S := by
    have := Complex.abs_re_le_norm (w - y.c)
    simp only [Complex.sub_re] at this
    exact this.trans hw
  have hS := S_pos
  have h1 : (pl : ℝ) * S ≤ ql * (y.re - y.rad) := by exact_mod_cast h.1
  have h2 : (qh : ℝ) * (y.re + y.rad) ≤ ph * S := by exact_mod_cast h.2
  have hql' : (0 : ℝ) < ql := by exact_mod_cast hql
  have hqh' : (0 : ℝ) < qh := by exact_mod_cast hqh
  rw [abs_le] at hre
  have e1 : (y.re : ℝ) / S - y.rad / S ≤ w.re := by linarith
  have e2 : w.re ≤ (y.re : ℝ) / S + y.rad / S := by linarith
  constructor
  · rw [div_le_iff₀ hql']
    have : (pl : ℝ) ≤ ql * ((y.re - y.rad) / S) := by
      rw [mul_div_assoc', le_div_iff₀ hS]; linarith
    have e3 : ((y.re : ℝ) - y.rad) / S ≤ w.re := by rw [sub_div]; linarith
    nlinarith [mul_le_mul_of_nonneg_left e3 hql'.le]
  · rw [le_div_iff₀ hqh']
    have : (qh : ℝ) * ((y.re + y.rad) / S) ≤ ph := by
      rw [mul_div_assoc', div_le_iff₀ hS]; linarith
    have e3 : w.re ≤ ((y.re : ℝ) + y.rad) / S := by rw [add_div]; linarith
    nlinarith [mul_le_mul_of_nonneg_left e3 hqh'.le]

/-- `cos(πr)` from a ball check of `e^{iπr}`, `r = n/d`. -/
lemma n68_k_cos_of_check {n d pl ql ph qh : ℤ} (hd : 0 < d) (hql : 0 < ql) (hqh : 0 < qh)
    (h : n68_k_reIn (expB8 (mulI (mul piB (ofRat n d)))) pl ql ph qh = true) :
    (pl : ℝ) / ql ≤ Real.cos (π * (n / d)) ∧ Real.cos (π * (n / d)) ≤ (ph : ℝ) / qh := by
  have hm : Mem (I * (π * ((n : ℂ) / d))) (mulI (mul piB (ofRat n d))) :=
    mem_mulI (mem_mul mem_pi (mem_ofRat n hd))
  cases he : expB8 (mulI (mul piB (ofRat n d))) with
  | none => rw [he] at h; cases h
  | some y =>
    rw [he] at h
    have := n68_k_reIn_spec (mem_expB8 hm he) hql hqh h
    have e : I * (π * ((n : ℂ) / d)) = ((π * (n / d) : ℝ) : ℂ) * I := by push_cast; ring
    rwa [e, Complex.exp_ofReal_mul_I_re] at this

lemma n68_k_cos_L : (-465978627151 / 500000000000 : ℝ) ≤ Real.cos (2 * π * 0.44095) := by
  have h := (n68_k_cos_of_check (n := 88190) (d := 100000) (pl := -465978627151)
    (ql := 500000000000) (ph := 1) (qh := 1) (by norm_num) (by norm_num) (by norm_num)
    (by decide +kernel)).1
  convert h using 2 <;> push_cast <;> ring

lemma n68_k_cos_R : Real.cos (2 * π * 0.44105) ≤ (-932184878623 / 1000000000000 : ℝ) := by
  have h := (n68_k_cos_of_check (n := 88210) (d := 100000) (pl := -1) (ql := 1)
    (ph := -932184878623) (qh := 1000000000000) (by norm_num) (by norm_num) (by norm_num)
    (by decide +kernel)).2
  convert h using 2 <;> push_cast <;> ring

lemma n68_k_cos_0 : (-932071112459 / 1000000000000 : ℝ) ≤ Real.cos (2 * π * 0.441) ∧
    Real.cos (2 * π * 0.441) ≤ (-466035556229 / 500000000000 : ℝ) := by
  have h := n68_k_cos_of_check (n := 882) (d := 1000) (pl := -932071112459)
    (ql := 1000000000000) (ph := -466035556229) (qh := 500000000000) (by norm_num)
    (by norm_num) (by norm_num) (by decide +kernel)
  have e : π * ((882 : ℤ) / (1000 : ℤ) : ℝ) = 2 * π * 0.441 := by push_cast; ring
  rw [e] at h
  exact_mod_cast h

/-! ### Polynomial inequalities in `p` -/

/-- `36·1.63275²·D³ − 3.141593²·p²G`. -/
def n68_k_Pup : List ℚ := [6142170384/15625, -2303313894/15625, 15652232865563/1562500000,
  -1244541336665067/125000000000, 817785969358113/250000000000,
  -269870669592881/1000000000000, 9324675872351/200000000000]

/-- `36·L·D³ − p²G`, `L = 0.270087045`. -/
def n68_k_PL : List ℚ := [15557013792/390625, -5833880172/390625, 158470043/156250,
  -252156681/250000, 828470043/2500000, -683470043/25000000, 236156681/50000000]

lemma n68_k_Pup_eval (p : ℝ) : evalR n68_k_Pup p =
    36 * (1.63275 : ℝ) ^ 2 * n68_k_D p ^ 3 - (3.141593 : ℝ) ^ 2 * (p ^ 2 * n68_k_G p) := by
  simp only [n68_k_Pup, evalR_cons, evalR_nil, n68_k_D, n68_k_G]; push_cast; ring

lemma n68_k_PL_eval (p : ℝ) : evalR n68_k_PL p =
    36 * (0.270087045 : ℝ) * n68_k_D p ^ 3 - p ^ 2 * n68_k_G p := by
  simp only [n68_k_PL, evalR_cons, evalR_nil, n68_k_D, n68_k_G]; push_cast; ring

lemma n68_k_Pup_pos {p : ℝ} (h1 : 3 / 2 ≤ p) (h2 : p ≤ 21 / 2) :
    (3.141593 : ℝ) ^ 2 * (p ^ 2 * n68_k_G p) < 36 * (1.63275 : ℝ) ^ 2 * n68_k_D p ^ 3 := by
  have h := check_spec (cs := n68_k_Pup) (l := 3 / 2) (r := 21 / 2) (n := 9) (by decide +kernel)
    (x := p) (by push_cast; linarith) (by push_cast; linarith)
  rw [n68_k_Pup_eval] at h
  linarith

lemma n68_k_left {p : ℝ} (h1 : 3 / 2 ≤ p) (h2 : p ≤ 16195119461 / 5000000000) :
    p ^ 2 * n68_k_G p < 36 * (0.270087045 : ℝ) * n68_k_D p ^ 3 := by
  have h := check_spec (cs := n68_k_PL) (l := 3 / 2) (r := 16195119461 / 5000000000) (n := 0)
    (by decide +kernel) (x := p) (by push_cast; linarith) (by push_cast; linarith)
  rw [n68_k_PL_eval] at h
  linarith

lemma n68_k_right {p : ℝ} (h1 : 32401476463 / 10000000000 ≤ p) (h2 : p ≤ 21 / 2) :
    p ^ 2 * n68_k_G p < 36 * (0.270087045 : ℝ) * n68_k_D p ^ 3 := by
  have h := check_spec (cs := n68_k_PL) (l := 32401476463 / 10000000000) (r := 21 / 2) (n := 0)
    (by decide +kernel) (x := p) (by push_cast; linarith) (by push_cast; linarith)
  rw [n68_k_PL_eval] at h
  linarith

lemma n68_k_mid {p : ℝ} (h1 : 8098964249 / 2500000000 ≤ p)
    (h2 : p ≤ 32395856997 / 10000000000) :
    36 * (0.270087045 : ℝ) * n68_k_D p ^ 3 < p ^ 2 * n68_k_G p := by
  have h := check_spec (cs := n68_k_PL.map (- ·)) (l := 8098964249 / 2500000000)
    (r := 32395856997 / 10000000000) (n := 0) (by decide +kernel) (x := p)
    (by push_cast; linarith) (by push_cast; linarith)
  rw [evalR_map_neg, n68_k_PL_eval] at h
  linarith

end MockTheta.N68
