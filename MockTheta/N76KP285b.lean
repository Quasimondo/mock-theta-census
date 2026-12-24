module

public import MockTheta.N76KBall
public import MockTheta.N76KP285
import Mathlib.Tactic

/-!
# v225 Lemma P285 (b): the points `x_♭ = −1.47` and `p`

`f = n71_fi` on a ball through `li2eB` of `QSeries.Ball.Dilog` (`n76_kk_fiA`): it uses the
euclidean bound of the ball in the powers, so that the summation by parts with `1000` terms
reaches `|f(x_♭)|` to `1.3·10⁻⁵` on the unit circle; `A₁ = iV/2` from `n71_c_mem_A1`
(`V` to `10⁻¹¹`). `arg` is compared with `π/3` through `arg w = arctan(Im w/Re w)` and
`|arctan a − arctan b| ≤ |a − b|` (`a, b ≥ 0`).
-/

@[expose] public section

open Complex Set Metric
open scoped Real

noncomputable section

namespace MockTheta.N76

open QSeries.Ball QSeries.Ball.CBall MockTheta.N71

/-- `π/2` as a ball. -/
def n76_kk_hpB : CBall := divInt piB 2

lemma n76_kk_mem_hp : Mem ((π : ℂ) / 2) n76_kk_hpB := by
  have := mem_divInt mem_pi (d := 2) (by norm_num)
  rw [n76_kk_hpB]; convert this using 1

/-- `f = n71_fi` on the ball `U` through `li2eB`. -/
def n76_kk_fiA (U : CBall) (ρ : ℤ) (N : ℕ) : Option CBall :=
  (li2eB (add U n76_kk_hpB) ρ N).map fun L ↦
    add (add n71_c_A1B (divInt (mul U U) 2)) (neg (divInt L 2))

lemma n76_kk_mem_fiA {u : ℂ} {U y : CBall} (hu : Mem u U) (h0 : -(π / 2) < u.re)
    (h1 : u.re < 3 * π / 2) {ρ : ℤ} {N : ℕ} (h : n76_kk_fiA U ρ N = some y) :
    Mem (n71_fi u) y := by
  unfold n76_kk_fiA at h
  obtain ⟨L, hL, rfl⟩ := Option.map_eq_some_iff.1 h
  have hw := mem_add hu n76_kk_mem_hp
  have hLm := n76_gd_mem_Li2c_exp hw (by simp; linarith) (by simp; linarith) hL
  have := mem_add (mem_add n71_c_mem_A1 (mem_divInt (mem_mul hu hu) (d := 2) (by norm_num)))
    (mem_neg (mem_divInt hLm (d := 2) (by norm_num)))
  convert this using 1
  rw [n71_fi, V189.PhiIc, V211.I_mul_cexp]; push_cast; ring

/-! ### Norms, real and imaginary parts, arguments from a ball -/

lemma n76_kk_bnorm_le {z : ℂ} {y : CBall} (hz : Mem z y) {K : ℤ} (hK0 : 0 ≤ K)
    (hK : y.re ^ 2 + y.im ^ 2 ≤ K ^ 2) : ‖z‖ ≤ ((K + y.rad : ℤ) : ℝ) / S := by
  have hS := S_pos
  have hc : ‖y.c‖ ≤ (K : ℝ) / S := by
    have h2 : ‖y.c‖ ^ 2 ≤ ((K : ℝ) / S) ^ 2 := by
      rw [Complex.sq_norm, Complex.normSq_apply, div_pow]
      simp only [c]
      have : ((y.re ^ 2 + y.im ^ 2 : ℤ) : ℝ) ≤ ((K ^ 2 : ℤ) : ℝ) := by exact_mod_cast hK
      push_cast at this
      rw [le_div_iff₀ (by positivity)]; field_simp; nlinarith
    exact (pow_le_pow_iff_left₀ (norm_nonneg _) (by positivity) (by norm_num)).1 h2
  have := norm_sub_norm_le z y.c
  unfold Mem at hz
  push_cast; rw [add_div]; linarith

lemma n76_kk_bnorm_ge {z : ℂ} {y : CBall} (hz : Mem z y) {K : ℤ} (hK0 : 0 ≤ K)
    (hK : K ^ 2 ≤ y.re ^ 2 + y.im ^ 2) : ((K - y.rad : ℤ) : ℝ) / S ≤ ‖z‖ := by
  have hS := S_pos
  have hc : (K : ℝ) / S ≤ ‖y.c‖ := by
    have h2 : ((K : ℝ) / S) ^ 2 ≤ ‖y.c‖ ^ 2 := by
      rw [Complex.sq_norm, Complex.normSq_apply, div_pow]
      simp only [c]
      have : ((K ^ 2 : ℤ) : ℝ) ≤ ((y.re ^ 2 + y.im ^ 2 : ℤ) : ℝ) := by exact_mod_cast hK
      push_cast at this
      rw [div_le_iff₀ (by positivity)]; field_simp; nlinarith
    exact (pow_le_pow_iff_left₀ (by positivity) (norm_nonneg _) (by norm_num)).1 h2
  have := norm_sub_norm_le y.c z
  rw [norm_sub_rev] at this
  unfold Mem at hz
  push_cast; rw [sub_div]; linarith

lemma n76_kk_arctan_sub {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    |Real.arctan a - Real.arctan b| ≤ |a - b| := by
  have hab : 0 ≤ a * b := mul_nonneg ha hb
  have e : Real.arctan a - Real.arctan b = Real.arctan ((a - b) / (1 + a * b)) := by
    rw [sub_eq_add_neg, ← Real.arctan_neg, Real.arctan_add (by nlinarith)]
    congr 1; ring
  rw [e]
  refine Real.abs_arctan_le_abs.trans ?_
  rw [abs_div, abs_of_pos (by linarith : (0 : ℝ) < 1 + a * b)]
  exact div_le_self (abs_nonneg _) (by linarith)

lemma n76_kk_arg_eq {z : ℂ} (hz : 0 < z.re) : arg z = Real.arctan (z.im / z.re) := by
  have hz0 : z ≠ 0 := fun h ↦ by rw [h] at hz; simp at hz
  have hθ := abs_lt.1 (abs_arg_lt_pi_div_two_iff.2 (Or.inl hz))
  rw [← tan_arg, Real.arctan_tan hθ.1 hθ.2]

/-! ### The two points -/

/-- The point `p = 0.475371213849 + 0.347123554234·i`. -/
def n76_kk_p : ℂ :=
  ((475371213849 : ℤ) : ℂ) / ((10 ^ 12 : ℤ) : ℂ) +
    I * (((347123554234 : ℤ) : ℂ) / ((10 ^ 12 : ℤ) : ℂ))

lemma n76_kk_p_re : n76_kk_p.re = 0.475371213849 := by
  simp [n76_kk_p]; norm_num

lemma n76_kk_p_im : n76_kk_p.im = 0.347123554234 := by
  simp [n76_kk_p]; norm_num

lemma n76_kk_mem_p : Mem n76_kk_p (n71_c_ptB 475371213849 347123554234 (10 ^ 12)) :=
  n71_c_mem_ptB _ _ (by norm_num)

lemma n76_kk_mem_xb : Mem (-1.47 : ℂ) (ofRat (-147) 100) := by
  have := mem_ofRat (-147) (q := 100) (by norm_num)
  convert this using 1; push_cast; norm_num

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
-- a kernel evaluation of the ball arithmetic
lemma n76_kk_xb_ok : n76_kk_isB (n76_kk_fiA (ofRat (-147) 100) 0 1000)
    ⟨6195833069522408198, 6298160278002098954, 236278872022654⟩ = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
-- a kernel evaluation of the ball arithmetic
lemma n76_kk_p_ok : n76_kk_isB (n76_kk_fiA (n71_c_ptB 475371213849 347123554234 (10 ^ 12))
    13100000000000000000 80) ⟨4334984857316452427, 7508414022929497971, 121223051⟩ = true := by
  decide +kernel

lemma n76_kk_fxb : Mem (n71_fi (-1.47))
    ⟨6195833069522408198, 6298160278002098954, 236278872022654⟩ := by
  have := Real.pi_gt_d2
  exact n76_kk_mem_fiA n76_kk_mem_xb (by norm_num; linarith) (by norm_num; linarith)
    (n76_kk_isB_spec n76_kk_xb_ok)

lemma n76_kk_fp : Mem (n71_fi n76_kk_p) ⟨4334984857316452427, 7508414022929497971, 121223051⟩ := by
  have := Real.pi_gt_d2
  exact n76_kk_mem_fiA n76_kk_mem_p (by rw [n76_kk_p_re]; linarith)
    (by rw [n76_kk_p_re]; linarith) (n76_kk_isB_spec n76_kk_p_ok)

lemma n76_kk_sqrt3 : (1.7320508075688772 : ℝ) ≤ √3 ∧ √3 ≤ 1.7320508075688773 := by
  constructor
  · exact Real.le_sqrt_of_sq_le (by norm_num)
  · exact Real.sqrt_le_iff.2 ⟨by norm_num, by norm_num⟩

/-- **Lemma P285 (b)** of v225: `x_♭ = −1.47` (`x̂_♭ = x_♭ + π/2 ≈ 0.1008`) has
`Re f(x_♭) > 0`, `Im f(x_♭) > 0`, `|f(x_♭)| ≤ 0.4790`; `p = 0.475371213849 + 0.347123554234·i` lies
in `G″`, `Ξ* = f(p) = ρ*e^{iθ*}` with `|ρ* − 0.47| < 10⁻⁹`, `|θ* − π/3| < 10⁻⁹`, `Im p > 0.3`
and `Re p̂ > π/3`.

Scope: `ρ* = |f(p)|`, `θ* = arg f(p)`; `x̂_♭` is bracketed by `0.1007 < x̂_♭ < 0.1009`.

[formalises: v225 Lemma P285 (b)] -/
theorem n76_lemP285_b :
    0.1007 < -1.47 + π / 2 ∧ -1.47 + π / 2 < 0.1009 ∧
    0 < (n71_fi (-1.47)).re ∧ 0 < (n71_fi (-1.47)).im ∧ ‖n71_fi (-1.47)‖ ≤ 0.4790 ∧
    n76_kk_p ∈ n76_kk_Gpp ∧ |‖n71_fi n76_kk_p‖ - 0.47| < 1e-9 ∧
    |arg (n71_fi n76_kk_p) - π / 3| < 1e-9 ∧ 0.3 < n76_kk_p.im ∧ π / 3 < n76_kk_p.re + π / 2 := by
  have hpi := Real.pi_gt_d6
  have hpi' := Real.pi_lt_d6
  have hS : (S : ℝ) = 18446744073709551616 := by norm_num [S]
  obtain ⟨x1, x2, x3, x4⟩ := n71_c_re_im_bounds n76_kk_fxb
  obtain ⟨p1, p2, p3, p4⟩ := n71_c_re_im_bounds n76_kk_fp
  have xn := n76_kk_bnorm_le n76_kk_fxb (K := 8834883718125040673) (by norm_num) (by norm_num)
  have pn1 := n76_kk_bnorm_le n76_kk_fp (K := 8669969714646486070) (by norm_num) (by norm_num)
  have pn2 := n76_kk_bnorm_ge n76_kk_fp (K := 8669969714646486069) (by norm_num) (by norm_num)
  simp only at x1 x2 x3 x4 p1 p2 p3 p4 xn pn1 pn2
  rw [hS] at x1 x2 x3 x4 p1 p2 p3 p4 xn pn1 pn2
  norm_num at x1 x2 x3 x4 p1 p2 p3 p4 xn pn1 pn2
  have hre : 0 < (n71_fi n76_kk_p).re := by linarith
  refine ⟨by linarith, by linarith, by linarith, by linarith, by linarith, ?_, ?_, ?_, ?_, ?_⟩
  · refine ⟨?_, ?_, ?_, ?_⟩ <;> norm_num [n76_kk_p_re, n76_kk_p_im]
  · rw [abs_lt]; constructor <;> linarith
  · obtain ⟨s1, s2⟩ := n76_kk_sqrt3
    rw [n76_kk_arg_eq hre, ← Real.arctan_sqrt_three]
    refine lt_of_le_of_lt (n76_kk_arctan_sub (div_nonneg (by linarith) hre.le)
      (Real.sqrt_nonneg 3)) ?_
    set a := (n71_fi n76_kk_p).re
    set b := (n71_fi n76_kk_p).im
    have q1 : b / a ≤ 7508414023050721022 / 4334984857195229376 := by
      rw [div_le_div_iff₀ hre (by norm_num)]; nlinarith
    have q2 : 7508414022808274920 / 4334984857437675478 ≤ b / a := by
      rw [div_le_div_iff₀ (by norm_num) hre]; nlinarith
    rw [abs_lt]; constructor <;> norm_num at q1 q2 ⊢ <;> linarith
  · rw [n76_kk_p_im]; norm_num
  · rw [n76_kk_p_re]; linarith

end MockTheta.N76
