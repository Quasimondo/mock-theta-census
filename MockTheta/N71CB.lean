module

public import MockTheta.N71CBall
import Mathlib.Tactic

/-!
# Lemma P269 (b) of v218: the point `p` and `Ξ* = f(p)`

`p = 0.369790446711 + 0.304340200999·i ∈ G_i`; in ball arithmetic (110 terms of `Li₂`),
`Ξ* = f(p)` lies in a disc of radius `6·10⁻¹²` about `0.1875000000000565 + 0.3247595264189i`,
so `|‖Ξ*‖ − 0.375| < 10⁻⁹` and `|arg Ξ* − π/3| < 10⁻⁹` (`n71_c_Xi`); `Re p̂ > π/3` and
`8.91° ≤ arg p̂ ≤ 8.92°` for `p̂ = p + π/2` (`n71_c_phat`; the value is `8.9130°`).
-/

@[expose] public section

open Complex

noncomputable section

namespace MockTheta.N71

open QSeries.Ball QSeries.Ball.CBall

/-- A ball computation with a given result. -/
def n71_c_eqB (o : Option CBall) (a b r : ℤ) : Bool :=
  match o with
  | some y => decide (y.re = a ∧ y.im = b ∧ y.rad = r)
  | none => false

lemma n71_c_eqB_spec {o : Option CBall} {a b r : ℤ} (h : n71_c_eqB o a b r = true) :
    o = some ⟨a, b, r⟩ := by
  cases o with
  | none => simp [n71_c_eqB] at h
  | some y =>
    simp only [n71_c_eqB, decide_eq_true_eq] at h
    obtain ⟨h1, h2, h3⟩ := h
    cases y; simp_all

/-- The point `p` of Lemma P269 (b). -/
def n71_c_p : ℂ := ⟨0.369790446711, 0.304340200999⟩

/-- `Ξ* = f(p)`. -/
def n71_c_Xi : ℂ := n71_fi n71_c_p

/-- The ball of `p`. -/
def n71_c_pB : CBall := n71_c_ptB 369790446711 304340200999 (10 ^ 12)

lemma n71_c_mem_p : Mem n71_c_p n71_c_pB := by
  have h := n71_c_mem_ptB 369790446711 304340200999 (d := 10 ^ 12) (by norm_num)
  unfold n71_c_pB
  convert h using 1
  apply Complex.ext <;> simp [n71_c_p] <;> norm_num

lemma n71_c_p_mem : n71_c_p ∈ n71_Gi := by
  simp only [n71_Gi, n71_c_p, Set.mem_ofPred_eq]; norm_num

lemma n71_c_Xi_ball_eq : n71_c_eqB (n71_c_fiB n71_c_pB 13608163103175536227 110)
    3458764513821583497 5990755869352183042 92311501 = true := by decide +kernel

lemma n71_c_Xi_mem : Mem n71_c_Xi ⟨3458764513821583497, 5990755869352183042, 92311501⟩ :=
  n71_c_mem_fiB n71_c_mem_p (n71_c_eqB_spec n71_c_Xi_ball_eq)

/-- Rational bounds for `Ξ*`. -/
lemma n71_c_Xi_re_im : (0.187499999994 : ℝ) ≤ n71_c_Xi.re ∧ n71_c_Xi.re ≤ 0.187500000007 ∧
    (0.324759526413 : ℝ) ≤ n71_c_Xi.im ∧ n71_c_Xi.im ≤ 0.324759526425 := by
  obtain ⟨h1, h2, h3, h4⟩ := n71_c_re_im_bounds n71_c_Xi_mem
  simp only [S] at h1 h2 h3 h4
  norm_num at h1 h2 h3 h4
  refine ⟨by linarith, by linarith, by linarith, by linarith⟩

/-- `sin(π/3 − ε) ≤ …`, `cos(π/3 − ε) ≥ …` and the same at `π/3 + ε` (`0 < ε ≤ 1`). -/
lemma n71_c_trig_near_pi3 {ε : ℝ} (h0 : 0 < ε) :
    Real.sin (Real.pi / 3 - ε) ≤ √3 / 2 - (ε - ε ^ 3 / 6) / 2 ∧
    (1 - ε ^ 2 / 2) / 2 + √3 / 2 * (ε - ε ^ 3 / 6) ≤ Real.cos (Real.pi / 3 - ε) ∧
    Real.cos (Real.pi / 3 + ε) ≤ 1 / 2 - √3 / 2 * (ε - ε ^ 3 / 6) ∧
    √3 / 2 * (1 - ε ^ 2 / 2) + (ε - ε ^ 3 / 6) / 2 ≤ Real.sin (Real.pi / 3 + ε) := by
  have hs := (Real.sin_gt_sub_cube h0).le
  have hc := Real.one_sub_sq_div_two_le_cos (x := ε)
  have hc1 := Real.cos_le_one ε
  have h3 : 0 ≤ √3 := Real.sqrt_nonneg 3
  rw [Real.sin_sub, Real.cos_sub, Real.cos_add, Real.sin_add, Real.sin_pi_div_three,
    Real.cos_pi_div_three]
  refine ⟨by nlinarith, by nlinarith, by nlinarith, by nlinarith⟩

/-- **`Ξ* = ρ*e^{iθ*}` with `|ρ* − 0.375| < 10⁻⁹` and `|θ* − π/3| < 10⁻⁹`.** -/
theorem n71_c_Xi_polar : |‖n71_c_Xi‖ - 0.375| < 1 / 10 ^ 9 ∧
    |arg n71_c_Xi - Real.pi / 3| < 1 / 10 ^ 9 := by
  obtain ⟨h1, h2, h3, h4⟩ := n71_c_Xi_re_im
  obtain ⟨s1, s2⟩ := n71_c_sqrt3
  have hre : 0 < n71_c_Xi.re := by linarith
  constructor
  · have hn : ‖n71_c_Xi‖ ^ 2 = n71_c_Xi.re ^ 2 + n71_c_Xi.im ^ 2 := by
      rw [Complex.sq_norm, Complex.normSq_apply]; ring
    have hlo : (0.375 - 1 / 10 ^ 10 : ℝ) ^ 2 ≤ ‖n71_c_Xi‖ ^ 2 := by rw [hn]; nlinarith
    have hhi : ‖n71_c_Xi‖ ^ 2 ≤ (0.375 + 1 / 10 ^ 10 : ℝ) ^ 2 := by rw [hn]; nlinarith
    have a := (pow_le_pow_iff_left₀ (by norm_num) (norm_nonneg _) (by norm_num)).1 hlo
    have b := (pow_le_pow_iff_left₀ (norm_nonneg _) (by norm_num) (by norm_num)).1 hhi
    rw [abs_lt]; constructor <;> norm_num at a b ⊢ <;> linarith
  · set ε : ℝ := 9 / 10 ^ 10 with hε
    have hε0 : 0 < ε := by norm_num [hε]
    obtain ⟨t1, t2, t3, t4⟩ := n71_c_trig_near_pi3 hε0
    have hp := Real.pi_gt_three
    have hp' := Real.pi_lt_four
    have lo : Real.pi / 3 - ε ≤ arg n71_c_Xi := by
      refine n71_c_le_arg hre (by linarith) (by norm_num [hε]; linarith) ?_
      have e1 : Real.sin (Real.pi / 3 - ε) * n71_c_Xi.re ≤
          (√3 / 2 - (ε - ε ^ 3 / 6) / 2) * n71_c_Xi.re := mul_le_mul_of_nonneg_right t1 hre.le
      have e2 : ((1 - ε ^ 2 / 2) / 2 + √3 / 2 * (ε - ε ^ 3 / 6)) * n71_c_Xi.im ≤
          Real.cos (Real.pi / 3 - ε) * n71_c_Xi.im :=
        mul_le_mul_of_nonneg_right t2 (by linarith)
      refine e1.trans (le_trans ?_ e2)
      simp only [hε]; nlinarith
    have hi : arg n71_c_Xi ≤ Real.pi / 3 + ε := by
      refine n71_c_arg_le hre (by linarith) (by norm_num [hε]; linarith) ?_
      have e1 : Real.cos (Real.pi / 3 + ε) * n71_c_Xi.im ≤
          (1 / 2 - √3 / 2 * (ε - ε ^ 3 / 6)) * n71_c_Xi.im :=
        mul_le_mul_of_nonneg_right t3 (by linarith)
      have e2 : (√3 / 2 * (1 - ε ^ 2 / 2) + (ε - ε ^ 3 / 6) / 2) * n71_c_Xi.re ≤
          Real.sin (Real.pi / 3 + ε) * n71_c_Xi.re := mul_le_mul_of_nonneg_right t4 hre.le
      refine e1.trans (le_trans ?_ e2)
      simp only [hε]; nlinarith
    rw [abs_lt]; constructor <;> norm_num [hε] at lo hi ⊢ <;> linarith

/-! ### `p̂ = p + π/2` -/

/-- The ball of `e^{iθ}`, `θ = kπ/m`. -/
def n71_c_angB (k m : ℤ) : Option CBall := expB8 (mulI (divInt (mul (ofRat k 1) piB) m))

lemma n71_c_mem_angB {k m : ℤ} (hm : 0 < m) {y : CBall} (h : n71_c_angB k m = some y) :
    Mem (cexp (((k * Real.pi / m : ℝ)) * I)) y := by
  have h1 := mem_divInt (mem_mul (mem_ofRat k (q := 1) one_pos) mem_pi) hm
  have h2 := mem_expB8 (mem_mulI h1) h
  convert h2 using 2
  push_cast; ring

/-- `cos θ` and `sin θ` from the ball of `e^{iθ}`. -/
lemma n71_c_cos_sin_bounds {θ : ℝ} {y : CBall} (h : Mem (cexp (θ * I)) y) :
    ((y.re - y.rad : ℤ) : ℝ) / S ≤ Real.cos θ ∧ Real.cos θ ≤ ((y.re + y.rad : ℤ) : ℝ) / S ∧
      ((y.im - y.rad : ℤ) : ℝ) / S ≤ Real.sin θ ∧ Real.sin θ ≤ ((y.im + y.rad : ℤ) : ℝ) / S := by
  have := n71_c_re_im_bounds h
  rwa [exp_ofReal_mul_I_re, exp_ofReal_mul_I_im] at this

lemma n71_c_ang891 : n71_c_eqB (n71_c_angB 891 18000) 18224144421348055625 2857083658345867442
    1819 = true := by decide +kernel

lemma n71_c_ang892 : n71_c_eqB (n71_c_angB 892 18000) 18223645488612564816 2860264328048961408
    1819 = true := by decide +kernel

/-- The ball of `p̂`. -/
lemma n71_c_phB : n71_c_eqB (some (add n71_c_pB (divInt piB 2))) 35797507563689038371
    5614085799169877010 6 = true := by decide +kernel

/-- **`Re p̂ > π/3` and `8.91° ≤ arg p̂ ≤ 8.92°`** (`p̂ = p + π/2`; the value is `8.9130°`). -/
theorem n71_c_phat : Real.pi / 3 < (n71_c_p + (Real.pi / 2 : ℝ)).re ∧
    891 / 18000 * Real.pi ≤ arg (n71_c_p + (Real.pi / 2 : ℝ)) ∧
    arg (n71_c_p + (Real.pi / 2 : ℝ)) ≤ 892 / 18000 * Real.pi := by
  have hp := Real.pi_gt_three
  have hp' := Real.pi_lt_four
  have hP : Mem (n71_c_p + (Real.pi / 2 : ℝ)) ⟨35797507563689038371, 5614085799169877010, 6⟩ := by
    have := mem_add n71_c_mem_p (mem_divInt mem_pi (d := 2) (by norm_num))
    rw [← Option.some_inj.1 (n71_c_eqB_spec n71_c_phB)]
    convert this using 2; push_cast; ring
  obtain ⟨r1, r2, i1, i2⟩ := n71_c_re_im_bounds hP
  obtain ⟨a1, a2, a3, a4⟩ := n71_c_cos_sin_bounds
    (n71_c_mem_angB (by norm_num) (n71_c_eqB_spec n71_c_ang891))
  obtain ⟨b1, b2, b3, b4⟩ := n71_c_cos_sin_bounds
    (n71_c_mem_angB (by norm_num) (n71_c_eqB_spec n71_c_ang892))
  simp only [S] at r1 r2 i1 i2 a1 a2 a3 a4 b1 b2 b3 b4
  norm_num at r1 r2 i1 i2 a1 a2 a3 a4 b1 b2 b3 b4
  have e1 : (891 * Real.pi / 18000 : ℝ) = 891 / 18000 * Real.pi := by ring
  have e2 : (892 * Real.pi / 18000 : ℝ) = 892 / 18000 * Real.pi := by ring
  rw [e1] at a1 a2 a3 a4
  rw [e2] at b1 b2 b3 b4
  have hr : (n71_c_p + ((Real.pi / 2 : ℝ) : ℂ)).re = n71_c_p.re + Real.pi / 2 := by simp
  have hi : (n71_c_p + ((Real.pi / 2 : ℝ) : ℂ)).im = n71_c_p.im := by simp
  have hre : 0 < (n71_c_p + (Real.pi / 2 : ℝ)).re := by rw [hr]; linarith
  refine ⟨?_, ?_, ?_⟩
  · have := Real.pi_lt_d2; rw [hr]; linarith
  · refine n71_c_le_arg hre (by nlinarith) (by nlinarith) ?_
    rw [hr, hi]; nlinarith
  · refine n71_c_arg_le hre (by nlinarith) (by nlinarith) ?_
    rw [hr, hi]; nlinarith

end MockTheta.N71
