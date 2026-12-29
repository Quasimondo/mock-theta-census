module

public import QSeries.Indefinite.SiegelLinear
import Mathlib.Tactic
import Mathlib.Analysis.SpecialFunctions.Sqrt

/-!
# The Siegel theta function with the quadratic factor `Q(r)` on the imaginary axis

For `Q(r) = (P r₁² − P′ r₂²)/2` and `c` with `Q(c) = −1`, differentiating `siegel_S` along
`τ = x + iy` at `x = 0` (`hasDerivAt_tsum_of_isPreconnected` on both sides) brings down
`2πi·Q(r)/τ²` on the left and `2πi·Q(r)` on the right; the factor `|τ|` has derivative `0` at
`x = 0`. The result (`siegel_S_quad`) is

  `Σ_{r∈a+ℤ²} Q(r)·θ_{i/y}(r) = −y³/√(PP′)·e(B(a,b))·Σ_{r∈A⁻¹ℤ²−b} Q(r)·θ_{iy}(r)`.
-/

@[expose] public section

noncomputable section

open Complex Real

namespace QSeries.Indefinite

variable {P P' : ℝ}

/-- The derivative of the Siegel term along a path `σ` in `τ`. -/
lemma hasDerivAt_thT_path {σ : ℝ → ℂ} {σ' : ℂ} {x : ℝ} (hσ : HasDerivAt σ σ' x)
    (c b r : ℝ × ℝ) :
    HasDerivAt (fun x ↦ thT P P' (σ x) c b r)
      ((2 * π * I * σ' * Qf P P' r - π * σ'.im * (Bf P P' r c) ^ 2) * thT P P' (σ x) c b r) x := by
  have him : HasDerivAt (fun x ↦ ((σ x).im : ℂ)) (σ'.im : ℂ) x :=
    (Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt x
      (Complex.imCLM.hasFDerivAt.comp_hasDerivAt x hσ))
  have hE := ((((hσ.const_mul (2 * π * I)).mul_const (Qf P P' r : ℂ)).sub
    ((him.const_mul (π : ℂ)).mul_const ((Bf P P' r c : ℂ) ^ 2))).add_const
      (2 * π * I * Bf P P' r b)).cexp
  unfold thT
  convert hE using 1
  simp only [Pi.sub_apply]; ring

/-- The bound `‖z·θ(r)‖ ≤ 2C e^{|r₁|+|r₂| − πδ|r|²}` for `‖z‖ ≤ C(|r₁| + |r₂|)²`. -/
lemma norm_quad_thT_le (hP : 0 < P) (hP' : 0 < P') {τ : ℂ} (hτ : 0 < τ.im) {c : ℝ × ℝ}
    (hc : P * c.1 ^ 2 - P' * c.2 ^ 2 = -2) {δ : ℝ} (hδ : δ ≤ dlt P P' τ c) (b r : ℝ × ℝ)
    {z : ℂ} {C : ℝ} (hC : 0 ≤ C) (hz : ‖z‖ ≤ C * (|r.1| + |r.2|) ^ 2) :
    ‖z * thT P P' τ c b r‖ ≤
      2 * C * rexp (1 * (|r.1| + |r.2|) - π * δ * (r.1 ^ 2 + r.2 ^ 2)) := by
  rw [norm_mul]
  have h1 := thT_bound τ hτ hP hP' c b r hc le_rfl
  have h1' : ‖thT P P' τ c b r‖ ≤ rexp (-π * δ * (r.1 ^ 2 + r.2 ^ 2)) := by
    refine h1.trans (Real.exp_le_exp.2 ?_)
    have : 0 ≤ r.1 ^ 2 + r.2 ^ 2 := by positivity
    have hd : δ ≤ τ.im * (P * P') / (P + (P ^ 2 + P' ^ 2) * (c.1 ^ 2 + c.2 ^ 2)) := hδ
    nlinarith [mul_le_mul_of_nonneg_left hd (mul_nonneg Real.pi_pos.le this)]
  set T := |r.1| + |r.2|
  have hT : 0 ≤ T := by positivity
  have hq := Real.quadratic_le_exp_of_nonneg hT
  have hT2 : T ^ 2 ≤ 2 * rexp T := by nlinarith
  have e : rexp (1 * T - π * δ * (r.1 ^ 2 + r.2 ^ 2)) =
      rexp T * rexp (-π * δ * (r.1 ^ 2 + r.2 ^ 2)) := by
    rw [← Real.exp_add]; congr 1; ring
  rw [e]
  calc ‖z‖ * ‖thT P P' τ c b r‖ ≤ (C * T ^ 2) * rexp (-π * δ * (r.1 ^ 2 + r.2 ^ 2)) :=
        mul_le_mul hz h1' (norm_nonneg _) (by positivity)
    _ ≤ (C * (2 * rexp T)) * rexp (-π * δ * (r.1 ^ 2 + r.2 ^ 2)) := by
        gcongr
    _ = _ := by ring

lemma abs_Qf_le (hP : 0 < P) (hP' : 0 < P') (r : ℝ × ℝ) :
    |Qf P P' r| ≤ (P + P') / 2 * (|r.1| + |r.2|) ^ 2 := by
  simp only [Qf]
  rw [abs_div, abs_two, div_le_iff₀ two_pos]
  have h1 : r.1 ^ 2 ≤ (|r.1| + |r.2|) ^ 2 := by
    rw [← sq_abs r.1]; nlinarith [abs_nonneg r.1, abs_nonneg r.2]
  have h2 : r.2 ^ 2 ≤ (|r.1| + |r.2|) ^ 2 := by
    rw [← sq_abs r.2]; nlinarith [abs_nonneg r.1, abs_nonneg r.2]
  refine (abs_sub _ _).trans ?_
  rw [abs_mul, abs_mul, abs_of_pos hP, abs_of_pos hP', abs_of_nonneg (sq_nonneg _),
    abs_of_nonneg (sq_nonneg _)]
  nlinarith

lemma sq_Bf_le (r c : ℝ × ℝ) :
    (Bf P P' r c) ^ 2 ≤ (|P| * |c.1| + |P'| * |c.2|) ^ 2 * (|r.1| + |r.2|) ^ 2 := by
  rw [← mul_pow, ← sq_abs]
  exact pow_le_pow_left₀ (abs_nonneg _) (abs_Bf_le P P' r c) 2

/-- **The `S`-law with the factor `Q(r)` on the imaginary axis.** -/
theorem siegel_S_quad (hP : 0 < P) (hP' : 0 < P') (c : ℝ × ℝ)
    (hc : P * c.1 ^ 2 - P' * c.2 ^ 2 = -2) (a b : ℝ × ℝ) {y : ℝ} (hy : 0 < y) :
    ∑' n : ℤ × ℤ, (Qf P P' (a + ((n.1 : ℝ), (n.2 : ℝ))) : ℂ) *
        thT P P' (((1 / y : ℝ) : ℂ) * I) c b (a + ((n.1 : ℝ), (n.2 : ℝ))) =
      -((y ^ 3 / √(P * P') : ℝ) : ℂ) * cexp (2 * π * I * Bf P P' a b) *
        ∑' m : ℤ × ℤ, (Qf P P' (((m.1 : ℝ) / P, -(m.2 : ℝ) / P') - b) : ℂ) *
          thT P P' ((y : ℂ) * I) c a (((m.1 : ℝ) / P, -(m.2 : ℝ) / P') - b) := by
  set τ : ℝ → ℂ := fun x ↦ (x : ℂ) + (y : ℂ) * I with hτdef
  have hτim : ∀ x, (τ x).im = y := fun x ↦ by simp [hτdef]
  have hτre : ∀ x, (τ x).re = x := fun x ↦ by simp [hτdef]
  have hτne : ∀ x, τ x ≠ 0 := fun x h ↦ by
    have := hτim x; rw [h, Complex.zero_im] at this; linarith
  have hτd : ∀ x, HasDerivAt τ 1 x := fun x ↦ by
    have := ((hasDerivAt_id x).ofReal_comp).add_const ((y : ℂ) * I)
    convert this using 1; simp [hτdef]
  have hτ0' : τ 0 = (y : ℂ) * I := by simp [hτdef]
  have hy0 : (y : ℂ) ≠ 0 := by exact_mod_cast hy.ne'
  have hσd : ∀ x, HasDerivAt (fun x ↦ -1 / τ x) (1 / τ x ^ 2) x := fun x ↦ by
    have := ((hasDerivAt_inv (hτne x)).comp x (hτd x)).neg
    convert this using 1
    · funext z; simp [div_eq_mul_inv]
    · simp [div_eq_mul_inv]
  have hnτ : ∀ x, y ≤ ‖τ x‖ := fun x ↦ by
    have := Complex.abs_im_le_norm (τ x); rw [hτim, abs_of_pos hy] at this; exact this
  have hinv2 : ∀ x, ‖1 / τ x ^ 2‖ ≤ 1 / y ^ 2 := fun x ↦ by
    rw [norm_div, norm_one, norm_pow]
    exact one_div_le_one_div_of_le (by positivity) (pow_le_pow_left₀ hy.le (hnτ x) 2)
  set rL : ℤ × ℤ → ℝ × ℝ := fun n ↦ a + ((n.1 : ℝ), (n.2 : ℝ))
  set rR : ℤ × ℤ → ℝ × ℝ := fun m ↦ ((m.1 : ℝ) / P, -(m.2 : ℝ) / P') - b
  set W := |P| * |c.1| + |P'| * |c.2|
  -- the left side
  set gL : ℤ × ℤ → ℝ → ℂ := fun n x ↦ thT P P' (-1 / τ x) c b (rL n)
  set gL' : ℤ × ℤ → ℝ → ℂ := fun n x ↦ (2 * π * I * (1 / τ x ^ 2) * Qf P P' (rL n) -
    π * (1 / τ x ^ 2).im * (Bf P P' (rL n) c) ^ 2) * thT P P' (-1 / τ x) c b (rL n)
  set y₀ := y / (1 + y ^ 2)
  have hy₀ : 0 < y₀ := by positivity
  set δL := dlt P P' ((y₀ : ℂ) * I) c
  have hδL : 0 < δL := dlt_pos hP hP' _ (by simpa using hy₀) c
  set CL := (π * (P + P') + π * W ^ 2) / y ^ 2
  have hCL : 0 ≤ CL := by positivity
  have hσim : ∀ x ∈ Set.Ioo (-1 : ℝ) 1, y₀ ≤ (-1 / τ x).im := fun x hx ↦ by
    rw [im_neg_inv, hτim, hτre]
    have : x ^ 2 ≤ 1 := by nlinarith [hx.1, hx.2]
    exact div_le_div_of_nonneg_left hy.le (by positivity) (by linarith)
  have hboundL : ∀ n x, x ∈ Set.Ioo (-1 : ℝ) 1 → ‖gL' n x‖ ≤
      2 * CL * rexp (1 * (|(rL n).1| + |(rL n).2|) - π * δL * ((rL n).1 ^ 2 + (rL n).2 ^ 2)) := by
    intro n x hx
    have him := hσim x hx
    have hpos : 0 < (-1 / τ x).im := hy₀.trans_le him
    refine norm_quad_thT_le hP hP' hpos hc ?_ b (rL n) hCL ?_
    · unfold δL dlt; simp only [Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
        Complex.I_re, Complex.I_im, mul_one, mul_zero, add_zero]
      gcongr
    · have hQ := abs_Qf_le hP hP' (rL n)
      have hB := sq_Bf_le (P := P) (P' := P') (rL n) c
      have h2 := hinv2 x
      have him2 : |(1 / τ x ^ 2).im| ≤ 1 / y ^ 2 := (Complex.abs_im_le_norm _).trans h2
      refine (norm_sub_le _ _).trans ?_
      rw [norm_mul, norm_mul, norm_mul, norm_mul, norm_mul, norm_mul, Complex.norm_real,
        Complex.norm_real, Complex.norm_real, Complex.norm_I, norm_pow, Complex.norm_real,
        Complex.norm_ofNat]
      simp only [Real.norm_eq_abs, abs_of_pos Real.pi_pos]
      set T := |(rL n).1| + |(rL n).2|
      have hT : 0 ≤ T ^ 2 := by positivity
      have hB' : |Bf P P' (rL n) c| ^ 2 ≤ W ^ 2 * T ^ 2 := by rw [sq_abs]; exact hB
      have hy2 : 0 < 1 / y ^ 2 := by positivity
      calc 2 * π * 1 * ‖1 / τ x ^ 2‖ * |Qf P P' (rL n)| + π * |(1 / τ x ^ 2).im| *
            |Bf P P' (rL n) c| ^ 2
          ≤ 2 * π * 1 * (1 / y ^ 2) * ((P + P') / 2 * T ^ 2) +
              π * (1 / y ^ 2) * (W ^ 2 * T ^ 2) := by
            gcongr
        _ = CL * T ^ 2 := by simp only [CL]; ring
  have hsumL : Summable fun n : ℤ × ℤ ↦
      2 * CL * rexp (1 * (|(rL n).1| + |(rL n).2|) - π * δL * ((rL n).1 ^ 2 + (rL n).2 ^ 2)) := by
    refine Summable.mul_left _ ?_
    have := summable_explin_gauss hδL 1 (s₁ := 1) (s₂ := 1) one_ne_zero one_ne_zero a.1 a.2
    refine this.congr fun n ↦ ?_
    simp only [rL, Prod.fst_add, Prod.snd_add, one_mul]; ring_nf
  have hgL : ∀ n x, x ∈ Set.Ioo (-1 : ℝ) 1 → HasDerivAt (gL n) (gL' n x) x :=
    fun n x _ ↦ hasDerivAt_thT_path (hσd x) c b (rL n)
  have hτ0 : 0 < (τ 0).im := by rw [hτim]; exact hy
  have hneg0 : -1 / τ 0 = ((1 / y : ℝ) : ℂ) * I := by
    rw [hτ0', div_eq_iff (mul_ne_zero hy0 Complex.I_ne_zero)]; push_cast
    rw [show 1 / (y : ℂ) * I * (y * I) = (1 / y * y) * (I * I) by ring, one_div_mul_cancel hy0,
      Complex.I_mul_I]; ring
  have hL0 : Summable fun n ↦ gL n 0 := by
    have hpos : 0 < (-1 / τ 0).im := by rw [hneg0]; simpa using hy
    refine Summable.of_norm_bounded (summable_explin_gauss (dlt_pos hP hP' _ hpos c) 0
      (s₁ := 1) (s₂ := 1) one_ne_zero one_ne_zero a.1 a.2) fun n ↦ ?_
    refine (thT_bound _ hpos hP hP' c b (rL n) hc le_rfl).trans (Real.exp_le_exp.2 ?_)
    simp only [rL, Prod.fst_add, Prod.snd_add, dlt]; ring_nf; rfl
  have HL := hasDerivAt_tsum_of_isPreconnected hsumL isOpen_Ioo isPreconnected_Ioo hgL hboundL
    (by norm_num : (0 : ℝ) ∈ Set.Ioo (-1 : ℝ) 1) hL0 (by norm_num : (0 : ℝ) ∈ Set.Ioo (-1 : ℝ) 1)
  -- the right side
  set gR : ℤ × ℤ → ℝ → ℂ := fun m x ↦ thT P P' (τ x) c a (rR m)
  set gR' : ℤ × ℤ → ℝ → ℂ := fun m x ↦ (2 * π * I * 1 * Qf P P' (rR m) -
    π * (1 : ℂ).im * (Bf P P' (rR m) c) ^ 2) * thT P P' (τ x) c a (rR m)
  set δR := dlt P P' ((y : ℂ) * I) c
  have hδR : 0 < δR := dlt_pos hP hP' _ (by simpa using hy) c
  set CR := π * (P + P')
  have hboundR : ∀ m x, x ∈ Set.Ioo (-1 : ℝ) 1 → ‖gR' m x‖ ≤
      2 * CR * rexp (1 * (|(rR m).1| + |(rR m).2|) - π * δR * ((rR m).1 ^ 2 + (rR m).2 ^ 2)) := by
    intro m x _
    refine norm_quad_thT_le hP hP' (hτim x ▸ hy) hc ?_ a (rR m) (by positivity) ?_
    · unfold δR dlt; rw [hτim]; simp
    · have hQ := abs_Qf_le hP hP' (rR m)
      simp only [Complex.one_im, Complex.ofReal_zero, mul_zero, zero_mul, sub_zero]
      rw [norm_mul, norm_mul, norm_mul, norm_mul, Complex.norm_real, Complex.norm_I,
        Complex.norm_ofNat, Complex.norm_real, norm_one, Real.norm_eq_abs,
        abs_of_pos Real.pi_pos, Real.norm_eq_abs]
      simp only [CR]; nlinarith [Real.pi_pos, abs_nonneg (Qf P P' (rR m))]
  have hsumR : Summable fun m : ℤ × ℤ ↦
      2 * CR * rexp (1 * (|(rR m).1| + |(rR m).2|) - π * δR * ((rR m).1 ^ 2 + (rR m).2 ^ 2)) := by
    refine Summable.mul_left _ ?_
    have := summable_explin_gauss hδR 1 (s₁ := 1 / P) (s₂ := -1 / P') (by positivity)
      (div_ne_zero (by norm_num) hP'.ne') (-b.1) (-b.2)
    refine this.congr fun m ↦ ?_
    simp only [rR, Prod.fst_sub, Prod.snd_sub]; ring_nf
  have hgR : ∀ m x, x ∈ Set.Ioo (-1 : ℝ) 1 → HasDerivAt (gR m) (gR' m x) x :=
    fun m x _ ↦ hasDerivAt_thT_path (hτd x) c a (rR m)
  have hR0 : Summable fun m ↦ gR m 0 := by
    refine Summable.of_norm_bounded (summable_explin_gauss (dlt_pos hP hP' _ hτ0 c) 0
      (s₁ := 1 / P) (s₂ := -1 / P') (by positivity)
      (div_ne_zero (by norm_num) hP'.ne') (-b.1) (-b.2)) fun m ↦ ?_
    refine (thT_bound _ hτ0 hP hP' c a (rR m) hc le_rfl).trans (Real.exp_le_exp.2 ?_)
    simp only [rR, Prod.fst_sub, Prod.snd_sub, dlt]; ring_nf; rfl
  have HR := hasDerivAt_tsum_of_isPreconnected hsumR isOpen_Ioo isPreconnected_Ioo hgR hboundR
    (by norm_num : (0 : ℝ) ∈ Set.Ioo (-1 : ℝ) 1) hR0 (by norm_num : (0 : ℝ) ∈ Set.Ioo (-1 : ℝ) 1)
  -- the factor `|τ|`
  set F : ℝ → ℂ := fun x ↦ ((‖τ x‖ / √(P * P') : ℝ) : ℂ) * cexp (2 * π * I * Bf P P' a b)
  have hnorm : ∀ x, ‖τ x‖ = √(x ^ 2 + y ^ 2) := fun x ↦ by
    rw [Complex.norm_def, Complex.normSq_apply, hτre, hτim]; ring_nf
  have HF : HasDerivAt F 0 0 := by
    have h1 : HasDerivAt (fun x : ℝ ↦ x ^ 2 + y ^ 2) 0 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).pow 2).add_const (y ^ 2)
    have h2 := (h1.sqrt (by positivity)).div_const (√(P * P'))
    have h3 := (h2.ofReal_comp).mul_const (cexp (2 * π * I * Bf P P' a b))
    convert h3 using 1
    · funext x; simp only [F, hnorm]
    · simp
  -- comparing the derivatives
  have hS : (fun x ↦ ∑' n, gL n x) = fun x ↦ F x * ∑' m, gR m x := by
    funext x
    have := siegel_S P P' hP hP' c hc a b (τ x) (by rw [hτim]; exact hy)
    simp only [gL, gR, F, rL, rR]
    rw [this]
  rw [hS] at HL
  have hu := HL.unique (HF.mul HR)
  simp only [zero_mul, zero_add] at hu
  simp only [gL', gR', hneg0] at hu
  have hinv : 1 / τ 0 ^ 2 = ((-(1 / y ^ 2) : ℝ) : ℂ) := by
    rw [hτ0']; push_cast
    rw [mul_pow, Complex.I_sq, mul_neg_one, one_div_neg_eq_neg_one_div]
  rw [hinv, hτ0'] at hu
  simp only [Complex.ofReal_im, Complex.one_im, Complex.ofReal_zero, mul_zero, zero_mul,
    sub_zero] at hu
  have hF0 : F 0 = ((y / √(P * P') : ℝ) : ℂ) * cexp (2 * π * I * Bf P P' a b) := by
    simp only [F, hnorm]; congr 3; simp [Real.sqrt_sq hy.le]
  rw [hF0] at hu
  simp only [rL, rR] at hu
  rw [show (fun n : ℤ × ℤ ↦ (2 * π * I * ((-(1 / y ^ 2) : ℝ) : ℂ) *
      (Qf P P' (a + ((n.1 : ℝ), (n.2 : ℝ))) : ℂ)) *
        thT P P' (((1 / y : ℝ) : ℂ) * I) c b (a + ((n.1 : ℝ), (n.2 : ℝ)))) =
      fun n ↦ (2 * π * I * ((-(1 / y ^ 2) : ℝ) : ℂ)) * ((Qf P P' (a + ((n.1 : ℝ), (n.2 : ℝ))) : ℂ) *
        thT P P' (((1 / y : ℝ) : ℂ) * I) c b (a + ((n.1 : ℝ), (n.2 : ℝ)))) by
      funext n; ring, tsum_mul_left] at hu
  rw [show (fun m : ℤ × ℤ ↦ (2 * π * I * 1 *
      (Qf P P' (((m.1 : ℝ) / P, -(m.2 : ℝ) / P') - b) : ℂ)) *
        thT P P' ((y : ℂ) * I) c a (((m.1 : ℝ) / P, -(m.2 : ℝ) / P') - b)) =
      fun m ↦ (2 * π * I) * ((Qf P P' (((m.1 : ℝ) / P, -(m.2 : ℝ) / P') - b) : ℂ) *
        thT P P' ((y : ℂ) * I) c a (((m.1 : ℝ) / P, -(m.2 : ℝ) / P') - b)) by
      funext m; ring, tsum_mul_left] at hu
  have hπ : (2 * π * I : ℂ) ≠ 0 := by
    simp [Real.pi_ne_zero, Complex.I_ne_zero]
  set SL := ∑' n : ℤ × ℤ, (Qf P P' (a + ((n.1 : ℝ), (n.2 : ℝ))) : ℂ) *
    thT P P' (((1 / y : ℝ) : ℂ) * I) c b (a + ((n.1 : ℝ), (n.2 : ℝ)))
  set SR := ∑' m : ℤ × ℤ, (Qf P P' (((m.1 : ℝ) / P, -(m.2 : ℝ) / P') - b) : ℂ) *
    thT P P' ((y : ℂ) * I) c a (((m.1 : ℝ) / P, -(m.2 : ℝ) / P') - b)
  have key : SL = -((y : ℂ) ^ 2) * (((y / √(P * P') : ℝ) : ℂ) *
      cexp (2 * π * I * Bf P P' a b) * SR) := by
    have h := congrArg (fun z ↦ z * (-((y : ℂ) ^ 2) / (2 * π * I))) hu
    push_cast at h ⊢
    field_simp at h
    linear_combination h
  rw [key]; push_cast; ring

end QSeries.Indefinite
