module

public import QSeries.Indefinite.ErrorFunction
public import QSeries.Indefinite.SiegelLinear
public import Mathlib.Analysis.SpecialFunctions.Arsinh
import Mathlib.Tactic

/-!
# Zwegers' completed indefinite theta function of signature `(1, 1)`

For positive reals `N₁, N₂`, `A = diag(N₁, −N₂)`, `Q(r) = (N₁r₁² − N₂r₂²)/2`,
`B(r, s) = N₁r₁s₁ − N₂r₂s₂` (`Qf`, `Bf`), vectors `c₁, c₂` in the negative cone
`C = {c : Q(c) < 0, c₂ > 0}` (`NegCone`) and characteristics `a, b ∈ ℝ²`, Zwegers' completed
theta function (thesis, Def. 2.1 / Thm 2.6 with `n = 2`) is

  `ϑ̂_{a,b}(τ) = Σ_{r∈a+ℤ²} (ρ^{c₁} − ρ^{c₂})(r√v)·q^{Q(r)}·e(B(r, b))`,
  `ρ^c(x) = E(B(c, x)/√(−Q(c)))`, `v = Im τ`,

with `E` the error function of `QSeries.Indefinite.ErrorFunction` (`thetaHat`). We prove

* `thetaHat_eq_integral`: the path-integral representation
  `ϑ̂_{a,b}(τ) = 2√v ∫_{t₂}^{t₁} Σ_{r∈a+ℤ²} B(r, c′(t))·q^{Q(r)} e^{−πvB(r,c(t))²} e(B(r,b)) dt`,
  along the hyperbola `c(t) = (√(2/N₁) sinh t, √(2/N₂) cosh t)` (`hyp`), `Q(c(t)) = −1`, through
  `c₁/√(−Q(c₁))` and `c₂/√(−Q(c₂))`;
* `summable_norm_thetaHatTerm`: absolute convergence of the defining series;
* the elliptic laws in the characteristics: `thetaHat_add_int` (`a ↦ a + λ`, `λ ∈ ℤ²`),
  `thetaHat_add_dual` (`b ↦ b + μ`, `μ ∈ A⁻¹ℤ²`, factor `e(B(a, μ))`), `thetaHat_neg`;
* `thetaHat_T`: `ϑ̂_{a,b}(τ + 1) = e(−Q(a) − B(a, h))·ϑ̂_{a, a+b+h}(τ)`, `h = (1/2, 1/2)`, for
  integral `N₁, N₂`;
* `thetaHat_S` (Zwegers, Cor. 2.9): for positive integers `N₁, N₂`,
  `ϑ̂_{a,b}(−1/τ) = −τ·e(B(a, b))/√(N₁N₂)·Σ_{p∈A⁻¹ℤ²/ℤ²} ϑ̂_{−b+p, a}(τ)`,
  where `p` runs over `(j/N₁, l/N₂)`, `0 ≤ j < N₁`, `0 ≤ l < N₂`.

The S-law is proved from `siegel_S_lin` (Poisson summation for the Siegel theta function with the
linear factor `B(r, c′(t))`) under the integral.
-/

@[expose] public section

noncomputable section

open Complex Real

namespace QSeries.Indefinite

section Hyp

variable (N1 N2 : ℝ)

/-- The branch `Q(c) = −1`, `c₂ > 0` of the hyperbola, `c(t) = (√(2/N₁) sinh t, √(2/N₂) cosh t)`. -/
def hyp (t : ℝ) : ℝ × ℝ := (√(2 / N1) * Real.sinh t, √(2 / N2) * Real.cosh t)

/-- The derivative `c′(t)` of `hyp`. -/
def hypD (t : ℝ) : ℝ × ℝ := (√(2 / N1) * Real.cosh t, √(2 / N2) * Real.sinh t)

/-- `c` lies in the component `{Q(c) < 0, c₂ > 0}` of the negative cone. -/
def NegCone (c : ℝ × ℝ) : Prop := Qf N1 N2 c < 0 ∧ 0 < c.2

/-- The parameter of `c/√(−Q(c))` on `hyp`. -/
def hypT (c : ℝ × ℝ) : ℝ := Real.arsinh (c.1 / √(-Qf N1 N2 c) * √(N1 / 2))

variable {N1 N2}

lemma hyp_Q (hN1 : 0 < N1) (hN2 : 0 < N2) (t : ℝ) :
    N1 * (hyp N1 N2 t).1 ^ 2 - N2 * (hyp N1 N2 t).2 ^ 2 = -2 := by
  simp only [hyp, mul_pow, Real.sq_sqrt (by positivity : (0 : ℝ) ≤ 2 / N1),
    Real.sq_sqrt (by positivity : (0 : ℝ) ≤ 2 / N2)]
  field_simp
  nlinarith [Real.cosh_sq t]

lemma Bf_hypD_hyp (hN1 : 0 < N1) (hN2 : 0 < N2) (t : ℝ) :
    Bf N1 N2 (hypD N1 N2 t) (hyp N1 N2 t) = 0 := by
  simp only [Bf, hyp, hypD]
  have e1 : √(2 / N1) * √(2 / N1) = 2 / N1 := Real.mul_self_sqrt (by positivity)
  have e2 : √(2 / N2) * √(2 / N2) = 2 / N2 := Real.mul_self_sqrt (by positivity)
  have e3 : N1 * (2 / N1) = 2 := by field_simp
  have e4 : N2 * (2 / N2) = 2 := by field_simp
  linear_combination (N1 * Real.cosh t * Real.sinh t) * e1 -
    (N2 * Real.cosh t * Real.sinh t) * e2 + (Real.cosh t * Real.sinh t) * e3 -
    (Real.cosh t * Real.sinh t) * e4

lemma continuous_hyp : Continuous (hyp N1 N2) := by unfold hyp; fun_prop

lemma continuous_hypD : Continuous (hypD N1 N2) := by unfold hypD; fun_prop

lemma hasDerivAt_Bf_hyp (r : ℝ × ℝ) (t : ℝ) :
    HasDerivAt (fun t ↦ Bf N1 N2 (hyp N1 N2 t) r) (Bf N1 N2 (hypD N1 N2 t) r) t := by
  simp only [Bf, hyp, hypD]
  have h := ((((Real.hasDerivAt_sinh t).const_mul (√(2 / N1))).const_mul N1).mul_const r.1).sub
    ((((Real.hasDerivAt_cosh t).const_mul (√(2 / N2))).const_mul N2).mul_const r.2)
  convert h using 1

lemma hyp_hypT (hN1 : 0 < N1) (hN2 : 0 < N2) {c : ℝ × ℝ} (hc : NegCone N1 N2 c) :
    hyp N1 N2 (hypT N1 N2 c) = (c.1 / √(-Qf N1 N2 c), c.2 / √(-Qf N1 N2 c)) := by
  have hq : 0 < -Qf N1 N2 c := neg_pos.2 hc.1
  set κ := √(-Qf N1 N2 c) with hκ
  have hκ0 : 0 < κ := Real.sqrt_pos.2 hq
  have hκ2 : κ ^ 2 = -Qf N1 N2 c := Real.sq_sqrt hq.le
  have e1 : (hyp N1 N2 (hypT N1 N2 c)).1 = c.1 / κ := by
    simp only [hyp, hypT, Real.sinh_arsinh, ← hκ]
    rw [mul_comm (c.1 / κ), ← mul_assoc, ← Real.sqrt_mul (by positivity)]
    rw [show 2 / N1 * (N1 / 2) = 1 by field_simp, Real.sqrt_one, one_mul]
  refine Prod.ext e1 ?_
  have hQ := hyp_Q hN1 hN2 (hypT N1 N2 c)
  have hpos : 0 < (hyp N1 N2 (hypT N1 N2 c)).2 := by
    simp only [hyp]; exact mul_pos (Real.sqrt_pos.2 (by positivity)) (Real.cosh_pos _)
  refine (pow_left_inj₀ hpos.le (div_pos hc.2 hκ0).le two_ne_zero).1 ?_
  rw [e1] at hQ
  simp only [Qf] at hκ2
  field_simp at hQ ⊢
  nlinarith

lemma Bf_div_eq_hyp (hN1 : 0 < N1) (hN2 : 0 < N2) {c : ℝ × ℝ} (hc : NegCone N1 N2 c)
    (r : ℝ × ℝ) : Bf N1 N2 c r / √(-Qf N1 N2 c) = Bf N1 N2 (hyp N1 N2 (hypT N1 N2 c)) r := by
  rw [hyp_hypT hN1 hN2 hc]
  simp only [Bf]
  ring

end Hyp

section Def

variable (N1 N2 : ℝ)

/-- `ρ^c(r√v) = E(√v·B(c, r)/√(−Q(c)))`. -/
def rhoC (c : ℝ × ℝ) (v : ℝ) (r : ℝ × ℝ) : ℝ := erfE (√v * Bf N1 N2 c r / √(-Qf N1 N2 c))

/-- The lattice point `a + n`. -/
def lpt (a : ℝ × ℝ) (n : ℤ × ℤ) : ℝ × ℝ := a + ((n.1 : ℝ), (n.2 : ℝ))

/-- The term `(ρ^{c₁} − ρ^{c₂})(r√v)·q^{Q(r)}·e(B(r, b))` of `ϑ̂`, `r = a + n`. -/
def thetaHatTerm (c1 c2 a b : ℝ × ℝ) (τ : ℂ) (n : ℤ × ℤ) : ℂ :=
  ((rhoC N1 N2 c1 τ.im (lpt a n) - rhoC N1 N2 c2 τ.im (lpt a n) : ℝ) : ℂ) *
    cexp (2 * π * I * τ * Qf N1 N2 (lpt a n)) * cexp (2 * π * I * Bf N1 N2 (lpt a n) b)

/-- **Zwegers' completed theta function** `ϑ̂^{c₁,c₂}_{a,b}(τ)` for `A = diag(N₁, −N₂)`. -/
def thetaHat (c1 c2 a b : ℝ × ℝ) (τ : ℂ) : ℂ := ∑' n, thetaHatTerm N1 N2 c1 c2 a b τ n

/-- The integrand `B(r, c′(t))·q^{Q(r)} e^{−πvB(r,c(t))²} e(B(r,b))` of the path integral. -/
def pth (τ : ℂ) (b r : ℝ × ℝ) (t : ℝ) : ℂ :=
  (Bf N1 N2 r (hypD N1 N2 t) : ℂ) * thT N1 N2 τ (hyp N1 N2 t) b r

end Def

variable {N1 N2 : ℝ}

/-- `E(√v B(c(t₁), r)) − E(√v B(c(t₂), r)) = ∫_{t₂}^{t₁} 2√v B(c′(t), r) e^{−πvB(c(t),r)²} dt`. -/
lemma erfE_hyp_sub (v : ℝ) (r : ℝ × ℝ) (t1 t2 : ℝ) :
    erfE (√v * Bf N1 N2 (hyp N1 N2 t1) r) - erfE (√v * Bf N1 N2 (hyp N1 N2 t2) r) =
      ∫ t in t2..t1, 2 * rexp (-π * (√v * Bf N1 N2 (hyp N1 N2 t) r) ^ 2) *
        (√v * Bf N1 N2 (hypD N1 N2 t) r) := by
  refine (intervalIntegral.integral_eq_sub_of_hasDerivAt
    (f := fun t ↦ erfE (√v * Bf N1 N2 (hyp N1 N2 t) r)) (fun t _ ↦ ?_) ?_).symm
  · exact (hasDerivAt_erfE _).comp t ((hasDerivAt_Bf_hyp r t).const_mul √v)
  · apply Continuous.intervalIntegrable
    have h1 := (continuous_hyp (N1 := N1) (N2 := N2))
    have h2 := (continuous_hypD (N1 := N1) (N2 := N2))
    unfold Bf
    fun_prop

/-- Each term of `ϑ̂` is an integral of the Siegel term with the linear factor `B(r, c′(t))`. -/
lemma thetaHatTerm_eq (hN1 : 0 < N1) (hN2 : 0 < N2) {c1 c2 : ℝ × ℝ} (h1 : NegCone N1 N2 c1)
    (h2 : NegCone N1 N2 c2) (a b : ℝ × ℝ) (τ : ℂ) (hτ : 0 < τ.im) (n : ℤ × ℤ) :
    thetaHatTerm N1 N2 c1 c2 a b τ n = 2 * (√τ.im : ℂ) *
      ∫ t in hypT N1 N2 c2..hypT N1 N2 c1, pth N1 N2 τ b (lpt a n) t := by
  rw [thetaHatTerm]
  generalize lpt a n = r
  have e1 : rhoC N1 N2 c1 τ.im r - rhoC N1 N2 c2 τ.im r =
      erfE (√τ.im * Bf N1 N2 (hyp N1 N2 (hypT N1 N2 c1)) r) -
        erfE (√τ.im * Bf N1 N2 (hyp N1 N2 (hypT N1 N2 c2)) r) := by
    simp only [rhoC, mul_div_assoc, Bf_div_eq_hyp hN1 hN2 h1, Bf_div_eq_hyp hN1 hN2 h2]
  rw [e1, erfE_hyp_sub, ← intervalIntegral.integral_ofReal,
    ← intervalIntegral.integral_mul_const, ← intervalIntegral.integral_mul_const,
    ← intervalIntegral.integral_const_mul]
  refine intervalIntegral.integral_congr fun t _ ↦ ?_
  simp only [pth, thT]
  have hs : ((√τ.im : ℝ) : ℂ) ^ 2 = τ.im := by rw [← ofReal_pow, Real.sq_sqrt hτ.le]
  rw [Bf_comm N1 N2 (hyp N1 N2 t) r, Bf_comm N1 N2 (hypD N1 N2 t) r]
  have eE : cexp (2 * π * I * τ * Qf N1 N2 r - π * τ.im * Bf N1 N2 r (hyp N1 N2 t) ^ 2 +
      2 * π * I * Bf N1 N2 r b) = cexp (2 * π * I * τ * Qf N1 N2 r) *
        cexp (2 * π * I * Bf N1 N2 r b) * cexp (-(π * τ.im * Bf N1 N2 r (hyp N1 N2 t) ^ 2)) := by
    rw [← Complex.exp_add, ← Complex.exp_add]; congr 1; ring
  rw [eE]
  push_cast
  rw [mul_pow, hs]
  ring_nf

/-- Uniform bounds for the integrand `pth` on a compact parameter interval. -/
lemma exists_pth_bound (hN1 : 0 < N1) (hN2 : 0 < N2) (t1 t2 : ℝ) (τ : ℂ) (hτ : 0 < τ.im) :
    ∃ δ > 0, ∃ W ≥ 0, ∀ b r : ℝ × ℝ, ∀ t ∈ Set.uIcc t1 t2,
      ‖pth N1 N2 τ b r t‖ ≤ W * rexp (1 * (|r.1| + |r.2|) - π * δ * (r.1 ^ 2 + r.2 ^ 2)) := by
  obtain ⟨K, hK0, hK⟩ := exists_bound_c (continuous_hyp (N1 := N1) (N2 := N2)) t1 t2
  have hcont : Continuous fun t ↦ |N1| * |(hypD N1 N2 t).1| + |N2| * |(hypD N1 N2 t).2| := by
    have := continuous_hypD (N1 := N1) (N2 := N2); fun_prop
  obtain ⟨W, hW⟩ := (isCompact_uIcc (a := t1) (b := t2)).exists_bound_of_continuousOn
    hcont.continuousOn
  refine ⟨τ.im * (N1 * N2) / (N1 + (N1 ^ 2 + N2 ^ 2) * K), by positivity, max W 0,
    le_max_right _ _, fun b r t ht ↦ ?_⟩
  refine norm_Bf_thT_le_of hN1 hN2 τ hτ _ (hyp_Q hN1 hN2 t) (hK t ht) b _ r ?_
  have := hW t ht
  rw [Real.norm_eq_abs] at this
  exact (le_abs_self _).trans (this.trans (le_max_left _ _))

lemma continuous_pth (τ : ℂ) (b r : ℝ × ℝ) : Continuous (pth N1 N2 τ b r) := by
  have h1 := continuous_hyp (N1 := N1) (N2 := N2)
  have h2 := continuous_hypD (N1 := N1) (N2 := N2)
  unfold pth thT Bf Qf
  fun_prop

lemma summable_pth_bound {δ : ℝ} (hδ : 0 < δ) (W : ℝ) (a : ℝ × ℝ) :
    Summable fun n : ℤ × ℤ ↦ W * rexp (1 * (|(lpt a n).1| + |(lpt a n).2|) -
      π * δ * ((lpt a n).1 ^ 2 + (lpt a n).2 ^ 2)) := by
  refine ((summable_explin_gauss hδ 1 one_ne_zero one_ne_zero a.1 a.2).mul_left W).congr
    fun n ↦ ?_
  simp only [lpt, Prod.fst_add, Prod.snd_add, one_mul, add_comm]

/-- The sum and the integral may be interchanged. -/
lemma tsum_integral_pth (hN1 : 0 < N1) (hN2 : 0 < N2) (t1 t2 : ℝ) (a b : ℝ × ℝ) (τ : ℂ)
    (hτ : 0 < τ.im) :
    ∑' n, ∫ t in t2..t1, pth N1 N2 τ b (lpt a n) t =
      ∫ t in t2..t1, ∑' n, pth N1 N2 τ b (lpt a n) t := by
  obtain ⟨δ, hδ, W, -, hb⟩ := exists_pth_bound hN1 hN2 t2 t1 τ hτ
  let f : ℤ × ℤ → C(ℝ, ℂ) := fun n ↦ ⟨pth N1 N2 τ b (lpt a n), continuous_pth τ b _⟩
  have hs : Summable fun n ↦
      ‖(f n).restrict (⟨Set.uIcc t2 t1, isCompact_uIcc⟩ : TopologicalSpace.Compacts ℝ)‖ := by
    refine Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun n ↦ ?_)
      (summable_pth_bound hδ W a)
    refine (ContinuousMap.norm_le _ ?_).2 fun x ↦ hb b _ x x.2
    exact (norm_nonneg _).trans (hb b (lpt a n) t2 Set.left_mem_uIcc)
  exact intervalIntegral.tsum_intervalIntegral_eq_of_summable_norm hs

lemma intervalIntegrable_tsum_pth (hN1 : 0 < N1) (hN2 : 0 < N2) (t1 t2 : ℝ) (a b : ℝ × ℝ)
    (τ : ℂ) (hτ : 0 < τ.im) :
    IntervalIntegrable (fun t ↦ ∑' n, pth N1 N2 τ b (lpt a n) t) MeasureTheory.volume t2 t1 := by
  obtain ⟨δ, hδ, W, -, hb⟩ := exists_pth_bound hN1 hN2 t2 t1 τ hτ
  exact (continuousOn_tsum (fun n ↦ (continuous_pth τ b _).continuousOn)
    (summable_pth_bound hδ W a) (fun n x hx ↦ hb b _ x hx)).intervalIntegrable

/-- **The path-integral representation of `ϑ̂`.** -/
theorem thetaHat_eq_integral (hN1 : 0 < N1) (hN2 : 0 < N2) {c1 c2 : ℝ × ℝ}
    (h1 : NegCone N1 N2 c1) (h2 : NegCone N1 N2 c2) (a b : ℝ × ℝ) (τ : ℂ) (hτ : 0 < τ.im) :
    thetaHat N1 N2 c1 c2 a b τ = 2 * (√τ.im : ℂ) *
      ∫ t in hypT N1 N2 c2..hypT N1 N2 c1, ∑' n, pth N1 N2 τ b (lpt a n) t := by
  rw [thetaHat, ← tsum_integral_pth hN1 hN2 _ _ a b τ hτ, ← tsum_mul_left]
  exact tsum_congr fun n ↦ thetaHatTerm_eq hN1 hN2 h1 h2 a b τ hτ n

/-- **Absolute convergence** of the series defining `ϑ̂`. -/
theorem summable_norm_thetaHatTerm (hN1 : 0 < N1) (hN2 : 0 < N2) {c1 c2 : ℝ × ℝ}
    (h1 : NegCone N1 N2 c1) (h2 : NegCone N1 N2 c2) (a b : ℝ × ℝ) (τ : ℂ) (hτ : 0 < τ.im) :
    Summable fun n ↦ ‖thetaHatTerm N1 N2 c1 c2 a b τ n‖ := by
  set t1 := hypT N1 N2 c1
  set t2 := hypT N1 N2 c2
  obtain ⟨δ, hδ, W, -, hb⟩ := exists_pth_bound hN1 hN2 t2 t1 τ hτ
  refine Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun n ↦ ?_)
    ((summable_pth_bound hδ W a).mul_left (2 * √τ.im * |t1 - t2|))
  rw [thetaHatTerm_eq hN1 hN2 h1 h2 a b τ hτ n, norm_mul]
  have hI := intervalIntegral.norm_integral_le_of_norm_le_const (a := t2) (b := t1)
    (f := pth N1 N2 τ b (lpt a n)) fun t ht ↦ hb b _ t (Set.uIoc_subset_uIcc ht)
  have e : ‖(2 : ℂ) * (√τ.im : ℂ)‖ = 2 * √τ.im := by
    rw [norm_mul, Complex.norm_ofNat, Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _)]
  rw [e]
  calc 2 * √τ.im * ‖∫ t in t2..t1, pth N1 N2 τ b (lpt a n) t‖ ≤ 2 * √τ.im *
      (W * rexp (1 * (|(lpt a n).1| + |(lpt a n).2|) - π * δ * ((lpt a n).1 ^ 2 +
        (lpt a n).2 ^ 2)) * |t1 - t2|) := mul_le_mul_of_nonneg_left hI (by positivity)
    _ = _ := by ring

lemma summable_thetaHatTerm (hN1 : 0 < N1) (hN2 : 0 < N2) {c1 c2 : ℝ × ℝ}
    (h1 : NegCone N1 N2 c1) (h2 : NegCone N1 N2 c2) (a b : ℝ × ℝ) (τ : ℂ) (hτ : 0 < τ.im) :
    Summable (thetaHatTerm N1 N2 c1 c2 a b τ) :=
  (summable_norm_thetaHatTerm hN1 hN2 h1 h2 a b τ hτ).of_norm

/-! ### Elliptic laws in the characteristics -/

lemma lpt_add (a : ℝ × ℝ) (k n : ℤ × ℤ) :
    lpt (a + ((k.1 : ℝ), (k.2 : ℝ))) n = lpt a (n + k) := by
  simp only [lpt]; ext <;> simp <;> ring

/-- `ϑ̂_{a+λ,b} = ϑ̂_{a,b}` for `λ ∈ ℤ²`. -/
theorem thetaHat_add_int (c1 c2 a b : ℝ × ℝ) (k : ℤ × ℤ) (τ : ℂ) :
    thetaHat N1 N2 c1 c2 (a + ((k.1 : ℝ), (k.2 : ℝ))) b τ = thetaHat N1 N2 c1 c2 a b τ := by
  simp only [thetaHat, thetaHatTerm, lpt_add]
  exact (Equiv.addRight k).tsum_eq (fun n ↦ ((rhoC N1 N2 c1 τ.im (lpt a n) -
    rhoC N1 N2 c2 τ.im (lpt a n) : ℝ) : ℂ) * cexp (2 * π * I * τ * Qf N1 N2 (lpt a n)) *
      cexp (2 * π * I * Bf N1 N2 (lpt a n) b))

/-- `ϑ̂_{a,b+μ} = e(B(a, μ))·ϑ̂_{a,b}` for `μ = (k₁/N₁, k₂/N₂) ∈ A⁻¹ℤ²`. -/
theorem thetaHat_add_dual (hN1 : N1 ≠ 0) (hN2 : N2 ≠ 0) (c1 c2 a b : ℝ × ℝ) (k : ℤ × ℤ)
    (τ : ℂ) :
    thetaHat N1 N2 c1 c2 a (b + ((k.1 : ℝ) / N1, (k.2 : ℝ) / N2)) τ =
      cexp (2 * π * I * Bf N1 N2 a ((k.1 : ℝ) / N1, (k.2 : ℝ) / N2)) *
        thetaHat N1 N2 c1 c2 a b τ := by
  rw [thetaHat, thetaHat, ← tsum_mul_left]
  refine tsum_congr fun n ↦ ?_
  simp only [thetaHatTerm]
  have e : cexp (2 * π * I * Bf N1 N2 (lpt a n) (b + ((k.1 : ℝ) / N1, (k.2 : ℝ) / N2))) =
      cexp (2 * π * I * Bf N1 N2 a ((k.1 : ℝ) / N1, (k.2 : ℝ) / N2)) *
        cexp (2 * π * I * Bf N1 N2 (lpt a n) b) := by
    have hk : cexp (2 * π * I * ((n.1 * k.1 - n.2 * k.2 : ℤ) : ℂ)) = 1 := by
      rw [Complex.exp_eq_one_iff]; exact ⟨_, by ring⟩
    rw [← mul_one (cexp (2 * π * I * Bf N1 N2 a _)), ← hk, ← Complex.exp_add, ← Complex.exp_add]
    congr 1
    simp only [Bf, lpt, Prod.fst_add, Prod.snd_add]
    have hN1' : (N1 : ℂ) ≠ 0 := by exact_mod_cast hN1
    have hN2' : (N2 : ℂ) ≠ 0 := by exact_mod_cast hN2
    push_cast
    field_simp
    ring
  rw [e]
  ring

/-- `ϑ̂_{−a,−b} = −ϑ̂_{a,b}`. -/
theorem thetaHat_neg (c1 c2 a b : ℝ × ℝ) (τ : ℂ) :
    thetaHat N1 N2 c1 c2 (-a) (-b) τ = -thetaHat N1 N2 c1 c2 a b τ := by
  rw [thetaHat, thetaHat, ← tsum_neg, ← (Equiv.neg (ℤ × ℤ)).tsum_eq]
  refine tsum_congr fun n ↦ ?_
  have e : lpt (-a) (Equiv.neg (ℤ × ℤ) n) = -lpt a n := by
    simp only [lpt, Equiv.neg_apply]; ext <;> simp <;> ring
  simp only [thetaHatTerm, e, rhoC]
  have hB : ∀ c r : ℝ × ℝ, Bf N1 N2 c (-r) = -Bf N1 N2 c r := fun c r ↦ by
    simp only [Bf, Prod.fst_neg, Prod.snd_neg]; ring
  have hQ : Qf N1 N2 (-lpt a n) = Qf N1 N2 (lpt a n) := by
    simp only [Qf, Prod.fst_neg, Prod.snd_neg, neg_sq]
  have hBB : Bf N1 N2 (-lpt a n) (-b) = Bf N1 N2 (lpt a n) b := by
    simp only [Bf, Prod.fst_neg, Prod.snd_neg]; ring
  rw [hB, hB, hQ, hBB]
  simp only [mul_neg, neg_div, erfE_neg]
  push_cast
  ring

/-! ### The modular laws -/

/-- **The T-law**: `ϑ̂_{a,b}(τ + 1) = e(−Q(a) − B(a, h))·ϑ̂_{a, a+b+h}(τ)`, `h = (1/2, 1/2)`. -/
theorem thetaHat_T (N1 N2 : ℕ) (c1 c2 a b : ℝ × ℝ) (τ : ℂ) :
    thetaHat N1 N2 c1 c2 a b (τ + 1) =
      cexp (-(2 * π * I * (Qf N1 N2 a + Bf N1 N2 a (1 / 2, 1 / 2)))) *
        thetaHat N1 N2 c1 c2 a (a + b + (1 / 2, 1 / 2)) τ := by
  rw [thetaHat, thetaHat, ← tsum_mul_left]
  refine tsum_congr fun n ↦ ?_
  simp only [thetaHatTerm, Complex.add_im, Complex.one_im, add_zero]
  obtain ⟨k1, hk1⟩ := Int.even_mul_succ_self (n.1 - 1)
  obtain ⟨k2, hk2⟩ := Int.even_mul_succ_self (n.2 - 1)
  have hk : cexp (2 * π * I * ((N2 * k2 - N1 * k1 : ℤ) : ℂ)) = 1 := by
    rw [Complex.exp_eq_one_iff]; exact ⟨_, by ring⟩
  have hk1' : ((n.1 : ℂ) * (n.1 - 1)) = 2 * k1 := by
    have := congrArg (fun x : ℤ ↦ (x : ℂ)) hk1; push_cast at this; linear_combination this
  have hk2' : ((n.2 : ℂ) * (n.2 - 1)) = 2 * k2 := by
    have := congrArg (fun x : ℤ ↦ (x : ℂ)) hk2; push_cast at this; linear_combination this
  have e : cexp (2 * π * I * (τ + 1) * Qf N1 N2 (lpt a n)) *
      cexp (2 * π * I * Bf N1 N2 (lpt a n) b) =
      cexp (-(2 * π * I * (Qf N1 N2 a + Bf N1 N2 a (1 / 2, 1 / 2)))) *
        (cexp (2 * π * I * τ * Qf N1 N2 (lpt a n)) *
          cexp (2 * π * I * Bf N1 N2 (lpt a n) (a + b + (1 / 2, 1 / 2)))) := by
    have hr : ∀ X Y : ℂ,
        cexp X * Y = cexp X * cexp (2 * π * I * ((N2 * k2 - N1 * k1 : ℤ) : ℂ)) * Y :=
      fun X Y ↦ by rw [hk, mul_one]
    rw [hr]
    simp only [← Complex.exp_add]
    congr 1
    simp only [Qf, Bf, lpt, Prod.fst_add, Prod.snd_add]
    push_cast
    linear_combination (π * I * N1 : ℂ) * hk1' - (π * I * N2 : ℂ) * hk2'
  rw [mul_assoc, e]
  ring

/-- Splitting a sum over `A⁻¹ℤ² − b` into the `N₁N₂` cosets of `ℤ²`, for any summable `F`. -/
lemma tsum_dual_split (N1 N2 : ℕ) [NeZero N1] [NeZero N2] (F : ℝ × ℝ → ℂ) (b : ℝ × ℝ)
    (hF : Summable fun m : ℤ × ℤ ↦ F (((m.1 : ℝ) / N1, (m.2 : ℝ) / N2) - b)) :
    ∑' m : ℤ × ℤ, F (((m.1 : ℝ) / N1, -(m.2 : ℝ) / N2) - b) =
      ∑ j : Fin N1, ∑ l : Fin N2, ∑' n : ℤ × ℤ,
        F (lpt (-b + (((j : ℕ) : ℝ) / N1, ((l : ℕ) : ℝ) / N2)) n) := by
  have hN1 : (0 : ℝ) < N1 := Nat.cast_pos.2 (Nat.pos_of_ne_zero (NeZero.ne N1))
  have hN2 : (0 : ℝ) < N2 := Nat.cast_pos.2 (Nat.pos_of_ne_zero (NeZero.ne N2))
  set g : ℤ × ℤ → ℂ := fun m ↦ F (((m.1 : ℝ) / N1, (m.2 : ℝ) / N2) - b) with hg
  have e1 : ∑' m : ℤ × ℤ, F (((m.1 : ℝ) / N1, -(m.2 : ℝ) / N2) - b) =
      ∑' m : ℤ × ℤ, g ((Equiv.prodCongr (Equiv.refl ℤ) (Equiv.neg ℤ)) m) := by
    refine tsum_congr fun m ↦ ?_
    simp only [hg, Equiv.prodCongr_apply, Equiv.coe_refl, Prod.map_fst, Prod.map_snd, id_eq,
      Equiv.neg_apply, Int.cast_neg, neg_div]
  rw [e1, Equiv.tsum_eq, tsum_coset N1 N2 g hF]
  refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun l _ ↦ tsum_congr fun n ↦ ?_
  simp only [hg, lpt]
  congr 1
  ext <;> simp <;> field_simp <;> ring

/-- **The S-law** (Zwegers, Cor. 2.9, for `A = diag(N₁, −N₂)`):
`ϑ̂_{a,b}(−1/τ) = −τ·e(B(a, b))/√(N₁N₂)·Σ_{p∈A⁻¹ℤ²/ℤ²} ϑ̂_{−b+p, a}(τ)`. -/
theorem thetaHat_S (N1 N2 : ℕ) [NeZero N1] [NeZero N2] {c1 c2 : ℝ × ℝ}
    (h1 : NegCone N1 N2 c1) (h2 : NegCone N1 N2 c2) (a b : ℝ × ℝ) (τ : ℂ) (hτ : 0 < τ.im) :
    thetaHat N1 N2 c1 c2 a b (-1 / τ) =
      -τ * cexp (2 * π * I * Bf N1 N2 a b) / (√((N1 : ℝ) * N2) : ℂ) *
        ∑ j : Fin N1, ∑ l : Fin N2,
          thetaHat N1 N2 c1 c2 (-b + (((j : ℕ) : ℝ) / N1, ((l : ℕ) : ℝ) / N2)) a τ := by
  have hN1 : (0 : ℝ) < N1 := Nat.cast_pos.2 (Nat.pos_of_ne_zero (NeZero.ne N1))
  have hN2 : (0 : ℝ) < N2 := Nat.cast_pos.2 (Nat.pos_of_ne_zero (NeZero.ne N2))
  have hτ' : 0 < (-1 / τ).im := by rw [im_neg_inv]; have := hτ; positivity
  set t1 := hypT (N1 : ℝ) N2 c1
  set t2 := hypT (N1 : ℝ) N2 c2
  set p : Fin N1 → Fin N2 → ℝ × ℝ := fun j l ↦ -b + (((j : ℕ) : ℝ) / N1, ((l : ℕ) : ℝ) / N2)
  rw [thetaHat_eq_integral hN1 hN2 h1 h2 a b _ hτ']
  simp_rw [thetaHat_eq_integral hN1 hN2 h1 h2 _ a τ hτ]
  set K : ℂ := ((‖τ‖ / √((N1 : ℝ) * N2) : ℝ) : ℂ)
  rw [intervalIntegral.integral_congr (g := fun t ↦ -τ * K * cexp (2 * π * I * Bf N1 N2 a b) *
      ∑ j : Fin N1, ∑ l : Fin N2, ∑' n : ℤ × ℤ, pth N1 N2 τ a (lpt (p j l) n) t) fun t _ ↦ by
    simp only [pth]
    have hS := siegel_S_lin hN1 hN2 (hyp (N1 : ℝ) N2 t) (hyp_Q hN1 hN2 t) (hypD (N1 : ℝ) N2 t)
      (Bf_hypD_hyp hN1 hN2 t) a b τ hτ
    simp only [lpt]
    rw [hS]
    congr 1
    obtain ⟨δ, hδ, W, -, hb⟩ := exists_pth_bound hN1 hN2 t t τ hτ
    refine tsum_dual_split N1 N2 (fun r ↦ (Bf N1 N2 r (hypD (N1 : ℝ) N2 t) : ℂ) *
      thT N1 N2 τ (hyp (N1 : ℝ) N2 t) a r) b ?_
    refine Summable.of_norm_bounded ((summable_explin_gauss hδ 1
      (one_div_ne_zero hN1.ne') (one_div_ne_zero hN2.ne') (-b.1) (-b.2)).mul_left W)
      fun m ↦ ?_
    refine (hb a _ t Set.left_mem_uIcc).trans_eq ?_
    simp only [Prod.fst_sub, Prod.snd_sub]
    ring_nf]
  rw [intervalIntegral.integral_const_mul]
  have hI2 : ∀ j : Fin N1, IntervalIntegrable (fun t ↦ ∑ l : Fin N2, ∑' n : ℤ × ℤ,
      pth N1 N2 τ a (lpt (p j l) n) t) MeasureTheory.volume t2 t1 := by
    intro j
    have := IntervalIntegrable.sum Finset.univ
      (fun l _ ↦ intervalIntegrable_tsum_pth hN1 hN2 t1 t2 (p j l) a τ hτ)
    refine this.congr fun x _ ↦ ?_
    simp only [Finset.sum_apply]
  rw [intervalIntegral.integral_finsetSum (fun j _ ↦ hI2 j)]
  simp_rw [intervalIntegral.integral_finsetSum
    (fun l _ ↦ intervalIntegrable_tsum_pth hN1 hN2 t1 t2 (p _ l) a τ hτ)]
  simp_rw [← Finset.mul_sum]
  have hv : √((-1 / τ).im) * (‖τ‖ / √((N1 : ℝ) * N2)) = √τ.im / √((N1 : ℝ) * N2) := by
    rw [im_neg_inv, norm_eq_sqrt_sq_add_sq, Real.sqrt_div hτ.le]
    have : 0 < √(τ.re ^ 2 + τ.im ^ 2) := Real.sqrt_pos.2 (by positivity)
    field_simp
  have hv' : (√((-1 / τ).im) : ℂ) * K = (√τ.im : ℂ) / (√((N1 : ℝ) * N2) : ℂ) := by
    simp only [K]; rw [← ofReal_mul, hv]; push_cast; ring
  linear_combination (2 * -τ * cexp (2 * π * I * Bf N1 N2 a b) * ∑ j : Fin N1, ∑ l : Fin N2,
    ∫ t in t2..t1, ∑' n : ℤ × ℤ, pth N1 N2 τ a (lpt (p j l) n) t) * hv'

end QSeries.Indefinite
