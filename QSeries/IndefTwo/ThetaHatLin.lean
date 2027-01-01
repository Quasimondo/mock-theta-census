module

public import QSeries.Indefinite.ThetaHol
import Mathlib.Tactic

/-!
# The weight-2 completed indefinite theta function of signature `(1, 1)` with a linear factor

For `A = diag(N₁, −N₂)`, `Q(r) = (N₁r₁² − N₂r₂²)/2`, `B(r, s) = N₁r₁s₁ − N₂r₂s₂`, `c₁, c₂` in the
negative cone and a direction `w ∈ ℝ²`, the completed weight-2 theta function (Zwegers' derivative
in the elliptic variable, Vignéras' completion of the linear factor `B(r, w)`) is

  `Θ̂_w(a, b; τ) = Σ_{r∈a+ℤ²} [B(r, w)(ρ^{c₁} − ρ^{c₂})(r√v) − (g^{c₁}_w − g^{c₂}_w)(r)/(4πv)]
      q^{Q(r)} e(B(r, b))`,

  `g^c_w(r) = 2√v·B(c, w)/√(−Q(c))·e^{−πvB(c,r)²/(−Q(c))}`

(`thetaHatLin`, `gaussC`); `g^c_w(r)` is the derivative of `ρ^c(r√v)` in `r` along `w`, so the
correction term is `(1/(2π√v))·B(c, w)/√(−Q(c))·e^{−πvB(c,r)²/(−Q(c))}`. We prove

* `summable_norm_linTerm`: absolute convergence, and the same for the parts
  `L = Σ B(r, w)(ρ^{c₁} − ρ^{c₂})q^{Q(r)}e(B(r, b))` (`thetaL`) and
  `G = Σ (g^{c₁}_w − g^{c₂}_w) q^{Q(r)}e(B(r, b))` (`thetaG`), with `Θ̂_w = L − G/(4πv)`
  (`thetaHatLin_eq`);
* `hasDerivAt_thetaHat_char`: `d/ds ϑ̂_{a, b+sw}|_{s=0} = 2πi·L`;
* `hasDerivAt_thetaHat_shift`: `d/ds ϑ̂_{a+sw, b}|_{s=0} = 2πiτ·L + 2πiB(w, b)·ϑ̂_{a,b} + G`
  (termwise differentiation, with the bounds `C·e^{γ|r|₁ − πδ|r|²}` uniform in `b` and `r`);
* `thetaHatLin_eq_hol_add`: `Θ̂_w = Σ (sgn B(c₁, r) − sgn B(c₂, r))B(r, w)q^{Q(r)}e(B(r, b))
  + Σ_{c₁} − Σ_{c₂}` with the absolutely convergent correction series
  `Σ [B(r, w)(ρ^c(r√v) − sgn B(c, r)) − g^c_w(r)/(4πv)] q^{Q(r)} e(B(r, b))` (`thetaCorrLin`).

The modular laws are in `QSeries.IndefTwo.ThetaHatLinLaws`.
-/

@[expose] public section

noncomputable section

open Complex Real
open QSeries.Indefinite

namespace QSeries.IndefTwo

section Def

variable (N1 N2 : ℝ)

/-- `(ρ^{c₁} − ρ^{c₂})(r√v)·q^{Q(r)}·e(B(r, b))` as a function of `r`. -/
def hatF (c1 c2 b : ℝ × ℝ) (τ : ℂ) (r : ℝ × ℝ) : ℂ :=
  ((rhoC N1 N2 c1 τ.im r - rhoC N1 N2 c2 τ.im r : ℝ) : ℂ) *
    cexp (2 * π * I * τ * Qf N1 N2 r) * cexp (2 * π * I * Bf N1 N2 r b)

/-- `g^c_w(r) = 2√v·B(c, w)/√(−Q(c))·e^{−πvB(c,r)²/(−Q(c))}`, the derivative of `ρ^c(r√v)`
along `w`. -/
def gaussC (w c : ℝ × ℝ) (v : ℝ) (r : ℝ × ℝ) : ℝ :=
  2 * rexp (-π * (√v * Bf N1 N2 c r / √(-Qf N1 N2 c)) ^ 2) *
    (√v * Bf N1 N2 c w / √(-Qf N1 N2 c))

/-- `B(r, w)·(ρ^{c₁} − ρ^{c₂})(r√v)·q^{Q(r)}·e(B(r, b))`. -/
def linL (w c1 c2 b : ℝ × ℝ) (τ : ℂ) (r : ℝ × ℝ) : ℂ :=
  (Bf N1 N2 r w : ℂ) * hatF N1 N2 c1 c2 b τ r

/-- `(g^{c₁}_w − g^{c₂}_w)(r)·q^{Q(r)}·e(B(r, b))`. -/
def gaussT (w c1 c2 b : ℝ × ℝ) (τ : ℂ) (r : ℝ × ℝ) : ℂ :=
  ((gaussC N1 N2 w c1 τ.im r - gaussC N1 N2 w c2 τ.im r : ℝ) : ℂ) *
    cexp (2 * π * I * τ * Qf N1 N2 r) * cexp (2 * π * I * Bf N1 N2 r b)

/-- The term `[B(r, w)(ρ^{c₁} − ρ^{c₂})(r√v) − (g^{c₁}_w − g^{c₂}_w)(r)/(4πv)]·q^{Q(r)}e(B(r, b))`
of `Θ̂_w`. -/
def linTerm (w c1 c2 b : ℝ × ℝ) (τ : ℂ) (r : ℝ × ℝ) : ℂ :=
  ((Bf N1 N2 r w * (rhoC N1 N2 c1 τ.im r - rhoC N1 N2 c2 τ.im r) -
    (gaussC N1 N2 w c1 τ.im r - gaussC N1 N2 w c2 τ.im r) / (4 * π * τ.im) : ℝ) : ℂ) *
    cexp (2 * π * I * τ * Qf N1 N2 r) * cexp (2 * π * I * Bf N1 N2 r b)

/-- **The weight-2 completed indefinite theta function** `Θ̂^{c₁,c₂}_{w; a,b}(τ)`. -/
def thetaHatLin (w c1 c2 a b : ℝ × ℝ) (τ : ℂ) : ℂ :=
  ∑' n, linTerm N1 N2 w c1 c2 b τ (lpt a n)

/-- `L = Σ_{r∈a+ℤ²} B(r, w)(ρ^{c₁} − ρ^{c₂})(r√v) q^{Q(r)} e(B(r, b))`. -/
def thetaL (w c1 c2 a b : ℝ × ℝ) (τ : ℂ) : ℂ := ∑' n, linL N1 N2 w c1 c2 b τ (lpt a n)

/-- `G = Σ_{r∈a+ℤ²} (g^{c₁}_w − g^{c₂}_w)(r) q^{Q(r)} e(B(r, b))`. -/
def thetaG (w c1 c2 a b : ℝ × ℝ) (τ : ℂ) : ℂ := ∑' n, gaussT N1 N2 w c1 c2 b τ (lpt a n)

/-- The term `(sgn B(c₁, r) − sgn B(c₂, r))·B(r, w)·q^{Q(r)}·e(B(r, b))`. -/
def holLinTerm (w c1 c2 b : ℝ × ℝ) (τ : ℂ) (r : ℝ × ℝ) : ℂ :=
  (((Real.sign (Bf N1 N2 c1 r) - Real.sign (Bf N1 N2 c2 r)) * Bf N1 N2 r w : ℝ) : ℂ) *
    cexp (2 * π * I * τ * Qf N1 N2 r) * cexp (2 * π * I * Bf N1 N2 r b)

/-- The holomorphic weight-2 series `Σ_{r∈a+ℤ²} (sgn B(c₁, r) − sgn B(c₂, r))·B(r, w)·q^{Q(r)}
e(B(r, b))`. -/
def thetaHolLin (w c1 c2 a b : ℝ × ℝ) (τ : ℂ) : ℂ :=
  ∑' n, holLinTerm N1 N2 w c1 c2 b τ (lpt a n)

/-- The term `[B(r, w)(ρ^c(r√v) − sgn B(c, r)) − g^c_w(r)/(4πv)]·q^{Q(r)}·e(B(r, b))`. -/
def corrLinTerm (w c b : ℝ × ℝ) (τ : ℂ) (r : ℝ × ℝ) : ℂ :=
  ((Bf N1 N2 r w * (rhoC N1 N2 c τ.im r - Real.sign (Bf N1 N2 c r)) -
    gaussC N1 N2 w c τ.im r / (4 * π * τ.im) : ℝ) : ℂ) *
    cexp (2 * π * I * τ * Qf N1 N2 r) * cexp (2 * π * I * Bf N1 N2 r b)

/-- The weight-2 correction series of `c`. -/
def thetaCorrLin (w c a b : ℝ × ℝ) (τ : ℂ) : ℂ := ∑' n, corrLinTerm N1 N2 w c b τ (lpt a n)

/-- The gauge `e^{γ|r|₁ − πδ|r|²}` of the bounds. -/
def gb (γ δ : ℝ) (r : ℝ × ℝ) : ℝ := rexp (γ * (|r.1| + |r.2|) - π * δ * (r.1 ^ 2 + r.2 ^ 2))

end Def

variable {N1 N2 : ℝ}

lemma thetaHatTerm_eq_hatF (c1 c2 a b : ℝ × ℝ) (τ : ℂ) (n : ℤ × ℤ) :
    thetaHatTerm N1 N2 c1 c2 a b τ n = hatF N1 N2 c1 c2 b τ (lpt a n) := rfl

lemma thetaHat_eq_tsum_hatF (c1 c2 a b : ℝ × ℝ) (τ : ℂ) :
    thetaHat N1 N2 c1 c2 a b τ = ∑' n, hatF N1 N2 c1 c2 b τ (lpt a n) := rfl

lemma linTerm_eq (w c1 c2 b : ℝ × ℝ) (τ : ℂ) (r : ℝ × ℝ) :
    linTerm N1 N2 w c1 c2 b τ r =
      linL N1 N2 w c1 c2 b τ r - gaussT N1 N2 w c1 c2 b τ r / (4 * π * τ.im) := by
  simp only [linTerm, linL, gaussT, hatF]
  push_cast
  ring

lemma linTerm_eq_hol_add (w c1 c2 b : ℝ × ℝ) (τ : ℂ) (r : ℝ × ℝ) :
    linTerm N1 N2 w c1 c2 b τ r = holLinTerm N1 N2 w c1 c2 b τ r +
      corrLinTerm N1 N2 w c1 b τ r - corrLinTerm N1 N2 w c2 b τ r := by
  simp only [linTerm, holLinTerm, corrLinTerm]
  push_cast
  ring

lemma lpt_add_smul (a w : ℝ × ℝ) (s : ℝ) (n : ℤ × ℤ) :
    lpt (a + s • w) n = lpt a n + s • w := by
  simp only [lpt]; abel

/-! ### Bounds -/

lemma norm_coef_qe (x : ℝ) (τ : ℂ) (b r : ℝ × ℝ) :
    ‖(x : ℂ) * cexp (2 * π * I * τ * Qf N1 N2 r) * cexp (2 * π * I * Bf N1 N2 r b)‖ =
      |x| * rexp (-2 * π * τ.im * Qf N1 N2 r) := by
  rw [norm_mul, norm_mul, norm_cexp_two_pi_I_real, norm_cexp_tau_real, mul_one,
    Complex.norm_real, Real.norm_eq_abs]

lemma summable_gb {δ : ℝ} (hδ : 0 < δ) (γ : ℝ) (a : ℝ × ℝ) :
    Summable fun n : ℤ × ℤ ↦ gb γ δ (lpt a n) := by
  refine (summable_explin_gauss hδ γ one_ne_zero one_ne_zero a.1 a.2).congr fun n ↦ ?_
  simp only [gb, lpt, Prod.fst_add, Prod.snd_add, one_mul, add_comm]

lemma gb_mono {γ γ' δ δ' : ℝ} (hγ : γ ≤ γ') (hδ : δ' ≤ δ) (r : ℝ × ℝ) :
    gb γ δ r ≤ gb γ' δ' r := by
  unfold gb
  apply Real.exp_le_exp.2
  have h1 : 0 ≤ |r.1| + |r.2| := by positivity
  have h2 : 0 ≤ r.1 ^ 2 + r.2 ^ 2 := by positivity
  have := mul_le_mul_of_nonneg_right hγ h1
  have := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hδ pi_pos.le) h2
  linarith

lemma abs_mul_gb_le (γ δ : ℝ) (r : ℝ × ℝ) :
    (|r.1| + |r.2|) * gb γ δ r ≤ gb (γ + 1) δ r := by
  have e : gb (γ + 1) δ r = rexp (|r.1| + |r.2|) * gb γ δ r := by
    unfold gb; rw [← Real.exp_add]; congr 1; ring
  rw [e]
  exact mul_le_mul_of_nonneg_right (le_exp_self _) (exp_pos _).le

lemma exp_neg_le_gb {γ : ℝ} (hγ : 0 ≤ γ) (δ : ℝ) (r : ℝ × ℝ) :
    rexp (-π * δ * (r.1 ^ 2 + r.2 ^ 2)) ≤ gb γ δ r := by
  unfold gb
  apply Real.exp_le_exp.2
  have : 0 ≤ γ * (|r.1| + |r.2|) := by positivity
  linarith

/-- The gauge under the shift `r ↦ r + sw`, `|s| ≤ 1`. -/
lemma gb_shift {γ δ : ℝ} (hγ : 0 ≤ γ) (hδ : 0 < δ) (x w : ℝ × ℝ) {s : ℝ} (hs : |s| ≤ 1) :
    gb γ δ (x + s • w) ≤
      rexp (γ * (|w.1| + |w.2|) + π * δ * (w.1 ^ 2 + w.2 ^ 2)) * gb γ (δ / 2) x := by
  unfold gb
  rw [← Real.exp_add]
  apply Real.exp_le_exp.2
  simp only [Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
  have hs2 : s ^ 2 ≤ 1 := by nlinarith [sq_abs s, abs_nonneg s]
  have hsw : ∀ y : ℝ, |s * y| ≤ |y| := fun y ↦ by
    rw [abs_mul]; nlinarith [abs_nonneg y, abs_nonneg s]
  have hx1 : |x.1 + s * w.1| ≤ |x.1| + |w.1| := (abs_add_le _ _).trans (add_le_add le_rfl (hsw _))
  have hx2 : |x.2 + s * w.2| ≤ |x.2| + |w.2| := (abs_add_le _ _).trans (add_le_add le_rfl (hsw _))
  have hq1 : x.1 ^ 2 / 2 - w.1 ^ 2 ≤ (x.1 + s * w.1) ^ 2 := by
    nlinarith [sq_nonneg (x.1 + 2 * s * w.1), sq_nonneg w.1]
  have hq2 : x.2 ^ 2 / 2 - w.2 ^ 2 ≤ (x.2 + s * w.2) ^ 2 := by
    nlinarith [sq_nonneg (x.2 + 2 * s * w.2), sq_nonneg w.2]
  have hpd : 0 < π * δ := mul_pos pi_pos hδ
  have := mul_le_mul_of_nonneg_left (add_le_add hx1 hx2) hγ
  have := mul_le_mul_of_nonneg_left (add_le_add hq1 hq2) hpd.le
  nlinarith

variable (hN1 : 0 < N1) (hN2 : 0 < N2)
include hN1 hN2

/-- The uniform bound `‖(ρ^{c₁} − ρ^{c₂})(r√v)q^{Q(r)}e(B(r,b))‖ ≤ C·e^{|r|₁ − πδ|r|²}`. -/
lemma exists_hatF_bound {c1 c2 : ℝ × ℝ} (h1 : NegCone N1 N2 c1) (h2 : NegCone N1 N2 c2)
    (τ : ℂ) (hτ : 0 < τ.im) :
    ∃ C ≥ 0, ∃ δ > 0, ∀ b r : ℝ × ℝ, ‖hatF N1 N2 c1 c2 b τ r‖ ≤ C * gb 1 δ r := by
  set t1 := hypT N1 N2 c1
  set t2 := hypT N1 N2 c2
  obtain ⟨δ, hδ, W, hW, hb⟩ := exists_pth_bound hN1 hN2 t2 t1 τ hτ
  refine ⟨2 * √τ.im * (W * |t1 - t2|), by positivity, δ, hδ, fun b r ↦ ?_⟩
  have hl : lpt r 0 = r := by simp [lpt]
  have e := thetaHatTerm_eq hN1 hN2 h1 h2 r b τ hτ 0
  rw [thetaHatTerm_eq_hatF, hl] at e
  rw [e, norm_mul]
  have hI := intervalIntegral.norm_integral_le_of_norm_le_const (a := t2) (b := t1)
    (f := pth N1 N2 τ b r) fun t ht ↦ hb b r t (Set.uIoc_subset_uIcc ht)
  have e2 : ‖(2 : ℂ) * (√τ.im : ℂ)‖ = 2 * √τ.im := by
    rw [norm_mul, Complex.norm_ofNat, Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _)]
  rw [e2]
  calc 2 * √τ.im * ‖∫ t in t2..t1, pth N1 N2 τ b r t‖ ≤
      2 * √τ.im * (W * rexp (1 * (|r.1| + |r.2|) - π * δ * (r.1 ^ 2 + r.2 ^ 2)) * |t1 - t2|) :=
        mul_le_mul_of_nonneg_left hI (by positivity)
    _ = _ := by simp only [gb]; ring

omit hN1 hN2 in
lemma sqrt_div_sq {v k : ℝ} (hv : 0 ≤ v) (hk : 0 ≤ k) (x : ℝ) :
    (√v * x / √k) ^ 2 = v * x ^ 2 / k := by
  rw [div_pow, mul_pow, Real.sq_sqrt hv, Real.sq_sqrt hk]

/-- The Gaussian and the sign-correction bounds for one `c` with `Q(c) < 0`. -/
lemma exists_gauss_bound {c : ℝ × ℝ} (hc : Qf N1 N2 c < 0) (w : ℝ × ℝ) {v : ℝ} (hv : 0 < v) :
    ∃ K ≥ 0, ∃ δ > 0, ∀ r : ℝ × ℝ,
      |gaussC N1 N2 w c v r| * rexp (-2 * π * v * Qf N1 N2 r) ≤
        K * rexp (-π * δ * (r.1 ^ 2 + r.2 ^ 2)) ∧
      |rhoC N1 N2 c v r - Real.sign (Bf N1 N2 c r)| * rexp (-2 * π * v * Qf N1 N2 r) ≤
        rexp (-π * δ * (r.1 ^ 2 + r.2 ^ 2)) := by
  obtain ⟨δ, hδ, hq⟩ := corr_quad_lower hN1 hN2 hc
  have hk : 0 < -Qf N1 N2 c := neg_pos.2 hc
  refine ⟨2 * |√v * Bf N1 N2 c w / √(-Qf N1 N2 c)|, by positivity, v * δ, by positivity,
    fun r ↦ ⟨?_, ?_⟩⟩
  · have hE : rexp (-π * (√v * Bf N1 N2 c r / √(-Qf N1 N2 c)) ^ 2) *
        rexp (-2 * π * v * Qf N1 N2 r) ≤ rexp (-π * (v * δ) * (r.1 ^ 2 + r.2 ^ 2)) := by
      rw [← Real.exp_add, sqrt_div_sq hv.le hk.le]
      apply Real.exp_le_exp.2
      have := mul_le_mul_of_nonneg_left (hq r) (mul_nonneg pi_pos.le hv.le)
      have e : v * Bf N1 N2 c r ^ 2 / -Qf N1 N2 c = v * (Bf N1 N2 c r ^ 2 / -Qf N1 N2 c) := by
        ring
      rw [e]
      nlinarith
    rw [gaussC, abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2),
      abs_of_pos (exp_pos _)]
    calc 2 * rexp (-π * (√v * Bf N1 N2 c r / √(-Qf N1 N2 c)) ^ 2) *
          |√v * Bf N1 N2 c w / √(-Qf N1 N2 c)| * rexp (-2 * π * v * Qf N1 N2 r) =
        2 * |√v * Bf N1 N2 c w / √(-Qf N1 N2 c)| *
          (rexp (-π * (√v * Bf N1 N2 c r / √(-Qf N1 N2 c)) ^ 2) *
            rexp (-2 * π * v * Qf N1 N2 r)) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left hE (by positivity)
  · have h := rhoC_sub_sign_le N1 N2 hc hv r
    refine (mul_le_mul_of_nonneg_right h (exp_pos _).le).trans ?_
    rw [← Real.exp_add]
    apply Real.exp_le_exp.2
    have := mul_le_mul_of_nonneg_left (hq r) (mul_nonneg pi_pos.le hv.le)
    have e : v * Bf N1 N2 c r ^ 2 / -Qf N1 N2 c = v * (Bf N1 N2 c r ^ 2 / -Qf N1 N2 c) := by
      ring
    rw [e]
    nlinarith

omit hN1 hN2 in
lemma abs_Bf_le_gb (w r : ℝ × ℝ) (γ δ : ℝ) :
    |Bf N1 N2 r w| * gb γ δ r ≤ (|N1| * |w.1| + |N2| * |w.2|) * gb (γ + 1) δ r := by
  have h := abs_Bf_le N1 N2 r w
  calc |Bf N1 N2 r w| * gb γ δ r ≤ (|N1| * |w.1| + |N2| * |w.2|) * (|r.1| + |r.2|) *
      gb γ δ r := mul_le_mul_of_nonneg_right h (exp_pos _).le
    _ = (|N1| * |w.1| + |N2| * |w.2|) * ((|r.1| + |r.2|) * gb γ δ r) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (abs_mul_gb_le γ δ r) (by positivity)

/-- All bounds at once: `hatF`, `linL`, `gaussT` are `O(e^{2|r|₁ − πδ|r|²})` uniformly in `b`. -/
lemma exists_bounds {c1 c2 : ℝ × ℝ} (h1 : NegCone N1 N2 c1) (h2 : NegCone N1 N2 c2)
    (w : ℝ × ℝ) (τ : ℂ) (hτ : 0 < τ.im) :
    ∃ C ≥ 0, ∃ δ > 0, ∀ b r : ℝ × ℝ, ‖hatF N1 N2 c1 c2 b τ r‖ ≤ C * gb 2 δ r ∧
      ‖linL N1 N2 w c1 c2 b τ r‖ ≤ C * gb 2 δ r ∧ ‖gaussT N1 N2 w c1 c2 b τ r‖ ≤ C * gb 2 δ r := by
  obtain ⟨CF, hCF, δF, hδF, hF⟩ := exists_hatF_bound hN1 hN2 h1 h2 τ hτ
  obtain ⟨K1, hK1, δ1, hδ1, hg1⟩ := exists_gauss_bound hN1 hN2 h1.1 w hτ
  obtain ⟨K2, hK2, δ2, hδ2, hg2⟩ := exists_gauss_bound hN1 hN2 h2.1 w hτ
  set Wc := |N1| * |w.1| + |N2| * |w.2|
  set δ := min δF (min δ1 δ2)
  have hδ : 0 < δ := lt_min hδF (lt_min hδ1 hδ2)
  have hd1 : δ ≤ δF := min_le_left _ _
  have hd2 : δ ≤ δ1 := (min_le_right _ _).trans (min_le_left _ _)
  have hd3 : δ ≤ δ2 := (min_le_right _ _).trans (min_le_right _ _)
  refine ⟨CF + Wc * CF + (K1 + K2), by positivity, δ, hδ, fun b r ↦ ⟨?_, ?_, ?_⟩⟩
  · calc ‖hatF N1 N2 c1 c2 b τ r‖ ≤ CF * gb 1 δF r := hF b r
      _ ≤ CF * gb 2 δ r := mul_le_mul_of_nonneg_left (gb_mono (by norm_num) hd1 r) hCF
      _ ≤ _ := mul_le_mul_of_nonneg_right (by nlinarith [mul_nonneg (by positivity : 0 ≤ Wc) hCF])
          (exp_pos _).le
  · rw [linL, norm_mul, Complex.norm_real, Real.norm_eq_abs]
    calc |Bf N1 N2 r w| * ‖hatF N1 N2 c1 c2 b τ r‖ ≤ |Bf N1 N2 r w| * (CF * gb 1 δF r) :=
          mul_le_mul_of_nonneg_left (hF b r) (abs_nonneg _)
      _ = CF * (|Bf N1 N2 r w| * gb 1 δF r) := by ring
      _ ≤ CF * (Wc * gb 2 δF r) := by
          refine mul_le_mul_of_nonneg_left ?_ hCF
          have := abs_Bf_le_gb (N1 := N1) (N2 := N2) w r 1 δF
          norm_num at this ⊢; linarith
      _ ≤ CF * (Wc * gb 2 δ r) := by
          refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left ?_ (by positivity)) hCF
          exact gb_mono le_rfl hd1 r
      _ ≤ _ := by
          rw [← mul_assoc]
          refine mul_le_mul_of_nonneg_right ?_ (exp_pos _).le
          nlinarith [mul_nonneg (by positivity : 0 ≤ Wc) hCF]
  · rw [gaussT, norm_coef_qe]
    have e1 := (hg1 r).1
    have e2 := (hg2 r).1
    have hE1 : rexp (-π * δ1 * (r.1 ^ 2 + r.2 ^ 2)) ≤ gb 2 δ r :=
      (exp_neg_le_gb (by norm_num) δ1 r).trans (gb_mono le_rfl hd2 r)
    have hE2 : rexp (-π * δ2 * (r.1 ^ 2 + r.2 ^ 2)) ≤ gb 2 δ r :=
      (exp_neg_le_gb (by norm_num) δ2 r).trans (gb_mono le_rfl hd3 r)
    have hab := abs_sub (gaussC N1 N2 w c1 τ.im r) (gaussC N1 N2 w c2 τ.im r)
    have hX : 0 ≤ rexp (-2 * π * τ.im * Qf N1 N2 r) := (exp_pos _).le
    have hG : 0 ≤ gb 2 δ r := (exp_pos _).le
    calc |gaussC N1 N2 w c1 τ.im r - gaussC N1 N2 w c2 τ.im r| *
          rexp (-2 * π * τ.im * Qf N1 N2 r) ≤
        |gaussC N1 N2 w c1 τ.im r| * rexp (-2 * π * τ.im * Qf N1 N2 r) +
          |gaussC N1 N2 w c2 τ.im r| * rexp (-2 * π * τ.im * Qf N1 N2 r) := by
          rw [← add_mul]; exact mul_le_mul_of_nonneg_right hab hX
      _ ≤ K1 * gb 2 δ r + K2 * gb 2 δ r := by
          refine add_le_add (e1.trans ?_) (e2.trans ?_)
          · exact mul_le_mul_of_nonneg_left hE1 hK1
          · exact mul_le_mul_of_nonneg_left hE2 hK2
      _ ≤ _ := by
          rw [← add_mul]
          refine mul_le_mul_of_nonneg_right ?_ hG
          nlinarith [mul_nonneg (by positivity : 0 ≤ Wc) hCF]

/-! ### Absolute convergence -/

lemma summable_norm_linL {c1 c2 : ℝ × ℝ} (h1 : NegCone N1 N2 c1) (h2 : NegCone N1 N2 c2)
    (w a b : ℝ × ℝ) (τ : ℂ) (hτ : 0 < τ.im) :
    Summable fun n ↦ ‖linL N1 N2 w c1 c2 b τ (lpt a n)‖ := by
  obtain ⟨C, -, δ, hδ, hB⟩ := exists_bounds hN1 hN2 h1 h2 w τ hτ
  exact Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun n ↦ (hB b _).2.1)
    ((summable_gb hδ 2 a).mul_left C)

lemma summable_norm_gaussT {c1 c2 : ℝ × ℝ} (h1 : NegCone N1 N2 c1) (h2 : NegCone N1 N2 c2)
    (w a b : ℝ × ℝ) (τ : ℂ) (hτ : 0 < τ.im) :
    Summable fun n ↦ ‖gaussT N1 N2 w c1 c2 b τ (lpt a n)‖ := by
  obtain ⟨C, -, δ, hδ, hB⟩ := exists_bounds hN1 hN2 h1 h2 w τ hτ
  exact Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun n ↦ (hB b _).2.2)
    ((summable_gb hδ 2 a).mul_left C)

/-- **Absolute convergence** of the series defining `Θ̂_w`. -/
theorem summable_norm_linTerm {c1 c2 : ℝ × ℝ} (h1 : NegCone N1 N2 c1)
    (h2 : NegCone N1 N2 c2) (w a b : ℝ × ℝ) (τ : ℂ) (hτ : 0 < τ.im) :
    Summable fun n ↦ ‖linTerm N1 N2 w c1 c2 b τ (lpt a n)‖ := by
  refine Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun n ↦ ?_)
    ((summable_norm_linL hN1 hN2 h1 h2 w a b τ hτ).add
      ((summable_norm_gaussT hN1 hN2 h1 h2 w a b τ hτ).div_const (4 * π * τ.im)))
  rw [linTerm_eq]
  refine (norm_sub_le _ _).trans (add_le_add le_rfl (le_of_eq ?_))
  rw [norm_div]
  congr 1
  have e : (4 * π * τ.im : ℂ) = ((4 * π * τ.im : ℝ) : ℂ) := by push_cast; ring
  rw [e, Complex.norm_real, Real.norm_of_nonneg (by positivity)]

/-- `Θ̂_w = L − G/(4πv)`. -/
theorem thetaHatLin_eq {c1 c2 : ℝ × ℝ} (h1 : NegCone N1 N2 c1) (h2 : NegCone N1 N2 c2)
    (w a b : ℝ × ℝ) (τ : ℂ) (hτ : 0 < τ.im) :
    thetaHatLin N1 N2 w c1 c2 a b τ =
      thetaL N1 N2 w c1 c2 a b τ - thetaG N1 N2 w c1 c2 a b τ / (4 * π * τ.im) := by
  have s1 := (summable_norm_linL hN1 hN2 h1 h2 w a b τ hτ).of_norm
  have s2 := ((summable_norm_gaussT hN1 hN2 h1 h2 w a b τ hτ).of_norm).div_const
    (4 * (π : ℂ) * (τ.im : ℂ))
  rw [thetaHatLin, thetaL, thetaG, ← tsum_div_const, ← s1.tsum_sub s2]
  refine tsum_congr fun n ↦ ?_
  rw [linTerm_eq]

/-! ### Termwise derivatives in the characteristics -/

omit hN1 hN2 in
/-- The derivative of the term along the shift `r ↦ r + sw`. -/
lemma hasDerivAt_hatF_shift (c1 c2 b : ℝ × ℝ) (τ : ℂ) (x w : ℝ × ℝ) (s : ℝ) :
    HasDerivAt (fun s : ℝ ↦ hatF N1 N2 c1 c2 b τ (x + s • w))
      (gaussT N1 N2 w c1 c2 b τ (x + s • w) +
        (2 * π * I * τ * Bf N1 N2 (x + s • w) w + 2 * π * I * Bf N1 N2 w b) *
          hatF N1 N2 c1 c2 b τ (x + s • w)) s := by
  have hρ : ∀ c : ℝ × ℝ, HasDerivAt (fun s : ℝ ↦ rhoC N1 N2 c τ.im (x + s • w))
      (gaussC N1 N2 w c τ.im (x + s • w)) s := fun c ↦ by
    have hi : HasDerivAt (fun s : ℝ ↦ √τ.im * Bf N1 N2 c (x + s • w) / √(-Qf N1 N2 c))
        (√τ.im * Bf N1 N2 c w / √(-Qf N1 N2 c)) s := by
      have e : (fun s : ℝ ↦ √τ.im * Bf N1 N2 c (x + s • w) / √(-Qf N1 N2 c)) = fun s ↦
          √τ.im * Bf N1 N2 c x / √(-Qf N1 N2 c) + s * (√τ.im * Bf N1 N2 c w / √(-Qf N1 N2 c)) := by
        funext s
        simp only [Bf, Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
        ring
      rw [e]
      simpa using ((hasDerivAt_id s).mul_const
        (√τ.im * Bf N1 N2 c w / √(-Qf N1 N2 c))).const_add (√τ.im * Bf N1 N2 c x / √(-Qf N1 N2 c))
    exact (hasDerivAt_erfE _).comp s hi
  have hR := ((hρ c1).sub (hρ c2)).ofReal_comp
  set A0 : ℂ := 2 * π * I * τ * Qf N1 N2 x + 2 * π * I * Bf N1 N2 x b
  set A1 : ℂ := 2 * π * I * (τ * Bf N1 N2 x w + Bf N1 N2 w b)
  set A2 : ℂ := 2 * π * I * τ * Qf N1 N2 w
  have e : ∀ s : ℝ, cexp (2 * π * I * τ * Qf N1 N2 (x + s • w)) *
      cexp (2 * π * I * Bf N1 N2 (x + s • w) b) = cexp (A0 + A1 * s + A2 * s ^ 2) := fun s ↦ by
    rw [← Complex.exp_add]
    congr 1
    simp only [A0, A1, A2, Qf, Bf, Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd,
      smul_eq_mul]
    push_cast
    ring
  have hE : HasDerivAt (fun s : ℝ ↦ cexp (2 * π * I * τ * Qf N1 N2 (x + s • w)) *
      cexp (2 * π * I * Bf N1 N2 (x + s • w) b))
      (cexp (2 * π * I * τ * Qf N1 N2 (x + s • w)) * cexp (2 * π * I * Bf N1 N2 (x + s • w) b) *
        (2 * π * I * τ * Bf N1 N2 (x + s • w) w + 2 * π * I * Bf N1 N2 w b)) s := by
    simp_rw [e]
    convert hasDerivAt_cexp_quad A0 A1 A2 s using 2
    simp only [A1, A2, Qf, Bf, Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd,
      smul_eq_mul]
    push_cast
    ring
  convert hR.mul hE using 1
  · funext s; simp only [hatF, Pi.mul_apply, Pi.sub_apply]; ring
  · simp only [gaussT, hatF, Pi.sub_apply]; push_cast; ring

omit hN1 hN2 in
/-- The derivative of the term in the characteristic `b`, along `w`. -/
lemma hasDerivAt_hatF_char (c1 c2 b : ℝ × ℝ) (τ : ℂ) (r w : ℝ × ℝ) (s : ℝ) :
    HasDerivAt (fun s : ℝ ↦ hatF N1 N2 c1 c2 (b + s • w) τ r)
      (2 * π * I * Bf N1 N2 r w * hatF N1 N2 c1 c2 (b + s • w) τ r) s := by
  set R : ℂ := ((rhoC N1 N2 c1 τ.im r - rhoC N1 N2 c2 τ.im r : ℝ) : ℂ) *
    cexp (2 * π * I * τ * Qf N1 N2 r)
  have e : ∀ s : ℝ, hatF N1 N2 c1 c2 (b + s • w) τ r =
      R * cexp (2 * π * I * Bf N1 N2 r b + (2 * π * I * Bf N1 N2 r w) * s + 0 * s ^ 2) :=
    fun s ↦ by
      simp only [hatF, R]
      congr 2
      simp only [Bf, Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
      push_cast
      ring
  simp_rw [e]
  convert (hasDerivAt_cexp_quad _ _ _ s).const_mul R using 1
  ring

/-- **The derivative in `b`**: `d/ds ϑ̂_{a, b+sw}|_{s=0} = 2πi·L`. -/
theorem hasDerivAt_thetaHat_char {c1 c2 : ℝ × ℝ} (h1 : NegCone N1 N2 c1)
    (h2 : NegCone N1 N2 c2) (w a b : ℝ × ℝ) (τ : ℂ) (hτ : 0 < τ.im) :
    HasDerivAt (fun s : ℝ ↦ thetaHat N1 N2 c1 c2 a (b + s • w) τ)
      (2 * π * I * thetaL N1 N2 w c1 c2 a b τ) 0 := by
  obtain ⟨C, hC, δ, hδ, hB⟩ := exists_bounds hN1 hN2 h1 h2 w τ hτ
  have hd := hasDerivAt_tsum_of_isPreconnected
    (g := fun n s ↦ hatF N1 N2 c1 c2 (b + s • w) τ (lpt a n))
    (g' := fun n s ↦ 2 * π * I * Bf N1 N2 (lpt a n) w * hatF N1 N2 c1 c2 (b + s • w) τ (lpt a n))
    (u := fun n ↦ 2 * π * (C * gb 2 δ (lpt a n))) (t := Set.univ) (y₀ := 0)
    (((summable_gb hδ 2 a).mul_left C).mul_left (2 * π)) isOpen_univ isPreconnected_univ
    (fun n s _ ↦ hasDerivAt_hatF_char c1 c2 b τ (lpt a n) w s)
    (fun n s _ ↦ by
      have := (hB (b + s • w) (lpt a n)).2.1
      rw [linL] at this
      rw [mul_assoc, norm_mul]
      simp only [norm_mul, Complex.norm_ofNat, Complex.norm_real, Complex.norm_I,
        Real.norm_eq_abs, abs_of_pos pi_pos, mul_one] at this ⊢
      exact mul_le_mul_of_nonneg_left this (by positivity))
    (Set.mem_univ _)
    (by simp only [zero_smul, add_zero]
        exact (summable_norm_thetaHatTerm hN1 hN2 h1 h2 a b τ hτ).of_norm)
    (Set.mem_univ (0 : ℝ))
  simp only [zero_smul, add_zero] at hd
  have e : 2 * π * I * thetaL N1 N2 w c1 c2 a b τ = ∑' n,
      2 * π * I * Bf N1 N2 (lpt a n) w * hatF N1 N2 c1 c2 b τ (lpt a n) := by
    rw [thetaL, ← tsum_mul_left]; congr 1; funext n; simp only [linL]; ring
  rw [e]
  exact hd

/-- **The derivative in `a`**: `d/ds ϑ̂_{a+sw, b}|_{s=0} = 2πiτ·L + 2πiB(w, b)·ϑ̂_{a,b} + G`. -/
theorem hasDerivAt_thetaHat_shift {c1 c2 : ℝ × ℝ} (h1 : NegCone N1 N2 c1)
    (h2 : NegCone N1 N2 c2) (w a b : ℝ × ℝ) (τ : ℂ) (hτ : 0 < τ.im) :
    HasDerivAt (fun s : ℝ ↦ thetaHat N1 N2 c1 c2 (a + s • w) b τ)
      (2 * π * I * τ * thetaL N1 N2 w c1 c2 a b τ +
        2 * π * I * Bf N1 N2 w b * thetaHat N1 N2 c1 c2 a b τ + thetaG N1 N2 w c1 c2 a b τ) 0 := by
  obtain ⟨C, hC, δ, hδ, hB⟩ := exists_bounds hN1 hN2 h1 h2 w τ hτ
  set K := C * (1 + 2 * π * ‖τ‖ + 2 * π * |Bf N1 N2 w b|) *
    rexp (2 * (|w.1| + |w.2|) + π * δ * (w.1 ^ 2 + w.2 ^ 2))
  have hK : 0 ≤ K := by positivity
  have hfun : (fun s : ℝ ↦ thetaHat N1 N2 c1 c2 (a + s • w) b τ) =
      fun s ↦ ∑' n, hatF N1 N2 c1 c2 b τ (lpt a n + s • w) := by
    funext s; rw [thetaHat_eq_tsum_hatF]; simp only [lpt_add_smul]
  rw [hfun]
  have hd := hasDerivAt_tsum_of_isPreconnected
    (g := fun n s ↦ hatF N1 N2 c1 c2 b τ (lpt a n + s • w))
    (g' := fun n s ↦ gaussT N1 N2 w c1 c2 b τ (lpt a n + s • w) +
        (2 * π * I * τ * Bf N1 N2 (lpt a n + s • w) w + 2 * π * I * Bf N1 N2 w b) *
          hatF N1 N2 c1 c2 b τ (lpt a n + s • w))
    (u := fun n ↦ K * gb 2 (δ / 2) (lpt a n)) (t := Metric.ball 0 1) (y₀ := 0)
    ((summable_gb (half_pos hδ) 2 a).mul_left K) Metric.isOpen_ball
    (convex_ball (0 : ℝ) 1).isPreconnected
    (fun n s _ ↦ hasDerivAt_hatF_shift c1 c2 b τ (lpt a n) w s)
    (fun n s hs ↦ by
      have hs' : |s| ≤ 1 := by
        rw [Metric.mem_ball, Real.dist_eq, sub_zero] at hs; exact hs.le
      set r := lpt a n + s • w
      obtain ⟨hF, hL, hG⟩ := hB b r
      have hsh := gb_shift (by norm_num : (0 : ℝ) ≤ 2) hδ (lpt a n) w hs'
      have hg1 : gb 1 δ r ≤ gb 2 δ r := gb_mono (by norm_num) le_rfl r
      have hn : ‖gaussT N1 N2 w c1 c2 b τ r + (2 * π * I * τ * Bf N1 N2 r w +
          2 * π * I * Bf N1 N2 w b) * hatF N1 N2 c1 c2 b τ r‖ ≤
          C * (1 + 2 * π * ‖τ‖ + 2 * π * |Bf N1 N2 w b|) * gb 2 δ r := by
        have e : (2 * π * I * τ * Bf N1 N2 r w + 2 * π * I * Bf N1 N2 w b) *
            hatF N1 N2 c1 c2 b τ r = (2 * π * I * τ) * linL N1 N2 w c1 c2 b τ r +
              (2 * π * I * Bf N1 N2 w b) * hatF N1 N2 c1 c2 b τ r := by
          simp only [linL]; ring
        rw [e]
        refine (norm_add_le _ _).trans ?_
        refine (add_le_add le_rfl (norm_add_le _ _)).trans ?_
        simp only [norm_mul, Complex.norm_ofNat, Complex.norm_real, Complex.norm_I,
          Real.norm_eq_abs, abs_of_pos pi_pos, mul_one]
        have hG0 : 0 ≤ gb 2 δ r := (exp_pos _).le
        have := mul_le_mul_of_nonneg_left hL (by positivity : (0 : ℝ) ≤ 2 * π * ‖τ‖)
        have := mul_le_mul_of_nonneg_left hF
          (by positivity : (0 : ℝ) ≤ 2 * π * |Bf N1 N2 w b|)
        nlinarith
      refine hn.trans ?_
      simp only [K]
      calc C * (1 + 2 * π * ‖τ‖ + 2 * π * |Bf N1 N2 w b|) * gb 2 δ r ≤
          C * (1 + 2 * π * ‖τ‖ + 2 * π * |Bf N1 N2 w b|) *
            (rexp (2 * (|w.1| + |w.2|) + π * δ * (w.1 ^ 2 + w.2 ^ 2)) *
              gb 2 (δ / 2) (lpt a n)) := mul_le_mul_of_nonneg_left hsh (by positivity)
        _ = _ := by ring)
    (Metric.mem_ball_self one_pos)
    (by simp only [zero_smul, add_zero]
        exact (summable_norm_thetaHatTerm hN1 hN2 h1 h2 a b τ hτ).of_norm)
    (Metric.mem_ball_self one_pos)
  simp only [zero_smul, add_zero] at hd
  convert hd using 1
  have sG := (summable_norm_gaussT hN1 hN2 h1 h2 w a b τ hτ).of_norm
  have sL := ((summable_norm_linL hN1 hN2 h1 h2 w a b τ hτ).of_norm).mul_left (2 * π * I * τ)
  have sF := ((summable_norm_thetaHatTerm hN1 hN2 h1 h2 a b τ hτ).of_norm).mul_left
    (2 * π * I * Bf N1 N2 w b)
  have e : ∀ n : ℤ × ℤ, gaussT N1 N2 w c1 c2 b τ (lpt a n) +
      (2 * π * I * τ * Bf N1 N2 (lpt a n) w + 2 * π * I * Bf N1 N2 w b) *
        hatF N1 N2 c1 c2 b τ (lpt a n) =
      (2 * π * I * τ * linL N1 N2 w c1 c2 b τ (lpt a n) +
        2 * π * I * Bf N1 N2 w b * thetaHatTerm N1 N2 c1 c2 a b τ n) +
          gaussT N1 N2 w c1 c2 b τ (lpt a n) := fun n ↦ by
    simp only [linL, thetaHatTerm_eq_hatF]; ring
  simp_rw [e]
  rw [(sL.add sF).tsum_add sG, sL.tsum_add sF, tsum_mul_left, tsum_mul_left]
  rfl

/-! ### The decomposition into the holomorphic part and the corrections -/

/-- Bound for the weight-2 correction term. -/
lemma exists_corrLin_bound {c : ℝ × ℝ} (hc : Qf N1 N2 c < 0) (w : ℝ × ℝ) (τ : ℂ)
    (hτ : 0 < τ.im) :
    ∃ C ≥ 0, ∃ δ > 0, ∀ b r : ℝ × ℝ, ‖corrLinTerm N1 N2 w c b τ r‖ ≤ C * gb 1 δ r := by
  obtain ⟨K, hK, δ, hδ, hg⟩ := exists_gauss_bound hN1 hN2 hc w hτ
  set Wc := |N1| * |w.1| + |N2| * |w.2|
  refine ⟨Wc + K / (4 * π * τ.im), by positivity, δ, hδ, fun b r ↦ ?_⟩
  rw [corrLinTerm, norm_coef_qe]
  obtain ⟨e1, e2⟩ := hg r
  have hX : 0 ≤ rexp (-2 * π * τ.im * Qf N1 N2 r) := (exp_pos _).le
  have hE : rexp (-π * δ * (r.1 ^ 2 + r.2 ^ 2)) ≤ gb 0 δ r := exp_neg_le_gb le_rfl δ r
  have hB := abs_Bf_le_gb (N1 := N1) (N2 := N2) w r 0 δ
  rw [zero_add] at hB
  have h4 : 0 < 4 * π * τ.im := by positivity
  calc |Bf N1 N2 r w * (rhoC N1 N2 c τ.im r - Real.sign (Bf N1 N2 c r)) -
        gaussC N1 N2 w c τ.im r / (4 * π * τ.im)| * rexp (-2 * π * τ.im * Qf N1 N2 r) ≤
      |Bf N1 N2 r w| * (|rhoC N1 N2 c τ.im r - Real.sign (Bf N1 N2 c r)| *
        rexp (-2 * π * τ.im * Qf N1 N2 r)) +
      (|gaussC N1 N2 w c τ.im r| * rexp (-2 * π * τ.im * Qf N1 N2 r)) / (4 * π * τ.im) := by
        refine (mul_le_mul_of_nonneg_right (abs_sub _ _) hX).trans_eq ?_
        rw [abs_mul, abs_div, abs_of_pos h4]; ring
    _ ≤ |Bf N1 N2 r w| * gb 0 δ r + K * gb 0 δ r / (4 * π * τ.im) := by
        refine add_le_add (mul_le_mul_of_nonneg_left (e2.trans hE) (abs_nonneg _)) ?_
        exact div_le_div_of_nonneg_right (e1.trans (mul_le_mul_of_nonneg_left hE hK)) h4.le
    _ ≤ Wc * gb 1 δ r + K / (4 * π * τ.im) * gb 1 δ r := by
        refine add_le_add hB ?_
        rw [div_mul_eq_mul_div]
        exact div_le_div_of_nonneg_right
          (mul_le_mul_of_nonneg_left (gb_mono (by norm_num) le_rfl r) hK) h4.le
    _ = _ := by ring

/-- **Absolute convergence of the weight-2 correction series** for `Q(c) < 0`. -/
theorem summable_norm_corrLinTerm {c : ℝ × ℝ} (hc : Qf N1 N2 c < 0) (w a b : ℝ × ℝ) (τ : ℂ)
    (hτ : 0 < τ.im) : Summable fun n ↦ ‖corrLinTerm N1 N2 w c b τ (lpt a n)‖ := by
  obtain ⟨C, -, δ, hδ, hB⟩ := exists_corrLin_bound hN1 hN2 hc w τ hτ
  exact Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun n ↦ hB b _)
    ((summable_gb hδ 1 a).mul_left C)

/-- **Absolute convergence of the holomorphic weight-2 series.** -/
theorem summable_norm_holLinTerm {c1 c2 : ℝ × ℝ} (h1 : NegCone N1 N2 c1)
    (h2 : NegCone N1 N2 c2) (w a b : ℝ × ℝ) (τ : ℂ) (hτ : 0 < τ.im) :
    Summable fun n ↦ ‖holLinTerm N1 N2 w c1 c2 b τ (lpt a n)‖ := by
  refine Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun n ↦ ?_)
    (((summable_norm_linTerm hN1 hN2 h1 h2 w a b τ hτ).add
      (summable_norm_corrLinTerm hN1 hN2 h1.1 w a b τ hτ)).add
      (summable_norm_corrLinTerm hN1 hN2 h2.1 w a b τ hτ))
  have e : holLinTerm N1 N2 w c1 c2 b τ (lpt a n) = linTerm N1 N2 w c1 c2 b τ (lpt a n) -
      corrLinTerm N1 N2 w c1 b τ (lpt a n) + corrLinTerm N1 N2 w c2 b τ (lpt a n) := by
    rw [linTerm_eq_hol_add]; ring
  rw [e]
  exact (norm_add_le _ _).trans (add_le_add (norm_sub_le _ _) le_rfl)

/-- **`Θ̂_w = holomorphic part + corrections`**: `Θ̂_w = Σ (sgn B(c₁, r) − sgn B(c₂, r))B(r, w)
q^{Q(r)}e(B(r, b)) + Σ_{c₁} − Σ_{c₂}` with the correction series `thetaCorrLin`. -/
theorem thetaHatLin_eq_hol_add {c1 c2 : ℝ × ℝ} (h1 : NegCone N1 N2 c1)
    (h2 : NegCone N1 N2 c2) (w a b : ℝ × ℝ) (τ : ℂ) (hτ : 0 < τ.im) :
    thetaHatLin N1 N2 w c1 c2 a b τ = thetaHolLin N1 N2 w c1 c2 a b τ +
      thetaCorrLin N1 N2 w c1 a b τ - thetaCorrLin N1 N2 w c2 a b τ := by
  have s0 := (summable_norm_holLinTerm hN1 hN2 h1 h2 w a b τ hτ).of_norm
  have s1 := (summable_norm_corrLinTerm hN1 hN2 h1.1 w a b τ hτ).of_norm
  have s2 := (summable_norm_corrLinTerm hN1 hN2 h2.1 w a b τ hτ).of_norm
  rw [thetaHolLin, thetaCorrLin, thetaCorrLin, ← s0.tsum_add s1, ← (s0.add s1).tsum_sub s2,
    thetaHatLin]
  exact tsum_congr fun n ↦ linTerm_eq_hol_add w c1 c2 b τ (lpt a n)

end QSeries.IndefTwo
