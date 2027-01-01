module

public import MockTheta.LemmaP237e
import Mathlib.Tactic

/-!
# Zwegers' criterion `Φ̂ = Φ` for `A = diag(M + 1, −(M − 1))`, every `M ≥ 2`

The proof of `MockTheta.V209.Phihat_eq_Phi` (v209, `M = 4k + 3`) depends on `M` only through the
identities `a² = (M + 1)/2`, `b² = (M − 1)/2`, `a² − b² = 1`; here it is carried out for
`M = m + 2`, every `m ≥ 0`, so that it applies also to the family of v99 (`M = 2k + 2`,
`A = diag(2k + 3, −(2k + 1))`).

For `Q(r) = ((M + 1)r₁² − (M − 1)r₂²)/2`, `B(r, s) = (M + 1)r₁s₁ − (M − 1)r₂s₂`, the hyperbola
`c(x) = (sinh x/a, −cosh x/b)` (`a = √((M + 1)/2)`, `b = √((M − 1)/2)`, `Q(c(x)) = −1`) from
`c(−T)` to `c(T)`, `T = arsinh b`, and the reflection `σ = x* ∘ γ_M` that fixes `c(T)`:

* `n73f_Phihat_eq_Phi`: if `(x, b)` and `(x*, b*)` satisfy the hypotheses `n73f_Crit` (no zero of
  `Q` on `x + ℤ²`, the coset away from `0`, `σx ≡ x`, `σb = b + λ`, `B(x, λ) ∈ ℤ`), then
  `Φ̂_{x,b}` of (2.7) along `c` equals `Φ_{x,b} = √v·Σ w(r)e(Q(r)u + B(r, b))K₀(2π|Q(r)|v)`,
  with `w = ½(sgn D_r(T) − sgn D_r(−T))`;
* `n73f_wt_eq`: `w = ρ_A + ρ_A^⊥` for `r ≠ 0`, with `ρ_A`, `ρ_A^⊥` built from `c(±T)` and
  `c₁^⊥ = (1, −1)`, `c₂^⊥ = (1, 1)`;
* `n73f_crit_od`: the hypotheses for the classes `(j/(2(M + 1)), l/(2(M − 1)))`, `j`, `l` odd,
  given `σb = b + λ` with `B(x, λ) ∈ ℤ`.
-/

@[expose] public section

open Complex MeasureTheory Set
open scoped Real

noncomputable section

namespace MockTheta.N73

open MockTheta.ZwegersS MockTheta.V209

variable (m : ℕ)

/-! ### The form and the hyperbola -/

/-- `M + 1 = m + 3` and `M − 1 = m + 1`. -/
abbrev n73f_P : ℝ := ((m + 3 : ℕ) : ℝ)
abbrev n73f_P' : ℝ := ((m + 1 : ℕ) : ℝ)

/-- `Q(r) = ((M + 1)r₁² − (M − 1)r₂²)/2`, `B(r, s) = (M + 1)r₁s₁ − (M − 1)r₂s₂`. -/
abbrev n73f_QQ (r : ℝ × ℝ) : ℝ := Qf (n73f_P m) (n73f_P' m) r
abbrev n73f_BB (r s : ℝ × ℝ) : ℝ := Bf (n73f_P m) (n73f_P' m) r s

lemma n73f_P_eq : n73f_P m = m + 3 := by push_cast; ring
lemma n73f_P'_eq : n73f_P' m = m + 1 := by push_cast; ring

/-- `a = √((M + 1)/2)`, `b = √((M − 1)/2)`. -/
def n73f_a : ℝ := √(((m : ℝ) + 3) / 2)
def n73f_b : ℝ := √(((m : ℝ) + 1) / 2)

lemma n73f_a_sq : n73f_a m ^ 2 = ((m : ℝ) + 3) / 2 := Real.sq_sqrt (by positivity)
lemma n73f_b_sq : n73f_b m ^ 2 = ((m : ℝ) + 1) / 2 := Real.sq_sqrt (by positivity)
lemma n73f_a_pos : 0 < n73f_a m := Real.sqrt_pos.2 (by positivity)
lemma n73f_b_pos : 0 < n73f_b m := Real.sqrt_pos.2 (by positivity)

/-- The path `c(x) = (sinh x/a, −cosh x/b)`. -/
def n73f_hypc (x : ℝ) : ℝ × ℝ := (Real.sinh x / n73f_a m, -Real.cosh x / n73f_b m)

/-- `T = arsinh b`. -/
def n73f_T : ℝ := Real.arsinh (n73f_b m)

lemma n73f_sinh_T : Real.sinh (n73f_T m) = n73f_b m := Real.sinh_arsinh _
lemma n73f_cosh_T : Real.cosh (n73f_T m) = n73f_a m := by
  rw [n73f_T, Real.cosh_arsinh, n73f_b_sq, n73f_a]; congr 1; ring

lemma n73f_T_pos : 0 < n73f_T m := by
  rw [n73f_T, Real.arsinh_pos_iff]; exact n73f_b_pos m

lemma n73f_hypc_cont : Continuous (n73f_hypc m) := by unfold n73f_hypc; fun_prop

lemma n73f_hypc_onQ (x : ℝ) :
    n73f_P m * (n73f_hypc m x).1 ^ 2 - n73f_P' m * (n73f_hypc m x).2 ^ 2 = -2 := by
  have ha := n73f_a_pos m; have hb := n73f_b_pos m
  have h1 := n73f_a_sq m; have h2 := n73f_b_sq m
  simp only [n73f_hypc, n73f_P_eq, n73f_P'_eq, div_pow, neg_sq]
  rw [show (m : ℝ) + 3 = 2 * n73f_a m ^ 2 by linarith,
    show (m : ℝ) + 1 = 2 * n73f_b m ^ 2 by linarith]
  field_simp
  nlinarith [Real.cosh_sq x]

lemma n73f_hypc_symm (x : ℝ) : n73f_hypc m (-x) = star' (n73f_hypc m x) := by
  simp [n73f_hypc, star', Real.sinh_neg, Real.cosh_neg, neg_div]

/-- `B(r, c(x)) = A sinh x + C cosh x` with `A = 2a·r₁`, `C = 2b·r₂`. -/
def n73f_gA (r : ℝ × ℝ) : ℝ := 2 * n73f_a m * r.1
def n73f_gC (r : ℝ × ℝ) : ℝ := 2 * n73f_b m * r.2

/-- `g_r(x) = B(r, c(x))` and `h_r(x) = B(r, c′(x))`. -/
def n73f_gg (r : ℝ × ℝ) (x : ℝ) : ℝ := n73f_gA m r * Real.sinh x + n73f_gC m r * Real.cosh x
def n73f_hh (r : ℝ × ℝ) (x : ℝ) : ℝ := n73f_gA m r * Real.cosh x + n73f_gC m r * Real.sinh x

variable {m}

lemma n73f_BB_hypc (r : ℝ × ℝ) (x : ℝ) : n73f_BB m r (n73f_hypc m x) = n73f_gg m r x := by
  simp only [Bf, n73f_hypc, n73f_gg, n73f_gA, n73f_gC, n73f_P_eq, n73f_P'_eq]
  have h1 := n73f_a_sq m; have h2 := n73f_b_sq m
  have h3 := n73f_a_pos m; have h4 := n73f_b_pos m
  generalize n73f_a m = a at *
  generalize n73f_b m = b at *
  field_simp
  linear_combination (-(2 * r.1 * Real.sinh x * b)) * h1 + (-(2 * r.2 * Real.cosh x * a)) * h2

lemma n73f_QQ_g (r : ℝ × ℝ) : n73f_QQ m r = (n73f_gA m r ^ 2 - n73f_gC m r ^ 2) / 4 := by
  simp only [Qf, n73f_gA, n73f_gC, n73f_P_eq, n73f_P'_eq, mul_pow, n73f_a_sq, n73f_b_sq]; ring

variable (m)

/-- The integrand `e^{−πv·B(r, c(x))²}`. -/
def n73f_fr (v : ℝ) (r : ℝ × ℝ) (x : ℝ) : ℝ := Real.exp (-(π * v * n73f_gg m r x ^ 2))

variable {m}

lemma n73f_continuous_fr (v : ℝ) (r : ℝ × ℝ) : Continuous (n73f_fr m v r) := by
  unfold n73f_fr n73f_gg; fun_prop

/-- `e^{−πv·B(r, c(x))²}` is integrable on `ℝ` when `Q(r) ≠ 0`. -/
lemma n73f_integrable_fr {v : ℝ} (hv : 0 < v) (r : ℝ × ℝ)
    (hQ : n73f_gA m r ^ 2 ≠ n73f_gC m r ^ 2) : Integrable (n73f_fr m v r) := by
  obtain ⟨x₀, hx⟩ := lin_sq (n73f_gA m r) (n73f_gC m r) hQ
  set K := if n73f_gA m r ^ 2 < n73f_gC m r ^ 2 then n73f_gC m r ^ 2 - n73f_gA m r ^ 2
    else n73f_gA m r ^ 2 - n73f_gC m r ^ 2
  have hK : 0 < K := by
    simp only [K]; split_ifs with h
    · linarith
    · rcases lt_or_gt_of_ne hQ with h' | h'
      · exact absurd h' h
      · linarith
  have hb : ∀ x, n73f_fr m v r x ≤ Real.exp (-(π * v * K) * (x + x₀) ^ 2) := fun x ↦ by
    rw [n73f_fr, n73f_gg, hx]
    apply Real.exp_le_exp.2
    have hs := sq_le_sinh_sq (x + x₀)
    have hc : Real.sinh (x + x₀) ^ 2 ≤ Real.cosh (x + x₀) ^ 2 := by
      rw [Real.cosh_sq]; linarith
    have hpv : 0 < π * v := by positivity
    simp only [K]
    split_ifs with h
    · nlinarith [mul_le_mul_of_nonneg_left (hs.trans hc) (le_of_lt (mul_pos hpv
        (show 0 < n73f_gC m r ^ 2 - n73f_gA m r ^ 2 by linarith)))]
    · have : 0 < n73f_gA m r ^ 2 - n73f_gC m r ^ 2 := by
        rcases lt_or_gt_of_ne hQ with h' | h'
        · exact absurd h' h
        · linarith
      nlinarith [mul_le_mul_of_nonneg_left hs (le_of_lt (mul_pos hpv this))]
  refine ((integrable_exp_neg_mul_sq (by positivity : 0 < π * v * K)).comp_add_right x₀).mono'
    (n73f_continuous_fr v r).aestronglyMeasurable (Filter.Eventually.of_forall fun x ↦ ?_)
  rw [Real.norm_eq_abs, n73f_fr, abs_of_pos (Real.exp_pos _)]
  simpa [n73f_fr, neg_mul] using hb x

/-! ### The tails at the end points -/

variable (m)

/-- `∫_{−∞}^t`, `∫_t^∞` and `∫_ℝ` of `e^{−πv·B(r, c(x))²}`. -/
def n73f_Lt (v : ℝ) (r : ℝ × ℝ) (t : ℝ) : ℝ := ∫ x in Iic t, n73f_fr m v r x
def n73f_Rt (v : ℝ) (r : ℝ × ℝ) (t : ℝ) : ℝ := ∫ x in Ioi t, n73f_fr m v r x
def n73f_It (v : ℝ) (r : ℝ × ℝ) : ℝ := ∫ x, n73f_fr m v r x

/-- `D_r(t) = B(r, c(t))·B(r, c′(t))`. -/
def n73f_Dt (r : ℝ × ℝ) (t : ℝ) : ℝ := n73f_gg m r t * n73f_hh m r t

/-- The tail at the end point `c(t)`: `ψ = ½(∫_t^∞ − ∫_{−∞}^t) + ½·sgn(D_r(t))·∫_ℝ`. -/
def n73f_psi (v : ℝ) (r : ℝ × ℝ) (t : ℝ) : ℝ :=
  (n73f_Rt m v r t - n73f_Lt m v r t) / 2 + sgn (n73f_Dt m r t) * n73f_It m v r / 2

/-- The weight `w = ½(sgn D_r(T) − sgn D_r(−T))`. -/
def n73f_wt (r : ℝ × ℝ) : ℝ := (sgn (n73f_Dt m r (n73f_T m)) - sgn (n73f_Dt m r (-n73f_T m))) / 2

variable {m}

/-- `∫_{−T}^T = w·∫_ℝ + ψ(−T) − ψ(T)`. -/
lemma n73f_split_tails {v : ℝ} (r : ℝ × ℝ) (hi : Integrable (n73f_fr m v r)) :
    ∫ x in -n73f_T m..n73f_T m, n73f_fr m v r x =
      n73f_wt m r * n73f_It m v r + n73f_psi m v r (-n73f_T m) - n73f_psi m v r (n73f_T m) := by
  rw [← intervalIntegral.integral_Iic_sub_Iic hi.integrableOn hi.integrableOn]
  have e1 := intervalIntegral.integral_Iic_add_Ioi (b := n73f_T m) hi.integrableOn hi.integrableOn
  have e2 := intervalIntegral.integral_Iic_add_Ioi (b := -n73f_T m) hi.integrableOn
    hi.integrableOn
  simp only [n73f_psi, n73f_wt, n73f_Lt, n73f_Rt, n73f_It] at *
  linear_combination (1 / 2 : ℝ) * e1 - (1 / 2 : ℝ) * e2

variable (m)

/-- The reflection `σ = x* ∘ γ_M = [−M, −(M − 1); M + 1, M]`: it fixes `c(T)` and
`σ·c(x) = c(2T − x)`. -/
def n73f_sig (r : ℝ × ℝ) : ℝ × ℝ :=
  (-((m : ℝ) + 2) * r.1 - ((m : ℝ) + 1) * r.2, ((m : ℝ) + 3) * r.1 + ((m : ℝ) + 2) * r.2)

variable {m}

lemma n73f_sinh_two_T : Real.sinh (2 * n73f_T m) = 2 * n73f_b m * n73f_a m := by
  rw [Real.sinh_two_mul, n73f_sinh_T, n73f_cosh_T]
lemma n73f_cosh_two_T : Real.cosh (2 * n73f_T m) = n73f_a m ^ 2 + n73f_b m ^ 2 := by
  rw [Real.cosh_two_mul, n73f_sinh_T, n73f_cosh_T]

lemma n73f_gg_sig (r : ℝ × ℝ) (x : ℝ) :
    n73f_gg m (n73f_sig m r) x = n73f_gg m r (2 * n73f_T m - x) := by
  simp only [n73f_gg, n73f_gA, n73f_gC, n73f_sig, Real.sinh_sub, Real.cosh_sub, n73f_sinh_two_T,
    n73f_cosh_two_T]
  have h1 := n73f_a_sq m; have h2 := n73f_b_sq m
  generalize n73f_a m = a at *
  generalize n73f_b m = b at *
  set S := Real.sinh x; set C := Real.cosh x
  linear_combination (2 * a * S * r.1 - 4 * b * C * r.1 - 2 * b * C * r.2) * h1 +
    (2 * a * S * r.1 + 4 * a * S * r.2 - 2 * b * C * r.2) * h2

lemma n73f_hh_sig (r : ℝ × ℝ) (x : ℝ) :
    n73f_hh m (n73f_sig m r) x = -n73f_hh m r (2 * n73f_T m - x) := by
  simp only [n73f_hh, n73f_gA, n73f_gC, n73f_sig, Real.sinh_sub, Real.cosh_sub, n73f_sinh_two_T,
    n73f_cosh_two_T]
  have h1 := n73f_a_sq m; have h2 := n73f_b_sq m
  generalize n73f_a m = a at *
  generalize n73f_b m = b at *
  set S := Real.sinh x; set C := Real.cosh x
  linear_combination (2 * a * C * r.1 - 4 * b * S * r.1 - 2 * b * S * r.2) * h1 +
    (2 * a * C * r.1 + 4 * a * C * r.2 - 2 * b * S * r.2) * h2

lemma n73f_gg_star (r : ℝ × ℝ) (x : ℝ) : n73f_gg m (star' r) x = n73f_gg m r (-x) := by
  simp only [n73f_gg, n73f_gA, n73f_gC, star', Real.sinh_neg, Real.cosh_neg]; ring

lemma n73f_hh_star (r : ℝ × ℝ) (x : ℝ) : n73f_hh m (star' r) x = -n73f_hh m r (-x) := by
  simp only [n73f_hh, n73f_gA, n73f_gC, star', Real.sinh_neg, Real.cosh_neg]; ring

/-- `ψ_{σr}(T) = −ψ_r(T)`. -/
lemma n73f_psi_sig (v : ℝ) (r : ℝ × ℝ) :
    n73f_psi m v (n73f_sig m r) (n73f_T m) = -n73f_psi m v r (n73f_T m) := by
  have hf : n73f_fr m v (n73f_sig m r) = fun x ↦ n73f_fr m v r (2 * n73f_T m - x) := by
    ext x; simp only [n73f_fr, n73f_gg_sig]
  have hL : n73f_Lt m v (n73f_sig m r) (n73f_T m) = n73f_Rt m v r (n73f_T m) := by
    rw [n73f_Lt, hf]; exact refl_Iic (n73f_fr m v r) (n73f_T m)
  have hR : n73f_Rt m v (n73f_sig m r) (n73f_T m) = n73f_Lt m v r (n73f_T m) := by
    rw [n73f_Rt, hf]; exact refl_Ioi (n73f_fr m v r) (n73f_T m)
  have hI : n73f_It m v (n73f_sig m r) = n73f_It m v r := by
    rw [n73f_It, hf]; exact refl_full (n73f_fr m v r) (n73f_T m)
  have hD : n73f_Dt m (n73f_sig m r) (n73f_T m) = -n73f_Dt m r (n73f_T m) := by
    simp only [n73f_Dt, n73f_gg_sig, n73f_hh_sig, show 2 * n73f_T m - n73f_T m = n73f_T m by ring]
    ring
  simp only [n73f_psi, hL, hR, hI, hD, sgn_neg]; ring

/-- `ψ_r(−T) = −ψ_{r*}(T)`. -/
lemma n73f_psi_neg_T (v : ℝ) (r : ℝ × ℝ) :
    n73f_psi m v r (-n73f_T m) = -n73f_psi m v (star' r) (n73f_T m) := by
  have hf : n73f_fr m v r = fun x ↦ n73f_fr m v (star' r) (-x) := by
    ext x; simp only [n73f_fr, n73f_gg_star, neg_neg]
  have hL : n73f_Lt m v r (-n73f_T m) = n73f_Rt m v (star' r) (n73f_T m) := by
    rw [n73f_Lt, hf, integral_comp_neg_Iic, neg_neg]; rfl
  have hR : n73f_Rt m v r (-n73f_T m) = n73f_Lt m v (star' r) (n73f_T m) := by
    rw [n73f_Rt, hf, integral_comp_neg_Ioi, neg_neg]; rfl
  have hI : n73f_It m v r = n73f_It m v (star' r) := by
    rw [n73f_It, hf, integral_neg_eq_self (fun x ↦ n73f_fr m v (star' r) x)]; rfl
  have hD : n73f_Dt m r (-n73f_T m) = -n73f_Dt m (star' r) (n73f_T m) := by
    simp only [n73f_Dt, n73f_gg_star, n73f_hh_star]; ring
  simp only [n73f_psi, hL, hR, hI, hD, sgn_neg]; ring

/-! ### The bound on the tails -/

lemma n73f_gg_shift (r : ℝ × ℝ) (y : ℝ) :
    n73f_gg m r (n73f_T m + y) =
      n73f_gg m r (n73f_T m) * Real.cosh y + n73f_hh m r (n73f_T m) * Real.sinh y := by
  simp only [n73f_gg, n73f_hh, Real.sinh_add, Real.cosh_add]; ring

lemma n73f_gg_sq_ge (r : ℝ × ℝ) (y : ℝ) (hD : 0 ≤ n73f_Dt m r (n73f_T m) * y) :
    n73f_gg m r (n73f_T m) ^ 2 + (n73f_gg m r (n73f_T m) ^ 2 + n73f_hh m r (n73f_T m) ^ 2) * y ^ 2
      ≤ n73f_gg m r (n73f_T m + y) ^ 2 := by
  rw [n73f_gg_shift]
  set u := n73f_gg m r (n73f_T m); set h := n73f_hh m r (n73f_T m)
  have hc := Real.cosh_sq y
  have hs := sq_le_sinh_sq y
  have hcp := Real.cosh_pos y
  have hcross : 0 ≤ u * h * Real.cosh y * Real.sinh y := by
    rcases lt_trichotomy y 0 with hy | hy | hy
    · have : u * h ≤ 0 := by
        by_contra hc'; push Not at hc'
        have := mul_neg_of_pos_of_neg hc' hy; simp only [n73f_Dt] at hD; linarith
      have := Real.sinh_neg_iff.2 hy
      have : 0 ≤ (u * h) * Real.sinh y := mul_nonneg_of_nonpos_of_nonpos ‹_› this.le
      nlinarith
    · simp [hy]
    · have : 0 ≤ u * h := by
        by_contra hc'; push Not at hc'
        have := mul_neg_of_neg_of_pos hc' hy; simp only [n73f_Dt] at hD; linarith
      have := Real.sinh_pos_iff.2 hy
      have : 0 ≤ (u * h) * Real.sinh y := mul_nonneg ‹_› this.le
      nlinarith
  nlinarith [mul_le_mul_of_nonneg_left hs (add_nonneg (sq_nonneg u) (sq_nonneg h))]

variable (m)

/-- The Gaussian majorant of the tails. -/
def n73f_Gb (v : ℝ) (r : ℝ × ℝ) (x : ℝ) : ℝ :=
  Real.exp (-(π * v * n73f_gg m r (n73f_T m) ^ 2)) *
    Real.exp (-(π * v * (n73f_gg m r (n73f_T m) ^ 2 + n73f_hh m r (n73f_T m) ^ 2)) *
      (x - n73f_T m) ^ 2)

variable {m}

lemma n73f_fr_le_Gb {v : ℝ} (hv : 0 < v) (r : ℝ × ℝ) (x : ℝ)
    (hD : 0 ≤ n73f_Dt m r (n73f_T m) * (x - n73f_T m)) : n73f_fr m v r x ≤ n73f_Gb m v r x := by
  have := n73f_gg_sq_ge r (x - n73f_T m) hD
  rw [show n73f_T m + (x - n73f_T m) = x by ring] at this
  rw [n73f_fr, n73f_Gb, ← Real.exp_add]
  apply Real.exp_le_exp.2
  have hpv : 0 < π * v := by positivity
  nlinarith [mul_le_mul_of_nonneg_left this hpv.le]

lemma n73f_integrable_Gb {v : ℝ} (r : ℝ × ℝ)
    (hs : 0 < π * v * (n73f_gg m r (n73f_T m) ^ 2 + n73f_hh m r (n73f_T m) ^ 2)) :
    Integrable (n73f_Gb m v r) :=
  ((integrable_exp_neg_mul_sq hs).comp_sub_right (n73f_T m)).const_mul _

lemma n73f_integral_Gb {v : ℝ} (r : ℝ × ℝ) :
    ∫ x, n73f_Gb m v r x = Real.exp (-(π * v * n73f_gg m r (n73f_T m) ^ 2)) *
      √(π / (π * v * (n73f_gg m r (n73f_T m) ^ 2 + n73f_hh m r (n73f_T m) ^ 2))) := by
  simp only [n73f_Gb]
  rw [integral_const_mul, integral_sub_right_eq_self (μ := (volume : Measure ℝ))
    (fun x ↦ Real.exp (-(π * v * (n73f_gg m r (n73f_T m) ^ 2 + n73f_hh m r (n73f_T m) ^ 2)) *
      x ^ 2)), integral_gaussian]

lemma n73f_Gb_nonneg (v : ℝ) (r : ℝ × ℝ) (x : ℝ) : 0 ≤ n73f_Gb m v r x := by
  unfold n73f_Gb; positivity

/-- `|ψ_r(T)| ≤ e^{−πv·B(r,c(T))²}·(v·s)^{−1/2}`, `s = B(r, c(T))² + B(r, c′(T))²`. -/
lemma n73f_psi_bound {v : ℝ} (hv : 0 < v) (r : ℝ × ℝ) (hQ : n73f_gA m r ^ 2 ≠ n73f_gC m r ^ 2)
    (hs : 0 < n73f_gg m r (n73f_T m) ^ 2 + n73f_hh m r (n73f_T m) ^ 2) :
    |n73f_psi m v r (n73f_T m)| ≤ Real.exp (-(π * v * n73f_gg m r (n73f_T m) ^ 2)) *
      √(π / (π * v * (n73f_gg m r (n73f_T m) ^ 2 + n73f_hh m r (n73f_T m) ^ 2))) := by
  have hi := n73f_integrable_fr hv r hQ
  have hG := n73f_integrable_Gb (m := m) (v := v) r (by positivity)
  have hI : n73f_It m v r = n73f_Lt m v r (n73f_T m) + n73f_Rt m v r (n73f_T m) :=
    (intervalIntegral.integral_Iic_add_Ioi hi.integrableOn hi.integrableOn).symm
  have hL0 : 0 ≤ n73f_Lt m v r (n73f_T m) :=
    setIntegral_nonneg measurableSet_Iic fun x _ ↦ (Real.exp_pos _).le
  have hR0 : 0 ≤ n73f_Rt m v r (n73f_T m) :=
    setIntegral_nonneg measurableSet_Ioi fun x _ ↦ (Real.exp_pos _).le
  have hRb : 0 ≤ n73f_Dt m r (n73f_T m) → n73f_Rt m v r (n73f_T m) ≤ ∫ x, n73f_Gb m v r x :=
    fun hD ↦ by
    refine (setIntegral_mono_on hi.integrableOn hG.integrableOn measurableSet_Ioi
      fun x hx ↦ n73f_fr_le_Gb hv r x
        (mul_nonneg hD (by simp only [mem_Ioi] at hx; linarith))).trans
      (setIntegral_le_integral hG (Filter.Eventually.of_forall (n73f_Gb_nonneg v r)))
  have hLb : n73f_Dt m r (n73f_T m) ≤ 0 → n73f_Lt m v r (n73f_T m) ≤ ∫ x, n73f_Gb m v r x :=
    fun hD ↦ by
    refine (setIntegral_mono_on hi.integrableOn hG.integrableOn measurableSet_Iic
      fun x hx ↦ n73f_fr_le_Gb hv r x
        (mul_nonneg_of_nonpos_of_nonpos hD (by simp only [mem_Iic] at hx; linarith))).trans
      (setIntegral_le_integral hG (Filter.Eventually.of_forall (n73f_Gb_nonneg v r)))
  rw [← n73f_integral_Gb]
  unfold n73f_psi sgn
  split_ifs with h1 h2
  · rw [hI, show (n73f_Rt m v r (n73f_T m) - n73f_Lt m v r (n73f_T m)) / 2 +
      1 * (n73f_Lt m v r (n73f_T m) + n73f_Rt m v r (n73f_T m)) / 2 =
        n73f_Rt m v r (n73f_T m) by ring, abs_of_nonneg hR0]
    exact hRb h1.le
  · rw [hI, show (n73f_Rt m v r (n73f_T m) - n73f_Lt m v r (n73f_T m)) / 2 +
      -1 * (n73f_Lt m v r (n73f_T m) + n73f_Rt m v r (n73f_T m)) / 2 =
        -n73f_Lt m v r (n73f_T m) by ring, abs_neg, abs_of_nonneg hL0]
    exact hLb h2.le
  · have h0 : n73f_Dt m r (n73f_T m) = 0 := by push Not at h1 h2; linarith
    have := hRb h0.ge; have := hLb h0.le
    rw [abs_le]; constructor <;> nlinarith

lemma n73f_gg_T (r : ℝ × ℝ) :
    n73f_gg m r (n73f_T m) = 2 * n73f_a m * n73f_b m * (r.1 + r.2) := by
  simp only [n73f_gg, n73f_gA, n73f_gC, n73f_sinh_T, n73f_cosh_T]; ring

lemma n73f_hh_T (r : ℝ × ℝ) :
    n73f_hh m r (n73f_T m) = ((m : ℝ) + 3) * r.1 + ((m : ℝ) + 1) * r.2 := by
  simp only [n73f_hh, n73f_gA, n73f_gC, n73f_sinh_T, n73f_cosh_T]
  have h1 := n73f_a_sq m; have h2 := n73f_b_sq m
  linear_combination (2 * r.1) * h1 + (2 * r.2) * h2

/-- `s ≥ κ·|r|²` with `κ = (M² − 1)/(2M²)`, `M = m + 2`. -/
lemma n73f_s_lower (r : ℝ × ℝ) :
    (((m : ℝ) + 3) * ((m : ℝ) + 1)) / (2 * ((m : ℝ) + 2) ^ 2) * (r.1 ^ 2 + r.2 ^ 2) ≤
      n73f_gg m r (n73f_T m) ^ 2 + n73f_hh m r (n73f_T m) ^ 2 := by
  rw [n73f_gg_T, n73f_hh_T]
  have h1 := n73f_a_sq m; have h2 := n73f_b_sq m
  have hM : 0 < 2 * ((m : ℝ) + 2) ^ 2 := by positivity
  rw [div_mul_eq_mul_div, div_le_iff₀ hM]
  set p : ℝ := ((m : ℝ) + 3) / 2; set p' : ℝ := ((m : ℝ) + 1) / 2
  have hp : 0 < p := by positivity
  have hp' : 0 < p' := by positivity
  set e1 := r.1 + r.2; set e2 := p * r.1 + p' * r.2
  have hr1 : r.1 = e2 - p' * e1 := by simp only [e1, e2, p, p']; ring
  have hr2 : r.2 = p * e1 - e2 := by simp only [e1, e2, p, p']; ring
  have hg : (2 * n73f_a m * n73f_b m * e1) ^ 2 = 4 * (p * p') * e1 ^ 2 := by
    rw [mul_pow, mul_pow, mul_pow, h1, h2]; ring
  have hh' : (((m : ℝ) + 3) * r.1 + ((m : ℝ) + 1) * r.2) ^ 2 = 4 * e2 ^ 2 := by
    simp only [e2, p, p']; ring
  rw [hg, hh', hr1, hr2]
  have hm3 : (m : ℝ) + 3 = 2 * p := by simp only [p]; ring
  have hm1 : (m : ℝ) + 1 = 2 * p' := by simp only [p']; ring
  have hm2 : (m : ℝ) + 2 = p + p' := by simp only [p, p']; ring
  rw [hm3, hm1, hm2]
  have hP := mul_pos hp hp'
  nlinarith [mul_nonneg hP.le (sq_nonneg (e2 + (p + p') * e1)),
    mul_nonneg (sq_nonneg (p - p')) (sq_nonneg e2), mul_nonneg hP.le (sq_nonneg e2),
    sq_nonneg (p * p' * e1)]

/-! ### The series of the tails -/

variable (m)

/-- The phase `q^{Q(r)}·e(B(r, b))`. -/
def n73f_ph (b : ℝ × ℝ) (τ : ℂ) (r : ℝ × ℝ) : ℂ :=
  cexp (2 * π * I * τ * n73f_QQ m r) * cexp (2 * π * I * n73f_BB m r b)

variable {m}

lemma n73f_norm_ph (b : ℝ × ℝ) (τ : ℂ) (r : ℝ × ℝ) :
    ‖n73f_ph m b τ r‖ = Real.exp (-(2 * π * τ.im * n73f_QQ m r)) := by
  rw [n73f_ph, norm_mul, Complex.norm_exp, Complex.norm_exp]
  simp only [mul_re, mul_im, ofReal_re, ofReal_im, I_re, I_im, re_ofNat, im_ofNat]
  rw [← Real.exp_add]; congr 1; ring

lemma n73f_hh_sq_sub (r : ℝ × ℝ) (t : ℝ) :
    n73f_hh m r t ^ 2 - n73f_gg m r t ^ 2 = 4 * n73f_QQ m r := by
  rw [n73f_QQ_g]; simp only [n73f_hh, n73f_gg]; nlinarith [Real.cosh_sq t]

/-- The series of the tails at `c(T)` converges absolutely on a coset without zeros of `Q` that
stays away from `0`. -/
lemma n73f_summable_tail {τ : ℂ} (hτ : 0 < τ.im) (x b : ℝ × ℝ)
    (hQ : ∀ n : ℤ × ℤ, n73f_gA m (pt x n) ^ 2 ≠ n73f_gC m (pt x n) ^ 2) {ε : ℝ} (hε : 0 < ε)
    (hεn : ∀ n : ℤ × ℤ, ε ≤ (pt x n).1 ^ 2 + (pt x n).2 ^ 2) :
    Summable fun n : ℤ × ℤ ↦
      n73f_ph m b τ (pt x n) * (n73f_psi m τ.im (pt x n) (n73f_T m) : ℂ) := by
  set v := τ.im
  set κ : ℝ := (((m : ℝ) + 3) * ((m : ℝ) + 1)) / (2 * ((m : ℝ) + 2) ^ 2)
  have hκ : 0 < κ := by positivity
  set C := √(π / (π * v * (κ * ε)))
  refine Summable.of_norm_bounded ((summable_gauss2 (δ := v * κ / 2) (by positivity)
    one_ne_zero one_ne_zero x.1 x.2).mul_right C) fun n ↦ ?_
  set r := pt x n
  have hs := n73f_s_lower (m := m) r
  have hs' : κ * ε ≤ n73f_gg m r (n73f_T m) ^ 2 + n73f_hh m r (n73f_T m) ^ 2 :=
    (mul_le_mul_of_nonneg_left (hεn n) hκ.le).trans hs
  have hs0 : 0 < n73f_gg m r (n73f_T m) ^ 2 + n73f_hh m r (n73f_T m) ^ 2 :=
    lt_of_lt_of_le (by positivity) hs'
  rw [norm_mul, n73f_norm_ph, norm_real, Real.norm_eq_abs]
  refine (mul_le_mul_of_nonneg_left (n73f_psi_bound hτ r (hQ n) hs0)
    (Real.exp_pos _).le).trans ?_
  rw [← mul_assoc, ← Real.exp_add]
  have h4 := n73f_hh_sq_sub (m := m) r (n73f_T m)
  refine mul_le_mul (Real.exp_le_exp.2 ?_) (Real.sqrt_le_sqrt ?_) (Real.sqrt_nonneg _)
    (Real.exp_pos _).le
  · have : (1 * (n.1 : ℝ) + x.1) ^ 2 + (1 * (n.2 : ℝ) + x.2) ^ 2 = r.1 ^ 2 + r.2 ^ 2 := by
      simp only [r, pt, Prod.fst_add, Prod.snd_add]; ring
    rw [this]
    have hpv : 0 < π * v := by positivity
    nlinarith [mul_le_mul_of_nonneg_left hs hpv.le]
  · exact div_le_div_of_nonneg_left (by positivity) (by positivity)
      (mul_le_mul_of_nonneg_left hs' (by positivity))

/-! ### The reflection on a coset -/

lemma n73f_QQ_sig (r : ℝ × ℝ) : n73f_QQ m (n73f_sig m r) = n73f_QQ m r := by
  simp only [Qf, n73f_sig, n73f_P_eq, n73f_P'_eq]; ring

lemma n73f_BB_sig (r s : ℝ × ℝ) : n73f_BB m (n73f_sig m r) s = n73f_BB m r (n73f_sig m s) := by
  simp only [Bf, n73f_sig, n73f_P_eq, n73f_P'_eq]; ring

lemma n73f_sig_add (r s : ℝ × ℝ) : n73f_sig m (r + s) = n73f_sig m r + n73f_sig m s := by
  simp only [n73f_sig, Prod.fst_add, Prod.snd_add, Prod.mk_add_mk]; ext <;> simp <;> ring

lemma n73f_sig_sig (r : ℝ × ℝ) : n73f_sig m (n73f_sig m r) = r := by
  simp only [n73f_sig]; ext <;> simp <;> ring

variable (m)

/-- `σ` on `ℤ²`. -/
def n73f_sigZ (n : ℤ × ℤ) : ℤ × ℤ :=
  (-((m : ℤ) + 2) * n.1 - ((m : ℤ) + 1) * n.2, ((m : ℤ) + 3) * n.1 + ((m : ℤ) + 2) * n.2)

variable {m}

lemma n73f_sig_cast (n : ℤ × ℤ) :
    n73f_sig m ((n.1 : ℝ), (n.2 : ℝ)) = (((n73f_sigZ m n).1 : ℝ), ((n73f_sigZ m n).2 : ℝ)) := by
  simp only [n73f_sig, n73f_sigZ]; push_cast; rfl

lemma n73f_BB_int (n l : ℤ × ℤ) :
    ∃ z : ℤ, n73f_BB m ((n.1 : ℝ), (n.2 : ℝ)) ((l.1 : ℝ), (l.2 : ℝ)) = z :=
  ⟨((m : ℤ) + 3) * n.1 * l.1 - ((m : ℤ) + 1) * n.2 * l.2, by
    simp only [Bf, n73f_P_eq, n73f_P'_eq]; push_cast; ring⟩

lemma n73f_BB_add_left (r s t : ℝ × ℝ) : n73f_BB m (r + s) t = n73f_BB m r t + n73f_BB m s t := by
  simp only [Bf, Prod.fst_add, Prod.snd_add]; ring

/-- The criterion at `c(T)`: if `σx ≡ x`, `σb = b + λ` with `λ ∈ ℤ²` and `B(x, λ) ∈ ℤ`, the series
of the tails at `c(T)` vanishes (it equals its own negative). -/
lemma n73f_tsum_tail_eq_zero (v : ℝ) (τ : ℂ) (x b : ℝ × ℝ) (k : ℤ × ℤ)
    (hx : n73f_sig m x = x + ((k.1 : ℝ), (k.2 : ℝ))) (l : ℤ × ℤ)
    (hb : n73f_sig m b = b + ((l.1 : ℝ), (l.2 : ℝ)))
    (hxl : ∃ z : ℤ, n73f_BB m x ((l.1 : ℝ), (l.2 : ℝ)) = z) :
    ∑' n : ℤ × ℤ, n73f_ph m b τ (pt x n) * (n73f_psi m v (pt x n) (n73f_T m) : ℂ) = 0 := by
  set F := fun n : ℤ × ℤ ↦ n73f_ph m b τ (pt x n) * (n73f_psi m v (pt x n) (n73f_T m) : ℂ)
  have hσ : ∀ n : ℤ × ℤ, n73f_sig m (pt x n) = pt x (n73f_sigZ m n + k) := fun n ↦ by
    rw [pt, n73f_sig_add, hx, n73f_sig_cast]; ext <;> simp <;> ring
  have hkk : n73f_sigZ m k + k = 0 := by
    have h := n73f_sig_sig (m := m) x
    rw [hx, n73f_sig_add, hx, n73f_sig_cast] at h
    have h1 := congrArg Prod.fst h; have h2 := congrArg Prod.snd h
    simp only [Prod.fst_add, Prod.snd_add] at h1 h2
    ext
    · have : (((n73f_sigZ m k).1 + k.1 : ℤ) : ℝ) = 0 := by push_cast; linarith
      exact_mod_cast this
    · have : (((n73f_sigZ m k).2 + k.2 : ℤ) : ℝ) = 0 := by push_cast; linarith
      exact_mod_cast this
  have hZZ : ∀ n, n73f_sigZ m (n73f_sigZ m n) = n := fun n ↦ by
    simp only [n73f_sigZ]; ext <;> ring
  have hZadd : ∀ n n', n73f_sigZ m (n + n') = n73f_sigZ m n + n73f_sigZ m n' := fun n n' ↦ by
    simp only [n73f_sigZ, Prod.fst_add, Prod.snd_add, Prod.mk_add_mk]; ext <;> ring
  have hinv : Function.Involutive fun n ↦ n73f_sigZ m n + k := fun n ↦ by
    simp only [hZadd, hZZ]
    rw [add_assoc, hkk, add_zero]
  have hF : ∀ n, F (n73f_sigZ m n + k) = -F n := fun n ↦ by
    simp only [F, ← hσ, n73f_psi_sig]
    have hph : n73f_ph m b τ (n73f_sig m (pt x n)) = n73f_ph m b τ (pt x n) := by
      simp only [n73f_ph, n73f_QQ_sig, n73f_BB_sig, hb]
      rw [show n73f_BB m (pt x n) (b + ((l.1 : ℝ), (l.2 : ℝ))) =
          n73f_BB m (pt x n) b + n73f_BB m (pt x n) ((l.1 : ℝ), (l.2 : ℝ)) by
        simp only [Bf, Prod.fst_add, Prod.snd_add]; ring]
      obtain ⟨z₁, hz₁⟩ := hxl
      obtain ⟨z₂, hz₂⟩ := n73f_BB_int (m := m) n l
      have hz : n73f_BB m (x + ((n.1 : ℝ), (n.2 : ℝ))) ((l.1 : ℝ), (l.2 : ℝ)) =
          ((z₁ + z₂ : ℤ) : ℝ) := by
        rw [n73f_BB_add_left, hz₁, hz₂]; push_cast; ring
      rw [hz, ofReal_add, mul_add, Complex.exp_add]
      rw [show (2 * π * I * (((z₁ + z₂ : ℤ) : ℝ) : ℂ)) = ((z₁ + z₂ : ℤ) : ℂ) * (2 * π * I) by
        push_cast; ring, Complex.exp_int_mul_two_pi_mul_I, mul_one]
    rw [hph]; push_cast; ring
  have h := (hinv.toPerm _).tsum_eq F
  simp only [Function.Involutive.coe_toPerm, hF, tsum_neg] at h
  linear_combination -h / 2

/-! ### Assembly: `Φ̂ = Φ` -/

variable (m)

/-- Zwegers' `Φ_{x,b}` for `A = diag(M + 1, −(M − 1))` and the end points `c(±T)`:
`√v·Σ_r w(r)·e(Q(r)u + B(r, b))·K₀(2π|Q(r)|v)`. -/
def n73f_Phi (x b : ℝ × ℝ) (τ : ℂ) : ℂ :=
  (√τ.im : ℂ) * ∑' n : ℤ × ℤ, (n73f_wt m (pt x n) : ℂ) *
    cexp (2 * π * I * τ.re * n73f_QQ m (pt x n)) * cexp (2 * π * I * n73f_BB m (pt x n) b) *
      (K0 (2 * π * |n73f_QQ m (pt x n)| * τ.im) : ℂ)

/-- `Φ̂_{x,b}` of (2.7) along the hyperbola from `c(−T)` to `c(T)`. -/
abbrev n73f_Ph (x b : ℝ × ℝ) (τ : ℂ) : ℂ :=
  Phihat (n73f_P m) (n73f_P' m) (n73f_hypc m) (-n73f_T m) (n73f_T m) x b τ

variable {m}

lemma n73f_phT_hyp (b r : ℝ × ℝ) (τ : ℂ) :
    phT (n73f_P m) (n73f_P' m) (n73f_hypc m) (-n73f_T m) (n73f_T m) b r τ =
      n73f_ph m b τ r * ((∫ x in -n73f_T m..n73f_T m, n73f_fr m τ.im r x : ℝ) : ℂ) := by
  simp only [phT, n73f_ph]
  congr 1
  rw [← intervalIntegral.integral_ofReal]
  refine intervalIntegral.integral_congr fun x _ ↦ ?_
  simp only [n73f_fr, ← n73f_BB_hypc, n73f_BB, n73f_P, n73f_P']
  push_cast; rfl

lemma n73f_ph_wI (b r : ℝ × ℝ) (τ : ℂ) (hQ : n73f_gA m r ^ 2 ≠ n73f_gC m r ^ 2) :
    n73f_ph m b τ r * ((n73f_It m τ.im r : ℝ) : ℂ) =
      cexp (2 * π * I * τ.re * n73f_QQ m r) * cexp (2 * π * I * n73f_BB m r b) *
        (K0 (2 * π * |n73f_QQ m r| * τ.im) : ℂ) := by
  have hK := integral_lin (n73f_gA m r) (n73f_gC m r) τ.im hQ
  rw [← n73f_QQ_g] at hK
  have hτ : cexp (2 * π * I * τ * n73f_QQ m r) =
      cexp (2 * π * I * τ.re * n73f_QQ m r) * (Real.exp (-(2 * π * τ.im * n73f_QQ m r)) : ℂ) := by
    rw [ofReal_exp, ← Complex.exp_add]; congr 1
    conv_lhs => rw [← Complex.re_add_im τ]
    push_cast; ring_nf; rw [I_sq]; ring
  rw [n73f_ph, hτ, ← hK, n73f_It]
  simp only [n73f_fr, n73f_gg]
  push_cast; ring

lemma n73f_ph_star (b r : ℝ × ℝ) (τ : ℂ) : n73f_ph m (star' b) τ (star' r) = n73f_ph m b τ r := by
  simp only [n73f_ph, Qf, Bf, star']; ring_nf

lemma n73f_star_pt (x : ℝ × ℝ) (n : ℤ × ℤ) :
    star' (pt x n) = pt (star' x) (Equiv.prodCongr (Equiv.neg ℤ) (Equiv.refl ℤ) n) := by
  simp only [star', pt, Equiv.prodCongr_apply, Equiv.neg_apply, Equiv.refl_apply, Prod.map]
  ext <;> simp [add_comm]

variable (m)

/-- The hypotheses of the criterion for `(x, b)`: no zero of `Q` on `x + ℤ²`, the coset away from
`0`, `σx ≡ x`, `σb = b + λ` with `λ ∈ ℤ²` and `B(x, λ) ∈ ℤ`. -/
structure n73f_Crit (x b : ℝ × ℝ) : Prop where
  hQ : ∀ n : ℤ × ℤ, n73f_gA m (pt x n) ^ 2 ≠ n73f_gC m (pt x n) ^ 2
  hε : ∃ ε : ℝ, 0 < ε ∧ ∀ n : ℤ × ℤ, ε ≤ (pt x n).1 ^ 2 + (pt x n).2 ^ 2
  hx : ∃ k : ℤ × ℤ, n73f_sig m x = x + ((k.1 : ℝ), (k.2 : ℝ))
  hb : ∃ l : ℤ × ℤ, n73f_sig m b = b + ((l.1 : ℝ), (l.2 : ℝ)) ∧
    ∃ z : ℤ, n73f_BB m x ((l.1 : ℝ), (l.2 : ℝ)) = z

variable {m}

/-- **Zwegers' criterion for `Φ̂ = Φ`** (second alternative), for the hyperbola path and
`A = diag(M + 1, −(M − 1))`: if `(x, b)` and `(x*, b*)` satisfy `n73f_Crit`, then
`Φ̂_{x,b} = Φ_{x,b}`. -/
theorem n73f_Phihat_eq_Phi {τ : ℂ} (hτ : 0 < τ.im) (x b : ℝ × ℝ) (h1 : n73f_Crit m x b)
    (h2 : n73f_Crit m (star' x) (star' b)) : n73f_Ph m x b τ = n73f_Phi m x b τ := by
  rw [n73f_Ph, Phihat_def, n73f_Phi]
  congr 1
  set e := Equiv.prodCongr (Equiv.neg ℤ) (Equiv.refl ℤ)
  set H1 := fun n : ℤ × ℤ ↦ n73f_ph m b τ (pt x n) * (n73f_psi m τ.im (pt x n) (n73f_T m) : ℂ)
  set H2 := fun n : ℤ × ℤ ↦ n73f_ph m (star' b) τ (pt (star' x) n) *
    (n73f_psi m τ.im (pt (star' x) n) (n73f_T m) : ℂ)
  have hH2 : ∀ n, n73f_ph m b τ (pt x n) * (n73f_psi m τ.im (pt x n) (-n73f_T m) : ℂ) =
      -H2 (e n) := fun n ↦ by
    rw [n73f_psi_neg_T, ← n73f_ph_star b, n73f_star_pt]
    simp only [H2]; push_cast; ring
  obtain ⟨ε₁, hε₁, hεn₁⟩ := h1.hε
  obtain ⟨ε₂, hε₂, hεn₂⟩ := h2.hε
  obtain ⟨k₁, hx₁⟩ := h1.hx
  obtain ⟨k₂, hx₂⟩ := h2.hx
  obtain ⟨l₁, hb₁, hxl₁⟩ := h1.hb
  obtain ⟨l₂, hb₂, hxl₂⟩ := h2.hb
  have s1 : Summable H1 := n73f_summable_tail hτ x b h1.hQ hε₁ hεn₁
  have s2 : Summable H2 := n73f_summable_tail hτ (star' x) (star' b) h2.hQ hε₂ hεn₂
  have t1 : ∑' n, H1 n = 0 := n73f_tsum_tail_eq_zero τ.im τ x b k₁ hx₁ l₁ hb₁ hxl₁
  have t2 : ∑' n, H2 n = 0 :=
    n73f_tsum_tail_eq_zero τ.im τ (star' x) (star' b) k₂ hx₂ l₂ hb₂ hxl₂
  refine tsum_eq_of_add_null (h := fun n ↦ -H2 (e n) - H1 n) (fun n ↦ ?_)
    (((s2.comp_injective e.injective).neg).sub s1) ?_
  · change phT (n73f_P m) (n73f_P' m) (n73f_hypc m) (-n73f_T m) (n73f_T m) b (pt x n) τ = _
    rw [n73f_phT_hyp, n73f_split_tails _ (n73f_integrable_fr hτ _ (h1.hQ n))]
    have := n73f_ph_wI b (pt x n) τ (h1.hQ n)
    rw [← hH2]
    simp only [H1]
    push_cast
    linear_combination (n73f_wt m (pt x n) : ℂ) * this
  · have hs := ((s2.comp_injective e.injective).neg).tsum_sub s1
    simp only [Function.comp_apply] at hs
    rw [hs, tsum_neg, show ∑' n, H2 (e n) = ∑' n, H2 n from e.tsum_eq H2, t1, t2]
    simp

/-! ### The weights `ρ_A + ρ_A^⊥` -/

variable (m)

/-- `ρ_A(r) = ½(1 − sgn(B(r, c(T))·B(r, c(−T))))`. -/
def n73f_rhoA (r : ℝ × ℝ) : ℝ :=
  (1 - sgn (n73f_BB m r (n73f_hypc m (n73f_T m)) * n73f_BB m r (n73f_hypc m (-n73f_T m)))) / 2

/-- `ρ_A^⊥(r) = ½(1 − sgn(B(r, c₁^⊥)·B(r, c₂^⊥)))` with `c₁^⊥ = (1, −1)`, `c₂^⊥ = (1, 1)`. -/
def n73f_rhoP (r : ℝ × ℝ) : ℝ := (1 - sgn (n73f_BB m r (1, -1) * n73f_BB m r (1, 1))) / 2

variable {m}

lemma n73f_gg_mT (r : ℝ × ℝ) :
    n73f_gg m r (-n73f_T m) = 2 * n73f_a m * n73f_b m * (r.2 - r.1) := by
  simp only [n73f_gg, n73f_gA, n73f_gC, Real.sinh_neg, Real.cosh_neg, n73f_sinh_T, n73f_cosh_T]
  ring

/-- `w = ρ_A + ρ_A^⊥` for `r ≠ 0`. -/
lemma n73f_wt_eq (r : ℝ × ℝ) (hr : r ≠ 0) : n73f_wt m r = n73f_rhoA m r + n73f_rhoP m r := by
  have hab : 0 < 2 * n73f_a m * n73f_b m := by
    have := n73f_a_pos m; have := n73f_b_pos m; positivity
  have hm : (0 : ℝ) ≤ m := Nat.cast_nonneg m
  set α := r.1 + r.2; set β := r.2 - r.1
  set γ := ((m : ℝ) + 3) / 2 * r.1 + ((m : ℝ) + 1) / 2 * r.2
  set δ := ((m : ℝ) + 3) / 2 * r.1 - ((m : ℝ) + 1) / 2 * r.2
  have hγ : γ = (((m : ℝ) + 2) * α - β) / 2 := by simp only [α, β, γ]; ring
  have hδ : δ = (α - ((m : ℝ) + 2) * β) / 2 := by simp only [α, β, δ]; ring
  have e1 : n73f_Dt m r (n73f_T m) = (2 * (2 * n73f_a m * n73f_b m)) * (α * γ) := by
    rw [n73f_Dt, n73f_gg_T, n73f_hh_T]; simp only [γ]; ring
  have e2 : n73f_Dt m r (-n73f_T m) = (2 * (2 * n73f_a m * n73f_b m)) * (β * δ) := by
    rw [n73f_Dt, n73f_gg_mT]
    simp only [n73f_hh, n73f_gA, n73f_gC, Real.sinh_neg, Real.cosh_neg, n73f_sinh_T, n73f_cosh_T]
    have h1 := n73f_a_sq m; have h2 := n73f_b_sq m
    simp only [δ, β]
    linear_combination (2 * n73f_a m * n73f_b m * (r.2 - r.1)) *
      ((2 * r.1) * h1 - (2 * r.2) * h2)
  have e3 : n73f_BB m r (n73f_hypc m (n73f_T m)) * n73f_BB m r (n73f_hypc m (-n73f_T m)) =
      (2 * n73f_a m * n73f_b m) * (2 * n73f_a m * n73f_b m) * (α * β) := by
    rw [n73f_BB_hypc, n73f_BB_hypc, n73f_gg_T, n73f_gg_mT]; simp only [α, β]; ring
  have e4 : n73f_BB m r (1, -1) * n73f_BB m r (1, 1) = 4 * (γ * δ) := by
    simp only [Bf, n73f_P_eq, n73f_P'_eq, γ, δ]; ring
  have s2 : sgn (2 : ℝ) = 1 := sgn_pos (by norm_num)
  have s4 : sgn (4 : ℝ) = 1 := sgn_pos (by norm_num)
  have sa : sgn (n73f_a m) = 1 := sgn_pos (n73f_a_pos m)
  have sb : sgn (n73f_b m) = 1 := sgn_pos (n73f_b_pos m)
  rw [n73f_wt, n73f_rhoA, n73f_rhoP, e1, e2, e3, e4]
  simp only [sgn_mul, s2, s4, sa, sb, one_mul]
  have hne : ¬ (α = 0 ∧ β = 0) := fun ⟨h1, h2⟩ ↦ hr (by
    ext
    · simp only [α, β] at h1 h2; simp; linarith
    · simp only [α, β] at h1 h2; simp; linarith)
  rcases lt_trichotomy α 0 with ha | ha | ha <;> rcases lt_trichotomy β 0 with hb | hb | hb
  · have := sgn_sub_of_lt (show γ < δ by rw [hγ, hδ]; nlinarith)
    rw [sgn_negv ha, sgn_negv hb]; linarith
  · rw [hb] at hγ hδ
    rw [sgn_negv ha, hb, sgn_zero, sgn_negv (show γ < 0 by rw [hγ]; nlinarith),
      sgn_negv (show δ < 0 by rw [hδ]; linarith)]; norm_num
  · rw [sgn_negv ha, sgn_pos hb, sgn_negv (show γ < 0 by rw [hγ]; nlinarith),
      sgn_negv (show δ < 0 by rw [hδ]; nlinarith)]; norm_num
  · rw [ha] at hγ hδ
    rw [ha, sgn_zero, sgn_negv hb, sgn_pos (show 0 < γ by rw [hγ]; linarith),
      sgn_pos (show 0 < δ by rw [hδ]; nlinarith)]; norm_num
  · exact absurd ⟨ha, hb⟩ hne
  · rw [ha] at hγ hδ
    rw [ha, sgn_zero, sgn_pos hb, sgn_negv (show γ < 0 by rw [hγ]; linarith),
      sgn_negv (show δ < 0 by rw [hδ]; nlinarith)]; norm_num
  · rw [sgn_pos ha, sgn_negv hb, sgn_pos (show 0 < γ by rw [hγ]; nlinarith),
      sgn_pos (show 0 < δ by rw [hδ]; nlinarith)]; norm_num
  · rw [hb] at hγ hδ
    rw [sgn_pos ha, hb, sgn_zero, sgn_pos (show 0 < γ by rw [hγ]; nlinarith),
      sgn_pos (show 0 < δ by rw [hδ]; linarith)]; norm_num
  · have := sgn_sub_of_lt (show δ < γ by rw [hγ, hδ]; nlinarith)
    rw [sgn_pos ha, sgn_pos hb]; linarith

end MockTheta.N73

end
