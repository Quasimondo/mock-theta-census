module

public import QSeries.Analytic.QPochDilog
public import Mathlib.Analysis.Calculus.SmoothSeries
public import Mathlib.Analysis.Calculus.Deriv.MeanValue
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
public import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog
import Mathlib.Tactic

/-!
# Calculus of `Φ(t) = Li₂(e^{−t}) − π²/6`: derivative, Pochhammer bound, tangent planes

With `qdPhi` (`Φ`) of `QSeries.Analytic.QPochDilog` and `qdLog t = log(1 − e^{−t})`:

* `hasDerivAt_qdPhi`: `Φ′ = qdLog` on `(0, ∞)`; `continuousOn_qdPhi` on `[0, ∞)`;
* `qdPhi_ge`: `Φ(t) ≥ t·log t − t − t²/4` for `t ≥ 0` (from `sinh x ≥ x`);
* `qPoch_le_exp_qdPhi`: `(Q; Q)_ν ≤ exp((Φ(εν) − Φ(ε))/ε)` for `0 < Q < 1`, `ε = −log Q`
  (`Φ` is convex, so `log(1 − e^{−εj}) ≤ (Φ(ε(j + 1)) − Φ(εj))/ε`, and the sum telescopes);
* `qdG_tangent`: for `0 < u₀ ≤ u₁` the function
  `G(a, c) = Φ(u₁(a + c))/u₁ − Φ(u₀a)/u₀ − Φ(u₀c)/u₀` is concave on `[0, ∞)²`, in the form of
  its tangent planes at points `a*, c* > 0`. Along a segment the second derivative is
  `u₁h(u₁s)(α + γ)² − u₀h(u₀a)α² − u₀h(u₀c)γ²`, `h(x) = 1/(eˣ − 1)`, which is `≤ 0` by
  `(α + γ)²/(X + Y) ≤ α²/X + γ²/Y` and `(e^{u₁s} − 1)/u₁ ≥ (e^{u₀a} − 1)/u₀ + (e^{u₀c} − 1)/u₀`.

These are the analytic inputs of an upper bound `exp(ν·E)` for products of real Gaussian
binomials with Gaussian weights, `E` a finite expression in values of `Φ` and `qdLog`.
-/

@[expose] public section

open Finset Real Set
open scoped QTheory

noncomputable section

namespace QSeries.Analytic

/-- `qdLog t = log(1 − e^{−t})`, the derivative of `Φ`. -/
def qdLog (t : ℝ) : ℝ := log (1 - exp (-t))

lemma one_sub_exp_neg_pos {t : ℝ} (ht : 0 < t) : 0 < 1 - exp (-t) := by
  rw [sub_pos, Real.exp_lt_one_iff]; linarith

/-- `Φ′(t) = log(1 − e^{−t})` for `t > 0`. -/
theorem hasDerivAt_qdPhi {t : ℝ} (ht : 0 < t) : HasDerivAt qdPhi (qdLog t) t := by
  set T : Set ℝ := Ioi (t / 2)
  have hT : t ∈ T := by simp only [T, Set.mem_Ioi]; linarith
  have hd : ∀ (n : ℕ) (y : ℝ), y ∈ T → HasDerivAt
      (fun z : ℝ ↦ (1 - exp (-(((n : ℝ) + 1) * z))) / ((n : ℝ) + 1) ^ 2)
      (exp (-(((n : ℝ) + 1) * y)) / ((n : ℝ) + 1)) y := by
    intro n y _
    have h1 : HasDerivAt (fun z : ℝ ↦ -(((n : ℝ) + 1) * z)) (-((n : ℝ) + 1)) y := by
      have := (hasDerivAt_id y).const_mul (-((n : ℝ) + 1))
      simp only [id, mul_one] at this
      convert this using 1; funext z; ring
    have h2 := (h1.exp).const_sub 1
    have h3 := h2.div_const (((n : ℝ) + 1) ^ 2)
    convert h3 using 1
    field_simp
  have hb : ∀ (n : ℕ) (y : ℝ), y ∈ T →
      ‖exp (-(((n : ℝ) + 1) * y)) / ((n : ℝ) + 1)‖ ≤ exp (-(t / 2)) ^ (n + 1) := by
    intro n y hy
    simp only [T, Set.mem_Ioi] at hy
    rw [Real.norm_eq_abs, abs_of_nonneg (by positivity), ← exp_nat_mul]
    calc exp (-(((n : ℝ) + 1) * y)) / ((n : ℝ) + 1) ≤ exp (-(((n : ℝ) + 1) * y)) :=
          div_le_self (by positivity) (by linarith [(n.cast_nonneg : (0 : ℝ) ≤ n)])
      _ ≤ exp (((n + 1 : ℕ) : ℝ) * -(t / 2)) := by
          apply exp_le_exp.2; push_cast
          have : ((n : ℝ) + 1) * (t / 2) ≤ ((n : ℝ) + 1) * y := by gcongr
          linarith
  have hsum : Summable fun n : ℕ ↦ exp (-(t / 2)) ^ (n + 1) := by
    refine (summable_geometric_of_lt_one (by positivity) ?_).mul_left (exp (-(t / 2))) |>.congr
      fun n ↦ (pow_succ' _ n).symm
    rw [Real.exp_lt_one_iff]; linarith
  have h := hasDerivAt_tsum_of_isPreconnected hsum isOpen_Ioi isPreconnected_Ioi hd hb hT
    (qdPhi_summable ht.le) hT
  have hv : ∑' n : ℕ, exp (-(((n : ℝ) + 1) * t)) / ((n : ℝ) + 1) = -qdLog t := by
    have hx : |exp (-t)| < 1 := by
      rw [abs_of_pos (exp_pos _), Real.exp_lt_one_iff]; linarith
    have := (hasSum_pow_div_log_of_abs_lt_one hx).tsum_eq
    rw [qdLog, ← this]
    congr 1; funext n; rw [← exp_nat_mul]; push_cast; ring_nf
  have h' := h.neg
  rw [hv, neg_neg] at h'
  exact h'

lemma continuousOn_qdPhi : ContinuousOn qdPhi (Ici 0) := by
  have h : ContinuousOn (fun t ↦ ∑' r : ℕ, (1 - exp (-(((r : ℝ) + 1) * t))) / ((r : ℝ) + 1) ^ 2)
      (Ici 0) := by
    refine continuousOn_tsum (fun r ↦ by fun_prop) summable_inv_succ_sq fun r t ht ↦ ?_
    rw [Real.norm_eq_abs, abs_of_nonneg (qdPhi_term_nonneg ht r)]
    exact qdPhi_term_le t r
  exact h.neg

lemma hasDerivAt_qdLog {t : ℝ} (ht : 0 < t) :
    HasDerivAt qdLog (exp (-t) / (1 - exp (-t))) t := by
  have h1 : HasDerivAt (fun z : ℝ ↦ 1 - exp (-z)) (exp (-t)) t := by
    have := ((hasDerivAt_id t).neg.exp).const_sub 1
    simpa using this
  exact h1.log (one_sub_exp_neg_pos ht).ne'

lemma qdLog_mono {s t : ℝ} (hs : 0 < s) (hst : s ≤ t) : qdLog s ≤ qdLog t := by
  apply log_le_log (one_sub_exp_neg_pos hs)
  have : exp (-t) ≤ exp (-s) := exp_le_exp.2 (by linarith)
  linarith

/-- The secant of `Φ` lies above its tangent at the left end: `(t − s)·Φ′(s) ≤ Φ(t) − Φ(s)`. -/
lemma qdPhi_sub_ge {s t : ℝ} (hs : 0 < s) (hst : s ≤ t) :
    (t - s) * qdLog s ≤ qdPhi t - qdPhi s := by
  rcases hst.eq_or_lt with rfl | hlt
  · simp
  obtain ⟨ξ, hξ, he⟩ := exists_hasDerivAt_eq_slope qdPhi qdLog hlt
    (continuousOn_qdPhi.mono fun x hx ↦ by simp only [Set.mem_Ici]; linarith [hx.1])
    fun x hx ↦ hasDerivAt_qdPhi (hs.trans hx.1)
  have hm := qdLog_mono hs hξ.1.le
  rw [he, le_div_iff₀ (by linarith)] at hm
  linarith

/-- `Φ(t) ≥ t·log t − t − t²/4` for `t ≥ 0`. -/
theorem qdPhi_ge {t : ℝ} (ht : 0 ≤ t) : t * log t - t - t ^ 2 / 4 ≤ qdPhi t := by
  set D : ℝ → ℝ := fun x ↦ qdPhi x - (x * log x - x - x ^ 2 / 4)
  have hD : MonotoneOn D (Ici 0) := by
    refine monotoneOn_of_hasDerivWithinAt_nonneg (convex_Ici 0)
      (f' := fun x ↦ qdLog x - log x + x / 2) ?_ ?_ ?_
    · refine continuousOn_qdPhi.sub ?_
      exact ((Real.continuous_mul_log.sub continuous_id).sub (by fun_prop)).continuousOn
    · intro x hx
      rw [interior_Ici, Set.mem_Ioi] at hx
      have h1 := hasDerivAt_qdPhi hx
      have h2 : HasDerivAt (fun x : ℝ ↦ x * log x - x - x ^ 2 / 4) (log x + 1 - 1 - x / 2) x := by
        have := ((hasDerivAt_mul_log hx.ne').sub (hasDerivAt_id x)).sub
          ((hasDerivAt_pow 2 x).div_const 4)
        convert this using 1
        · funext y; simp only [Pi.sub_apply, id]
        · norm_num; ring
      convert (h1.sub h2).hasDerivWithinAt using 1; ring
    · intro x hx
      rw [interior_Ici, Set.mem_Ioi] at hx
      -- `1 − e^{−x} ≥ x e^{−x/2}`, i.e. `2 sinh(x/2) ≥ x`
      have hs := (self_le_sinh_iff (x := x / 2)).2 (by linarith)
      rw [sinh_eq] at hs
      have hk : x * exp (-(x / 2)) ≤ 1 - exp (-x) := by
        have e1 : exp (-x) = exp (-(x / 2)) * exp (-(x / 2)) := by rw [← exp_add]; ring_nf
        have e2 : exp (x / 2) * exp (-(x / 2)) = 1 := by rw [← exp_add]; simp
        have hp := exp_pos (-(x / 2))
        nlinarith
      have hl : log x - x / 2 ≤ qdLog x := by
        rw [qdLog]
        have := log_le_log (by positivity) hk
        rwa [log_mul hx.ne' (exp_pos _).ne', log_exp] at this
      linarith
  have := hD (Set.mem_Ici.2 le_rfl) (Set.mem_Ici.2 ht) ht
  simp only [D, qdPhi_zero, zero_mul, sub_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
    zero_pow, zero_div] at this
  linarith

/-- **Pochhammer against `Φ`**: for `0 < Q < 1`, `ε = −log Q`,
`(Q; Q)_ν = Π_{j<ν}(1 − Q^{j+1}) ≤ exp((Φ(εν) − Φ(ε))/ε)`. -/
theorem qPoch_le_exp_qdPhi {Q : ℝ} (hQ0 : 0 < Q) (hQ1 : Q < 1) (ν : ℕ) :
    ∏ j ∈ range ν, (1 - Q ^ (j + 1)) ≤
      exp ((qdPhi (-log Q * ν) - qdPhi (-log Q)) / (-log Q)) := by
  set ε := -log Q with hε
  have hε0 : 0 < ε := by rw [hε, neg_pos]; exact log_neg hQ0 hQ1
  have hQe : ∀ j : ℕ, Q ^ (j + 1) = exp (-(ε * ((j : ℝ) + 1))) := fun j ↦ by
    rw [← Real.rpow_natCast, Real.rpow_def_of_pos hQ0, hε]; push_cast; ring_nf
  have hpos : ∀ j : ℕ, 0 < 1 - Q ^ (j + 1) := fun j ↦ by
    rw [sub_pos]; exact pow_lt_one₀ hQ0.le hQ1 (by omega)
  rw [← exp_log (prod_pos fun j _ ↦ hpos j), log_prod (fun j _ ↦ (hpos j).ne')]
  apply exp_le_exp.2
  -- telescoping
  have hstep : ∀ j : ℕ, log (1 - Q ^ (j + 1)) ≤
      (qdPhi (ε * ((j : ℝ) + 2)) - qdPhi (ε * ((j : ℝ) + 1))) / ε := by
    intro j
    rw [le_div_iff₀ hε0, hQe]
    have h := qdPhi_sub_ge (s := ε * ((j : ℝ) + 1)) (t := ε * ((j : ℝ) + 2)) (by positivity)
      (by nlinarith)
    rw [qdLog] at h
    nlinarith
  have htel : ∀ n : ℕ, ∑ j ∈ range n, log (1 - Q ^ (j + 1)) ≤
      (qdPhi (ε * ((n : ℝ) + 1)) - qdPhi ε) / ε := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      rw [sum_range_succ]
      have := hstep n
      push_cast
      rw [show (n : ℝ) + 1 + 1 = n + 2 by ring]
      have e : (qdPhi (ε * ((n : ℝ) + 2)) - qdPhi ε) / ε = (qdPhi (ε * ((n : ℝ) + 1)) -
          qdPhi ε) / ε + (qdPhi (ε * ((n : ℝ) + 2)) - qdPhi (ε * ((n : ℝ) + 1))) / ε := by ring
      linarith
  refine (htel ν).trans ?_
  apply div_le_div_of_nonneg_right _ hε0.le
  have := qdPhi_anti (s := ε * ν) (t := ε * ((ν : ℝ) + 1)) (by positivity) (by nlinarith)
  linarith

/-- The `a`- and `c`-parts of the tangent plane of `G` at `(a*, c*)`. -/
def qdGa (u₀ u₁ a c : ℝ) : ℝ := qdLog (u₁ * (a + c)) - qdLog (u₀ * a)

/-- See `qdGa`. -/
def qdGc (u₀ u₁ a c : ℝ) : ℝ := qdLog (u₁ * (a + c)) - qdLog (u₀ * c)

/-- `G(a, c) = Φ(u₁(a + c))/u₁ − Φ(u₀a)/u₀ − Φ(u₀c)/u₀`. -/
def qdG (u₀ u₁ a c : ℝ) : ℝ := qdPhi (u₁ * (a + c)) / u₁ - qdPhi (u₀ * a) / u₀ - qdPhi (u₀ * c) / u₀

/-- `λ(eˣ − 1) ≤ e^{λx} − 1` for `λ ≥ 1`. -/
lemma mul_exp_sub_one_le {l x : ℝ} (hl : 1 ≤ l) :
    l * (exp x - 1) ≤ exp (l * x) - 1 := by
  have h := convexOn_exp.2 (Set.mem_univ (l * x)) (Set.mem_univ 0)
    (by positivity : (0 : ℝ) ≤ 1 / l) (by rw [sub_nonneg, div_le_one (by linarith)]; exact hl :
      (0 : ℝ) ≤ 1 - 1 / l) (by ring)
  simp only [smul_eq_mul, mul_zero, add_zero, exp_zero, mul_one] at h
  rw [show 1 / l * (l * x) = x by field_simp] at h
  have hl0 : 0 < l := by linarith
  have := mul_le_mul_of_nonneg_left h hl0.le
  rw [mul_add, show l * (1 / l * exp (l * x)) = exp (l * x) by field_simp,
    show l * (1 - 1 / l) = l - 1 by field_simp] at this
  linarith

/-- The second derivative of `G` along a segment is `≤ 0`. -/
lemma qdG_second_nonpos {u₀ u₁ A C α γ : ℝ} (h0 : 0 < u₀) (h01 : u₀ ≤ u₁) (hA : 0 < A)
    (hC : 0 < C) :
    u₁ * (exp (-(u₁ * (A + C))) / (1 - exp (-(u₁ * (A + C))))) * (α + γ) ^ 2 -
      u₀ * (exp (-(u₀ * A)) / (1 - exp (-(u₀ * A)))) * α ^ 2 -
      u₀ * (exp (-(u₀ * C)) / (1 - exp (-(u₀ * C)))) * γ ^ 2 ≤ 0 := by
  have h1 : 0 < u₁ := h0.trans_le h01
  have hh : ∀ x : ℝ, 0 < x → exp (-x) / (1 - exp (-x)) = 1 / (exp x - 1) := by
    intro x hx
    have hx1 : 0 < exp x - 1 := by rw [sub_pos]; exact one_lt_exp_iff.2 hx
    rw [div_eq_div_iff (one_sub_exp_neg_pos hx).ne' hx1.ne', exp_neg]
    field_simp
  rw [hh _ (by positivity), hh _ (by positivity), hh _ (by positivity)]
  set X := (exp (u₀ * A) - 1) / u₀
  set Y := (exp (u₀ * C) - 1) / u₀
  set Z := (exp (u₁ * (A + C)) - 1) / u₁
  have hX : 0 < X := div_pos (by rw [sub_pos]; exact one_lt_exp_iff.2 (by positivity)) h0
  have hY : 0 < Y := div_pos (by rw [sub_pos]; exact one_lt_exp_iff.2 (by positivity)) h0
  have hZXY : X + Y ≤ Z := by
    have e1 : exp (u₀ * A) - 1 + (exp (u₀ * C) - 1) ≤ exp (u₀ * (A + C)) - 1 := by
      rw [mul_add, exp_add]
      have := one_lt_exp_iff.2 (show 0 < u₀ * A by positivity)
      have := one_lt_exp_iff.2 (show 0 < u₀ * C by positivity)
      nlinarith
    have e2 := mul_exp_sub_one_le (l := u₁ / u₀) (x := u₀ * (A + C))
      (by rw [le_div_iff₀ h0]; linarith)
    rw [show u₁ / u₀ * (u₀ * (A + C)) = u₁ * (A + C) by field_simp] at e2
    simp only [X, Y, Z]
    rw [← add_div, div_le_div_iff₀ h0 h1]
    have := mul_le_mul_of_nonneg_left e2 h0.le
    rw [show u₀ * (u₁ / u₀ * (exp (u₀ * (A + C)) - 1)) = u₁ * (exp (u₀ * (A + C)) - 1) by
      field_simp] at this
    nlinarith
  have hZ : 0 < Z := by linarith
  have e1 : u₁ * (1 / (exp (u₁ * (A + C)) - 1)) = 1 / Z := by simp only [Z]; field_simp
  have e2 : u₀ * (1 / (exp (u₀ * A) - 1)) = 1 / X := by simp only [X]; field_simp
  have e3 : u₀ * (1 / (exp (u₀ * C) - 1)) = 1 / Y := by simp only [Y]; field_simp
  rw [e1, e2, e3]
  have k1 : 1 / Z * (α + γ) ^ 2 ≤ (α + γ) ^ 2 / (X + Y) := by
    rw [one_div_mul_eq_div]; exact div_le_div_of_nonneg_left (sq_nonneg _) (by positivity) hZXY
  have k2 : (α + γ) ^ 2 / (X + Y) ≤ α ^ 2 / X + γ ^ 2 / Y := by
    rw [div_add_div _ _ hX.ne' hY.ne', div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith [sq_nonneg (α * Y - γ * X), mul_pos hX hY]
  have : 1 / X * α ^ 2 = α ^ 2 / X := by ring
  have : 1 / Y * γ ^ 2 = γ ^ 2 / Y := by ring
  linarith

/-- **Tangent planes of `G`**: for `0 < u₀ ≤ u₁`, `a*, c* > 0` and `a, c ≥ 0`,
`G(a, c) ≤ G(a*, c*) + G_a·(a − a*) + G_c·(c − c*)` with `G_a = qdLog(u₁(a* + c*)) − qdLog(u₀a*)`,
`G_c = qdLog(u₁(a* + c*)) − qdLog(u₀c*)`. -/
theorem qdG_tangent {u₀ u₁ a₀ c₀ a c : ℝ} (h0 : 0 < u₀) (h01 : u₀ ≤ u₁) (ha₀ : 0 < a₀)
    (hc₀ : 0 < c₀) (ha : 0 ≤ a) (hc : 0 ≤ c) :
    qdG u₀ u₁ a c ≤ qdG u₀ u₁ a₀ c₀ + qdGa u₀ u₁ a₀ c₀ * (a - a₀) +
      qdGc u₀ u₁ a₀ c₀ * (c - c₀) := by
  have h1 : 0 < u₁ := h0.trans_le h01
  set α := a - a₀
  set γ := c - c₀
  set Af : ℝ → ℝ := fun t ↦ a₀ + t * α
  set Cf : ℝ → ℝ := fun t ↦ c₀ + t * γ
  have hAf : ∀ t ∈ Ico (0 : ℝ) 1, 0 < Af t := by
    intro t ht
    simp only [Af, α]
    nlinarith [ht.1, ht.2]
  have hCf : ∀ t ∈ Ico (0 : ℝ) 1, 0 < Cf t := by
    intro t ht
    simp only [Cf, γ]
    nlinarith [ht.1, ht.2]
  have hAf' : ∀ t ∈ Icc (0 : ℝ) 1, 0 ≤ Af t := by
    intro t ht; simp only [Af, α]; nlinarith [ht.1, ht.2]
  have hCf' : ∀ t ∈ Icc (0 : ℝ) 1, 0 ≤ Cf t := by
    intro t ht; simp only [Cf, γ]; nlinarith [ht.1, ht.2]
  set φ : ℝ → ℝ := fun t ↦ qdG u₀ u₁ (Af t) (Cf t)
  set dφ : ℝ → ℝ := fun t ↦ qdLog (u₁ * (Af t + Cf t)) * (α + γ) - qdLog (u₀ * Af t) * α -
    qdLog (u₀ * Cf t) * γ
  have hAd : ∀ t, HasDerivAt Af α t := fun t ↦ by
    have := ((hasDerivAt_id t).mul_const α).const_add a₀
    simp only [id, one_mul] at this
    exact this
  have hCd : ∀ t, HasDerivAt Cf γ t := fun t ↦ by
    have := ((hasDerivAt_id t).mul_const γ).const_add c₀
    simp only [id, one_mul] at this
    exact this
  have hφd : ∀ t ∈ Ico (0 : ℝ) 1, HasDerivAt φ (dφ t) t := by
    intro t ht
    have hA := hAf t ht
    have hC := hCf t ht
    have d1 := (hasDerivAt_qdPhi (show 0 < u₁ * (Af t + Cf t) by positivity)).comp t
      (((hAd t).add (hCd t)).const_mul u₁)
    have d2 := (hasDerivAt_qdPhi (show 0 < u₀ * Af t by positivity)).comp t
      ((hAd t).const_mul u₀)
    have d3 := (hasDerivAt_qdPhi (show 0 < u₀ * Cf t by positivity)).comp t
      ((hCd t).const_mul u₀)
    have := ((d1.div_const u₁).sub (d2.div_const u₀)).sub (d3.div_const u₀)
    convert this using 1
    · funext y; simp only [φ, qdG, Function.comp_apply, Pi.add_apply, Pi.sub_apply]
    · simp only [dφ]; field_simp
  have hφc : ContinuousOn φ (Icc 0 1) := by
    have hcA : ContinuousOn Af (Icc 0 1) := by fun_prop
    have hcC : ContinuousOn Cf (Icc 0 1) := by fun_prop
    refine ((ContinuousOn.div_const ?_ _).sub (ContinuousOn.div_const ?_ _)).sub
      (ContinuousOn.div_const ?_ _)
    · exact continuousOn_qdPhi.comp (continuousOn_const.mul (hcA.add hcC)) fun t ht ↦
        Set.mem_Ici.2 (mul_nonneg h1.le (add_nonneg (hAf' t ht) (hCf' t ht)))
    · exact continuousOn_qdPhi.comp (continuousOn_const.mul hcA) fun t ht ↦
        Set.mem_Ici.2 (mul_nonneg h0.le (hAf' t ht))
    · exact continuousOn_qdPhi.comp (continuousOn_const.mul hcC) fun t ht ↦
        Set.mem_Ici.2 (mul_nonneg h0.le (hCf' t ht))
  -- `dφ` is antitone on `[0, 1)`
  set h : ℝ → ℝ := fun x ↦ exp (-x) / (1 - exp (-x))
  have hdd : ∀ t ∈ Ico (0 : ℝ) 1, HasDerivAt dφ (u₁ * h (u₁ * (Af t + Cf t)) * (α + γ) ^ 2 -
      u₀ * h (u₀ * Af t) * α ^ 2 - u₀ * h (u₀ * Cf t) * γ ^ 2) t := by
    intro t ht
    have hA := hAf t ht
    have hC := hCf t ht
    have d1 := (hasDerivAt_qdLog (show 0 < u₁ * (Af t + Cf t) by positivity)).comp t
      (((hAd t).add (hCd t)).const_mul u₁)
    have d2 := (hasDerivAt_qdLog (show 0 < u₀ * Af t by positivity)).comp t
      ((hAd t).const_mul u₀)
    have d3 := (hasDerivAt_qdLog (show 0 < u₀ * Cf t by positivity)).comp t
      ((hCd t).const_mul u₀)
    have := ((d1.mul_const (α + γ)).sub (d2.mul_const α)).sub (d3.mul_const γ)
    convert this using 1
    · funext y; simp only [dφ, Function.comp_apply, Pi.add_apply, Pi.sub_apply]
    · simp only [h]; ring
  have hanti : AntitoneOn dφ (Ico 0 1) := by
    refine antitoneOn_of_hasDerivWithinAt_nonpos (convex_Ico 0 1) ?_ ?_ ?_
      (f' := fun t ↦ u₁ * h (u₁ * (Af t + Cf t)) * (α + γ) ^ 2 -
        u₀ * h (u₀ * Af t) * α ^ 2 - u₀ * h (u₀ * Cf t) * γ ^ 2)
    · exact fun t ht ↦ (hdd t ht).continuousAt.continuousWithinAt
    · intro t ht
      exact (hdd t (interior_subset ht)).hasDerivWithinAt
    · intro t ht
      have ht' := interior_subset ht
      have := qdG_second_nonpos (α := α) (γ := γ) h0 h01 (hAf t ht') (hCf t ht')
      simpa only [h] using this
  -- mean value theorem
  obtain ⟨ξ, hξ, hslope⟩ := exists_hasDerivAt_eq_slope φ dφ (zero_lt_one) hφc
    fun t ht ↦ hφd t ⟨ht.1.le, ht.2⟩
  have hle : dφ ξ ≤ dφ 0 := hanti ⟨le_rfl, zero_lt_one⟩ ⟨hξ.1.le, hξ.2⟩ hξ.1.le
  rw [hslope, sub_zero, div_one] at hle
  have e0 : φ 0 = qdG u₀ u₁ a₀ c₀ := by simp [φ, Af, Cf]
  have e1 : φ 1 = qdG u₀ u₁ a c := by simp [φ, Af, Cf, α, γ]
  have ed : dφ 0 = qdGa u₀ u₁ a₀ c₀ * α + qdGc u₀ u₁ a₀ c₀ * γ := by
    simp only [dφ, Af, Cf, zero_mul, add_zero, qdGa, qdGc]; ring
  rw [e0, e1, ed] at hle
  linarith

end QSeries.Analytic
