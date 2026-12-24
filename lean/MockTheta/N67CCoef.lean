module

public import MockTheta.N62SDefs
public import QSeries.Analytic.TaylorExp
public import Mathlib.NumberTheory.BernoulliPolynomials
public import Mathlib.Analysis.SpecialFunctions.Complex.Analytic
import Mathlib.Tactic

/-!
# v13 §1: the closed formula for the coefficients of `Φ` equals `ãₖ = Σ (−1)ⁿ[tᵏ]τₙ`

Notation of `docs/addendum-v13.md` §1: `g(u) = log(1 + e^{−u})`, `Bₖ` the Bernoulli
polynomials (`Bₖ(1) = bernoulli' k`), and the moment functional `𝔼[σʲ] = j!·[uʲ] e^{u/2}/(2 + e^u)`
on polynomials in `σ`. The formula of the text is

  `Φ(t) = 𝔼[exp(t/8 − tσ²/2 − Σ_{k≥2} [Bₖ(1) − Bₖ(½ − σ)]·g^{(k−1)}(0)·t^{k−1}/k!)]`,

the exponential expanded in powers of `t` and `𝔼` applied to each coefficient; for `ψ₀*` the
exponent gets the extra term `t·(σ − ½)`.

* `n67_c_G e`: the exponent, a power series in `t` with coefficients in `ℂ[σ]`; `e` is the extra
  coefficient of `t` (`0` for `ψ₁*`, `σ − ½` for `ψ₀*`);
* `n67_c_phi k`, `n67_c_phi0 k`: `[tᵏ]Φ = 𝔼[[tᵏ] exp(G)]` for `ψ₁*` and `ψ₀*`
  (`QSeries.Analytic.fexp` is the formal exponential);
* `n67_c_mom_eq`, `n67_c_E_eq`: `𝔼[p] = ½·Σ_{n≥0} (−½)ⁿ·p(n + ½)` (the text's
  "the moment functional evaluates at `σ = n + ½`");
* `n67_c_a_eq`, `n67_c_a0_eq`: `n62_s_a k = n67_c_phi k` and `n62_s_a0 k = n67_c_phi0 k`, i.e.
  `ãₖ = Σ_{n≥0} (−1)ⁿ[tᵏ]τₙ` is the `k`-th coefficient of `Φ` (v13 §1 "why the agreement is
  automatic"; v17 Theorem 4, last claim). The proof is the text's: at `σ = n + ½` the exponent is
  the Taylor series of `log(2^{n+1}·τₙ(t))` (Faulhaber's formula and `g^{(k)}(0) = 0` for odd
  `k ≥ 3`), so `[tᵏ]` of the exponential is `2^{n+1}·[tᵏ]τₙ`.
-/

@[expose] public section

open Complex Filter Topology Metric
open scoped Real

noncomputable section

namespace MockTheta.N67

open MockTheta.N43 MockTheta.N62 QSeries.Analytic

/-- `g(u) = log(1 + e^{−u})`. -/
def n67_c_gfun (u : ℂ) : ℂ := Complex.log (1 + cexp (-u))

/-- `g^{(k)}(0)`. -/
def n67_c_g (k : ℕ) : ℂ := iteratedDeriv k n67_c_gfun 0

/-- The Bernoulli polynomial `Bₖ` over `ℂ`. -/
def n67_c_B (k : ℕ) : Polynomial ℂ := (Polynomial.bernoulli k).map (algebraMap ℚ ℂ)

/-- The coefficient of `tᵐ` in the exponent, a polynomial in `σ`: `0` for `m = 0`, and for
`m ≥ 1`: `[m = 1]·(1/8 − σ²/2 + e) − [B_{m+1}(1) − B_{m+1}(½ − σ)]·g^{(m)}(0)/(m+1)!`. -/
def n67_c_Gc (e : Polynomial ℂ) (m : ℕ) : Polynomial ℂ :=
  if m = 0 then 0 else
    (if m = 1 then Polynomial.C (1 / 8) - Polynomial.C (1 / 2) * Polynomial.X ^ 2 + e else 0) -
      (Polynomial.C ((n67_c_B (m + 1)).eval 1) -
          (n67_c_B (m + 1)).comp (Polynomial.C (1 / 2) - Polynomial.X)) *
        Polynomial.C (n67_c_g m / (m + 1).factorial)

/-- The exponent `t/8 − tσ²/2 + e·t − Σ_{k≥2} [Bₖ(1) − Bₖ(½ − σ)]·g^{(k−1)}(0)·t^{k−1}/k!` as a
power series in `t` over `ℂ[σ]`. -/
def n67_c_G (e : Polynomial ℂ) : PowerSeries (Polynomial ℂ) := PowerSeries.mk (n67_c_Gc e)

/-- The moments `𝔼[σʲ] = j!·[uʲ] e^{u/2}/(2 + e^u)`. -/
def n67_c_mom (j : ℕ) : ℂ := iteratedDeriv j (fun u ↦ cexp (u / 2) / (2 + cexp u)) 0

/-- The moment functional `𝔼[Σ cⱼσʲ] = Σ cⱼ·𝔼[σʲ]`. -/
def n67_c_E (p : Polynomial ℂ) : ℂ := p.sum fun j c ↦ c * n67_c_mom j

/-- `[tᵏ]Φ` for `ψ₁*` (v13 §1). -/
def n67_c_phi (k : ℕ) : ℂ := n67_c_E (PowerSeries.coeff k (fexp (n67_c_G 0)))

/-- `[tᵏ]Φ` for `ψ₀*` (v13 §1, extra term `t·(σ − ½)`). -/
def n67_c_phi0 (k : ℕ) : ℂ :=
  n67_c_E (PowerSeries.coeff k (fexp (n67_c_G (Polynomial.X - Polynomial.C (1 / 2)))))

/-! ### `g` -/

lemma n67_c_ev : ∀ᶠ u in 𝓝 (0 : ℂ), 1 + cexp (-u) ∈ slitPlane ∧ 1 + cexp u ≠ 0 := by
  have h1 : ContinuousAt (fun u : ℂ ↦ 1 + cexp (-u)) 0 := by fun_prop
  have h2 : ContinuousAt (fun u : ℂ ↦ 1 + cexp u) 0 := by fun_prop
  have m1 : (fun u : ℂ ↦ 1 + cexp (-u)) 0 ∈ slitPlane := by
    simp only [neg_zero, Complex.exp_zero]; norm_num [mem_slitPlane_iff]
  have m2 : (fun u : ℂ ↦ 1 + cexp u) 0 ≠ 0 := by
    simp only [Complex.exp_zero]; norm_num
  exact (h1.eventually (isOpen_slitPlane.mem_nhds m1)).and
    (h2.eventually (isOpen_ne.mem_nhds m2))

lemma n67_c_gfun_an : AnalyticAt ℂ n67_c_gfun 0 := by
  have h : AnalyticAt ℂ (fun u : ℂ ↦ 1 + cexp (-u)) 0 :=
    analyticAt_const.add analyticAt_id.neg.cexp
  exact AnalyticAt.clog (f := fun u : ℂ ↦ 1 + cexp (-u)) h
    (by simp only [neg_zero, Complex.exp_zero]; norm_num [mem_slitPlane_iff])

lemma n67_c_gfun_zero : n67_c_gfun 0 = Real.log 2 := by
  simp only [n67_c_gfun, neg_zero, Complex.exp_zero]
  rw [show (1 + 1 : ℂ) = ((2 : ℝ) : ℂ) by norm_num, ← Complex.ofReal_log (by norm_num)]

/-- `g′(u) = −1/(1 + e^u)`. -/
def n67_c_D (u : ℂ) : ℂ := -(1 + cexp u)⁻¹

lemma n67_c_hasDeriv {u : ℂ} (h1 : 1 + cexp (-u) ∈ slitPlane) (h2 : 1 + cexp u ≠ 0) :
    HasDerivAt n67_c_gfun (n67_c_D u) u := by
  have h := (((hasDerivAt_neg u).cexp).const_add 1).clog h1
  have h3 : 1 + cexp (-u) ≠ 0 := slitPlane_ne_zero h1
  have he : cexp (-u) * cexp u = 1 := by rw [← Complex.exp_add]; simp
  have e : n67_c_D u = cexp (-u) * -1 / (1 + cexp (-u)) := by
    simp only [n67_c_D]
    field_simp
    linear_combination he
  rw [e]; exact h

lemma n67_c_D_an : AnalyticAt ℂ n67_c_D 0 := by
  have h : AnalyticAt ℂ (fun u : ℂ ↦ 1 + cexp u) 0 := by fun_prop
  exact (h.inv (by simp only [Complex.exp_zero]; norm_num)).neg

lemma n67_c_g_one : n67_c_g 1 = -1 / 2 := by
  obtain ⟨h1, h2⟩ := n67_c_ev.self_of_nhds
  rw [n67_c_g, iteratedDeriv_one, (n67_c_hasDeriv h1 h2).deriv]
  simp only [n67_c_D, Complex.exp_zero]; norm_num

/-- `g^{(k)}(0) = 0` for odd `k ≥ 3` (`g′(u) + g′(−u) = −1`). -/
lemma n67_c_g_odd {k : ℕ} (hk : Odd k) (h3 : 3 ≤ k) : n67_c_g k = 0 := by
  obtain ⟨j, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
  have hj : Even j := by
    rcases hk with ⟨m, hm⟩; exact ⟨m, by omega⟩
  have hd : deriv n67_c_gfun =ᶠ[𝓝 0] n67_c_D := by
    filter_upwards [n67_c_ev] with u hu using (n67_c_hasDeriv hu.1 hu.2).deriv
  rw [n67_c_g, iteratedDeriv_succ', hd.iteratedDeriv_eq]
  have hsum : (fun u ↦ n67_c_D u + n67_c_D (-u)) =ᶠ[𝓝 0] fun _ ↦ (-1 : ℂ) := by
    have hn : ∀ᶠ u in 𝓝 (0 : ℂ), 1 + cexp (-u) ≠ 0 :=
      n67_c_ev.mono fun u hu ↦ slitPlane_ne_zero hu.1
    filter_upwards [n67_c_ev, hn] with u hu hn
    have h2 := hu.2
    have he : cexp (-u) * cexp u = 1 := by rw [← Complex.exp_add]; simp
    simp only [n67_c_D]
    field_simp
    linear_combination he
  have hneg : AnalyticAt ℂ (fun u ↦ n67_c_D (-u)) 0 :=
    n67_c_D_an.comp_of_eq analyticAt_id.neg (by simp)
  have h := hsum.iteratedDeriv_eq j
  rw [iteratedDeriv_fun_add n67_c_D_an.contDiffAt hneg.contDiffAt, iteratedDeriv_comp_neg,
    iteratedDeriv_const] at h
  have hj0 : j ≠ 0 := by omega
  simp only [hj0, ↓reduceIte, neg_zero, hj.neg_one_pow, one_smul] at h
  linear_combination h / 2

/-! ### Faulhaber's formula in the form needed -/

/-- `B_{k+1}(1) − B_{k+1}(−n) = B_{k+1}·(1 − (−1)^{k+1}) − (−1)^{k+1}·(k+1)·Σ_{j<n}(j+1)ᵏ` for
`k ≥ 1`. -/
lemma n67_c_faul (k n : ℕ) (hk : 1 ≤ k) :
    (Polynomial.bernoulli (k + 1)).eval 1 - (Polynomial.bernoulli (k + 1)).eval (-(n : ℚ)) =
      bernoulli (k + 1) * (1 - (-1) ^ (k + 1)) -
        (-1) ^ (k + 1) * (k + 1) * ∑ j ∈ Finset.range n, ((j : ℚ) + 1) ^ k := by
  have h1 := Polynomial.bernoulli_eval_one_sub (k + 1) ((n : ℚ) + 1)
  rw [show (1 : ℚ) - (n + 1) = -n by ring] at h1
  have h2 := Polynomial.bernoulli_succ_eval (n + 1) k
  rw [Finset.sum_range_succ'] at h2
  simp only [Nat.cast_succ, CharP.cast_eq_zero, zero_pow (by omega : k ≠ 0), add_zero] at h2
  rw [Polynomial.bernoulli_eval_one, ← bernoulli_eq_bernoulli'_of_ne_one (by omega), h1, h2]
  ring

lemma n67_c_B_eval (m : ℕ) (q : ℚ) :
    (n67_c_B m).eval (q : ℂ) = (((Polynomial.bernoulli m).eval q : ℚ) : ℂ) := by
  have hq : (q : ℂ) = algebraMap ℚ ℂ q := by simp
  rw [n67_c_B, Polynomial.eval_map, hq, Polynomial.eval₂_at_apply]
  simp

lemma n67_c_sum_id (n : ℕ) : ∑ j ∈ Finset.range n, ((j : ℂ) + 1) = n * (n + 1) / 2 := by
  induction n with
  | zero => simp
  | succ n ih => rw [Finset.sum_range_succ, ih]; push_cast; ring

/-- The coefficient of `tᵏ` (`k ≥ 1`) of the exponent at `σ = n + ½`:
`[k = 1]·(e(n + ½) − n² − n) − Σ_{j<n}(j+1)ᵏ·g^{(k)}(0)/k!`. -/
lemma n67_c_Gc_eval (e : Polynomial ℂ) (n k : ℕ) (hk : 1 ≤ k) :
    (n67_c_Gc e k).eval ((n : ℂ) + 1 / 2) =
      (if k = 1 then e.eval ((n : ℂ) + 1 / 2) - ((n : ℂ) ^ 2 + n) else 0) -
        (∑ j ∈ Finset.range n, ((j : ℂ) + 1) ^ k) * (n67_c_g k / k.factorial) := by
  have hk0 : k ≠ 0 := by omega
  have hc : (1 / 2 : ℂ) - ((n : ℂ) + 1 / 2) = ((-(n : ℚ) : ℚ) : ℂ) := by push_cast; ring
  have h1 : (1 : ℂ) = ((1 : ℚ) : ℂ) := by simp
  simp only [n67_c_Gc, hk0, ↓reduceIte, Polynomial.eval_sub, Polynomial.eval_mul,
    Polynomial.eval_C, Polynomial.eval_comp, Polynomial.eval_X]
  rw [hc, h1, n67_c_B_eval, n67_c_B_eval, ← h1]
  have hf := congrArg (fun r : ℚ ↦ (r : ℂ)) (n67_c_faul k n hk)
  simp only [Rat.cast_sub, Rat.cast_mul, Rat.cast_pow, Rat.cast_neg, Rat.cast_one,
    Rat.cast_add, Rat.cast_natCast, Rat.cast_sum] at hf
  rw [Nat.factorial_succ]
  set S := ∑ j ∈ Finset.range n, ((j : ℂ) + 1) ^ k
  rcases Nat.even_or_odd k with he | ho
  · -- `k` even: `B_{k+1} = 0`, `(−1)^{k+1} = −1`
    have hk1 : k ≠ 1 := by rintro rfl; exact absurd he (by decide)
    have hb : bernoulli (k + 1) = 0 := bernoulli_eq_zero_of_odd (he.add_one) (by omega)
    rw [hb, (he.add_one).neg_one_pow] at hf
    simp only [hk1, ↓reduceIte, Polynomial.eval_zero]
    rw [hf]
    push_cast
    field_simp
    ring
  · by_cases hk1 : k = 1
    · subst hk1
      simp only [↓reduceIte, n67_c_g_one]
      have hS : S = n * (n + 1) / 2 := by simp only [S, pow_one]; exact n67_c_sum_id n
      norm_num at hf ⊢
      rw [hf, hS]
      ring
    · rw [n67_c_g_odd ho (by rcases ho with ⟨m, hm⟩; omega)]
      simp [hk1, Polynomial.eval_zero]

/-! ### The exponent at `σ = n + ½` is a Taylor series -/

/-- `Y(t) = a·t − Σ_{j<n} (g((j+1)t) − log 2)`; for `a = −n² − n` this is
`log(2^{n+1}·τₙ(t))`. -/
def n67_c_Y (a : ℂ) (n : ℕ) (t : ℂ) : ℂ :=
  a * t - ∑ j ∈ Finset.range n, (n67_c_gfun ((j + 1) * t) - Real.log 2)

lemma n67_c_gc_an (c : ℂ) : AnalyticAt ℂ (fun t ↦ n67_c_gfun (c * t)) 0 :=
  n67_c_gfun_an.comp_of_eq (analyticAt_const.mul analyticAt_id) (by simp)

lemma n67_c_Y_an (a : ℂ) (n : ℕ) : AnalyticAt ℂ (n67_c_Y a n) 0 :=
  (analyticAt_const.mul analyticAt_id).sub
    (Finset.analyticAt_fun_sum _ fun _ _ ↦ (n67_c_gc_an _).sub analyticAt_const)

lemma n67_c_Y_zero (a : ℂ) (n : ℕ) : n67_c_Y a n 0 = 0 := by
  simp [n67_c_Y, n67_c_gfun_zero]

lemma n67_c_Y_coeff (a : ℂ) (n k : ℕ) (hk : 1 ≤ k) :
    taylorCoeff (n67_c_Y a n) k = (if k = 1 then a else 0) -
      (∑ j ∈ Finset.range n, ((j : ℂ) + 1) ^ k) * (n67_c_g k / k.factorial) := by
  have hX : taylorSer (fun x : ℂ ↦ x) = PowerSeries.X := by simpa using taylorSer_id_pow 1
  have hF : ∀ j ∈ Finset.range n,
      AnalyticAt ℂ (fun t ↦ n67_c_gfun (((j : ℂ) + 1) * t) - Real.log 2) 0 :=
    fun j _ ↦ (n67_c_gc_an _).sub analyticAt_const
  rw [← coeff_taylorSer]
  unfold n67_c_Y
  have hL : AnalyticAt ℂ (fun t : ℂ ↦ a * t) 0 := by fun_prop
  rw [taylorSer_sub (f := fun t : ℂ ↦ a * t)
      (g := fun t ↦ ∑ j ∈ Finset.range n, (n67_c_gfun (((j : ℂ) + 1) * t) - Real.log 2)) hL
      (Finset.analyticAt_fun_sum _ hF),
    taylorSer_const_mul (f := fun x ↦ x) a analyticAt_id, hX, taylorSer_sum _ hF, map_sub,
    map_sum, show (PowerSeries.X : PowerSeries ℂ) = PowerSeries.X ^ 1 by simp,
    PowerSeries.coeff_C_mul_X_pow, Finset.sum_mul]
  congr 1
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [taylorSer_sub (n67_c_gc_an _) analyticAt_const, taylorSer_const, map_sub,
    PowerSeries.coeff_C_of_ne_zero (by omega : k ≠ 0), sub_zero, coeff_taylorSer,
    taylorCoeff_comp_const_mul n67_c_gfun_an, taylorCoeff, n67_c_g]

lemma n67_c_map_G (e : Polynomial ℂ) (n : ℕ) :
    PowerSeries.map (Polynomial.aeval ((n : ℂ) + 1 / 2)).toRingHom (n67_c_G e) =
      taylorSer (n67_c_Y (e.eval ((n : ℂ) + 1 / 2) - ((n : ℂ) ^ 2 + n)) n) := by
  ext k
  rw [PowerSeries.coeff_map, coeff_taylorSer, n67_c_G, PowerSeries.coeff_mk,
    AlgHom.toRingHom_eq_coe, RingHom.coe_coe, Polynomial.coe_aeval_eq_eval]
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · simp [n67_c_Gc, taylorCoeff, n67_c_Y_zero]
  · rw [n67_c_Gc_eval e n k hk, n67_c_Y_coeff _ n k hk]

lemma n67_c_tau_ev (a : ℂ) (n : ℕ) :
    (fun t ↦ cexp (a * t) / (2 * n43_poch t n)) =ᶠ[𝓝 0]
      fun t ↦ (2 ^ (n + 1))⁻¹ * cexp (n67_c_Y a n t) := by
  have hev : ∀ᶠ t in 𝓝 (0 : ℂ), ∀ j ∈ Finset.range n,
      1 + cexp (-(((j : ℂ) + 1) * t)) ∈ slitPlane := by
    rw [Filter.eventually_all_finset]
    intro j _
    have ht : Tendsto (fun t : ℂ ↦ ((j : ℂ) + 1) * t) (𝓝 0) (𝓝 0) := by
      have hc : Continuous fun t : ℂ ↦ ((j : ℂ) + 1) * t := by fun_prop
      exact hc.tendsto' 0 0 (by simp)
    exact (ht.eventually n67_c_ev).mono fun t h ↦ h.1
  filter_upwards [hev] with t ht
  have hne : ∀ j ∈ Finset.range n, 1 + cexp (-(((j : ℂ) + 1) * t)) ≠ 0 :=
    fun j hj ↦ slitPlane_ne_zero (ht j hj)
  have hP : n43_poch t n ≠ 0 := Finset.prod_ne_zero_iff.2 hne
  have h2 : cexp (Real.log 2) = 2 := by
    rw [← Complex.ofReal_exp, Real.exp_log (by norm_num)]; simp
  have hprod : ∏ j ∈ Finset.range n, cexp (n67_c_gfun (((j : ℂ) + 1) * t) - Real.log 2) =
      n43_poch t n / 2 ^ n := by
    rw [n43_poch, show (2 : ℂ) ^ n = ∏ _j ∈ Finset.range n, (2 : ℂ) by simp,
      ← Finset.prod_div_distrib]
    refine Finset.prod_congr rfl fun j hj ↦ ?_
    rw [Complex.exp_sub, n67_c_gfun, Complex.exp_log (hne j hj), h2]
  rw [n67_c_Y, Complex.exp_sub, Complex.exp_sum, hprod]
  field_simp
  ring

/-! ### The moment functional -/

lemma n67_c_exp_quarter : Real.exp (1 / 4) < 2 := by
  rw [← Real.lt_log_iff_exp_lt (by norm_num)]
  linarith [Real.log_two_gt_d9]

/-- `𝔼[σʲ] = ½·Σ_{n≥0} (−½)ⁿ·(n + ½)ʲ`. -/
lemma n67_c_mom_eq (j : ℕ) :
    n67_c_mom j = ∑' n : ℕ, (1 / 2 : ℂ) * (-1 / 2) ^ n * ((n : ℂ) + 1 / 2) ^ j := by
  set f : ℂ → ℂ := fun u ↦ cexp (u / 2) / (2 + cexp u)
  set σ : ℕ → ℂ → ℂ := fun n u ↦ (1 / 2 : ℂ) * (-1 / 2) ^ n * cexp (((n : ℂ) + 1 / 2) * u)
  have hr : (0 : ℝ) < 1 / 4 := by norm_num
  have hq := n67_c_exp_quarter
  have hσ : ∀ n, DifferentiableOn ℂ (σ n) (ball 0 (1 / 4)) := fun n ↦ by
    simp only [σ]; fun_prop
  set M : ℕ → ℝ := fun n ↦ 1 / 2 * Real.exp (1 / 8) * (Real.exp (1 / 4) / 2) ^ n
  have hM : ∀ n, ∀ u ∈ ball (0 : ℂ) (1 / 4), ‖σ n u‖ ≤ M n := by
    intro n u hu
    rw [mem_ball_zero_iff] at hu
    have hre : (((n : ℂ) + 1 / 2) * u).re ≤ (n + 1 / 2) * (1 / 4) := by
      have : ((n : ℂ) + 1 / 2) * u = (((n : ℝ) + 1 / 2 : ℝ) : ℂ) * u := by push_cast; ring
      rw [this, Complex.re_ofReal_mul]
      have := (Complex.re_le_norm u).trans hu.le
      gcongr
    have hn1 : ‖(1 / 2 : ℂ)‖ = 1 / 2 := by norm_num
    have hn2 : ‖(-1 / 2 : ℂ)‖ = 1 / 2 := by norm_num
    simp only [σ, M, norm_mul, norm_pow, Complex.norm_exp, hn1, hn2]
    have e1 : Real.exp ((n + 1 / 2) * (1 / 4)) = Real.exp (1 / 8) * Real.exp (1 / 4) ^ n := by
      rw [← Real.exp_nat_mul, ← Real.exp_add]; ring_nf
    have := Real.exp_le_exp.2 hre
    rw [e1] at this
    calc 1 / 2 * (1 / 2) ^ n * Real.exp (((n : ℂ) + 1 / 2) * u).re
        ≤ 1 / 2 * (1 / 2) ^ n * (Real.exp (1 / 8) * Real.exp (1 / 4) ^ n) := by gcongr
      _ = 1 / 2 * Real.exp (1 / 8) * (Real.exp (1 / 4) / 2) ^ n := by
          rw [div_pow, div_pow, one_pow]; field_simp
  have hs : Summable M :=
    (summable_geometric_of_lt_one (by positivity) (by linarith)).mul_left _
  have heq : f =ᶠ[𝓝 0] fun u ↦ ∑' n, σ n u := by
    filter_upwards [ball_mem_nhds (0 : ℂ) hr] with u hu
    rw [mem_ball_zero_iff] at hu
    have hn : ‖-cexp u / 2‖ < 1 := by
      rw [norm_div, norm_neg, Complex.norm_exp]
      have := Real.exp_le_exp.2 ((Complex.re_le_norm u).trans hu.le)
      norm_num; linarith
    have hs : ∀ n, σ n u = (1 / 2 * cexp (u / 2)) * (-cexp u / 2) ^ n := fun n ↦ by
      simp only [σ]
      rw [show ((n : ℂ) + 1 / 2) * u = u / 2 + n * u by ring, Complex.exp_add,
        Complex.exp_nat_mul]
      ring
    simp only [hs, tsum_mul_left, tsum_geometric_of_norm_lt_one hn, f]
    have h2 : 2 + cexp u ≠ 0 := by
      intro h
      have : ‖cexp u‖ = 2 := by rw [show cexp u = -2 by linear_combination h]; simp
      rw [norm_div, norm_neg, this] at hn; norm_num at hn
    rw [show (1 : ℂ) - -cexp u / 2 = (2 + cexp u) / 2 by ring, inv_div]
    field_simp
  have hT := taylorCoeff_tsum hr hσ hM hs j
  have hc : ∀ n, taylorCoeff (σ n) j = (1 / 2 : ℂ) * (-1 / 2) ^ n *
      (((n : ℂ) + 1 / 2) ^ j / j.factorial) := fun n ↦ by
    have hg : AnalyticAt ℂ (fun u : ℂ ↦ cexp (((n : ℂ) + 1 / 2) * u)) 0 := by fun_prop
    rw [← coeff_taylorSer]
    simp only [σ]
    rw [taylorSer_const_mul _ hg, PowerSeries.coeff_C_mul, coeff_taylorSer,
      taylorCoeff_cexp_const_mul]
  have hj : (j.factorial : ℂ) ≠ 0 := by exact_mod_cast j.factorial_ne_zero
  have hfj : iteratedDeriv j f 0 = j.factorial * taylorCoeff f j := by
    unfold taylorCoeff; field_simp
  have hcg : taylorCoeff f j = taylorCoeff (fun u ↦ ∑' n, σ n u) j := by
    rw [← coeff_taylorSer, ← coeff_taylorSer, taylorSer_congr heq]
  rw [n67_c_mom, hfj, hcg, hT, ← tsum_mul_left]
  refine tsum_congr fun n ↦ ?_
  rw [hc]
  field_simp

lemma n67_c_summ (j : ℕ) :
    Summable fun n : ℕ ↦ (1 / 2 : ℂ) * (-1 / 2) ^ n * ((n : ℂ) + 1 / 2) ^ j := by
  have hg : Summable fun n : ℕ ↦ 2 * (((n + 1 : ℕ) : ℝ) ^ j * (1 / 2) ^ (n + 1)) :=
    ((summable_nat_add_iff 1).2 (summable_pow_mul_geometric_of_norm_lt_one j
      (r := (1 / 2 : ℝ)) (by norm_num))).mul_left 2
  refine Summable.of_norm_bounded hg fun n ↦ ?_
  have h1 : ‖(n : ℂ) + 1 / 2‖ = (n : ℝ) + 1 / 2 := by
    rw [show (n : ℂ) + 1 / 2 = (((n : ℝ) + 1 / 2 : ℝ) : ℂ) by push_cast; ring, Complex.norm_real,
      Real.norm_of_nonneg (by positivity)]
  have h2 : ‖(1 / 2 : ℂ)‖ = 1 / 2 := by norm_num
  have h3 : ‖(-1 / 2 : ℂ)‖ = 1 / 2 := by norm_num
  rw [norm_mul, norm_mul, norm_pow, norm_pow, h1, h2, h3]
  have : ((n : ℝ) + 1 / 2) ^ j ≤ ((n : ℝ) + 1) ^ j :=
    pow_le_pow_left₀ (by positivity) (by linarith) j
  have hp : (0 : ℝ) < (1 / 2) ^ n := by positivity
  have h4 : (1 / 2 : ℝ) * (1 / 2) ^ n * ((n : ℝ) + 1 / 2) ^ j ≤
      (1 / 2) ^ n * ((n : ℝ) + 1) ^ j := by
    have := mul_le_mul_of_nonneg_left this hp.le
    have h0 : 0 ≤ (1 / 2 : ℝ) ^ n * ((n : ℝ) + 1 / 2) ^ j := by positivity
    linarith
  have e : 2 * (((n : ℝ) + 1) ^ j * (1 / 2) ^ (n + 1)) = (1 / 2) ^ n * ((n : ℝ) + 1) ^ j := by
    ring
  push_cast
  linarith

/-- `𝔼[p] = ½·Σ_{n≥0} (−½)ⁿ·p(n + ½)`: the moment functional evaluates at `σ = n + ½`. -/
theorem n67_c_E_eq (p : Polynomial ℂ) :
    n67_c_E p = ∑' n : ℕ, (1 / 2 : ℂ) * (-1 / 2) ^ n * p.eval ((n : ℂ) + 1 / 2) := by
  simp only [n67_c_E, Polynomial.sum_def, Polynomial.eval_eq_sum, n67_c_mom_eq]
  simp_rw [← tsum_mul_left, Finset.mul_sum]
  rw [← Summable.tsum_finsetSum fun j _ ↦ (n67_c_summ j).mul_left (p.coeff j)]
  exact tsum_congr fun n ↦ Finset.sum_congr rfl fun j _ ↦ by ring

/-- If `fₙ(t) = 2^{−n−1}·e^{Y(t)}` near `0`, with `Y` the exponent at `σ = n + ½`, then
`𝔼[[tᵏ] exp(G)] = Σ_{n≥0} (−1)ⁿ·[tᵏ]fₙ`. -/
theorem n67_c_core (e : Polynomial ℂ) (f : ℕ → ℂ → ℂ)
    (hf : ∀ n : ℕ, f n =ᶠ[𝓝 0] fun t ↦ (2 ^ (n + 1))⁻¹ *
      cexp (n67_c_Y (e.eval ((n : ℂ) + 1 / 2) - ((n : ℂ) ^ 2 + n)) n t)) (k : ℕ) :
    n67_c_E (PowerSeries.coeff k (fexp (n67_c_G e))) =
      ∑' n : ℕ, (-1) ^ n * taylorCoeff (f n) k := by
  rw [n67_c_E_eq]
  refine tsum_congr fun n ↦ ?_
  set c : ℂ := (n : ℂ) + 1 / 2
  set Y := n67_c_Y (e.eval c - ((n : ℂ) ^ 2 + n)) n
  have h1 : (PowerSeries.coeff k (fexp (n67_c_G e))).eval c =
      taylorCoeff (fun t ↦ cexp (Y t)) k := by
    have h := congrArg (PowerSeries.coeff k) (map_fexp (Polynomial.aeval c) (n67_c_G e))
    rw [PowerSeries.coeff_map, n67_c_map_G,
      ← taylorSer_cexp_comp (n67_c_Y_an _ _) (n67_c_Y_zero _ _), coeff_taylorSer] at h
    simpa only [AlgHom.toRingHom_eq_coe, RingHom.coe_coe, Polynomial.coe_aeval_eq_eval] using h
  have h2 : taylorCoeff (f n) k = (2 ^ (n + 1))⁻¹ * taylorCoeff (fun t ↦ cexp (Y t)) k := by
    have hA : AnalyticAt ℂ (fun t ↦ cexp (Y t)) 0 := (n67_c_Y_an _ _).cexp
    rw [← coeff_taylorSer, taylorSer_congr (hf n)]
    change PowerSeries.coeff k (taylorSer fun t ↦ (2 ^ (n + 1))⁻¹ * cexp (Y t)) = _
    rw [taylorSer_const_mul (f := fun t ↦ cexp (Y t)) _ hA, PowerSeries.coeff_C_mul,
      coeff_taylorSer]
  rw [h1, h2, div_pow, pow_succ]
  field_simp

/-- **`ãₖ` is the `k`-th coefficient of `Φ`** (v13 §1; v17 Theorem 4, last claim):
`Σ_{n≥0} (−1)ⁿ[tᵏ]τₙ = 𝔼[[tᵏ] exp(t/8 − tσ²/2 − Σ_{j≥2} [Bⱼ(1) − Bⱼ(½ − σ)]·g^{(j−1)}(0)·
t^{j−1}/j!)]` for every `k` (the `ψ₁*` coefficients). -/
theorem n67_c_a_eq (k : ℕ) : n62_s_a k = n67_c_phi k := by
  rw [n67_c_phi, n67_c_core 0 n43_tau ?_ k]
  · rfl
  intro n
  refine EventuallyEq.trans (Eventually.of_forall fun t ↦ ?_) (n67_c_tau_ev _ n)
  simp only [n43_tau, Polynomial.eval_zero]
  ring_nf

/-- **`ã⁰ₖ` is the `k`-th coefficient of `Φ` for `ψ₀*`** (v13 §1, extra term `t·(σ − ½)` in the
exponent): `Σ_{n≥0} (−1)ⁿ[tᵏ]τ⁰ₙ = n67_c_phi0 k`. -/
theorem n67_c_a0_eq (k : ℕ) : n62_s_a0 k = n67_c_phi0 k := by
  rw [n67_c_phi0, n67_c_core _ n43_tau0 ?_ k]
  · rfl
  intro n
  refine EventuallyEq.trans (Eventually.of_forall fun t ↦ ?_) (n67_c_tau_ev _ n)
  simp only [n43_tau0, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C]
  ring_nf

end MockTheta.N67
