module

public import MockTheta.LemmaP192a
public import Mathlib.RingTheory.PowerSeries.Basic
public import Mathlib.Analysis.SpecialFunctions.Complex.Analytic
import Mathlib.Tactic

/-!
# v190: the recipe (R) for the coefficients `a_j`, `b_j`

The coefficients `aP j = lapCoef/c₀` (Lemma P192 (b)) and `bP j` (Lemma P192 (a)) are the
formal Gaussian integrals of Lemma P190, defined through the Taylor coefficients of the phase and
of the amplitude at the saddle. Here they are identified with the recipe (R) of v190 §3: the
coefficient of `τ^j` in `⟨e^{S(X, τ)}⟩`, whose coefficients are polynomials in
`y₀ = w₀/(1 − w₀)` (`Li_{−n}(w₀) = p_n(y₀)`), at `y₀ = φ` and `y₀ = e^{2πi/3}`.

The tool is the Taylor map `f ↦ Σ_p f^{(p)}(0)/p!·X^p` into `ℂ⟦X⟧`, which is multiplicative on
functions analytic at `0` (Leibniz) and sends `exp ∘ g` to `e^{g(0)}·eRec`.
-/

@[expose] public section

open Complex Real Filter Topology PowerSeries
open scoped fwdDiff

noncomputable section

namespace MockTheta.V190

/-! ### The Taylor map -/

/-- The Taylor series at `0`, `Σ_p f^{(p)}(0)/p!·X^p`. -/
def tay (f : ℂ → ℂ) : ℂ⟦X⟧ := PowerSeries.mk (tcoef f)

lemma coeff_tay (f : ℂ → ℂ) (p : ℕ) : coeff p (tay f) = iteratedDeriv p f 0 / p.factorial := by
  simp [tay, tcoef]

lemma tay_congr {f g : ℂ → ℂ} (h : f =ᶠ[𝓝 0] g) : tay f = tay g := by
  ext p; rw [coeff_tay, coeff_tay, h.iteratedDeriv_eq]

lemma tay_add {f g : ℂ → ℂ} (hf : AnalyticAt ℂ f 0) (hg : AnalyticAt ℂ g 0) :
    tay (fun x ↦ f x + g x) = tay f + tay g := by
  ext p
  rw [map_add, coeff_tay, coeff_tay, coeff_tay, iteratedDeriv_fun_add hf.contDiffAt hg.contDiffAt]
  ring

lemma tay_const_mul (c : ℂ) (f : ℂ → ℂ) : tay (fun x ↦ c * f x) = C c * tay f := by
  ext p
  rw [coeff_C_mul, coeff_tay, coeff_tay, iteratedDeriv_const_mul_field]
  ring

lemma tay_const (c : ℂ) : tay (fun _ ↦ c) = C c := by
  ext p
  rw [coeff_tay, coeff_C]
  rcases p with _ | p
  · simp
  · simp [iteratedDeriv_const]

lemma tay_mul {f g : ℂ → ℂ} (hf : AnalyticAt ℂ f 0) (hg : AnalyticAt ℂ g 0) :
    tay (fun x ↦ f x * g x) = tay f * tay g := by
  ext n
  rw [coeff_mul, coeff_tay, iteratedDeriv_fun_mul hf.contDiffAt hg.contDiffAt,
    Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun i j ↦ coeff i (tay f) * coeff j (tay g)),
    Finset.sum_div]
  refine Finset.sum_congr rfl fun i hi ↦ ?_
  have hi' := Finset.mem_range.1 hi
  rw [coeff_tay, coeff_tay]
  have hc : (n.choose i : ℂ) * (i.factorial : ℂ) * ((n - i).factorial : ℂ) = n.factorial := by
    exact_mod_cast Nat.choose_mul_factorial_mul_factorial (by omega)
  have h1 : (i.factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.2 (Nat.factorial_ne_zero _)
  have h2 : ((n - i).factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.2 (Nat.factorial_ne_zero _)
  have hn : (n.factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.2 (Nat.factorial_ne_zero _)
  rw [div_mul_div_comm, div_eq_div_iff hn (mul_ne_zero h1 h2)]
  linear_combination (iteratedDeriv i f 0 * iteratedDeriv (n - i) g 0) * hc

lemma tay_pow {f : ℂ → ℂ} (hf : AnalyticAt ℂ f 0) (l : ℕ) :
    tay (fun x ↦ f x ^ l) = tay f ^ l := by
  induction l with
  | zero => simpa using tay_const 1
  | succ l ih =>
    simp only [pow_succ]
    rw [tay_mul (f := fun x ↦ f x ^ l) (by fun_prop) hf, ih]

lemma tay_sum {ι : Type*} (s : Finset ι) {f : ι → ℂ → ℂ} (hf : ∀ i ∈ s, AnalyticAt ℂ (f i) 0) :
    tay (fun x ↦ ∑ i ∈ s, f i x) = ∑ i ∈ s, tay (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using tay_const 0
  | insert a s ha ih =>
    simp only [Finset.sum_insert ha]
    rw [tay_add (hf a (Finset.mem_insert_self a s))
      (Finset.analyticAt_fun_sum _ fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)),
      ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)]

/-! ### The exponential -/

/-- The power series `exp(Σ_{m≥1} q_mX^m)` in a commutative `ℂ`-algebra: the recursion of `eRec`. -/
def eRecA {R : Type*} [CommRing R] [Algebra ℂ R] (q : ℕ → R) : ℕ → R
  | 0 => 1
  | n + 1 => ((n : ℂ) + 1)⁻¹ • ∑ i : Fin (n + 1), (((i : ℕ) : ℂ) + 1) • (q ((i : ℕ) + 1) *
      eRecA q (n - i))
termination_by n => n
decreasing_by omega

lemma eRecA_zero {R : Type*} [CommRing R] [Algebra ℂ R] (q : ℕ → R) : eRecA q 0 = 1 := by
  rw [eRecA]

lemma eRecA_succ {R : Type*} [CommRing R] [Algebra ℂ R] (q : ℕ → R) (n : ℕ) :
    eRecA q (n + 1) = ((n : ℂ) + 1)⁻¹ • ∑ i ∈ Finset.range (n + 1),
      ((i : ℂ) + 1) • (q (i + 1) * eRecA q (n - i)) := by
  rw [eRecA, Fin.sum_univ_eq_sum_range (fun i ↦ ((i : ℂ) + 1) • (q (i + 1) * eRecA q (n - i)))]

lemma eRecA_complex (q : ℕ → ℂ) (n : ℕ) : eRecA q n = eRec q n := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    rcases n with _ | n
    · rw [eRecA_zero, eRec_zero]
    · rw [eRecA_succ, eRec_succ, smul_eq_mul, div_eq_inv_mul]
      congr 1
      refine Finset.sum_congr rfl fun i hi ↦ ?_
      rw [smul_eq_mul, ih (n - i) (by have := Finset.mem_range.1 hi; omega)]
      ring

/-- `exp(f)` has the Taylor series `e^{f(0)}·exp(Σ_{m≥1} f_mX^m)`. -/
def expS (s : ℂ⟦X⟧) : ℂ⟦X⟧ := PowerSeries.mk (eRec fun m ↦ if m = 0 then 0 else coeff m s)

lemma iteratedDeriv_cexp {f : ℂ → ℂ} (hf : AnalyticAt ℂ f 0) (n : ℕ) :
    iteratedDeriv n (fun x ↦ cexp (f x)) 0 = n.factorial * (cexp (f 0) *
      eRec (fun m ↦ if m = 0 then 0 else iteratedDeriv m f 0 / m.factorial) n) := by
  set q : ℕ → ℂ := fun m ↦ if m = 0 then 0 else iteratedDeriv m f 0 / m.factorial
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    rcases n with _ | n
    · simp [eRec_zero]
    · have hd : deriv (fun x ↦ cexp (f x)) =ᶠ[𝓝 0] fun x ↦ deriv f x * cexp (f x) := by
        filter_upwards [hf.eventually_analyticAt] with x hx
        rw [(hx.differentiableAt.hasDerivAt.cexp).deriv]; ring
      have hdf : AnalyticAt ℂ (deriv f) 0 := hf.deriv
      have hef : AnalyticAt ℂ (fun x ↦ cexp (f x)) 0 := by fun_prop
      rw [iteratedDeriv_succ', hd.iteratedDeriv_eq, iteratedDeriv_fun_mul hdf.contDiffAt
        hef.contDiffAt]
      have hterm : ∀ i ∈ Finset.range (n + 1), (n.choose i : ℂ) * iteratedDeriv i (deriv f) 0 *
          iteratedDeriv (n - i) (fun x ↦ cexp (f x)) 0 =
          n.factorial * cexp (f 0) * (((i : ℂ) + 1) * q (i + 1) * eRec q (n - i)) := fun i hi ↦ by
        have hi' := Finset.mem_range.1 hi
        rw [← iteratedDeriv_succ', ih (n - i) (by omega)]
        have hc : (n.choose i : ℂ) * (i.factorial : ℂ) * ((n - i).factorial : ℂ) = n.factorial := by
          exact_mod_cast Nat.choose_mul_factorial_mul_factorial (by omega)
        have hq : q (i + 1) = iteratedDeriv (i + 1) f 0 / ((i + 1).factorial : ℂ) := by
          simp [q]
        have h1 : (i.factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.2 (Nat.factorial_ne_zero _)
        rw [hq, Nat.factorial_succ]
        push_cast
        field_simp
        linear_combination iteratedDeriv (i + 1) f 0 * eRec q (n - i) * hc
      rw [Finset.sum_congr rfl hterm, ← Finset.mul_sum, eRec_succ, Nat.factorial_succ]
      push_cast
      field_simp

lemma tay_exp {f : ℂ → ℂ} (hf : AnalyticAt ℂ f 0) :
    tay (fun x ↦ cexp (f x)) = C (cexp (f 0)) * expS (tay f) := by
  ext n
  rw [coeff_tay, iteratedDeriv_cexp hf, coeff_C_mul, expS, coeff_mk]
  have hn : (n.factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.2 (Nat.factorial_ne_zero _)
  rw [mul_div_cancel_left₀ _ hn]
  congr 2
  funext m
  rw [coeff_tay]

/-! ### `Li_{−n}` as a polynomial in `y = z/(1 − z)` -/

lemma fwdDiff_iter_shift (g : ℂ → ℂ) (n : ℕ) (x : ℂ) :
    Δ_[1]^[n] (fun y ↦ g (y + 1)) x = Δ_[1]^[n] g (x + 1) := by
  rw [fwdDiff_iter_eq_sum_shift, fwdDiff_iter_eq_sum_shift]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [add_right_comm]

/-- `Δ^{i+1}(y·g)(x) = x·Δ^{i+1}g(x) + (i + 1)·Δ^i g(x + 1)`. -/
lemma fwdDiff_iter_mul_id (i : ℕ) : ∀ (g : ℂ → ℂ) (x : ℂ),
    Δ_[1]^[i + 1] (fun y ↦ y * g y) x = x * Δ_[1]^[i + 1] g x + (i + 1) * Δ_[1]^[i] g (x + 1) := by
  have hΔ : ∀ g : ℂ → ℂ, Δ_[1] (fun y ↦ y * g y) =
      (fun y ↦ y * Δ_[1] g y) + (fun y ↦ g (y + 1)) := fun g ↦ by
    funext y; simp only [fwdDiff, Pi.add_apply]; ring
  induction i with
  | zero =>
    intro g x
    rw [Function.iterate_one, hΔ, Pi.add_apply, Function.iterate_zero, id_eq]
    push_cast; ring
  | succ i ih =>
    intro g x
    rw [Function.iterate_succ_apply, hΔ, fwdDiff_iter_add, Pi.add_apply, ih,
      fwdDiff_iter_shift, ← Function.iterate_succ_apply, ← Function.iterate_succ_apply]
    push_cast; ring

/-- `d(n, i) = Δ^i(xⁿ)(1)`. -/
def dN (n i : ℕ) : ℂ := DN i (fun x ↦ x ^ n) 1

lemma dN_eq (n i : ℕ) : dN n i = Δ_[1]^[i] (fun x : ℂ ↦ x ^ n) 1 := by
  rw [dN, fwdDiff_iter_eq_DN]

lemma dN_zero_right (n : ℕ) : dN n 0 = 1 := by simp [dN, DN]

lemma dN_eq_zero {n i : ℕ} (h : n < i) : dN n i = 0 := DN_pow_eq_zero h 1

lemma dN_succ (n i : ℕ) : dN (n + 1) (i + 1) = (i + 2) * dN n (i + 1) + (i + 1) * dN n i := by
  have h1 := fwdDiff_iter_mul_id i (fun x : ℂ ↦ x ^ n) 1
  have h2 : Δ_[1]^[i + 1] (fun x : ℂ ↦ x ^ n) 1 =
      Δ_[1]^[i] (fun x : ℂ ↦ x ^ n) (1 + 1) - Δ_[1]^[i] (fun x : ℂ ↦ x ^ n) 1 := by
    rw [Function.iterate_succ_apply']; rfl
  simp only [← pow_succ'] at h1
  rw [dN_eq, dN_eq, dN_eq, h1, h2]
  ring

/-- `p_n(y) = Σ_{i≤n} d(n, i)·y^{i+1}`: `Li_{−n}(z) = p_n(z/(1 − z))`. -/
def pN (n : ℕ) (y : ℂ) : ℂ := ∑ i ∈ Finset.range (n + 1), dN n i * y ^ (i + 1)

lemma Lneg_eq_pN (n : ℕ) (z : ℂ) : Lneg n z = pN n (z / (1 - z)) := by
  simp only [Lneg, pN, dN]
  exact Finset.sum_congr rfl fun i _ ↦ mul_comm _ _

/-- `p_n′(y)`. -/
def pN' (n : ℕ) (y : ℂ) : ℂ := ∑ i ∈ Finset.range (n + 1), dN n i * ((i + 1) * y ^ i)

lemma hasDerivAt_pN (n : ℕ) (y : ℂ) : HasDerivAt (pN n) (pN' n y) y := by
  unfold pN pN'
  refine HasDerivAt.fun_sum fun i _ ↦ ?_
  have := (hasDerivAt_pow (i + 1) y).const_mul (dN n i)
  convert this using 2; push_cast; ring

/-- `p_{n+1} = y(1 + y)·p_n′`. -/
lemma pN_succ (n : ℕ) (y : ℂ) : pN (n + 1) y = y * (1 + y) * pN' n y := by
  have hz : dN n (n + 1) = 0 := dN_eq_zero (by omega)
  have hL : pN (n + 1) y = y + ∑ i ∈ Finset.range (n + 1),
      (((i : ℂ) + 2) * dN n (i + 1) + ((i : ℂ) + 1) * dN n i) * y ^ (i + 2) := by
    rw [pN, Finset.sum_range_succ', dN_zero_right]
    simp only [dN_succ]
    ring
  have hA : ∑ i ∈ Finset.range (n + 1), dN n i * (((i : ℂ) + 1) * y ^ (i + 1)) =
      y + ∑ i ∈ Finset.range (n + 1), dN n (i + 1) * (((i : ℂ) + 2) * y ^ (i + 2)) := by
    have : ∑ i ∈ Finset.range (n + 1), dN n i * (((i : ℂ) + 1) * y ^ (i + 1)) =
        ∑ i ∈ Finset.range (n + 2), dN n i * (((i : ℂ) + 1) * y ^ (i + 1)) := by
      rw [Finset.sum_range_succ (n := n + 1), hz, zero_mul, add_zero]
    rw [this, Finset.sum_range_succ', dN_zero_right]
    push_cast
    rw [add_comm]
    congr 1
    · ring
    · exact Finset.sum_congr rfl fun i _ ↦ by ring
  have hR : y * (1 + y) * pN' n y =
      ∑ i ∈ Finset.range (n + 1), dN n i * (((i : ℂ) + 1) * y ^ (i + 1)) +
        ∑ i ∈ Finset.range (n + 1), dN n i * (((i : ℂ) + 1) * y ^ (i + 2)) := by
    rw [pN', Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _ ↦ by ring
  rw [hL, hR, hA, add_assoc, ← Finset.sum_add_distrib]
  congr 1
  exact Finset.sum_congr rfl fun i _ ↦ by ring

/-! ### `x ↦ Li_{−n}(w₀e^{ix})` -/

/-- `Li_{−n}(w₀e^{ix})`. -/
def Lw (w0 : ℂ) (n : ℕ) (x : ℂ) : ℂ := Lneg n (w0 * cexp (I * x))

lemma hasDerivAt_Lw (w0 : ℂ) (n : ℕ) {x : ℂ} (hx : w0 * cexp (I * x) ≠ 1) :
    HasDerivAt (Lw w0 n) (I * Lw w0 (n + 1) x) x := by
  have h1 : (1 : ℂ) - w0 * cexp (I * x) ≠ 0 := sub_ne_zero.2 (Ne.symm hx)
  have hz : HasDerivAt (fun x ↦ w0 * cexp (I * x)) (I * (w0 * cexp (I * x))) x := by
    have := ((hasDerivAt_id' x).const_mul I).cexp.const_mul w0
    convert this using 1; ring
  have hy : HasDerivAt (fun x ↦ w0 * cexp (I * x) / (1 - w0 * cexp (I * x)))
      (I * (w0 * cexp (I * x)) / (1 - w0 * cexp (I * x)) ^ 2) x := by
    have := hz.fun_div (hz.const_sub 1) h1
    convert this using 1; field_simp; ring
  have h := (hasDerivAt_pN n (w0 * cexp (I * x) / (1 - w0 * cexp (I * x)))).comp x hy
  have he : Lw w0 n = pN n ∘ fun x ↦ w0 * cexp (I * x) / (1 - w0 * cexp (I * x)) := by
    funext y; simp [Lw, Lneg_eq_pN]
  rw [he]
  convert h using 1
  rw [Lw, Lneg_eq_pN, pN_succ]
  field_simp
  ring

lemma isOpen_Lw (w0 : ℂ) : IsOpen {x : ℂ | w0 * cexp (I * x) ≠ 1} :=
  isOpen_ne_fun (by fun_prop) continuous_const

lemma iteratedDeriv_Lw (w0 : ℂ) (m : ℕ) : ∀ n : ℕ, Set.EqOn (iteratedDeriv m (Lw w0 n))
    (fun x ↦ I ^ m * Lw w0 (n + m) x) {x : ℂ | w0 * cexp (I * x) ≠ 1} := by
  induction m with
  | zero => intro n x _; simp
  | succ m ih =>
    intro n x hx
    have hd : Set.EqOn (deriv (Lw w0 n)) (fun x ↦ I * Lw w0 (n + 1) x)
        {x : ℂ | w0 * cexp (I * x) ≠ 1} := fun y hy ↦ (hasDerivAt_Lw w0 n hy).deriv
    rw [iteratedDeriv_succ', hd.iteratedDeriv_of_isOpen (isOpen_Lw w0) m hx,
      iteratedDeriv_const_mul_field, ih (n + 1) hx]
    simp only
    rw [show n + 1 + m = n + (m + 1) by ring, pow_succ]
    ring

lemma analyticAt_Lw {w0 : ℂ} (hw : w0 ≠ 1) (n : ℕ) : AnalyticAt ℂ (Lw w0 n) 0 := by
  have h0 : (0 : ℂ) ∈ {x : ℂ | w0 * cexp (I * x) ≠ 1} := by simpa using hw
  refine DifferentiableOn.analyticAt (fun x hx ↦ (hasDerivAt_Lw w0 n hx).differentiableAt
    |>.differentiableWithinAt) ((isOpen_Lw w0).mem_nhds h0)

/-- The Taylor series `Σ_p i^p·Li_{−n−p}(w₀)·X^p/p!`. -/
def LS (w0 : ℂ) (n : ℕ) : ℂ⟦X⟧ := PowerSeries.mk fun p ↦ Lneg (n + p) w0 / p.factorial

lemma tay_Lw {w0 : ℂ} (hw : w0 ≠ 1) (n : ℕ) : tay (Lw w0 n) = rescale I (LS w0 n) := by
  ext p
  have h0 : (0 : ℂ) ∈ {x : ℂ | w0 * cexp (I * x) ≠ 1} := by simpa using hw
  rw [coeff_tay, iteratedDeriv_Lw w0 p n h0, coeff_rescale, LS, coeff_mk]
  simp [Lw]
  ring

/-- `coeff (p + 1) (tay f) = coeff p (tay f′)/(p + 1)`. -/
lemma coeff_tay_succ (f : ℂ → ℂ) (p : ℕ) :
    coeff (p + 1) (tay f) = coeff p (tay (deriv f)) / ((p : ℂ) + 1) := by
  rw [coeff_tay, coeff_tay, iteratedDeriv_succ', Nat.factorial_succ]
  push_cast
  have : (p.factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.2 (Nat.factorial_ne_zero _)
  field_simp

/-! ### `eRec` under the Taylor map and under rescaling -/

lemma analyticAt_eRec {Q : ℕ → ℂ → ℂ} (hQ : ∀ m, AnalyticAt ℂ (Q m) 0) (k : ℕ) :
    AnalyticAt ℂ (fun x ↦ eRec (fun m ↦ Q m x) k) 0 := by
  induction k using Nat.strong_induction_on with
  | _ k ih =>
    rcases k with _ | k
    · simp only [eRec_zero]; fun_prop
    · simp only [eRec_succ]
      apply AnalyticAt.div_const
      apply Finset.analyticAt_fun_sum
      intro i hi
      have := ih (k - i) (by have := Finset.mem_range.1 hi; omega)
      have := hQ (i + 1)
      fun_prop

lemma tay_eRec {Q : ℕ → ℂ → ℂ} (hQ : ∀ m, AnalyticAt ℂ (Q m) 0) (k : ℕ) :
    tay (fun x ↦ eRec (fun m ↦ Q m x) k) = eRecA (fun m ↦ tay (Q m)) k := by
  induction k using Nat.strong_induction_on with
  | _ k ih =>
    rcases k with _ | k
    · simp only [eRec_zero, eRecA_zero]; simpa using tay_const 1
    · simp only [eRec_succ, eRecA_succ, div_eq_inv_mul]
      rw [tay_const_mul, tay_sum (Finset.range (k + 1)) fun i hi ↦ by
        have := analyticAt_eRec hQ (k - i); have := hQ (i + 1); fun_prop]
      rw [smul_eq_C_mul]
      congr 1
      refine Finset.sum_congr rfl fun i hi ↦ ?_
      have hi' := Finset.mem_range.1 hi
      rw [show (fun x ↦ ((i : ℂ) + 1) * Q (i + 1) x * eRec (fun m ↦ Q m x) (k - i)) =
        fun x ↦ ((i : ℂ) + 1) * (Q (i + 1) x * eRec (fun m ↦ Q m x) (k - i)) by
          funext x; ring, tay_const_mul, tay_mul (hQ _) (analyticAt_eRec hQ _),
        ih (k - i) (by omega), smul_eq_C_mul]

lemma rescale_C' (c a : ℂ) : rescale c (C a) = C a := by
  ext n; rw [coeff_rescale, coeff_C]; split_ifs with h <;> simp [h]

lemma rescale_eRecA (c : ℂ) (q : ℕ → ℂ⟦X⟧) (k : ℕ) :
    rescale c (eRecA q k) = eRecA (fun m ↦ rescale c (q m)) k := by
  induction k using Nat.strong_induction_on with
  | _ k ih =>
    rcases k with _ | k
    · simp [eRecA_zero]
    · rw [eRecA_succ, eRecA_succ, smul_eq_C_mul, map_mul, rescale_C', map_sum, smul_eq_C_mul]
      congr 1
      refine Finset.sum_congr rfl fun i hi ↦ ?_
      rw [smul_eq_C_mul, smul_eq_C_mul, map_mul, map_mul, rescale_C', ih (k - i)
        (by have := Finset.mem_range.1 hi; omega)]

lemma eRec_scale (c : ℂ) (q : ℕ → ℂ) (n : ℕ) :
    eRec (fun m ↦ c ^ m * q m) n = c ^ n * eRec q n := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    rcases n with _ | n
    · simp [eRec_zero]
    · rw [eRec_succ, eRec_succ, mul_div_assoc', Finset.mul_sum]
      congr 1
      refine Finset.sum_congr rfl fun i hi ↦ ?_
      have hi' := Finset.mem_range.1 hi
      rw [ih (n - i) (by omega), show n + 1 = (i + 1) + (n - i) by omega, pow_add]
      ring

lemma expS_rescale (c : ℂ) (s : ℂ⟦X⟧) : expS (rescale c s) = rescale c (expS s) := by
  ext n
  rw [expS, expS, coeff_mk, coeff_rescale, coeff_mk, ← eRec_scale]
  congr 1
  funext m
  split_ifs with h
  · subst h; simp
  · rw [coeff_rescale]

/-! ### The recipe (R) -/

/-- `Σ_p Li_{−n−p}(w₀)·X^p/p!` with `Li_{−k}(w₀) = p_k(y₀)`. -/
def PS (y0 : ℂ) (n : ℕ) : ℂ⟦X⟧ := PowerSeries.mk fun p ↦ pN (n + p) y0 / p.factorial

/-- The phase `χ(X) = Σ_{m≥3} ½·Li_{2−m}(w₀)·X^m/m!`. -/
def chiR (y0 : ℂ) : ℂ⟦X⟧ :=
  PowerSeries.mk fun m ↦ if m < 3 then 0 else pN (m - 2) y0 / (2 * m.factorial)

/-- The exponent of the amplitude at `τ⁰`, `X/2 + ½·Σ_{m≥1} Li_{1−m}(w₀)·X^m/m!`. -/
def a0R (y0 : ℂ) : ℂ⟦X⟧ :=
  PowerSeries.mk fun m ↦ if m = 0 then 0 else ((if m = 1 then 1 else 0) + pN (m - 1) y0) /
    (2 * m.factorial)

/-- The coefficient of `τ^m` in
`τ/8 + Σ_{k≥1} B_{2k}(2τ)^{2k−1}/(2k)!·Σ_p Li_{2−2k−p}(w₀)X^p/p!`. -/
def qR (y0 : ℂ) (m : ℕ) : ℂ⟦X⟧ :=
  C (if m = 1 then 1 / 8 else 0) +
    if m % 2 = 1 then C (bc ((m + 1) / 2) * 2 ^ m) * PS y0 (m - 1) else 0

/-- The coefficient of `τ^k` of the amplitude `exp(a₀(X) + Σ_m q_m(X)τ^m)`. -/
def ampR (y0 : ℂ) (k : ℕ) : ℂ⟦X⟧ := expS (a0R y0) * eRecA (qR y0) k

/-- `Φ″ = −1 − y₀/2`. -/
def PhiPP (y0 : ℂ) : ℂ := -1 - y0 / 2

/-- **The recipe (R)** (v190 §3): `c_j(y₀)` is the coefficient of `τ^j` in `⟨e^{S(X, τ)}⟩`,
`e^{S} = e^{χ(X)/τ}·Σ_k ampR_k(X)τ^k`, `⟨X^{2m}⟩ = (2m − 1)!!·(τ/Φ″)^m`, `⟨X^{2m+1}⟩ = 0`: the
sum over `l, k, m` with `m + k − l = j` of `[X^{2m}](χ^l·ampR_k)/l!·(2m − 1)!!/Φ″^m` (the other
terms vanish, as `χ^l` starts at `X^{3l}`). -/
def cR (y0 : ℂ) (j : ℕ) : ℂ :=
  ∑ x ∈ lapIdx j, coeff (2 * x.2.2) (chiR y0 ^ x.2.1 * ampR y0 x.1) / x.2.1.factorial *
    ((2 * x.2.2 - 1).doubleFactorial : ℂ) / PhiPP y0 ^ x.2.2

/-- The formal Gaussian integral of Lemma P190 is `c₀` times the recipe, once the Taylor series of
the phase and the amplitude are those of the recipe in the variable `X = iv`. -/
lemma lapCoef_eq_cR {Ψ : ℂ → ℂ} {𝔞 : ℕ → ℂ → ℂ} {y0 c0 : ℂ}
    (hΨ : AnalyticAt ℂ (chi Ψ (-PhiPP y0)) 0)
    (h𝔞 : ∀ k, AnalyticAt ℂ (𝔞 k) 0) (hχ : tay (chi Ψ (-PhiPP y0)) = rescale I (chiR y0))
    (ha : ∀ k, tay (𝔞 k) = C c0 * rescale I (ampR y0 k)) (j : ℕ) :
    lapCoef Ψ (-PhiPP y0) 𝔞 j = c0 * cR y0 j := by
  rw [lapCoef, cR, Finset.mul_sum]
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  obtain ⟨k, l, m⟩ := x
  simp only [lapTerm, qc, tcoef]
  have h := congrArg (coeff (2 * m)) (show tay (fun v ↦ chi Ψ (-PhiPP y0) v ^ l * 𝔞 k v) =
      C c0 * rescale I (chiR y0 ^ l * ampR y0 k) by
    rw [tay_mul (f := fun v ↦ chi Ψ (-PhiPP y0) v ^ l) (by fun_prop) (h𝔞 k), tay_pow hΨ, hχ, ha,
      map_mul, map_pow]; ring)
  rw [coeff_tay, coeff_C_mul, coeff_rescale, pow_mul, I_sq] at h
  have hneg : ((-1 : ℂ) ^ m) ≠ 0 := pow_ne_zero _ (by norm_num)
  rw [h, neg_pow (PhiPP y0)]
  set Cc := coeff (2 * m) (chiR y0 ^ l * ampR y0 k)
  rw [show c0 * ((-1) ^ m * Cc) / (l.factorial : ℂ) * ((2 * m - 1).doubleFactorial : ℂ) /
      ((-1) ^ m * PhiPP y0 ^ m) = ((-1) ^ m * (c0 * Cc / l.factorial *
        (2 * m - 1).doubleFactorial)) / ((-1) ^ m * PhiPP y0 ^ m) by ring,
    mul_div_mul_left _ _ hneg]
  ring

/-! ### The phase and the amplitude at a saddle `w₀` -/

lemma tay_id : tay (fun x ↦ x) = X := by
  ext p
  rw [coeff_tay, iteratedDeriv_fun_id_zero, coeff_X]
  split_ifs with h <;> simp [h]

lemma Lneg_zero (z : ℂ) : Lneg 0 z = z / (1 - z) := by
  simp [Lneg_eq_pN, pN, dN_zero_right]

lemma LS_eq (w0 : ℂ) (n : ℕ) : LS w0 n = PS (w0 / (1 - w0)) n := by
  ext p; simp [LS, PS, Lneg_eq_pN]

/-- `log(1 − w₀e^{ix})` has the derivative `−i·Li₀(w₀e^{ix})`. -/
lemma hasDerivAt_logw {w0 x : ℂ} (hx : 1 - w0 * cexp (I * x) ∈ slitPlane) :
    HasDerivAt (fun x ↦ Complex.log (1 - w0 * cexp (I * x))) (-I * Lw w0 0 x) x := by
  have hz : HasDerivAt (fun x ↦ w0 * cexp (I * x)) (I * (w0 * cexp (I * x))) x := by
    have := ((hasDerivAt_id' x).const_mul I).cexp.const_mul w0
    convert this using 1; ring
  have h := (hz.const_sub 1).clog hx
  convert h using 1
  rw [Lw, Lneg_zero]
  ring

lemma eventually_slit {w0 : ℂ} (hw : 1 - w0 ∈ slitPlane) :
    ∀ᶠ x in 𝓝 (0 : ℂ), 1 - w0 * cexp (I * x) ∈ slitPlane := by
  have hc : Continuous fun x : ℂ ↦ 1 - w0 * cexp (I * x) := by fun_prop
  exact hc.continuousAt.preimage_mem_nhds (isOpen_slitPlane.mem_nhds (by simpa using hw))

lemma coeff_tay_logw {w0 : ℂ} (hw : 1 - w0 ∈ slitPlane) (q : ℕ) :
    coeff (q + 1) (tay fun x ↦ Complex.log (1 - w0 * cexp (I * x))) =
      -I * (I ^ q * (Lneg q w0 / q.factorial)) / ((q : ℂ) + 1) := by
  have hw1 : w0 ≠ 1 := fun h ↦ by simp [h] at hw
  have hd : deriv (fun x ↦ Complex.log (1 - w0 * cexp (I * x))) =ᶠ[𝓝 0]
      fun x ↦ -I * Lw w0 0 x := by
    filter_upwards [eventually_slit hw] with x hx using (hasDerivAt_logw hx).deriv
  rw [coeff_tay_succ, tay_congr hd, tay_const_mul, tay_Lw hw1, coeff_C_mul, coeff_rescale, LS,
    coeff_mk, zero_add]

/-- The phase: if `Ψ(0) = Ψ′(0) = 0` and `Ψ′(x) = a − x − (i/2)·log(1 − w₀e^{ix})` near `0`, then
`χ = Ψ + βv²/2` (`β = −Φ″`) has the Taylor series `χ_R(iv)`. -/
lemma tay_chi_eq {Ψ : ℂ → ℂ} {w0 a : ℂ} (hw : 1 - w0 ∈ slitPlane) (hΨ : AnalyticAt ℂ Ψ 0)
    (h0 : Ψ 0 = 0) (h1 : deriv Ψ 0 = 0)
    (hd : ∀ᶠ x in 𝓝 0, HasDerivAt Ψ (a - x - I / 2 * Complex.log (1 - w0 * cexp (I * x))) x) :
    tay (chi Ψ (-PhiPP (w0 / (1 - w0)))) = rescale I (chiR (w0 / (1 - w0))) := by
  set y0 := w0 / (1 - w0)
  set G : ℂ → ℂ := fun x ↦ Complex.log (1 - w0 * cexp (I * x))
  have hG : AnalyticAt ℂ G 0 := by
    have : AnalyticAt ℂ (fun x : ℂ ↦ 1 - w0 * cexp (I * x)) 0 := by fun_prop
    exact this.clog (by simpa using hw)
  have hdΨ : deriv Ψ =ᶠ[𝓝 0] fun x ↦ a + (-1) * x + (-I / 2) * G x := by
    filter_upwards [hd] with x hx using by rw [hx.deriv]; ring
  have hT' : tay (deriv Ψ) = C a + C (-1) * X + C (-I / 2) * tay G := by
    rw [tay_congr hdΨ, tay_add (by fun_prop) (by fun_prop), tay_add (by fun_prop) (by fun_prop),
      tay_const, tay_const_mul, tay_id, tay_const_mul]
  have hchi : chi Ψ (-PhiPP y0) = fun v ↦ Ψ v + (-PhiPP y0 / 2) * v ^ 2 := by
    funext v; simp only [chi]; ring
  have hTc : tay (chi Ψ (-PhiPP y0)) = tay Ψ + C (-PhiPP y0 / 2) * X ^ 2 := by
    rw [hchi, tay_add hΨ (by fun_prop), tay_const_mul, tay_pow (f := fun x ↦ x) (by fun_prop),
      tay_id]
  have hL0 : Lneg 0 w0 = y0 := Lneg_zero w0
  ext p
  rw [hTc, map_add, coeff_C_mul, coeff_X_pow, coeff_rescale, chiR, coeff_mk]
  rcases p with _ | _ | _ | p
  · simp [coeff_tay, h0]
  · rw [coeff_tay_succ, coeff_tay]; simp [h1]
  · rw [coeff_tay_succ, hT', map_add, map_add, coeff_C, coeff_C_mul, coeff_X, coeff_C_mul,
      coeff_tay_logw hw 0, hL0]
    simp [PhiPP]
    linear_combination (y0 / 4) * I_sq
  · rw [coeff_tay_succ, hT', map_add, map_add, coeff_C, coeff_C_mul, coeff_X, coeff_C_mul,
      coeff_tay_logw hw (p + 1), Lneg_eq_pN]
    have e3 : ¬ (p + 3 < 3) := by omega
    simp only [show p + 1 + 1 + 1 = p + 3 by ring, e3, ite_false, show p + 3 - 2 = p + 1 by omega,
      show p + 2 ≠ 0 by omega, show p + 2 ≠ 1 by omega, show p + 3 ≠ 2 by omega, mul_zero,
      add_zero, zero_add]
    have hfact : ((p + 3).factorial : ℂ) = ((p : ℂ) + 3) * ((p : ℂ) + 2) * (p + 1).factorial := by
      rw [show p + 3 = p + 1 + 1 + 1 by ring, Nat.factorial_succ, Nat.factorial_succ]
      push_cast; ring
    have hf : ((p + 1).factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.2 (Nat.factorial_ne_zero _)
    have hp2 : (p : ℂ) + 2 ≠ 0 := by norm_cast
    have hp3 : (p : ℂ) + 3 ≠ 0 := by norm_cast
    rw [hfact, show w0 / (1 - w0) = y0 from rfl, show p + 3 = (p + 1) + 2 by ring,
      pow_add I (p + 1) 2, I_sq]
    have hII : -I / 2 * (-I * (I ^ (p + 1) * (pN (p + 1) y0 / ((p + 1).factorial : ℂ)))) =
        -(I ^ (p + 1) * (pN (p + 1) y0 / ((p + 1).factorial : ℂ))) / 2 := by
      linear_combination (I ^ (p + 1) * (pN (p + 1) y0 / ((p + 1).factorial : ℂ)) / 2) * I_sq
    rw [mul_div_assoc', hII]
    push_cast
    have h6 : (6 + (p : ℂ) * 5 + (p : ℂ) ^ 2) ≠ 0 := by
      rw [show (6 + (p : ℂ) * 5 + (p : ℂ) ^ 2) = ((p : ℂ) + 2) * ((p : ℂ) + 3) by ring]
      exact mul_ne_zero hp2 hp3
    field_simp
    ring_nf
    field_simp
    ring

lemma expS_congr {s s' : ℂ⟦X⟧} (h : ∀ m, m ≠ 0 → coeff m s = coeff m s') : expS s = expS s' := by
  unfold expS
  congr 2
  funext m
  split_ifs with hm
  · rfl
  · exact h m hm

lemma qf_eq (w0 : ℂ) (m : ℕ) : (fun x ↦ qf (w0 * cexp (I * x)) m) = fun x ↦
    (if m = 1 then 1 / 8 else 0) + (if m % 2 = 1 then bc ((m + 1) / 2) * 2 ^ m else 0) *
      Lw w0 (m - 1) x := by
  funext x; unfold qf Lw; split_ifs <;> simp

lemma qR_eq (y0 : ℂ) (m : ℕ) : qR y0 m = C (if m = 1 then 1 / 8 else 0) +
    C (if m % 2 = 1 then bc ((m + 1) / 2) * 2 ^ m else 0) * PS y0 (m - 1) := by
  unfold qR; split_ifs <;> simp

lemma analyticAt_qf {w0 : ℂ} (hw : w0 ≠ 1) (m : ℕ) :
    AnalyticAt ℂ (fun x ↦ qf (w0 * cexp (I * x)) m) 0 := by
  rw [qf_eq]
  have := analyticAt_Lw hw (m - 1)
  fun_prop

lemma tay_qf {w0 : ℂ} (hw : w0 ≠ 1) (m : ℕ) :
    tay (fun x ↦ qf (w0 * cexp (I * x)) m) = rescale I (qR (w0 / (1 - w0)) m) := by
  rw [qf_eq, qR_eq, tay_add (by fun_prop) (by have := analyticAt_Lw hw (m - 1); fun_prop),
    tay_const, tay_const_mul, tay_Lw hw, LS_eq, map_add, map_mul, rescale_C', rescale_C']

/-- The amplitude: if `g′(x) = (i/2)(1 + Li₀(w₀e^{ix}))` near `0`, then
`exp(g)·e_k(w₀e^{ix})` has the Taylor series `e^{g(0)}·ampR_k(iv)`. -/
lemma tay_amp_eq {g : ℂ → ℂ} {w0 : ℂ} (hw : w0 ≠ 1) (hg : AnalyticAt ℂ g 0)
    (hd : ∀ᶠ x in 𝓝 0, HasDerivAt g (I / 2 * (1 + Lw w0 0 x)) x) (k : ℕ) :
    tay (fun x ↦ cexp (g x) * eRec (qf (w0 * cexp (I * x))) k) =
      C (cexp (g 0)) * rescale I (ampR (w0 / (1 - w0)) k) := by
  set y0 := w0 / (1 - w0)
  have hQ : ∀ m, AnalyticAt ℂ (fun x ↦ qf (w0 * cexp (I * x)) m) 0 := analyticAt_qf hw
  rw [tay_mul (by fun_prop) (analyticAt_eRec hQ k), tay_exp hg,
    tay_eRec (Q := fun m x ↦ qf (w0 * cexp (I * x)) m) hQ k]
  simp only [tay_qf hw]
  rw [← rescale_eRecA, ampR, map_mul, ← expS_rescale, mul_assoc]
  congr 2
  refine expS_congr fun m hm ↦ ?_
  obtain ⟨q, rfl⟩ : ∃ q, m = q + 1 := ⟨m - 1, by omega⟩
  have hdg : deriv g =ᶠ[𝓝 0] fun x ↦ I / 2 + I / 2 * Lw w0 0 x := by
    filter_upwards [hd] with x hx using by rw [hx.deriv]; ring
  rw [coeff_tay_succ, tay_congr hdg, tay_add (by fun_prop) (by
      have := analyticAt_Lw hw 0; fun_prop), tay_const, tay_const_mul, tay_Lw hw, LS_eq,
    coeff_rescale, a0R, coeff_mk, map_add, coeff_C, coeff_C_mul, coeff_rescale, PS, coeff_mk,
    zero_add]
  have hf : (q.factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.2 (Nat.factorial_ne_zero _)
  rcases q with _ | q
  · simp
    ring
  · simp only [Nat.succ_ne_zero, ite_false, show q + 1 + 1 ≠ 1 by omega, zero_add,
      show q + 1 + 1 - 1 = q + 1 by omega]
    rw [Nat.factorial_succ (q + 1)]
    push_cast
    field_simp
    rw [pow_succ]
    ring

/-! ### The two points: `y₀ = φ` (`a_j`) and `y₀ = e^{2πi/3}` (`b_j`) -/

lemma cexp_real_mul_I (t : ℝ) : cexp (t * I) = Real.cos t + Real.sin t * I := by
  rw [exp_mul_I, ← ofReal_cos, ← ofReal_sin]

/-- `w₀ = e^{−L} = 1/φ`. -/
def w1 : ℂ := ((goldenRatio⁻¹ : ℝ) : ℂ)

lemma cexp_uL (x : ℂ) : cexp (I * V189.uL x) = w1 * cexp (I * x) := by
  rw [V189.uL, mul_add, Complex.exp_add, mul_comm (cexp (I * x))]
  congr 1
  rw [show I * (Real.log goldenRatio * I) = ((-Real.log goldenRatio : ℝ) : ℂ) by
    push_cast; linear_combination (Real.log goldenRatio : ℂ) * I_sq, ← ofReal_exp,
    Real.exp_neg, Real.exp_log goldenRatio_pos, w1]

lemma w1_y : w1 / (1 - w1) = goldenRatio := by
  have hr : (goldenRatio⁻¹ : ℝ) / (1 - goldenRatio⁻¹) = goldenRatio := by
    have hsq := goldenRatio_sq
    have hinv : goldenRatio⁻¹ = goldenRatio - 1 :=
      inv_eq_of_mul_eq_one_right (by linear_combination hsq)
    have h2 : (2 : ℝ) - goldenRatio ≠ 0 := by have := goldenRatio_lt_two; linarith
    rw [hinv, show (1 : ℝ) - (goldenRatio - 1) = 2 - goldenRatio by ring, div_eq_iff h2]
    linear_combination hsq
  rw [w1, ← ofReal_one, ← ofReal_sub, ← ofReal_div, hr]

lemma slit_w1 : 1 - w1 ∈ slitPlane := by
  rw [w1, ← ofReal_one, ← ofReal_sub]
  refine ofReal_mem_slitPlane.2 ?_
  have := one_lt_goldenRatio
  have : goldenRatio⁻¹ < 1 := inv_lt_one_of_one_lt₀ this
  linarith

lemma w1_ne : w1 ≠ 1 := fun h ↦ by
  have := slit_w1; rw [h, sub_self] at this; exact slitPlane_ne_zero this rfl

/-- **The recipe (R) for `a_j`** (v190, Lemma P193 and the identification in the proof of Lemma
P192): `a_j = c_j(φ)`, the coefficient of `τ^j` of the recipe at `y₀ = φ`.

[formalises: v190 Lemma P192 (b, the recipe (R))]

Scope: `aP j = lapCoef/c₀` is the coefficient of Lemma P192 (b) (`MockTheta/LemmaP192b.lean`);
`cR y₀ j` is the recipe (R) of v190 §3, written as the finite sum of `[X^{2m}](χ^l·ampR_k)/l!·
(2m − 1)!!/Φ″^m` over `m + k − l = j` (`lapIdx`), with `Li_{−n}(w₀) = p_n(y₀)`, `p_n` from the
finite differences `Δ^i(xⁿ)(1)` (`pN`), and `ampR_k` the coefficient of `τ^k` of
`exp(X/2 + ½Σ_{m≥1}Li_{1−m}(w₀)X^m/m! + τ/8 +
Σ_k B_{2k}(2τ)^{2k−1}/(2k)!·Σ_m Li_{2−2k−m}(w₀)X^m/m!)`
as an element of `ℂ⟦X⟧`. -/
theorem aP_eq_cR (j : ℕ) : aP j = cR goldenRatio j := by
  set g : ℂ → ℂ := fun x ↦ I * V189.uL x / 2 - Complex.log (1 - w1 * cexp (I * x)) / 2
  have hβ : betaG = -PhiPP (w1 / (1 - w1)) := by rw [w1_y, betaG, PhiPP]; ring
  have hd : ∀ᶠ x in 𝓝 0, HasDerivAt V189.Psi1 (-(Real.log goldenRatio * I) - x -
      I / 2 * Complex.log (1 - w1 * cexp (I * x))) x := by
    filter_upwards [V189.ev_uL] with x hx
    convert V189.hasDerivAt_Psi1 hx using 1
    rw [V189.Phi1', cexp_uL, V189.uL]; ring
  have hχ := tay_chi_eq slit_w1 V189.analyticAt_Psi1 V189.Psi1_zero V189.deriv_Psi1_zero hd
  have haB : ∀ k, aB k = fun x ↦ cexp (g x) * eRec (qf (w1 * cexp (I * x))) k := fun k ↦ by
    funext x; simp only [aB, V189.a1, wL, cexp_uL, g]
  have hg : AnalyticAt ℂ g 0 := by
    have : AnalyticAt ℂ (fun x ↦ Complex.log (1 - w1 * cexp (I * x))) 0 :=
      (by fun_prop : AnalyticAt ℂ (fun x : ℂ ↦ 1 - w1 * cexp (I * x)) 0).clog
        (by simpa using slit_w1)
    simp only [g, V189.uL]; fun_prop
  have hdg : ∀ᶠ x in 𝓝 0, HasDerivAt g (I / 2 * (1 + Lw w1 0 x)) x := by
    filter_upwards [eventually_slit slit_w1] with x hx
    have h1 : HasDerivAt (fun x ↦ I * V189.uL x / 2) (I / 2) x := by
      have := (((hasDerivAt_id' x).add_const (Real.log goldenRatio * I)).const_mul I).div_const 2
      rw [mul_one] at this; exact this
    convert h1.sub ((hasDerivAt_logw hx).div_const 2) using 1; ring
  have ha : ∀ k, tay (aB k) = C (V189.a1 0) * rescale I (ampR (w1 / (1 - w1)) k) := fun k ↦ by
    rw [haB, tay_amp_eq w1_ne hg hdg]
    congr 2
    simp only [g, V189.a1, cexp_uL]
  have hca : AnalyticAt ℂ (chi V189.Psi1 (-PhiPP (w1 / (1 - w1)))) 0 :=
    analyticAt_chi V189.analyticAt_Psi1
  have hc0 := lapCoef_eq_cR hca analyticAt_aB hχ ha j
  rw [← hβ, w1_y] at hc0
  rw [aP, hc0, mul_div_cancel_left₀ _ a1_zero_ne]

/-- `w₀ = i·e^{−iπ/6} = e^{iπ/3}`. -/
def wI : ℂ := I * cexp (I * ((-(π / 6) : ℝ) : ℂ))

lemma zA_eq (x : ℂ) : V189.zA x = wI * cexp (I * x) := by
  rw [V189.zA, wI, mul_add, Complex.exp_add]; ring

lemma wI_eq : wI = 1 / 2 + (√3 / 2 : ℝ) * I := by
  rw [wI, show I * ((-(π / 6) : ℝ) : ℂ) = ((-(π / 6) : ℝ) : ℂ) * I by ring, cexp_real_mul_I,
    Real.cos_neg, Real.sin_neg, Real.cos_pi_div_six, Real.sin_pi_div_six]
  push_cast
  linear_combination (-(1 / 2 : ℂ)) * I_sq

/-- `y₀ = e^{2πi/3} = −1/2 + (√3/2)i`. -/
def yI : ℂ := -1 / 2 + (√3 / 2 : ℝ) * I

lemma yI_eq : yI = cexp (2 * π / 3 * I) := by
  rw [show (2 * π / 3 : ℂ) = ((π - π / 3 : ℝ) : ℂ) by push_cast; ring, cexp_real_mul_I,
    Real.cos_pi_sub, Real.sin_pi_sub, Real.cos_pi_div_three, Real.sin_pi_div_three, yI]
  push_cast; ring

lemma sqrt3_sq : ((√3 : ℝ) : ℂ) ^ 2 = 3 := by
  rw [← ofReal_pow, Real.sq_sqrt (by norm_num)]; norm_num

lemma wI_y : wI / (1 - wI) = yI := by
  have h : (1 : ℂ) - wI ≠ 0 := by
    rw [wI_eq]; intro h
    have := congrArg Complex.re h
    simp at this
    norm_num at this
  rw [div_eq_iff h, wI_eq, yI]
  push_cast
  linear_combination ((√3 : ℂ) ^ 2 / 4) * I_sq + (-1 / 4) * sqrt3_sq

lemma slit_wI : 1 - wI ∈ slitPlane := by
  rw [wI_eq]
  refine mem_slitPlane_iff.2 (Or.inl ?_)
  simp
  norm_num

lemma wI_ne : wI ≠ 1 := fun h ↦ by
  have := slit_wI; rw [h, sub_self] at this; exact slitPlane_ne_zero this rfl

lemma βA_eq_PhiPP : V189.βA = -PhiPP yI := by
  rw [V189.βA, cexp_real_mul_I, Real.cos_pi_div_six, Real.sin_pi_div_six, PhiPP, yI]
  push_cast
  linear_combination (1 / 4 : ℂ) * sqrt3_sq

/-- **The recipe (R) for `b_j`** (v190, Lemma P193 and the identification in the proof of Lemma
P192): `b_j = c_j(e^{2πi/3})`, the coefficient of `τ^j` of the recipe at `y₀ = e^{2πi/3}`.

[formalises: v190 Lemma P192 (a, the recipe (R))]

Scope: `bP j = lapCoef/c₀` is the coefficient of Lemma P192 (a) (`MockTheta/LemmaP192a.lean`);
`cR` is the recipe of `aP_eq_cR`, here at `w₀ = e^{iπ/3}`, `y₀ = w₀/(1 − w₀) = e^{2πi/3}`,
`Φ″ = −(√3/2)e^{iπ/6}`. -/
theorem bP_eq_cR (j : ℕ) : bP j = cR (cexp (2 * π / 3 * I)) j := by
  set g : ℂ → ℂ := fun x ↦ I * (((-(π / 6) : ℝ) : ℂ) + x) / 2 -
    Complex.log (1 - wI * cexp (I * x)) / 2
  have hβ : V189.βA = -PhiPP (wI / (1 - wI)) := by rw [wI_y, βA_eq_PhiPP]
  have hd : ∀ᶠ x in 𝓝 0, HasDerivAt V189.PsiA (((π / 6 : ℝ) : ℂ) - x -
      I / 2 * Complex.log (1 - wI * cexp (I * x))) x := by
    filter_upwards [V189.ev_zA] with x hx
    convert V189.hasDerivAt_PsiA hx using 1
    rw [V189.PhiI', ← V189.zA, zA_eq]; push_cast; ring
  have hχ := tay_chi_eq slit_wI V189.analyticAt_PsiA V189.PsiA_zero V189.deriv_PsiA_zero hd
  have haB : ∀ k, aBI k = fun x ↦ cexp (g x) * eRec (qf (wI * cexp (I * x))) k := fun k ↦ by
    funext x; simp only [aBI, a1I, zA_eq, g]
  have hg : AnalyticAt ℂ g 0 := by
    have : AnalyticAt ℂ (fun x ↦ Complex.log (1 - wI * cexp (I * x))) 0 :=
      (by fun_prop : AnalyticAt ℂ (fun x : ℂ ↦ 1 - wI * cexp (I * x)) 0).clog
        (by simpa using slit_wI)
    simp only [g]; fun_prop
  have hdg : ∀ᶠ x in 𝓝 0, HasDerivAt g (I / 2 * (1 + Lw wI 0 x)) x := by
    filter_upwards [eventually_slit slit_wI] with x hx
    have h1 : HasDerivAt (fun x ↦ I * (((-(π / 6) : ℝ) : ℂ) + x) / 2) (I / 2) x := by
      have := (((hasDerivAt_id' x).const_add (((-(π / 6) : ℝ) : ℂ))).const_mul I).div_const 2
      rw [mul_one] at this; exact this
    convert h1.sub ((hasDerivAt_logw hx).div_const 2) using 1; ring
  have ha : ∀ k, tay (aBI k) = C (a1I 0) * rescale I (ampR (wI / (1 - wI)) k) := fun k ↦ by
    rw [haB, tay_amp_eq wI_ne hg hdg]
    congr 2
    simp only [g, a1I, zA_eq]
  have hca : AnalyticAt ℂ (chi V189.PsiA (-PhiPP (wI / (1 - wI)))) 0 :=
    analyticAt_chi V189.analyticAt_PsiA
  have hc0 := lapCoef_eq_cR hca analyticAt_aBI hχ ha j
  rw [← hβ, wI_y] at hc0
  rw [bP, hc0, mul_div_cancel_left₀ _ a1I_zero_ne, yI_eq]

end MockTheta.V190
