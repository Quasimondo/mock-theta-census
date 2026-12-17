module

public import MockTheta.RecipeS
import Mathlib.Tactic

/-!
# v213 Lemma P252, part 4: the Laplace coefficients are the recipe (S)

In the variable `v = μ − μ*` the phase and the amplitude of Lemma P252 are functions of
`x₀e^{−v}`, `x₀ = 1 − w₀ = X`: `Ψ′(v) = c − v/2 − log(1 − x₀e^{−v})` and
`𝔞_k(v) = e^{g(v)}·e_k(q(x₀e^{−v}))` with `g′ = −1/4 − ½Li₀(x₀e^{−v})`. Their Taylor series are
those of the recipe (S) at `y = x₀/(1 − x₀)` in the variable `−v`, so the formal Gaussian integral
`lapCoef` of Lemma P190 is `e^{g(0)}·a_j(½, ¼; y)` (`lapCoef_eq_fgauss`).
-/

@[expose] public section

open Complex Real Filter Topology PowerSeries

noncomputable section

namespace MockTheta.V213.P252

open MockTheta.V190 MockTheta.V213

/-! ### `v ↦ Li_{−n}(x₀e^{−v})` -/

/-- `Li_{−n}(x₀e^{−v})`. -/
def LE (x0 : ℂ) (n : ℕ) (v : ℂ) : ℂ := Lneg n (x0 * cexp (-v))

lemma I_mul_I_mul (v : ℂ) : I * (I * v) = -v := by rw [← mul_assoc, I_mul_I, neg_one_mul]

lemma LE_eq (x0 : ℂ) (n : ℕ) (v : ℂ) : LE x0 n v = Lw x0 n (I * v) := by
  simp only [LE, Lw, I_mul_I_mul]

lemma hasDerivAt_LE (x0 : ℂ) (n : ℕ) {v : ℂ} (hv : x0 * cexp (-v) ≠ 1) :
    HasDerivAt (LE x0 n) (-LE x0 (n + 1) v) v := by
  have hv' : x0 * cexp (I * (I * v)) ≠ 1 := by rwa [I_mul_I_mul]
  have h := (hasDerivAt_Lw x0 n hv').comp v ((hasDerivAt_id v).const_mul I)
  have e : LE x0 n = Lw x0 n ∘ fun v ↦ I * v := by funext v; simp [LE_eq]
  rw [e]
  convert h using 1
  rw [LE_eq]
  simp only [mul_one]
  linear_combination (-Lw x0 (n + 1) (I * v)) * I_sq

lemma isOpen_LE (x0 : ℂ) : IsOpen {v : ℂ | x0 * cexp (-v) ≠ 1} :=
  isOpen_ne_fun (by fun_prop) continuous_const

lemma iteratedDeriv_LE (x0 : ℂ) (m : ℕ) : ∀ n : ℕ, Set.EqOn (iteratedDeriv m (LE x0 n))
    (fun v ↦ (-1) ^ m * LE x0 (n + m) v) {v : ℂ | x0 * cexp (-v) ≠ 1} := by
  induction m with
  | zero => intro n x _; simp
  | succ m ih =>
    intro n x hx
    have hd : Set.EqOn (deriv (LE x0 n)) (fun v ↦ (-1) * LE x0 (n + 1) v)
        {v : ℂ | x0 * cexp (-v) ≠ 1} := fun y hy ↦ by rw [(hasDerivAt_LE x0 n hy).deriv]; ring
    rw [iteratedDeriv_succ', hd.iteratedDeriv_of_isOpen (isOpen_LE x0) m hx,
      iteratedDeriv_const_mul_field, ih (n + 1) hx]
    simp only
    rw [show n + 1 + m = n + (m + 1) by ring, pow_succ]
    ring

lemma analyticAt_LE {x0 : ℂ} (hX : x0 ≠ 1) (n : ℕ) : AnalyticAt ℂ (LE x0 n) 0 := by
  have h0 : (0 : ℂ) ∈ {v : ℂ | x0 * cexp (-v) ≠ 1} := by simpa using hX
  exact DifferentiableOn.analyticAt (fun x hx ↦ (hasDerivAt_LE x0 n hx).differentiableAt
    |>.differentiableWithinAt) ((isOpen_LE x0).mem_nhds h0)

lemma tay_LE {x0 : ℂ} (hX : x0 ≠ 1) (n : ℕ) : tay (LE x0 n) = rescale (-1 : ℂ) (LS x0 n) := by
  ext p
  have h0 : (0 : ℂ) ∈ {v : ℂ | x0 * cexp (-v) ≠ 1} := by simpa using hX
  rw [coeff_tay, iteratedDeriv_LE x0 p n h0, coeff_rescale, LS, coeff_mk]
  simp [LE]
  ring

lemma hasDerivAt_logE {x0 v : ℂ} (hv : 1 - x0 * cexp (-v) ∈ slitPlane) :
    HasDerivAt (fun v ↦ Complex.log (1 - x0 * cexp (-v))) (LE x0 0 v) v := by
  have hz : HasDerivAt (fun v ↦ x0 * cexp (-v)) (-(x0 * cexp (-v))) v := by
    have := ((hasDerivAt_neg v).cexp).const_mul x0
    convert this using 1; ring
  have h := (hz.const_sub 1).clog hv
  convert h using 1
  rw [LE, Lneg_zero]
  ring

lemma eventually_slitE {x0 : ℂ} (hX : 1 - x0 ∈ slitPlane) :
    ∀ᶠ v in 𝓝 (0 : ℂ), 1 - x0 * cexp (-v) ∈ slitPlane := by
  have hc : Continuous fun v : ℂ ↦ 1 - x0 * cexp (-v) := by fun_prop
  exact hc.continuousAt.preimage_mem_nhds (isOpen_slitPlane.mem_nhds (by simpa using hX))

lemma coeff_tay_logE {x0 : ℂ} (hX : 1 - x0 ∈ slitPlane) (q : ℕ) :
    coeff (q + 1) (tay fun v ↦ Complex.log (1 - x0 * cexp (-v))) =
      (-1) ^ q * (Lneg q x0 / q.factorial) / ((q : ℂ) + 1) := by
  have hX1 : x0 ≠ 1 := fun h ↦ by simp [h] at hX
  have hd : deriv (fun v ↦ Complex.log (1 - x0 * cexp (-v))) =ᶠ[𝓝 0] LE x0 0 := by
    filter_upwards [eventually_slitE hX] with v hv using (hasDerivAt_logE hv).deriv
  rw [coeff_tay_succ, tay_congr hd, tay_LE hX1, coeff_rescale, LS, coeff_mk, zero_add]

/-! ### The phase -/

/-- The phase: if `Ψ(0) = Ψ′(0) = 0` and `Ψ′(v) = c − v/2 − log(1 − x₀e^{−v})` near `0`, then
`χ = Ψ + Dv²/2`, `D = ½ + y`, has the Taylor series `χ_S(−v)`. -/
lemma tay_chiS_eq {Ψ : ℂ → ℂ} {x0 c : ℂ} (hX : 1 - x0 ∈ slitPlane) (hΨ : AnalyticAt ℂ Ψ 0)
    (h0 : Ψ 0 = 0) (h1 : deriv Ψ 0 = 0)
    (hd : ∀ᶠ v in 𝓝 0, HasDerivAt Ψ (c - v / 2 - Complex.log (1 - x0 * cexp (-v))) v) :
    tay (chi Ψ (1 / 2 + x0 / (1 - x0))) = rescale (-1 : ℂ) (chiS (x0 / (1 - x0))) := by
  set y := x0 / (1 - x0)
  set G : ℂ → ℂ := fun v ↦ Complex.log (1 - x0 * cexp (-v))
  have hG : AnalyticAt ℂ G 0 := by
    have : AnalyticAt ℂ (fun v : ℂ ↦ 1 - x0 * cexp (-v)) 0 := by fun_prop
    exact this.clog (by simpa using hX)
  have hdΨ : deriv Ψ =ᶠ[𝓝 0] fun v ↦ c + (-1 / 2) * v + (-1) * G v := by
    filter_upwards [hd] with v hv using by rw [hv.deriv]; ring
  have hT' : tay (deriv Ψ) = C c + C (-1 / 2) * X + C (-1) * tay G := by
    rw [tay_congr hdΨ, tay_add (by fun_prop) (by fun_prop), tay_add (by fun_prop) (by fun_prop),
      tay_const, tay_const_mul, tay_id, tay_const_mul]
  have hchi : chi Ψ (1 / 2 + y) = fun v ↦ Ψ v + ((1 / 2 + y) / 2) * v ^ 2 := by
    funext v; simp only [chi]; ring
  have hTc : tay (chi Ψ (1 / 2 + y)) = tay Ψ + C ((1 / 2 + y) / 2) * X ^ 2 := by
    rw [hchi, tay_add hΨ (by fun_prop), tay_const_mul, tay_pow (f := fun x ↦ x) (by fun_prop),
      tay_id]
  have hL0 : Lneg 0 x0 = y := Lneg_zero x0
  ext p
  rw [hTc, map_add, coeff_C_mul, coeff_X_pow, coeff_rescale, chiS, coeff_mk]
  rcases p with _ | _ | _ | p
  · simp [coeff_tay, h0]
  · rw [coeff_tay_succ, coeff_tay]; simp [h1]
  · rw [coeff_tay_succ, hT', map_add, map_add, coeff_C, coeff_C_mul, coeff_X, coeff_C_mul,
      coeff_tay_logE hX 0, hL0]
    simp
    ring
  · rw [coeff_tay_succ, hT', map_add, map_add, coeff_C, coeff_C_mul, coeff_X, coeff_C_mul,
      coeff_tay_logE hX (p + 1), Lneg_eq_pN]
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
    rw [hfact, show x0 / (1 - x0) = y from rfl, show p + 3 = (p + 1) + 2 by ring, pow_add]
    push_cast
    have h6 : (6 + (p : ℂ) * 5 + (p : ℂ) ^ 2) ≠ 0 := by
      rw [show (6 + (p : ℂ) * 5 + (p : ℂ) ^ 2) = ((p : ℂ) + 2) * ((p : ℂ) + 3) by ring]
      exact mul_ne_zero hp2 hp3
    field_simp
    ring_nf
    field_simp
    ring

/-! ### The amplitude -/

/-- `q_m(w) = −h/24·[m = 1] − B_{m+1}/(m+1)!·Li_{1−m}(w)·[m odd]`: the coefficient of `h^m` in
`−h/24 − R(w, h/2)`. -/
def qg (w : ℂ) (m : ℕ) : ℂ :=
  (if m = 1 then -1 / 24 else 0) + (if m % 2 = 1 then -bc ((m + 1) / 2) else 0) * Lneg (m - 1) w

lemma qg_eq (x0 : ℂ) (m : ℕ) : (fun v ↦ qg (x0 * cexp (-v)) m) = fun v ↦
    (if m = 1 then -1 / 24 else 0) + (if m % 2 = 1 then -bc ((m + 1) / 2) else 0) *
      LE x0 (m - 1) v := rfl

lemma analyticAt_qg {x0 : ℂ} (hX : x0 ≠ 1) (m : ℕ) :
    AnalyticAt ℂ (fun v ↦ qg (x0 * cexp (-v)) m) 0 := by
  rw [qg_eq]
  have := analyticAt_LE hX (m - 1)
  fun_prop

lemma tay_qg {x0 : ℂ} (hX : x0 ≠ 1) (m : ℕ) :
    tay (fun v ↦ qg (x0 * cexp (-v)) m) = rescale (-1 : ℂ) (qS (x0 / (1 - x0)) m) := by
  rw [qg_eq, tay_add (by fun_prop) (by have := analyticAt_LE hX (m - 1); fun_prop),
    tay_const, tay_const_mul, tay_LE hX, LS_eq, qS, map_add, map_mul, rescale_C', rescale_C']

/-- The amplitude: if `g′(v) = −1/4 − ½Li₀(x₀e^{−v})` near `0`, then `exp(g)·e_k(x₀e^{−v})` has
the Taylor series `e^{g(0)}·ampS_k(¼, y; −v)`. -/
lemma tay_ampS_eq {g : ℂ → ℂ} {x0 : ℂ} (hX : x0 ≠ 1) (hg : AnalyticAt ℂ g 0)
    (hd : ∀ᶠ v in 𝓝 0, HasDerivAt g (-1 / 4 - LE x0 0 v / 2) v) (k : ℕ) :
    tay (fun v ↦ cexp (g v) * eRec (qg (x0 * cexp (-v))) k) =
      C (cexp (g 0)) * rescale (-1 : ℂ) (ampS (1 / 4) (x0 / (1 - x0)) k) := by
  set y := x0 / (1 - x0)
  have hQ : ∀ m, AnalyticAt ℂ (fun v ↦ qg (x0 * cexp (-v)) m) 0 := analyticAt_qg hX
  rw [tay_mul (by fun_prop) (analyticAt_eRec hQ k), tay_exp hg,
    tay_eRec (Q := fun m v ↦ qg (x0 * cexp (-v)) m) hQ k]
  simp only [tay_qg hX]
  rw [← rescale_eRecA, ampS, map_mul, ← expS_rescale, mul_assoc]
  congr 2
  refine expS_congr fun m hm ↦ ?_
  obtain ⟨q, rfl⟩ : ∃ q, m = q + 1 := ⟨m - 1, by omega⟩
  have hdg : deriv g =ᶠ[𝓝 0] fun v ↦ -1 / 4 + (-1 / 2) * LE x0 0 v := by
    filter_upwards [hd] with x hx using by rw [hx.deriv]; ring
  rw [coeff_tay_succ, tay_congr hdg, tay_add (by fun_prop) (by
      have := analyticAt_LE hX 0; fun_prop), tay_const, tay_const_mul, tay_LE hX, LS_eq,
    coeff_rescale, a0S, coeff_mk, map_add, coeff_C, coeff_C_mul, coeff_rescale, PS, coeff_mk,
    zero_add]
  have hf : (q.factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.2 (Nat.factorial_ne_zero _)
  rcases q with _ | q
  · simp [pN_zero]
    ring
  · simp only [Nat.succ_ne_zero, ite_false, show q + 1 + 1 ≠ 1 by omega, zero_add,
      show q + 1 + 1 - 1 = q + 1 by omega]
    rw [Nat.factorial_succ (q + 1)]
    push_cast
    field_simp
    rw [pow_succ]
    ring

/-! ### The formal Gaussian integral -/

/-- The formal Gaussian integral of Lemma P190 is `c₀` times `fgauss`, once the Taylor series of
the phase and the amplitude are those of `χ` and `amp` in the variable `−v`. -/
lemma lapCoef_eq_fgauss {Ψ : ℂ → ℂ} {𝔞 : ℕ → ℂ → ℂ} {χ : ℂ⟦X⟧} {amp : ℕ → ℂ⟦X⟧} {D c0 : ℂ}
    (hΨ : AnalyticAt ℂ (chi Ψ D) 0) (h𝔞 : ∀ k, AnalyticAt ℂ (𝔞 k) 0)
    (hχ : tay (chi Ψ D) = rescale (-1 : ℂ) χ)
    (ha : ∀ k, tay (𝔞 k) = C c0 * rescale (-1 : ℂ) (amp k)) (j : ℕ) :
    lapCoef Ψ D 𝔞 j = c0 * fgauss χ amp D j := by
  rw [lapCoef, fgauss, Finset.mul_sum]
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  obtain ⟨k, l, m⟩ := x
  simp only [lapTerm, qc, tcoef]
  have h := congrArg (coeff (2 * m)) (show tay (fun v ↦ chi Ψ D v ^ l * 𝔞 k v) =
      C c0 * rescale (-1 : ℂ) (χ ^ l * amp k) by
    rw [tay_mul (f := fun v ↦ chi Ψ D v ^ l) (by fun_prop) (h𝔞 k), tay_pow hΨ, hχ, ha,
      map_mul, map_pow]; ring)
  rw [coeff_tay, coeff_C_mul, coeff_rescale, pow_mul, neg_one_sq, one_pow, one_mul] at h
  rw [h]
  ring

end MockTheta.V213.P252
