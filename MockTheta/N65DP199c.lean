module

public import MockTheta.N60DThm201
import Mathlib.Tactic

/-!
# v192 Lemma P199 (c) for every `j`: the relation with `I_{j+1/2}` and `K_{j+1/2}`

Mathlib has no modified Bessel functions; here
`I_μ(x) = (x/2)^μ·Σ_m (x²/4)^m/(m!Γ(m + μ + 1))` (DLMF 10.25.2, principal power;
`n65d_besselI`) and,
for non-integer `ν`, `K_ν(x) = (π/2)(I_{−ν}(x) − I_ν(x))/sin(νπ)` (DLMF 10.27.4; `n65d_besselK`).
With `ν = j + 1/2`, `A ≠ 0`, `n > 0`:

* `𝔅^{½}_j(A, n) = (A/n)^{ν/2}·I_{−ν}(2√(An))` (the second form of the proof; `n65d_B_eq_I`);
* `𝔅^{½}_j(A, n) − (A/n)^{ν/2}I_ν(2√(An)) = (2/π)(−1)^j(A/n)^{ν/2}K_ν(2√(An))`
  (`n65d_p199_cK`);
* this is `O(e^{−√(Vn)})` at `A = A₁ = iV/2` for fixed `j`, uniformly in real `n ≥ 1`
  (`n65d_p199_cO`).

The difference `D_j = n^{−ν}S(An, −ν) − A^{ν}S(An, ν)`, `S(z, μ) = Σ z^m/(m!Γ(m + μ + 1))`,
satisfies `n·D_{j+1} = A·D_{j−1} − (j + 1/2)D_j` (from `S(z, μ − 1) = zS(z, μ + 1) + μS(z, μ)`),
and `D_0 = e^{−2w}/√(πn)`, `D_{−1} = −e^{−2w}/(√A·√π)` (`w = √(An)`, from the series of `cosh`
and `sinh`); hence `|D_j| ≤ C_j·e^{−2 Re w}` for `n ≥ 1`, and `2 Re √(A₁n) = √(Vn)`.
-/

@[expose] public section

open Complex Real Set Filter Topology MeasureTheory QSeries.Analytic MockTheta.N60
open MockTheta.V210

noncomputable section

namespace MockTheta.N65

/-- `S(z, μ) = Σ_m z^m/(m!Γ(m + μ + 1))`. -/
def n65d_besselS (z μ : ℂ) : ℂ := ∑' m : ℕ, z ^ m / (m.factorial * Complex.Gamma (m + μ + 1))

/-- The modified Bessel function `I_μ(x) = (x/2)^μ·Σ_m (x²/4)^m/(m!Γ(m + μ + 1))` (DLMF 10.25.2). -/
def n65d_besselI (μ x : ℂ) : ℂ := (x / 2) ^ μ * n65d_besselS (x ^ 2 / 4) μ

/-- `K_ν(x) = (π/2)(I_{−ν}(x) − I_ν(x))/sin(νπ)` (DLMF 10.27.4; for non-integer `ν`). -/
def n65d_besselK (ν x : ℂ) : ℂ :=
  π / 2 * (n65d_besselI (-ν) x - n65d_besselI ν x) / Complex.sin (ν * π)

lemma n65d_hasSum_S (z μ : ℂ) :
    HasSum (fun m : ℕ ↦ z ^ m / (m.factorial * Complex.Gamma (m + μ + 1))) (n65d_besselS z μ) := by
  have h := (hankel_exp_series one_pos one_pos one_pos one_pos z (μ + 1)).mul_left (2 * π * I)⁻¹
  refine (h.summable.congr fun m ↦ ?_).hasSum
  have hπ : (2 * π * I : ℂ) ≠ 0 := by simp [Real.pi_ne_zero, I_ne_zero]
  simp only [ofReal_one, one_cpow, show (m : ℂ) + (μ + 1) = m + μ + 1 by ring]
  field_simp

lemma n65d_half_ne (m : ℕ) (k : ℤ) : (m : ℂ) + ((k : ℂ) + 1 / 2) ≠ 0 := by
  intro h
  have h2 : ((2 * (m + k) + 1 : ℤ) : ℂ) = 0 := by push_cast; linear_combination 2 * h
  have := Int.cast_eq_zero.mp h2
  omega

/-- `S(z, μ − 1) = z·S(z, μ + 1) + μ·S(z, μ)` (`m + μ ≠ 0` for all `m`). -/
lemma n65d_S_rec (z μ : ℂ) (hμ : ∀ m : ℕ, (m : ℂ) + μ ≠ 0) :
    n65d_besselS z (μ - 1) = z * n65d_besselS z (μ + 1) + μ * n65d_besselS z μ := by
  set f : ℕ → ℂ := fun m ↦ (m : ℂ) * (z ^ m / (m.factorial * Complex.Gamma (m + μ + 1)))
  have hf : HasSum f (z * n65d_besselS z (μ + 1)) := by
    refine (hasSum_nat_add_iff' 1).mp ?_
    simp only [Finset.range_one, Finset.sum_singleton, f, CharP.cast_eq_zero, zero_mul, sub_zero]
    refine ((n65d_hasSum_S z (μ + 1)).mul_left z).congr_fun fun m ↦ ?_
    have hf0 : (m.factorial : ℂ) ≠ 0 := by exact_mod_cast (Nat.factorial_pos _).ne'
    rw [Nat.factorial_succ]
    push_cast
    rw [show (m : ℂ) + 1 + μ + 1 = m + (μ + 1) + 1 by ring]
    have hm1 : (m : ℂ) + 1 ≠ 0 := by exact_mod_cast m.succ_ne_zero
    field_simp
    ring
  have h := (hf.add ((n65d_hasSum_S z μ).mul_left μ))
  refine (h.congr_fun fun m ↦ ?_).tsum_eq
  have hΓ : Complex.Gamma (m + μ) ≠ 0 := by
    refine Complex.Gamma_ne_zero fun k hk ↦ hμ (m + k) ?_
    push_cast; linear_combination hk
  have hf0 : (m.factorial : ℂ) ≠ 0 := by exact_mod_cast (Nat.factorial_pos _).ne'
  simp only [f]
  rw [show (m : ℂ) + (μ - 1) + 1 = m + μ by ring, Complex.Gamma_add_one _ (hμ m)]
  have := hμ m
  field_simp

/-- The difference `D_j = n^{−ν}S(An, −ν) − A^ν S(An, ν)`, `ν = j + 1/2`. -/
def n65d_D (A : ℂ) (n : ℝ) (j : ℤ) : ℂ :=
  (n : ℂ) ^ (-((j : ℂ) + 1 / 2)) * n65d_besselS (A * n) (-((j : ℂ) + 1 / 2)) -
    A ^ ((j : ℂ) + 1 / 2) * n65d_besselS (A * n) ((j : ℂ) + 1 / 2)

/-- `n·D_{j+1} = A·D_{j−1} − (j + 1/2)D_j`. -/
lemma n65d_D_rec {A : ℂ} (hA : A ≠ 0) {n : ℝ} (hn : 0 < n) (j : ℤ) :
    n * n65d_D A n (j + 1) = A * n65d_D A n (j - 1) - ((j : ℂ) + 1 / 2) * n65d_D A n j := by
  have hn0 : (n : ℂ) ≠ 0 := by exact_mod_cast hn.ne'
  set ν : ℂ := (j : ℂ) + 1 / 2
  have hE := n65d_S_rec (A * n) (-ν) fun m ↦ by
    have := n65d_half_ne m (-j - 1); push_cast at this; convert this using 1; ring
  have hP := n65d_S_rec (A * n) ν fun m ↦ n65d_half_ne m j
  have e1 : (n : ℂ) ^ (-ν) = (n : ℂ) ^ (-ν - 1) * n := by
    conv_lhs => rw [show -ν = (-ν - 1) + 1 by ring, cpow_add _ _ hn0, cpow_one]
  have e2 : (n : ℂ) ^ (-ν + 1) = (n : ℂ) ^ (-ν - 1) * n * n := by
    rw [← e1, cpow_add _ _ hn0, cpow_one]
  have e3 : A ^ ν = A ^ (ν - 1) * A := by
    conv_lhs => rw [show ν = (ν - 1) + 1 by ring, cpow_add _ _ hA, cpow_one]
  have e4 : A ^ (ν + 1) = A ^ (ν - 1) * A * A := by rw [← e3, cpow_add _ _ hA, cpow_one]
  simp only [n65d_D]
  push_cast
  rw [show -((j : ℂ) + 1 + 1 / 2) = -ν - 1 by ring, show (j : ℂ) + 1 + 1 / 2 = ν + 1 by ring,
    show -((j : ℂ) - 1 + 1 / 2) = -ν + 1 by ring, show (j : ℂ) - 1 + 1 / 2 = ν - 1 by ring,
    show -((j : ℂ) + 1 / 2) = -ν from rfl, show (j : ℂ) + 1 / 2 = ν from rfl, e1, e2, e3, e4]
  linear_combination (n : ℂ) * (n : ℂ) ^ (-ν - 1) * hE + A ^ (ν - 1) * A * hP

/-- `S(w², −1/2) = cosh(2w)/√π`. -/
lemma n65d_S_cosh (w : ℂ) :
    n65d_besselS (w ^ 2) (-(1 / 2)) = Complex.cosh (2 * w) / ((√π : ℝ) : ℂ) := by
  have h := (Complex.hasSum_cosh (2 * w)).div_const ((√π : ℝ) : ℂ)
  refine ((n65d_hasSum_S _ _).unique (h.congr_fun fun m ↦ ?_))
  have eΓ : Complex.Gamma ((m : ℂ) + -(1 / 2) + 1) =
      (((2 * m - 1).doubleFactorial : ℝ) * √π / 2 ^ m : ℝ) := by
    rw [show (m : ℂ) + -(1 / 2) + 1 = ((m + 1 / 2 : ℝ) : ℂ) by push_cast; ring,
      Complex.Gamma_ofReal, Real.Gamma_nat_add_half]
  have e3 : ((2 * m).factorial : ℂ) = 2 ^ m * m.factorial * ((2 * m - 1).doubleFactorial : ℕ) := by
    exact_mod_cast n60d_factorial_two_mul m
  rw [eΓ, e3, mul_pow, pow_mul w 2 m]
  have hs : (√π : ℝ) ≠ 0 := (Real.sqrt_pos.2 Real.pi_pos).ne'
  have hd : (((2 * m - 1).doubleFactorial : ℕ) : ℂ) ≠ 0 := by
    exact_mod_cast (Nat.doubleFactorial_pos _).ne'
  have hf : (m.factorial : ℂ) ≠ 0 := by exact_mod_cast (Nat.factorial_pos _).ne'
  push_cast
  field_simp
  ring

/-- `w·S(w², 1/2) = sinh(2w)/√π`. -/
lemma n65d_S_sinh (w : ℂ) :
    w * n65d_besselS (w ^ 2) (1 / 2) = Complex.sinh (2 * w) / ((√π : ℝ) : ℂ) := by
  have h := (Complex.hasSum_sinh (2 * w)).div_const ((√π : ℝ) : ℂ)
  refine (((n65d_hasSum_S _ _).mul_left w).unique (h.congr_fun fun m ↦ ?_))
  have eΓ : Complex.Gamma ((m : ℂ) + 1 / 2 + 1) =
      (((2 * m + 1).doubleFactorial : ℝ) * √π / 2 ^ (m + 1) : ℝ) := by
    rw [show (m : ℂ) + 1 / 2 + 1 = (((m + 1 : ℕ) : ℝ) + 1 / 2 : ℝ) by push_cast; ring,
      Complex.Gamma_ofReal, Real.Gamma_nat_add_half, show 2 * (m + 1) - 1 = 2 * m + 1 by omega]
  have e3 : ((2 * m + 1).factorial : ℂ) =
      ((2 * m + 1).doubleFactorial : ℕ) * (2 ^ m * m.factorial) := by
    rw [Nat.factorial_eq_mul_doubleFactorial, Nat.doubleFactorial_two_mul]; push_cast; ring
  rw [eΓ, e3, mul_pow, pow_succ w (2 * m), pow_mul w 2 m]
  have hs : (√π : ℝ) ≠ 0 := (Real.sqrt_pos.2 Real.pi_pos).ne'
  have hd : (((2 * m + 1).doubleFactorial : ℕ) : ℂ) ≠ 0 := by
    exact_mod_cast (Nat.doubleFactorial_pos _).ne'
  have hf : (m.factorial : ℂ) ≠ 0 := by exact_mod_cast (Nat.factorial_pos _).ne'
  push_cast
  field_simp
  ring

lemma n65d_mul_ofReal_cpow {A : ℂ} (hA : A ≠ 0) {r : ℝ} (hr : 0 < r) (x : ℂ) :
    (A * r) ^ x = A ^ x * (r : ℂ) ^ x := by
  have hr0 : (r : ℂ) ≠ 0 := by exact_mod_cast hr.ne'
  rw [cpow_def_of_ne_zero (mul_ne_zero hA hr0), cpow_def_of_ne_zero hA, cpow_def_of_ne_zero hr0,
    log_mul_ofReal r hr A hA, ← ofReal_log hr.le, ← Complex.exp_add]
  ring_nf

lemma n65d_half_mul (A : ℂ) {n : ℝ} (hn : 0 < n) :
    (A * n) ^ (1 / 2 : ℂ) = A ^ (1 / 2 : ℂ) * (n : ℂ) ^ (1 / 2 : ℂ) := by
  rcases eq_or_ne A 0 with rfl | hA
  · simp
  · exact n65d_mul_ofReal_cpow hA hn _

/-- The two values `D_0 = e^{−2w}/(√n·√π)` and `D_{−1} = −e^{−2w}/(√A·√π)`, `w = √(An)`. -/
lemma n65d_D_zero {A : ℂ} (hA : A ≠ 0) {n : ℝ} (hn : 0 < n) :
    n65d_D A n 0 = Complex.exp (-(2 * (A * n) ^ (1 / 2 : ℂ))) /
        ((n : ℂ) ^ (1 / 2 : ℂ) * ((√π : ℝ) : ℂ)) ∧
      n65d_D A n (-1) = -Complex.exp (-(2 * (A * n) ^ (1 / 2 : ℂ))) /
        (A ^ (1 / 2 : ℂ) * ((√π : ℝ) : ℂ)) := by
  have hn0 : (n : ℂ) ≠ 0 := by exact_mod_cast hn.ne'
  have hc := n65d_S_cosh ((A * n) ^ (1 / 2 : ℂ))
  have hsh := n65d_S_sinh ((A * n) ^ (1 / 2 : ℂ))
  rw [n60d_cpow_half_sq] at hc hsh
  rw [n65d_half_mul A hn] at hc hsh ⊢
  have ha : A ^ (1 / 2 : ℂ) ≠ 0 := by
    rw [cpow_def_of_ne_zero hA]; exact Complex.exp_ne_zero _
  have hr : (n : ℂ) ^ (1 / 2 : ℂ) ≠ 0 := by
    rw [cpow_def_of_ne_zero hn0]; exact Complex.exp_ne_zero _
  have hs : ((√π : ℝ) : ℂ) ≠ 0 := by exact_mod_cast (Real.sqrt_pos.2 Real.pi_pos).ne'
  have hexp := Complex.cosh_sub_sinh (2 * (A ^ (1 / 2 : ℂ) * (n : ℂ) ^ (1 / 2 : ℂ)))
  simp only [n65d_D]
  push_cast
  rw [show -((0 : ℂ) + 1 / 2) = -(1 / 2) by ring, show (0 : ℂ) + 1 / 2 = 1 / 2 by ring,
    show -((-1 : ℂ) + 1 / 2) = 1 / 2 by ring, show (-1 : ℂ) + 1 / 2 = -(1 / 2) by ring,
    cpow_neg, cpow_neg, hc]
  generalize hX : 2 * (A ^ (1 / 2 : ℂ) * (n : ℂ) ^ (1 / 2 : ℂ)) = X at hsh hexp ⊢
  generalize hY : n65d_besselS (A * n) (1 / 2) = Y at hsh ⊢
  field_simp at hsh
  constructor
  · field_simp
    linear_combination hexp - hsh
  · field_simp
    linear_combination hsh - hexp

/-- `|D_{k−1}|, |D_k| ≤ C·e^{−2 Re √(An)}` for real `n ≥ 1`. -/
lemma n65d_D_bound {A : ℂ} (hA : A ≠ 0) (k : ℕ) : ∃ C : ℝ, ∀ n : ℝ, 1 ≤ n →
    ‖n65d_D A n ((k : ℤ) - 1)‖ ≤ C * Real.exp (-(2 * (A * n) ^ (1 / 2 : ℂ)).re) ∧
      ‖n65d_D A n k‖ ≤ C * Real.exp (-(2 * (A * n) ^ (1 / 2 : ℂ)).re) := by
  have hs : (0 : ℝ) < √π := Real.sqrt_pos.2 Real.pi_pos
  have ha : 0 < ‖A ^ (1 / 2 : ℂ)‖ := by
    rw [norm_pos_iff, cpow_def_of_ne_zero hA]; exact Complex.exp_ne_zero _
  induction k with
  | zero =>
    refine ⟨max (1 / (‖A ^ (1 / 2 : ℂ)‖ * √π)) (1 / √π), fun n hn ↦ ?_⟩
    have hn0 : 0 < n := by linarith
    obtain ⟨h0, h1⟩ := n65d_D_zero hA hn0
    have hr : 1 ≤ ‖(n : ℂ) ^ (1 / 2 : ℂ)‖ := by
      rw [Complex.norm_cpow_eq_rpow_re_of_pos hn0]
      exact Real.one_le_rpow hn (by norm_num)
    set E := Real.exp (-(2 * (A * n) ^ (1 / 2 : ℂ)).re)
    have hE : 0 ≤ E := (Real.exp_pos _).le
    have hnE : ‖Complex.exp (-(2 * (A * n) ^ (1 / 2 : ℂ)))‖ = E := by
      rw [Complex.norm_exp]; rfl
    have hsn : ‖((√π : ℝ) : ℂ)‖ = √π := by simp [hs.le]
    constructor
    · simp only [CharP.cast_eq_zero, zero_sub]
      rw [h1, norm_div, norm_neg, norm_mul, hnE, hsn]
      calc E / (‖A ^ (1 / 2 : ℂ)‖ * √π) = 1 / (‖A ^ (1 / 2 : ℂ)‖ * √π) * E := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_right (le_max_left _ _) hE
    · simp only [CharP.cast_eq_zero]
      rw [h0, norm_div, norm_mul, hnE, hsn]
      calc E / (‖(n : ℂ) ^ (1 / 2 : ℂ)‖ * √π) ≤ E / (1 * √π) := by
            gcongr
        _ = 1 / √π * E := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_right (le_max_right _ _) hE
  | succ k ih =>
    obtain ⟨C, hC⟩ := ih
    refine ⟨max C ((‖A‖ + k + 1) * C), fun n hn ↦ ?_⟩
    have hn0 : 0 < n := by linarith
    obtain ⟨h1, h2⟩ := hC n hn
    set E := Real.exp (-(2 * (A * n) ^ (1 / 2 : ℂ)).re)
    have hE : 0 ≤ E := (Real.exp_pos _).le
    have hC0 : 0 ≤ C := by
      have := (norm_nonneg _).trans h1
      exact nonneg_of_mul_nonneg_left this (Real.exp_pos _)
    have hrec := n65d_D_rec hA hn0 (k : ℤ)
    push_cast at hrec
    push_cast
    refine ⟨by simpa using h2.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) hE), ?_⟩
    have hn' : (n : ℂ) ≠ 0 := by exact_mod_cast hn0.ne'
    have hD : n65d_D A n ((k : ℤ) + 1) =
        (A * n65d_D A n ((k : ℤ) - 1) - ((k : ℂ) + 1 / 2) * n65d_D A n k) / n := by
      rw [← hrec]; field_simp
    rw [hD, norm_div, Complex.norm_real, Real.norm_of_nonneg hn0.le]
    have hk : ‖((k : ℂ) + 1 / 2)‖ ≤ k + 1 := by
      calc ‖((k : ℂ) + 1 / 2)‖ ≤ ‖(k : ℂ)‖ + ‖(1 / 2 : ℂ)‖ := norm_add_le _ _
        _ ≤ k + 1 := by simp; norm_num
    have hnum : ‖A * n65d_D A n ((k : ℤ) - 1) - ((k : ℂ) + 1 / 2) * n65d_D A n k‖ ≤
        (‖A‖ + k + 1) * C * E := by
      calc _ ≤ ‖A‖ * ‖n65d_D A n ((k : ℤ) - 1)‖ + ‖((k : ℂ) + 1 / 2)‖ * ‖n65d_D A n k‖ := by
            refine (norm_sub_le _ _).trans ?_; rw [norm_mul, norm_mul]
        _ ≤ ‖A‖ * (C * E) + (k + 1) * (C * E) := by
            gcongr
        _ = (‖A‖ + k + 1) * C * E := by ring
    calc _ ≤ (‖A‖ + k + 1) * C * E / n := by gcongr
      _ ≤ (‖A‖ + k + 1) * C * E / 1 := by
          gcongr
      _ ≤ _ := by rw [div_one]; exact mul_le_mul_of_nonneg_right (le_max_right _ _) hE

/-- `(A/n)^y·(√(An))^μ = A^{y+μ/2}·n^{μ/2−y}`. -/
lemma n65d_pref {A : ℂ} (hA : A ≠ 0) {n : ℝ} (hn : 0 < n) (y μ : ℂ) :
    (A / n) ^ y * ((A * n) ^ (1 / 2 : ℂ)) ^ μ = A ^ (y + μ / 2) * (n : ℂ) ^ (μ / 2 - y) := by
  have hn0 : (n : ℂ) ≠ 0 := by exact_mod_cast hn.ne'
  have hAn : A * n ≠ 0 := mul_ne_zero hA hn0
  rw [← cpow_mul]
  · rw [n65d_mul_ofReal_cpow hA hn, div_eq_mul_inv, ← ofReal_inv,
      n65d_mul_ofReal_cpow hA (inv_pos.2 hn), ofReal_inv,
      inv_cpow _ _ (by rw [arg_ofReal_of_nonneg hn.le]; exact Real.pi_ne_zero.symm),
      cpow_add _ _ hA, cpow_sub _ _ hn0, show 1 / 2 * μ = μ / 2 by ring]
    field_simp
  · have := Complex.neg_pi_lt_log_im (A * n); have := Real.pi_pos; simp; linarith
  · have := Complex.log_im_le_pi (A * n); have := Real.pi_pos; simp; linarith

/-- `n^{−ν}S(An, −ν) = (A/n)^{ν/2}I_{−ν}(2√(An))` and `A^ν S(An, ν) = (A/n)^{ν/2}I_ν(2√(An))`. -/
lemma n65d_I_eq {A : ℂ} (hA : A ≠ 0) {n : ℝ} (hn : 0 < n) (ν : ℂ) :
    (A / n) ^ (ν / 2) * n65d_besselI (-ν) (2 * (A * n) ^ (1 / 2 : ℂ)) =
        (n : ℂ) ^ (-ν) * n65d_besselS (A * n) (-ν) ∧
      (A / n) ^ (ν / 2) * n65d_besselI ν (2 * (A * n) ^ (1 / 2 : ℂ)) =
        A ^ ν * n65d_besselS (A * n) ν := by
  have e1 : 2 * (A * n) ^ (1 / 2 : ℂ) / 2 = (A * n) ^ (1 / 2 : ℂ) := by ring
  have e2 : (2 * (A * n) ^ (1 / 2 : ℂ)) ^ 2 / 4 = A * n := by
    rw [mul_pow, n60d_cpow_half_sq]; ring
  simp only [n65d_besselI, e1, e2, ← mul_assoc, n65d_pref hA hn]
  constructor
  · rw [show ν / 2 + -ν / 2 = 0 by ring, show -ν / 2 - ν / 2 = -ν by ring, cpow_zero, one_mul]
  · rw [show ν / 2 + ν / 2 = ν by ring, show ν / 2 - ν / 2 = 0 by ring, cpow_zero, mul_one]

/-- `𝔅^{½}_j(A, n) = n^{−ν}S(An, −ν)`, `ν = j + 1/2`. -/
lemma n65d_B_eq_S (A : ℂ) {n : ℝ} (hn : 0 < n) (j : ℕ) :
    n60d_B A n j = (n : ℂ) ^ (-((j : ℂ) + 1 / 2)) * n65d_besselS (A * n) (-((j : ℂ) + 1 / 2)) := by
  have hn0 : (n : ℂ) ≠ 0 := by exact_mod_cast hn.ne'
  rw [n60d_B, n65d_besselS, ← tsum_mul_left]
  congr 1; ext m
  rw [show (m : ℂ) - j - 1 / 2 = m + -((j : ℂ) + 1 / 2) by ring, cpow_add _ _ hn0, cpow_natCast,
    show (m : ℂ) - j + 1 / 2 = m + -((j : ℂ) + 1 / 2) + 1 by ring, mul_pow]
  ring

lemma n65d_sin_half (j : ℕ) : Complex.sin (((j : ℂ) + 1 / 2) * π) = (-1) ^ j := by
  rw [show ((j : ℂ) + 1 / 2) * π = j * π + π / 2 by ring, Complex.sin_add_pi_div_two,
    ← ofReal_natCast, ← ofReal_mul, ← Complex.ofReal_cos, Real.cos_nat_mul_pi]
  push_cast; rfl

/-- **Lemma P199**, the second form: `𝔅^{½}_j(A, n) = (A/n)^{(2j+1)/4}I_{−j−1/2}(2√(An))`. -/
theorem n65d_B_eq_I {A : ℂ} (hA : A ≠ 0) {n : ℝ} (hn : 0 < n) (j : ℕ) :
    n60d_B A n j = (A / n) ^ ((2 * j + 1) / 4 : ℂ) *
      n65d_besselI (-((j : ℂ) + 1 / 2)) (2 * (A * n) ^ (1 / 2 : ℂ)) := by
  rw [show ((2 * j + 1) / 4 : ℂ) = ((j : ℂ) + 1 / 2) / 2 by ring, (n65d_I_eq hA hn _).1,
    n65d_B_eq_S A hn]

/-- `𝔅^{½}_j(A, n) − (A/n)^{ν/2}I_ν(2√(An)) = D_j`. -/
lemma n65d_B_sub_eq_D {A : ℂ} (hA : A ≠ 0) {n : ℝ} (hn : 0 < n) (j : ℕ) :
    n60d_B A n j - (A / n) ^ ((2 * j + 1) / 4 : ℂ) *
      n65d_besselI ((j : ℂ) + 1 / 2) (2 * (A * n) ^ (1 / 2 : ℂ)) = n65d_D A n j := by
  rw [show ((2 * j + 1) / 4 : ℂ) = ((j : ℂ) + 1 / 2) / 2 by ring, (n65d_I_eq hA hn _).2,
    n65d_B_eq_S A hn, n65d_D]
  push_cast; rfl

/-- **Lemma P199 (c)**, the relation with `K_{j+1/2}`: for `A ≠ 0`, `n > 0`,
`𝔅^{½}_j(A, n) − (A/n)^{(2j+1)/4}I_{j+1/2}(2√(An)) =
(2/π)(−1)^j(A/n)^{(2j+1)/4}K_{j+1/2}(2√(An))`. -/
theorem n65d_p199_cK {A : ℂ} (hA : A ≠ 0) {n : ℝ} (hn : 0 < n) (j : ℕ) :
    n60d_B A n j - (A / n) ^ ((2 * j + 1) / 4 : ℂ) *
        n65d_besselI ((j : ℂ) + 1 / 2) (2 * (A * n) ^ (1 / 2 : ℂ)) =
      2 / π * (-1) ^ j * (A / n) ^ ((2 * j + 1) / 4 : ℂ) *
        n65d_besselK ((j : ℂ) + 1 / 2) (2 * (A * n) ^ (1 / 2 : ℂ)) := by
  rw [n65d_besselK, n65d_sin_half, n65d_B_eq_I hA hn]
  have hπ : (π : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
  have h1 : ((-1 : ℂ) ^ j) ^ 2 = 1 := by rw [← pow_mul, mul_comm, pow_mul, neg_one_sq, one_pow]
  have h2 : ((-1 : ℂ) ^ j) ≠ 0 := pow_ne_zero _ (by norm_num)
  field_simp

/-- **Lemma P199 (c)** at `A = A₁ = iV/2`: for fixed `j` the `K`-term is `O(e^{−√(Vn)})`,
uniformly in real `n ≥ 1`. -/
theorem n65d_p199_cO (j : ℕ) : ∃ C : ℝ, ∀ n : ℝ, 1 ≤ n →
    ‖2 / π * (-1) ^ j * (AV / n) ^ ((2 * j + 1) / 4 : ℂ) *
        n65d_besselK ((j : ℂ) + 1 / 2) (2 * (AV * n) ^ (1 / 2 : ℂ))‖ ≤
      C * Real.exp (-√(Vcl * n)) := by
  have hA : AV ≠ 0 := by
    rw [AV]; have : (0 : ℝ) < Vcl / 2 := by linarith [Vcl_ge]
    exact mul_ne_zero I_ne_zero (by exact_mod_cast this.ne')
  obtain ⟨C, hC⟩ := n65d_D_bound hA j
  refine ⟨C, fun n hn ↦ ?_⟩
  have hn0 : 0 < n := by linarith
  rw [← n65d_p199_cK hA hn0, n65d_B_sub_eq_D hA hn0]
  have h := (hC n hn).2
  rwa [n60d_two_sqrt_AVn hn0, show ((√(Vcl * n) : ℂ) + (√(Vcl * n) : ℂ) * I).re = √(Vcl * n) by
    simp] at h

end MockTheta.N65
