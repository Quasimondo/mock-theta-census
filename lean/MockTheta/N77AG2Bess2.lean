module

public import MockTheta.N77AG1T329
public import MockTheta.N77AB2C154num
public import MockTheta.N75B2C90
public import MockTheta.N71ZFinal
public import QSeries.Analytic.BesselLaplace2
import Mathlib.Tactic

/-!
# `W̃_J(n)` to two terms

With `ρ = (V/(2n))^{1/2}`, `τ₀ = ρe^{iπ/4}` (`nτ₀² = A₁ = iV/2`), `ξ = 2nτ₀ = √(Vn)(1 + i)`,
`X = |ξ|^{−1} = (2nρ)^{−1}` and `a = (ρ/(4πn))^{1/2}`:

* `n77_ag2_B01`: `𝔅₀(A₁, n) + β₁𝔅₁(A₁, n) = ae^{iπ/8}e^ξ(1 + (1 − i)κ_g/√n) + O(X^{7/2}|e^ξ|)`, from
  the second-order Bessel expansion `I₁(ξ) = (2πξ)^{−1/2}e^ξ(1 − 3/(8ξ) + O(ξ^{−2}))`
  (`QSeries.Analytic.besselInt_asymp2`) and the first-order one for `I₂`;
* `n77_ag2_tail`: `Σ_{2≤j<J(n)} β_j𝔅_j(A₁, n) = O(X^{7/2}|e^ξ|)`, from `|β_j| ≤ K·j!·0.385^{−j}`
  (Lemma P271 (a) of v218) and the bound
  `|∫_{−π}^{π} e^{ξ cos φ}e^{ikφ}dφ| ≤ (π³/|ξ|)^{1/2}e^{Re ξ}`
  uniform in `k` (`QSeries.Analytic.besselInt_norm_le`);
* `n77_ag2_W_two`: `W̃_{J(n)}(n) = C₀n^{−3/4}e^{√(Vn)}[(1 + κ_g/√n)sin(√(Vn) + 3π/8) −
  (κ_g/√n)cos(√(Vn) + 3π/8)] + O(n^{−7/4}e^{√(Vn)})`, `C₀ = (V/(6π²))^{1/4}`.
-/

@[expose] public section

open Complex Real Set Filter

noncomputable section

namespace MockTheta.N77

open MockTheta.V210 MockTheta.Z7 MockTheta.N71

/-- `ρ = √(V/(2n))`. -/
def n77_ag2_rho (n : ℕ) : ℝ := √(Vcl / (2 * n))

/-- `a = √(ρ/(4πn))`. -/
def n77_ag2_a (n : ℕ) : ℝ := √(n77_ag2_rho n / (4 * π * n))

/-- `C₀ = (V/(6π²))^{1/4}`. -/
def n77_ag2_C0 : ℝ := (Vcl / (6 * π ^ 2)) ^ (1 / 4 : ℝ)

lemma n77_ag2_rho_pos {n : ℕ} (hn : 1 ≤ n) : 0 < n77_ag2_rho n := by
  have : (0 : ℝ) < n := by exact_mod_cast hn
  have := n71_f_Vpos
  unfold n77_ag2_rho; positivity

lemma n77_ag2_rho_sq {n : ℕ} (hn : 1 ≤ n) : (n : ℝ) * n77_ag2_rho n ^ 2 = Vcl / 2 := by
  have : (0 : ℝ) < n := by exact_mod_cast hn
  have := n71_f_Vpos
  rw [n77_ag2_rho, Real.sq_sqrt (by positivity)]; field_simp

/-- `√2·nρ = √(Vn)`. -/
lemma n77_ag2_s_eq {n : ℕ} (hn : 1 ≤ n) : √(Vcl * n) = √2 * n * n77_ag2_rho n := by
  have h0 : (0 : ℝ) < n := by exact_mod_cast hn
  have hV := n71_f_Vpos
  have hρ := n77_ag2_rho_pos hn
  have hρ2 := n77_ag2_rho_sq hn
  have hl : 0 ≤ √(Vcl * n) := by positivity
  have hr : 0 ≤ √2 * n * n77_ag2_rho n := by positivity
  refine (pow_left_inj₀ hl hr two_ne_zero).1 ?_
  rw [Real.sq_sqrt (by positivity), mul_pow, mul_pow, Real.sq_sqrt (by norm_num)]
  nlinarith

/-- `ρ·(√2/2) = √V/(2√n)`. -/
lemma n77_ag2_rho_half {n : ℕ} (hn : 1 ≤ n) :
    n77_ag2_rho n * (√2 / 2) = √Vcl / (2 * √(n : ℝ)) := by
  have h0 : (0 : ℝ) < n := by exact_mod_cast hn
  have hV := n71_f_Vpos
  have hρ := n77_ag2_rho_pos hn
  have hρ2 := n77_ag2_rho_sq hn
  have hl : 0 ≤ n77_ag2_rho n * (√2 / 2) := by positivity
  have hr : 0 ≤ √Vcl / (2 * √(n : ℝ)) := by positivity
  refine (pow_left_inj₀ hl hr two_ne_zero).1 ?_
  rw [mul_pow, div_pow, div_pow, Real.sq_sqrt (by norm_num), mul_pow, Real.sq_sqrt hV.le,
    Real.sq_sqrt h0.le]
  field_simp
  nlinarith

/-- **The leading factor**: `τ₀(2π/(2nτ₀))^{1/2}/(2π) = √(ρ/(4πn))·e^{iπ/8}` for `τ₀ = ρe^{iπ/4}`,
`ρ, n > 0`. -/
lemma n77_ag2_lead_gen {n ρ : ℝ} (h0 : 0 < n) (hρ : 0 < ρ) :
    (ρ : ℂ) * cexp (((π / 4 : ℝ) : ℂ) * I) / (2 * π) *
      (2 * π / (2 * (n : ℂ) * ((ρ : ℂ) * cexp (((π / 4 : ℝ) : ℂ) * I)))) ^ (1 / 2 : ℂ) =
      ((√(ρ / (4 * π * n)) : ℝ) : ℂ) * cexp (((π / 8 : ℝ) : ℂ) * I) := by
  set E := cexp (((π / 4 : ℝ) : ℂ) * I)
  set a := √(ρ / (4 * π * n))
  have ha : a ^ 2 = ρ / (4 * π * n) := by simp only [a]; rw [Real.sq_sqrt (by positivity)]
  have ha0 : 0 < a := by simp only [a]; positivity
  set u := (2 * π / (2 * (n : ℂ) * ((ρ : ℂ) * E))) ^ (1 / 2 : ℂ)
  set u' : ℂ := ((2 * π * a / ρ : ℝ) : ℂ) * cexp (-(((π / 8 : ℝ) : ℂ) * I))
  have hq : 2 * π / (2 * (n : ℂ) * ((ρ : ℂ) * E)) =
      ((π / (n * ρ) : ℝ) : ℂ) * cexp (-(((π / 4 : ℝ) : ℂ) * I)) := by
    rw [Complex.exp_neg]
    have : (n : ℂ) ≠ 0 := by exact_mod_cast h0.ne'
    have : (ρ : ℂ) ≠ 0 := by exact_mod_cast hρ.ne'
    have : E ≠ 0 := Complex.exp_ne_zero _
    push_cast; field_simp
    simp only [E]; push_cast; ring_nf
  have hre_q : 0 < (2 * π / (2 * (n : ℂ) * ((ρ : ℂ) * E))).re := by
    rw [hq, Complex.re_ofReal_mul, show -(((π / 4 : ℝ) : ℂ) * I) = ((-(π / 4) : ℝ) : ℂ) * I by
      push_cast; ring, Complex.exp_ofReal_mul_I_re]
    have : 0 < Real.cos (-(π / 4)) := by
      rw [Real.cos_neg]; exact Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos],
        by linarith [Real.pi_pos]⟩
    have : 0 < π / (n * ρ) := by positivity
    positivity
  have hu2 : u ^ 2 = 2 * π / (2 * (n : ℂ) * ((ρ : ℂ) * E)) := by
    simp only [u]; rw [show (1 / 2 : ℂ) = (2 : ℂ)⁻¹ by norm_num]
    exact Complex.cpow_ofNat_inv_pow _ 2
  have hu'2 : u' ^ 2 = 2 * π / (2 * (n : ℂ) * ((ρ : ℂ) * E)) := by
    rw [hq]; simp only [u']
    rw [mul_pow, ← ofReal_pow, ← Complex.exp_nat_mul]
    have e1 : (2 * π * a / ρ) ^ 2 = π / (n * ρ) := by
      rw [div_pow, mul_pow, ha]; field_simp; ring
    rw [e1]; congr 2; push_cast; ring
  have hu'r : 0 < u'.re := by
    simp only [u']
    rw [Complex.re_ofReal_mul, show -(((π / 8 : ℝ) : ℂ) * I) = ((-(π / 8) : ℝ) : ℂ) * I by
      push_cast; ring, Complex.exp_ofReal_mul_I_re]
    have : 0 < Real.cos (-(π / 8)) := by
      rw [Real.cos_neg]; exact Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos],
        by linarith [Real.pi_pos]⟩
    have : 0 < 2 * π * a / ρ := by positivity
    positivity
  have hur : 0 < u.re := V189.re_cpow_half_pos hre_q
  have huu : u = u' := n77_ag1_sq_eq (hu2.trans hu'2.symm) hur hu'r
  rw [huu]
  simp only [u']
  have e8 : E * cexp (-(((π / 8 : ℝ) : ℂ) * I)) = cexp (((π / 8 : ℝ) : ℂ) * I) := by
    simp only [E]; rw [← Complex.exp_add]; congr 1; push_cast; ring
  have hπ : (π : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
  have hρc : (ρ : ℂ) ≠ 0 := by exact_mod_cast hρ.ne'
  calc (ρ : ℂ) * E / (2 * π) * (((2 * π * a / ρ : ℝ) : ℂ) * cexp (-(((π / 8 : ℝ) : ℂ) * I)))
      = (a : ℂ) * (E * cexp (-(((π / 8 : ℝ) : ℂ) * I))) := by push_cast; field_simp
    _ = _ := by rw [e8]

/-- The data at `n`: `τ₀ = ρe^{iπ/4}`, `nτ₀² = A₁`, `ξ = 2nτ₀ = √(Vn)(1 + i)`, `|ξ| = 2nρ`. -/
lemma n77_ag2_data {n : ℕ} (hn : 1 ≤ n) :
    let τ₀ : ℂ := (n77_ag2_rho n : ℂ) * cexp (((π / 4 : ℝ) : ℂ) * I)
    τ₀ ≠ 0 ∧ ((n : ℝ) : ℂ) * τ₀ ^ 2 = V211.A1 ∧
      2 * ((n : ℝ) : ℂ) * τ₀ = ((√(Vcl * n) : ℝ) : ℂ) * (1 + I) ∧
      ‖2 * ((n : ℝ) : ℂ) * τ₀‖ = 2 * n * n77_ag2_rho n ∧
      (2 * ((n : ℝ) : ℂ) * τ₀).re = √(Vcl * n) ∧ ‖τ₀‖ = n77_ag2_rho n := by
  intro τ₀
  have h0 : (0 : ℝ) < n := by exact_mod_cast hn
  have hρ := n77_ag2_rho_pos hn
  have hρ2 := n77_ag2_rho_sq hn
  have hE : cexp (((π / 4 : ℝ) : ℂ) * I) = ((√2 / 2 : ℝ) : ℂ) * (1 + I) := cexp_pi_four_I
  have hE2 : cexp (((π / 4 : ℝ) : ℂ) * I) ^ 2 = I := by
    rw [hE, mul_pow, ← ofReal_pow, div_pow, Real.sq_sqrt (by norm_num)]
    ring_nf; rw [Complex.I_sq]; push_cast; ring
  have hEn : ‖cexp (((π / 4 : ℝ) : ℂ) * I)‖ = 1 := Complex.norm_exp_ofReal_mul_I _
  have hs := n77_ag2_s_eq hn
  have hξ : 2 * ((n : ℝ) : ℂ) * τ₀ = ((√(Vcl * n) : ℝ) : ℂ) * (1 + I) := by
    simp only [τ₀]; rw [hE, hs]; push_cast; ring
  refine ⟨mul_ne_zero (by exact_mod_cast hρ.ne') (Complex.exp_ne_zero _), ?_, hξ, ?_, ?_, ?_⟩
  · simp only [τ₀]; rw [mul_pow, hE2, V211.A1]
    have : ((n : ℝ) : ℂ) * ((n77_ag2_rho n : ℝ) : ℂ) ^ 2 = ((Vcl / 2 : ℝ) : ℂ) := by
      rw [← hρ2]; push_cast; ring
    push_cast at this ⊢
    linear_combination I * this
  · simp only [τ₀]
    rw [norm_mul, norm_mul, norm_mul, hEn, Complex.norm_real, Complex.norm_real,
      Real.norm_of_nonneg hρ.le, Real.norm_of_nonneg h0.le, Complex.norm_ofNat]; ring
  · rw [hξ]; simp
  · simp only [τ₀]; rw [norm_mul, hEn, Complex.norm_real, Real.norm_of_nonneg hρ.le, mul_one]

/-- `ρ·|ξ| = V`, i.e. `ρ = V·X`. -/
lemma n77_ag2_rho_X {n : ℕ} (hn : 1 ≤ n) :
    n77_ag2_rho n = Vcl * (2 * n * n77_ag2_rho n)⁻¹ := by
  have h0 : (0 : ℝ) < n := by exact_mod_cast hn
  have hρ := n77_ag2_rho_pos hn
  have hρ2 := n77_ag2_rho_sq hn
  field_simp
  nlinarith

/-- The two-term phase: `1 − 3/(8ξ) + β₁τ₀ = 1 + (1 − i)κ_g/√n`. -/
lemma n77_ag2_phase {n : ℕ} (hn : 1 ≤ n) :
    1 + (-(3 / 8 : ℂ)) / (((√(Vcl * n) : ℝ) : ℂ) * (1 + I)) +
      V190.bP 1 * ((n77_ag2_rho n : ℂ) * cexp (((π / 4 : ℝ) : ℂ) * I)) =
      1 + (1 - I) * ((n77_ab2_kappa / √(n : ℝ) : ℝ) : ℂ) := by
  have h0 : (0 : ℝ) < n := by exact_mod_cast hn
  have hV := n71_f_Vpos
  have ha : 0 < √Vcl := Real.sqrt_pos.2 hV
  have hb : 0 < √(n : ℝ) := Real.sqrt_pos.2 h0
  have hE : cexp (((π / 4 : ℝ) : ℂ) * I) = ((√2 / 2 : ℝ) : ℂ) * (1 + I) := cexp_pi_four_I
  have hτ : (n77_ag2_rho n : ℂ) * (((√2 / 2 : ℝ) : ℂ) * (1 + I)) =
      ((√Vcl / (2 * √(n : ℝ)) : ℝ) : ℂ) * (1 + I) := by
    rw [← n77_ag2_rho_half hn]; push_cast; ring
  rw [hE, hτ, N75.n75_b2_bP1, Real.sqrt_mul hV.le, n77_ab2_kappa, Real.sqrt_mul (by norm_num)]
  have hI : (1 + I) ≠ 0 := by
    intro h; have := congrArg Complex.im h; simp at this
  have hac : ((√Vcl : ℝ) : ℂ) ≠ 0 := by exact_mod_cast ha.ne'
  have hbc : ((√(n : ℝ) : ℝ) : ℂ) ≠ 0 := by exact_mod_cast hb.ne'
  have h1I : (1 + I) * (1 - I) = 2 := by ring_nf; rw [Complex.I_sq]; ring
  have key : (-(3 / 8 : ℂ)) / (((√Vcl * √(n : ℝ) : ℝ) : ℂ) * (1 + I)) =
      -(3 : ℂ) * (1 - I) / (16 * ((√Vcl : ℝ) : ℂ) * ((√(n : ℝ) : ℝ) : ℂ)) := by
    rw [div_eq_div_iff (by push_cast; exact mul_ne_zero (mul_ne_zero hac hbc) hI)
      (by simp [hac, hbc])]
    push_cast
    linear_combination (-(3 : ℂ) * 8 * ((√Vcl : ℝ) : ℂ) * ((√(n : ℝ) : ℝ) : ℂ)) * h1I +
      (-27 * ((√Vcl : ℝ) : ℂ) * ((√(n : ℝ) : ℝ) : ℂ)) * Complex.I_sq
  rw [key]
  push_cast
  field_simp
  ring_nf
  rw [Complex.I_sq]
  ring

/-- `j!·xʲ ≤ 2x²q^{j−2}` for `2 ≤ j`, `jx ≤ q`, `x ≥ 0`. -/
lemma n77_ag2_fact_geom {x q : ℝ} (hx : 0 ≤ x) :
    ∀ j : ℕ, 2 ≤ j → j * x ≤ q → (j.factorial : ℝ) * x ^ j ≤ 2 * x ^ 2 * q ^ (j - 2) := by
  intro j hj
  induction j, hj using Nat.le_induction with
  | base => intro _; simp [Nat.factorial]
  | succ m hm ih =>
    intro hq
    have hq' : (m : ℝ) * x ≤ q := by
      have : (m : ℝ) * x ≤ ((m + 1 : ℕ) : ℝ) * x := by
        gcongr; exact_mod_cast Nat.le_succ m
      linarith
    have h := ih hq'
    have hq0 : 0 ≤ q := le_trans (by positivity) hq'
    rw [Nat.factorial_succ, show m + 1 - 2 = (m - 2) + 1 by omega, pow_succ, pow_succ]
    push_cast
    calc ((m : ℝ) + 1) * m.factorial * (x ^ m * x) = ((m + 1 : ℕ) * x) * (m.factorial * x ^ m) := by
          push_cast; ring
      _ ≤ q * (2 * x ^ 2 * q ^ (m - 2)) := by
          gcongr
      _ = _ := by ring

/-- Splitting off `j = 0, 1`. -/
lemma n77_ag2_sum_split (f : ℕ → ℂ) {J : ℕ} (hJ : 2 ≤ J) :
    ∑ j ∈ Finset.range J, f j = f 0 + f 1 + ∑ i ∈ Finset.range (J - 2), f (i + 2) := by
  obtain ⟨m, rfl⟩ : ∃ m, J = m + 2 := ⟨J - 2, by omega⟩
  rw [show m + 2 - 2 = m by omega, Finset.sum_range_succ', Finset.sum_range_succ']
  ring

/-- `J(n)·ρ/0.385 ≤ 0.93`. -/
lemma n77_ag2_J_rho {n : ℕ} (hn : 1 ≤ n) : (n71_f_J n : ℝ) * (n77_ag2_rho n / 0.385) ≤ 0.93 := by
  have h0 : (0 : ℝ) < n := by exact_mod_cast hn
  have hρ := n77_ag2_rho_pos hn
  have hρ2 := n77_ag2_rho_sq hn
  have hJ : (n71_f_J n : ℝ) ≤ √(n : ℝ) / 2 := Nat.floor_le (by positivity)
  have hsq : (√(n : ℝ) / 2 * n77_ag2_rho n) ^ 2 = Vcl / 8 := by
    rw [mul_pow, div_pow, Real.sq_sqrt h0.le]; nlinarith
  have hV := n71_c_V_bounds.2
  have hle : √(n : ℝ) / 2 * n77_ag2_rho n ≤ 0.35805 := by
    have hpos : 0 ≤ √(n : ℝ) / 2 * n77_ag2_rho n := by positivity
    nlinarith
  calc (n71_f_J n : ℝ) * (n77_ag2_rho n / 0.385) ≤ √(n : ℝ) / 2 * (n77_ag2_rho n / 0.385) := by
        gcongr
    _ = (√(n : ℝ) / 2 * n77_ag2_rho n) / 0.385 := by ring
    _ ≤ 0.35805 / 0.385 := by gcongr
    _ ≤ 0.93 := by norm_num

/-- `|𝔅_j(A₁, n)| ≤ ρ^{j+1}/(2π)·(π³/|ξ|)^{1/2}e^{√(Vn)}`, uniform in `j`. -/
lemma n77_ag2_bess_le {n : ℕ} (hn : 1 ≤ n) (j : ℕ) :
    ‖z7_bess V211.A1 n j‖ ≤ n77_ag2_rho n ^ (j + 1) / (2 * π) *
      (√(π ^ 3) * (2 * n * n77_ag2_rho n)⁻¹ ^ (1 / 2 : ℝ) * Real.exp (√(Vcl * n))) := by
  obtain ⟨h0', hA, -, hnξ, hre, hτn⟩ := n77_ag2_data hn
  set τ₀ : ℂ := (n77_ag2_rho n : ℂ) * cexp (((π / 4 : ℝ) : ℂ) * I)
  have h0 : (0 : ℝ) < n := by exact_mod_cast hn
  have hρ := n77_ag2_rho_pos hn
  have hπ := Real.pi_pos
  have hV := n71_f_Vpos
  have hs : 0 < √(Vcl * n) := Real.sqrt_pos.2 (by positivity)
  rw [n77_ag1_bess_int V211.A1 n j h0' hA, norm_mul, norm_div, norm_pow, hτn]
  have hn2 : ‖(2 * π : ℂ)‖ = 2 * π := by
    rw [norm_mul, Complex.norm_real, Complex.norm_ofNat, Real.norm_of_nonneg Real.pi_pos.le]
  rw [hn2]
  gcongr
  have hg : ∀ φ : ℝ, ‖cexp ((((j + 1 : ℕ) : ℤ) : ℂ) * φ * I)‖ ≤ 1 := fun φ ↦ by
    rw [show (((j + 1 : ℕ) : ℤ) : ℂ) * φ * I = ((((j + 1 : ℕ) : ℝ) * φ : ℝ) : ℂ) * I by
      push_cast; ring, Complex.norm_exp_ofReal_mul_I]
  have hreξ : 0 < (2 * ((n : ℝ) : ℂ) * τ₀).re := by rw [hre]; exact hs
  have h := QSeries.Analytic.besselInt_norm_le _ hg hreξ
  rw [hre] at h
  refine h.trans ?_
  gcongr
  -- `√(π³/(2√(Vn))) ≤ √(π³)·(2nρ)^{−1/2}`
  have hsn := n77_ag2_s_eq hn
  rw [Real.sqrt_div' _ (by positivity), div_eq_mul_inv]
  gcongr
  rw [Real.inv_rpow (by positivity), ← Real.sqrt_eq_rpow]
  apply inv_anti₀ (by positivity)
  apply Real.sqrt_le_sqrt
  rw [hsn]
  have : 1 ≤ √2 := Real.one_le_sqrt.2 (by norm_num)
  nlinarith [mul_pos h0 hρ]

/-- **The tail** `Σ_{2≤j<J(n)} β_j𝔅_j(A₁, n) = O(X^{7/2}e^{√(Vn)})`, `X = (2nρ)^{−1}`. -/
theorem n77_ag2_tail : ∃ K : ℝ, ∀ n : ℕ, 1 ≤ n →
    ‖∑ i ∈ Finset.range (n71_f_J n - 2), V190.bP (i + 2) * z7_bess V211.A1 n (i + 2)‖ ≤
      K * ((2 * n * n77_ag2_rho n)⁻¹ ^ (7 / 2 : ℝ) * Real.exp (√(Vcl * n))) := by
  obtain ⟨Kb, hKb⟩ := n71_z_P271a
  have hKb0 : 0 ≤ Kb := by have := (norm_nonneg _).trans (hKb 0); simpa using this
  have hπ := Real.pi_pos
  have hV := n71_f_Vpos
  set c : ℝ := Kb / (2 * π) * √(π ^ 3) * (2 / 0.385 ^ 2 / (1 - 0.93)) * Vcl ^ 3
  refine ⟨c, fun n hn ↦ ?_⟩
  have h0 : (0 : ℝ) < n := by exact_mod_cast hn
  set ρ := n77_ag2_rho n
  have hρ : 0 < ρ := n77_ag2_rho_pos hn
  set X := (2 * n * ρ)⁻¹
  have hX : 0 < X := by positivity
  set e := Real.exp (√(Vcl * n))
  set x := ρ / 0.385
  have hx : 0 ≤ x := by positivity
  set G := √(π ^ 3) * X ^ (1 / 2 : ℝ) * e
  have hG : 0 ≤ G := by positivity
  have hJ := n77_ag2_J_rho hn
  have hterm : ∀ i ∈ Finset.range (n71_f_J n - 2), ‖V190.bP (i + 2) * z7_bess V211.A1 n (i + 2)‖ ≤
      Kb / (2 * π) * ρ * G * (2 * x ^ 2 * 0.93 ^ i) := by
    intro i hi
    have hiJ : i + 2 < n71_f_J n := by have := Finset.mem_range.1 hi; omega
    rw [norm_mul]
    have h1 := hKb (i + 2)
    have h2 := n77_ag2_bess_le hn (i + 2)
    have hfx : ((i + 2).factorial : ℝ) * x ^ (i + 2) ≤ 2 * x ^ 2 * 0.93 ^ i := by
      have h := n77_ag2_fact_geom hx (i + 2) (by omega) (by
        refine le_trans ?_ hJ
        gcongr)
      simpa using h
    calc ‖V190.bP (i + 2)‖ * ‖z7_bess V211.A1 n (i + 2)‖
        ≤ (Kb * (i + 2).factorial * (1 / 0.385) ^ (i + 2)) * (ρ ^ (i + 2 + 1) / (2 * π) * G) := by
          gcongr
      _ = Kb / (2 * π) * ρ * G * (((i + 2).factorial : ℝ) * x ^ (i + 2)) := by
          simp only [x, div_pow, one_pow]; field_simp; ring
      _ ≤ _ := by gcongr
  refine (norm_sum_le _ _).trans ((Finset.sum_le_sum hterm).trans ?_)
  rw [← Finset.mul_sum, ← Finset.mul_sum]
  have hgeom : ∑ i ∈ Finset.range (n71_f_J n - 2), (0.93 : ℝ) ^ i ≤ 1 / (1 - 0.93) := by
    have := geom_sum_Ico_le_of_lt_one (m := 0) (n := n71_f_J n - 2) (x := (0.93 : ℝ))
      (by norm_num) (by norm_num)
    simpa using this
  have hρX : ρ = Vcl * X := n77_ag2_rho_X hn
  have hX72 : X ^ 3 * X ^ (1 / 2 : ℝ) = X ^ (7 / 2 : ℝ) := by
    rw [← Real.rpow_natCast, ← Real.rpow_add hX]; norm_num
  calc Kb / (2 * π) * ρ * G * (2 * x ^ 2 * ∑ i ∈ Finset.range (n71_f_J n - 2), (0.93 : ℝ) ^ i)
      ≤ Kb / (2 * π) * ρ * G * (2 * x ^ 2 * (1 / (1 - 0.93))) := by gcongr
    _ = c * (X ^ 3 * X ^ (1 / 2 : ℝ) * e) := by
        simp only [c, G, x]; rw [hρX]; ring
    _ = c * (X ^ (7 / 2 : ℝ) * e) := by rw [hX72]

/-- **`𝔅₀ + β₁𝔅₁` to two terms**: `|𝔅₀(A₁, n) + β₁𝔅₁(A₁, n) − ae^{iπ/8}e^ξ(1 + (1 − i)κ_g/√n)| ≤
K·X^{7/2}e^{√(Vn)}`, `ξ = √(Vn)(1 + i)`. -/
theorem n77_ag2_B01 : ∃ K : ℝ, ∃ N : ℕ, ∀ n : ℕ, N ≤ n → 1 ≤ n ∧
    ‖z7_bess V211.A1 n 0 + V190.bP 1 * z7_bess V211.A1 n 1 -
        (n77_ag2_a n : ℂ) * cexp (((π / 8 : ℝ) : ℂ) * I) *
          cexp (((√(Vcl * n) : ℝ) : ℂ) * (1 + I)) *
          (1 + (1 - I) * ((n77_ab2_kappa / √(n : ℝ) : ℝ) : ℂ))‖ ≤
      K * ((2 * n * n77_ag2_rho n)⁻¹ ^ (7 / 2 : ℝ) * Real.exp (√(Vcl * n))) := by
  obtain ⟨R1, hR1, K1, hK1⟩ := QSeries.Analytic.besselInt_asymp2 (c₀ := 1 / 2) one_half_pos
    (((0 + 1 : ℕ) : ℤ))
  obtain ⟨R2, hR2, K2, hK2⟩ := QSeries.Analytic.besselInt_asymp (c₀ := 1 / 2) one_half_pos
    (((1 + 1 : ℕ) : ℤ))
  have hV := n71_f_Vpos
  have hπ := Real.pi_pos
  set R := max R1 R2
  obtain ⟨N, hN⟩ : ∃ N : ℕ, ∀ n : ℕ, N ≤ n → 1 ≤ n ∧ R ≤ 2 * n * n77_ag2_rho n := by
    refine ⟨max 1 ⌈R ^ 2 / (2 * Vcl)⌉₊, fun n hn ↦ ⟨le_of_max_le_left hn, ?_⟩⟩
    have hn1 : 1 ≤ n := le_of_max_le_left hn
    have h0 : (0 : ℝ) < n := by exact_mod_cast hn1
    have hc : R ^ 2 / (2 * Vcl) ≤ n :=
      (Nat.le_ceil _).trans (by exact_mod_cast le_of_max_le_right hn)
    have hρ := n77_ag2_rho_pos hn1
    have hρ2 := n77_ag2_rho_sq hn1
    have hR0 : 0 < R := lt_of_lt_of_le hR1 (le_max_left _ _)
    have hsq : R ^ 2 ≤ (2 * n * n77_ag2_rho n) ^ 2 := by
      rw [div_le_iff₀ (by positivity)] at hc
      nlinarith
    exact (pow_le_pow_iff_left₀ hR0.le (by positivity) two_ne_zero).1 hsq
  set b1 := ‖V190.bP 1‖
  refine ⟨Vcl / (2 * π) * |K1| + b1 * Vcl ^ 2 / (2 * π) * |K2|, N, fun n hn ↦ ⟨(hN n hn).1, ?_⟩⟩
  obtain ⟨hn1, hRn⟩ := hN n hn
  obtain ⟨hτ0, hA, hξ, hnξ, hre, hτn⟩ := n77_ag2_data hn1
  set τ₀ : ℂ := (n77_ag2_rho n : ℂ) * cexp (((π / 4 : ℝ) : ℂ) * I)
  have h0 : (0 : ℝ) < n := by exact_mod_cast hn1
  set ρ := n77_ag2_rho n
  have hρ : 0 < ρ := n77_ag2_rho_pos hn1
  set X := (2 * n * ρ)⁻¹
  have hX : 0 < X := by positivity
  set ξ : ℂ := 2 * ((n : ℝ) : ℂ) * τ₀
  have hξc : 1 / 2 * ‖ξ‖ ≤ ξ.re := by
    rw [hnξ, hre, n77_ag2_s_eq hn1]
    have : 1 ≤ √2 := Real.one_le_sqrt.2 (by norm_num)
    nlinarith [mul_pos h0 hρ]
  have hξR1 : R1 ≤ ‖ξ‖ := by rw [hnξ]; exact (le_max_left _ _).trans hRn
  have hξR2 : R2 ≤ ‖ξ‖ := by rw [hnξ]; exact (le_max_right _ _).trans hRn
  have e1 := hK1 ξ hξR1 hξc
  have e2 := hK2 ξ hξR2 hξc
  rw [hnξ] at e1 e2
  have hb0 := n77_ag1_bess_int V211.A1 n 0 hτ0 hA
  have hb1 := n77_ag1_bess_int V211.A1 n 1 hτ0 hA
  set I1 := ∫ φ in (-π)..π, cexp (2 * (n : ℝ) * τ₀ * Real.cos φ) *
    cexp ((((0 + 1 : ℕ) : ℤ) : ℂ) * φ * I)
  set I2 := ∫ φ in (-π)..π, cexp (2 * (n : ℝ) * τ₀ * Real.cos φ) *
    cexp ((((1 + 1 : ℕ) : ℤ) : ℂ) * φ * I)
  set M := (2 * π / ξ) ^ (1 / 2 : ℂ) * cexp ξ
  have hc1 : (1 / 8 - ((((0 + 1 : ℕ) : ℤ) : ℂ)) ^ 2 / 2) = -(3 / 8 : ℂ) := by push_cast; ring
  rw [hc1] at e1
  -- the leading term
  have hL : τ₀ / (2 * π) * M = (n77_ag2_a n : ℂ) * cexp (((π / 8 : ℝ) : ℂ) * I) *
      cexp (((√(Vcl * n) : ℝ) : ℂ) * (1 + I)) := by
    have := n77_ag2_lead_gen h0 hρ
    simp only [M, ξ, τ₀]
    rw [← hξ, ← mul_assoc, this]
    rfl
  have hph := n77_ag2_phase hn1
  rw [← hξ] at hph
  have hdecomp : z7_bess V211.A1 n 0 + V190.bP 1 * z7_bess V211.A1 n 1 -
      τ₀ / (2 * π) * M * (1 + (1 - I) * ((n77_ab2_kappa / √(n : ℝ) : ℝ) : ℂ)) =
      τ₀ / (2 * π) * (I1 - M * (1 + (-(3 / 8 : ℂ)) / ξ)) +
        V190.bP 1 * (τ₀ ^ 2 / (2 * π) * (I2 - M)) := by
    rw [hb0, hb1, ← hph]
    simp only [zero_add, pow_one]
    ring
  rw [← hL, hdecomp]
  refine (norm_add_le _ _).trans ?_
  have hn2 : ‖(2 * π : ℂ)‖ = 2 * π := by
    rw [norm_mul, Complex.norm_real, Complex.norm_ofNat, Real.norm_of_nonneg Real.pi_pos.le]
  have hexp : ‖cexp ξ‖ = Real.exp (√(Vcl * n)) := by rw [Complex.norm_exp, hre]
  rw [norm_mul, norm_mul, norm_mul, norm_div, norm_div, norm_pow, hτn, hn2]
  rw [hexp] at e1 e2
  have hρX : ρ = Vcl * X := n77_ag2_rho_X hn1
  have h72a : X * X ^ (5 / 2 : ℝ) = X ^ (7 / 2 : ℝ) := by
    rw [← Real.rpow_one_add' hX.le (by norm_num)]; norm_num
  have h72b : X ^ 2 * X ^ (3 / 2 : ℝ) = X ^ (7 / 2 : ℝ) := by
    rw [← Real.rpow_natCast, ← Real.rpow_add hX]; norm_num
  have e1' : ‖I1 - M * (1 + (-(3 / 8 : ℂ)) / ξ)‖ ≤ |K1| * X ^ (5 / 2 : ℝ) *
      Real.exp (√(Vcl * n)) := by
    refine le_trans ?_ (e1.trans (by gcongr; exact le_abs_self _))
    simp only [M, I1, ξ]; rw [mul_assoc]
  have e2' : ‖I2 - M‖ ≤ |K2| * X ^ (3 / 2 : ℝ) * Real.exp (√(Vcl * n)) :=
    e2.trans (by gcongr; exact le_abs_self _)
  calc ρ / (2 * π) * ‖I1 - M * (1 + (-(3 / 8 : ℂ)) / ξ)‖ + b1 * (ρ ^ 2 / (2 * π) * ‖I2 - M‖)
      ≤ ρ / (2 * π) * (|K1| * X ^ (5 / 2 : ℝ) * Real.exp (√(Vcl * n))) +
          b1 * (ρ ^ 2 / (2 * π) * (|K2| * X ^ (3 / 2 : ℝ) * Real.exp (√(Vcl * n)))) := by
        gcongr
    _ = (Vcl / (2 * π) * |K1|) * (X * X ^ (5 / 2 : ℝ)) * Real.exp (√(Vcl * n)) +
          (b1 * Vcl ^ 2 / (2 * π) * |K2|) * (X ^ 2 * X ^ (3 / 2 : ℝ)) *
            Real.exp (√(Vcl * n)) := by rw [hρX]; ring
    _ = _ := by rw [h72a, h72b]; ring

end MockTheta.N77
