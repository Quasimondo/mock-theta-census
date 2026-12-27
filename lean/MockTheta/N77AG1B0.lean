module

public import MockTheta.N77AG1Bess
public import MockTheta.Theorem195
public import MockTheta.N44C83
public import MockTheta.N71FDefs
import Mathlib.Tactic

/-!
# The leading form of `𝔅₀(±iV/8, n)`

With `ρ = (V/(8n))^{1/2}`, `w = √(Vn)/2 = √2·nρ` and `a = (ρ/(4πn))^{1/2}`, the Bessel integral at
`τ₀ = ρe^{iπ/4}` (`nτ₀² = iV/8`, `ξ = 2nτ₀ = w(1 + i)`) gives (`n77_ag1_B0_lead`)

  `|𝔅₀(iV/8, n) − a·e^{iπ/8}e^{(1+i)w}| ≤ K·n^{−5/4}e^w`,

and `𝔅₀(−iV/8, n)` is its conjugate (`n77_ag1_bess_conj`). Here `τ₀(2π/ξ)^{1/2}/(2π) = ae^{iπ/8}`
(both square roots have positive real part), and `ρ·(2nρ)^{−3/2} = c·n^{−5/4}`.
-/

@[expose] public section

open Complex Real Set Filter

noncomputable section

namespace MockTheta.N77

open MockTheta.V210 MockTheta.Z7

lemma n77_ag1_bess_conj (A : ℂ) (n : ℝ) (j : ℕ) :
    z7_bess (starRingEnd ℂ A) n j = starRingEnd ℂ (z7_bess A n j) := by
  rw [z7_bess, z7_bess, Complex.conj_tsum]
  refine tsum_congr fun m ↦ ?_
  simp [map_div₀, map_pow, Complex.conj_ofReal]

/-- The square roots: `u² = v²` with `Re u, Re v > 0` gives `u = v`. -/
lemma n77_ag1_sq_eq {u v : ℂ} (h : u ^ 2 = v ^ 2) (hu : 0 < u.re) (hv : 0 < v.re) : u = v := by
  have hsum : u + v ≠ 0 := fun h' ↦ by
    have := congrArg Complex.re h'; simp at this; linarith
  have h0 : (u - v) * (u + v) = 0 := by linear_combination h
  exact sub_eq_zero.1 ((mul_eq_zero.1 h0).resolve_right hsum)

/-- `ρ = √(V/(8n))`. -/
def n77_ag1_rho (n : ℕ) : ℝ := √(Vcl / (8 * n))

/-- `a = √(ρ/(4πn))`. -/
def n77_ag1_a (n : ℕ) : ℝ := √(n77_ag1_rho n / (4 * π * n))

lemma n77_ag1_rho_pos {n : ℕ} (hn : 1 ≤ n) : 0 < n77_ag1_rho n := by
  have : (0 : ℝ) < n := by exact_mod_cast hn
  have := N71.n71_f_Vpos
  unfold n77_ag1_rho; positivity

lemma n77_ag1_rho_sq {n : ℕ} (hn : 1 ≤ n) : (n : ℝ) * n77_ag1_rho n ^ 2 = Vcl / 8 := by
  have : (0 : ℝ) < n := by exact_mod_cast hn
  have := N71.n71_f_Vpos
  rw [n77_ag1_rho, Real.sq_sqrt (by positivity)]; field_simp

lemma n77_ag1_w_eq {n : ℕ} (hn : 1 ≤ n) : N44.n44_wn n = √2 * n * n77_ag1_rho n := by
  have h0 : (0 : ℝ) < n := by exact_mod_cast hn
  have hV := N71.n71_f_Vpos
  have hρ := n77_ag1_rho_pos hn
  have hρ2 := n77_ag1_rho_sq hn
  rw [N44.n44_wn]
  have hl : 0 ≤ √(Vcl * n) / 2 := by positivity
  have hr : 0 ≤ √2 * n * n77_ag1_rho n := by positivity
  refine (pow_left_inj₀ hl hr two_ne_zero).1 ?_
  rw [div_pow, Real.sq_sqrt (by positivity), mul_pow, mul_pow, Real.sq_sqrt (by norm_num)]
  nlinarith

/-- `ρ(2nρ)^{−3/2} = c·n^{−5/4}`. -/
lemma n77_ag1_rho_pow {n : ℕ} (hn : 1 ≤ n) :
    n77_ag1_rho n * (2 * n * n77_ag1_rho n)⁻¹ ^ (3 / 2 : ℝ) =
      √(Vcl / 8) * (2 * √(Vcl / 8))⁻¹ ^ (3 / 2 : ℝ) * (n : ℝ) ^ (-(5 / 4 : ℝ)) := by
  have h0 : (0 : ℝ) < n := by exact_mod_cast hn
  have hV := N71.n71_f_Vpos
  have e1 : n77_ag1_rho n = √(Vcl / 8) * (n : ℝ) ^ (-(1 / 2 : ℝ)) := by
    rw [n77_ag1_rho, show Vcl / (8 * n) = Vcl / 8 * (n : ℝ)⁻¹ by field_simp,
      Real.sqrt_mul (by positivity), Real.sqrt_eq_rpow (n : ℝ)⁻¹, Real.inv_rpow h0.le,
      Real.rpow_neg h0.le]
  have e2 : (2 * n * n77_ag1_rho n)⁻¹ = (2 * √(Vcl / 8))⁻¹ * (n : ℝ) ^ (-(1 / 2 : ℝ)) := by
    rw [e1, show (2 : ℝ) * n * (√(Vcl / 8) * (n : ℝ) ^ (-(1 / 2 : ℝ))) =
      2 * √(Vcl / 8) * ((n : ℝ) * (n : ℝ) ^ (-(1 / 2 : ℝ))) by ring,
      show (n : ℝ) * (n : ℝ) ^ (-(1 / 2 : ℝ)) = (n : ℝ) ^ (1 / 2 : ℝ) by
        rw [show (1 / 2 : ℝ) = -(1 / 2) + 1 by norm_num, Real.rpow_add_one h0.ne']; ring,
      mul_inv, Real.rpow_neg h0.le]
  rw [e2, e1, Real.mul_rpow (by positivity) (by positivity), ← Real.rpow_mul h0.le]
  have : (n : ℝ) ^ (-(1 / 2 : ℝ)) * ((n : ℝ) ^ (-(1 / 2 : ℝ) * (3 / 2))) =
      (n : ℝ) ^ (-(5 / 4 : ℝ)) := by
    rw [← Real.rpow_add h0]; norm_num
  rw [← this]; ring

/-- **The leading form of `𝔅₀(iV/8, n)`**:
`|𝔅₀(iV/8, n) − a·e^{iπ/8}e^{(1+i)w}| ≤ K·n^{−5/4}e^w`. -/
theorem n77_ag1_B0_lead : ∃ K : ℝ, ∃ N : ℕ, ∀ n : ℕ, N ≤ n →
    ‖z7_bess (I * ((Vcl / 8 : ℝ) : ℂ)) n 0 - (n77_ag1_a n : ℂ) * cexp (((π / 8 : ℝ) : ℂ) * I) *
        cexp ((N44.n44_wn n : ℂ) * (1 + I))‖ ≤
      K * ((n : ℝ) ^ (-(5 / 4 : ℝ)) * Real.exp (N44.n44_wn n)) := by
  obtain ⟨R, hR, K, hK⟩ := n77_ag1_bess_asymp (c₀ := 1 / 2) one_half_pos 0
  have hV := N71.n71_f_Vpos
  set c := √(Vcl / 8) * (2 * √(Vcl / 8))⁻¹ ^ (3 / 2 : ℝ)
  -- `2nρ = 2√(Vn/8) → ∞`
  obtain ⟨N, hN⟩ : ∃ N : ℕ, ∀ n : ℕ, N ≤ n → 1 ≤ n ∧ R ≤ 2 * n * n77_ag1_rho n := by
    refine ⟨max 1 ⌈R ^ 2 / (Vcl / 2)⌉₊, fun n hn ↦ ⟨le_of_max_le_left hn, ?_⟩⟩
    have hn1 : 1 ≤ n := le_of_max_le_left hn
    have h0 : (0 : ℝ) < n := by exact_mod_cast hn1
    have hc : R ^ 2 / (Vcl / 2) ≤ n :=
      (Nat.le_ceil _).trans (by exact_mod_cast le_of_max_le_right hn)
    have hρ := n77_ag1_rho_pos hn1
    have hρ2 := n77_ag1_rho_sq hn1
    have hsq : R ^ 2 ≤ (2 * n * n77_ag1_rho n) ^ 2 := by
      rw [div_le_iff₀ (by positivity)] at hc
      nlinarith
    exact (pow_le_pow_iff_left₀ hR.le (by positivity) two_ne_zero).1 hsq
  refine ⟨|K| * c, N, fun n hn ↦ ?_⟩
  obtain ⟨hn1, hRn⟩ := hN n hn
  have h0 : (0 : ℝ) < n := by exact_mod_cast hn1
  set ρ := n77_ag1_rho n
  have hρ : 0 < ρ := n77_ag1_rho_pos hn1
  have hρ2 : (n : ℝ) * ρ ^ 2 = Vcl / 8 := n77_ag1_rho_sq hn1
  set w := N44.n44_wn n
  have hw : w = √2 * n * ρ := n77_ag1_w_eq hn1
  set a := n77_ag1_a n
  have ha : a ^ 2 = ρ / (4 * π * n) := by
    simp only [a, n77_ag1_a]; rw [Real.sq_sqrt (by positivity)]
  have ha0 : 0 < a := by simp only [a, n77_ag1_a]; positivity
  set E := cexp (((π / 4 : ℝ) : ℂ) * I)
  have hE : E = ((√2 / 2 : ℝ) : ℂ) * (1 + I) := cexp_pi_four_I
  have hE2 : E ^ 2 = I := by
    rw [hE, mul_pow, ← ofReal_pow, div_pow, Real.sq_sqrt (by norm_num)]
    ring_nf; rw [Complex.I_sq]; push_cast; ring
  set τ₀ : ℂ := (ρ : ℂ) * E
  have hτ0 : τ₀ ≠ 0 := mul_ne_zero (by exact_mod_cast hρ.ne') (Complex.exp_ne_zero _)
  have hA : ((n : ℝ) : ℂ) * τ₀ ^ 2 = I * ((Vcl / 8 : ℝ) : ℂ) := by
    simp only [τ₀]; rw [mul_pow, hE2, ← hρ2]; push_cast; ring
  have hξ : 2 * ((n : ℝ) : ℂ) * τ₀ = ((2 * n * ρ : ℝ) : ℂ) * E := by simp only [τ₀]; push_cast; ring
  have hξw : 2 * ((n : ℝ) : ℂ) * τ₀ = (w : ℂ) * (1 + I) := by
    rw [hξ, hE, hw]; push_cast
    rw [show (2 : ℂ) * n * ρ * (√2 / 2 * (1 + I)) = √2 * n * ρ * (1 + I) by ring]
  have hnξ : ‖2 * ((n : ℝ) : ℂ) * τ₀‖ = 2 * n * ρ := by
    rw [hξ, norm_mul, Complex.norm_real, Real.norm_of_nonneg (by positivity),
      Complex.norm_exp_ofReal_mul_I, mul_one]
  have hreξ : (2 * ((n : ℝ) : ℂ) * τ₀).re = w := by rw [hξw]; simp
  have hc0 : 1 / 2 * ‖2 * ((n : ℝ) : ℂ) * τ₀‖ ≤ (2 * ((n : ℝ) : ℂ) * τ₀).re := by
    rw [hnξ, hreξ, hw]
    have : 1 ≤ √2 := Real.one_le_sqrt.2 (by norm_num)
    nlinarith [mul_pos h0 hρ]
  have h := hK (I * ((Vcl / 8 : ℝ) : ℂ)) n τ₀ hτ0 hA (by rw [hnξ]; exact hRn) hc0
  -- the leading term
  have hlead : τ₀ ^ (0 + 1) / (2 * π) * ((2 * π / (2 * ((n : ℝ) : ℂ) * τ₀)) ^ (1 / 2 : ℂ) *
      cexp (2 * ((n : ℝ) : ℂ) * τ₀)) =
        (a : ℂ) * cexp (((π / 8 : ℝ) : ℂ) * I) * cexp ((w : ℂ) * (1 + I)) := by
    set u := (2 * π / (2 * ((n : ℝ) : ℂ) * τ₀)) ^ (1 / 2 : ℂ)
    set u' : ℂ := ((2 * π * a / ρ : ℝ) : ℂ) * cexp (-(((π / 8 : ℝ) : ℂ) * I))
    have hq : 2 * π / (2 * ((n : ℝ) : ℂ) * τ₀) =
        ((π / (n * ρ) : ℝ) : ℂ) * cexp (-(((π / 4 : ℝ) : ℂ) * I))
        := by
      rw [hξ, Complex.exp_neg]
      have : ((n : ℝ) : ℂ) ≠ 0 := by exact_mod_cast h0.ne'
      have : (ρ : ℂ) ≠ 0 := by exact_mod_cast hρ.ne'
      have : E ≠ 0 := Complex.exp_ne_zero _
      push_cast; field_simp
      simp only [E]; push_cast; ring_nf
    have hre_q : 0 < (2 * π / (2 * ((n : ℝ) : ℂ) * τ₀)).re := by
      rw [hq, Complex.re_ofReal_mul, show -(((π / 4 : ℝ) : ℂ) * I) = ((-(π / 4) : ℝ) : ℂ) * I by
        push_cast; ring, Complex.exp_ofReal_mul_I_re]
      have : 0 < Real.cos (-(π / 4)) := by
        rw [Real.cos_neg]; exact Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos],
          by linarith [Real.pi_pos]⟩
      have : 0 < π / (n * ρ) := by positivity
      positivity
    have hu2 : u ^ 2 = 2 * π / (2 * ((n : ℝ) : ℂ) * τ₀) := by
      simp only [u]; rw [show (1 / 2 : ℂ) = (2 : ℂ)⁻¹ by norm_num]
      exact Complex.cpow_ofNat_inv_pow _ 2
    have hu'2 : u' ^ 2 = 2 * π / (2 * ((n : ℝ) : ℂ) * τ₀) := by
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
    rw [huu, hξw]
    simp only [u', τ₀, zero_add, pow_one]
    have e8 : E * cexp (-(((π / 8 : ℝ) : ℂ) * I)) = cexp (((π / 8 : ℝ) : ℂ) * I) := by
      simp only [E]; rw [← Complex.exp_add]; congr 1; push_cast; ring
    have hπ : (π : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
    have hρc : (ρ : ℂ) ≠ 0 := by exact_mod_cast hρ.ne'
    calc (ρ : ℂ) * E / (2 * π) * (((2 * π * a / ρ : ℝ) : ℂ) * cexp (-(((π / 8 : ℝ) : ℂ) * I)) *
          cexp ((w : ℂ) * (1 + I)))
        = (a : ℂ) * (E * cexp (-(((π / 8 : ℝ) : ℂ) * I))) * cexp ((w : ℂ) * (1 + I)) := by
          push_cast; field_simp
      _ = _ := by rw [e8]
  rw [hlead, hnξ, Complex.norm_exp, hreξ, pow_one, norm_mul, Complex.norm_real,
    Complex.norm_exp_ofReal_mul_I, mul_one, Real.norm_of_nonneg hρ.le] at h
  refine h.trans ?_
  have hp := n77_ag1_rho_pow hn1
  calc K * ρ * ((2 * n * ρ)⁻¹ ^ (3 / 2 : ℝ) * Real.exp w)
      = K * (ρ * (2 * n * ρ)⁻¹ ^ (3 / 2 : ℝ)) * Real.exp w := by ring
    _ = K * c * ((n : ℝ) ^ (-(5 / 4 : ℝ)) * Real.exp w) := by rw [hp]; ring
    _ ≤ _ := mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right (le_abs_self _) (by positivity)) (by positivity)

end MockTheta.N77
