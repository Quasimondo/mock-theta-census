module

public import MockTheta.Theorem242
public import QSeries.Analytic.QPochhammerHolo
import Mathlib.Tactic

/-!
# v231 Lemma P300 (a) at `z = 1`: the terms of `F(1; q)` as an analytic function of the block

For odd `m`, `ζ^m = 1`, `t > 0`, `Q = e^{−mt}`, `0 ≤ r < m` and complex `x`:
`f_r(x) = ζ^{r(r+1)/2}·e^{−t(mx+r)(mx+r+1)/2}·Π_{ρ=1}^{m} (u⁰_ρ; Q)_∞/(u_ρ(x); Q)_∞` with
`u⁰_ρ = −ζ^ρe^{−ρt}`, `u_ρ(x) = −ζ^ρe^{−(ρ + mε_ρ)t}e^{−mtx}`, `ε_ρ = 1` for `ρ ≤ r`, else `0`.
Lemma P300 (a) at `z = 1`: `f_r(j) = q^{n(n+1)/2}(−q; q)_n` for `n = jm + r`, `q = ζe^{−t}`;
and `f_r` is holomorphic on `Re x > −1/(2m)`, where every `|u_ρ(x)| < 1`.
-/

@[expose] public section

open Complex Finset
open scoped Real

noncomputable section

namespace MockTheta.Z8

open MockTheta.V231 QSeries.Analytic

/-- `ε_ρ = 1` for `ρ ≤ r`, `0` otherwise. -/
def z8_eps (r ρ : ℕ) : ℝ := if ρ ≤ r then 1 else 0

/-- `Q = e^{−mt}`. -/
def z8_Q (m : ℕ) (t : ℝ) : ℂ := cexp (-((m : ℂ) * t))

/-- `u⁰_ρ = −ζ^ρ e^{−ρt}`. -/
def z8_u0 (ζ : ℂ) (t : ℝ) (ρ : ℕ) : ℂ := -ζ ^ ρ * cexp (-((ρ : ℂ) * t))

/-- `θ_ρ = ρ + m ε_ρ`. -/
def z8_th (m r ρ : ℕ) : ℝ := ρ + m * z8_eps r ρ

/-- `u_ρ(x) = −ζ^ρ e^{−θ_ρ t} e^{−mtx}`. -/
def z8_u (m : ℕ) (ζ : ℂ) (t : ℝ) (r ρ : ℕ) (x : ℂ) : ℂ :=
  -ζ ^ ρ * cexp (-((z8_th m r ρ : ℂ) * t)) * cexp (-((m : ℂ) * t * x))

/-- `f_r(x)`. -/
def z8_f (m : ℕ) (ζ : ℂ) (t : ℝ) (r : ℕ) (x : ℂ) : ℂ :=
  ζ ^ (r * (r + 1) / 2) * cexp (-((t : ℂ) * ((m * x + r) * (m * x + r + 1))) / 2) *
    ∏ ρ ∈ range m, qPochhammerInf (z8_u0 ζ t (ρ + 1)) (z8_Q m t) /
      qPochhammerInf (z8_u m ζ t r (ρ + 1) x) (z8_Q m t)

lemma z8_norm_Q {m : ℕ} (hm : 0 < m) {t : ℝ} (ht : 0 < t) : ‖z8_Q m t‖ < 1 := by
  rw [z8_Q, Complex.norm_exp]
  have : (-((m : ℂ) * t)).re = -(m * t) := by simp
  rw [this, Real.exp_lt_one_iff]
  have : (0 : ℝ) < m := by exact_mod_cast hm
  nlinarith

lemma z8_pow_q (ζ : ℂ) (t : ℝ) (n : ℕ) :
    (ζ * cexp (-(t : ℂ))) ^ n = ζ ^ n * cexp (-((n : ℂ) * t)) := by
  rw [mul_pow, ← Complex.exp_nat_mul]; congr 2; ring

lemma z8_one_sub_u0 {m : ℕ} {ζ : ℂ} (hζ : ζ ^ m = 1) (t : ℝ) (k N : ℕ) :
    1 - z8_u0 ζ t k * z8_Q m t ^ N = 1 + (ζ * cexp (-(t : ℂ))) ^ (N * m + k) := by
  rw [z8_pow_q, z8_u0, z8_Q, pow_add, pow_mul', hζ, one_pow, one_mul, ← Complex.exp_nat_mul]
  have : cexp (-((k : ℂ) * t)) * cexp (N * -((m : ℂ) * t)) =
      cexp (-(((N * m + k : ℕ) : ℂ) * t)) := by
    rw [← Complex.exp_add]; congr 1; push_cast; ring
  linear_combination ζ ^ k * this

lemma z8_pochN_add (q : ℂ) (n k : ℕ) :
    pochN q (n + k) = pochN q n * ∏ i ∈ range k, (1 + q ^ (n + i + 1)) := by
  rw [pochN, pochN, prod_range_add]

/-- `(−q; q)_{jm+r} = Π_ρ (u⁰_ρ; Q)_{j+ε_ρ}`. -/
theorem z8_poch_blocks {m r : ℕ} {ζ : ℂ} (hζ : ζ ^ m = 1) (hr : r < m) (t : ℝ) (j : ℕ) :
    pochN (ζ * cexp (-(t : ℂ))) (j * m + r) =
      ∏ ρ ∈ range m, qPochhammer (z8_u0 ζ t (ρ + 1)) (z8_Q m t) (j + if ρ < r then 1 else 0) := by
  set q := ζ * cexp (-(t : ℂ))
  have hm : m = r + (m - r) := by omega
  induction j with
  | zero =>
    rw [hm, prod_range_add]
    have h1 : ∀ ρ ∈ range r, qPochhammer (z8_u0 ζ t (ρ + 1)) (z8_Q m t)
        (0 + if ρ < r then 1 else 0) = 1 + q ^ (ρ + 1) := fun ρ hρ ↦ by
      rw [ite_eq_left (mem_range.1 hρ)]
      simp only [qPochhammer, zero_add, range_one, prod_singleton]
      have := z8_one_sub_u0 hζ t (ρ + 1) 0
      simpa using this
    have h2 : ∀ i ∈ range (m - r), qPochhammer (z8_u0 ζ t (r + i + 1)) (z8_Q m t)
        (0 + if r + i < r then 1 else 0) = 1 := fun i _ ↦ by
      rw [ite_eq_right (by omega)]; simp [qPochhammer]
    rw [← hm, prod_congr rfl h1, prod_congr rfl h2, prod_const_one, mul_one, zero_mul, zero_add]
    rfl
  | succ j ih =>
    have e1 : (j + 1) * m + r = (j * m + r) + m := by ring
    rw [e1, z8_pochN_add, ih]
    have e2 : ∀ ρ ∈ range m, qPochhammer (z8_u0 ζ t (ρ + 1)) (z8_Q m t)
        (j + 1 + if ρ < r then 1 else 0) =
        qPochhammer (z8_u0 ζ t (ρ + 1)) (z8_Q m t) (j + if ρ < r then 1 else 0) *
          (1 - z8_u0 ζ t (ρ + 1) * z8_Q m t ^ (j + if ρ < r then 1 else 0)) := fun ρ _ ↦ by
      rw [show j + 1 + (if ρ < r then 1 else 0) = (j + if ρ < r then 1 else 0) + 1 by
        split_ifs <;> omega]
      simp only [qPochhammer, prod_range_succ]
    rw [prod_congr rfl e2, prod_mul_distrib]
    congr 1
    -- the new block
    have hm' : m = (m - r) + r := by omega
    have sp1 : ∀ g : ℕ → ℂ, ∏ i ∈ range m, g i =
        (∏ i ∈ range r, g i) * ∏ i ∈ range (m - r), g (r + i) := fun g ↦ by
      rw [← prod_range_add, ← hm]
    have sp2 : ∀ g : ℕ → ℂ, ∏ i ∈ range m, g i =
        (∏ i ∈ range (m - r), g i) * ∏ i ∈ range r, g (m - r + i) := fun g ↦ by
      rw [← prod_range_add, ← hm']
    conv_lhs => rw [sp2]
    conv_rhs => rw [sp1]
    rw [mul_comm]
    congr 1
    · refine prod_congr rfl fun i hi ↦ ?_
      rw [ite_eq_left (mem_range.1 hi), z8_one_sub_u0 hζ]
      congr 2
      rw [add_mul, one_mul]
      generalize j * m = A
      omega
    · refine prod_congr rfl fun i hi ↦ ?_
      rw [ite_eq_right (by omega), add_zero, z8_one_sub_u0 hζ]
      congr 2
      generalize j * m = A
      omega

lemma z8_th_ge {m r ρ : ℕ} (hρ : 1 ≤ ρ) : 1 ≤ z8_th m r ρ := by
  unfold z8_th z8_eps
  have : (1 : ℝ) ≤ ρ := by exact_mod_cast hρ
  have : (0 : ℝ) ≤ m := by positivity
  split_ifs <;> nlinarith

/-- `|u_ρ(x)| < 1` for `ρ ≥ 1` and `Re x > −1/(2m)`. -/
lemma z8_norm_u_lt {m : ℕ} (hm : 0 < m) {ζ : ℂ} (hζ : ζ ^ m = 1) {t : ℝ} (ht : 0 < t)
    (r : ℕ) {ρ : ℕ} (hρ : 1 ≤ ρ) {x : ℂ} (hx : -(1 / (2 * (m : ℝ))) < x.re) :
    ‖z8_u m ζ t r ρ x‖ < 1 := by
  have hζ1 : ‖ζ‖ = 1 := by
    have := congrArg norm hζ
    rwa [norm_pow, norm_one, pow_eq_one_iff_of_nonneg (norm_nonneg _) hm.ne'] at this
  rw [z8_u, norm_mul, norm_mul, norm_neg, norm_pow, hζ1, one_pow, one_mul, Complex.norm_exp,
    Complex.norm_exp, ← Real.exp_add, Real.exp_lt_one_iff]
  have hm' : (0 : ℝ) < m := by exact_mod_cast hm
  have h1 := z8_th_ge (m := m) (r := r) hρ
  have e : (-((z8_th m r ρ : ℂ) * t)).re + (-((m : ℂ) * t * x)).re =
      -(z8_th m r ρ * t) - m * t * x.re := by simp; ring
  rw [e]
  have : -(1 / 2 : ℝ) < m * x.re := by
    have := mul_lt_mul_of_pos_left hx hm'
    rwa [show (m : ℝ) * -(1 / (2 * m)) = -(1 / 2) by field_simp] at this
  nlinarith

/-- The open half-plane `Re x > −1/(2m)`. -/
def z8_Om (m : ℕ) : Set ℂ := {x | -(1 / (2 * (m : ℝ))) < x.re}

lemma z8_isOpen_Om (m : ℕ) : IsOpen (z8_Om m) := isOpen_lt continuous_const continuous_re

lemma z8_qpi_ne {m : ℕ} (hm : 0 < m) {t : ℝ} (ht : 0 < t) {a : ℂ} (ha : ‖a‖ < 1) :
    qPochhammerInf a (z8_Q m t) ≠ 0 := by
  refine qPochhammerInf_ne_zero a (z8_norm_Q hm ht) fun i h ↦ ?_
  have : ‖a * z8_Q m t ^ i‖ < 1 := by
    rw [norm_mul, norm_pow]
    calc ‖a‖ * ‖z8_Q m t‖ ^ i ≤ ‖a‖ * 1 := by
          gcongr; exact pow_le_one₀ (norm_nonneg _) (z8_norm_Q hm ht).le
      _ < 1 := by rw [mul_one]; exact ha
  rw [h, norm_one] at this; exact lt_irrefl _ this

/-- `f_r` is holomorphic on `Re x > −1/(2m)`. -/
theorem z8_differentiableOn_f {m : ℕ} (hm : 0 < m) {ζ : ℂ} (hζ : ζ ^ m = 1) {t : ℝ}
    (ht : 0 < t) (r : ℕ) : DifferentiableOn ℂ (z8_f m ζ t r) (z8_Om m) := by
  intro x hx
  refine DifferentiableAt.differentiableWithinAt ?_
  unfold z8_f
  refine DifferentiableAt.mul (by fun_prop) ?_
  refine DifferentiableAt.fun_finsetProd fun ρ _ ↦ ?_
  refine (differentiableAt_const _).div ?_
    (z8_qpi_ne hm ht (z8_norm_u_lt hm hζ ht r (Nat.le_add_left 1 ρ) hx))
  have hd := (differentiable_qPochhammerInf (z8_norm_Q hm ht)).differentiableAt
    (x := z8_u m ζ t r (ρ + 1) x)
  exact hd.comp x (by unfold z8_u; fun_prop)

/-- `n(n+1)/2 ≡ r(r+1)/2 (mod m)` for `n = jm + r`, `m` odd. -/
lemma z8_tri_mod {m : ℕ} (hodd : Odd m) (j r : ℕ) :
    ∃ K : ℕ, (j * m + r) * (j * m + r + 1) / 2 = r * (r + 1) / 2 + m * K := by
  obtain ⟨a, ha⟩ := Nat.even_mul_succ_self r
  have hB : Even (j * (j * m + 2 * r + 1)) := by
    rcases Nat.even_or_odd j with hj | hj
    · exact hj.mul_right _
    · refine Even.mul_left ?_ _
      have : Odd (j * m) := hj.mul hodd
      obtain ⟨c, hc⟩ := this
      exact ⟨c + r + 1, by omega⟩
  obtain ⟨b, hb⟩ := hB
  refine ⟨b, ?_⟩
  have e : (j * m + r) * (j * m + r + 1) = r * (r + 1) + m * (j * (j * m + 2 * r + 1)) := by ring
  rw [e, ha, hb, show m * (b + b) = 2 * (m * b) by ring]
  omega

/-- **Lemma P300 (a)** at `z = 1`: `f_r(j) = q^{n(n+1)/2}(−q; q)_n`, `n = jm + r`. -/
theorem z8_f_nat {m : ℕ} (hodd : Odd m) {ζ : ℂ} (hζ : ζ ^ m = 1) {t : ℝ} (ht : 0 < t)
    {r : ℕ} (hr : r < m) (j : ℕ) :
    z8_f m ζ t r j = (ζ * cexp (-(t : ℂ))) ^ ((j * m + r) * (j * m + r + 1) / 2) *
      pochN (ζ * cexp (-(t : ℂ))) (j * m + r) := by
  have hm := hodd.pos
  rw [z8_poch_blocks hζ hr t j, z8_f]
  congr 1
  · obtain ⟨K, hK⟩ := z8_tri_mod hodd j r
    rw [z8_pow_q, hK, pow_add, pow_mul, hζ, one_pow, mul_one, ← hK]
    congr 2
    have h3 : ((((j * m + r) * (j * m + r + 1) / 2 : ℕ) : ℂ)) =
        ((j * m + r) * (j * m + r + 1) : ℕ) / 2 := by
      rw [Nat.cast_div_charZero (Nat.even_mul_succ_self _).two_dvd]; push_cast; ring
    rw [h3]; push_cast; ring
  · refine prod_congr rfl fun ρ _ ↦ ?_
    have hQ := z8_norm_Q hm ht
    have hu : z8_u0 ζ t (ρ + 1) * z8_Q m t ^ (j + if ρ < r then 1 else 0) =
        z8_u m ζ t r (ρ + 1) j := by
      rw [z8_u0, z8_u, z8_Q, z8_th, z8_eps, ← Complex.exp_nat_mul]
      rw [mul_assoc, mul_assoc, ← Complex.exp_add, ← Complex.exp_add]
      congr 2
      by_cases h : ρ < r
      · rw [ite_eq_left h, ite_eq_left (by omega)]; push_cast; ring
      · rw [ite_eq_right h, ite_eq_right (by omega)]; push_cast; ring
    have hx : -(1 / (2 * (m : ℝ))) < (j : ℂ).re := by
      simp only [natCast_re]
      have : (0 : ℝ) ≤ j := by positivity
      have : 0 < 1 / (2 * (m : ℝ)) := by positivity
      linarith
    have hne := z8_qpi_ne hm ht (z8_norm_u_lt hm hζ ht r (Nat.le_add_left 1 ρ) hx)
    rw [div_eq_iff hne, ← hu, ← qPochhammerInf_eq_qPochhammer_mul _ hQ]

end MockTheta.Z8
