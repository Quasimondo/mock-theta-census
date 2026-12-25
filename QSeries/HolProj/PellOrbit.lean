module

public import Mathlib.Analysis.SpecificLimits.Normed
public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Mathlib.Algebra.Order.Archimedean.Basic
import Mathlib.Tactic

/-!
# Sums over the points of a Pell conic, by orbits of a unit

For `D > 0` the integer points of `dy² − x² = D` carry the action of a unit `ε = a + b√d`
(`a² − db² = 1`), `(x, y) ↦ (ax + dby, bx + ay)`. If `a − 1 = bc`, the cone `|x| < cy`, `y > 0`,
is a fundamental domain for this action on the branch `y > 0` (`x = ±cy` are its boundary rays).
The quantity `√d|y| − |x|` is `min(α, β)` with `α = x + √d y`, `β = √d y − x` (for `y > 0`), and
along an orbit `α`, `β` are multiplied by `ε`, `ε⁻¹`; so its weighted sum over an orbit is a pair
of geometric series. This is the arithmetic part of the evaluation of the holomorphic projection of
`θ·ℋ̂` (Zagier's class-number series times a unary theta series).

* `hasSum_orbit_min`: `Σ_{n∈ℤ} σⁿ min(εⁿα, ε⁻ⁿβ) = ((α+β)/2)(1 + σ/ε)/(1 − σ/ε) − |α − β|/2` for
  `σ = ±1`, `α, β > 0`, `ε⁻¹ < α/β < ε`;
* `PellData`, `PellData.perm`: the unit and its action as a permutation of `ℤ²`;
* `PellData.hasSum_indicator`: for an invariant set `S` of points of `dy² − x² = D` without
  points on the rays `x = ±cy` and a weight with `wt(εp) = σ wt(p)`, `wt(−p) = wt(p)`:
  `Σ_{p ∈ S} wt(p)(√d|y| − |x|) = 2 Σ_{p ∈ S, y > 0, |x| < cy} wt(p)(κy − |x|)`,
  `κ = √d(1 + σ/ε)/(1 − σ/ε)`; `κ = c` for `σ = −1` and `κ = d/c` for `σ = 1`
  (`PellData.kappa_neg_one`, `PellData.kappa_one`).
-/

@[expose] public section

noncomputable section

open Real Finset

namespace QSeries.HolProj

/-! ## The orbit sum -/

lemma zpow_neg_one_sq {σ : ℝ} (hσ : σ = 1 ∨ σ = -1) (n : ℤ) : σ ^ (-n) = σ ^ n := by
  rcases hσ with rfl | rfl
  · simp
  · rw [zpow_neg, ← one_div, div_eq_iff (zpow_ne_zero _ (by norm_num)), ← zpow_add₀ (by norm_num),
      ← two_mul, zpow_mul]
    norm_num

/-- The orbit sum in the case `α ≥ β`. -/
lemma hasSum_orbit_min_of_le {e σ α β : ℝ} (he : 1 < e) (hσ : σ = 1 ∨ σ = -1) (hβ : 0 < β)
    (hle : β ≤ α) (h1 : α < e * β) :
    HasSum (fun n : ℤ ↦ σ ^ n * min (e ^ n * α) (e ^ (-n) * β))
      ((β + σ / e * α) / (1 - σ / e)) := by
  have he0 : 0 < e := by linarith
  have hr : |σ / e| < 1 := by
    rw [abs_div, abs_of_pos he0, div_lt_one he0]
    rcases hσ with rfl | rfl <;> norm_num <;> linarith
  have hr1 : 1 - σ / e ≠ 0 := by
    intro h
    have : σ / e = 1 := by linarith
    rw [this] at hr; norm_num at hr
  have hg := hasSum_geometric_of_abs_lt_one hr
  have hpos : HasSum (fun n : ℕ ↦ σ ^ (n : ℤ) * min (e ^ (n : ℤ) * α) (e ^ (-(n : ℤ)) * β))
      (β / (1 - σ / e)) := by
    have : (fun n : ℕ ↦ σ ^ (n : ℤ) * min (e ^ (n : ℤ) * α) (e ^ (-(n : ℤ)) * β)) =
        fun n : ℕ ↦ (σ / e) ^ n * β := by
      funext n
      have hm : e ^ (-(n : ℤ)) * β ≤ e ^ (n : ℤ) * α := by
        have h1 : 1 ≤ e ^ (n : ℤ) := one_le_zpow₀ he.le (by positivity)
        have h2 : e ^ (-(n : ℤ)) ≤ 1 := zpow_le_one_of_nonpos₀ he.le (by simp)
        nlinarith
      rw [min_eq_right hm, zpow_neg, zpow_natCast, zpow_natCast, div_pow, div_eq_mul_inv]
      ring
    rw [this]
    convert hg.mul_right β using 1
    ring
  have hneg : HasSum (fun n : ℕ ↦ σ ^ (-((n : ℤ) + 1)) *
      min (e ^ (-((n : ℤ) + 1)) * α) (e ^ (-(-((n : ℤ) + 1))) * β))
      (σ / e * α / (1 - σ / e)) := by
    have : (fun n : ℕ ↦ σ ^ (-((n : ℤ) + 1)) *
        min (e ^ (-((n : ℤ) + 1)) * α) (e ^ (-(-((n : ℤ) + 1))) * β)) =
        fun n : ℕ ↦ (σ / e) ^ n * (σ / e * α) := by
      funext n
      have hu : e ≤ e ^ ((n : ℤ) + 1) := by
        rw [zpow_add_one₀ he0.ne', zpow_natCast]
        exact le_mul_of_one_le_left he0.le (one_le_pow₀ he.le)
      set u := e ^ ((n : ℤ) + 1) with hu_def
      have hu0 : 0 < u := by linarith
      have hm : e ^ (-((n : ℤ) + 1)) * α ≤ e ^ (-(-((n : ℤ) + 1))) * β := by
        rw [neg_neg, zpow_neg, ← hu_def, inv_mul_le_iff₀ hu0]
        have h4 : e * β ≤ u * β := mul_le_mul_of_nonneg_right hu hβ.le
        have h5 : 1 * (u * β) ≤ u * (u * β) :=
          mul_le_mul_of_nonneg_right (by linarith) (by positivity)
        linarith
      rw [min_eq_left hm, zpow_neg_one_sq hσ, zpow_neg, ← hu_def, hu_def,
        zpow_add_one₀ (by rcases hσ with rfl | rfl <;> norm_num), zpow_add_one₀ he0.ne',
        zpow_natCast, zpow_natCast, div_pow, div_eq_mul_inv, div_eq_mul_inv]
      ring
    rw [this]
    convert hg.mul_right (σ / e * α) using 1
    ring
  have := HasSum.of_nat_of_neg_add_one
    (f := fun n : ℤ ↦ σ ^ n * min (e ^ n * α) (e ^ (-n) * β)) hpos hneg
  rwa [← add_div] at this

/-- **Orbit sum.** For `σ = ±1`, `ε > 1`, `α, β > 0` with `α < εβ`, `β < εα`:
`Σ_{n∈ℤ} σⁿ min(εⁿα, ε⁻ⁿβ) = ((α + β)/2)(1 + σ/ε)/(1 − σ/ε) − |α − β|/2`. -/
theorem hasSum_orbit_min {e σ α β : ℝ} (he : 1 < e) (hσ : σ = 1 ∨ σ = -1) (hα : 0 < α)
    (hβ : 0 < β) (h1 : α < e * β) (h2 : β < e * α) :
    HasSum (fun n : ℤ ↦ σ ^ n * min (e ^ n * α) (e ^ (-n) * β))
      ((α + β) / 2 * ((1 + σ / e) / (1 - σ / e)) - |α - β| / 2) := by
  have he0 : 0 < e := by linarith
  have hr1 : 1 - σ / e ≠ 0 := by
    intro h
    have : σ = e := by field_simp at h; linarith
    rcases hσ with rfl | rfl <;> linarith
  have hes : e - σ ≠ 0 := by
    intro h; apply hr1; rw [show σ = e by linarith, div_self he0.ne']; ring
  rcases le_total β α with hle | hle
  · convert hasSum_orbit_min_of_le he hσ hβ hle h1 using 1
    rw [abs_of_nonneg (by linarith)]
    field_simp
    ring
  · have h := hasSum_orbit_min_of_le he hσ hα hle h2
    rw [← (Equiv.neg ℤ).hasSum_iff] at h
    convert h using 1
    · funext n
      simp only [Function.comp_apply, Equiv.neg_apply, neg_neg, zpow_neg_one_sq hσ]
      rw [min_comm]
    · rw [abs_of_nonpos (by linarith)]
      field_simp
      ring

/-! ## The unit and its action -/

/-- A unit `ε = a + b√d` of norm `1` (`a² = db² + 1`) with `a − 1 = bc`: the rays `x = ±cy` bound
a fundamental domain of its action on the points of `dy² − x² = D`, `y > 0`. -/
structure PellData where
  /-- `a` in `ε = a + b√d`. -/
  a : ℕ
  /-- `b` in `ε = a + b√d`. -/
  b : ℕ
  /-- the slope of the boundary rays `x = ±cy`. -/
  c : ℕ
  /-- the discriminant. -/
  d : ℕ
  hb : 0 < b
  hd : 0 < d
  hε : a ^ 2 = d * b ^ 2 + 1
  hc : a = b * c + 1

namespace PellData

variable (P : PellData)

/-- `ε = a + b√d`. -/
def eps : ℝ := P.a + P.b * √P.d

/-- `(x, y) ↦ (ax + dby, bx + ay)`. -/
def fwd (p : ℤ × ℤ) : ℤ × ℤ := (P.a * p.1 + P.d * P.b * p.2, P.b * p.1 + P.a * p.2)

/-- `(x, y) ↦ (ax − dby, −bx + ay)`. -/
def bwd (p : ℤ × ℤ) : ℤ × ℤ := (P.a * p.1 - P.d * P.b * p.2, -(P.b * p.1) + P.a * p.2)

lemma hε_int : (P.a : ℤ) ^ 2 = P.d * P.b ^ 2 + 1 := by exact_mod_cast P.hε

lemma bwd_fwd (p : ℤ × ℤ) : P.bwd (P.fwd p) = p := by
  have h := P.hε_int
  ext
  · simp only [bwd, fwd]; linear_combination (p.1 : ℤ) * h
  · simp only [bwd, fwd]; linear_combination (p.2 : ℤ) * h

lemma fwd_bwd (p : ℤ × ℤ) : P.fwd (P.bwd p) = p := by
  have h := P.hε_int
  ext
  · simp only [bwd, fwd]; linear_combination (p.1 : ℤ) * h
  · simp only [bwd, fwd]; linear_combination (p.2 : ℤ) * h

/-- The action of `ε` as a permutation of `ℤ²`. -/
def perm : Equiv.Perm (ℤ × ℤ) := ⟨P.fwd, P.bwd, P.bwd_fwd, P.fwd_bwd⟩

lemma perm_apply (p : ℤ × ℤ) : P.perm p = P.fwd p := rfl

/-- `α(x, y) = x + √d y`. -/
def alpha (p : ℤ × ℤ) : ℝ := p.1 + √P.d * p.2

/-- `β(x, y) = √d y − x`. -/
def beta (p : ℤ × ℤ) : ℝ := √P.d * p.2 - p.1

lemma sqrt_sq : √(P.d : ℝ) ^ 2 = P.d := Real.sq_sqrt (Nat.cast_nonneg _)

lemma eps_mul_conj : P.eps * (P.a - P.b * √P.d) = 1 := by
  have h : (P.a : ℝ) ^ 2 = P.d * P.b ^ 2 + 1 := by exact_mod_cast P.hε
  rw [eps]; linear_combination h - (P.b : ℝ) ^ 2 * P.sqrt_sq

lemma one_lt_eps : 1 < P.eps := by
  have ha : 1 ≤ (P.a : ℝ) := by
    have := P.hc; have : 1 ≤ P.a := by omega
    exact_mod_cast this
  have : 0 < (P.b : ℝ) * √P.d :=
    mul_pos (by exact_mod_cast P.hb) (Real.sqrt_pos.2 (by exact_mod_cast P.hd))
  rw [eps]; linarith

lemma eps_pos : 0 < P.eps := lt_trans one_pos P.one_lt_eps

lemma eps_inv : P.eps⁻¹ = P.a - P.b * √P.d :=
  (eq_inv_of_mul_eq_one_right P.eps_mul_conj).symm

lemma alpha_perm (p : ℤ × ℤ) : P.alpha (P.perm p) = P.eps * P.alpha p := by
  simp only [alpha, perm_apply, fwd, eps]
  push_cast
  linear_combination -(P.b : ℝ) * p.2 * P.sqrt_sq

lemma beta_perm (p : ℤ × ℤ) : P.beta (P.perm p) = P.eps⁻¹ * P.beta p := by
  rw [eps_inv]
  simp only [beta, perm_apply, fwd]
  push_cast
  linear_combination (P.b : ℝ) * p.2 * P.sqrt_sq

lemma alpha_zpow (n : ℤ) (p : ℤ × ℤ) : P.alpha ((P.perm ^ n) p) = P.eps ^ n * P.alpha p := by
  induction n using Int.induction_on generalizing p with
  | zero => simp
  | succ n ih =>
    rw [zpow_add_one, Equiv.Perm.mul_apply, ih, alpha_perm, zpow_add_one₀ P.eps_pos.ne']
    ring
  | pred n ih =>
    have h := P.alpha_perm (P.perm⁻¹ p)
    rw [show P.perm (P.perm⁻¹ p) = p from P.perm.apply_symm_apply p] at h
    rw [zpow_sub_one, Equiv.Perm.mul_apply, ih, zpow_sub_one₀ P.eps_pos.ne', h]
    field_simp [P.eps_pos.ne']

lemma beta_zpow (n : ℤ) (p : ℤ × ℤ) : P.beta ((P.perm ^ n) p) = P.eps ^ (-n) * P.beta p := by
  induction n using Int.induction_on generalizing p with
  | zero => simp
  | succ n ih =>
    rw [zpow_add_one, Equiv.Perm.mul_apply, ih, beta_perm, neg_add,
      zpow_add₀ P.eps_pos.ne', zpow_neg_one]
    ring
  | pred n ih =>
    have h := P.beta_perm (P.perm⁻¹ p)
    rw [show P.perm (P.perm⁻¹ p) = p from P.perm.apply_symm_apply p] at h
    rw [zpow_sub_one, Equiv.Perm.mul_apply, ih, neg_sub, sub_eq_add_neg, neg_neg,
      zpow_add₀ P.eps_pos.ne', zpow_one, h]
    field_simp [P.eps_pos.ne']

/-- `(√d)(ε − 1) = c(ε + 1)`. -/
lemma sqrt_mul_eps_sub : √P.d * (P.eps - 1) = P.c * (P.eps + 1) := by
  have hc : (P.a : ℝ) = P.b * P.c + 1 := by exact_mod_cast P.hc
  have h : (P.a : ℝ) ^ 2 = P.d * P.b ^ 2 + 1 := by exact_mod_cast P.hε
  have hb : (0 : ℝ) < P.b := by exact_mod_cast P.hb
  have h2 : (P.d : ℝ) * P.b = P.c * (P.a + 1) := by
    have : (P.b : ℝ) * (P.d * P.b - P.c * (P.a + 1)) = 0 := by
      linear_combination -h + (P.a + 1 : ℝ) * hc
    rcases mul_eq_zero.1 this with h0 | h0
    · exact absurd h0 hb.ne'
    · linarith
  rw [eps]
  linear_combination √P.d * hc + (P.b : ℝ) * P.sqrt_sq + h2

lemma c_pos : 0 < P.c := by
  have h := P.hε; have := P.hb; have := P.hd
  rcases Nat.eq_zero_or_pos P.c with h0 | h0
  · have ha : P.a = 1 := by rw [P.hc, h0]; ring
    rw [ha] at h
    have : 0 < P.d * P.b ^ 2 := by positivity
    omega
  · exact h0

/-- `κ(σ) = √d(1 + σ/ε)/(1 − σ/ε)`. -/
def kappa (σ : ℝ) : ℝ := √P.d * ((1 + σ / P.eps) / (1 - σ / P.eps))

lemma kappa_neg_one : P.kappa (-1) = P.c := by
  have he := P.eps_pos
  have h := P.sqrt_mul_eps_sub
  have : P.eps + 1 ≠ 0 := by linarith
  have e1 : (1 + -1 / P.eps) / (1 - -1 / P.eps) = (P.eps - 1) / (P.eps + 1) := by
    have h0 := he.ne'
    have h2 : 1 - -1 / P.eps ≠ 0 := by
      have : 0 < 1 / P.eps := by positivity
      intro h3; rw [neg_div] at h3; linarith
    rw [div_eq_div_iff h2 this]
    field_simp
    ring
  rw [kappa, e1, ← mul_div_assoc, h, mul_div_assoc, div_self this, mul_one]

lemma kappa_one : P.kappa 1 = P.d / P.c := by
  have he := P.one_lt_eps
  have h := P.sqrt_mul_eps_sub
  have hc : (0 : ℝ) < P.c := by exact_mod_cast P.c_pos
  have : P.eps - 1 ≠ 0 := by linarith
  have e1 : (1 + 1 / P.eps) / (1 - 1 / P.eps) = (P.eps + 1) / (P.eps - 1) := by
    have := P.eps_pos.ne'
    field_simp
  rw [kappa, e1, mul_div_assoc', div_eq_div_iff this hc.ne']
  linear_combination -(√P.d) * h + (P.eps - 1) * P.sqrt_sq

/-! ## Geometry of the points -/

lemma alpha_mul_beta (p : ℤ × ℤ) :
    P.alpha p * P.beta p = ((P.d * p.2 ^ 2 - p.1 ^ 2 : ℤ) : ℝ) := by
  simp only [alpha, beta]; push_cast; linear_combination (p.2 : ℝ) ^ 2 * P.sqrt_sq

lemma alpha_add_beta (p : ℤ × ℤ) : P.alpha p + P.beta p = 2 * (√P.d * p.2) := by
  simp only [alpha, beta]; ring

lemma alpha_sub_beta (p : ℤ × ℤ) : P.alpha p - P.beta p = 2 * p.1 := by
  simp only [alpha, beta]; ring

lemma sqrt_d_pos : 0 < √(P.d : ℝ) := Real.sqrt_pos.2 (by exact_mod_cast P.hd)

/-- On `dy² − x² = D > 0`, `y > 0` iff `α, β > 0`. -/
lemma pos_iff {p : ℤ × ℤ} {D : ℤ} (hD : 0 < D) (hQ : (P.d : ℤ) * p.2 ^ 2 - p.1 ^ 2 = D) :
    0 < p.2 ↔ 0 < P.alpha p ∧ 0 < P.beta p := by
  have hm := P.alpha_mul_beta p
  rw [hQ] at hm
  have hD' : (0 : ℝ) < D := by exact_mod_cast hD
  have hs := P.alpha_add_beta p
  have h0 := P.sqrt_d_pos
  constructor
  · intro hy
    have hy' : (0 : ℝ) < p.2 := by exact_mod_cast hy
    have : 0 < P.alpha p + P.beta p := by rw [hs]; positivity
    constructor <;> nlinarith
  · rintro ⟨ha, hb⟩
    have : (0 : ℝ) < √P.d * p.2 := by linarith
    have : (0 : ℝ) < p.2 := pos_of_mul_pos_right this h0.le
    exact_mod_cast this

lemma y_ne_zero {p : ℤ × ℤ} {D : ℤ} (hD : 0 < D) (hQ : (P.d : ℤ) * p.2 ^ 2 - p.1 ^ 2 = D) :
    p.2 ≠ 0 := by
  intro h; rw [h] at hQ; nlinarith [sq_nonneg p.1]

/-- `√d|y| − |x| = min(α, β)` for `y > 0`. -/
lemma g_eq_min {p : ℤ × ℤ} (hy : 0 < p.2) :
    √P.d * |(p.2 : ℝ)| - |(p.1 : ℝ)| = min (P.alpha p) (P.beta p) := by
  have hy' : (0 : ℝ) < p.2 := by exact_mod_cast hy
  rw [abs_of_pos hy', alpha, beta]
  rcases le_total 0 (p.1 : ℝ) with h | h
  · rw [abs_of_nonneg h, min_eq_right (by linarith)]
  · rw [abs_of_nonpos h, min_eq_left (by linarith)]; ring

lemma alpha_sub_eps_mul_beta (p : ℤ × ℤ) :
    P.alpha p - P.eps * P.beta p = (P.eps + 1) * (p.1 - P.c * p.2) := by
  have h := P.sqrt_mul_eps_sub
  simp only [alpha, beta]; linear_combination (-(p.2 : ℝ)) * h

lemma beta_sub_eps_mul_alpha (p : ℤ × ℤ) :
    P.beta p - P.eps * P.alpha p = -((P.eps + 1) * (p.1 + P.c * p.2)) := by
  have h := P.sqrt_mul_eps_sub
  simp only [alpha, beta]; linear_combination (-(p.2 : ℝ)) * h

/-- The fundamental domain: `|x| < cy` iff `α < εβ` and `β < εα`. -/
lemma abs_lt_iff (p : ℤ × ℤ) :
    |p.1| < P.c * p.2 ↔ P.alpha p < P.eps * P.beta p ∧ P.beta p < P.eps * P.alpha p := by
  have h1 := P.alpha_sub_eps_mul_beta p
  have h2 := P.beta_sub_eps_mul_alpha p
  have he : 0 < P.eps + 1 := by linarith [P.eps_pos]
  rw [abs_lt]
  constructor
  · rintro ⟨ha, hb⟩
    have ha' : (0 : ℝ) < p.1 + P.c * p.2 := by
      have : (0 : ℤ) < p.1 + P.c * p.2 := by linarith
      exact_mod_cast this
    have hb' : (p.1 : ℝ) - P.c * p.2 < 0 := by
      have : p.1 - P.c * p.2 < (0 : ℤ) := by linarith
      exact_mod_cast this
    constructor <;> nlinarith
  · rintro ⟨ha, hb⟩
    have ha' : (p.1 : ℝ) - P.c * p.2 < 0 := by
      by_contra hc; push Not at hc; nlinarith
    have hb' : (0 : ℝ) < p.1 + P.c * p.2 := by
      by_contra hc; push Not at hc; nlinarith
    have h3 : p.1 - P.c * p.2 < (0 : ℤ) := by exact_mod_cast ha'
    have h4 : (0 : ℤ) < p.1 + P.c * p.2 := by exact_mod_cast hb'
    constructor <;> linarith

lemma beta_ne_eps_mul_alpha {p : ℤ × ℤ} (h : p.1 ≠ -(P.c * p.2)) :
    P.beta p ≠ P.eps * P.alpha p := by
  intro h'
  have h2 := P.beta_sub_eps_mul_alpha p
  rw [h', sub_self] at h2
  have he : 0 < P.eps + 1 := by linarith [P.eps_pos]
  have : (p.1 : ℝ) + P.c * p.2 = 0 := by
    rcases mul_eq_zero.1 (neg_eq_zero.1 h2.symm) with h0 | h0
    · linarith
    · exact h0
  apply h
  have : (p.1 + P.c * p.2 : ℤ) = 0 := by exact_mod_cast this
  linarith

/-! ## The sum over an invariant set -/

lemma zpow_mem {S : Set (ℤ × ℤ)} (hperm : ∀ p, p ∈ S ↔ P.perm p ∈ S) (n : ℤ) {p : ℤ × ℤ}
    (hp : p ∈ S) : (P.perm ^ n) p ∈ S := by
  induction n using Int.induction_on generalizing p with
  | zero => simpa
  | succ n ih => rw [zpow_add_one, Equiv.Perm.mul_apply]; exact ih ((hperm p).1 hp)
  | pred n ih =>
    rw [zpow_sub_one, Equiv.Perm.mul_apply]
    refine ih ((hperm _).2 ?_)
    rwa [show P.perm (P.perm⁻¹ p) = p from P.perm.apply_symm_apply p]

lemma wt_zpow {S : Set (ℤ × ℤ)} (hperm : ∀ p, p ∈ S ↔ P.perm p ∈ S) {σ : ℝ}
    (hσ : σ = 1 ∨ σ = -1) {wt : ℤ × ℤ → ℝ} (hwt : ∀ p ∈ S, wt (P.perm p) = σ * wt p)
    (n : ℤ) {p : ℤ × ℤ} (hp : p ∈ S) : wt ((P.perm ^ n) p) = σ ^ n * wt p := by
  have hσ0 : σ ≠ 0 := by rcases hσ with rfl | rfl <;> norm_num
  induction n using Int.induction_on generalizing p with
  | zero => simp
  | succ n ih =>
    rw [zpow_add_one, Equiv.Perm.mul_apply, ih ((hperm p).1 hp), hwt p hp,
      zpow_add_one₀ hσ0]
    ring
  | pred n ih =>
    have hq : P.perm⁻¹ p ∈ S := by
      rw [hperm]; rwa [show P.perm (P.perm⁻¹ p) = p from P.perm.apply_symm_apply p]
    have h := hwt _ hq
    rw [show P.perm (P.perm⁻¹ p) = p from P.perm.apply_symm_apply p] at h
    rw [zpow_sub_one, Equiv.Perm.mul_apply, ih hq, zpow_sub_one₀ hσ0, h]
    field_simp

/-- The orbit map `n ↦ ±εⁿp`. -/
def orb (p : ℤ × ℤ) (s : Bool) (n : ℤ) : ℤ × ℤ :=
  if s then (P.perm ^ n) p else -((P.perm ^ n) p)

/-- **Sum over a Pell conic by orbits.** Let `S` be a set of points of `dy² − x² = D`, `D > 0`,
invariant under `ε`, `ε⁻¹` and `p ↦ −p`, with no point on the rays `x = ±cy`, and `wt` a weight on
`S` with `wt(εp) = σ wt(p)` (`σ = ±1`), `wt(−p) = wt(p)`. Then
`Σ_{p ∈ S} wt(p)(√d|y| − |x|) = 2 Σ_{p ∈ S, y > 0, |x| < cy} wt(p)(κ(σ)y − |x|)`. -/
theorem hasSum_indicator {S : Set (ℤ × ℤ)} {D : ℤ} (hD : 0 < D)
    (hS : ∀ p ∈ S, (P.d : ℤ) * p.2 ^ 2 - p.1 ^ 2 = D)
    (hperm : ∀ p, p ∈ S ↔ P.perm p ∈ S) (hneg : ∀ p ∈ S, -p ∈ S)
    (hbd : ∀ p ∈ S, p.1 ≠ P.c * p.2 ∧ p.1 ≠ -(P.c * p.2))
    {σ : ℝ} (hσ : σ = 1 ∨ σ = -1) (wt : ℤ × ℤ → ℝ)
    (hwt : ∀ p ∈ S, wt (P.perm p) = σ * wt p) (hwtneg : ∀ p ∈ S, wt (-p) = wt p)
    (F : Finset (ℤ × ℤ)) (hF : ∀ p, p ∈ F ↔ p ∈ S ∧ 0 < p.2 ∧ |p.1| < P.c * p.2) :
    HasSum (S.indicator fun p ↦ wt p * (√P.d * |(p.2 : ℝ)| - |(p.1 : ℝ)|))
      (2 * ∑ p ∈ F, wt p * (P.kappa σ * p.2 - |(p.1 : ℝ)|)) := by
  classical
  set f := S.indicator fun p ↦ wt p * (√P.d * |(p.2 : ℝ)| - |(p.1 : ℝ)|) with hf
  have he := P.one_lt_eps
  have he0 := P.eps_pos
  -- basic facts on `F`
  have hFab : ∀ p ∈ F, 0 < P.alpha p ∧ 0 < P.beta p := fun p hp ↦ by
    obtain ⟨hpS, hy, -⟩ := (hF p).1 hp
    exact (P.pos_iff hD (hS p hpS)).1 hy
  have hFdom : ∀ p ∈ F, P.alpha p < P.eps * P.beta p ∧ P.beta p < P.eps * P.alpha p :=
    fun p hp ↦ (P.abs_lt_iff p).1 ((hF p).1 hp).2.2
  have horbS : ∀ p ∈ F, ∀ s n, P.orb p s n ∈ S := fun p hp s n ↦ by
    have := P.zpow_mem hperm n ((hF p).1 hp).1
    cases s
    · exact hneg _ this
    · exact this
  have horby : ∀ p ∈ F, ∀ n : ℤ, 0 < ((P.perm ^ n) p).2 := fun p hp n ↦ by
    obtain ⟨ha, hb⟩ := hFab p hp
    refine (P.pos_iff hD (hS _ (P.zpow_mem hperm n ((hF p).1 hp).1))).2 ⟨?_, ?_⟩
    · rw [alpha_zpow]; positivity
    · rw [beta_zpow]; positivity
  -- the values on an orbit
  have hval : ∀ p ∈ F, ∀ s n, f (P.orb p s n) =
      wt p * (σ ^ n * min (P.eps ^ n * P.alpha p) (P.eps ^ (-n) * P.beta p)) := by
    intro p hp s n
    have hpS := ((hF p).1 hp).1
    have hq := P.zpow_mem hperm n hpS
    have key : f ((P.perm ^ n) p) =
        wt p * (σ ^ n * min (P.eps ^ n * P.alpha p) (P.eps ^ (-n) * P.beta p)) := by
      rw [hf, Set.indicator_of_mem hq, P.wt_zpow hperm hσ hwt n hpS, P.g_eq_min (horby p hp n),
        alpha_zpow, beta_zpow]
      ring
    cases s
    · simp only [orb, Bool.false_eq_true, ite_false]
      rw [← key, hf, Set.indicator_of_mem (hneg _ hq), Set.indicator_of_mem hq, hwtneg _ hq]
      simp
    · simpa [orb] using key
  -- injectivity of the orbit maps
  have hinj : ∀ p ∈ F, ∀ s, Function.Injective (P.orb p s) := by
    intro p hp s n m h
    have h' : (P.perm ^ n) p = (P.perm ^ m) p := by
      cases s
      · simpa [orb] using h
      · simpa [orb] using h
    have := congrArg P.alpha h'
    rw [alpha_zpow, alpha_zpow] at this
    have h2 := mul_right_cancel₀ (hFab p hp).1.ne' this
    exact zpow_right_injective₀ he0 he.ne' h2
  -- each piece
  have hpiece : ∀ ps ∈ F ×ˢ (Finset.univ : Finset Bool),
      HasSum ((Set.range (P.orb ps.1 ps.2)).indicator f)
        (wt ps.1 * (P.kappa σ * ps.1.2 - |(ps.1.1 : ℝ)|)) := by
    rintro ⟨p, s⟩ hps
    have hp : p ∈ F := (Finset.mem_product.1 hps).1
    rw [← (hinj p hp s).hasSum_iff (fun x hx ↦ Set.indicator_of_notMem hx _)]
    have hcomp : (Set.range (P.orb p s)).indicator f ∘ P.orb p s =
        fun n ↦ wt p * (σ ^ n * min (P.eps ^ n * P.alpha p) (P.eps ^ (-n) * P.beta p)) := by
      funext n
      rw [Function.comp_apply, Set.indicator_of_mem (Set.mem_range_self n), hval p hp s n]
    rw [hcomp]
    obtain ⟨ha, hb⟩ := hFab p hp
    obtain ⟨h1, h2⟩ := hFdom p hp
    have := (hasSum_orbit_min he hσ ha hb h1 h2).mul_left (wt p)
    convert this using 2
    rw [P.alpha_add_beta, P.alpha_sub_beta, kappa, abs_mul, abs_two]
    ring
  -- the decomposition
  have hdec : f = fun q ↦ ∑ ps ∈ F ×ˢ (Finset.univ : Finset Bool),
      (Set.range (P.orb ps.1 ps.2)).indicator f q := by
    funext q
    by_cases hq : q ∈ S
    · -- existence
      have hex : ∃ p ∈ F, ∃ s n, P.orb p s n = q := by
        have hy0 := P.y_ne_zero hD (hS q hq)
        obtain ⟨q', hq'S, hq'y, s, hs⟩ : ∃ q' ∈ S, 0 < q'.2 ∧ ∃ s : Bool,
            (if s then q' else -q') = q := by
          rcases lt_or_gt_of_ne hy0 with h | h
          · exact ⟨-q, hneg q hq, by simp; omega, false, by simp⟩
          · exact ⟨q, hq, h, true, by simp⟩
        obtain ⟨ha, hb⟩ := (P.pos_iff hD (hS q' hq'S)).1 hq'y
        have hx : 0 < P.alpha q' / P.beta q' * P.eps := by positivity
        obtain ⟨n, hn1, hn2⟩ := exists_mem_Ico_zpow hx (one_lt_pow₀ he two_ne_zero)
        set u := P.eps ^ n with hu
        have hu0 : 0 < u := by positivity
        have hpow1 : (P.eps ^ 2) ^ n = u ^ 2 := by
          rw [hu, ← zpow_natCast, ← zpow_mul, ← zpow_natCast, ← zpow_mul, mul_comm]
        have hpow2 : (P.eps ^ 2) ^ (n + 1) = u ^ 2 * P.eps ^ 2 := by
          rw [zpow_add_one₀ (by positivity), hpow1]
        rw [hpow1] at hn1
        rw [hpow2] at hn2
        set p := (P.perm ^ (-n)) q' with hp_def
        have hpS : p ∈ S := P.zpow_mem hperm _ hq'S
        have hap : P.alpha p = u⁻¹ * P.alpha q' := by rw [alpha_zpow, zpow_neg]
        have hbp : P.beta p = u * P.beta q' := by rw [beta_zpow, neg_neg]
        have hd1 : P.alpha p < P.eps * P.beta p := by
          rw [hap, hbp, inv_mul_lt_iff₀ hu0]
          rw [div_mul_eq_mul_div, div_lt_iff₀ hb] at hn2
          nlinarith
        have hd2 : P.beta p ≤ P.eps * P.alpha p := by
          rw [hap, hbp]
          rw [div_mul_eq_mul_div, le_div_iff₀ hb] at hn1
          rw [← mul_assoc, mul_comm P.eps, mul_assoc, le_inv_mul_iff₀ hu0]
          nlinarith
        have hd2' : P.beta p < P.eps * P.alpha p :=
          lt_of_le_of_ne hd2 (P.beta_ne_eps_mul_alpha (hbd p hpS).2)
        have hpos : 0 < p.2 := (P.pos_iff hD (hS p hpS)).2 ⟨by rw [hap]; positivity,
          by rw [hbp]; positivity⟩
        refine ⟨p, (hF p).2 ⟨hpS, hpos, (P.abs_lt_iff p).2 ⟨hd1, hd2'⟩⟩, s, n, ?_⟩
        have hback : (P.perm ^ n) p = q' := by
          rw [hp_def, ← Equiv.Perm.mul_apply, ← zpow_add, add_neg_cancel, zpow_zero,
            Equiv.Perm.one_apply]
        rw [← hs]
        cases s <;> simp [orb, hback]
      obtain ⟨p, hp, s, n, rfl⟩ := hex
      rw [Finset.sum_eq_single_of_mem (p, s) (Finset.mem_product.2 ⟨hp, Finset.mem_univ _⟩)]
      · rw [Set.indicator_of_mem (Set.mem_range_self n)]
      · rintro ⟨p', s'⟩ hps' hne
        refine Set.indicator_of_notMem ?_ _
        rintro ⟨m, hm⟩
        have hp' : p' ∈ F := (Finset.mem_product.1 hps').1
        apply hne
        -- the signs agree
        have hss : s' = s := by
          have h1 := horby p hp n
          have h2 := horby p' hp' m
          cases s <;> cases s' <;> simp only [orb, Bool.false_eq_true, ite_false, ite_true] at hm
            <;> first | rfl | (have := congrArg Prod.snd hm; simp at this; omega)
        subst hss
        have hm' : (P.perm ^ m) p' = (P.perm ^ n) p := by
          cases s'
          · simpa [orb] using hm
          · simpa [orb] using hm
        -- the exponents agree
        have hA := congrArg P.alpha hm'
        have hB := congrArg P.beta hm'
        rw [alpha_zpow, alpha_zpow] at hA
        rw [beta_zpow, beta_zpow] at hB
        obtain ⟨ha, hb⟩ := hFab p hp
        obtain ⟨ha', hb'⟩ := hFab p' hp'
        obtain ⟨h1, h2⟩ := hFdom p hp
        obtain ⟨h1', h2'⟩ := hFdom p' hp'
        set t := P.eps ^ (m - n) with ht
        have ht0 : 0 < t := by positivity
        have hA' : P.alpha p = t * P.alpha p' := by
          rw [ht, zpow_sub₀ he0.ne']
          field_simp
          linarith
        have hB' : P.beta p * t = P.beta p' := by
          rw [ht, zpow_sub₀ he0.ne']
          rw [zpow_neg, zpow_neg] at hB
          field_simp at hB ⊢
          linarith
        have hlt : t < P.eps := by
          by_contra hc; push Not at hc
          have : P.eps * P.beta p' ≤ t * P.beta p' := mul_le_mul_of_nonneg_right hc hb'.le
          have : P.beta p' < P.eps * P.alpha p' := h2'
          nlinarith
        have hgt : P.eps⁻¹ < t := by
          by_contra hc; push Not at hc
          have h3 : t * P.eps ≤ 1 := by
            have := mul_le_mul_of_nonneg_right hc he0.le
            rwa [inv_mul_cancel₀ he0.ne'] at this
          nlinarith
        have hk1 : m - n < 1 := by
          rw [← zpow_lt_zpow_iff_right₀ he, zpow_one]; exact hlt
        have hk2 : -1 < m - n := by
          rw [← zpow_lt_zpow_iff_right₀ he, zpow_neg_one]; exact hgt
        have hmn : m = n := by omega
        subst hmn
        have := (P.perm ^ m).injective hm'
        rw [this]
    · rw [hf, Set.indicator_of_notMem hq]
      refine (Finset.sum_eq_zero fun ps hps ↦ Set.indicator_of_notMem ?_ _).symm
      rintro ⟨n, rfl⟩
      exact hq (horbS ps.1 (Finset.mem_product.1 hps).1 ps.2 n)
  rw [hdec]
  convert hasSum_sum hpiece using 1
  rw [Finset.sum_product, Finset.mul_sum]
  refine Finset.sum_congr rfl fun p _ ↦ ?_
  rw [Fintype.sum_bool]
  ring

end PellData

end QSeries.HolProj
