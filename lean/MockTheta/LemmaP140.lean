module

public import MockTheta.Theorem147
import Mathlib.Tactic

/-!
# Lemma P140 (v152): the weights `φ̃_α` and the three-term relation

Notation of v152 §4. `φ_α` (`α = 2a + 1`) is the closed form of Lemma P104 (v128):
`φ_{2a+1}(x) = x + Σ_{r<a} A_{a−1,r}(q)·x^{−r}(x; q)_{r+1}` (`phiV`, coefficients `Aφ`). With
`q = 1/Q`, `x′ = x/Q` and `m_j(x′) = φ̃_{2j+3}(x′)/x′` for `j ≥ −1`, `m₋₂ = 1`; `mV q n` is
`m_{n−2}` as a Laurent polynomial in `x′` (`mV q (a + 1) = x′⁻¹·φ_{2a+1}(x′)`), and `mX s n` is
the same in the variable `x` (`x′ = x/Q`, `Q = s²`).

Part (ii): `τ″(Σ b_λ Y^λ) = Σ b_λ x′^{λ+1}` (`tau2`), `M″_v[f] = Λ_v[τ″f]`,
`Σ(f) = f(Y = 1)` (the sum of the coefficients in the basis `H_λ`), `U_n` acts as `UopA`, and
`𝐙″F = (x/Q)F + x⁻¹(Q·F − ηF)` (`Zpp`).
-/

@[expose] public section

open Finset LaurentPolynomial
open scoped QTheory

namespace MockTheta.V152

open MockTheta.V128

/-! ## The recurrence with an inhomogeneous term -/

/-- `brec` with a term `d` in the recurrence of the column `0`. -/
lemma brec' {A : Type*} [CommRing A] (B : ℕ → ℕ → A) (t : ℕ → A) (c d : A) (f fs : ℕ → A)
    (a : A) (hB0 : ∀ m, B (m + 2) 0 = d + t 0 * B (m + 1) 0 - c * B m 0)
    (hB : ∀ m r, B (m + 2) (r + 1) = B (m + 1) r + t (r + 1) * B (m + 1) (r + 1) - c * B m (r + 1))
    (hz : ∀ m r, m ≤ r → B m r = 0) (hop : ∀ r, a * f r + fs r = f (r + 1) + t r * f r) (m : ℕ) :
    ∑ r ∈ range (m + 2), B (m + 2) r * f r = a * ∑ r ∈ range (m + 1), B (m + 1) r * f r +
      ∑ r ∈ range (m + 1), B (m + 1) r * fs r - c * ∑ r ∈ range m, B m r * f r + d * f 0 := by
  have hL : ∑ r ∈ range (m + 2), B (m + 2) r * f r = B (m + 2) 0 * f 0 +
      ∑ r ∈ range (m + 1), B (m + 2) (r + 1) * f (r + 1) := by
    rw [sum_range_succ']; ring
  have hS : ∑ r ∈ range (m + 1), B (m + 2) (r + 1) * f (r + 1) =
      ∑ r ∈ range (m + 1), B (m + 1) r * f (r + 1) +
      ∑ r ∈ range m, t (r + 1) * B (m + 1) (r + 1) * f (r + 1) -
      ∑ r ∈ range (m + 1), c * (B m (r + 1) * f (r + 1)) := by
    rw [sum_range_succ (fun r ↦ B (m + 2) (r + 1) * f (r + 1)),
      sum_range_succ (fun r ↦ B (m + 1) r * f (r + 1)),
      sum_range_succ (fun r ↦ c * (B m (r + 1) * f (r + 1))), hB,
      hz (m + 1) (m + 1) le_rfl, hz m (m + 1) (by omega)]
    have : ∑ r ∈ range m, B (m + 2) (r + 1) * f (r + 1) =
        ∑ r ∈ range m, B (m + 1) r * f (r + 1) +
        ∑ r ∈ range m, t (r + 1) * B (m + 1) (r + 1) * f (r + 1) -
        ∑ r ∈ range m, c * (B m (r + 1) * f (r + 1)) := by
      rw [← sum_add_distrib, ← sum_sub_distrib]
      exact sum_congr rfl fun r _ ↦ by rw [hB]; ring
    rw [this]; ring
  have hR : a * ∑ r ∈ range (m + 1), B (m + 1) r * f r +
      ∑ r ∈ range (m + 1), B (m + 1) r * fs r =
      ∑ r ∈ range (m + 1), B (m + 1) r * f (r + 1) +
        ∑ r ∈ range (m + 1), t r * B (m + 1) r * f r := by
    rw [mul_sum, ← sum_add_distrib, ← sum_add_distrib]
    exact sum_congr rfl fun r _ ↦ by linear_combination B (m + 1) r * hop r
  have hT : ∑ r ∈ range (m + 1), t r * B (m + 1) r * f r = t 0 * B (m + 1) 0 * f 0 +
      ∑ r ∈ range m, t (r + 1) * B (m + 1) (r + 1) * f (r + 1) := by
    rw [sum_range_succ']; ring
  have hM : c * ∑ r ∈ range m, B m r * f r = c * (B m 0 * f 0) +
      ∑ r ∈ range (m + 1), c * (B m (r + 1) * f (r + 1)) := by
    have e : ∑ r ∈ range m, B m r * f r = ∑ r ∈ range (m + 2), B m r * f r := by
      obtain ⟨d, hd⟩ : ∃ d, m + 2 = m + d := ⟨2, rfl⟩
      rw [hd, sum_range_add, sum_eq_zero (s := range d) fun r _ ↦ by rw [hz m (m + r) (by omega),
        zero_mul], add_zero]
    rw [e, sum_range_succ', mul_add, mul_sum]
    ring
  rw [hL, hS, hR, hT, hB0 m]
  linear_combination hM

/-! ## The weights `m_j` -/

section Weights

variable {R : Type*} [Field R]

/-- `ν_r(y)/y = y^{−r−1}(y; q)_{r+1}`. -/
noncomputable def νV (q : R) (r : ℕ) : LaurentPolynomial R :=
  T (-(r : ℤ) - 1) * ∏ t ∈ range (r + 1), (1 - C (q ^ t) * T 1)

/-- `φ_{2a+1}(y) = y + Σ_{r<a} A_{a−1,r}(q)·y^{−r}(y; q)_{r+1}` (Lemma P104 of v128). -/
noncomputable def phiV (q : R) (a : ℕ) : LaurentPolynomial R :=
  T 1 + ∑ r ∈ range a, C (Aφ q a r) * (T (-(r : ℤ)) * ∏ t ∈ range (r + 1), (1 - C (q ^ t) * T 1))

/-- `mV q n = m_{n−2}`: `m₋₂ = 1` and `m_{a−1} = φ_{2a+1}(y)/y`. -/
noncomputable def mV (q : R) : ℕ → LaurentPolynomial R
  | 0 => 1
  | a + 1 => 1 + ∑ r ∈ range a, C (Aφ q a r) * νV q r

lemma mV_phiV (q : R) (a : ℕ) : mV q (a + 1) = T (-1) * phiV q a := by
  have h : (T (-1) * T 1 : LaurentPolynomial R) = 1 := by rw [← T_add]; simp
  rw [mV, phiV, mul_add, h, mul_sum]
  congr 1
  refine sum_congr rfl fun r _ ↦ ?_
  rw [νV, show (-(r : ℤ) - 1) = -1 + -(r : ℤ) by ring, T_add]
  ring

lemma mV_one (q : R) : mV q 1 = 1 := by simp [mV]

lemma mV_two (q : R) : mV q 2 = T (-1) := by
  have h : (T (-1) * T 1 : LaurentPolynomial R) = 1 := by rw [← T_add]; simp
  rw [mV, sum_range_one, Aφ_one_zero, map_one, one_mul, νV]
  simp only [CharP.cast_eq_zero, neg_zero, zero_sub, zero_add, range_one, prod_singleton, pow_zero,
    map_one, one_mul]
  linear_combination -h

lemma νV_op {q : Rˣ} (r : ℕ) :
    (T (-1) + T 1) * νV (q : R) r + (1 - T 1) * sb q (νV (q : R) r) =
      νV (q : R) (r + 1) + C ((q : R) ^ (r + 1) + (q : R) ^ (-((r : ℤ) + 1))) * νV (q : R) r := by
  set P := ∏ t ∈ range (r + 1), (1 - C ((q : R) ^ t) * T 1 : LaurentPolynomial R)
  have hsP : sb q P = ∏ t ∈ range (r + 1), (1 - C ((q : R) ^ (t + 1)) * T 1 :
      LaurentPolynomial R) := by
    rw [map_prod]
    refine prod_congr rfl fun i _ ↦ ?_
    rw [map_sub, map_one, sb_CT]; simp [pow_succ]
  have hP1 : (1 - T 1) * ∏ t ∈ range (r + 1), (1 - C ((q : R) ^ (t + 1)) * T 1 :
      LaurentPolynomial R) = P * (1 - C ((q : R) ^ (r + 1)) * T 1) := by
    have e1 := prod_range_succ' (fun t ↦ (1 - C ((q : R) ^ t) * T 1 : LaurentPolynomial R)) (r + 1)
    have e2 := prod_range_succ (fun t ↦ (1 - C ((q : R) ^ t) * T 1 : LaurentPolynomial R)) (r + 1)
    simp only [pow_zero, map_one, one_mul] at e1
    rw [mul_comm, ← e1, e2]
  have hT : (T (-1) * T 1 : LaurentPolynomial R) = 1 := by rw [← T_add]; simp
  have hT2 : (T (-((r + 1 : ℕ) : ℤ) - 1) : LaurentPolynomial R) = T (-1) * T (-(r : ℤ) - 1) := by
    rw [← T_add]; congr 1; push_cast; ring
  have hq : (q : R) ^ (-((r : ℤ) + 1)) * (q : R) ^ (r + 1) = 1 := by
    rw [← zpow_natCast, ← zpow_add₀ q.ne_zero]; push_cast; ring_nf; exact zpow_zero _
  have hsT : sb q (T (-(r : ℤ) - 1) : LaurentPolynomial R) =
      C ((q : R) ^ (-((r : ℤ) + 1))) * T (-(r : ℤ) - 1) := by
    rw [sb_T, Units.val_zpow_eq_zpow_val]; congr 3; ring
  unfold νV
  rw [map_mul, hsT, hsP, prod_range_succ _ (r + 1), hT2,
    show (1 - T 1) * (C ((q : R) ^ (-((r : ℤ) + 1))) * T (-(r : ℤ) - 1) *
      ∏ t ∈ range (r + 1), (1 - C ((q : R) ^ (t + 1)) * T 1 : LaurentPolynomial R)) =
      C ((q : R) ^ (-((r : ℤ) + 1))) * T (-(r : ℤ) - 1) * ((1 - T 1) *
      ∏ t ∈ range (r + 1), (1 - C ((q : R) ^ (t + 1)) * T 1 : LaurentPolynomial R)) by ring, hP1,
    map_add]
  have hCq :
      (C ((q : R) ^ (r + 1)) * C ((q : R) ^ (-((r : ℤ) + 1))) : LaurentPolynomial R) = 1 := by
    rw [← map_mul, mul_comm, hq, map_one]
  linear_combination (-(T 1 * (T (-(r : ℤ) - 1) * P))) * hCq +
    (C ((q : R) ^ (r + 1)) * (T (-(r : ℤ) - 1) * P)) * hT

/-- **Lemma P140 (i)** (v152). For `j ≥ 0`:
`m_j(x′) = (x′⁻¹ + x′)·m_{j−1}(x′) + (1 − x′)·m_{j−1}(x′/Q) − m_{j−2}(x′)`, with `m₋₂ = m₋₁ = 1`
and `m₀ = 1/x′`.

Scope: over any field with `q = 1/Q` a unit, in `R[x′, x′⁻¹]`; `m_{n−2}` is `mV q n`, built from
the closed form of Lemma P104 (`mV_phiV`); `F(x′) ↦ F(x′/Q) = F(qx′)` is `sb q`. The recurrence
is that of the coefficients `A_{j,i}` (`Aφ_rec0`, `Aφ_rec` of `LemmaP104`) together with
`ν_{i+1} = ν_i(x⁻¹ − q^{i+1})` and `q^{−i−1}ν_i(x) = q⁻¹(1 − x)ν_i(qx) + xν_i(x)` (`νV_op`).

[formalises: v152 Lemma P140 (i)] -/
theorem lemmaP140_i (q : Rˣ) :
    mV (q : R) 0 = 1 ∧ mV (q : R) 1 = 1 ∧ mV (q : R) 2 = T (-1) ∧
    ∀ n, mV (q : R) (n + 2) = (T (-1) + T 1) * mV (q : R) (n + 1) +
      (1 - T 1) * sb q (mV (q : R) (n + 1)) - mV (q : R) n := by
  refine ⟨rfl, mV_one _, mV_two _, fun n ↦ ?_⟩
  rcases n with _ | n
  · rw [mV_two, mV_one, mV, map_one]; ring
  have h := brec' (fun m r ↦ (C (Aφ (q : R) m r) : LaurentPolynomial R))
    (fun r ↦ C ((q : R) ^ (r + 1) + (q : R) ^ (-((r : ℤ) + 1)))) 1 1 (νV (q : R))
    (fun r ↦ (1 - T 1) * sb q (νV (q : R) r)) (T (-1) + T 1)
    (fun m ↦ by rw [Aφ_rec0 q.ne_zero]; simp only [map_add, map_sub, map_mul, map_one])
    (fun m r ↦ by rw [Aφ_rec q.ne_zero]; simp only [map_add, map_sub, map_mul, map_one])
    (fun m r h ↦ by rw [Aφ_eq_zero _ h, map_zero])
    (fun r ↦ νV_op r) n
  have h0 : νV (q : R) 0 = T (-1) - 1 := by
    have hT : (T (-1) * T 1 : LaurentPolynomial R) = 1 := by rw [← T_add]; simp
    simp only [νV, CharP.cast_eq_zero, neg_zero, zero_sub, zero_add, range_one, prod_singleton,
      pow_zero, map_one, one_mul]
    linear_combination -hT
  rw [show n + 1 + 2 = (n + 2) + 1 by ring, show n + 1 + 1 = (n + 1) + 1 by ring, mV, mV, mV, h,
    h0, map_add, map_one, map_sum, mul_add (1 - T 1)]
  have hs : (1 - T 1) * ∑ r ∈ range (n + 1), sb q (C (Aφ (q : R) (n + 1) r) * νV (q : R) r) =
      ∑ r ∈ range (n + 1), C (Aφ (q : R) (n + 1) r) * ((1 - T 1) * sb q (νV (q : R) r)) := by
    rw [mul_sum]; exact sum_congr rfl fun r _ ↦ by rw [map_mul, sb_C]; ring
  rw [hs]
  ring

end Weights

/-! ## Part (ii) -/

section Two

variable {R : Type*} [Field R] (s : Rˣ)

/-- `m_{n−2}(x/Q)` in `R[x, x⁻¹]`. -/
noncomputable def mX (n : ℕ) : LaurentPolynomial R :=
  sb (s ^ 2)⁻¹ (mV (((s ^ 2)⁻¹ : Rˣ) : R) n)

/-- `𝐙″F = (x/Q)F + x⁻¹(Q·F − ηF)`. -/
noncomputable def Zpp (F : LaurentPolynomial R) : LaurentPolynomial R :=
  C (((s ^ 2)⁻¹ : Rˣ) : R) * T 1 * F + T (-1) * (C ((s ^ 2 : Rˣ) : R) * F - sb (s ^ 2) F)

/-- `Y ↦ x/Q`. -/
noncomputable def tauP : Polynomial R →+* LaurentPolynomial R :=
  Polynomial.eval₂RingHom C (C (((s ^ 2)⁻¹ : Rˣ) : R) * T 1)

/-- `τ″(Σ b_λ Y^λ) = Σ b_λ (x/Q)^{λ+1}`. -/
noncomputable def tau2 (p : Polynomial R) : LaurentPolynomial R :=
  C (((s ^ 2)⁻¹ : Rˣ) : R) * T 1 * tauP s p

lemma tau2_add (p p' : Polynomial R) : tau2 s (p + p') = tau2 s p + tau2 s p' := by
  rw [tau2, tau2, tau2, map_add, mul_add]

lemma tau2_sub (p p' : Polynomial R) : tau2 s (p - p') = tau2 s p - tau2 s p' := by
  rw [tau2, tau2, tau2, map_sub, mul_sub]

lemma mX_zero : mX s 0 = (1 : LaurentPolynomial R) := by rw [mX, mV, map_one]

lemma mX_one : mX s 1 = (1 : LaurentPolynomial R) := by rw [mX, mV_one, map_one]

lemma mX_rec (n : ℕ) : mX s (n + 2) = (C ((s ^ 2 : Rˣ) : R) * T (-1) +
    C (((s ^ 2)⁻¹ : Rˣ) : R) * T 1) * mX s (n + 1) +
      (1 - C (((s ^ 2)⁻¹ : Rˣ) : R) * T 1) * sb (s ^ 2)⁻¹ (mX s (n + 1)) - mX s n := by
  rw [mX, (lemmaP140_i (s ^ 2)⁻¹).2.2.2 n, map_sub, map_add, map_mul, map_mul, map_add, map_sub,
    map_one, sb_T, sb_T, sb_sb, mX, mX, sb_sb, zpow_neg_one, inv_inv, zpow_one]

lemma op_identity2 (ψ F : LaurentPolynomial R) :
    ((C ((s ^ 2 : Rˣ) : R) * T (-1) + C (((s ^ 2)⁻¹ : Rˣ) : R) * T 1) * ψ +
      (1 - C (((s ^ 2)⁻¹ : Rˣ) : R) * T 1) * sb (s ^ 2)⁻¹ ψ) * F =
      ψ * Zpp s F + Dop s (T (-1) * ψ * sb (s ^ 2) F) := by
  have h2 : (C ((((s ^ 2)⁻¹)⁻¹ : Rˣ) : R) * C (((s ^ 2)⁻¹ : Rˣ) : R) :
      LaurentPolynomial R) = 1 := by
    rw [← map_mul, Units.inv_mul, map_one]
  have h3 := T_neg_one_mul_T_one (R := R)
  have hss : sb (s ^ 2)⁻¹ (sb (s ^ 2) F) = F := by rw [sb_sb, inv_mul_cancel, sb_one]
  simp only [Dop, Zpp, map_mul, sb_T_neg_one, hss]
  linear_combination (-((1 - C (((s ^ 2)⁻¹ : Rˣ) : R) * T 1) * sb (s ^ 2)⁻¹ ψ * F)) *
    (T 1 * T (-1) * h2 + h3)

lemma tauP_X : tauP s Polynomial.X = C (((s ^ 2)⁻¹ : Rˣ) : R) * T 1 := by simp [tauP]

lemma tauP_comp (p : Polynomial R) :
    tauP s (p.comp (Polynomial.C ((s : R) ^ 2) * Polynomial.X)) = sb (s ^ 2) (tauP s p) := by
  simp only [tauP, Polynomial.coe_eval₂RingHom, Polynomial.eval₂_comp, Polynomial.hom_eval₂]
  have hC : (sb (s ^ 2)).comp (C : R →+* LaurentPolynomial R) = C := by
    ext a; simp [sb_C]
  rw [hC]
  congr 1
  simp only [Polynomial.eval₂_mul, Polynomial.eval₂_C, Polynomial.eval₂_X, map_mul, sb_C,
    sb_T, zpow_one, Units.val_pow_eq_pow_val]
  simp only [← mul_assoc, ← map_mul]
  congr 2
  ring

/-- `𝐙″τ″f = τ″(ζf)`. -/
lemma tau2_zeta (p : Polynomial R) : Zpp s (tau2 s p) = tau2 s (zeta s p) := by
  set g := p - p.comp (Polynomial.C ((s : R) ^ 2) * Polynomial.X)
  have hg0 : g.coeff 0 = 0 := by
    rw [Polynomial.coeff_zero_eq_eval_zero]; simp [g, Polynomial.eval_comp]
  have hd := Polynomial.divX_mul_X_add g
  rw [hg0, map_zero, add_zero] at hd
  have hd' := congrArg (tauP s) hd
  rw [map_mul, tauP_X] at hd'
  have hu : (C (((s ^ 2)⁻¹ : Rˣ) : R) * T 1 * (C ((s ^ 2 : Rˣ) : R) * T (-1)) :
      LaurentPolynomial R) = 1 := by
    rw [mul_mul_mul_comm, ← map_mul, Units.inv_mul, map_one, one_mul, ← T_add]; simp
  have hdiv : tauP s (Polynomial.divX g) = tauP s g * (C ((s ^ 2 : Rˣ) : R) * T (-1)) := by
    rw [← hd', mul_assoc, hu, mul_one]
  have hsw : sb (s ^ 2) (C (((s ^ 2)⁻¹ : Rˣ) : R) * T 1) = (T 1 : LaurentPolynomial R) := by
    rw [sb_CT, zpow_one, Units.inv_mul, map_one, one_mul]
  have hu' : (C ((s ^ 2 : Rˣ) : R) * C (((s ^ 2)⁻¹ : Rˣ) : R) : LaurentPolynomial R) = 1 := by
    rw [← map_mul, Units.mul_inv, map_one]
  have h3 := T_neg_one_mul_T_one (R := R)
  rw [zeta, tau2, tau2, map_add, map_mul, tauP_X, hdiv, Zpp, map_mul, hsw, map_sub (tauP s),
    tauP_comp]
  linear_combination (T (-1) * T 1 * tauP s p) * hu' + (tauP s p - sb (s ^ 2) (tauP s p)) * h3 -
    (tauP s p - sb (s ^ 2) (tauP s p)) * hu

/-- `(τ″f)(x = Q) = Σ(f)`. -/
lemma evU_tau2 (p : Polynomial R) : evU (s ^ 2) (tau2 s p) = p.eval 1 := by
  have hw : evU (s ^ 2) (C (((s ^ 2)⁻¹ : Rˣ) : R) * T 1) = 1 := by
    rw [evU_CT, zpow_one, Units.inv_mul]
  rw [tau2, map_mul, hw, one_mul, tauP, Polynomial.coe_eval₂RingHom, Polynomial.hom_eval₂, hw]
  have hC : (evU (s ^ 2)).comp (C : R →+* LaurentPolynomial R) = RingHom.id R := by
    ext a; simp [evU]
  rw [hC, Polynomial.eval₂_id]

/-- `(U_n − U_{n−1})·f` (`U₋₁ = 0`). -/
noncomputable def Ud (Q : R) : ℕ → Polynomial R → Polynomial R
  | 0, p => p
  | n + 1, p => UopA Q (n + 1) p - UopA Q n p

lemma UopA_zeta (Q : R) (n : ℕ) (p : Polynomial R) :
    UopA Q (n + 1) (zetaA Q p) = UopA Q (n + 2) p + UopA Q n p := by
  rw [UopA]; ring

lemma Ud_rec (Q : R) (n : ℕ) (p : Polynomial R) :
    Ud Q (n + 2) p = Ud Q (n + 1) (zetaA Q p) - Ud Q n p := by
  rcases n with _ | n
  · change UopA Q 2 p - UopA Q 1 p = (UopA Q 1 (zetaA Q p) - UopA Q 0 (zetaA Q p)) - p
    rw [UopA_zeta]; simp only [UopA]; ring
  · simp only [Ud, UopA_zeta]; ring

/-- The constants: `Σ_{i<n} m_{i−1}(x′ = 1/Q)·Σ(U_{n−1−i}f)`. -/
noncomputable def Kc (n : ℕ) (p : Polynomial R) : R :=
  ∑ i ∈ range n, evU (s ^ 2)⁻¹ (mV (((s ^ 2)⁻¹ : Rˣ) : R) (i + 1)) *
    (UopA ((s : R) ^ 2) (n - 1 - i) p).eval 1

lemma Kc_rec (n : ℕ) (p : Polynomial R) : Kc s (n + 2) p = Kc s (n + 1) (zetaA ((s : R) ^ 2) p) -
    Kc s n p + evU (s ^ 2)⁻¹ (mV (((s ^ 2)⁻¹ : Rˣ) : R) (n + 2)) * p.eval 1 := by
  simp only [Kc]
  rw [sum_range_succ _ (n + 1), sum_range_succ _ n, sum_range_succ _ n,
    show n + 2 - 1 - (n + 1) = 0 by omega, show n + 1 - 1 - n = 0 by omega,
    show n + 2 - 1 - n = 1 by omega, UopA, UopA]
  have hs : ∑ i ∈ range n, evU (s ^ 2)⁻¹ (mV (((s ^ 2)⁻¹ : Rˣ) : R) (i + 1)) *
      (UopA ((s : R) ^ 2) (n + 1 - 1 - i) (zetaA ((s : R) ^ 2) p)).eval 1 =
      ∑ i ∈ range n, evU (s ^ 2)⁻¹ (mV (((s ^ 2)⁻¹ : Rˣ) : R) (i + 1)) *
        (UopA ((s : R) ^ 2) (n + 2 - 1 - i) p).eval 1 +
      ∑ i ∈ range n, evU (s ^ 2)⁻¹ (mV (((s ^ 2)⁻¹ : Rˣ) : R) (i + 1)) *
        (UopA ((s : R) ^ 2) (n - 1 - i) p).eval 1 := by
    rw [← sum_add_distrib]
    refine sum_congr rfl fun i hi ↦ ?_
    have := mem_range.1 hi
    rw [show n + 1 - 1 - i = (n - 1 - i) + 1 by omega, show n + 2 - 1 - i = (n - 1 - i) + 2 by
      omega, UopA_zeta, Polynomial.eval_add]
    ring
  rw [hs]
  simp only [show UopA ((s : R) ^ 2) 1 p = zetaA ((s : R) ^ 2) p from rfl]
  ring

/-- **Lemma P140 (ii)** (v152). For every solution `v` of the three-term relation, every
`j ≥ −1` and every `f` in `Sym`:
`Λ_v[m_j·τ″f] = M″_v[(U_{j+1} − U_j)·f] + Σ_{i=−1}^{j−1} m_i(x′ = 1/Q)·Σ(U_{j−1−i}·f)`.

Scope: over any field `R` with `s` a unit, `Q = s²`, `v : ℤ → R` with the relation for every
index (`IsSol`). Written with `n = j + 1 ≥ 0`: `m_j(x/Q)` is `mX s (n + 1)`, `U_{j+1} − U_j` is
`Ud n` (`U₋₁ = 0`), the sum is over `i + 1 < n` with `m_i(1/Q)` the value of `mV` at `1/Q`.
`Sym` in the basis `H_λ` as polynomials in `Y`, `ζ` and `U_n` as `zeta`, `UopA`; that these
are multiplication by `z + 1/z` and by `U_n(z)` on the `H_λ` of v149 is `Hsum_zetaA`,
`Hsum_UopA`. The proof is the induction of the text, with the identity
`[(Q/x + x/Q)ψ + (1 − x/Q)ψ(x/Q)]·F = ψ·𝐙″F + 𝒟(x⁻¹ψ·ηF)` (`op_identity2`),
`𝐙″τ″f = τ″(ζf)` (`tau2_zeta`), `(τ″f)(Q) = Σ(f)` (`evU_tau2`) and `Λ_v[𝒟G] = G(1)` (Lemma
P139 (i)).

[formalises: v152 Lemma P140 (ii)] -/
theorem lemmaP140_ii {v : ℤ → R} (hv : IsSol s v) (n : ℕ) (p : Polynomial R) :
    Lam v (mX s (n + 1) * tau2 s p) = Lam v (tau2 s (Ud ((s : R) ^ 2) n p)) + Kc s n p := by
  -- one step of the recurrence
  have step : ∀ n p, Lam v (mX s (n + 2) * tau2 s p) =
      Lam v (mX s (n + 1) * tau2 s (zetaA ((s : R) ^ 2) p)) +
        evU (s ^ 2)⁻¹ (mV (((s ^ 2)⁻¹ : Rˣ) : R) (n + 1)) * p.eval 1 -
        Lam v (mX s n * tau2 s p) := by
    intro n p
    rw [mX_rec, sub_mul, op_identity2, map_sub, map_add, Lam_Dop s hv, tau2_zeta, zeta_eq]
    have h1 : evU 1 (T (-1) : LaurentPolynomial R) = 1 := by simp [evU]
    have h2 : evU 1 (mX s (n + 1)) = evU (s ^ 2)⁻¹ (mV (((s ^ 2)⁻¹ : Rˣ) : R) (n + 1)) := by
      rw [mX, evU_sb]
    have h3 : evU 1 (sb (s ^ 2) (tau2 s p)) = p.eval 1 := by rw [evU_sb, evU_tau2]
    rw [map_mul (evU 1), map_mul (evU 1), h1, h2, h3, one_mul]
  have key : ∀ n, (∀ p, Lam v (mX s (n + 1) * tau2 s p) =
      Lam v (tau2 s (Ud ((s : R) ^ 2) n p)) + Kc s n p) ∧
      ∀ p, Lam v (mX s (n + 2) * tau2 s p) =
        Lam v (tau2 s (Ud ((s : R) ^ 2) (n + 1) p)) + Kc s (n + 1) p := by
    intro n
    induction n with
    | zero =>
      refine ⟨fun p ↦ by simp [mX_one, Ud, Kc], fun p ↦ ?_⟩
      rw [step, mX_one, mX_zero, one_mul, one_mul, Ud, tau2_sub, map_sub, UopA, UopA, Kc,
        sum_range_one, mV_one, map_one, one_mul, ← zeta_eq]
      simp [UopA]
      ring
    | succ n ih =>
      refine ⟨ih.2, fun p ↦ ?_⟩
      rw [step, ih.2, ih.1, Ud_rec, tau2_sub, map_sub, Kc_rec]
      ring
  exact (key n).1 p

end Two

/-- **Lemma P140** (v152), both parts.

Scope: as in `lemmaP140_i` and `lemmaP140_ii`: over any field `R`; (i) for every unit `q` (the
text has `q = 1/Q`), in `R[x′, x′⁻¹]`; (ii) for every unit `s` (`Q = s²`) and every `v` with the
three-term relation (`IsSol`), with `n = j + 1`.

[formalises: v152 Lemma P140] -/
theorem lemmaP140 {R : Type*} [Field R] :
    (∀ q : Rˣ, mV (q : R) 0 = 1 ∧ mV (q : R) 1 = 1 ∧ mV (q : R) 2 = LaurentPolynomial.T (-1) ∧
      ∀ n, mV (q : R) (n + 2) =
        (LaurentPolynomial.T (-1) + LaurentPolynomial.T 1) * mV (q : R) (n + 1) +
        (1 - LaurentPolynomial.T 1) * sb q (mV (q : R) (n + 1)) - mV (q : R) n) ∧
    (∀ (s : Rˣ) {v : ℤ → R}, IsSol s v → ∀ (n : ℕ) (p : Polynomial R),
      Lam v (mX s (n + 1) * tau2 s p) = Lam v (tau2 s (Ud ((s : R) ^ 2) n p)) + Kc s n p) :=
  ⟨lemmaP140_i, fun s _ hv n p ↦ lemmaP140_ii s hv n p⟩

end MockTheta.V152
