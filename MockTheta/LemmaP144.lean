module

public import MockTheta.LemmaP140
import Mathlib.Tactic
import Mathlib.RingTheory.PowerSeries.WellKnown

/-!
# Lemma P144 (v153): the values `m_n(x′ = 1/Q)`

`m_n(1/Q) = Q^{n+1}γ_{n+1} − Qⁿγ_n` for `n ≥ 0`, so `Σ_{i=−1}^{n} m_i(1/Q) = 1 + Q^{n+1}γ_{n+1}`.

The functional equation of v153 is kept: with `G(w) = Σ_{j≥0}(Σ_{i=−1}^{j−1} m_i(1/Q))w^j`,
`G(w) − Q²w²G(Qw) = (1 − Qw²)/((1 − w)(1 − Qw))`, whose coefficients give
`G_j − Q^jG_{j−2} = 1 + Q^j` and so `G_j = 1 + Q^jγ_j`. The expansion of `G` is obtained, as in
Lemma P138 (ii), from the columns of the coefficients `A_{a,r}` of Lemma P104 (the column `r` has
the generating function `w^{r+1}/((1 − w)Π_{i≤r}(1 − q^{i+1}w)(1 − Q^{i+1}w))`, `q = 1/Q`), not
from iterating the functional equation of `𝔪(x′, w)` in `x′`; so the telescoping is
`Y_{k+1}(w)/(1 − w)² − Q²w²Y_k(Qw)/(1 − Qw)² = u_k − u_{k+1}` with
`Y_k = (Qw)^k(q; q)_k/Π_{i<k}(1 − q^{i+1}w)(1 − Q^{i+1}w)` and an explicit `u_k`, instead of the
`S_n`, `t_n` of the text.
-/

@[expose] public section

open Finset PowerSeries
open scoped QTheory LaurentSeries

namespace MockTheta.V152

open MockTheta.V128

/-! ## The telescoping identity, in a field -/

section TeleB

variable {E : Type*} [Field E]

/-- `Π_{i<k}(1 − q^{i+1}W)(1 − q^{−i−1}W)`. -/
noncomputable def PA (q W : E) (k : ℕ) : E :=
  ∏ i ∈ range k, ((1 - q ^ (i + 1) * W) * (1 - q⁻¹ ^ (i + 1) * W))

/-- `Y_k(W) = (q⁻¹W)^k(q; q)_k/Π_{i<k}(1 − q^{i+1}W)(1 − q^{−i−1}W)`. -/
noncomputable def YA (q W : E) (k : ℕ) : E := (q⁻¹ * W) ^ k * (q; q)_k / PA q W k

/-- The remainder `u_k(W)`. -/
noncomputable def uA (q W : E) (k : ℕ) : E :=
  (q⁻¹ * W) ^ (k + 1) * (q; q)_k * (1 - W - q ^ (k + 1) + q ^ k * W ^ 2) /
    ((1 - W) ^ 2 * (1 - q⁻¹ * W) * PA q W k)

variable {q W : E}

lemma PA_succ (k : ℕ) :
    PA q W (k + 1) = PA q W k * ((1 - q ^ (k + 1) * W) * (1 - q⁻¹ ^ (k + 1) * W)) :=
  prod_range_succ _ _

lemma PA_ne (hW : ∀ j : ℕ, 1 - q ^ j * W ≠ 0) (hW' : ∀ j : ℕ, 1 - q⁻¹ ^ j * W ≠ 0) (k : ℕ) :
    PA q W k ≠ 0 :=
  prod_ne_zero_iff.2 fun _ _ ↦ mul_ne_zero (hW _) (hW' _)

lemma PA_resc (hq : q ≠ 0) (k : ℕ) :
    PA q (q⁻¹ * W) k * (1 - q ^ k * W) * (1 - q⁻¹ * W) =
      (1 - W) * (1 - q⁻¹ ^ (k + 1) * W) * PA q W k := by
  induction k with
  | zero => simp [PA]
  | succ k ih =>
    rw [PA_succ, PA_succ]
    have e1 : q ^ (k + 1) * (q⁻¹ * W) = q ^ k * W := by
      rw [pow_succ, mul_assoc, ← mul_assoc q, mul_inv_cancel₀ hq, one_mul]
    have e2 : q⁻¹ ^ (k + 1) * (q⁻¹ * W) = q⁻¹ ^ (k + 1 + 1) * W := by ring
    rw [e1, e2]
    linear_combination ((1 - q ^ (k + 1) * W) * (1 - q⁻¹ ^ (k + 1 + 1) * W)) * ih

lemma uA_step (hq : q ≠ 0) (hW : ∀ j : ℕ, 1 - q ^ j * W ≠ 0)
    (hW' : ∀ j : ℕ, 1 - q⁻¹ ^ j * W ≠ 0) (k : ℕ) :
    YA q W (k + 1) / (1 - W) ^ 2 - q⁻¹ ^ 2 * W ^ 2 * (YA q (q⁻¹ * W) k / (1 - q⁻¹ * W) ^ 2) =
      uA q W k - uA q W (k + 1) := by
  have hP := PA_ne hW hW' k
  have h0 : 1 - W ≠ 0 := by simpa using hW 0
  have h1 : 1 - q⁻¹ * W ≠ 0 := by simpa using hW' 1
  have h2 : 1 - q ^ k * W ≠ 0 := hW k
  have hPq : PA q (q⁻¹ * W) k = (1 - W) * (1 - q⁻¹ ^ (k + 1) * W) * PA q W k /
      ((1 - q ^ k * W) * (1 - q⁻¹ * W)) := by
    rw [eq_div_iff (mul_ne_zero h2 h1), ← PA_resc hq k]; ring
  have h3 : 1 - q ^ k * q * W ≠ 0 := by rw [← pow_succ]; exact hW (k + 1)
  have h4 : 1 - q⁻¹ * (q ^ k)⁻¹ * W ≠ 0 := by
    rw [← inv_pow, ← pow_succ']; exact hW' (k + 1)
  rw [YA, YA, uA, uA, PA_succ, hPq, qPochhammer_succ']
  simp only [mul_pow, inv_pow, pow_succ]
  generalize PA q W k = P at hP ⊢
  generalize (q; q)_k = c
  generalize W ^ k = Wk
  have hu : q ^ k ≠ 0 := pow_ne_zero _ hq
  generalize q ^ k = u at hu h2 h3 h4 ⊢
  have k1 : u * q - W ≠ 0 := by
    intro h; apply h4; field_simp; linear_combination h
  have k2 : q - W ≠ 0 := by
    intro h; apply h1; field_simp; linear_combination h
  field_simp
  ring

lemma uA_zero (hq : q ≠ 0) (hW : ∀ j : ℕ, 1 - q ^ j * W ≠ 0) (hW' : ∀ j : ℕ, 1 - q⁻¹ ^ j * W ≠ 0) :
    (1 - q⁻¹ * W ^ 2) / ((1 - W) * (1 - q⁻¹ * W)) - YA q W 0 / (1 - W) ^ 2 = uA q W 0 := by
  have h0 : 1 - W ≠ 0 := by simpa using hW 0
  have h1 : 1 - q⁻¹ * W ≠ 0 := by simpa using hW' 1
  have k2 : q - W ≠ 0 := by
    intro h; apply h1; rw [show W = q by linear_combination -h, inv_mul_cancel₀ hq, sub_self]
  simp only [YA, uA, PA, range_zero, prod_empty, pow_zero, qPochhammer_zero, zero_add, pow_one,
    mul_one, div_one]
  rw [show 1 - q⁻¹ * W = (q - W) / q by field_simp]
  field_simp
  ring

/-- `Σ_{k≤n} Y_k(W)/(1 − W)² − q⁻²W²·Σ_{k<n} Y_k(q⁻¹W)/(1 − q⁻¹W)²
= (1 − q⁻¹W²)/((1 − W)(1 − q⁻¹W)) − u_n(W)`. -/
lemma uA_sum (hq : q ≠ 0) (hW : ∀ j : ℕ, 1 - q ^ j * W ≠ 0)
    (hW' : ∀ j : ℕ, 1 - q⁻¹ ^ j * W ≠ 0) (n : ℕ) :
    ∑ k ∈ range (n + 1), YA q W k / (1 - W) ^ 2 -
        q⁻¹ ^ 2 * W ^ 2 * ∑ k ∈ range n, YA q (q⁻¹ * W) k / (1 - q⁻¹ * W) ^ 2 =
      (1 - q⁻¹ * W ^ 2) / ((1 - W) * (1 - q⁻¹ * W)) - uA q W n := by
  induction n with
  | zero =>
    simp only [zero_add, range_one, sum_singleton, range_zero, sum_empty, mul_zero, sub_zero]
    rw [← uA_zero hq hW hW']; ring
  | succ n ih =>
    rw [sum_range_succ (fun k ↦ YA q W k / (1 - W) ^ 2),
      sum_range_succ (fun k ↦ YA q (q⁻¹ * W) k / (1 - q⁻¹ * W) ^ 2)]
    linear_combination ih + uA_step hq hW hW' n

end TeleB

/-! ## The columns of the `A_{a,r}` as power series -/

section PSA

variable {R : Type*} [Field R]

/-- `Σ_a A_{a,r}X^a`. -/
noncomputable def αps (q : R) (r : ℕ) : R⟦X⟧ := PowerSeries.mk fun a ↦ Aφ q a r

/-- `(1 − q^{i+1}X)(1 − q^{−i−1}X)`. -/
noncomputable def Lq (q : R) (i : ℕ) : R⟦X⟧ := lin (q ^ (i + 1)) * lin (q⁻¹ ^ (i + 1))

lemma zpow_eq_inv_pow (q : R) (r : ℕ) : q ^ (-(((r : ℕ) : ℤ) + 1)) = q⁻¹ ^ (r + 1) := by
  rw [show (-(((r : ℕ) : ℤ) + 1)) = -((r + 1 : ℕ) : ℤ) by push_cast; ring, zpow_neg,
    zpow_natCast, inv_pow]

lemma αps_zero_mul {q : R} (hq : q ≠ 0) : αps q 0 * Lq q 0 = X * mk 1 := by
  have hab : q ^ (0 + 1) * q⁻¹ ^ (0 + 1) = 1 := by simp [hq]
  ext r
  rcases r with _ | _ | r
  · rw [Lq, coeff_quad_zero, αps, coeff_mk, Aφ_eq_zero q le_rfl, coeff_zero_X_mul]
  · rw [Lq, coeff_quad_one, αps, coeff_mk, coeff_mk, Aφ_one_zero, Aφ_eq_zero q le_rfl,
      show 1 = 0 + 1 from rfl, coeff_succ_X_mul, coeff_mk, Pi.one_apply]
    ring
  · rw [Lq, coeff_quad, αps, coeff_mk, coeff_mk, coeff_mk, Aφ_rec0 hq r, zpow_eq_inv_pow,
      show r + 2 = (r + 1) + 1 from rfl, coeff_succ_X_mul, coeff_mk, Pi.one_apply]
    linear_combination (Aφ q r 0) * hab

lemma αps_succ_mul {q : R} (hq : q ≠ 0) (r : ℕ) :
    αps q (r + 1) * Lq q (r + 1) = X * αps q r := by
  have hab : q ^ (r + 1 + 1) * q⁻¹ ^ (r + 1 + 1) = 1 := by
    rw [← mul_pow, mul_inv_cancel₀ hq, one_pow]
  ext i
  rcases i with _ | _ | i
  · rw [Lq, coeff_quad_zero, αps, coeff_mk, Aφ_eq_zero q (by omega), coeff_zero_X_mul]
  · rw [Lq, coeff_quad_one, show 1 = 0 + 1 from rfl, coeff_succ_X_mul]
    simp only [αps, coeff_mk]
    rw [Aφ_eq_zero q (show 0 + 1 ≤ r + 1 by omega), Aφ_eq_zero q (show 0 ≤ r + 1 by omega),
      Aφ_eq_zero q (show 0 ≤ r by omega)]
    ring
  · rw [Lq, coeff_quad, show i + 2 = (i + 1) + 1 from rfl, coeff_succ_X_mul]
    simp only [αps, coeff_mk]
    rw [show i + 1 + 1 = i + 2 from rfl, Aφ_rec hq i r, zpow_eq_inv_pow]
    linear_combination (Aφ q i (r + 1)) * hab

lemma αps_mul_prod {q : R} (hq : q ≠ 0) (r : ℕ) :
    αps q r * ∏ i ∈ range (r + 1), Lq q i = X ^ (r + 1) * mk 1 := by
  induction r with
  | zero => rw [zero_add, prod_range_one, αps_zero_mul hq, pow_one]
  | succ r ih =>
    rw [prod_range_succ, show αps q (r + 1) * ((∏ i ∈ range (r + 1), Lq q i) * Lq q (r + 1)) =
      αps q (r + 1) * Lq q (r + 1) * ∏ i ∈ range (r + 1), Lq q i by ring, αps_succ_mul hq,
      mul_assoc, ih, pow_succ']
    ring

lemma constantCoeff_prod_Lq (q : R) (k : ℕ) : constantCoeff (∏ i ∈ range k, Lq q i) = 1 := by
  simp [map_prod, Lq, constantCoeff_lin]

/-- `1 + Σ_{r<N} q^{−r−1}(q; q)_{r+1}·Σ_a A_{a,r}X^a`: its coefficients are the `m_{a−1}(q)`. -/
noncomputable def mps (q : R) (N : ℕ) : R⟦X⟧ :=
  mk 1 + ∑ r ∈ range N, C (q⁻¹ ^ (r + 1) * (q; q)_(r + 1)) * αps q r

/-- The partial sums `Σ_{a≤j} m_{a−1}(q)` as a power series (up to `X^N`). -/
noncomputable def Gps (q : R) (N : ℕ) : R⟦X⟧ := mps q N * mk 1

/-- `1 + Σ_{j≥1}(1 + q^{−j})X^j = (1 − q⁻¹X²)/((1 − X)(1 − q⁻¹X))`. -/
noncomputable def rhsps (q : R) : R⟦X⟧ := mk fun j ↦ if j = 0 then 1 else 1 + q⁻¹ ^ j

lemma rhsps_mul (q : R) : rhsps q * (lin 1 * lin q⁻¹) = 1 - C q⁻¹ * X ^ 2 := by
  ext j
  rcases j with _ | _ | _ | j
  · rw [coeff_quad_zero, rhsps, coeff_mk]; simp
  · rw [coeff_quad_one, rhsps, coeff_mk, coeff_mk]; simp
  · rw [coeff_quad, rhsps, coeff_mk, coeff_mk, coeff_mk]; simp; ring
  · rw [coeff_quad, rhsps, coeff_mk, coeff_mk, coeff_mk]
    simp only [show j + 1 + 2 ≠ 0 by omega, show j + 1 + 1 ≠ 0 by omega,
      show j + 1 ≠ 0 by omega, ↓reduceIte]
    rw [map_sub, coeff_one, coeff_C_mul_X_pow]
    simp only [show j + 1 + 2 ≠ 0 by omega, show j + 1 + 2 ≠ 2 by omega, ↓reduceIte]
    ring

/-- The denominator of `u_{m+1}`. -/
noncomputable def DenU (q : R) (m : ℕ) : R⟦X⟧ :=
  lin 1 ^ 2 * lin q⁻¹ * ∏ i ∈ range (m + 1), Lq q i

/-- `u_{m+1}(w) = w^{m+2}·g_m`. -/
noncomputable def gU (q : R) (m : ℕ) : R⟦X⟧ :=
  C (q⁻¹ ^ (m + 2) * (q; q)_(m + 1)) *
    (1 - X - C (q ^ (m + 2)) + C (q ^ (m + 1)) * X ^ 2) * (DenU q m)⁻¹

/-- `Σ_{j≤m+1} G_jX^j − q⁻²X²·Σ_{j≤m} q^{−j}G_jX^j`, up to `X^{m+2}`. -/
noncomputable def HpsA (q : R) (m : ℕ) : R⟦X⟧ :=
  Gps q (m + 1) - C (q⁻¹ ^ 2) * X ^ 2 * rescale q⁻¹ (Gps q m)

end PSA

/-! ## In `R((X))` -/

section LaurentA

variable {R : Type*} [Field R]

local notation "ι" => HahnSeries.ofPowerSeries ℤ R

lemma ι_ne_of_cc {f : R⟦X⟧} (hf : constantCoeff f = 1) : ι f ≠ 0 := by
  rw [Ne, map_eq_zero_iff _ HahnSeries.ofPowerSeries_injective]
  intro h; simp [h] at hf

lemma cc_rescale (a : R) (f : R⟦X⟧) : constantCoeff (rescale a f) = constantCoeff f := by
  rw [← coeff_zero_eq_constantCoeff_apply, coeff_rescale, pow_zero, one_mul,
    coeff_zero_eq_constantCoeff_apply]

lemma ι_C (x : R) : ι (C x) = cL x := rfl

lemma ι_resc_X (a : R) : ι (rescale a X) = cL a * wL := by rw [rescale_X, map_mul]; rfl

lemma ι_resc_lin (a c : R) : ι (rescale a (lin c)) = 1 - cL c * (cL a * wL) := by
  rw [rescale_lin, ι_lin, map_mul]; ring

lemma ι_resc_lin_ne (a c : R) : (1 : R⸨X⸩) - cL c * (cL a * wL) ≠ 0 := by
  rw [← ι_resc_lin]; exact ι_ne_of_cc (by rw [cc_rescale, constantCoeff_lin])

lemma ι_resc_prod (q a : R) (k : ℕ) :
    ι (rescale a (∏ i ∈ range k, Lq q i)) = PA (cL q) (cL a * wL) k := by
  simp only [map_prod, Lq, map_mul, ι_resc_lin, PA, map_pow, map_inv₀]

lemma ι_resc_mk1 (a : R) : ι (rescale a (mk 1)) = 1 / (1 - cL a * wL) := by
  have h := congrArg (fun f ↦ ι (rescale a f)) (PowerSeries.mk_one_mul_one_sub_eq_one R)
  have hl : (1 : R⟦X⟧) - X = lin 1 := by simp [lin]
  simp only [hl, map_mul, map_one, ι_resc_lin, one_mul] at h
  rw [eq_div_iff (by simpa using ι_resc_lin_ne a 1)]
  exact h

lemma ι_resc_αps {q : R} (hq : q ≠ 0) (a : R) (r : ℕ) :
    ι (rescale a (αps q r)) =
      (cL a * wL) ^ (r + 1) / ((1 - cL a * wL) * PA (cL q) (cL a * wL) (r + 1)) := by
  have h := congrArg (fun f ↦ ι (rescale a f)) (αps_mul_prod hq r)
  simp only [map_mul, map_pow, ι_resc_prod, ι_resc_mk1, ι_resc_X] at h
  have h1 : (1 : R⸨X⸩) - cL a * wL ≠ 0 := by simpa using ι_resc_lin_ne a 1
  have h2 : PA (cL q) (cL a * wL) (r + 1) ≠ 0 := by
    rw [← ι_resc_prod]
    exact ι_ne_of_cc (by rw [cc_rescale, constantCoeff_prod_Lq])
  rw [eq_div_iff (mul_ne_zero h1 h2), mul_comm (1 - _), ← mul_assoc, h, one_div, mul_assoc,
    inv_mul_cancel₀ h1, mul_one]

lemma ι_resc_Gps {q : R} (hq : q ≠ 0) (a : R) (N : ℕ) :
    ι (rescale a (Gps q N)) =
      ∑ k ∈ range (N + 1), YA (cL q) (cL a * wL) k / (1 - cL a * wL) ^ 2 := by
  have h1 : (1 : R⸨X⸩) - cL a * wL ≠ 0 := by simpa using ι_resc_lin_ne a 1
  have hY0 : YA (cL q) (cL a * wL) 0 = 1 := by simp [YA, PA]
  have hterm : ∀ r, ι (rescale a (C (q⁻¹ ^ (r + 1) * (q; q)_(r + 1)) * αps q r)) *
      (1 / (1 - cL a * wL)) = YA (cL q) (cL a * wL) (r + 1) / (1 - cL a * wL) ^ 2 := fun r ↦ by
    rw [map_mul, rescale_C', map_mul, ι_resc_αps hq, ι_C, map_mul, map_pow, map_inv₀,
      map_qPochhammer, YA]
    simp only [div_eq_mul_inv, mul_inv, ← inv_pow]
    ring
  rw [Gps, map_mul (rescale a), map_mul (HahnSeries.ofPowerSeries ℤ R), ι_resc_mk1, mps,
    map_add (rescale a), map_add (HahnSeries.ofPowerSeries ℤ R), ι_resc_mk1,
    map_sum (rescale a), map_sum (HahnSeries.ofPowerSeries ℤ R), add_mul, sum_mul,
    sum_congr rfl fun r _ ↦ hterm r, sum_range_succ', hY0]
  simp only [div_eq_mul_inv, ← inv_pow, one_mul]
  ring

lemma ι_Gps {q : R} (hq : q ≠ 0) (N : ℕ) :
    ι (Gps q N) = ∑ k ∈ range (N + 1), YA (cL q) wL k / (1 - wL) ^ 2 := by
  have h := ι_resc_Gps hq 1 N
  rwa [rescale_one, RingHom.id_apply, map_one, one_mul] at h

lemma ι_rhsps (q : R) :
    ι (rhsps q) = (1 - (cL q)⁻¹ * wL ^ 2) / ((1 - wL) * (1 - (cL q)⁻¹ * wL)) := by
  have h := congrArg ι (rhsps_mul q)
  have hl := ι_resc_lin_ne (1 : R) 1
  have hl' := ι_resc_lin_ne (1 : R) q⁻¹
  simp only [map_one, one_mul] at hl hl'
  simp only [map_mul, ι_lin, map_sub, map_one, map_pow, ι_C, map_inv₀, one_mul] at h
  rw [eq_div_iff (mul_ne_zero hl (by rwa [map_inv₀] at hl'))]
  exact h

lemma ι_gU (q : R) (m : ℕ) :
    uA (cL q) wL (m + 1) = wL ^ (m + 2) * ι (gU q m) := by
  have hc : constantCoeff (DenU q m) ≠ 0 := by
    simp [DenU, Lq, map_prod, constantCoeff_lin]
  have hinv := congrArg ι (PowerSeries.mul_inv_cancel _ hc)
  rw [map_mul, map_one] at hinv
  have hD : ι (DenU q m) = (1 - wL) ^ 2 * (1 - (cL q)⁻¹ * wL) * PA (cL q) wL (m + 1) := by
    have := ι_resc_prod q 1 (m + 1)
    rw [rescale_one, RingHom.id_apply, map_one, one_mul] at this
    rw [DenU, map_mul, map_mul, map_pow, ι_lin, ι_lin, this]
    simp [cL, map_inv₀]
  rw [gU, map_mul, map_mul, eq_inv_of_mul_eq_one_right hinv, uA, ← hD,
    ← map_qPochhammer (f := cL)]
  simp only [map_mul, map_sub, map_add, map_one, map_pow, ι_C, map_inv₀]
  ring

lemma HpsA_eq {q : R} (hq : q ≠ 0) (m : ℕ) : HpsA q m = rhsps q - X ^ (m + 2) * gU q m := by
  apply HahnSeries.ofPowerSeries_injective (Γ := ℤ)
  have hW : ∀ j : ℕ, (1 : R⸨X⸩) - cL q ^ j * wL ≠ 0 := fun j ↦ by
    rw [← map_pow]; exact ι_lin_ne _
  have hW' : ∀ j : ℕ, (1 : R⸨X⸩) - (cL q)⁻¹ ^ j * wL ≠ 0 := fun j ↦ by
    rw [← map_inv₀, ← map_pow]; exact ι_lin_ne _
  have e1 : ι (C (q⁻¹ ^ 2) * X ^ 2 * rescale q⁻¹ (Gps q m)) = (cL q)⁻¹ ^ 2 * wL ^ 2 *
      ∑ k ∈ range (m + 1), YA (cL q) ((cL q)⁻¹ * wL) k / (1 - (cL q)⁻¹ * wL) ^ 2 := by
    rw [map_mul, map_mul, ι_resc_Gps hq, ι_C, map_pow, map_inv₀, map_pow]
  rw [HpsA, map_sub, e1, ι_Gps hq, map_sub, ι_rhsps, map_mul, map_pow, ← ι_gU]
  exact uA_sum (cL_ne hq) hW hW' (m + 1)

end LaurentA

/-! ## Comparing coefficients -/

section CoeffA

variable {R : Type*} [Field R] {q : R}

/-- `m_{a−1}(q) = 1 + Σ_{r<a} q^{−r−1}(q; q)_{r+1}A_{a,r}`. -/
noncomputable def cA (q : R) (a : ℕ) : R :=
  1 + ∑ r ∈ range a, q⁻¹ ^ (r + 1) * (q; q)_(r + 1) * Aφ q a r

/-- `G_j = Σ_{a≤j} m_{a−1}(q)`. -/
noncomputable def GA (q : R) (j : ℕ) : R := ∑ a ∈ range (j + 1), cA q a

lemma coeff_mps {N a : ℕ} (h : a ≤ N) : coeff a (mps q N) = cA q a := by
  simp only [mps, map_add, coeff_mk, map_sum, coeff_C_mul, αps, cA]
  congr 1
  exact (sum_ext_range (fun r ↦ q⁻¹ ^ (r + 1) * (q; q)_(r + 1) * Aφ q a r) h
    fun r hr ↦ by rw [Aφ_eq_zero q hr, mul_zero]).symm

lemma coeff_Gps {N j : ℕ} (h : j ≤ N) : coeff j (Gps q N) = GA q j := by
  rw [Gps, coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ
    (fun i k ↦ coeff i (mps q N) * coeff k (mk (1 : ℕ → R))) j, GA]
  refine sum_congr rfl fun a ha ↦ ?_
  rw [coeff_mk, Pi.one_apply, mul_one, coeff_mps (by have := mem_range.mp ha; omega)]

lemma coeff_HpsA (hq : q ≠ 0) {m j : ℕ} (h : j ≤ m + 1) :
    coeff j (HpsA q m) = if j = 0 then 1 else 1 + q⁻¹ ^ j := by
  rw [HpsA_eq hq, map_sub, rhsps, coeff_mk, coeff_X_pow_mul']
  simp only [show ¬ (m + 2 ≤ j) by omega, ↓reduceIte, sub_zero]

lemma GA_one (hq : q ≠ 0) : GA q 1 = 1 + q⁻¹ := by
  have h := coeff_HpsA hq (m := 0) (j := 1) le_rfl
  rw [HpsA, map_sub, coeff_Gps (N := 1) (j := 1) le_rfl, coeff_CX2] at h
  simpa using h

lemma GA_rec (hq : q ≠ 0) (k : ℕ) :
    GA q (k + 2) = q⁻¹ ^ (k + 2) * GA q k + 1 + q⁻¹ ^ (k + 2) := by
  have h := coeff_HpsA hq (m := k + 1) (j := k + 2) le_rfl
  rw [HpsA, map_sub, coeff_Gps (N := k + 1 + 1) (j := k + 2) le_rfl, coeff_CX2] at h
  simp only [show 2 ≤ k + 2 by omega, show k + 2 ≠ 0 by omega, ↓reduceIte,
    show k + 2 - 2 = k by omega] at h
  rw [coeff_rescale, coeff_Gps (by omega)] at h
  linear_combination h

lemma GA_eq (hq : q ≠ 0) (j : ℕ) : GA q j = 1 + q⁻¹ ^ j * γg q⁻¹ j := by
  induction j using Nat.strong_induction_on with
  | _ j ih =>
    match j, ih with
    | 0, _ => simp [GA, cA, γg]
    | 1, _ => rw [GA_one hq]; simp [γg]
    | k + 2, ih =>
      rw [GA_rec hq, ih k (by omega), γg_rec]
      ring

end CoeffA

/-! ## The values `m_n(1/Q)` -/

section Values

variable {R : Type*} [Field R]

open LaurentPolynomial

lemma evU_T (y : Rˣ) (n : ℤ) : evU y (T n) = ((y ^ n : Rˣ) : R) := by
  have := evU_CT y 1 n
  rwa [map_one, one_mul, one_mul] at this

lemma evU_νV (y : Rˣ) (r : ℕ) :
    evU y (νV (y : R) r) = (y : R)⁻¹ ^ (r + 1) * ((y : R); (y : R))_(r + 1) := by
  rw [νV, map_mul, evU_T, map_prod, Units.val_zpow_eq_zpow_val,
    show -(r : ℤ) - 1 = -((r + 1 : ℕ) : ℤ) by push_cast; ring, zpow_neg, zpow_natCast, inv_pow]
  congr 1
  simp only [qPochhammer, map_sub, map_one, evU_CT, zpow_one]
  exact prod_congr rfl fun t _ ↦ by ring

lemma evU_mV (y : Rˣ) (a : ℕ) : evU y (mV (y : R) (a + 1)) = cA (y : R) a := by
  rw [mV, map_add, map_one, map_sum, cA]
  congr 1
  refine sum_congr rfl fun r _ ↦ ?_
  rw [map_mul, evU_νV]
  have := evU_CT y (Aφ (y : R) a r) 0
  rw [T_zero, mul_one, zpow_zero, Units.val_one, mul_one] at this
  rw [this]; ring

/-- **Lemma P144** (v153). For `n ≥ 0`: `m_n(x′ = 1/Q) = Q^{n+1}γ_{n+1} − Qⁿγ_n`, and so
`Σ_{i=−1}^{n} m_i(1/Q) = 1 + Q^{n+1}γ_{n+1}`, with `γ_r = Σ_{i<r} Q^{i(r−1−i)}`.

Scope: `Q` a unit of any field; `m_i` the Laurent polynomials in `x′` of Lemma P140
(`m_i = mV (1/Q) (i + 2)`, with `q = 1/Q`), `evU (1/Q)` the evaluation at `x′ = 1/Q`; `γ_r` as
`γR`. The functional equation `G(w) − Q²w²G(Qw) = (1 − Qw²)/((1 − w)(1 − Qw))` of the text
is proved through the column generating functions of the `A_{a,r}` and a telescoping in `R((w))`
(`uA_sum`), see the module docstring.

[formalises: v153 Lemma P144] -/
theorem lemmaP144 (Q : Rˣ) (n : ℕ) :
    evU Q⁻¹ (mV ((Q⁻¹ : Rˣ) : R) (n + 2)) =
        (Q : R) ^ (n + 1) * γR (Q : R) (n + 1) - (Q : R) ^ n * γR (Q : R) n ∧
      ∑ i ∈ range (n + 2), evU Q⁻¹ (mV ((Q⁻¹ : Rˣ) : R) (i + 1)) =
        1 + (Q : R) ^ (n + 1) * γR (Q : R) (n + 1) := by
  have hq : ((Q⁻¹ : Rˣ) : R) ≠ 0 := Units.ne_zero _
  have hQ : ((Q⁻¹ : Rˣ) : R)⁻¹ = Q := by rw [Units.val_inv_eq_inv_val, inv_inv]
  have hsum : ∀ j, ∑ i ∈ range (j + 1), evU Q⁻¹ (mV ((Q⁻¹ : Rˣ) : R) (i + 1)) =
      1 + (Q : R) ^ j * γR (Q : R) j := fun j ↦ by
    rw [sum_congr rfl fun i _ ↦ evU_mV Q⁻¹ i, ← GA, GA_eq hq, hQ]; rfl
  refine ⟨?_, hsum (n + 1)⟩
  have h1 := hsum (n + 1)
  rw [sum_range_succ, hsum n] at h1
  linear_combination h1

end Values

end MockTheta.V152
