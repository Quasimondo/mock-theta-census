module

public import MockTheta.ZSeries
public import MockTheta.Theorem31
import MockTheta.Theorem44
import Mathlib.Tactic

/-!
# The moments of `L` against `Θ` (v148 Lemma P124 (i), v149 Lemma P127)

`γ_n = Σ_{j<n} Q^{j(n−1−j)}`, `L(x) = Σ_{n≥1} γ_n xⁿ`, and `x_m = Q^{m/2}·CT[Θ(z)H_m(z)L(sz)]`.
Some finite identities are checked in `K⸨X⸩` (where `Q⁻¹` exists) through the injective map
`K[[s]] → K⸨X⸩`.
-/

@[expose] public section

open PowerSeries Finset
open scoped QTheory PowerSeries.DiscreteTopology LaurentSeries

namespace MockTheta.ZS

open Theorem31

variable {K : Type*} [Field K]

lemma choose_two_mul_two (i : ℕ) : ((i.choose 2 : ℕ) : ℤ) * 2 = (i : ℤ) * (i - 1) := by
  induction i with
  | zero => simp
  | succ i ih => rw [Nat.choose_succ_succ', Nat.choose_one_right]; push_cast; linarith

lemma tri_two (k : ℤ) : 2 * (tri k : ℤ) = k * (k + 1) := by
  have hev : Even (k * (k + 1)) := Int.even_mul_succ_self k
  have h0 : 0 ≤ k * (k + 1) / 2 :=
    Int.ediv_nonneg (by rcases le_or_gt 0 k with h | h <;> nlinarith) (by norm_num)
  rw [tri, Int.toNat_of_nonneg h0]
  exact Int.mul_ediv_cancel' (even_iff_two_dvd.mp hev)

/-- `ofPowerSeries` sends `X ^ (2 * tri k)` to `pp ^ (k(k + 1))`. -/
lemma map_X_tri (k : ℤ) : HahnSeries.ofPowerSeries ℤ K (X ^ (2 * tri k)) =
    (pp : K⸨X⸩) ^ (k * (k + 1)) := by
  rw [map_pow, HahnSeries.ofPowerSeries_X, ← pp, ← zpow_natCast]
  congr 1
  push_cast
  exact tri_two k

lemma map_negOnePow (k : ℤ) :
    HahnSeries.ofPowerSeries ℤ K (k.negOnePow : K⟦X⟧) = (k.negOnePow : K⸨X⸩) := map_intCast _ _

/-- `(a; q)_m = 0` when `a·q^k = 1` for some `k < m`. -/
lemma qPochhammer_eq_zero_of {R : Type*} [CommRing R] {a q : R} {m k : ℕ} (hk : k < m)
    (h : a * q ^ k = 1) : (a; q)_m = 0 :=
  prod_eq_zero (mem_range.mpr hk) (by rw [h, sub_self])

/-- The vanishing in Lemma P126 (ii): `CT[Θ·H_m·z^{m−2t}] = 0` for `0 < t < m`, in the form
`Σ_i [m; i]θ_{i−t} = 0`. -/
lemma sum_θc_vanish (m t : ℕ) (ht : 0 < t) (htm : t < m) :
    ∑ i ∈ range (m + 1), qChoose (X ^ 2 : K⟦X⟧) m i * θc ((i : ℤ) - t) = 0 := by
  apply HahnSeries.ofPowerSeries_injective (Γ := ℤ) (R := K)
  rw [map_sum, map_zero]
  have hp := pp_ne_zero (K := K)
  set q : K⸨X⸩ := pp ^ 2 with hq
  set a : K⸨X⸩ := pp ^ (2 * (1 - (t : ℤ))) with ha
  set b : K⸨X⸩ := pp ^ (-2 * (t : ℤ)) with hb
  have hpa : (a; q)_m = 0 := qPochhammer_eq_zero_of (k := t - 1) (by omega) (by
    rw [ha, hq, ← pow_mul, ← zpow_natCast, ← zpow_add₀ hp]
    convert zpow_zero (pp : K⸨X⸩) using 2
    push_cast [show 1 ≤ t from ht]; ring)
  have hpb : (b; q)_m = 0 := qPochhammer_eq_zero_of (k := t) htm (by
    rw [hb, hq, ← pow_mul, ← zpow_natCast, ← zpow_add₀ hp]
    convert zpow_zero (pp : K⸨X⸩) using 2
    push_cast; ring)
  rw [qPochhammer_eq_sum_qChoose] at hpa hpb
  have key : ∀ i ∈ range (m + 1), HahnSeries.ofPowerSeries ℤ K
      (qChoose (X ^ 2 : K⟦X⟧) m i * θc ((i : ℤ) - t)) =
      ((t : ℤ).negOnePow : K⸨X⸩) * pp ^ ((t : ℤ) * (t - 1)) *
        (qChoose q m i * (-a) ^ i * q ^ i.choose 2) +
      ((t : ℤ).negOnePow : K⸨X⸩) * pp ^ ((t : ℤ) * (t + 1)) *
        (qChoose q m i * (-b) ^ i * q ^ i.choose 2) := fun i _ ↦ by
    have hc := choose_two_mul_two i
    have hA : (-a) ^ i = (-1) ^ i * pp ^ (2 * (1 - (t : ℤ)) * i) := by
      rw [neg_pow, ha, ← zpow_natCast (pp ^ _) i, ← zpow_mul]
    have hB : (-b) ^ i = (-1) ^ i * pp ^ (-2 * (t : ℤ) * i) := by
      rw [neg_pow, hb, ← zpow_natCast (pp ^ _) i, ← zpow_mul]
    have hQ : q ^ i.choose 2 = pp ^ (2 * ((i.choose 2 : ℕ) : ℤ)) := by
      rw [hq, ← pow_mul, ← zpow_natCast]; push_cast; ring_nf
    rw [map_mul, map_qChoose, map_pow, HahnSeries.ofPowerSeries_X, ← pp, θc, map_mul,
      map_negOnePow, map_add, map_X_tri, map_X_tri, Int.negOnePow_sub, Units.val_mul,
      Int.cast_mul, Int.cast_negOnePow_natCast, Int.cast_negOnePow_natCast, hA, hB, hQ, ← hq]
    have e1 : (pp : K⸨X⸩) ^ (((i : ℤ) - t) * ((i : ℤ) - t + 1)) = pp ^ ((t : ℤ) * (t - 1)) *
        (pp ^ (2 * (1 - (t : ℤ)) * i) * pp ^ (2 * ((i.choose 2 : ℕ) : ℤ))) := by
      rw [← zpow_add₀ hp, ← zpow_add₀ hp]; congr 1; linear_combination -hc
    have e2 : (pp : K⸨X⸩) ^ (((i : ℤ) - t - 1) * ((i : ℤ) - t - 1 + 1)) =
        pp ^ ((t : ℤ) * (t + 1)) *
          (pp ^ (-2 * (t : ℤ) * i) * pp ^ (2 * ((i.choose 2 : ℕ) : ℤ))) := by
      rw [← zpow_add₀ hp, ← zpow_add₀ hp]; congr 1; linear_combination -hc
    rw [e1, e2]
    ring
  rw [sum_congr rfl key, sum_add_distrib, ← mul_sum, ← mul_sum, hpa, hpb]
  ring

lemma CT_ι_mul (c : K⟦X⟧) (f : ZR K) : CT (ι c * f) = c * CT f := by
  ext n
  rw [coeff_CT, coeff_mul, coeff_mul, AddMonoidAlgebra.coeff_sum, Finset.sum_apply']
  refine sum_congr rfl fun p _ ↦ ?_
  rw [ι, coeff_map, coeff_CT, ← LaurentPolynomial.smul_eq_C_mul,
    AddMonoidAlgebra.coeff_smul_apply, smul_eq_mul]

/-- `CT[Θ·H_m·z^{m+2k}] = Σ_i [m; i]θ_{i+k}` for every integer `k`. -/
lemma CT_Θ_H_gen (m : ℕ) (k : ℤ) :
    CT (Θ * (H m * z ((m : ℤ) + 2 * k))) =
      ∑ i ∈ range (m + 1), qChoose (X ^ 2 : K⟦X⟧) m i * θc ((i : ℤ) + k) := by
  have e1 : (H m * z ((m : ℤ) + 2 * k) : ZR K) = ∑ i ∈ range (m + 1),
      ι (qChoose (X ^ 2 : K⟦X⟧) m i) * z (2 * (((m - i : ℕ) : ℤ) + k)) := by
    rw [H, sum_mul]
    refine sum_congr rfl fun i hi ↦ ?_
    have := mem_range.mp hi
    rw [mul_assoc, ← z_add]
    congr 2
    push_cast [show i ≤ m by omega]
    ring
  rw [e1, mul_sum, map_sum]
  simp_rw [CT_Θ_mul]
  rw [← sum_range_reflect]
  refine sum_congr rfl fun i hi ↦ ?_
  have := mem_range.mp hi
  rw [show m - (m + 1 - 1 - i) = i by omega, show m + 1 - 1 - i = m - i by omega,
    qChoose_symm (by omega), mul_comm]

/-- **Lemma P126 (ii)**, the other parity (v149): `CT[Θ·H_m·z^N] = 0` for `N ≢ m mod 2`.

Scope: in `K[z, z⁻¹][[s]]` (`K` any field), `Q = s²`, `N = m + 2k + 1` with `k` any integer.

[formalises: v149 Lemma P126 (ii, N ≢ m mod 2)] -/
theorem CT_Θ_H_odd (m : ℕ) (k : ℤ) :
    CT (Θ (K := K) * (H m * z ((m : ℤ) + 2 * k + 1))) = 0 := by
  have e1 : (H m * z ((m : ℤ) + 2 * k + 1) : ZR K) = ∑ i ∈ range (m + 1),
      ι (qChoose (X ^ 2 : K⟦X⟧) m i) * z (2 * (((m - i : ℕ) : ℤ) + k) + 1) := by
    rw [H, sum_mul]
    refine sum_congr rfl fun i hi ↦ ?_
    have := mem_range.mp hi
    rw [mul_assoc, ← z_add]
    congr 2
    push_cast [show i ≤ m by omega]
    ring
  rw [e1, mul_sum, map_sum]
  simp_rw [CT_Θ_mul_odd]
  simp

/-- **Lemma P126 (ii)** for `−m < j < 0` (v149): `CT[Θ·H_m·z^{m+2j}] = 0`, which is the formula
of (ii) since `e_{m,j} = 0` there (P126 (iii)).

Scope: in `K[z, z⁻¹][[s]]` (`K` any field), `Q = s²`. The value `0` is stated, not the formula
with `e_{m,j}`, which has negative powers of `Q` for `j < 0`; the case `j ≤ −m` is not
formalised.

[formalises: v149 Lemma P126 (ii, −m < j < 0)] -/
theorem CT_Θ_H_neg (m : ℕ) (j : ℤ) (h1 : -(m : ℤ) < j) (h2 : j < 0) :
    CT (Θ (K := K) * (H m * z ((m : ℤ) + 2 * j))) = 0 := by
  obtain ⟨t, rfl⟩ : ∃ t : ℕ, j = -(t : ℤ) := ⟨j.natAbs, by omega⟩
  rw [CT_Θ_H_gen]
  simp_rw [← sub_eq_add_neg]
  exact sum_θc_vanish m t (by omega) (by omega)

/-! ## `γ_n`, `L` and the moments `x_m` -/

/-- `γ_n = Σ_{j<n} Q^{j(n−1−j)}` (v148), in `K[[s]]` with `Q = s²`. -/
noncomputable def γ (n : ℕ) : K⟦X⟧ := ∑ j ∈ range n, (X : K⟦X⟧) ^ (2 * (j * (n - 1 - j)))

/-- **Lemma P124 (i)** (v148): `γ₁ = 1`, `γ₂ = 2`, `γ_{n+2} = Qⁿγ_n + 2`.

Scope: in `K[[s]]` (`K` any field), `Q = s²`; the recurrence for every `n ≥ 0` (with `γ₀ = 0`).
The equivalent form `L(x) = x²L(Qx) + x(1 + x)/(1 − x)` is not stated; part (ii) (Kronecker's
identity) is not formalised.

[formalises: v148 Lemma P124 (i, recurrence)] -/
theorem lemmaP124_i : (γ 1 : K⟦X⟧) = 1 ∧ (γ 2 : K⟦X⟧) = 2 ∧
    ∀ n, (γ (n + 2) : K⟦X⟧) = X ^ (2 * n) * γ n + 2 := by
  refine ⟨by simp [γ], by simp [γ, sum_range_succ]; norm_num, fun n ↦ ?_⟩
  rw [γ, sum_range_succ, sum_range_succ', γ, mul_sum]
  have e : ∀ j ∈ range n, (X : K⟦X⟧) ^ (2 * ((j + 1) * (n + 2 - 1 - (j + 1)))) =
      X ^ (2 * n) * X ^ (2 * (j * (n - 1 - j))) := fun j hj ↦ by
    have := mem_range.mp hj
    rw [← pow_add]
    congr 1
    obtain ⟨d, rfl⟩ : ∃ d, n = j + 1 + d := ⟨n - j - 1, by omega⟩
    rw [show j + 1 + d + 2 - 1 - (j + 1) = d + 1 by omega, show j + 1 + d - 1 - j = d by omega]
    ring
  rw [sum_congr rfl e]
  simp only [zero_mul, mul_zero, pow_zero, show n + 2 - 1 - (n + 1) = 0 by omega]
  ring

/-- `L(sz) = Σ_{n≥0} γ_n sⁿzⁿ` (`γ₀ = 0`). -/
noncomputable def Lsz : ZR K := ∑' n : ℕ, ι (γ n) * z n * X ^ n

lemma hasSum_Lsz : HasSum (fun n : ℕ ↦ ι (γ n) * z n * X ^ n) (Lsz : ZR K) :=
  (PowerSeries.DiscreteTopology.summable_mul_pow (f := fun n ↦ ι (γ n) * z n)).hasSum

/-- `x_m = Q^{m/2}·CT[Θ(z)H_m(z)L(sz)]` (v149). -/
noncomputable def xm (m : ℕ) : K⟦X⟧ := X ^ m * CT (Θ * (H m * Lsz))

lemma CT_Θ_H_ι (m : ℕ) (c : K⟦X⟧) (n : ℤ) :
    CT (Θ * (H m * (ι c * z n))) = c * CT (Θ (K := K) * (H m * z n)) := by
  rw [← CT_ι_mul]; congr 1; ring

/-- `CT[Θ·H_m·zⁿ] = 0` for `1 ≤ n < m` and for `n ≢ m mod 2`. -/
lemma CT_Θ_H_zero (m n : ℕ) (hn : 1 ≤ n) (h : ∀ j : ℕ, n ≠ m + 2 * j) :
    CT (Θ (K := K) * (H m * z n)) = 0 := by
  rcases Nat.even_or_odd (n + m) with ⟨r, hr⟩ | ⟨r, hr⟩
  · -- same parity, so n < m
    have hlt : n < m := by
      by_contra hc; exact h ((n - m) / 2) (by omega)
    have := CT_Θ_H_gen (K := K) m (-(((m - n) / 2 : ℕ) : ℤ))
    rw [show (m : ℤ) + 2 * -(((m - n) / 2 : ℕ) : ℤ) = n by push_cast; omega] at this
    rw [this]
    simp_rw [← sub_eq_add_neg]
    exact sum_θc_vanish m _ (by omega) (by omega)
  · have := CT_Θ_H_odd (K := K) m (((n : ℤ) - m - 1) / 2)
    rw [show (m : ℤ) + 2 * (((n : ℤ) - m - 1) / 2) + 1 = n by omega] at this
    exact this

/-- **Lemma P127 (i)** (v149): `x_m = Q^m·Σ_{j≥0} (−1)ʲQ^{j(j+1)/2}e_{m,j}γ_{m+2j}`.

Scope: in `K[[s]]` (`K` any field), `Q = s²`, sum in the coefficientwise topology; `x_m =
s^m·CT[Θ·H_m·L(sz)]` with `Θ`, `H_m`, `L(sz)` in `K[z, z⁻¹][[s]]` (`xm`). That it is a power
series in `Q` with integer coefficients is not stated.

[formalises: v149 Lemma P127 (i)] -/
theorem hasSum_xm (m : ℕ) : HasSum (fun j : ℕ ↦ X ^ (2 * m) * ((-1) ^ j * X ^ (j * (j + 1)) *
    eC m j * γ (m + 2 * j))) (xm m : K⟦X⟧) := by
  have h := (hasSum_CT (((hasSum_Lsz (K := K)).mul_left (H m)).mul_left Θ)).mul_left
    ((X : K⟦X⟧) ^ m)
  have ea : ∀ n : ℕ, (X : K⟦X⟧) ^ m * CT (Θ * (H m * (ι (γ n) * z n * X ^ n))) =
      X ^ m * (γ n * X ^ n * CT (Θ (K := K) * (H m * z n))) := fun n ↦ by
    rw [show ι (γ n) * z n * X ^ n = ι (γ n * X ^ n) * (z n : ZR K) by
      rw [map_mul, map_pow, ι_X]; ring, CT_Θ_H_ι]
  simp_rw [ea] at h
  have hg : Function.Injective (fun j : ℕ ↦ m + 2 * j) := fun a b hab ↦ by
    simp only at hab; omega
  have h2 := (hg.hasSum_iff (f := fun n : ℕ ↦ (X : K⟦X⟧) ^ m *
    (γ n * X ^ n * CT (Θ (K := K) * (H m * z n)))) (fun n hn ↦ by
      simp only [Set.mem_range, not_exists] at hn
      rcases Nat.eq_zero_or_pos n with rfl | hpos
      · simp [γ]
      · rw [CT_Θ_H_zero m n hpos (fun j h ↦ hn j h.symm)]
        ring)).mpr h
  rw [xm]
  convert h2 using 1
  funext j
  have := CT_Θ_H (K := K) m j
  simp only [Function.comp_apply]
  rw [show ((m + 2 * j : ℕ) : ℤ) = (m : ℤ) + 2 * j by push_cast; ring, this]
  have hc := choose_two_mul_two j
  have e : 2 * j.choose 2 + 2 * j = j * (j + 1) := by zify; linear_combination hc
  rw [show (X : K⟦X⟧) ^ (j * (j + 1)) = X ^ (2 * j.choose 2) * X ^ (2 * j) by
    rw [← pow_add, e], pow_add, show 2 * m = m + m by ring, pow_add]
  ring

/-! ## The identity (C) of Lemma P127 -/

section Field

variable {F : Type*} [Field F]

/-- `e_{m,j} = (q^j; q)_m + q^j(q^{j+1}; q)_m` over a field. -/
def eF (q : F) (m j : ℕ) : F := (q ^ j; q)_m + q ^ j * (q ^ (j + 1); q)_m

lemma poch_shift (q : F) (a n : ℕ) : (q ^ (a + 1); q)_n * (q; q)_a = (q; q)_(a + n) := by
  rw [qPochhammer_add' (a := q) a n, pow_succ', mul_comm]

lemma poch_one_succ (q : F) (k : ℕ) : (q; q)_(k + 1) = (q; q)_k * (1 - q ^ (k + 1)) := by
  rw [qPochhammer_succ', ← pow_succ']

lemma qChoose_poch (q : F) (n k : ℕ) :
    qChoose q (n + k) k * (q; q)_k * (q; q)_n = (q; q)_(n + k) := by
  have := qChoose_mul_qPochhammer_mul_qPochhammer (q := q) (show k ≤ n + k by omega)
  rwa [Nat.add_sub_cancel] at this

/-- **(C)** of Lemma P127 (v149), with `j + 1` in place of `j`:
`e_{m+2,j} + q^{m+j+1}e_{m,j+1} = (q)_m([m + j; j] + q^{m+3j+3}[m + j + 1; j + 1])`. -/
lemma identC {q : F} (hP : ∀ k, (q; q)_k ≠ 0) (m j : ℕ) :
    eF q (m + 2) j + q ^ (m + j + 1) * eF q m (j + 1) =
      (q; q)_m * (qChoose q (m + j) j + q ^ (m + 3 * j + 3) * qChoose q (m + j + 1) (j + 1)) := by
  have hq1 : ∀ k : ℕ, (1 : F) - q ^ (k + 1) ≠ 0 := fun k h ↦ by
    have := hP (k + 1); rw [poch_one_succ, h, mul_zero] at this; exact this rfl
  have v1 : qChoose q (m + j) j = (q; q)_(m + j) / ((q; q)_j * (q; q)_m) := by
    rw [eq_div_iff (mul_ne_zero (hP _) (hP _))]; linear_combination qChoose_poch q m j
  have v2 : qChoose q (m + j + 1) (j + 1) =
      (q; q)_(m + j + 1) / ((q; q)_(j + 1) * (q; q)_m) := by
    rw [eq_div_iff (mul_ne_zero (hP _) (hP _))]
    have := qChoose_poch q m (j + 1)
    rw [show m + (j + 1) = m + j + 1 by ring] at this
    linear_combination this
  have t0 : (q ^ j; q)_(m + 2) = (q; q)_(m + j + 1) * (1 - q ^ j) / (q; q)_j := by
    rw [eq_div_iff (hP _), show m + 2 = (m + 1) + 1 by ring, qPochhammer_succ, ← pow_succ,
      mul_assoc, poch_shift, show j + (m + 1) = m + j + 1 by ring]
    ring
  have w2 : (q ^ (j + 1); q)_(m + 2) = (q; q)_(m + j + 1 + 1) / (q; q)_j := by
    rw [eq_div_iff (hP _), poch_shift, show j + (m + 2) = m + j + 1 + 1 by ring]
  have w1 : (q ^ (j + 1); q)_m = (q; q)_(m + j) / (q; q)_j := by
    rw [eq_div_iff (hP _), poch_shift, add_comm]
  have w4 : (q ^ (j + 1 + 1); q)_m = (q; q)_(m + j + 1) / (q; q)_(j + 1) := by
    rw [eq_div_iff (hP _), poch_shift, show j + 1 + m = m + j + 1 by ring]
  rw [eF, eF, t0, w2, w1, w4, v1, v2, poch_one_succ q (m + j + 1), poch_one_succ q (m + j),
    poch_one_succ q j]
  have hA := hP j
  have hB := hP (m + j)
  have hC := hP m
  have h1 := hq1 j
  have h2 := hq1 (m + j)
  have h3 := hq1 (m + j + 1)
  field_simp
  ring

end Field

/-! ## Lemma P127 (ii) -/

lemma summable_of_dvd {f : ℕ → K⟦X⟧} (h : ∀ j, (X : K⟦X⟧) ^ j ∣ f j) : Summable f := by
  choose g hg using h
  have : f = fun j ↦ g j * X ^ j := funext fun j ↦ by rw [hg j, mul_comm]
  rw [this]
  exact PowerSeries.DiscreteTopology.summable_mul_pow

lemma poch_pp_ne (k : ℕ) : (((pp : K⸨X⸩) ^ 2); pp ^ 2)_k ≠ 0 :=
  prod_ne_zero_iff.mpr fun i _ ↦ by
    rw [← pow_mul, ← pow_add]; exact V61.one_sub_pp_ne_zero (by omega)

lemma eC_eq (m j : ℕ) : (eC m j : K⟦X⟧) =
    (((X : K⟦X⟧) ^ 2) ^ j; X ^ 2)_m + (X ^ 2) ^ j * (((X : K⟦X⟧) ^ 2) ^ (j + 1); X ^ 2)_m := by
  rw [eC, pow_mul, show 2 * j + 2 = 2 * (j + 1) by ring, pow_mul]

/-- (C) of Lemma P127 in `K[[s]]`, `Q = s²`. -/
lemma identC_X (m j : ℕ) :
    eC (K := K) (m + 2) j + X ^ (2 * (m + j + 1)) * eC m (j + 1) =
      (X ^ 2; X ^ 2)_m * (qChoose (X ^ 2 : K⟦X⟧) (m + j) j +
        X ^ (2 * (m + 3 * j + 3)) * qChoose (X ^ 2 : K⟦X⟧) (m + j + 1) (j + 1)) := by
  apply HahnSeries.ofPowerSeries_injective (Γ := ℤ) (R := K)
  have := identC (q := (pp : K⸨X⸩) ^ 2) poch_pp_ne m j
  rw [eF, eF] at this
  rw [eC_eq, eC_eq, pow_mul, pow_mul]
  simp only [map_add, map_mul, map_pow, map_qPochhammer, map_qChoose,
    HahnSeries.ofPowerSeries_X]
  exact this

/-- `φ_{m,j} = (−1)ʲQ^{j(j+1)/2}[m + j; j]`, the terms of `φ_m(1)`. -/
noncomputable def φmj (m j : ℕ) : K⟦X⟧ :=
  (-1) ^ j * X ^ (j * (j + 1)) * qChoose (X ^ 2 : K⟦X⟧) (m + j) j

lemma X_pow_dvd_φmj (m j : ℕ) : (X : K⟦X⟧) ^ j ∣ φmj m j :=
  dvd_mul_of_dvd_left (dvd_mul_of_dvd_right (pow_dvd_pow _ (Nat.le_mul_of_pos_right j
    (by omega))) _) _

/-- `φ_m(1) = Σ_{j≥0} (−1)ʲQ^{j(j+1)/2}[m + j; j]` (v149). -/
noncomputable def φ1 (m : ℕ) : K⟦X⟧ := ∑' j, φmj m j

lemma hasSum_φ1 (m : ℕ) : HasSum (φmj m) (φ1 m : K⟦X⟧) :=
  (summable_of_dvd (X_pow_dvd_φmj m)).hasSum

/-- **Lemma P127 (ii)** (v149): `x_{m+2} = Q^{m+2}x_m + 2Q^{m+2}(Q)_mφ_m(1)`.

Scope: in `K[[s]]` (`K` any field), `Q = s²`, `x_m` as in `xm`, `φ_m(1)` summed in the
coefficientwise topology; every `m ≥ 0`. The identity (C) is `identC` (over a field, for
`q` with `(q; q)_k ≠ 0`) and `identC_X`.

[formalises: v149 Lemma P127 (ii)] -/
theorem lemmaP127_ii (m : ℕ) : (xm (m + 2) : K⟦X⟧) =
    X ^ (2 * (m + 2)) * xm m + 2 * X ^ (2 * (m + 2)) * (X ^ 2; X ^ 2)_m * φ1 m := by
  set P : K⟦X⟧ := X ^ (2 * (m + 2)) * (X ^ 2; X ^ 2)_m with hP
  set d : ℕ → K⟦X⟧ := fun j ↦ P * φmj m j * (X ^ (2 * (m + 2 * j)) * γ (m + 2 * j)) with hd
  set c : ℕ → K⟦X⟧ := fun j ↦ P * φmj m j * γ (m + 2 * j + 2) with hc
  have hdS : Summable d := summable_of_dvd fun j ↦
    dvd_mul_of_dvd_left (dvd_mul_of_dvd_right (X_pow_dvd_φmj m j) _) _
  have hcd : HasSum (fun j ↦ c j - d j) (2 * P * φ1 m) := by
    convert (hasSum_φ1 (K := K) m).mul_left (2 * P) using 1
    funext j
    simp only [hc, hd, (lemmaP124_i (K := K)).2.2]
    ring
  have hcS : HasSum c (∑' j, d j + 2 * P * φ1 m) := by
    convert hcd.add hdS.hasSum using 1
    · funext j; ring
    · ring
  have hd1 : HasSum (fun j ↦ d (j + 1)) (∑' j, d j - d 0) := by
    have := (hasSum_nat_add_iff' (f := d) 1).mpr hdS.hasSum
    simpa using this
  have hB1 := (hasSum_nat_add_iff' (f := fun j : ℕ ↦ X ^ (2 * m) * ((-1) ^ j * X ^ (j * (j + 1)) *
    eC m j * (γ (m + 2 * j) : K⟦X⟧))) 1).mpr (hasSum_xm m)
  simp only [sum_range_one] at hB1
  have h1 := (hasSum_xm (K := K) (m + 2)).sub (hB1.mul_left (X ^ (2 * (m + 2))))
  have h2 := hcS.sub hd1
  have key : ∀ j : ℕ, X ^ (2 * (m + 2)) * ((-1) ^ j * X ^ (j * (j + 1)) * eC (m + 2) j *
      (γ (m + 2 + 2 * j) : K⟦X⟧)) - X ^ (2 * (m + 2)) * (X ^ (2 * m) *
      ((-1) ^ (j + 1) * X ^ ((j + 1) * (j + 1 + 1)) * eC m (j + 1) * γ (m + 2 * (j + 1)))) =
      c j - d (j + 1) := fun j ↦ by
    simp only [hc, hd, hP, φmj]
    rw [show m + 2 + 2 * j = m + 2 * j + 2 by ring, show m + 2 * (j + 1) = m + 2 * j + 2 by ring,
      show m + (j + 1) = m + j + 1 by ring]
    linear_combination (X ^ (2 * (m + 2)) * (-1) ^ j * X ^ (j * (j + 1)) *
      (γ (m + 2 * j + 2) : K⟦X⟧)) * identC_X (K := K) m j
  simp_rw [key] at h1
  have e := h1.unique h2
  have hd0 : X ^ (2 * (m + 2)) * (X ^ (2 * m) * ((-1) ^ 0 * X ^ (0 * (0 + 1)) * eC m 0 *
      (γ (m + 2 * 0) : K⟦X⟧))) = d 0 := by
    simp only [hd, hP, φmj, eC]
    rcases m with _ | k
    · simp [γ]
    · rw [qPochhammer_succ]; simp; ring
  rw [← hd0] at e
  linear_combination e

/-- `e_{m,j+1}·(q)_{j+1} = (1 − q^{m+2j+2})(q)_{m+j}` in any commutative ring. -/
lemma eF_succ_mul {R : Type*} [CommRing R] (q : R) (m j : ℕ) :
    ((q ^ (j + 1); q)_m + q ^ (j + 1) * (q ^ (j + 1 + 1); q)_m) * (q; q)_(j + 1) =
      (1 - q ^ (m + 2 * j + 2)) * (q; q)_(m + j) := by
  have s1 : (q ^ (j + 1); q)_m * (q; q)_j = (q; q)_(m + j) := by
    rw [add_comm m j, qPochhammer_add' (a := q) j m, pow_succ', mul_comm]
  have s2 : (q ^ (j + 1 + 1); q)_m * (q; q)_(j + 1) = (q; q)_(m + j) * (1 - q ^ (m + j + 1)) := by
    have : (q; q)_(m + j) * (1 - q ^ (m + j + 1)) = (q; q)_(j + 1 + m) := by
      rw [show j + 1 + m = m + j + 1 by ring, qPochhammer_succ', ← pow_succ']
    rw [this, qPochhammer_add' (a := q) (j + 1) m, pow_succ' q (j + 1), mul_comm]
  have s3 : (q; q)_(j + 1) = (q; q)_j * (1 - q ^ (j + 1)) := by
    rw [qPochhammer_succ', ← pow_succ']
  calc _ = (q ^ (j + 1); q)_m * (q; q)_(j + 1) + q ^ (j + 1) *
        ((q ^ (j + 1 + 1); q)_m * (q; q)_(j + 1)) := by ring
    _ = _ := by
      rw [s2, s3, ← mul_assoc, s1]
      ring

/-- **Lemma P126 (iii)** (v149): `e_{m,j}(Q)_j = (1 − Q^{m+2j})(Q)_{m+j−1}` for `j ≥ 1`,
`e_{m,0} = (Q)_m` for `m ≥ 1`, `e_{0,0} = 2`.

Scope: in `K[[s]]` (`K` any field), `Q = s²`; the quotient by `(Q)_j` is written as a product,
with `j + 1` in place of `j`. The case `−m < j < 0` (`e_{m,j} = 0`, with negative powers of `Q`)
is not formalised; its use, the vanishing of the constant terms, is `CT_Θ_H_neg`.

[formalises: v149 Lemma P126 (iii, j ≥ 0)] -/
theorem lemmaP126_iii :
    (∀ m j : ℕ, (eC m (j + 1) : K⟦X⟧) * (X ^ 2; X ^ 2)_(j + 1) =
      (1 - X ^ (2 * (m + 2 * (j + 1)))) * (X ^ 2; X ^ 2)_(m + j)) ∧
    (∀ m : ℕ, (eC (m + 1) 0 : K⟦X⟧) = (X ^ 2; X ^ 2)_(m + 1)) ∧ (eC 0 0 : K⟦X⟧) = 2 := by
  refine ⟨fun m j ↦ ?_, fun m ↦ ?_, ?_⟩
  · rw [eC_eq, show 2 * (m + 2 * (j + 1)) = 2 * (m + 2 * j + 2) by ring, pow_mul]
    exact eF_succ_mul _ m j
  · rw [eC, qPochhammer_succ]; simp
  · simp [eC]; norm_num

/-! ## Lemma P127 (iii) -/

lemma summable_of_dvd' {α : Type*} {n : α → ℕ} (hn : Filter.Tendsto n Filter.cofinite
    Filter.atTop) {f : α → K⟦X⟧} (h : ∀ a, (X : K⟦X⟧) ^ n a ∣ f a) : Summable f := by
  choose g hg using h
  have : f = fun a ↦ g a * X ^ n a := funext fun a ↦ by rw [hg a, mul_comm]
  rw [this]
  exact PowerSeries.DiscreteTopology.summable_mul_pow_of_tendsto_atTop hn

lemma tendsto_add_cofinite : Filter.Tendsto (fun p : ℕ × ℕ ↦ p.1 + p.2) Filter.cofinite
    Filter.atTop :=
  Filter.tendsto_atTop.2 fun b ↦ Filter.eventually_cofinite.2
    (((Set.finite_Iic b).prod (Set.finite_Iic b)).subset fun p hp ↦ by
      simp only [Set.mem_ofPred_eq, Set.mem_prod, Set.mem_Iic] at hp ⊢; omega)

lemma poch_X_ne (k : ℕ) : ((X : K⟦X⟧) ^ 2; X ^ 2)_k ≠ 0 := fun h ↦ by
  have := congrArg PowerSeries.constantCoeff h
  rw [map_qPochhammer, map_pow, constantCoeff_X, map_zero] at this
  simp [qPochhammer] at this

lemma qcp {a b c : ℕ} (h : a = b + c) :
    qChoose (X ^ 2 : K⟦X⟧) a c * (X ^ 2; X ^ 2)_c * (X ^ 2; X ^ 2)_b = (X ^ 2; X ^ 2)_a := by
  subst h
  have := qChoose_mul_qPochhammer_mul_qPochhammer (q := (X ^ 2 : K⟦X⟧)) (show c ≤ b + c by omega)
  rwa [Nat.add_sub_cancel] at this

lemma qChoose_mul_qChoose (i r l : ℕ) :
    qChoose (X ^ 2 : K⟦X⟧) (i + r) i * qChoose (X ^ 2 : K⟦X⟧) (i + r + l) l =
      qChoose (X ^ 2 : K⟦X⟧) (i + (r + l)) (r + l) * qChoose (X ^ 2 : K⟦X⟧) (r + l) l := by
  apply mul_right_cancel₀ (mul_ne_zero (mul_ne_zero (poch_X_ne (K := K) i) (poch_X_ne r))
    (poch_X_ne l))
  have h1 := qcp (K := K) (show i + r = r + i by ring)
  have h2 := qcp (K := K) (show i + r + l = (i + r) + l by ring)
  have h3 := qcp (K := K) (show i + (r + l) = i + (r + l) by ring)
  have h4 := qcp (K := K) (show r + l = r + l by ring)
  rw [show i + (r + l) = i + r + l by ring] at h3 ⊢
  linear_combination (qChoose (X ^ 2 : K⟦X⟧) (i + r + l) l * (X ^ 2; X ^ 2)_l) * h1 + h2 -
    (qChoose (X ^ 2 : K⟦X⟧) (i + r + l) (r + l) * (X ^ 2; X ^ 2)_i) * h4 - h3

/-- The terms `[i + r; i]Q^{i+r}φ_{i+r,l}` of the double sum in Lemma P127 (iii). -/
noncomputable def Fiii (i : ℕ) (p : ℕ × ℕ) : K⟦X⟧ :=
  qChoose (X ^ 2 : K⟦X⟧) (i + p.1) i * X ^ (2 * (i + p.1)) * φmj (i + p.1) p.2

lemma sum_Fiii (i N : ℕ) : ∑ p ∈ antidiagonal N, (Fiii i p : K⟦X⟧) =
    if N = 0 then X ^ (2 * i) else 0 := by
  have e : ∀ p ∈ antidiagonal N, (Fiii i p : K⟦X⟧) =
      X ^ (2 * i) * X ^ (2 * N) * qChoose (X ^ 2 : K⟦X⟧) (i + N) N *
        (qChoose (X ^ 2 : K⟦X⟧) N p.2 * (-1) ^ p.2 * (X ^ 2) ^ p.2.choose 2) := by
    rintro ⟨r, l⟩ hp
    rw [HasAntidiagonal.mem_antidiagonal] at hp
    subst hp
    simp only [Fiii, φmj]
    have hq := qChoose_mul_qChoose (K := K) i r l
    have hc := choose_two_mul_two l
    have : (X : K⟦X⟧) ^ (l * (l + 1)) = (X ^ 2) ^ l.choose 2 * X ^ (2 * l) := by
      rw [← pow_mul, ← pow_add]; congr 1; zify; linear_combination -hc
    rw [this, show i + r + l = i + (r + l) by ring] at *
    linear_combination (X ^ (2 * (i + r)) * (-1) ^ l * (X ^ 2) ^ l.choose 2 * X ^ (2 * l)) * hq
  rw [sum_congr rfl e, ← mul_sum]
  have e2 : ∑ p ∈ antidiagonal N, (qChoose (X ^ 2 : K⟦X⟧) N p.2 * (-1) ^ p.2 *
      (X ^ 2) ^ p.2.choose 2) = (1; X ^ 2)_N := by
    rw [qPochhammer_eq_sum_qChoose, ← Finset.Nat.sum_antidiagonal_swap]
    simp only [Prod.snd_swap]
    rw [Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun a _ ↦ qChoose (X ^ 2 : K⟦X⟧) N a *
      (-1) ^ a * (X ^ 2) ^ a.choose 2)]
  rw [e2]
  rcases N with _ | n
  · simp
  · rw [qPochhammer_succ]; simp

/-- **Lemma P127 (iii)** (v149): `Σ_{m≥i} [m; i]Q^mφ_m(1) = Qⁱ`.

Scope: in `K[[s]]` (`K` any field), `Q = s²`, sum over all `m ≥ 0` (the terms `m < i` are zero)
in the coefficientwise topology; `φ_m(1)` as in `φ1`. The rearrangement is a sum over pairs
`(m − i, l)`, grouped along antidiagonals.

[formalises: v149 Lemma P127 (iii)] -/
theorem lemmaP127_iii (i : ℕ) : HasSum (fun m ↦ qChoose (X ^ 2 : K⟦X⟧) m i * X ^ (2 * m) * φ1 m)
    ((X : K⟦X⟧) ^ (2 * i)) := by
  have hS : Summable (Fiii (K := K) i) := summable_of_dvd' tendsto_add_cofinite fun p ↦ by
    rw [pow_add]
    refine mul_dvd_mul ?_ (X_pow_dvd_φmj _ _)
    exact dvd_mul_of_dvd_right (pow_dvd_pow _ (by omega)) _
  have hT : HasSum (fun N ↦ ∑ p ∈ antidiagonal N, (Fiii i p : K⟦X⟧)) (∑' p, Fiii i p) := by
    have := (Finset.HasAntidiagonal.sigmaAntidiagonalEquivProd (A := ℕ)).hasSum_iff.2 hS.hasSum
    refine this.sigma (g := fun N ↦ ∑ p ∈ antidiagonal N, (Fiii i p : K⟦X⟧)) fun N ↦ ?_
    rw [← Finset.sum_coe_sort]
    exact hasSum_fintype (fun c : antidiagonal N ↦ Fiii (K := K) i c.1)
  have h0 : HasSum (fun N ↦ ∑ p ∈ antidiagonal N, (Fiii i p : K⟦X⟧)) (X ^ (2 * i)) := by
    simp_rw [sum_Fiii]
    exact hasSum_ite_eq 0 _
  have htot := h0.unique hT
  have hR : HasSum (fun r ↦ qChoose (X ^ 2 : K⟦X⟧) (i + r) i * X ^ (2 * (i + r)) * φ1 (i + r))
      ((X : K⟦X⟧) ^ (2 * i)) := by
    rw [htot]
    refine hS.hasSum.prod_fiberwise (g := fun r ↦ qChoose (X ^ 2 : K⟦X⟧) (i + r) i *
      X ^ (2 * (i + r)) * φ1 (i + r)) fun r ↦ ?_
    exact (hasSum_φ1 (K := K) (i + r)).mul_left
      (qChoose (X ^ 2 : K⟦X⟧) (i + r) i * X ^ (2 * (i + r)))
  have hinj : Function.Injective (fun r : ℕ ↦ i + r) := fun a b h ↦ by simpa using h
  refine (hinj.hasSum_iff fun m hm ↦ ?_).1 hR
  have : m < i := by
    by_contra hc
    exact hm ⟨m - i, by simp only; omega⟩
  rw [qChoose_eq_zero_of_lt this]; ring

/-- **Lemma P127** (v149): (i) `x_m = Q^m·Σ_{j≥0}(−1)ʲQ^{j(j+1)/2}e_{m,j}γ_{m+2j}`;
(ii) `x_{m+2} = Q^{m+2}x_m + 2Q^{m+2}(Q)_mφ_m(1)`; (iii) `Σ_{m≥i}[m; i]Q^mφ_m(1) = Qⁱ`.

Scope: as the three parts (`hasSum_xm`, `lemmaP127_ii`, `lemmaP127_iii`): in `K[[s]]`, `Q = s²`,
over any field `K`, sums in the coefficientwise topology; that `x_m` has integer coefficients is
not stated (as in (i)).

[formalises: v149 Lemma P127] -/
theorem lemmaP127 (m i : ℕ) :
    HasSum (fun j : ℕ ↦ X ^ (2 * m) * ((-1) ^ j * X ^ (j * (j + 1)) * eC m j * γ (m + 2 * j)))
      (xm m : K⟦X⟧) ∧
    (xm (m + 2) : K⟦X⟧) =
      X ^ (2 * (m + 2)) * xm m + 2 * X ^ (2 * (m + 2)) * (X ^ 2; X ^ 2)_m * φ1 m ∧
    HasSum (fun m ↦ qChoose (X ^ 2 : K⟦X⟧) m i * X ^ (2 * m) * φ1 m) ((X : K⟦X⟧) ^ (2 * i)) :=
  ⟨hasSum_xm m, lemmaP127_ii m, lemmaP127_iii i⟩

end MockTheta.ZS
