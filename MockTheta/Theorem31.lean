module

public import MockTheta.Theorem32
public import MockTheta.ForMathlib.PowerSeriesHasSum
public import MockTheta.ForMathlib.ValuedNonarchimedean
import Mathlib.Tactic

/-!
# Theorem 31 (v41): Theorem 32 at `ζ = x·r^{1/2}`

v41 works with `|r| < 1`, `q = r²`, `y = −r` and the functions

* `G(x) = Σ_{m≥0} x^m r^{m(m+1)/2}/(r²;r²)_m`,
* `U(z) = Σ_k z^k r^{k²+k} (−r;r²)_k`, with `u = U₀ = U(−1)` and `v = U₁ = U(−r²)`
  (`U_j = Σ_k (−1)^k r^{k²+k+2jk} (−r;r²)_k = U(−r^{2j})`),
* `T_n = Σ_{m≤n} (−r)^m/(r²;r²)_m` and `𝒯(x) = Σ_n xⁿ r^{n(n+1)/2} T_n`.

Here `r` is formal: everything lives in the field `K⸨X⸩` of Laurent series in `p = r^{1/2}` over
a field `K`, with the `X`-adic topology, and every series above is an infinite sum in that field
(`G x`, `U z`, `calT31 x`). The values at points `x` with `v x ≤ 1` are evaluations of the power
series of Theorem 32 at `ζ = x·p`; the series converge there because the orders of their terms
grow (`ForMathlib/ValuedNonarchimedean.lean`), and evaluation commutes with sums and products
(`ForMathlib/PowerSeriesHasSum.lean`). So Theorem 32 (b), (c) give:

* `theorem31_a_general`: `G(xr)·U(x²) − x·r·G(x)·U(x²r²) = 𝒯(−x)` for every `x` with `v x ≤ 1`;
  at `x = i` this is `G(ir)·u − i·r·G(i)·v = 𝒯(−i)`, the second equality of **Theorem 31 (a)**
  (`theorem31_a`).
* `theorem31_b_general`: `G(x)·G(−xr) + G(xr)·G(−x) = 2` for every `x` with `v x ≤ 1`; at
  `x = i·r^J` this is **Theorem 31 (b)** (`theorem31_b`).

These are identities of formal Laurent series in `r^{1/2}` (all terms are power series in `r`):
the coefficientwise form of v41's statements, which v41 also states "as identities of power
series". The analytic statement for complex `|r| < 1` is not derived here. Not done: the first
equality of (a) (the sum over `j` of `G(i r^{j+1})`), and (c) (real and imaginary parts).
-/

open Finset PowerSeries Filter WithZero
open scoped QTheory LaurentSeries

@[expose] public section

namespace MockTheta.Theorem31

variable {K : Type*} [Field K]

/-- `p = r^{1/2}`, the variable of the Laurent series. -/
noncomputable def pp : K⸨X⸩ := HahnSeries.single 1 1

/-- `r = p²`. -/
noncomputable def rr : K⸨X⸩ := pp ^ 2

/-- `G(x) = Σ_{m≥0} x^m r^{m(m+1)/2}/(r²;r²)_m` (v41). -/
noncomputable def G (x : K⸨X⸩) : K⸨X⸩ :=
  ∑' m : ℕ, x ^ m * rr ^ ((m + 1).choose 2) / (rr ^ 2; rr ^ 2)_m

/-- `U(z) = Σ_k z^k r^{k²+k} (−r;r²)_k` (v41's `U_j` is `U(−r^{2j})`). -/
noncomputable def U (z : K⸨X⸩) : K⸨X⸩ :=
  ∑' k : ℕ, z ^ k * rr ^ (k ^ 2 + k) * (-rr; rr ^ 2)_k

/-- `T_n = Σ_{m≤n} (−r)^m/(r²;r²)_m`, the partial sums of `1/(−r;r²)∞` (v41). -/
noncomputable def T (n : ℕ) : K⸨X⸩ :=
  ∑ m ∈ range (n + 1), (-rr) ^ m / (rr ^ 2; rr ^ 2)_m

/-- `𝒯(x) = Σ_n xⁿ r^{n(n+1)/2} T_n` (v41). -/
noncomputable def calT31 (x : K⸨X⸩) : K⸨X⸩ :=
  ∑' n : ℕ, x ^ n * rr ^ ((n + 1).choose 2) * T n

/-! ## Valuations -/

variable (K) in
/-- The valuation ring of `K⸨X⸩`: the elements `f` with `v f ≤ 1`, i.e. the power series. -/
noncomputable abbrev intLS : Subring K⸨X⸩ := (Valued.v : Valuation K⸨X⸩ ℤᵐ⁰).integer

lemma v_pp : Valued.v (pp : K⸨X⸩) = exp (-1) := by
  simpa [pp] using LaurentSeries.valuation_single_zpow K 1

lemma pp_ne_zero : (pp : K⸨X⸩) ≠ 0 := by
  simp [pp]

lemma pp_mem : (pp : K⸨X⸩) ∈ intLS K := by
  rw [Valuation.mem_integer_iff, v_pp, ← exp_zero, exp_le_exp]
  norm_num

lemma rr_mem : (rr : K⸨X⸩) ∈ intLS K := pow_mem pp_mem 2

lemma rr_sq : (rr : K⸨X⸩) ^ 2 = pp ^ 4 := by
  rw [rr, ← pow_mul]

lemma C_mem (c : K) : (HahnSeries.C c : K⸨X⸩) ∈ intLS K := by
  rw [Valuation.mem_integer_iff, ← exp_zero, ← neg_zero,
    LaurentSeries.valuation_le_iff_coeff_lt_eq_zero]
  intro n hn
  simp [HahnSeries.C_apply, HahnSeries.coeff_single_of_ne hn.ne]

lemma v_pp_pow (k : ℕ) : Valued.v ((pp : K⸨X⸩) ^ k) = exp (-(k : ℤ)) := by
  rw [map_pow, v_pp, ← exp_nsmul]
  simp

lemma v_one_sub {k : ℕ} (hk : 0 < k) : Valued.v (1 - (pp : K⸨X⸩) ^ k) = 1 := by
  rw [Valuation.map_sub_eq_of_lt_left, map_one]
  rw [map_one, v_pp_pow, ← exp_zero, exp_lt_exp]
  omega

lemma v_qPoch (m : ℕ) : Valued.v (((pp : K⸨X⸩) ^ 4; pp ^ 4)_m) = 1 := by
  induction m with
  | zero => simp [qPochhammer_zero]
  | succ m ih =>
    rw [qPochhammer_succ', map_mul, ih, one_mul, ← pow_mul, ← pow_add]
    exact v_one_sub (by omega)

lemma qPoch_ne_zero (m : ℕ) : ((pp : K⸨X⸩) ^ 4; pp ^ 4)_m ≠ 0 := by
  intro h
  simpa [h] using v_qPoch (K := K) m

lemma qPoch_inv_mem (m : ℕ) : (((pp : K⸨X⸩) ^ 4; pp ^ 4)_m)⁻¹ ∈ intLS K := by
  rw [Valuation.mem_integer_iff, map_inv₀, v_qPoch, inv_one]

lemma qPoch_neg_rr_mem (k : ℕ) : ((-rr : K⸨X⸩); rr ^ 2)_k ∈ intLS K := by
  induction k with
  | zero => simp [qPochhammer_zero]
  | succ k ih =>
    rw [qPochhammer_succ']
    exact mul_mem ih (sub_mem (one_mem _) (mul_mem (neg_mem rr_mem) (pow_mem (pow_mem rr_mem _) _)))

lemma T_mem (n : ℕ) : (T n : K⸨X⸩) ∈ intLS K := by
  refine sum_mem fun m _ ↦ ?_
  rw [div_eq_mul_inv, rr_sq]
  exact mul_mem (pow_mem (neg_mem rr_mem) _) (qPoch_inv_mem m)

lemma v_le_of_eq {t w : K⸨X⸩} (e : ℕ) (hw : w ∈ intLS K) (ht : t = pp ^ e * w) :
    Valued.v t ≤ exp (-(e : ℤ)) := by
  rw [ht, map_mul, v_pp_pow]
  exact mul_le_of_le_one_right' ((Valuation.mem_integer_iff _ _).mp hw)

lemma two_mul_choose_two_succ (m : ℕ) : 2 * (m + 1).choose 2 = m ^ 2 + m := by
  induction m with
  | zero => rfl
  | succ m ih =>
    rw [Nat.choose_succ_succ' (m + 1), Nat.choose_one_right]
    nlinarith [ih]

lemma rr_pow_choose (m : ℕ) : (rr : K⸨X⸩) ^ ((m + 1).choose 2) = pp ^ (m ^ 2 + m) := by
  rw [rr, ← pow_mul, two_mul_choose_two_succ]

/-! ## Summability -/

lemma summable_G {x : K⸨X⸩} (hx : x ∈ intLS K) :
    Summable fun m : ℕ ↦ x ^ m * rr ^ ((m + 1).choose 2) / (rr ^ 2; rr ^ 2)_m := by
  refine LaurentSeries.summable_of_valuation_le 0 fun m ↦ ?_
  refine (v_le_of_eq (m ^ 2 + m) (mul_mem (pow_mem hx m) (qPoch_inv_mem m)) ?_).trans ?_
  · rw [rr_pow_choose, rr_sq]
    ring
  · rw [exp_le_exp]
    push_cast
    nlinarith

lemma summable_U {z : K⸨X⸩} (hz : z ∈ intLS K) :
    Summable fun k : ℕ ↦ z ^ k * rr ^ (k ^ 2 + k) * (-rr; rr ^ 2)_k := by
  refine LaurentSeries.summable_of_valuation_le 0 fun k ↦ ?_
  refine (v_le_of_eq (2 * (k ^ 2 + k)) (mul_mem (pow_mem hz k) (qPoch_neg_rr_mem k)) ?_).trans ?_
  · rw [rr, ← pow_mul]
    ring
  · rw [exp_le_exp]
    push_cast
    nlinarith

lemma summable_calT31 {x : K⸨X⸩} (hx : x ∈ intLS K) :
    Summable fun n : ℕ ↦ x ^ n * rr ^ ((n + 1).choose 2) * T n := by
  refine LaurentSeries.summable_of_valuation_le 0 fun n ↦ ?_
  refine (v_le_of_eq (n ^ 2 + n) (mul_mem (pow_mem hx n) (T_mem n)) ?_).trans ?_
  · rw [rr_pow_choose]
    ring
  · rw [exp_le_exp]
    push_cast
    nlinarith

/-! ## The series of Theorem 32 at `ζ = x·p` -/

lemma hasSum_nahmH {x b : K⸨X⸩} (hx : x ∈ intLS K) (hb : b = x * pp) :
    HasSum (fun m ↦ coeff m (nahmH (pp : K⸨X⸩)) * b ^ m) (G x) := by
  have e : (fun m ↦ coeff m (nahmH (pp : K⸨X⸩)) * b ^ m) =
      fun m ↦ x ^ m * rr ^ ((m + 1).choose 2) / (rr ^ 2; rr ^ 2)_m := by
    funext m
    have hq := qPoch_ne_zero (K := K) m
    simp only [nahmH, coeff_mk, hb, rr_pow_choose, rr_sq]
    field_simp
    ring
  rw [e]
  exact (summable_G hx).hasSum

lemma hasSum_famZeta {x b : K⸨X⸩} (hx : x ∈ intLS K) (hb : b = x * pp) :
    HasSum (fun N ↦ coeff N (famZeta (pp : K⸨X⸩) (-rr)) * b ^ N) (U (x ^ 2)) := by
  have hinj : Function.Injective fun k : ℕ ↦ 2 * k := fun a b h ↦ by simpa using h
  rw [← hinj.hasSum_iff]
  · have e : ((fun N ↦ coeff N (famZeta (pp : K⸨X⸩) (-rr)) * b ^ N) ∘ fun k ↦ 2 * k) =
        fun k ↦ (x ^ 2) ^ k * rr ^ (k ^ 2 + k) * (-rr; rr ^ 2)_k := by
      funext k
      simp only [Function.comp_apply, famZeta, coeff_mk, even_two_mul, ite_true,
        Nat.mul_div_cancel_left _ two_pos, hb, rr_sq]
      have h2 : 2 * (k ^ 2 + k) = 4 * k.choose 2 + 4 * k := by
        rw [← two_mul_choose_two_succ, Nat.choose_succ_succ' k, Nat.choose_one_right]
        ring
      have e1 : (rr : K⸨X⸩) ^ (k ^ 2 + k) = pp ^ (4 * k.choose 2) * pp ^ (4 * k) := by
        rw [rr, ← pow_mul, h2, pow_add]
      have hneg : ((-1 : K⸨X⸩)) ^ k * (-1) ^ k = 1 := by rw [← mul_pow]; simp
      rw [e1, rr]
      linear_combination
        (pp ^ (k * 4) * pp ^ (k.choose 2 * 4) * (-pp ^ 2; pp ^ 4)_k * x ^ (k * 2)) * hneg
    rw [e]
    exact (summable_U (pow_mem hx 2)).hasSum
  · rintro N hN
    have : ¬ Even N := fun ⟨k, hk⟩ ↦ hN ⟨k, by simp only; omega⟩
    simp [famZeta, this]

lemma partialT_eq (n : ℕ) : partialT (pp : K⸨X⸩) (-rr) n = (-rr) ^ n * T n := by
  rw [T, mul_sum]
  refine sum_congr rfl fun j hj ↦ ?_
  obtain ⟨d, rfl⟩ : ∃ d, n = j + d := ⟨n - j, by simp at hj; omega⟩
  rw [Nat.add_sub_cancel_left, rr_sq]
  have hsq : (-rr : K⸨X⸩) ^ j * (-rr) ^ j = (pp ^ 4) ^ j := by
    rw [← mul_pow, neg_mul_neg, ← sq, rr_sq]
  rw [pow_add, ← hsq]
  ring

lemma hasSum_calT {x b : K⸨X⸩} (hx : x ∈ intLS K) (hb : b = x * pp) :
    HasSum (fun n ↦ coeff n (calT (pp : K⸨X⸩) (-rr)) * b ^ n) (calT31 (-x)) := by
  have e : (fun n ↦ coeff n (calT (pp : K⸨X⸩) (-rr)) * b ^ n) =
      fun n ↦ (-x) ^ n * rr ^ ((n + 1).choose 2) * T n := by
    funext n
    have hp := pp_ne_zero (K := K)
    simp only [calT, coeff_mk, partialT_eq, hb, rr_pow_choose]
    rw [rr]
    field_simp
    ring
  rw [e]
  exact (summable_calT31 (neg_mem hx)).hasSum

lemma hq4 : ∀ m, ((pp : K⸨X⸩) ^ 4; pp ^ 4)_m ≠ 0 := qPoch_ne_zero

/-! ## Theorem 31 -/

/-- Theorem 32 (b) at `ζ = x·r^{1/2}`, `y = −r`:
`G(xr)·U(x²) − x·r·G(x)·U(x²r²) = 𝒯(−x)` for every `x` with `v x ≤ 1`. -/
theorem theorem31_a_general (h2 : (2 : K) ≠ 0) {x : K⸨X⸩} (hx : x ∈ intLS K) :
    G (x * rr) * U (x ^ 2) - x * rr * G x * U ((x * rr) ^ 2) = calT31 (-x) := by
  have h2' : (2 : K⸨X⸩) ≠ 0 := by
    simpa [map_ofNat] using HahnSeries.C_ne_zero (Γ := ℤ) h2
  have hp := pp_ne_zero (K := K)
  have hxr : x * rr ∈ intLS K := mul_mem hx rr_mem
  have key := theorem32_b (pp : K⸨X⸩) (-rr) hp hq4 h2'
  set a := x * pp
  have e1 := hasSum_coeff_rescale_mul_pow_iff.mpr
    (hasSum_nahmH hxr (b := pp ^ 2 * a) (by simp only [a, rr]; ring))
  have e2 := hasSum_famZeta hx (b := a) rfl
  have e3 := hasSum_coeff_mul_pow_C (-rr * pp⁻¹) a
  have e4 := hasSum_coeff_mul_pow_X a
  have e5 := hasSum_nahmH hx (b := a) rfl
  have e6 := hasSum_coeff_rescale_mul_pow_iff.mpr
    (hasSum_famZeta hxr (b := pp ^ 2 * a) (by simp only [a, rr]; ring))
  have lhs := hasSum_coeff_mul_pow_add (hasSum_coeff_mul_pow_mul e1 e2)
    (hasSum_coeff_mul_pow_mul (hasSum_coeff_mul_pow_mul (hasSum_coeff_mul_pow_mul e3 e4) e5) e6)
  rw [key] at lhs
  have := lhs.unique (hasSum_calT hx (b := a) rfl)
  rw [← this]
  simp only [a, rr]
  field_simp
  ring

/-- **Theorem 31 (a)** (v41), second equality: `G(ir)·u − i·r·G(i)·v = 𝒯(−i)`, with
`u = U(−1)`, `v = U(−r²)`, for any `i` with `i² = −1` in a field `K` of characteristic `≠ 2`.

[formalises: v41 Theorem 31 (a, second equality)] -/
theorem theorem31_a (h2 : (2 : K) ≠ 0) (i : K) (hi : i ^ 2 = -1) :
    G (HahnSeries.C i * rr) * U (-1) - HahnSeries.C i * rr * G (HahnSeries.C i) * U (-rr ^ 2) =
      calT31 (-HahnSeries.C i) := by
  have hI : (HahnSeries.C i : K⸨X⸩) ^ 2 = -1 := by
    rw [← map_pow, hi, map_neg, map_one]
  have := theorem31_a_general h2 (x := HahnSeries.C i) (C_mem i)
  rwa [hI, mul_pow, hI, neg_one_mul] at this

/-- Theorem 32 (c) at `ζ = x·r^{1/2}`: `G(x)·G(−xr) + G(xr)·G(−x) = 2` for every `x` with
`v x ≤ 1`. -/
theorem theorem31_b_general {x : K⸨X⸩} (hx : x ∈ intLS K) :
    G x * G (-(x * rr)) + G (x * rr) * G (-x) = 2 := by
  have hp := pp_ne_zero (K := K)
  have key := theorem32_c (pp : K⸨X⸩) hp hq4
  set a := x * pp
  have e1 := hasSum_nahmH hx (b := a) rfl
  have e2 := hasSum_coeff_rescale_mul_pow_iff.mpr <| hasSum_coeff_rescale_mul_pow_iff.mpr
    (hasSum_nahmH (neg_mem (mul_mem hx rr_mem)) (b := pp ^ 2 * (-1 * a))
      (by simp only [a, rr]; ring))
  have e3 := hasSum_coeff_rescale_mul_pow_iff.mpr
    (hasSum_nahmH (mul_mem hx rr_mem) (b := pp ^ 2 * a) (by simp only [a, rr]; ring))
  have e4 := hasSum_coeff_rescale_mul_pow_iff.mpr
    (hasSum_nahmH (neg_mem hx) (b := -1 * a) (by simp only [a]; ring))
  have lhs := hasSum_coeff_mul_pow_add (hasSum_coeff_mul_pow_mul e1 e2)
    (hasSum_coeff_mul_pow_mul e3 e4)
  rw [key] at lhs
  exact lhs.unique (hasSum_coeff_mul_pow_C 2 a)

/-- **Theorem 31 (b)** (v41): `G(i·r^J)·G(−i·r^{J+1}) + G(i·r^{J+1})·G(−i·r^J) = 2` for every
`J ≥ 0` (here for every `i ∈ K`; the identity does not use `i² = −1`).

[formalises: v41 Theorem 31 (b)] -/
theorem theorem31_b (i : K) (J : ℕ) :
    G (HahnSeries.C i * rr ^ J) * G (-(HahnSeries.C i) * rr ^ (J + 1)) +
      G (HahnSeries.C i * rr ^ (J + 1)) * G (-(HahnSeries.C i) * rr ^ J) = 2 := by
  have := theorem31_b_general (mul_mem (C_mem i) (pow_mem rr_mem J))
  simpa only [pow_succ, ← mul_assoc, neg_mul] using this

end MockTheta.Theorem31
