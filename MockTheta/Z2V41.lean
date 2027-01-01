module

public import MockTheta.Theorem31
import Mathlib.Tactic

/-!
# Theorem 31 (v41): the first equality of (a), and (c)

(a), first equality: `Σ_j x^j r^{j(j+1)/2} G(−x r^{j+1}) = 𝒯(x)` for every `x` with `v x ≤ 1`, by
the regrouping of v41 (the term `(j, m)` is `xⁿ r^{n(n+1)/2}(−r)^m/(r²;r²)_m`, `n = j + m`).
(c): with `ε = (+, +, −, −)`, `ε′ = (+, −, −, +)` (period 4), `(1 − i)iᵐ = ε_m − iε′_m`, so
`(1 − i)G(i) = A₁ − iB₁` and `(1 − i)G(ir) = A₃ − iA₂`; (a) at `x = ±i` and (b) at `J = 0` give
(c) without taking real and imaginary parts (the two conjugate equations are added and
subtracted).
-/

@[expose] public section

open Finset PowerSeries Filter WithZero
open scoped QTheory LaurentSeries

namespace MockTheta.Theorem31

variable {K : Type*} [Field K]

/-! ## The first equality of (a) -/

lemma zf_summable_prod {f : ℕ × ℕ → K⸨X⸩}
    (h : ∀ p : ℕ × ℕ, Valued.v (f p) ≤ exp (-((p.1 + p.2 : ℕ) : ℤ))) : Summable f := by
  apply NonarchimedeanAddGroup.summable_of_tendsto_cofinite_zero
  refine LaurentSeries.tendsto_zero_of_valuation_le fun D ↦ ?_
  have ht : Tendsto (fun p : ℕ × ℕ ↦ p.1 + p.2) cofinite atTop :=
    tendsto_atTop.2 fun b ↦ eventually_cofinite.2
      (((Set.finite_Iic b).prod (Set.finite_Iic b)).subset fun p hp ↦ by
        simp only [Set.mem_ofPred_eq, not_le] at hp
        exact ⟨Set.mem_Iic.2 (by omega), Set.mem_Iic.2 (by omega)⟩)
  filter_upwards [ht.eventually (eventually_ge_atTop D.toNat)] with p hp
  exact (h p).trans (exp_le_exp.mpr (by push_cast; omega))

lemma zf_hasSum_antidiag {f : ℕ × ℕ → K⸨X⸩} {a : K⸨X⸩} (h : HasSum f a) :
    HasSum (fun n ↦ ∑ p ∈ antidiagonal n, f p) a := by
  have := (Finset.HasAntidiagonal.sigmaAntidiagonalEquivProd (A := ℕ)).hasSum_iff.2 h
  refine this.sigma (g := fun n ↦ ∑ p ∈ antidiagonal n, f p) fun n ↦ ?_
  rw [← Finset.sum_coe_sort]
  exact hasSum_fintype (fun c : antidiagonal n ↦ f c.1)

/-- The term `(j, m)`: `x^j r^{j(j+1)/2}·(−xr^{j+1})^m r^{m(m+1)/2}/(r²;r²)_m`. -/
noncomputable def zf_tm (x : K⸨X⸩) (p : ℕ × ℕ) : K⸨X⸩ :=
  x ^ p.1 * rr ^ ((p.1 + 1).choose 2) *
    ((-(x * rr ^ (p.1 + 1))) ^ p.2 * rr ^ ((p.2 + 1).choose 2) / (rr ^ 2; rr ^ 2)_p.2)

lemma zf_choose_add (j m : ℕ) :
    (j + 1).choose 2 + m * (j + 1) + (m + 1).choose 2 = (j + m + 1).choose 2 + m := by
  have h1 := two_mul_choose_two_succ j
  have h2 := two_mul_choose_two_succ m
  have h3 := two_mul_choose_two_succ (j + m)
  nlinarith

lemma zf_tm_eq (x : K⸨X⸩) (j m : ℕ) : zf_tm x (j, m) =
    x ^ (j + m) * rr ^ ((j + m + 1).choose 2) * ((-rr) ^ m / (rr ^ 2; rr ^ 2)_m) := by
  simp only [zf_tm]
  have e : (rr : K⸨X⸩) ^ ((j + 1).choose 2) * rr ^ ((j + 1) * m) * rr ^ ((m + 1).choose 2) =
      rr ^ ((j + m + 1).choose 2) * rr ^ m := by
    rw [← pow_add, ← pow_add, ← pow_add, ← zf_choose_add]; ring_nf
  rw [neg_pow (x * rr ^ (j + 1)), mul_pow, ← pow_mul, neg_pow (rr : K⸨X⸩), pow_add x]
  linear_combination ((-1) ^ m * x ^ j * x ^ m / (rr ^ 2; rr ^ 2)_m) * e

lemma zf_v_tm {x : K⸨X⸩} (hx : x ∈ intLS K) (p : ℕ × ℕ) :
    Valued.v (zf_tm x p) ≤ exp (-((p.1 + p.2 : ℕ) : ℤ)) := by
  obtain ⟨j, m⟩ := p
  rw [zf_tm_eq]
  refine (v_le_of_eq ((j + m) ^ 2 + (j + m) + 2 * m)
    (mul_mem (pow_mem hx (j + m)) (mul_mem (pow_mem (neg_mem (intLS K).one_mem) m)
      (qPoch_inv_mem m))) ?_).trans ?_
  · rw [rr_pow_choose, rr_sq, neg_pow (rr : K⸨X⸩), rr, ← pow_mul, div_eq_mul_inv]; ring
  · rw [exp_le_exp]; push_cast; nlinarith

/-- **Theorem 31 (a)**, first equality, for every `x` with `v x ≤ 1`:
`Σ_j x^j r^{j(j+1)/2} G(−x r^{j+1}) = 𝒯(x)`. -/
theorem zf_thm31_a1 {x : K⸨X⸩} (hx : x ∈ intLS K) :
    HasSum (fun j : ℕ ↦ x ^ j * rr ^ ((j + 1).choose 2) * G (-(x * rr ^ (j + 1))))
      (calT31 x) := by
  have hs : Summable (zf_tm x) := zf_summable_prod (zf_v_tm hx)
  have hrow : ∀ j : ℕ, HasSum (fun m ↦ zf_tm x (j, m))
      (x ^ j * rr ^ ((j + 1).choose 2) * G (-(x * rr ^ (j + 1)))) := fun j ↦ by
    have := (summable_G (neg_mem (mul_mem hx (pow_mem rr_mem (j + 1))))).hasSum.mul_left
      (x ^ j * rr ^ ((j + 1).choose 2))
    rw [G]; simpa only [zf_tm] using this
  have h1 := hs.hasSum.prod_fiberwise hrow
  have hd : ∀ n : ℕ, ∑ p ∈ antidiagonal n, zf_tm x p = x ^ n * rr ^ ((n + 1).choose 2) * T n := by
    intro n
    rw [Nat.sum_antidiagonal_eq_sum_range_succ (fun a b ↦ zf_tm x (a, b)), ← sum_range_reflect,
      T, mul_sum]
    refine sum_congr rfl fun k hk ↦ ?_
    have := mem_range.1 hk
    rw [zf_tm_eq, show n + 1 - 1 - k + (n - (n + 1 - 1 - k)) = n by omega,
      show n - (n + 1 - 1 - k) = k by omega]
  have e : ∑' p, zf_tm x p = calT31 x :=
    (zf_hasSum_antidiag hs.hasSum).unique (by
      rw [funext hd]; exact (summable_calT31 hx).hasSum)
  rw [← e]
  exact h1

/-! ## (c) -/

/-- `ε = (+, +, −, −)`, period 4. -/
noncomputable def zf_eps (m : ℕ) : K⸨X⸩ := if m % 4 < 2 then 1 else -1

/-- `ε′ = (+, −, −, +)`, period 4. -/
noncomputable def zf_eps' (m : ℕ) : K⸨X⸩ := if m % 4 = 0 ∨ m % 4 = 3 then 1 else -1

lemma zf_eps_mem (m : ℕ) : (zf_eps m : K⸨X⸩) ∈ intLS K := by
  unfold zf_eps; split_ifs
  · exact (intLS K).one_mem
  · exact neg_mem (intLS K).one_mem

lemma zf_eps'_mem (m : ℕ) : (zf_eps' m : K⸨X⸩) ∈ intLS K := by
  unfold zf_eps'; split_ifs
  · exact (intLS K).one_mem
  · exact neg_mem (intLS K).one_mem

lemma zf_pow_mod4 {I : K⸨X⸩} (hI : I ^ 2 = -1) (m : ℕ) : I ^ m = I ^ (m % 4) := by
  have h4 : I ^ 4 = 1 := by rw [show 4 = 2 * 2 by rfl, pow_mul, hI]; norm_num
  conv_lhs => rw [← Nat.div_add_mod m 4, pow_add, pow_mul, h4, one_pow, one_mul]

lemma zf_phase {I : K⸨X⸩} (hI : I ^ 2 = -1) (m : ℕ) :
    (1 - I) * I ^ m = zf_eps m - I * zf_eps' m ∧
    (1 + I) * (-I) ^ m = zf_eps m + I * zf_eps' m ∧
    (1 - I) * (-I) ^ m = zf_eps' m - I * zf_eps m ∧
    (1 + I) * I ^ m = zf_eps' m + I * zf_eps m := by
  have hI' : (-I) ^ 2 = -1 := by rw [neg_sq, hI]
  rw [zf_pow_mod4 hI m, zf_pow_mod4 hI' m]
  unfold zf_eps zf_eps'
  have h := Nat.mod_lt m (show 4 > 0 by norm_num)
  have h3 : I ^ 3 = -I := by rw [pow_succ, hI]; ring
  have h3' : (-I) ^ 3 = I := by rw [pow_succ, hI']; ring
  interval_cases hm : m % 4 <;> simp only [pow_zero, pow_one, hI, hI', h3, h3'] <;> norm_num <;>
    refine ⟨?_, ?_, ?_, ?_⟩ <;>
    first
    | ring1
    | linear_combination hI
    | linear_combination -hI

/-- `Σ_m w_m c^m r^{m(m+1)/2}/(r²;r²)_m`. -/
noncomputable def zf_Gw (w : ℕ → K⸨X⸩) (c : K⸨X⸩) : K⸨X⸩ :=
  ∑' m : ℕ, w m * c ^ m * rr ^ ((m + 1).choose 2) / (rr ^ 2; rr ^ 2)_m

lemma zf_summable_Gw {w : ℕ → K⸨X⸩} (hw : ∀ m, w m ∈ intLS K) {c : K⸨X⸩} (hc : c ∈ intLS K) :
    Summable fun m : ℕ ↦ w m * c ^ m * rr ^ ((m + 1).choose 2) / (rr ^ 2; rr ^ 2)_m := by
  refine LaurentSeries.summable_of_valuation_le 0 fun m ↦ ?_
  refine (v_le_of_eq (m ^ 2 + m) (mul_mem (mul_mem (hw m) (pow_mem hc m)) (qPoch_inv_mem m))
    ?_).trans ?_
  · rw [rr_pow_choose, rr_sq]; ring
  · rw [exp_le_exp]; push_cast; nlinarith

/-- `Σ_n w_n r^{n(n+1)/2} T_n`. -/
noncomputable def zf_Tw (w : ℕ → K⸨X⸩) : K⸨X⸩ :=
  ∑' n : ℕ, w n * rr ^ ((n + 1).choose 2) * T n

lemma zf_summable_Tw {w : ℕ → K⸨X⸩} (hw : ∀ m, w m ∈ intLS K) :
    Summable fun n : ℕ ↦ w n * rr ^ ((n + 1).choose 2) * T n := by
  refine LaurentSeries.summable_of_valuation_le 0 fun n ↦ ?_
  refine (v_le_of_eq (n ^ 2 + n) (mul_mem (hw n) (T_mem n)) ?_).trans ?_
  · rw [rr_pow_choose]; ring
  · rw [exp_le_exp]; push_cast; nlinarith

/-- `a·G(x·c) = Σ (a·x^m)·c^m r^{…}/(…)_m` split as `Σ w c^m… + b·Σ w′ c^m…`. -/
lemma zf_G_split {x a b : K⸨X⸩} {w w' : ℕ → K⸨X⸩} (hx : x ∈ intLS K) (hw : ∀ m, w m ∈ intLS K)
    (hw' : ∀ m, w' m ∈ intLS K) (h : ∀ m, a * x ^ m = w m + b * w' m) {c : K⸨X⸩}
    (hc : c ∈ intLS K) : a * G (x * c) = zf_Gw w c + b * zf_Gw w' c := by
  have h1 := (summable_G (mul_mem hx hc)).hasSum.mul_left a
  have h2 := (zf_summable_Gw hw hc).hasSum.add ((zf_summable_Gw hw' hc).hasSum.mul_left b)
  rw [G, zf_Gw, zf_Gw]
  refine h1.unique ?_
  convert h2 using 1
  funext m
  rw [mul_pow]
  linear_combination (c ^ m * rr ^ ((m + 1).choose 2) / (rr ^ 2; rr ^ 2)_m) * h m

lemma zf_T_split {x a b : K⸨X⸩} {w w' : ℕ → K⸨X⸩} (hx : x ∈ intLS K) (hw : ∀ m, w m ∈ intLS K)
    (hw' : ∀ m, w' m ∈ intLS K) (h : ∀ m, a * x ^ m = w m + b * w' m) :
    a * calT31 x = zf_Tw w + b * zf_Tw w' := by
  have h1 := (summable_calT31 hx).hasSum.mul_left a
  have h2 := (zf_summable_Tw hw).hasSum.add ((zf_summable_Tw hw').hasSum.mul_left b)
  rw [calT31, zf_Tw, zf_Tw]
  refine h1.unique ?_
  convert h2 using 1
  funext m
  linear_combination (rr ^ ((m + 1).choose 2) * T m) * h m

/-- **Theorem 31 (c)** (v41): with `A₁ = Σ ε_m r^{m(m+1)/2}/(r²;r²)_m`,
`A₃ = Σ ε_m r^{m(m+3)/2}/(r²;r²)_m`, `B₁`, `A₂` the same with `ε′`, `u = U(−1)`, `v = U(−r²)`,
`μ₊ = A₃u − rB₁v`, `μ₋ = A₂u + rA₁v`: `μ₊ = Σ ε′_n r^{n(n+1)/2}T_n`, `μ₋ = Σ ε_n r^{n(n+1)/2}T_n`,
`A₁A₃ + A₂B₁ = 2`, `2u = μ₊A₁ + μ₋B₁`, `2rv = μ₋A₃ − μ₊A₂`. -/
theorem zf_thm31_c (h2 : (2 : K) ≠ 0) (i : K) (hi : i ^ 2 = -1) :
    let A₁ : K⸨X⸩ := zf_Gw zf_eps 1; let A₃ : K⸨X⸩ := zf_Gw zf_eps rr
    let B₁ : K⸨X⸩ := zf_Gw zf_eps' 1; let A₂ : K⸨X⸩ := zf_Gw zf_eps' rr
    let u : K⸨X⸩ := U (-1); let v : K⸨X⸩ := U (-rr ^ 2)
    A₃ * u - rr * B₁ * v = zf_Tw zf_eps' ∧ A₂ * u + rr * A₁ * v = zf_Tw zf_eps ∧
    A₁ * A₃ + A₂ * B₁ = 2 ∧ 2 * u = (A₃ * u - rr * B₁ * v) * A₁ + (A₂ * u + rr * A₁ * v) * B₁ ∧
    2 * rr * v = (A₂ * u + rr * A₁ * v) * A₃ - (A₃ * u - rr * B₁ * v) * A₂ := by
  intro A₁ A₃ B₁ A₂ u v
  set I : K⸨X⸩ := HahnSeries.C i with hIdef
  have hI : I ^ 2 = -1 := by rw [hIdef, ← map_pow, hi, map_neg, map_one]
  have h2' : (2 : K⸨X⸩) ≠ 0 := by
    simpa [map_ofNat] using HahnSeries.C_ne_zero (Γ := ℤ) h2
  have hI0 : I ≠ 0 := fun h ↦ by rw [h] at hI; norm_num at hI
  have hIm : I ∈ intLS K := C_mem i
  have hmI : -I ∈ intLS K := neg_mem hIm
  have e1 : ∀ m, (1 - I) * I ^ m = zf_eps m + (-I) * zf_eps' m := fun m ↦ by
    rw [(zf_phase hI m).1]; ring
  have e2 : ∀ m, (1 + I) * (-I) ^ m = zf_eps m + I * zf_eps' m := fun m ↦ (zf_phase hI m).2.1
  have e3 : ∀ m, (1 - I) * (-I) ^ m = zf_eps' m + (-I) * zf_eps m := fun m ↦ by
    rw [(zf_phase hI m).2.2.1]; ring
  have e4 : ∀ m, (1 + I) * I ^ m = zf_eps' m + I * zf_eps m := fun m ↦ (zf_phase hI m).2.2.2
  have gA1 := zf_G_split hIm zf_eps_mem zf_eps'_mem e1 (intLS K).one_mem
  have gA3 := zf_G_split hIm zf_eps_mem zf_eps'_mem e1 rr_mem
  have gB1 := zf_G_split hmI zf_eps_mem zf_eps'_mem e2 (intLS K).one_mem
  have gB3 := zf_G_split hmI zf_eps_mem zf_eps'_mem e2 rr_mem
  have tA := zf_T_split hmI zf_eps'_mem zf_eps_mem e3
  have tB := zf_T_split hIm zf_eps'_mem zf_eps_mem e4
  rw [mul_one] at gA1 gB1
  -- (a) at `x = i` and `x = −i`, (b) at `J = 0`
  have a1 := theorem31_a_general h2 hIm
  have a2 := theorem31_a_general h2 hmI
  have b0 := theorem31_b_general hIm
  rw [neg_neg] at a2
  have hsq : I ^ 2 = -1 := hI
  rw [hsq, mul_pow, hsq] at a1
  rw [neg_sq, hsq, mul_pow, neg_sq, hsq] at a2
  have hmr : -(I * rr) = -I * rr := by ring
  rw [hmr] at b0
  have hv : U (-1 * rr ^ 2 : K⸨X⸩) = U (-rr ^ 2) := by rw [neg_one_mul]
  rw [hv] at a1 a2
  simp only [A₁, A₃, B₁, A₂, u, v]
  have k1 : (1 - I) * G (I * rr) * U (-1) - I * rr * ((1 - I) * G I) * U (-rr ^ 2) =
      (1 - I) * calT31 (-I) := by rw [← a1]; ring
  have k2 : (1 + I) * G (-I * rr) * U (-1) + I * rr * ((1 + I) * G (-I)) * U (-rr ^ 2) =
      (1 + I) * calT31 I := by rw [← a2]; ring
  have k3 : ((1 - I) * G I) * ((1 + I) * G (-I * rr)) + ((1 - I) * G (I * rr)) *
      ((1 + I) * G (-I)) = (1 - I) * (1 + I) * 2 := by rw [← b0]; ring
  rw [gA3, gA1, tA] at k1
  rw [gB3, gB1, tB] at k2
  rw [gA1, gB3, gA3, gB1] at k3
  set a1' := zf_Gw (zf_eps (K := K)) 1
  set a3' := zf_Gw (zf_eps (K := K)) rr
  set b1' := zf_Gw (zf_eps' (K := K)) 1
  set a2' := zf_Gw (zf_eps' (K := K)) rr
  set u' := U (-1 : K⸨X⸩)
  set v' := U (-rr ^ 2 : K⸨X⸩)
  set t1 := zf_Tw (zf_eps' (K := K))
  set t2 := zf_Tw (zf_eps (K := K))
  have E1 : (a3' * u' - rr * b1' * v') - I * (a2' * u' + rr * a1' * v') = t1 - I * t2 := by
    linear_combination k1 - rr * b1' * v' * hI
  have E2 : (a3' * u' - rr * b1' * v') + I * (a2' * u' + rr * a1' * v') = t1 + I * t2 := by
    linear_combination k2 - rr * b1' * v' * hI
  have hp : a3' * u' - rr * b1' * v' = t1 :=
    mul_left_cancel₀ h2' (by linear_combination E1 + E2)
  have hm : a2' * u' + rr * a1' * v' = t2 :=
    mul_left_cancel₀ (mul_ne_zero h2' hI0) (by linear_combination E2 - E1)
  have hd : a1' * a3' + a2' * b1' = 2 :=
    mul_left_cancel₀ h2' (by linear_combination k3 + (2 * a2' * b1' - 2) * hI)
  refine ⟨hp, hm, hd, ?_, ?_⟩
  · linear_combination (-u') * hd
  · linear_combination (-(rr * v')) * hd

/-- **Theorem 31 (c)** (v41), as `zf_thm31_c`.

Scope: formal Laurent series `K⸨X⸩` in `p = r^{1/2}` (`K` a field of characteristic `≠ 2`
containing `i` with `i² = −1`), in place of `|r| < 1`; `A₁, A₃, B₁, A₂` as `zf_Gw` with the
sign patterns `zf_eps`, `zf_eps'`, `u = U(−1)`, `v = U(−r²)`.

[formalises: v41 Theorem 31 (c)] -/
theorem theorem31_c (h2 : (2 : K) ≠ 0) (i : K) (hi : i ^ 2 = -1) :
    let A₁ : K⸨X⸩ := zf_Gw zf_eps 1; let A₃ : K⸨X⸩ := zf_Gw zf_eps rr
    let B₁ : K⸨X⸩ := zf_Gw zf_eps' 1; let A₂ : K⸨X⸩ := zf_Gw zf_eps' rr
    let u : K⸨X⸩ := U (-1); let v : K⸨X⸩ := U (-rr ^ 2)
    A₃ * u - rr * B₁ * v = zf_Tw zf_eps' ∧ A₂ * u + rr * A₁ * v = zf_Tw zf_eps ∧
    A₁ * A₃ + A₂ * B₁ = 2 ∧ 2 * u = (A₃ * u - rr * B₁ * v) * A₁ + (A₂ * u + rr * A₁ * v) * B₁ ∧
    2 * rr * v = (A₂ * u + rr * A₁ * v) * A₃ - (A₃ * u - rr * B₁ * v) * A₂ :=
  zf_thm31_c h2 i hi

/-- **Theorem 31 (a)** (v41), both equalities:
`G(ir)·u − i·r·G(i)·v = Σ_{j≥0} (−i)^j r^{j(j+1)/2} G(i·r^{j+1}) = 𝒯(−i)`.

Scope: formal Laurent series `K⸨X⸩` in `p = r^{1/2}` (`K` a field of characteristic `≠ 2`,
`i ∈ K` with `i² = −1`), in place of `|r| < 1`; the middle sum as a `HasSum` in the
`X`-adic topology.

[formalises: v41 Theorem 31 (a)] -/
theorem theorem31_a_whole (h2 : (2 : K) ≠ 0) (i : K) (hi : i ^ 2 = -1) :
    HasSum (fun j : ℕ ↦ (-HahnSeries.C i) ^ j * rr ^ ((j + 1).choose 2) *
        G (HahnSeries.C i * rr ^ (j + 1)))
      (G (HahnSeries.C i * rr) * U (-1) - HahnSeries.C i * rr * G (HahnSeries.C i) * U (-rr ^ 2))
      ∧ G (HahnSeries.C i * rr) * U (-1) -
        HahnSeries.C i * rr * G (HahnSeries.C i) * U (-rr ^ 2) = calT31 (-HahnSeries.C i) := by
  refine ⟨?_, theorem31_a h2 i hi⟩
  rw [theorem31_a h2 i hi]
  have := zf_thm31_a1 (neg_mem (C_mem (K := K) i))
  simpa only [neg_mul, neg_neg] using this

/-- **Theorem 31** (v41): (a), (b) and (c).

Scope: as in `theorem31_a_whole`, `theorem31_b`, `theorem31_c`: formal Laurent series `K⸨X⸩`
in `p = r^{1/2}` over a field `K` of characteristic `≠ 2` with `i² = −1`, in place of `|r| < 1`.

[formalises: v41 Theorem 31] -/
theorem theorem31 (h2 : (2 : K) ≠ 0) (i : K) (hi : i ^ 2 = -1) :
    (HasSum (fun j : ℕ ↦ (-HahnSeries.C i) ^ j * rr ^ ((j + 1).choose 2) *
        G (HahnSeries.C i * rr ^ (j + 1)))
      (G (HahnSeries.C i * rr) * U (-1) - HahnSeries.C i * rr * G (HahnSeries.C i) * U (-rr ^ 2))
      ∧ G (HahnSeries.C i * rr) * U (-1) -
        HahnSeries.C i * rr * G (HahnSeries.C i) * U (-rr ^ 2) = calT31 (-HahnSeries.C i)) ∧
    (∀ J : ℕ, G (HahnSeries.C i * rr ^ J) * G (-(HahnSeries.C i) * rr ^ (J + 1)) +
      G (HahnSeries.C i * rr ^ (J + 1)) * G (-(HahnSeries.C i) * rr ^ J) = 2) ∧
    (let A₁ : K⸨X⸩ := zf_Gw zf_eps 1; let A₃ : K⸨X⸩ := zf_Gw zf_eps rr
    let B₁ : K⸨X⸩ := zf_Gw zf_eps' 1; let A₂ : K⸨X⸩ := zf_Gw zf_eps' rr
    let u : K⸨X⸩ := U (-1); let v : K⸨X⸩ := U (-rr ^ 2)
    A₃ * u - rr * B₁ * v = zf_Tw zf_eps' ∧ A₂ * u + rr * A₁ * v = zf_Tw zf_eps ∧
    A₁ * A₃ + A₂ * B₁ = 2 ∧ 2 * u = (A₃ * u - rr * B₁ * v) * A₁ + (A₂ * u + rr * A₁ * v) * B₁ ∧
    2 * rr * v = (A₂ * u + rr * A₁ * v) * A₃ - (A₃ * u - rr * B₁ * v) * A₂) :=
  ⟨theorem31_a_whole h2 i hi, theorem31_b i, theorem31_c h2 i hi⟩

end MockTheta.Theorem31
