module

public import MockTheta.G3RatFunc
import Mathlib.Tactic

/-!
# The g₃ paper: Jang–Löbrich Conjecture 2.8, corrected and proved (v238 Corollary 102)

For a primitive `3k`-th root of unity `q`,

`M_k(x; q) = Σ_{j=1}^k (−1)^j x^{3j−2} q^{−(3j+1)j/2}
  (q^j (1 + x^{3k} q^k) + x (1 + x^{3k} q^{2k}))`

satisfies `N_{3k}(x; q) = (1 + x^{3k}) M_k(x; q)` (`g3_N_three`), whence (a)
`G_{3k} = (1 − x^{3k} + x^{6k})^{−1} M_k`; (b) at the zeros `x^{3k} = 1` of `(x, q/x; q)_∞` this is
`−x^{−1} + x^{−2} S_{3k}(x, q)` (and `½ N_m(x) = −x^{−1} + x^{−2} S_m(x)` at `x^m = 1` for every
`m`); (c) with `q` for `q^j` (the printed form in arXiv:1504.05365v3) the identity fails at
`k = 2`, `q = x = ζ₆`.
-/

@[expose] public section

open Finset
open scoped QTheory

namespace MockTheta.G3

variable {K : Type*} [Field K]

/-- `M_k(x; q) = Σ_{j=1}^k (−1)^j x^{3j−2} q^{−(3j+1)j/2}
(q^j (1 + x^{3k} q^k) + x (1 + x^{3k} q^{2k}))`, summed over `j = i + 1`. -/
def g3_M (k : ℕ) (q x : K) : K :=
  ∑ i ∈ range k, (-1) ^ (i + 1) * x ^ (3 * (i + 1) - 2) *
    q⁻¹ ^ ((3 * (i + 1) + 1) * (i + 1) / 2) *
    (q ^ (i + 1) * (1 + x ^ (3 * k) * q ^ k) + x * (1 + x ^ (3 * k) * q ^ (2 * k)))

/-- The left-hand side of Jang–Löbrich Conjecture 2.8 as printed in arXiv:1504.05365v3 (with `q`
in place of `q^j`). -/
def g3_JLprinted (k : ℕ) (q x : K) : K :=
  (1 - x ^ (3 * k) + x ^ (6 * k))⁻¹ * ∑ i ∈ range k, (-1) ^ (i + 1) * x ^ (3 * (i + 1) - 2) *
    q⁻¹ ^ ((3 * (i + 1) + 1) * (i + 1) / 2) *
    (q * (1 + x ^ (3 * k) * q ^ k) + x * (1 + x ^ (3 * k) * q ^ (2 * k)))

lemma g3_c_add (q : K) (j l : ℕ) : g3_c q (j + l) = g3_c q j * g3_c q l * q⁻¹ ^ (3 * j * l) := by
  induction l with
  | zero => simp [g3_c]
  | succ l ih =>
    rw [← add_assoc, g3_c, ih, g3_c]
    ring

variable {k : ℕ} {q : K}

lemma g3_M_eq (k : ℕ) (q x : K) : g3_M k q x = ∑ i ∈ range k, g3_c q (i + 1) * x ^ (3 * i + 1) *
    (q ^ (i + 1) * (1 + x ^ (3 * k) * q ^ k) + x * (1 + x ^ (3 * k) * q ^ (2 * k))) := by
  unfold g3_M
  refine sum_congr rfl fun i _ ↦ ?_
  rw [g3_c_eq, show 3 * (i + 1) - 2 = 3 * i + 1 by omega]
  ring

/-- `N_{3k}(x; q) = (1 + x^{3k}) M_k(x; q)` for a primitive `3k`-th root of unity `q`. -/
lemma g3_N_three (hk : 0 < k) (hq : IsPrimitiveRoot q (3 * k)) (x : K) :
    g3_N (3 * k) q x = (1 + x ^ (3 * k)) * g3_M k q x := by
  have hq0 : q ≠ 0 := hq.ne_zero (by omega)
  have h3k : q⁻¹ ^ (3 * k) = 1 := by rw [inv_pow, hq.pow_eq_one, inv_one]
  -- `ω = q^k` is a primitive cube root of unity
  have hω : IsPrimitiveRoot (q ^ k) 3 := by
    have := hq.pow_of_dvd hk.ne' (dvd_mul_left k 3)
    rwa [Nat.mul_div_cancel _ hk] at this
  have h0 : 1 + q ^ k + (q ^ k) ^ 2 = 0 := by
    have := hω.geom_sum_eq_zero (by norm_num)
    simpa [sum_range_succ, add_assoc] using this
  have h3 : (q ^ k) ^ 3 = 1 := hω.pow_eq_one
  -- `c_k = −q^k`
  have hck : g3_c q k = -q ^ k := by
    have hs := g3_sign q⁻¹ (n := k) (r := k + 1)
      (by rw [← add_assoc, ← two_mul]; exact odd_two_mul_add_one k)
      (fun _ ↦ h3k) (fun l hl ↦ by
        subst hl
        rw [inv_pow, g3_half (l := 3 * l) (by omega)
            (by rwa [show 2 * (3 * l) = 3 * (2 * l) by ring]),
          inv_neg, inv_one])
    have e2 : q⁻¹ ^ (3 * k * (k + 1) / 2) = q⁻¹ ^ ((3 * k + 1) * k / 2) * q⁻¹ ^ k := by
      rw [← pow_add]; congr 1
      rw [show 3 * k * (k + 1) = (3 * k + 1) * k + 2 * k by ring]
      generalize (3 * k + 1) * k = t; omega
    rw [g3_c_eq]
    rw [e2] at hs
    have hqk : q⁻¹ ^ k * q ^ k = 1 := by rw [← mul_pow, inv_mul_cancel₀ hq0, one_pow]
    linear_combination (q ^ k) * hs - ((-1) ^ k * q⁻¹ ^ ((3 * k + 1) * k / 2)) * hqk
  have hc1 : ∀ i, g3_c q (k + i + 1) = -q ^ k * g3_c q (i + 1) := fun i ↦ by
    rw [show k + i + 1 = (i + 1) + k by ring, g3_c_add q (i + 1) k, hck,
      show 3 * (i + 1) * k = 3 * k * (i + 1) by ring, pow_mul, h3k, one_pow]; ring
  have hc2 : ∀ i, g3_c q (k + k + i + 1) = (q ^ k) ^ 2 * g3_c q (i + 1) := fun i ↦ by
    rw [show k + k + i + 1 = (i + 1) + (k + k) by ring, g3_c_add q (i + 1) (k + k),
      g3_c_add q k k, hck, show 3 * (i + 1) * (k + k) = 3 * k * (2 * (i + 1)) by ring,
      pow_mul q⁻¹ (3 * k) (2 * (i + 1)), pow_mul q⁻¹ (3 * k) k, h3k, one_pow, one_pow]; ring
  rw [g3_N_eq, g3_M_eq, mul_sum, show 3 * k = k + k + k by ring, sum_range_add, sum_range_add,
    ← sum_add_distrib, ← sum_add_distrib]
  rw [show k + k + k = 3 * k by ring]
  refine sum_congr rfl fun i _ ↦ ?_
  rw [hc1, hc2]
  have ex1 : x ^ (3 * (k + i) + 1) = x ^ (3 * i + 1) * x ^ (3 * k) := by
    rw [show 3 * (k + i) + 1 = (3 * i + 1) + 3 * k by ring, pow_add]
  have ex2 : x ^ (3 * (k + k + i) + 1) = x ^ (3 * i + 1) * (x ^ (3 * k)) ^ 2 := by
    rw [show 3 * (k + k + i) + 1 = (3 * i + 1) + 3 * k * 2 by ring, pow_add, pow_mul]
  have eq1 : q ^ (k + i + 1) = q ^ k * q ^ (i + 1) := by
    rw [show k + i + 1 = k + (i + 1) by ring, pow_add]
  have eq2 : q ^ (k + k + i + 1) = (q ^ k) ^ 2 * q ^ (i + 1) := by
    rw [show k + k + i + 1 = k * 2 + (i + 1) by ring, pow_add, pow_mul]
  have eq3 : q ^ (2 * k) = (q ^ k) ^ 2 := by rw [mul_comm, pow_mul]
  rw [ex1, ex2, eq1, eq2, eq3]
  set c := g3_c q (i + 1)
  set z := x ^ (3 * i + 1)
  set P := q ^ (i + 1)
  set y := x ^ (3 * k)
  set ω := q ^ k
  linear_combination (-(c * z) * (P * y + x * y)) * h0 + (c * z * P * y ^ 2 * ω) * h3

/-- **v238 Corollary 102 (a)**: for a primitive `3k`-th root of unity `q`,
`G_{3k}(x; q) = (1 − x^{3k} + x^{6k})^{−1} M_k(x; q)` at every `x` with `1 + x^{9k} ≠ 0`, and
identically in `K(X)`.

Scope: `q, x` in a field `K`, `k ≥ 1`; the pointwise form needs the denominator `1 + x^{9k}` of
`G_{3k}` to be nonzero (at its zeros Lean's `0⁻¹ = 0` gives a junk value of `G_{3k}`); the second
conjunct is the identity in `K(X)`. Nothing omitted.

[formalises: v238 Corollary 102 (a)] -/
theorem corollary102_a (hk : 0 < k) (hq : IsPrimitiveRoot q (3 * k)) :
    (∀ x : K, 1 + x ^ (3 * (3 * k)) ≠ 0 →
      g3_G (3 * k) q x = (1 - x ^ (3 * k) + x ^ (6 * k))⁻¹ * g3_M k q x) ∧
    g3_G (3 * k) (algebraMap K (RatFunc K) q) RatFunc.X =
      (1 - RatFunc.X ^ (3 * k) + RatFunc.X ^ (6 * k))⁻¹ *
        g3_M k (algebraMap K (RatFunc K) q) RatFunc.X := by
  have key : ∀ {L : Type _} [Field L] {q : L}, IsPrimitiveRoot q (3 * k) → ∀ x : L,
      1 + x ^ (3 * (3 * k)) ≠ 0 →
      g3_G (3 * k) q x = (1 - x ^ (3 * k) + x ^ (6 * k))⁻¹ * g3_M k q x := by
    intro L _ q hq x hx
    have e : (1 : L) + x ^ (3 * (3 * k)) = (1 + x ^ (3 * k)) * (1 - x ^ (3 * k) + x ^ (6 * k)) := by
      ring
    have h1 : 1 + x ^ (3 * k) ≠ 0 := fun h ↦ hx (by rw [e, h, zero_mul])
    have h2 : 1 - x ^ (3 * k) + x ^ (6 * k) ≠ 0 := fun h ↦ hx (by rw [e, h, mul_zero])
    rw [g3_G, g3_N_three hk hq, e]
    field_simp
  refine ⟨key hq, key (hq.map_of_injective (algebraMap K (RatFunc K)).injective) _ ?_⟩
  exact g3_one_add_X_ne (by omega)

/-- The zeros of `(x, q/x; q)_∞`: some finite product `(x; q)_n (q/x; q)_n` vanishes iff
`x^m = 1`. -/
lemma g3_poch_zero_iff {m : ℕ} (hm : 0 < m) {q : K} (hq : IsPrimitiveRoot q m) {x : K}
    (hx : x ≠ 0) : (∃ n, (x; q)_n * (q / x; q)_n = 0) ↔ x ^ m = 1 := by
  constructor
  · rintro ⟨n, h⟩
    rcases mul_eq_zero.1 h with h | h <;>
      obtain ⟨i, -, hi⟩ := prod_eq_zero_iff.1 h
    · have : x * q ^ i = 1 := by linear_combination -hi
      have := congrArg (· ^ m) this
      simp only [mul_pow, one_pow] at this
      rwa [← pow_mul, mul_comm i m, pow_mul, hq.pow_eq_one, one_pow, mul_one] at this
    · have : x = q ^ (i + 1) := by
        field_simp at hi; rw [pow_succ']; linear_combination hi
      rw [this, ← pow_mul, mul_comm, pow_mul, hq.pow_eq_one, one_pow]
  · intro h
    refine ⟨m, ?_⟩
    rw [g3_Δ_eq hm hq, g3_Δ, h, sub_self, zero_mul]

/-- **v238 Corollary 102 (b)**: (3.3) for every `m ≥ 1`, primitive `m`-th root `q` and `x` with
`x^m = 1` — equivalently `(x, q/x; q)_∞ = 0`, i.e. some `(x; q)_n (q/x; q)_n = 0` —
`½ N_m(x; q) = −x^{−1} + x^{−2} S_m(x, q)`; and (3.2) for `m = 3k`, `x^{3k} = 1`:
`(1 − x^{3k} + x^{6k})^{−1} M_k(x; q) = −x^{−1} + x^{−2} S_{3k}(x, q)`, where
`1 − x^{3k} + x^{6k} = 1`.

Scope: `q, x` in a field `K` with `2 ≠ 0`; `(x, q/x; q)_∞ = 0` is read as the vanishing of a
factor, i.e. of some finite product (`g3_poch_zero_iff`). Nothing omitted.

[formalises: v238 Corollary 102 (b)] -/
theorem corollary102_b (h2 : (2 : K) ≠ 0) :
    (∀ {m : ℕ} {q : K}, 0 < m → IsPrimitiveRoot q m → ∀ {x : K}, x ≠ 0 →
      ((∃ n, (x; q)_n * (q / x; q)_n = 0) ↔ x ^ m = 1)) ∧
    (∀ {m : ℕ} {q : K}, 0 < m → IsPrimitiveRoot q m → ∀ {x : K}, x ^ m = 1 →
      2⁻¹ * g3_N m q x = -x⁻¹ + x⁻¹ ^ 2 * g3_S m q x) ∧
    (∀ {k : ℕ} {q : K}, 0 < k → IsPrimitiveRoot q (3 * k) → ∀ {x : K}, x ^ (3 * k) = 1 →
      1 - x ^ (3 * k) + x ^ (6 * k) = 1 ∧
      (1 - x ^ (3 * k) + x ^ (6 * k))⁻¹ * g3_M k q x = -x⁻¹ + x⁻¹ ^ 2 * g3_S (3 * k) q x) := by
  have h33 : ∀ {m : ℕ} {q : K}, 0 < m → IsPrimitiveRoot q m → ∀ {x : K}, x ^ m = 1 →
      2⁻¹ * g3_N m q x = -x⁻¹ + x⁻¹ ^ 2 * g3_S m q x := by
    intro m q hm hq x hx
    have hx0 : x ≠ 0 := by rintro rfl; rw [zero_pow hm.ne'] at hx; exact zero_ne_one hx
    have e3 : (1 : K) + x ^ (3 * m) = 2 := by rw [mul_comm, pow_mul, hx]; norm_num
    have h := g3_G_eq_Ftail hm hq hx0 (by rw [e3]; exact h2)
    have hΔ : g3_Δ m x = 0 := by rw [g3_Δ, hx, sub_self, zero_mul]
    rw [g3_G, e3, g3_Ftail, hΔ] at h
    simpa using h
  refine ⟨fun hm hq _ hx ↦ g3_poch_zero_iff hm hq hx, h33, fun {k q} hk hq {x} hx ↦ ?_⟩
  have e1 : 1 - x ^ (3 * k) + x ^ (6 * k) = 1 := by
    rw [show 6 * k = 3 * k * 2 by ring, pow_mul x (3 * k) 2, hx]; norm_num
  refine ⟨e1, ?_⟩
  rw [e1, inv_one, one_mul, ← h33 (by omega) hq hx, g3_N_three hk hq, hx]
  field_simp
  norm_num

/-- **v238 Corollary 102 (c)**: the printed form of Jang–Löbrich Conjecture 2.8 (`q` in place of
`q^j`) agrees with the corrected one for `k = 1` and fails for `k = 2`: at `q = x = ζ₆` the
right-hand side `−x^{−1} + x^{−2} S_6(x, q)` is `−1`, the printed left-hand side `−1 − ζ₆ ≠ −1`.

Scope: `ζ₆` a primitive sixth root of unity in any field `K`. Nothing omitted.

[formalises: v238 Corollary 102 (c)] -/
theorem corollary102_c :
    (∀ q x : K, g3_JLprinted 1 q x = (1 - x ^ (3 * 1) + x ^ (6 * 1))⁻¹ * g3_M 1 q x) ∧
    ∀ {ζ : K}, IsPrimitiveRoot ζ 6 →
      -ζ⁻¹ + ζ⁻¹ ^ 2 * g3_S 6 ζ ζ = -1 ∧ g3_JLprinted 2 ζ ζ = -1 - ζ ∧ -1 - ζ ≠ -1 := by
  refine ⟨fun q x ↦ by simp [g3_JLprinted, g3_M], fun {ζ} hζ ↦ ?_⟩
  have hζ0 : ζ ≠ 0 := hζ.ne_zero (by norm_num)
  have h3 : ζ ^ 3 = -1 := g3_half (l := 3) (by norm_num) hζ
  have h6 : ζ ^ 6 = 1 := hζ.pow_eq_one
  have hΦ : ζ ^ 2 - ζ + 1 = 0 := by
    have h1 : ζ + 1 ≠ 0 := fun h ↦ hζ.pow_ne_one_of_pos_of_lt (l := 2) two_ne_zero (by norm_num)
      (by rw [eq_neg_of_add_eq_zero_left h]; norm_num)
    have : (ζ + 1) * (ζ ^ 2 - ζ + 1) = 0 := by linear_combination h3
    exact (mul_eq_zero.1 this).resolve_left h1
  refine ⟨?_, ?_, fun h ↦ hζ0 (by linear_combination -h)⟩
  · have hS : g3_S 6 ζ ζ = (1 - ζ) * ζ := by
      rw [g3_S, sum_range_succ']
      rw [sum_eq_zero fun i _ ↦ by rw [div_self hζ0, qPochhammer_one_eq_zero (by omega)]; ring]
      simp [qPochhammer_one]
    rw [hS]
    field_simp
    ring
  · simp only [g3_JLprinted, sum_range_succ, sum_range_zero]
    norm_num
    have i2 : (ζ ^ 2)⁻¹ = ζ ^ 4 :=
      (eq_inv_of_mul_eq_one_left (by rw [← pow_add]; exact h6)).symm
    have i7 : (ζ ^ 7)⁻¹ = ζ ^ 5 :=
      (eq_inv_of_mul_eq_one_left (by rw [← pow_add, show 5 + 7 = 6 * 2 by rfl, pow_mul, h6,
        one_pow])).symm
    have h12 : ζ ^ 12 = 1 := by rw [show 12 = 6 * 2 by rfl, pow_mul, h6, one_pow]
    rw [i2, i7, h12, h6]
    linear_combination (ζ ^ 12 + ζ ^ 11 + ζ ^ 10 - ζ ^ 6 - ζ ^ 5 - 2 * ζ ^ 4 - ζ ^ 3 + ζ ^ 2 +
      2 * ζ + 1) * hΦ

/-- **v238 Corollary 102**, all three parts: (a) the exact `3k`-reduction
`G_{3k} = (1 − x^{3k} + x^{6k})^{−1} M_k` (`corollary102_a`), (b) the corrected Conjecture 2.8 of
Jang–Löbrich, (3.2), and its general form (3.3) at `x^m = 1` (`corollary102_b`), (c) the failure of
the printed version at `k = 2`, `q = x = ζ₆` (`corollary102_c`).

Scope: as in the three parts (`q, x` in a field `K`; `2 ≠ 0` in (b)); the statements are those of
`corollary102_a`, `corollary102_b`, `corollary102_c`, quantified over all their arguments.
Nothing omitted.

[formalises: v238 Corollary 102] -/
theorem corollary102 :
    type_of% @corollary102_a ∧ type_of% @corollary102_b ∧ type_of% @corollary102_c :=
  ⟨@corollary102_a, @corollary102_b, @corollary102_c⟩

end MockTheta.G3
