module

public import MockTheta.Basic
public import Mathlib.RingTheory.RootsOfUnity.PrimitiveRoots
import Mathlib.Tactic

/-!
# The g₃ paper: the cyclic shift equation (v238 Lemma P317)

Paper `papers/g3-radial-limits`, §2. For a primitive `m`-th root of unity `q` in a field `K`,

`G_m(x; q) = (1 + x^{3m})⁻¹ N_m(x; q)` with
`N_m(x; q) = Σ_{j=1}^m (−1)^j x^{3j−2} q^{−(3j+1)j/2} (q^j + x)`,

is the solution of the cyclic shift equation `f(xq) + x³ f(x) + x² + x = 0` (1.1).

* `g3_N`, `g3_G`: `N_m`, `G_m` (the sum over `j = i + 1`, `i < m`; `q^{−e}` is `q⁻¹ ^ e`);
* `lemmaP317_a`: `(−1)^m q^{−3m(m+1)/2} = −1`;
* `lemmaP317_b_pt`, `lemmaP317_b`: uniqueness and existence, pointwise along the orbit `x qᵏ`
  and for a field `L` with a substitution `σ` (`σ X = qX`, `σ^m = id`), e.g. `L = K(X)`;
* `lemmaP317_c`: `G_m(x) + G_m(ζ₃x) + G_m(ζ₃²x) = 0`.

The coefficients `(−1)^j q^{−(3j+1)j/2}` are handled through their recursion `g3_c`.
-/

@[expose] public section

open Finset
open scoped QTheory

namespace MockTheta.G3

variable {K : Type*} [Field K]

/-- The coefficients `c_j = (−1)^j q^{−(3j+1)j/2}` of `N_m`, by their recursion
`c_{j+1} = −c_j q^{−(3j+2)}` (`g3_c_eq` gives the closed form). -/
def g3_c (q : K) : ℕ → K
  | 0 => 1
  | j + 1 => -g3_c q j * q⁻¹ ^ (3 * j + 2)

/-- `N_m(x; q) = Σ_{j=1}^m (−1)^j x^{3j−2} q^{−(3j+1)j/2} (q^j + x)`, summed over `j = i + 1`. -/
def g3_N (m : ℕ) (q x : K) : K :=
  ∑ i ∈ range m, (-1) ^ (i + 1) * x ^ (3 * (i + 1) - 2) *
    q⁻¹ ^ ((3 * (i + 1) + 1) * (i + 1) / 2) * (q ^ (i + 1) + x)

/-- `G_m(x; q) = (1 + x^{3m})⁻¹ N_m(x; q)`. -/
def g3_G (m : ℕ) (q x : K) : K := (1 + x ^ (3 * m))⁻¹ * g3_N m q x

lemma g3_exp_succ (j : ℕ) :
    (3 * (j + 1) + 1) * (j + 1) / 2 = (3 * j + 1) * j / 2 + (3 * j + 2) := by
  have h : (3 * (j + 1) + 1) * (j + 1) = (3 * j + 1) * j + 2 * (3 * j + 2) := by ring
  rw [h]
  generalize (3 * j + 1) * j = t
  omega

lemma g3_c_eq (q : K) (j : ℕ) : g3_c q j = (-1) ^ j * q⁻¹ ^ ((3 * j + 1) * j / 2) := by
  induction j with
  | zero => simp [g3_c]
  | succ j ih => rw [g3_c, ih, g3_exp_succ, pow_add, pow_succ]; ring

lemma g3_N_eq (m : ℕ) (q x : K) :
    g3_N m q x = ∑ i ∈ range m, g3_c q (i + 1) * x ^ (3 * i + 1) * (q ^ (i + 1) + x) := by
  unfold g3_N
  refine sum_congr rfl fun i _ ↦ ?_
  rw [g3_c_eq, show 3 * (i + 1) - 2 = 3 * i + 1 by omega]
  ring

/-- The sign `(−1)ⁿ w^{3nr/2} = −1` for `n + r` odd, given `w^{3n} = 1` for odd `n` and
`w^{3l} = −1` for `n = 2l`. -/
lemma g3_sign (w : K) {n r : ℕ} (hr : Odd (n + r)) (h1 : Odd n → w ^ (3 * n) = 1)
    (h2 : ∀ l, n = 2 * l → w ^ (3 * l) = -1) : (-1) ^ n * w ^ (3 * n * r / 2) = -1 := by
  rcases Nat.even_or_odd n with ⟨l, hl⟩ | hn
  · obtain ⟨s, hs⟩ : Odd r := by
      rcases Nat.even_or_odd r with ⟨s, hs⟩ | hs
      · exfalso; rw [hl, hs] at hr; obtain ⟨t, ht⟩ := hr; omega
      · exact hs
    have e : 3 * n * r / 2 = 3 * l * r := by
      rw [hl, show 3 * (l + l) * r = 2 * (3 * l * r) by ring]; omega
    rw [e, pow_mul, h2 l (by omega), hs, hl, ← two_mul, pow_mul]
    simp [pow_succ, pow_mul]
  · obtain ⟨s, hs⟩ : Even r := by
      rcases Nat.even_or_odd r with hs | ⟨s, hs⟩
      · exact hs
      · exfalso; obtain ⟨t, ht⟩ := hn; rw [ht, hs] at hr; obtain ⟨u, hu⟩ := hr; omega
    have e : 3 * n * r / 2 = 3 * n * s := by
      rw [hs, show 3 * n * (s + s) = 2 * (3 * n * s) by ring]; omega
    rw [e, pow_mul, h1 hn, one_pow, hn.neg_one_pow]; ring

/-- At a primitive `2l`-th root of unity, `q^l = −1`. -/
lemma g3_half {q : K} {l : ℕ} (hl : 0 < l) (hq : IsPrimitiveRoot q (2 * l)) : q ^ l = -1 := by
  have h := hq.pow_of_dvd hl.ne' (dvd_mul_left l 2)
  rw [Nat.mul_div_cancel _ hl] at h
  exact h.eq_neg_one_of_two_right

variable {m : ℕ} {q : K}

lemma g3_sign_hyps (hm : 0 < m) (hq : IsPrimitiveRoot q m) :
    (Odd m → q⁻¹ ^ (3 * m) = 1) ∧ (∀ l, m = 2 * l → q⁻¹ ^ (3 * l) = -1) := by
  refine ⟨fun _ ↦ ?_, fun l hl ↦ ?_⟩
  · rw [inv_pow, mul_comm, pow_mul, hq.pow_eq_one]; simp
  · subst hl; rw [inv_pow, mul_comm, pow_mul, g3_half (by omega) hq]; norm_num

/-- **v238 Lemma P317 (a)**: `(−1)^m q^{−3m(m+1)/2} = −1` for a primitive `m`-th root of unity
`q`.

Scope: `q` in a field `K`, `m ≥ 1`; `q^{−e}` is `q⁻¹ ^ e` with the exact natural number
`e = 3m(m+1)/2`. Nothing omitted.

[formalises: v238 Lemma P317 (a)] -/
theorem lemmaP317_a (hm : 0 < m) (hq : IsPrimitiveRoot q m) :
    (-1) ^ m * q⁻¹ ^ (3 * m * (m + 1) / 2) = -1 := by
  have h := g3_sign_hyps hm hq
  exact g3_sign q⁻¹ (by rw [← add_assoc, ← two_mul]; exact odd_two_mul_add_one m) h.1 h.2

/-- `c_m = −1` at a primitive `m`-th root of unity. -/
lemma g3_c_top (hm : 0 < m) (hq : IsPrimitiveRoot q m) : g3_c q m = -1 := by
  have e : 3 * m * (m + 1) / 2 = (3 * m + 1) * m / 2 + m := by
    rw [show 3 * m * (m + 1) = (3 * m + 1) * m + 2 * m by ring]
    generalize (3 * m + 1) * m = t; omega
  have e2 : q⁻¹ ^ ((3 * m + 1) * m / 2) = q⁻¹ ^ (3 * m * (m + 1) / 2) := by
    rw [e, pow_add, inv_pow q m, hq.pow_eq_one, inv_one, mul_one]
  rw [g3_c_eq, e2, lemmaP317_a hm hq]

lemma g3_N_shift_aux (hq : q ≠ 0) (x : K) (n : ℕ) :
    g3_N (n + 1) q (x * q) + x ^ 3 * g3_N (n + 1) q x =
      -(x * (1 + x)) + x ^ 3 * (g3_c q (n + 1) * x ^ (3 * n + 1) * (q ^ (n + 1) + x)) := by
  induction n with
  | zero =>
    simp only [g3_N_eq, zero_add, sum_range_one, g3_c, inv_pow]
    field_simp
    ring
  | succ n ih =>
    simp only [g3_N_eq] at ih ⊢
    rw [sum_range_succ, sum_range_succ (fun i ↦ g3_c q (i + 1) * x ^ (3 * i + 1) *
      (q ^ (i + 1) + x))]
    have key : g3_c q (n + 1 + 1) * (x * q) ^ (3 * (n + 1) + 1) * (q ^ (n + 1 + 1) + x * q) =
        -(x ^ 3 * (g3_c q (n + 1) * x ^ (3 * n + 1) * (q ^ (n + 1) + x))) := by
      rw [g3_c, inv_pow]
      field_simp
      ring
    linear_combination ih + key

/-- `N_m(xq) + x³ N_m(x) = −(1 + x^{3m})(x² + x)` at a primitive `m`-th root of unity. -/
lemma g3_N_shift (hm : 0 < m) (hq : IsPrimitiveRoot q m) (x : K) :
    g3_N m q (x * q) + x ^ 3 * g3_N m q x = -(1 + x ^ (3 * m)) * (x ^ 2 + x) := by
  obtain ⟨n, rfl⟩ : ∃ n, m = n + 1 := ⟨m - 1, by omega⟩
  rw [g3_N_shift_aux (hq.ne_zero (by omega)) x n, g3_c_top hm hq, hq.pow_eq_one]
  ring

lemma g3_pow3m_shift (hq : IsPrimitiveRoot q m) (x : K) (k : ℕ) :
    (x * q ^ k) ^ (3 * m) = x ^ (3 * m) := by
  rw [mul_pow, ← pow_mul, show k * (3 * m) = m * (3 * k) by ring, pow_mul q m, hq.pow_eq_one,
    one_pow, mul_one]

/-- `G_m` solves the shift equation (1.1) at every `x` with `1 + x^{3m} ≠ 0`. -/
lemma g3_G_shift (hm : 0 < m) (hq : IsPrimitiveRoot q m) {x : K} (hx : 1 + x ^ (3 * m) ≠ 0) :
    g3_G m q (x * q) + x ^ 3 * g3_G m q x + x ^ 2 + x = 0 := by
  have e : (x * q) ^ (3 * m) = x ^ (3 * m) := by simpa using g3_pow3m_shift hq x 1
  unfold g3_G
  rw [e]
  have h := g3_N_shift hm hq x
  field_simp
  linear_combination h

/-- Along the orbit `x qᵏ`: `h_{k+1} = −(x qᵏ)³ h_k` for `k < n` gives
`h_n = Π_{k<n} (−q^{3k}) x^{3n} h_0`. -/
lemma g3_orbit (q x : K) (h : ℕ → K) (n : ℕ)
    (hrec : ∀ k < n, h (k + 1) = -(x * q ^ k) ^ 3 * h k) :
    h n = (∏ k ∈ range n, -(q ^ k) ^ 3) * x ^ (3 * n) * h 0 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [hrec n (by omega), ih fun k hk ↦ hrec k (by omega), prod_range_succ]
    ring

/-- `Π_{k<m} (−q^{3k}) = −1` at a primitive `m`-th root of unity. -/
lemma g3_orbit_prod (hm : 0 < m) (hq : IsPrimitiveRoot q m) :
    ∏ k ∈ range m, -(q ^ k) ^ 3 = -1 := by
  have e1 : ∏ k ∈ range m, -(q ^ k) ^ 3 = (-1) ^ m * q ^ (3 * (m * (m - 1) / 2)) := by
    rw [← Finset.sum_range_id, pow_mul, ← prod_pow_eq_pow_sum]
    simp_rw [neg_eq_neg_one_mul (_ ^ 3), ← pow_mul, mul_comm _ 3, pow_mul]
    rw [prod_mul_distrib, prod_const, card_range]
  have e2 : 3 * (m * (m - 1) / 2) = 3 * m * (m - 1) / 2 := by
    rw [mul_assoc, Nat.mul_div_assoc 3 (Nat.even_mul_pred_self m).two_dvd]
  rw [e1, e2]
  refine g3_sign q (by obtain ⟨n, rfl⟩ : ∃ n, m = n + 1 := ⟨m - 1, by omega⟩; simp [parity_simps])
    (fun _ ↦ by rw [mul_comm, pow_mul, hq.pow_eq_one]; simp) (fun l hl ↦ ?_)
  subst hl; rw [mul_comm, pow_mul, g3_half (by omega) hq]; norm_num

/-- **v238 Lemma P317 (b)**, pointwise: if `f : K → K` satisfies the shift equation (1.1) along
the orbit `x, xq, …, xq^{m−1}` and `1 + x^{3m} ≠ 0`, then `f(x) = G_m(x; q)`; and `G_m` itself
satisfies (1.1) at every `x` with `1 + x^{3m} ≠ 0`.

Scope: `q` a primitive `m`-th root of unity in a field `K`, `m ≥ 1`; `f` an arbitrary function
(this contains the uniqueness in `ℚ(q)(x)` evaluated at points); the version inside a field of
rational functions is `lemmaP317_b`. Nothing omitted.

[formalises: v238 Lemma P317 (b)] -/
theorem lemmaP317_b_pt (hm : 0 < m) (hq : IsPrimitiveRoot q m) :
    (∀ x : K, 1 + x ^ (3 * m) ≠ 0 → g3_G m q (x * q) + x ^ 3 * g3_G m q x + x ^ 2 + x = 0) ∧
    ∀ (f : K → K) (x : K), 1 + x ^ (3 * m) ≠ 0 →
      (∀ k < m, f (x * q ^ k * q) + (x * q ^ k) ^ 3 * f (x * q ^ k) + (x * q ^ k) ^ 2 +
        x * q ^ k = 0) → f x = g3_G m q x := by
  refine ⟨fun x hx ↦ g3_G_shift hm hq hx, fun f x hx hf ↦ ?_⟩
  set d : ℕ → K := fun k ↦ f (x * q ^ k) - g3_G m q (x * q ^ k)
  have hrec : ∀ k < m, d (k + 1) = -(x * q ^ k) ^ 3 * d k := by
    intro k hk
    have hG := g3_G_shift hm hq (x := x * q ^ k) (by rwa [g3_pow3m_shift hq])
    simp only [d, pow_succ q k, ← mul_assoc]
    linear_combination hf k hk - hG
  have h := g3_orbit q x d m hrec
  rw [g3_orbit_prod hm hq] at h
  simp only [d, hq.pow_eq_one, mul_one, pow_zero] at h
  have : (1 + x ^ (3 * m)) * (f x - g3_G m q x) = 0 := by linear_combination h
  rcases mul_eq_zero.1 this with h0 | h0
  · exact absurd h0 hx
  · exact sub_eq_zero.1 h0

section hom

variable {L : Type*} [Field L] {q : L}

lemma g3_N_map (σ : L →+* L) (hσq : σ q = q) (m : ℕ) (x : L) :
    σ (g3_N m q x) = g3_N m q (σ x) := by
  simp [g3_N, map_sum, hσq]

lemma g3_G_map (σ : L →+* L) (hσq : σ q = q) (m : ℕ) (x : L) :
    σ (g3_G m q x) = g3_G m q (σ x) := by
  simp only [g3_G, map_mul, map_inv₀, map_add, map_one, map_pow, g3_N_map σ hσq]

lemma g3_iterate_X (σ : L →+* L) (hσq : σ q = q) {X : L} (hσX : σ X = q * X) (k : ℕ) :
    (σ ^ k) X = X * q ^ k := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ', RingHom.coe_mul, Function.comp_apply, ih, map_mul, map_pow, hσX, hσq]; ring

/-- **v238 Lemma P317 (b)** in a field `L` of rational functions: with a substitution
`σ : f(x) ↦ f(xq)` (`σ X = qX`, `σ q = q`, `σ^m = id`), `f ∈ L` solves (1.1),
`σf + X³f + X² + X = 0`, if and only if `f = G_m(X; q)`.

Scope: `L` any field with such `σ` and `1 + X^{3m} ≠ 0`; for `L = K(X)` see
`MockTheta.G3.lemmaP317_b_ratFunc`. Nothing omitted.

[formalises: v238 Lemma P317 (b)] -/
theorem lemmaP317_b (hm : 0 < m) (hq : IsPrimitiveRoot q m) (σ : L →+* L) (hσq : σ q = q)
    {X : L} (hσX : σ X = q * X) (hσm : ∀ y, (σ ^ m) y = y) (hX : 1 + X ^ (3 * m) ≠ 0) (f : L) :
    σ f + X ^ 3 * f + X ^ 2 + X = 0 ↔ f = g3_G m q X := by
  have hG : σ (g3_G m q X) + X ^ 3 * g3_G m q X + X ^ 2 + X = 0 := by
    rw [g3_G_map σ hσq, hσX, mul_comm]; exact g3_G_shift hm hq hX
  refine ⟨fun hf ↦ ?_, fun h ↦ h ▸ hG⟩
  set d : ℕ → L := fun k ↦ (σ ^ k) (f - g3_G m q X)
  have hrec : ∀ k < m, d (k + 1) = -(X * q ^ k) ^ 3 * d k := by
    intro k _
    have h1 : σ (f - g3_G m q X) = -X ^ 3 * (f - g3_G m q X) := by
      rw [map_sub]; linear_combination hf - hG
    simp only [d]
    rw [pow_succ, RingHom.coe_mul, Function.comp_apply, h1, map_mul, map_neg, map_pow,
      g3_iterate_X σ hσq hσX]
  have h := g3_orbit q X d m hrec
  rw [g3_orbit_prod hm hq] at h
  simp only [d, hσm, pow_zero, RingHom.coe_one, id] at h
  have : (1 + X ^ (3 * m)) * (f - g3_G m q X) = 0 := by linear_combination h
  rcases mul_eq_zero.1 this with h0 | h0
  · exact absurd h0 hX
  · exact sub_eq_zero.1 h0

end hom

/-- **v238 Lemma P317 (c)**: `G_m(x; q) + G_m(ζ₃x; q) + G_m(ζ₃²x; q) = 0` for a primitive cube
root of unity `ζ₃`.

Scope: `q, ζ₃, x` in a field `K` (the identity in `ℚ(q, ζ₃)(x)` evaluated at `x`), `q` arbitrary
(the proof only uses the degrees of the monomials of `N_m`); at points with `1 + x^{3m} = 0`
all three terms are `0` by the convention `0⁻¹ = 0`. Nothing omitted.

[formalises: v238 Lemma P317 (c)] -/
theorem lemmaP317_c {ζ : K} (hζ : IsPrimitiveRoot ζ 3) (m : ℕ) (q x : K) :
    g3_G m q x + g3_G m q (ζ * x) + g3_G m q (ζ ^ 2 * x) = 0 := by
  have h3 : ζ ^ 3 = 1 := hζ.pow_eq_one
  have h0 : 1 + ζ + ζ ^ 2 = 0 := by
    have := hζ.geom_sum_eq_zero (by norm_num)
    simpa [sum_range_succ, add_assoc] using this
  have p1 : ∀ i : ℕ, ζ ^ (3 * i + 1) = ζ := fun i ↦ by rw [pow_succ, pow_mul, h3]; simp
  have p2 : ∀ i : ℕ, (ζ ^ 2) ^ (3 * i + 1) = ζ ^ 2 := fun i ↦ by
    rw [← pow_mul, show 2 * (3 * i + 1) = 3 * (2 * i) + 2 by ring, pow_add, pow_mul, h3]; simp
  have e1 : (ζ * x) ^ (3 * m) = x ^ (3 * m) := by rw [mul_pow, pow_mul, h3]; simp
  have e2 : (ζ ^ 2 * x) ^ (3 * m) = x ^ (3 * m) := by
    rw [mul_pow, ← pow_mul, show 2 * (3 * m) = 3 * (2 * m) by ring, pow_mul, h3]; simp
  unfold g3_G
  rw [e1, e2, ← mul_add, ← mul_add]
  convert mul_zero _
  simp only [g3_N_eq, ← sum_add_distrib]
  refine sum_eq_zero fun i _ ↦ ?_
  rw [mul_pow, mul_pow, p1, p2]
  linear_combination (g3_c q (i + 1) * x ^ (3 * i + 1) * (q ^ (i + 1) + x)) * h0 +
    (g3_c q (i + 1) * x ^ (3 * i + 1) * x * ζ) * h3

end MockTheta.G3
