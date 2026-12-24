module

public import MockTheta.G3Unify
public import Mathlib.FieldTheory.RatFunc.AsPolynomial
import Mathlib.Tactic

/-!
# The g₃ paper in `K(x)`: v238 Lemma P317 (b) and Theorem 250 as identities of rational functions

For a primitive `m`-th root of unity `q ∈ K`, write `Q = algebraMap K K(X) q` and `X` for the
variable of `K(X) = RatFunc K`.

* `g3_subst`: the substitution `σ_q : f(X) ↦ f(qX)` of `K(X)`, with `σ_q^m = id`;
* `lemmaP317_b_ratFunc`: `f ∈ K(X)` solves `f(Xq) + X³f(X) + X² + X = 0` iff `f = G_m(X; q)`;
* `theorem250_ratFunc`: `G_m = F_m^{tail} = F_m^{Sch} = F_m^{fwd}` in `K(X)`;
* `theorem250_dvd`: `N_m(X; q) = −(1 + X^m) T_m^♯(X)` in `K[X]` with the polynomial
  `T_m^♯(X) = X^m T_m(X, q)`, so `(1 + X^m) ∣ N_m` and `G_m = −T_m^♯ / (1 − X^m + X^{2m})`;
* `theorem250`: the combination with `theorem250_pt`.
-/

@[expose] public section

open Finset Polynomial
open scoped QTheory

namespace MockTheta.G3

variable {K : Type*} [Field K]

/-! ### The substitution `X ↦ qX` -/

/-- The polynomial substitution `p(X) ↦ p(qX)`, into `K(X)`. -/
noncomputable def g3_substPoly (q : K) : K[X] →ₐ[K] RatFunc K :=
  (IsScalarTower.toAlgHom K K[X] (RatFunc K)).comp (aeval (C q * X : K[X]))

lemma g3_substPoly_apply (q : K) (p : K[X]) :
    g3_substPoly q p = algebraMap K[X] (RatFunc K) (p.comp (C q * X)) := by
  simp [g3_substPoly, comp_eq_aeval]

lemma g3_comp_ne_zero {q : K} (hq : q ≠ 0) {p : K[X]} (hp : p ≠ 0) : p.comp (C q * X) ≠ 0 := by
  intro h
  have := leadingCoeff_comp (p := p) (q := C q * X) (by rw [natDegree_C_mul_X q hq]; simp)
  rw [h, leadingCoeff_zero, leadingCoeff_C_mul_X] at this
  exact mul_ne_zero (leadingCoeff_ne_zero.2 hp) (pow_ne_zero _ hq) this.symm

lemma g3_substPoly_le {q : K} (hq : q ≠ 0) :
    nonZeroDivisors K[X] ≤ (nonZeroDivisors (RatFunc K)).comap (g3_substPoly q) := by
  intro p hp
  rw [Submonoid.mem_comap, mem_nonZeroDivisors_iff_ne_zero, g3_substPoly_apply]
  exact RatFunc.algebraMap_ne_zero (g3_comp_ne_zero hq (nonZeroDivisors.ne_zero hp))

/-- The substitution `σ_q : f(X) ↦ f(qX)` of `K(X)` (for `q ≠ 0`). -/
noncomputable def g3_subst {q : K} (hq : q ≠ 0) : RatFunc K →ₐ[K] RatFunc K :=
  RatFunc.liftAlgHom (g3_substPoly q) (g3_substPoly_le hq)

lemma g3_subst_algebraMap {q : K} (hq : q ≠ 0) (p : K[X]) :
    g3_subst hq (algebraMap K[X] (RatFunc K) p) =
      algebraMap K[X] (RatFunc K) (p.comp (C q * X)) := by
  have := RatFunc.liftAlgHom_apply_div (g3_substPoly q) (g3_substPoly_le hq) p 1
  rw [map_one, div_one, map_one, div_one] at this
  rw [g3_subst, this, g3_substPoly_apply]

lemma g3_subst_X {q : K} (hq : q ≠ 0) :
    g3_subst hq RatFunc.X = algebraMap K (RatFunc K) q * RatFunc.X := by
  rw [← RatFunc.algebraMap_X, g3_subst_algebraMap, X_comp, map_mul, RatFunc.algebraMap_C,
    RatFunc.algebraMap_eq_C]

lemma g3_subst_pow_algebraMap {q : K} (hq : q ≠ 0) (k : ℕ) (p : K[X]) :
    ((g3_subst hq).toRingHom ^ k) (algebraMap K[X] (RatFunc K) p) =
      algebraMap K[X] (RatFunc K) (p.comp (C (q ^ k) * X)) := by
  induction k generalizing p with
  | zero => simp
  | succ k ih =>
    rw [pow_succ, RingHom.coe_mul, Function.comp_apply, AlgHom.toRingHom_eq_coe,
      RingHom.coe_coe, g3_subst_algebraMap, ← AlgHom.toRingHom_eq_coe, ih, comp_assoc]
    congr 2
    simp only [mul_comp, C_comp, X_comp, pow_succ, C_mul]
    ring

lemma g3_subst_pow_eq {q : K} (hq : q ≠ 0) {m : ℕ} (hqm : q ^ m = 1) (f : RatFunc K) :
    ((g3_subst hq).toRingHom ^ m) f = f := by
  rw [← RatFunc.num_div_denom f, map_div₀, g3_subst_pow_algebraMap, g3_subst_pow_algebraMap,
    hqm, C_1, one_mul, comp_X, comp_X]

/-- **v238 Lemma P317 (b)** in `K(X)`: for a primitive `m`-th root of unity `q ∈ K`, a rational
function `f ∈ K(X)` satisfies the cyclic shift equation `f(Xq) + X³f(X) + X² + X = 0` (with
`f(Xq) = σ_q f`) if and only if `f = G_m(X; q)`.

Scope: `K` any field (`K = ℚ(q)` is the addendum's case), `m ≥ 1`; `f(Xq)` is the substitution
`g3_subst`. Nothing omitted.

[formalises: v238 Lemma P317 (b)] -/
theorem lemmaP317_b_ratFunc {m : ℕ} {q : K} (hm : 0 < m) (hq : IsPrimitiveRoot q m)
    (f : RatFunc K) :
    g3_subst (hq.ne_zero hm.ne') f + RatFunc.X ^ 3 * f + RatFunc.X ^ 2 + RatFunc.X = 0 ↔
      f = g3_G m (algebraMap K (RatFunc K) q) RatFunc.X := by
  have hq0 := hq.ne_zero hm.ne'
  have hQ : IsPrimitiveRoot (algebraMap K (RatFunc K) q) m :=
    hq.map_of_injective (algebraMap K (RatFunc K)).injective
  have hX : 1 + RatFunc.X ^ (3 * m) ≠ (0 : RatFunc K) := by
    have : (1 : RatFunc K) + RatFunc.X ^ (3 * m) = algebraMap K[X] _ (1 + X ^ (3 * m)) := by
      simp [RatFunc.algebraMap_X]
    rw [this]
    refine RatFunc.algebraMap_ne_zero fun h ↦ ?_
    have := congrArg (eval 0) h
    simp [show 3 * m ≠ 0 by omega] at this
  exact lemmaP317_b hm hQ (g3_subst hq0).toRingHom ((g3_subst hq0).commutes q) (g3_subst_X hq0)
    (g3_subst_pow_eq hq0 hq.pow_eq_one) hX f

/-- **v238 Lemma P317**, all three parts: (a) `(−1)^m q^{−3m(m+1)/2} = −1` (`lemmaP317_a`);
(b) `G_m` is the unique solution of the shift equation (1.1), pointwise along orbits
(`lemmaP317_b_pt`), in a field with a substitution `σ` (`lemmaP317_b`) and in `K(X)`
(`lemmaP317_b_ratFunc`); (c) `G_m(x) + G_m(ζ₃x) + G_m(ζ₃²x) = 0` (`lemmaP317_c`).

Scope: as in the parts (`q` a primitive `m`-th root of unity in a field `K`, `m ≥ 1`); the
statements are those of the parts, quantified over all their arguments. Nothing omitted.

[formalises: v238 Lemma P317] -/
theorem lemmaP317 :
    type_of% @lemmaP317_a ∧ (type_of% @lemmaP317_b_pt ∧ type_of% @lemmaP317_b ∧
      type_of% @lemmaP317_b_ratFunc) ∧ type_of% @lemmaP317_c :=
  ⟨@lemmaP317_a, ⟨@lemmaP317_b_pt, @lemmaP317_b, @lemmaP317_b_ratFunc⟩, @lemmaP317_c⟩

/-! ### Theorem 250 in `K(X)` -/

/-- An element `algebraMap p` of `K(X)` with `p(0) ≠ 0` is nonzero. -/
lemma g3_rf_ne {p : K[X]} (h : p.eval 0 ≠ 0) : algebraMap K[X] (RatFunc K) p ≠ 0 :=
  RatFunc.algebraMap_ne_zero fun h0 ↦ h (by rw [h0, eval_zero])

variable {m : ℕ} {q : K}

lemma g3_one_add_X_ne (hm : 0 < m) : (1 : RatFunc K) + RatFunc.X ^ (3 * m) ≠ 0 := by
  have : (1 : RatFunc K) + RatFunc.X ^ (3 * m) = algebraMap K[X] _ (1 + X ^ (3 * m)) := by
    simp [RatFunc.algebraMap_X]
  rw [this]; exact g3_rf_ne (by simp [show 3 * m ≠ 0 by omega])

lemma g3_X_pow_ne_one (hm : 0 < m) : (RatFunc.X : RatFunc K) ^ m ≠ 1 := by
  intro h
  have : algebraMap K[X] (RatFunc K) (X ^ m - 1) = 0 := by simp [RatFunc.algebraMap_X, h]
  exact g3_rf_ne (by simp [hm.ne']) this

/-- `G_m = F_m^{tail} = F_m^{Sch} = F_m^{fwd}` in `K(X)`. -/
theorem theorem250_ratFunc (hm : 0 < m) (hq : IsPrimitiveRoot q m) :
    g3_G m (algebraMap K (RatFunc K) q) RatFunc.X =
        g3_Ftail m (algebraMap K (RatFunc K) q) RatFunc.X ∧
      g3_Ftail m (algebraMap K (RatFunc K) q) RatFunc.X =
        g3_FSch m (algebraMap K (RatFunc K) q) RatFunc.X ∧
      g3_FSch m (algebraMap K (RatFunc K) q) RatFunc.X =
        g3_Ffwd m (algebraMap K (RatFunc K) q) RatFunc.X := by
  have hQ : IsPrimitiveRoot (algebraMap K (RatFunc K) q) m :=
    hq.map_of_injective (algebraMap K (RatFunc K)).injective
  obtain ⟨h1, h2, h3⟩ := theorem250_pt hm hQ RatFunc.X_ne_zero (g3_one_add_X_ne hm)
  exact ⟨h1, h2, h3 (g3_X_pow_ne_one hm)⟩

/-! ### The divisibility `(1 + X^m) ∣ N_m` -/

/-- Pointwise: `N_m(x; q) = −(1 + x^m) · x^m T_m(x, q)` wherever `x ≠ 0`, `1 + x^{3m} ≠ 0`. -/
lemma g3_N_eq_T (hm : 0 < m) (hq : IsPrimitiveRoot q m) {x : K} (hx : x ≠ 0)
    (h3 : 1 + x ^ (3 * m) ≠ 0) : g3_N m q x = -(1 + x ^ m) * (x ^ m * g3_T m q x) := by
  obtain ⟨hG, hT, -⟩ := theorem250_pt hm hq hx h3
  have h := hG.trans hT
  unfold g3_G g3_FSch at h
  have hxm : x ^ m ≠ 0 := pow_ne_zero _ hx
  have e3 : 1 + x ^ (3 * m) = (1 + x ^ m) * (1 - x ^ m + x ^ m * x ^ m) := by ring
  have hc : 1 - x ^ m + x ^ m * x ^ m ≠ 0 := fun h0 ↦ h3 (by rw [e3, h0, mul_zero])
  have e : 1 - x ^ m - x⁻¹ ^ m = -(1 - x ^ m + x ^ m * x ^ m) / x ^ m := by
    rw [inv_pow]; field_simp; ring
  have hc' : 1 - x ^ m + (x ^ m) ^ 2 ≠ 0 := by rwa [sq]
  rw [e] at h
  field_simp at h
  apply mul_right_cancel₀ hc'
  rw [h, e3]
  ring

/-- The polynomial `N_m(X; q) ∈ K[X]`. -/
noncomputable def g3_Npoly (m : ℕ) (q : K) : K[X] :=
  ∑ i ∈ range m, C ((-1) ^ (i + 1) * q⁻¹ ^ ((3 * (i + 1) + 1) * (i + 1) / 2)) *
    X ^ (3 * (i + 1) - 2) * (C (q ^ (i + 1)) + X)

/-- The polynomial `T_m^♯(X) = X^m T_m(X, q)
= Σ_{n<m} qⁿ X^{m−n} (X; q)_n Π_{i<n} (X − q^{i+1})`. -/
noncomputable def g3_Tpoly (m : ℕ) (q : K) : K[X] :=
  ∑ n ∈ range m, C (q ^ n) * X ^ (m - n) * (X; C q)_n * ∏ i ∈ range n, (X - C (q ^ (i + 1)))

lemma g3_Npoly_map (m : ℕ) (q : K) :
    algebraMap K[X] (RatFunc K) (g3_Npoly m q) = g3_N m (algebraMap K (RatFunc K) q) RatFunc.X := by
  simp only [g3_Npoly, g3_N, map_sum, map_mul, map_add, map_pow, RatFunc.algebraMap_X,
    RatFunc.algebraMap_C, ← RatFunc.algebraMap_eq_C, map_neg, map_one, map_inv₀]
  exact sum_congr rfl fun i _ ↦ by ring

lemma g3_Tpoly_map (m : ℕ) (q : K) :
    algebraMap K[X] (RatFunc K) (g3_Tpoly m q) =
      RatFunc.X ^ m * g3_T m (algebraMap K (RatFunc K) q) RatFunc.X := by
  set Q := algebraMap K (RatFunc K) q
  have hX : (RatFunc.X : RatFunc K) ≠ 0 := RatFunc.X_ne_zero
  rw [g3_T, mul_sum, g3_Tpoly, map_sum]
  refine sum_congr rfl fun n hn ↦ ?_
  have hn := mem_range.1 hn
  have hp : algebraMap K[X] (RatFunc K) (X; C q)_n = (RatFunc.X; Q)_n := by
    simp [qPochhammer, map_prod, RatFunc.algebraMap_X, RatFunc.algebraMap_C, Q,
      RatFunc.algebraMap_eq_C]
  have hr : algebraMap K[X] (RatFunc K) (∏ i ∈ range n, (X - C (q ^ (i + 1)))) =
      RatFunc.X ^ n * (Q / RatFunc.X; Q)_n := by
    rw [qPochhammer, show RatFunc.X ^ n = ∏ _i ∈ range n, (RatFunc.X : RatFunc K) by simp,
      ← prod_mul_distrib, map_prod]
    refine prod_congr rfl fun i _ ↦ ?_
    simp only [map_sub, RatFunc.algebraMap_X, RatFunc.algebraMap_C, Q, RatFunc.algebraMap_eq_C,
      map_pow]
    field_simp
    ring
  rw [map_mul, map_mul, map_mul, hp, hr]
  simp only [map_pow, RatFunc.algebraMap_X, RatFunc.algebraMap_C, ← RatFunc.algebraMap_eq_C]
  rw [show m = (m - n) + n by omega, pow_add]
  simp only [show m - n + n - n = m - n by omega]
  ring

/-- `N_m(X; q) = −(1 + X^m) T_m^♯(X)` in `K[X]`. -/
lemma g3_Npoly_eq (hm : 0 < m) (hq : IsPrimitiveRoot q m) :
    g3_Npoly m q = -(1 + X ^ m) * g3_Tpoly m q := by
  have hQ : IsPrimitiveRoot (algebraMap K (RatFunc K) q) m :=
    hq.map_of_injective (algebraMap K (RatFunc K)).injective
  apply RatFunc.algebraMap_injective K
  rw [g3_Npoly_map, map_mul, g3_Tpoly_map, g3_N_eq_T hm hQ RatFunc.X_ne_zero (g3_one_add_X_ne hm)]
  simp [RatFunc.algebraMap_X]

/-- The "in particular" of v238 Theorem 250: `(1 + X^m) ∣ N_m(X; q)` in `K[X]`, and
`G_m(X; q) = −T_m^♯(X) / (1 − X^m + X^{2m})` with the polynomial `T_m^♯ = X^m T_m(X, q)`, so the
poles of `G_m` lie on `1 − X^m + X^{2m} = 0`. -/
theorem theorem250_dvd (hm : 0 < m) (hq : IsPrimitiveRoot q m) :
    (1 + X ^ m) ∣ g3_Npoly m q ∧
      g3_G m (algebraMap K (RatFunc K) q) RatFunc.X =
        algebraMap K[X] (RatFunc K) (-g3_Tpoly m q) /
          algebraMap K[X] (RatFunc K) (1 - X ^ m + X ^ (2 * m)) := by
  refine ⟨⟨-g3_Tpoly m q, by rw [g3_Npoly_eq hm hq]; ring⟩, ?_⟩
  have hc : algebraMap K[X] (RatFunc K) (1 - X ^ m + X ^ (2 * m)) ≠ 0 :=
    g3_rf_ne (by simp [hm.ne'])
  have hA : algebraMap K[X] (RatFunc K) (1 + X ^ m) ≠ 0 := g3_rf_ne (by simp [hm.ne'])
  have e3 : (1 : RatFunc K) + RatFunc.X ^ (3 * m) =
      algebraMap K[X] (RatFunc K) (1 + X ^ m) *
        algebraMap K[X] (RatFunc K) (1 - X ^ m + X ^ (2 * m)) := by
    simp only [map_add, map_sub, map_one, map_pow, RatFunc.algebraMap_X]; ring
  rw [g3_G, ← g3_Npoly_map, g3_Npoly_eq hm hq, e3, map_mul, map_neg, map_neg]
  field_simp

/-- **v238 Theorem 250**: for every `m ≥ 1` and every primitive `m`-th root of unity `q`, the four
rational functions `G_m`, `F_m^{tail}`, `F_m^{Sch}`, `F_m^{fwd}` are equal — pointwise
(`theorem250_pt`, at every `x ≠ 0` with `1 + x^{3m} ≠ 0`, and `x^m ≠ 1` for `F_m^{fwd}`) and as
elements of `K(X)` (`theorem250_ratFunc`); and `(1 + X^m)` divides `N_m(X; q)` in `K[X]`, with
`G_m = −X^m T_m / (1 − X^m + X^{2m})` (`theorem250_dvd`).

Scope: `q` in a field `K` (the addendum's `ℚ(q)` is a special case), `m ≥ 1`; the "only poles"
clause is the reduced form `G_m = −T_m^♯/(1 − X^m + X^{2m})` with a polynomial `T_m^♯`.
Nothing omitted.

[formalises: v238 Theorem 250] -/
theorem theorem250 :
    type_of% @theorem250_pt ∧ type_of% @theorem250_ratFunc ∧ type_of% @theorem250_dvd :=
  ⟨@theorem250_pt, @theorem250_ratFunc, @theorem250_dvd⟩

end MockTheta.G3
