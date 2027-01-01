module

public import MockTheta.G3P326
public import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Tactic

/-!
# The g₃ paper: the Fermat-curve product identity (v242 Lemma P326 (a)), algebraically

For a primitive `m`-th root of unity `q` and `(x₁, x₂)` on `(1 − x₁^m)(1 − x₂^m) = 1`,
`T_m(x₁, x₂)^m P_m(x₁, x₂) = C_m(q) x₁^{m(m−3)/2} x₂^{m(m+1)/2}`.

The addendum proves this by Liouville's theorem on the Fermat curve. Here the proof is
algebraic. In the coordinates `z = x₁/x₂`, `w = x₁` the curve is `w^m = 1 + z^m`, a Kummer
cover of the `z`-line whose Galois group `w ↦ qw` is the diagonal shift
`(x₁, x₂) ↦ (qx₁, qx₂)`, under which `Φ = T^m P / (x₁^α x₂^β)` is invariant (Step 1 of the
addendum). Hence, in `ℂ[z][w]`, a polynomial form `F` of `z^{m(m−1)}(Φ − C_m)` is congruent
modulo `f = w^m − 1 − z^m` to a polynomial `f₀(z)` (`g3_red_const`: the remainder has the same
value at the `m` roots `w q^k`, so it is constant in `w`). The vanishing of the monomials of
degree `≤ m − 2` in `T_m` (Step 2.1) makes `F` a polynomial. An elementary local order
(`g3_Ord`: `u x ≡ zⁿ y mod f` with `u(0, w₀) ≠ 0`) at the points `(z, w) = (0, 1)`
(`x₂ = ∞`) and, in the chart `s = 1/z`, `(0, q^{−1})` (`x₁ = ∞`) gives `z^{m(m−1)+1} ∣ f₀` and
`deg f₀ ≤ m(m−1)` (Steps 2.2, 2.3), so `f₀ = 0`.
-/

@[expose] public section

open Finset Polynomial
open scoped QTheory

namespace MockTheta.G3

noncomputable section

/-! ### The ring `ℂ[z][w]`, the curve `w^m = 1 + z^m`, and evaluation -/

/-- The curve `f = w^m − (1 + z^m)` in `ℂ[z][w]` (outer variable `w`, inner `z`). -/
abbrev g3_fc (m : ℕ) : ℂ[X][X] := X ^ m - C (1 + X ^ m)

/-- Evaluation of `p ∈ ℂ[z][w]` at `(z, w)`. -/
abbrev g3_ev (z w : ℂ) : ℂ[X][X] →+* ℂ := eval₂RingHom (evalRingHom z) w

/-- `z` as an element of `ℂ[z][w]`. -/
abbrev g3_FZ : ℂ[X][X] := C X

lemma g3_ev_C (z w : ℂ) (p : ℂ[X]) : g3_ev z w (C p) = p.eval z := by simp
lemma g3_ev_X (z w : ℂ) : g3_ev z w X = w := by simp
lemma g3_ev_FZ (z w : ℂ) : g3_ev z w g3_FZ = z := by simp
lemma g3_ev_CC (z w a : ℂ) : g3_ev z w (C (C a)) = a := by simp

lemma g3_ev_fc (m : ℕ) (z w : ℂ) : g3_ev z w (g3_fc m) = w ^ m - (1 + z ^ m) := by
  simp [eval₂_pow]

variable {m : ℕ}

lemma g3_fc_monic (hm : 0 < m) : (g3_fc m).Monic := monic_X_pow_sub_C _ hm.ne'

lemma g3_fc_natDegree : (g3_fc m).natDegree = m :=
  natDegree_X_pow_sub_C (n := m) (a := 1 + X ^ m)

lemma g3_fc_ne_one (hm : 0 < m) : g3_fc m ≠ 1 := by
  intro h; have := g3_fc_natDegree (m := m); rw [h, natDegree_one] at this; omega

/-- A polynomial in `z` vanishing at every `z ≠ 0` with `1 + z^m ≠ 0` is zero. -/
lemma g3_poly_zero_of_good (p : ℂ[X]) (h : ∀ z : ℂ, z ≠ 0 → 1 + z ^ m ≠ 0 → p.eval z = 0) :
    p = 0 := by
  have h0 : p * (X * (1 + X ^ m)) = 0 := by
    apply Polynomial.funext; intro z
    simp only [eval_mul, eval_X, eval_add, eval_one, eval_pow, eval_zero]
    by_cases hz : z = 0
    · simp [hz]
    by_cases hz' : 1 + z ^ m = 0
    · simp [hz']
    rw [h z hz hz', zero_mul]
  have hne : (X * (1 + X ^ m) : ℂ[X]) ≠ 0 := by
    intro h'; have := congrArg (eval 1) h'; simp at this
  exact (mul_eq_zero.1 h0).resolve_right hne

variable {q : ℂ}

/-- **Reduction to a constant in `w`.** If `p(z, qw) = p(z, w)` at every point of the curve with
`z ≠ 0`, `1 + z^m ≠ 0`, then `p mod f` is a polynomial in `z` alone. -/
lemma g3_red_const (hm : 0 < m) (hq : IsPrimitiveRoot q m) (p : ℂ[X][X])
    (h : ∀ z : ℂ, z ≠ 0 → 1 + z ^ m ≠ 0 → ∀ w : ℂ, w ^ m = 1 + z ^ m →
      g3_ev z (q * w) p = g3_ev z w p) :
    p %ₘ g3_fc m = C ((p %ₘ g3_fc m).coeff 0) := by
  set ρ := p %ₘ g3_fc m
  have hρdeg : ρ.natDegree < m := by
    have := natDegree_modByMonic_lt p (g3_fc_monic hm) (g3_fc_ne_one hm)
    rwa [g3_fc_natDegree] at this
  have hev : ∀ z w : ℂ, w ^ m = 1 + z ^ m → g3_ev z w ρ = g3_ev z w p := fun z w hw ↦ by
    conv_rhs => rw [← modByMonic_add_div p (g3_fc m)]
    rw [map_add, map_mul, g3_ev_fc, hw, sub_self, zero_mul, add_zero]
  -- for good `z`, the coefficients `j ≥ 1` of `ρ(z, ·)` vanish
  have hcoef : ∀ j, j ≠ 0 → ∀ z : ℂ, z ≠ 0 → 1 + z ^ m ≠ 0 → (ρ.coeff j).eval z = 0 := by
    intro j hj z hz hz'
    obtain ⟨w₀, hw₀⟩ := IsAlgClosed.exists_pow_nat_eq (1 + z ^ m) hm
    have hw0 : w₀ ≠ 0 := by rintro rfl; rw [zero_pow hm.ne'] at hw₀; exact hz' hw₀.symm
    set ρz := ρ.map (evalRingHom z)
    have hρz : ∀ w, ρz.eval w = g3_ev z w ρ := fun w ↦ by simp [ρz, eval_map]
    have hroot : ∀ k : ℕ, (w₀ * q ^ k) ^ m = 1 + z ^ m := fun k ↦ by
      rw [mul_pow, ← pow_mul, mul_comm k, pow_mul, hq.pow_eq_one, one_pow, mul_one, hw₀]
    have hval : ∀ k : ℕ, g3_ev z (w₀ * q ^ k) p = g3_ev z w₀ p := by
      intro k; induction k with
      | zero => simp
      | succ k ih =>
        rw [← ih, show w₀ * q ^ (k + 1) = q * (w₀ * q ^ k) by ring]
        exact h z hz hz' _ (hroot k)
    have hz0 : ρz - C (g3_ev z w₀ p) = 0 := by
      refine eq_zero_of_natDegree_lt_card_of_eval_eq_zero _
        (f := fun k : Fin m ↦ w₀ * q ^ (k : ℕ)) ?_ (fun k ↦ ?_) ?_
      · intro a b hab
        exact Fin.ext (hq.pow_inj a.2 b.2 (mul_left_cancel₀ hw0 hab))
      · simp only [eval_sub, eval_C, hρz, hev _ _ (hroot k), hval, sub_self]
      · rw [Fintype.card_fin]
        refine lt_of_le_of_lt (natDegree_sub_le _ _) ?_
        rw [natDegree_C, Nat.max_zero]
        exact lt_of_le_of_lt (natDegree_map_le) hρdeg
    have := congrArg (fun p ↦ p.coeff j) hz0
    simp only [coeff_sub, coeff_C, hj, ite_false, sub_zero, coeff_zero, ρz, coeff_map,
      coe_evalRingHom] at this
    exact this
  refine AddMonoidAlgebra.coeff_injective (Finsupp.ext fun j ↦ ?_)
  rcases eq_or_ne j 0 with rfl | hj
  · simp
  · rw [coeff_C, ite_eq_right_iff.2 fun h ↦ absurd h hj]
    exact g3_poly_zero_of_good _ (hcoef j hj)

/-- **Vanishing on the curve.** If `p` vanishes at every point of the curve with `z ≠ 0`,
`1 + z^m ≠ 0`, then `f ∣ p`. -/
lemma g3_dvd_of_vanish (hm : 0 < m) (hq : IsPrimitiveRoot q m) (p : ℂ[X][X])
    (h : ∀ z : ℂ, z ≠ 0 → 1 + z ^ m ≠ 0 → ∀ w : ℂ, w ^ m = 1 + z ^ m → g3_ev z w p = 0) :
    g3_fc m ∣ p := by
  have hr := g3_red_const hm hq p fun z hz hz' w hw ↦ by
    rw [h z hz hz' w hw, h z hz hz' (q * w) (by rw [mul_pow, hq.pow_eq_one, one_mul, hw])]
  have h0 : (p %ₘ g3_fc m).coeff 0 = 0 := by
    refine g3_poly_zero_of_good (m := m) _ fun z hz hz' ↦ ?_
    obtain ⟨w₀, hw₀⟩ := IsAlgClosed.exists_pow_nat_eq (1 + z ^ m) hm
    have e := congrArg (g3_ev z w₀) hr
    rw [g3_ev_C] at e
    rw [← e]
    conv_rhs => rw [← h z hz hz' w₀ hw₀]
    conv_rhs => rw [← modByMonic_add_div p (g3_fc m)]
    rw [map_add, map_mul, g3_ev_fc, hw₀, sub_self, zero_mul, add_zero]
  rw [h0, C_0] at hr
  exact (modByMonic_eq_zero_iff_dvd (g3_fc_monic hm)).1 hr

/-! ### A local order at a point `(0, w₀)` of the curve -/

/-- `x` vanishes to order `≥ n` at the point `(z, w) = (0, w₀)` of the curve: `u x ≡ zⁿ y` modulo
`f` for some `u` with `u(0, w₀) ≠ 0`. -/
def g3_Ord (m : ℕ) (w₀ : ℂ) (x : ℂ[X][X]) (n : ℕ) : Prop :=
  ∃ u y g : ℂ[X][X], g3_ev 0 w₀ u ≠ 0 ∧ u * x = g3_FZ ^ n * y + g3_fc m * g

variable {w₀ : ℂ}

lemma g3_Ord.mono {x : ℂ[X][X]} {n k : ℕ} (h : g3_Ord m w₀ x n) (hk : k ≤ n) :
    g3_Ord m w₀ x k := by
  obtain ⟨u, y, g, hu, e⟩ := h
  refine ⟨u, g3_FZ ^ (n - k) * y, g, hu, ?_⟩
  rw [e, ← mul_assoc, ← pow_add, Nat.add_sub_cancel' hk]

lemma g3_Ord.add {x x' : ℂ[X][X]} {n : ℕ} (h : g3_Ord m w₀ x n) (h' : g3_Ord m w₀ x' n) :
    g3_Ord m w₀ (x + x') n := by
  obtain ⟨u, y, g, hu, e⟩ := h
  obtain ⟨u', y', g', hu', e'⟩ := h'
  refine ⟨u * u', u' * y + u * y', u' * g + u * g', by rw [map_mul]; exact mul_ne_zero hu hu',
    ?_⟩
  linear_combination u' * e + u * e'

lemma g3_Ord.mul {x x' : ℂ[X][X]} {n n' : ℕ} (h : g3_Ord m w₀ x n) (h' : g3_Ord m w₀ x' n') :
    g3_Ord m w₀ (x * x') (n + n') := by
  obtain ⟨u, y, g, hu, e⟩ := h
  obtain ⟨u', y', g', hu', e'⟩ := h'
  refine ⟨u * u', y * y', g * (g3_FZ ^ n' * y') + (g3_FZ ^ n * y) * g' + g3_fc m * g * g',
    by rw [map_mul]; exact mul_ne_zero hu hu', ?_⟩
  rw [pow_add]
  linear_combination (u' * x') * e + (g3_FZ ^ n * y + g3_fc m * g) * e'

lemma g3_Ord_zero (x : ℂ[X][X]) : g3_Ord m w₀ x 0 :=
  ⟨1, x, 0, by simp, by ring⟩

lemma g3_Ord_Z : g3_Ord m w₀ g3_FZ 1 := ⟨1, 1, 0, by simp, by ring⟩

lemma g3_Ord.neg {x : ℂ[X][X]} {n : ℕ} (h : g3_Ord m w₀ x n) : g3_Ord m w₀ (-x) n := by
  obtain ⟨u, y, g, hu, e⟩ := h
  exact ⟨u, -y, -g, hu, by linear_combination -e⟩

lemma g3_Ord.sub {x x' : ℂ[X][X]} {n : ℕ} (h : g3_Ord m w₀ x n) (h' : g3_Ord m w₀ x' n) :
    g3_Ord m w₀ (x - x') n := by
  rw [sub_eq_add_neg]; exact h.add h'.neg

lemma g3_Ord.mul_left {x : ℂ[X][X]} {n : ℕ} (a : ℂ[X][X]) (h : g3_Ord m w₀ x n) :
    g3_Ord m w₀ (a * x) n := by
  simpa using (g3_Ord_zero (m := m) (w₀ := w₀) a).mul h

lemma g3_Ord.pow {x : ℂ[X][X]} {n : ℕ} (h : g3_Ord m w₀ x n) (k : ℕ) :
    g3_Ord m w₀ (x ^ k) (k * n) := by
  induction k with
  | zero => simpa using g3_Ord_zero (m := m) (w₀ := w₀) 1
  | succ k ih => rw [pow_succ, add_mul, one_mul]; exact ih.mul h

lemma g3_Ord.prod {ι : Type*} (s : Finset ι) (x : ι → ℂ[X][X]) (n : ι → ℕ)
    (h : ∀ i ∈ s, g3_Ord m w₀ (x i) (n i)) : g3_Ord m w₀ (∏ i ∈ s, x i) (∑ i ∈ s, n i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using g3_Ord_zero (m := m) (w₀ := w₀) 1
  | insert a s ha ih =>
    rw [prod_insert ha, sum_insert ha]
    exact (h a (mem_insert_self a s)).mul (ih fun i hi ↦ h i (mem_insert_of_mem hi))

lemma g3_Ord.sum {ι : Type*} (s : Finset ι) (x : ι → ℂ[X][X]) {n : ℕ}
    (h : ∀ i ∈ s, g3_Ord m w₀ (x i) n) : g3_Ord m w₀ (∑ i ∈ s, x i) n := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨1, 0, 0, by simp, by simp⟩
  | insert a s ha ih =>
    rw [sum_insert ha]
    exact (h a (mem_insert_self a s)).add (ih fun i hi ↦ h i (mem_insert_of_mem hi))

/-- Congruence modulo `f` preserves the order. -/
lemma g3_Ord.of_dvd {x x' : ℂ[X][X]} {n : ℕ} (h : g3_Ord m w₀ x n) (hd : g3_fc m ∣ x' - x) :
    g3_Ord m w₀ x' n := by
  obtain ⟨u, y, g, hu, e⟩ := h
  obtain ⟨d, hd⟩ := hd
  exact ⟨u, y, g + u * d, hu, by linear_combination e + u * hd⟩

/-- Cancelling a factor that does not vanish at the point. -/
lemma g3_Ord.of_mul_unit {a x : ℂ[X][X]} {n : ℕ} (ha : g3_ev 0 w₀ a ≠ 0)
    (h : g3_Ord m w₀ (a * x) n) : g3_Ord m w₀ x n := by
  obtain ⟨u, y, g, hu, e⟩ := h
  exact ⟨u * a, y, g, by rw [map_mul]; exact mul_ne_zero hu ha, by rw [mul_assoc]; exact e⟩

lemma g3_ev_eq (z w : ℂ) (x : ℂ[X][X]) : g3_ev z w x = (x.eval (C w)).eval z := by
  induction x using Polynomial.induction_on' with
  | add p q hp hq => simp only [map_add, eval_add, hp, hq]
  | monomial n a => simp [eval_monomial]

/-- Every `x` differs from its value at `(0, w₀)` by order `≥ 1`, if `w₀^m = 1`. -/
lemma g3_Ord_sub_val (hm : 0 < m) (hw : w₀ ^ m = 1) (x : ℂ[X][X]) :
    g3_Ord m w₀ (x - C (C (g3_ev 0 w₀ x))) 1 := by
  -- `x − x(z, w₀) = (w − w₀) y₁`, `x(z, w₀) − x(0, w₀) = z y₂`
  obtain ⟨y₁, h₁⟩ := X_sub_C_dvd_sub_C_eval (a := C w₀) (p := x)
  obtain ⟨y₂, h₂⟩ := X_dvd_sub_C (p := x.eval (C w₀))
  have hw0 : w₀ ≠ 0 := by rintro rfl; rw [zero_pow hm.ne'] at hw; exact zero_ne_one hw
  -- `w − w₀` has order `≥ 1`: `(w − w₀) Σ w^{m−1−i} w₀^i = w^m − 1 = z^m + f`
  have hW : g3_Ord m w₀ (X - C (C w₀)) 1 := by
    refine ⟨∑ i ∈ range m, X ^ i * C (C w₀) ^ (m - 1 - i), g3_FZ ^ (m - 1), 1, ?_, ?_⟩
    · simp only [map_sum, map_mul, map_pow, g3_ev_X, g3_ev_CC]
      rw [sum_congr rfl fun i hi ↦ by
        rw [← pow_add, Nat.add_sub_cancel' (by have := mem_range.1 hi; omega)]]
      rw [sum_const, card_range, nsmul_eq_mul]
      exact mul_ne_zero (by exact_mod_cast hm.ne') (pow_ne_zero _ hw0)
    · have hg := (Commute.all (X : ℂ[X][X]) (C (C w₀))).geom_sum₂_mul m
      have e : C (C w₀) ^ m = (1 : ℂ[X][X]) := by rw [← map_pow, ← map_pow, hw, map_one, map_one]
      rw [e] at hg
      rw [hg, ← pow_add, Nat.add_sub_cancel' hm, g3_fc, g3_FZ, C_add, C_1, C_pow]
      ring
  have hv : g3_ev 0 w₀ x = (x.eval (C w₀)).coeff 0 := by
    rw [coeff_zero_eq_eval_zero, g3_ev_eq]
  have e : x - C (C (g3_ev 0 w₀ x)) = (X - C (C w₀)) * y₁ + g3_FZ * C y₂ := by
    rw [hv, ← h₁, g3_FZ, ← C_mul, ← h₂, C_sub]; ring
  rw [e]
  have h2 := (g3_Ord_Z (m := m) (w₀ := w₀)).mul_left (C y₂)
  rw [mul_comm] at h2
  have h1 := hW.mul_left y₁
  rw [mul_comm] at h1
  exact h1.add h2

lemma g3_Z_not_dvd_fc (hm : 0 < m) : ¬ g3_FZ ∣ g3_fc m := by
  rintro ⟨d, hd⟩
  have := congrArg (g3_ev 0 0) hd
  rw [g3_ev_fc, map_mul, g3_ev_FZ, zero_mul] at this
  simp [zero_pow hm.ne'] at this

/-- **Extraction.** A polynomial `p(z)` of order `≥ n` at `(0, w₀)` is divisible by `zⁿ`. -/
lemma g3_Ord.dvd (hm : 0 < m) (hw : w₀ ^ m = 1) {p : ℂ[X]} {n : ℕ} (h : g3_Ord m w₀ (C p) n) :
    X ^ n ∣ p := by
  induction n with
  | zero => simp
  | succ n ih =>
    obtain ⟨p', rfl⟩ := ih (h.mono (Nat.le_succ n))
    obtain ⟨u, y, g, hu, e⟩ := h
    have hZ : Prime g3_FZ := prime_C_iff.2 prime_X
    have e' : g3_FZ ^ n * (u * C p' - g3_FZ * y) = g3_fc m * g := by
      rw [C_mul, C_pow] at e; rw [pow_succ] at e; linear_combination e
    obtain ⟨g', rfl⟩ := hZ.pow_dvd_of_dvd_mul_left n (g3_Z_not_dvd_fc hm) ⟨_, e'.symm⟩
    have e'' : u * C p' - g3_FZ * y = g3_fc m * g' := by
      have hZn : g3_FZ ^ n ≠ 0 := pow_ne_zero _ hZ.ne_zero
      apply mul_left_cancel₀ hZn
      rw [e']; ring
    have := congrArg (g3_ev 0 w₀) e''
    rw [map_sub, map_mul, map_mul, map_mul, g3_ev_C, g3_ev_FZ, g3_ev_fc, hw, zero_pow hm.ne',
      add_zero, sub_self, zero_mul, zero_mul, sub_zero] at this
    have hp : p'.coeff 0 = 0 := by
      rw [coeff_zero_eq_eval_zero]; exact (mul_eq_zero.1 this).resolve_left hu
    obtain ⟨p'', rfl⟩ := X_dvd_iff.2 hp
    exact ⟨p'', by ring⟩

/-- `Π_{k<m} (1 − q^k X) = 1 − X^m` in `ℂ[X]`. -/
lemma g3_prod_one_sub_X (hm : 0 < m) (hq : IsPrimitiveRoot q m) :
    ∏ k ∈ range m, (1 - C (q ^ k) * X) = (1 - X ^ m : ℂ[X]) := by
  apply Polynomial.funext; intro x
  have := g3_poch_root hm hq x
  simp only [qPochhammer] at this
  simp only [eval_prod, eval_sub, eval_one, eval_mul, eval_C, eval_X, eval_pow]
  rw [← this]; exact prod_congr rfl fun k _ ↦ by ring

/-- `1 − c w` has order `≥ m` at `(0, w₀)` if `c w₀ = 1` and `c^m = 1`: on the curve
`1 − w^m = −z^m`. -/
lemma g3_Ord_one_sub (hm : 0 < m) (hq : IsPrimitiveRoot q m) {c : ℂ} (hc : c * w₀ = 1)
    (hcm : c ^ m = 1) : g3_Ord m w₀ (1 - C (C c) * X) m := by
  set φ : ℂ[X] →+* ℂ[X][X] := eval₂RingHom (C.comp C) (C (C c) * X)
  have h := congrArg φ (g3_prod_one_sub_X hm hq)
  simp only [φ, map_prod, map_sub, map_one, map_mul, coe_eval₂RingHom, eval₂_C, eval₂_X,
    eval₂_X_pow, RingHom.coe_comp, Function.comp_apply] at h
  obtain ⟨k, rfl⟩ : ∃ k, m = k + 1 := ⟨m - 1, by omega⟩
  rw [prod_range_succ'] at h
  refine ⟨∏ i ∈ range k, (1 - C (C (q ^ (i + 1))) * (C (C c) * X)), -1, -1, ?_, ?_⟩
  · simp only [map_prod, map_sub, map_one, map_mul, g3_ev_CC, g3_ev_X]
    refine prod_ne_zero_iff.2 fun i hi ↦ ?_
    rw [hc, mul_one, sub_ne_zero]
    exact fun h ↦ hq.pow_ne_one_of_pos_of_lt (Nat.succ_ne_zero i)
      (by have := mem_range.1 hi; omega) h.symm
  · have e : (C (C c) * X : ℂ[X][X]) ^ (k + 1) = X ^ (k + 1) := by
      rw [mul_pow, ← map_pow, ← map_pow, hcm, map_one, map_one, one_mul]
    rw [pow_zero, map_one, map_one, one_mul, e] at h
    rw [h, g3_fc, g3_FZ, C_add, C_1, C_pow]; ring

/-! ### Step 1: invariance under `(x₁, x₂) ↦ (qx₁, qx₂)` on the curve -/

/-- `P_m(x₁, x₂) = Π_{i<m} (1 − x₁q^i)^i (1 − x₂q^{i+1})^{i+1}`. -/
def g3_P2 (m : ℕ) (q x₁ x₂ : ℂ) : ℂ :=
  ∏ i ∈ range m, (1 - x₁ * q ^ i) ^ i * (1 - x₂ * q ^ (i + 1)) ^ (i + 1)

/-- `C_m(q) = Π_{i<m} (1 − q^i)^i (−q^{i+1})^{i+1}`; `g3_Cm_eq` gives the addendum's form. -/
def g3_Cm (m : ℕ) (q : ℂ) : ℂ := ∏ i ∈ range m, (1 - q ^ i) ^ i * (-q ^ (i + 1)) ^ (i + 1)

/-- `Π_{i<m} a_{i+1}^{i+1} = (Π_{j<m} a_j^j) a_m^m`. -/
lemma g3_prod_shift_pow (a : ℕ → ℂ) (m : ℕ) :
    ∏ i ∈ range m, a (i + 1) ^ (i + 1) = (∏ j ∈ range m, a j ^ j) * a m ^ m := by
  rw [← prod_range_succ (fun j ↦ a j ^ j), prod_range_succ' (fun j ↦ a j ^ j), pow_zero,
    mul_one]

lemma g3_T2_shift (hm : 0 < m) (hq : IsPrimitiveRoot q m) {x₁ x₂ : ℂ}
    (hC : (1 - x₁ ^ m) * (1 - x₂ ^ m) = 1) :
    q * ((1 - x₁) * (1 - q * x₂)) * g3_T2 m q (q * x₁) (q * x₂) = g3_T2 m q x₁ x₂ := by
  set c : ℕ → ℂ := fun r ↦ q ^ r * (x₁; q)_r * (q * x₂; q)_r
  have hc : ∀ r, q * ((1 - x₁) * (1 - q * x₂)) * (q ^ r * (q * x₁; q)_r * (q * (q * x₂); q)_r) =
      c (r + 1) := fun r ↦ by
    simp only [c, qPochhammer_succ]
    rw [mul_comm x₁ q, mul_comm (q * x₂) q]; ring
  have hcm : c m = c 0 := by
    simp only [c, pow_zero, qPochhammer_zero, hq.pow_eq_one, one_mul, mul_one]
    rw [g3_Δ2_eq hm hq, g3_Δ2, hC]
  rw [g3_T2, mul_sum, sum_congr rfl fun r _ ↦ hc r, g3_T2]
  have := sum_range_succ c m
  rw [sum_range_succ', hcm] at this
  exact add_right_cancel this

lemma g3_P2_shift (hm : 0 < m) (hq : IsPrimitiveRoot q m) {x₁ x₂ : ℂ}
    (hC : (1 - x₁ ^ m) * (1 - x₂ ^ m) = 1) :
    g3_P2 m q (q * x₁) (q * x₂) = (1 - x₁) ^ m * (1 - q * x₂) ^ m * g3_P2 m q x₁ x₂ := by
  have hq0 : q ≠ 0 := hq.ne_zero hm.ne'
  set a : ℕ → ℂ := fun j ↦ 1 - x₁ * q ^ j
  set b : ℕ → ℂ := fun j ↦ 1 - x₂ * q ^ j
  -- the two factors of `P`
  have hP : ∀ y₁ y₂ : ℂ, g3_P2 m q y₁ y₂ = (∏ i ∈ range m, (1 - y₁ * q ^ i) ^ i) *
      ∏ i ∈ range m, (1 - y₂ * q ^ (i + 1)) ^ (i + 1) := fun _ _ ↦ prod_mul_distrib
  have ha1 : ∏ i ∈ range m, a (i + 1) = 1 - x₁ ^ m := by
    have := g3_poch_root hm hq (x₁ * q)
    simp only [qPochhammer] at this
    rw [mul_pow, hq.pow_eq_one, mul_one] at this
    rw [← this]; exact prod_congr rfl fun i _ ↦ by simp only [a]; ring
  have hb1 : ∏ i ∈ range m, b (i + 1) = 1 - x₂ ^ m := by
    have := g3_poch_root hm hq (x₂ * q)
    simp only [qPochhammer] at this
    rw [mul_pow, hq.pow_eq_one, mul_one] at this
    rw [← this]; exact prod_congr rfl fun i _ ↦ by simp only [b]; ring
  -- `x₁`-part: `S₁ (1 − x₁^m) = (1 − x₁)^m O₁`
  have h1 : (∏ i ∈ range m, (1 - q * x₁ * q ^ i) ^ i) * (1 - x₁ ^ m) =
      (1 - x₁) ^ m * ∏ i ∈ range m, (1 - x₁ * q ^ i) ^ i := by
    have L := g3_prod_shift_pow a m
    rw [← ha1, ← prod_mul_distrib]
    simp only [a, hq.pow_eq_one, mul_one] at L
    rw [mul_comm ((1 - x₁) ^ m), ← L]
    exact prod_congr rfl fun i _ ↦ by rw [pow_succ]; ring
  -- `x₂`-part: `S₂ (1 − x₂^m) = (1 − qx₂)^m O₂`
  have h2 : (∏ i ∈ range m, (1 - q * x₂ * q ^ (i + 1)) ^ (i + 1)) * (1 - x₂ ^ m) =
      (1 - q * x₂) ^ m * ∏ i ∈ range m, (1 - x₂ * q ^ (i + 1)) ^ (i + 1) := by
    have Lc := g3_prod_shift_pow (fun j ↦ b (j + 1)) m
    have Lb : ∏ i ∈ range m, b (i + 1) ^ (i + 1) =
        (∏ j ∈ range m, b (j + 1) ^ j) * ∏ i ∈ range m, b (i + 1) := by
      rw [← prod_mul_distrib]; exact prod_congr rfl fun i _ ↦ pow_succ _ _
    have e1 : ∏ i ∈ range m, (1 - q * x₂ * q ^ (i + 1)) ^ (i + 1) =
        ∏ i ∈ range m, b (i + 1 + 1) ^ (i + 1) :=
      prod_congr rfl fun i _ ↦ by simp only [b]; ring
    have e2 : b (m + 1) = 1 - q * x₂ := by
      simp only [b]; rw [pow_succ, hq.pow_eq_one]; ring
    rw [e1, Lc, e2, ← hb1, mul_assoc, mul_comm ((1 - q * x₂) ^ m), ← mul_assoc, ← Lb]
    rw [mul_comm]
  have hx1 : 1 - x₁ ^ m ≠ 0 := left_ne_zero_of_mul_eq_one hC
  have hx2 : 1 - x₂ ^ m ≠ 0 := right_ne_zero_of_mul_eq_one hC
  rw [hP, hP]
  apply mul_right_cancel₀ (mul_ne_zero hx1 hx2)
  have : (∏ i ∈ range m, (1 - q * x₁ * q ^ i) ^ i) *
      (∏ i ∈ range m, (1 - q * x₂ * q ^ (i + 1)) ^ (i + 1)) * ((1 - x₁ ^ m) * (1 - x₂ ^ m)) =
      ((∏ i ∈ range m, (1 - q * x₁ * q ^ i) ^ i) * (1 - x₁ ^ m)) *
      ((∏ i ∈ range m, (1 - q * x₂ * q ^ (i + 1)) ^ (i + 1)) * (1 - x₂ ^ m)) := by ring
  rw [this, h1, h2, hC]
  ring

/-- `N = T_m^m P_m` is invariant under the diagonal shift on the curve. -/
lemma g3_TP_shift (hm : 0 < m) (hq : IsPrimitiveRoot q m) {x₁ x₂ : ℂ}
    (hC : (1 - x₁ ^ m) * (1 - x₂ ^ m) = 1) :
    g3_T2 m q (q * x₁) (q * x₂) ^ m * g3_P2 m q (q * x₁) (q * x₂) =
      g3_T2 m q x₁ x₂ ^ m * g3_P2 m q x₁ x₂ := by
  rw [← g3_T2_shift hm hq hC, g3_P2_shift hm hq hC, mul_pow, mul_pow, hq.pow_eq_one, mul_pow]
  ring

/-! ### Step 2.1: `T_m` has no monomials of total degree `≤ m − 2` -/

/-- `E_a(Y) = Π_{i<a} (q^i − Y)/(q^{i+1} − 1)`: the coefficient of `x^a` in `(x; q)_r` is
`E_a(q^r)`. -/
def g3_Ef (q : ℂ) (a : ℕ) (Y : ℂ) : ℂ := ∏ i ∈ range a, (q ^ i - Y) / (q ^ (i + 1) - 1)

lemma g3_Ef_succ (q : ℂ) (a : ℕ) (Y : ℂ) :
    g3_Ef q (a + 1) Y = g3_Ef q a Y * ((q ^ a - Y) / (q ^ (a + 1) - 1)) := prod_range_succ _ _

/-- The `q`-Pascal rule `E_{a+1}(qY) = E_{a+1}(Y) − Y E_a(Y)`. -/
lemma g3_Ef_q (hq : IsPrimitiveRoot q m) (a : ℕ) (ha : a + 1 < m) (Y : ℂ) :
    g3_Ef q (a + 1) (q * Y) = g3_Ef q (a + 1) Y - Y * g3_Ef q a Y := by
  have hne : ∀ k, 0 < k → k < m → q ^ k - 1 ≠ 0 := fun k hk hkm ↦
    sub_ne_zero.2 (hq.pow_ne_one_of_pos_of_lt hk.ne' hkm)
  induction a with
  | zero =>
    simp only [g3_Ef, prod_range_one, prod_range_zero, pow_zero, zero_add, pow_one]
    have := hne 1 one_pos ha; rw [pow_one] at this
    field_simp; ring
  | succ a ih =>
    have ih := ih (by omega)
    have h1 := hne (a + 1) (by omega) (by omega)
    have h2 := hne (a + 2) (by omega) (by omega)
    rw [g3_Ef_succ, ih, g3_Ef_succ q (a + 1), g3_Ef_succ q a]
    field_simp
    ring

/-- `(x; q)_r` as a polynomial. -/
def g3_pp (q : ℂ) (r : ℕ) : ℂ[X] := ∏ i ∈ range r, (1 - C (q ^ i) * X)

lemma g3_pp_eval (q : ℂ) (r : ℕ) (x : ℂ) : (g3_pp q r).eval x = (x; q)_r := by
  simp only [g3_pp, eval_prod, eval_sub, eval_one, eval_mul, eval_C, eval_X, qPochhammer]
  exact prod_congr rfl fun i _ ↦ by ring

lemma g3_pp_natDegree (q : ℂ) (r : ℕ) : (g3_pp q r).natDegree ≤ r := by
  refine (natDegree_prod_le _ _).trans ?_
  calc _ ≤ ∑ i ∈ range r, 1 := sum_le_sum fun i _ ↦
        (natDegree_sub_le _ _).trans (max_le (by simp) ((natDegree_C_mul_le _ _).trans (by simp)))
    _ = r := by simp

lemma g3_pp_coeff (hq : IsPrimitiveRoot q m) (r : ℕ) {a : ℕ} (ha : a < m) :
    (g3_pp q r).coeff a = g3_Ef q a (q ^ r) := by
  induction r generalizing a with
  | zero =>
    simp only [g3_pp, range_zero, prod_empty, pow_zero, coeff_one]
    rcases a with _ | a
    · simp [g3_Ef]
    · rw [ite_eq_right_iff.2 fun h ↦ absurd h (by omega), g3_Ef,
        prod_range_succ', pow_zero, sub_self, zero_div,
        mul_zero]
  | succ r ih =>
    have e : g3_pp q (r + 1) = g3_pp q r - C (q ^ r) * (g3_pp q r * X) := by
      rw [g3_pp, prod_range_succ, ← g3_pp]; ring
    rw [e, coeff_sub, coeff_C_mul]
    rcases a with _ | a
    · simp [ih ha, g3_Ef]
    · rw [coeff_mul_X, ih ha, ih (by omega), pow_succ, mul_comm _ q, g3_Ef_q hq a ha]

lemma g3_poch_sum (hq : IsPrimitiveRoot q m) {r : ℕ} (hr : r < m) (x : ℂ) :
    (x; q)_r = ∑ a ∈ range m, g3_Ef q a (q ^ r) * x ^ a := by
  rw [← g3_pp_eval, eval_eq_sum_range' (lt_of_le_of_lt (g3_pp_natDegree q r) hr)]
  exact sum_congr rfl fun a ha ↦ by rw [g3_pp_coeff hq r (mem_range.1 ha)]

/-- The coefficient of `x₁^a x₂^b` in `T_m`. -/
def g3_tc (m : ℕ) (q : ℂ) (a b : ℕ) : ℂ :=
  q ^ b * ∑ r ∈ range m, q ^ r * g3_Ef q a (q ^ r) * g3_Ef q b (q ^ r)

lemma g3_T2_sum (hq : IsPrimitiveRoot q m) (x₁ x₂ : ℂ) :
    g3_T2 m q x₁ x₂ = ∑ a ∈ range m, ∑ b ∈ range m, g3_tc m q a b * x₁ ^ a * x₂ ^ b := by
  have h : ∀ r ∈ range m, q ^ r * (x₁; q)_r * (q * x₂; q)_r = ∑ a ∈ range m, ∑ b ∈ range m,
      q ^ b * (q ^ r * g3_Ef q a (q ^ r) * g3_Ef q b (q ^ r)) * x₁ ^ a * x₂ ^ b := by
    intro r hr
    rw [g3_poch_sum hq (mem_range.1 hr), g3_poch_sum hq (mem_range.1 hr), mul_assoc,
      sum_mul_sum, mul_sum]
    refine sum_congr rfl fun a _ ↦ ?_
    rw [mul_sum]
    refine sum_congr rfl fun b _ ↦ ?_
    rw [mul_pow]; ring
  rw [g3_T2, sum_congr rfl h, sum_comm]
  refine sum_congr rfl fun a _ ↦ ?_
  rw [sum_comm]
  refine sum_congr rfl fun b _ ↦ ?_
  simp only [g3_tc, mul_sum, sum_mul]

/-- `E_a` as a polynomial. -/
def g3_EP (q : ℂ) (a : ℕ) : ℂ[X] :=
  ∏ i ∈ range a, (C ((q ^ (i + 1) - 1)⁻¹) * (C (q ^ i) - X))

lemma g3_EP_eval (q : ℂ) (a : ℕ) (Y : ℂ) : (g3_EP q a).eval Y = g3_Ef q a Y := by
  simp only [g3_EP, g3_Ef, eval_prod, eval_mul, eval_C, eval_sub, eval_X]
  exact prod_congr rfl fun i _ ↦ by rw [div_eq_inv_mul]

lemma g3_EP_natDegree (q : ℂ) (a : ℕ) : (g3_EP q a).natDegree ≤ a := by
  refine (natDegree_prod_le _ _).trans ?_
  calc _ ≤ ∑ i ∈ range a, 1 := sum_le_sum fun i _ ↦
        (natDegree_C_mul_le _ _).trans ((natDegree_sub_le _ _).trans (max_le (by simp) (by simp)))
    _ = a := by simp

/-- **Step 2.1**: `t_{ab} = 0` for `a + b ≤ m − 2`. -/
lemma g3_tc_zero (hq : IsPrimitiveRoot q m) {a b : ℕ} (hab : a + b + 2 ≤ m) :
    g3_tc m q a b = 0 := by
  set R : ℂ[X] := X * g3_EP q a * g3_EP q b
  have hR : R.natDegree < m := by
    have h1 : (X * g3_EP q a).natDegree ≤ 1 + a :=
      natDegree_mul_le.trans (add_le_add natDegree_X_le (g3_EP_natDegree q a))
    have h2 : R.natDegree ≤ (X * g3_EP q a).natDegree + (g3_EP q b).natDegree :=
      natDegree_mul_le
    have := g3_EP_natDegree q b; omega
  have e : ∀ r, q ^ r * g3_Ef q a (q ^ r) * g3_Ef q b (q ^ r) = R.eval (q ^ r) := fun r ↦ by
    simp [R, g3_EP_eval]
  rw [g3_tc, sum_congr rfl fun r _ ↦ e r]
  simp only [eval_eq_sum_range' hR]
  rw [sum_comm, sum_eq_zero, mul_zero]
  intro i hi
  rcases i with _ | i
  · simp [R, mul_assoc]
  · rw [← mul_sum]
    have hqi : q ^ (i + 1) ≠ 1 := hq.pow_ne_one_of_pos_of_lt (Nat.succ_ne_zero i) (mem_range.1 hi)
    rw [sum_congr rfl fun r _ ↦ by rw [← pow_mul, mul_comm, pow_mul], geom_sum_eq hqi,
      ← pow_mul, mul_comm (i + 1) m, pow_mul, hq.pow_eq_one, one_pow, sub_self, zero_div,
      mul_zero]

/-! ### The polynomials in `ℂ[z][w]` and their values -/

/-- `Ť(z, w) = Σ_{a+b ≥ m−1} t_{ab} w^{a+b−(m−1)} z^{m−1−b}`, so that
`w^{m−1} Ť = z^{m−1} T_m(w, w/z)` (Step 2.1). -/
def g3_Tc (m : ℕ) (q : ℂ) : ℂ[X][X] :=
  ∑ a ∈ range m, ∑ b ∈ range m, if m - 1 ≤ a + b then
    C (C (g3_tc m q a b)) * X ^ (a + b - (m - 1)) * g3_FZ ^ (m - 1 - b) else 0

/-- `z^{m−1} T_m(w, w/z)` in product form. -/
def g3_TT (m : ℕ) (q : ℂ) : ℂ[X][X] :=
  ∑ r ∈ range m, C (C (q ^ r)) * (∏ i ∈ range r, (1 - C (C (q ^ i)) * X)) *
    g3_FZ ^ (m - 1 - r) * ∏ i ∈ range r, (g3_FZ - C (C (q ^ (i + 1))) * X)

/-- `z^β P_m(w, w/z)`, `β = Σ_{i<m} (i + 1)`. -/
def g3_Ph (m : ℕ) (q : ℂ) : ℂ[X][X] :=
  ∏ i ∈ range m, (1 - C (C (q ^ i)) * X) ^ i * (g3_FZ - C (C (q ^ (i + 1))) * X) ^ (i + 1)

/-- `F = Ť^m Ph − C_m z^{m(m−1)}`; on the curve `F = z^{m(m−1)} (Φ − C_m)`. -/
def g3_F (m : ℕ) (q : ℂ) : ℂ[X][X] :=
  g3_Tc m q ^ m * g3_Ph m q - C (C (g3_Cm m q)) * g3_FZ ^ (m * (m - 1))

/-- In the chart `s = x₂/x₁`, `x = x₂`: `s^{m−1} T_m(x/s, x)`. -/
def g3_Tb (m : ℕ) (q : ℂ) : ℂ[X][X] :=
  ∑ r ∈ range m, C (C (q ^ r)) * (∏ i ∈ range r, (g3_FZ - C (C (q ^ i)) * X)) *
    g3_FZ ^ (m - 1 - r) * ∏ i ∈ range r, (1 - C (C (q ^ (i + 1))) * X)

/-- `G = s^{m(m−1)+γ} N(x/s, x)`, `γ = Σ_{i<m} i`. -/
def g3_Gf (m : ℕ) (q : ℂ) : ℂ[X][X] :=
  g3_Tb m q ^ m * (∏ i ∈ range m, (g3_FZ - C (C (q ^ i)) * X) ^ i) *
    ∏ i ∈ range m, (1 - C (C (q ^ (i + 1))) * X) ^ (i + 1)

lemma g3_Tc_ev (hm : 0 < m) (hq : IsPrimitiveRoot q m) {z : ℂ} (hz : z ≠ 0) (w : ℂ) :
    g3_ev z w (g3_Tc m q) * w ^ (m - 1) = z ^ (m - 1) * g3_T2 m q w (w / z) := by
  rw [g3_T2_sum hq, g3_Tc, map_sum, sum_mul, mul_sum]
  refine sum_congr rfl fun a ha ↦ ?_
  rw [map_sum, sum_mul, mul_sum]
  refine sum_congr rfl fun b hb ↦ ?_
  have hb' := mem_range.1 hb
  split_ifs with h
  · simp only [map_mul, map_pow, g3_ev_CC, g3_ev_X, g3_ev_FZ]
    have e1 : w ^ (a + b - (m - 1)) * w ^ (m - 1) = w ^ a * w ^ b := by
      rw [← pow_add, ← pow_add, Nat.sub_add_cancel h]
    have e2 : z ^ (m - 1) = z ^ (m - 1 - b) * z ^ b := by
      rw [← pow_add, Nat.sub_add_cancel (by omega)]
    have hzb : z ^ b ≠ 0 := pow_ne_zero _ hz
    rw [e2, div_pow, show z ^ (m - 1 - b) * z ^ b * (g3_tc m q a b * w ^ a * (w ^ b / z ^ b)) =
      z ^ (m - 1 - b) * g3_tc m q a b * (w ^ a * w ^ b) by field_simp]
    linear_combination (g3_tc m q a b * z ^ (m - 1 - b)) * e1
  · rw [g3_tc_zero hq (by omega)]; simp

lemma g3_TT_ev {z : ℂ} (hz : z ≠ 0) (w : ℂ) :
    g3_ev z w (g3_TT m q) = z ^ (m - 1) * g3_T2 m q w (w / z) := by
  rw [g3_TT, g3_T2, map_sum, mul_sum]
  refine sum_congr rfl fun r hr ↦ ?_
  have hr' := mem_range.1 hr
  simp only [map_mul, map_pow, map_prod, map_sub, map_one, g3_ev_CC, g3_ev_X, g3_ev_FZ,
    qPochhammer]
  have e : z ^ (m - 1) = z ^ (m - 1 - r) * z ^ r := by rw [← pow_add, Nat.sub_add_cancel (by omega)]
  have hc : z ^ r = ∏ _i ∈ range r, z := by simp
  rw [e, hc]
  have : ∀ i ∈ range r, z - q ^ (i + 1) * w = z * (1 - q * (w / z) * q ^ i) := fun i _ ↦ by
    field_simp; ring
  rw [prod_congr rfl this, prod_mul_distrib]
  have : ∀ i ∈ range r, 1 - q ^ i * w = 1 - w * q ^ i := fun i _ ↦ by ring
  rw [prod_congr rfl this]
  ring

lemma g3_sum_range_succ_id (m : ℕ) : ∑ i ∈ range m, (i + 1) + ∑ i ∈ range m, i = m * m := by
  induction m with
  | zero => simp
  | succ m ih => rw [sum_range_succ, sum_range_succ]; nlinarith

lemma g3_Ph_ev {z : ℂ} (hz : z ≠ 0) (w : ℂ) :
    g3_ev z w (g3_Ph m q) = z ^ (∑ i ∈ range m, (i + 1)) * g3_P2 m q w (w / z) := by
  simp only [g3_Ph, g3_P2, map_prod, map_mul, map_pow, map_sub, map_one, g3_ev_CC, g3_ev_X,
    g3_ev_FZ]
  rw [← prod_pow_eq_pow_sum, ← prod_mul_distrib]
  refine prod_congr rfl fun i _ ↦ ?_
  have : z - q ^ (i + 1) * w = z * (1 - w / z * q ^ (i + 1)) := by field_simp
  rw [this, mul_pow]; ring

lemma g3_Tb_ev {s : ℂ} (hs : s ≠ 0) (x : ℂ) :
    g3_ev s x (g3_Tb m q) = s ^ (m - 1) * g3_T2 m q (x / s) x := by
  rw [g3_Tb, g3_T2, map_sum, mul_sum]
  refine sum_congr rfl fun r hr ↦ ?_
  have hr' := mem_range.1 hr
  simp only [map_mul, map_pow, map_prod, map_sub, map_one, g3_ev_CC, g3_ev_X, g3_ev_FZ,
    qPochhammer]
  have e : s ^ (m - 1) = s ^ (m - 1 - r) * s ^ r := by rw [← pow_add, Nat.sub_add_cancel (by omega)]
  have hc : s ^ r = ∏ _i ∈ range r, s := by simp
  rw [e, hc]
  have : ∀ i ∈ range r, s - q ^ i * x = s * (1 - x / s * q ^ i) := fun i _ ↦ by
    field_simp
  rw [prod_congr rfl this, prod_mul_distrib]
  have : ∀ i ∈ range r, 1 - q ^ (i + 1) * x = 1 - q * x * q ^ i := fun i _ ↦ by ring
  rw [prod_congr rfl this]
  ring

lemma g3_Gf_ev {s : ℂ} (hs : s ≠ 0) (x : ℂ) :
    g3_ev s x (g3_Gf m q) = s ^ (m * (m - 1) + ∑ i ∈ range m, i) *
      (g3_T2 m q (x / s) x ^ m * g3_P2 m q (x / s) x) := by
  rw [g3_Gf, map_mul, map_mul, map_pow, g3_Tb_ev hs]
  simp only [map_prod, map_sub, map_one, map_mul, map_pow, g3_ev_CC, g3_ev_X, g3_ev_FZ]
  rw [g3_P2, prod_mul_distrib, pow_add, ← prod_pow_eq_pow_sum]
  have : ∀ i ∈ range m, (s - q ^ i * x) ^ i = s ^ i * (1 - x / s * q ^ i) ^ i := fun i _ ↦ by
    rw [← mul_pow]; congr 1; field_simp
  rw [prod_congr rfl this, prod_mul_distrib]
  have h2 : ∏ i ∈ range m, (1 - q ^ (i + 1) * x) ^ (i + 1) =
      ∏ i ∈ range m, (1 - x * q ^ (i + 1)) ^ (i + 1) :=
    prod_congr rfl fun i _ ↦ by ring
  rw [h2, mul_pow, ← pow_mul, mul_comm (m - 1) m]
  ring

lemma g3_F_ev (hm : 0 < m) (hq : IsPrimitiveRoot q m) {z : ℂ} (hz : z ≠ 0) (w : ℂ) :
    g3_ev z w (g3_F m q) * w ^ (m * (m - 1)) = z ^ (m * (m - 1)) *
      (z ^ (∑ i ∈ range m, (i + 1)) * (g3_T2 m q w (w / z) ^ m * g3_P2 m q w (w / z)) -
        g3_Cm m q * w ^ (m * (m - 1))) := by
  have hT := g3_Tc_ev hm hq hz w
  rw [g3_F, map_sub, map_mul, map_pow, g3_Ph_ev hz, map_mul, g3_ev_CC, map_pow, g3_ev_FZ]
  have e : g3_ev z w (g3_Tc m q) ^ m * w ^ (m * (m - 1)) =
      z ^ (m * (m - 1)) * g3_T2 m q w (w / z) ^ m := by
    rw [mul_comm m (m - 1), pow_mul, pow_mul, ← mul_pow, hT, mul_pow]
  linear_combination (z ^ (∑ i ∈ range m, (i + 1)) * g3_P2 m q w (w / z)) * e

/-- A point of the curve `w^m = 1 + z^m`, `z ≠ 0`, gives the point `(w, w/z)` of
`(1 − x₁^m)(1 − x₂^m) = 1`. -/
lemma g3_curve_of {z w : ℂ} (hz : z ≠ 0) (hw : w ^ m = 1 + z ^ m) :
    (1 - w ^ m) * (1 - (w / z) ^ m) = 1 := by
  have hzm : z ^ m ≠ 0 := pow_ne_zero _ hz
  rw [div_pow, hw]; field_simp; ring

/-- Invariance of `F` under `w ↦ qw` on the curve. -/
lemma g3_F_inv (hm : 0 < m) (hq : IsPrimitiveRoot q m) {z : ℂ} (hz : z ≠ 0)
    (hz' : 1 + z ^ m ≠ 0) {w : ℂ} (hw : w ^ m = 1 + z ^ m) :
    g3_ev z (q * w) (g3_F m q) = g3_ev z w (g3_F m q) := by
  have hw0 : w ≠ 0 := by rintro rfl; rw [zero_pow hm.ne'] at hw; exact hz' hw.symm
  have hqw : (q * w) ^ (m * (m - 1)) = w ^ (m * (m - 1)) := by
    rw [mul_pow, pow_mul, hq.pow_eq_one, one_pow, one_mul]
  have h1 := g3_F_ev hm hq hz (q * w)
  have h2 := g3_F_ev hm hq hz w
  have hN := g3_TP_shift hm hq (g3_curve_of hz hw)
  rw [show q * (w / z) = q * w / z by ring] at hN
  rw [hqw, hN] at h1
  exact mul_right_cancel₀ (pow_ne_zero _ hw0) (h1.trans h2.symm)

/-- `a ≡ b` to order `k + 1` with `b` of order `k` gives `aⁿ ≡ bⁿ` to order `nk + 1`. -/
lemma g3_Ord_pow_sub {a b : ℂ[X][X]} {k : ℕ} (hab : g3_Ord m w₀ (a - b) (k + 1))
    (hb : g3_Ord m w₀ b k) (n : ℕ) (hn : 0 < n) :
    g3_Ord m w₀ (a ^ n - b ^ n) (n * k + 1) := by
  have ha : g3_Ord m w₀ a k := by
    have := (hab.mono (Nat.le_succ k)).add hb; rwa [sub_add_cancel] at this
  have hs : g3_Ord m w₀ (∑ i ∈ range n, a ^ i * b ^ (n - 1 - i)) ((n - 1) * k) := by
    refine g3_Ord.sum _ _ fun i hi ↦ ?_
    have := (ha.pow i).mul (hb.pow (n - 1 - i))
    rwa [← add_mul, Nat.add_sub_cancel' (by have := mem_range.1 hi; omega)] at this
  have := hs.mul hab
  rw [(Commute.all a b).geom_sum₂_mul] at this
  convert this using 1
  obtain ⟨n, rfl⟩ : ∃ n', n = n' + 1 := ⟨n - 1, by omega⟩
  simp only [Nat.add_sub_cancel]; ring

/-- **Step 2.3** (the points `x₂ = ∞`): `F` has order `≥ m(m−1) + 1` at `(z, w) = (0, 1)`. -/
lemma g3_F_ord (hm : 0 < m) (hq : IsPrimitiveRoot q m) :
    g3_Ord m 1 (g3_F m q) (m * (m - 1) + 1) := by
  have hw1 : (1 : ℂ) ^ m = 1 := one_pow m
  -- `TT ≡ z^{m−1}` to order `m`
  have hTT : g3_Ord m 1 (g3_TT m q - g3_FZ ^ (m - 1)) m := by
    have hone := g3_Ord_one_sub hm hq (c := 1) (w₀ := 1) (mul_one 1) (one_pow m)
    obtain ⟨k, rfl⟩ : ∃ k, m = k + 1 := ⟨m - 1, by omega⟩
    rw [g3_TT, sum_range_succ', pow_zero, prod_range_zero, prod_range_zero, map_one, map_one,
      one_mul, mul_one, Nat.sub_zero, one_mul, add_sub_cancel_right]
    refine g3_Ord.sum _ _ fun r _ ↦ ?_
    rw [prod_range_succ' (fun i ↦ 1 - C (C (q ^ i)) * X), pow_zero, map_one, map_one] at *
    have := hone.mul_left (C (C (q ^ (r + 1))) * (∏ i ∈ range r,
      (1 - C (C (q ^ (i + 1))) * X)) * g3_FZ ^ (k + 1 - 1 - (r + 1)) *
      ∏ i ∈ range (r + 1), (g3_FZ - C (C (q ^ (i + 1))) * X))
    convert this using 1; ring
  -- `w^{m−1} Ť ≡ TT`
  have hdvd : g3_fc m ∣ X ^ (m - 1) * g3_Tc m q - g3_TT m q := by
    refine g3_dvd_of_vanish hm hq _ fun z hz _ w _ ↦ ?_
    rw [map_sub, map_mul, map_pow, g3_ev_X, mul_comm, g3_Tc_ev hm hq hz, g3_TT_ev hz, sub_self]
  have h1 : g3_Ord m 1 (X ^ (m - 1) * g3_Tc m q - g3_FZ ^ (m - 1)) (m - 1 + 1) := by
    rw [Nat.sub_add_cancel hm]
    exact hTT.of_dvd (by
      have : X ^ (m - 1) * g3_Tc m q - g3_FZ ^ (m - 1) - (g3_TT m q - g3_FZ ^ (m - 1)) =
        X ^ (m - 1) * g3_Tc m q - g3_TT m q := by ring
      rw [this]; exact hdvd)
  have hZ : g3_Ord m 1 (g3_FZ ^ (m - 1)) (m - 1) := by
    simpa using (g3_Ord_Z (m := m) (w₀ := 1)).pow (m - 1)
  have h2 := g3_Ord_pow_sub h1 hZ m hm
  -- `Ph ≡ C_m` and `w^{m(m−1)} ≡ 1` to order `1`
  have hPh := g3_Ord_sub_val hm hw1 (g3_Ph m q)
  have hPv : g3_ev 0 1 (g3_Ph m q) = g3_Cm m q := by
    simp only [g3_Ph, g3_Cm, map_prod, map_mul, map_pow, map_sub, map_one, g3_ev_CC, g3_ev_X,
      g3_ev_FZ, mul_one, zero_sub]
  rw [hPv] at hPh
  have hWv := g3_Ord_sub_val hm hw1 ((X : ℂ[X][X]) ^ (m * (m - 1)))
  rw [map_pow, g3_ev_X, one_pow, map_one, map_one] at hWv
  have key : X ^ (m * (m - 1)) * g3_F m q =
      ((X ^ (m - 1) * g3_Tc m q) ^ m - (g3_FZ ^ (m - 1)) ^ m) * g3_Ph m q +
        g3_FZ ^ (m * (m - 1)) * ((g3_Ph m q - C (C (g3_Cm m q))) -
          C (C (g3_Cm m q)) * (X ^ (m * (m - 1)) - 1)) := by
    rw [g3_F, mul_pow, ← pow_mul, ← pow_mul, mul_comm (m - 1) m]; ring
  have h3 : g3_Ord m 1 (X ^ (m * (m - 1)) * g3_F m q) (m * (m - 1) + 1) := by
    rw [key]
    refine (h2.mul (g3_Ord_zero (g3_Ph m q))).add ?_
    have := (((g3_Ord_Z (m := m) (w₀ := 1)).pow (m * (m - 1))).mul
      (hPh.sub (hWv.mul_left (C (C (g3_Cm m q))))))
    simpa [mul_one, mul_comm (m - 1) m] using this
  refine g3_Ord.of_mul_unit ?_ h3
  simp

/-- **Step 2.2** (the points `x₁ = ∞`): in the chart `(s, x)`, `G` has order `≥ m²` at
`(0, q^{−1})`. -/
lemma g3_Gf_ord (hm : 0 < m) (hq : IsPrimitiveRoot q m) : g3_Ord m q⁻¹ (g3_Gf m q) (m * m) := by
  have hq0 : q ≠ 0 := hq.ne_zero hm.ne'
  have hone := g3_Ord_one_sub hm hq (c := q) (w₀ := q⁻¹) (mul_inv_cancel₀ hq0) hq.pow_eq_one
  have hZ : ∀ n, g3_Ord m q⁻¹ (g3_FZ ^ n) n := fun n ↦ by
    simpa using (g3_Ord_Z (m := m) (w₀ := q⁻¹)).pow n
  -- `Tb` has order `≥ m − 1`
  have hTb : g3_Ord m q⁻¹ (g3_Tb m q) (m - 1) := by
    refine g3_Ord.sum _ _ fun r hr ↦ ?_
    rcases r with _ | r
    · simpa using hZ (m - 1)
    · rw [prod_range_succ' (fun i ↦ 1 - C (C (q ^ (i + 1))) * X), zero_add, pow_one]
      have := (hone.mono (Nat.sub_le m 1)).mul_left (C (C (q ^ (r + 1))) *
        (∏ i ∈ range (r + 1), (g3_FZ - C (C (q ^ i)) * X)) * g3_FZ ^ (m - 1 - (r + 1)) *
        ∏ i ∈ range r, (1 - C (C (q ^ (i + 1 + 1))) * X))
      convert this using 1; ring
  -- the last product has order `≥ m`
  have hP2 : g3_Ord m q⁻¹ (∏ i ∈ range m, (1 - C (C (q ^ (i + 1))) * X) ^ (i + 1)) m := by
    obtain ⟨k, rfl⟩ : ∃ k, m = k + 1 := ⟨m - 1, by omega⟩
    rw [prod_range_succ']
    simp only [zero_add, pow_one]
    exact hone.mul_left _
  have := ((hTb.pow m).mul (g3_Ord_zero
    (∏ i ∈ range m, (g3_FZ - C (C (q ^ i)) * X) ^ i))).mul hP2
  refine this.mono ?_
  obtain ⟨k, rfl⟩ : ∃ k, m = k + 1 := ⟨m - 1, by omega⟩
  simp only [Nat.add_sub_cancel]; nlinarith

/-- **Liouville replaced**: `F ≡ 0` modulo the curve. -/
lemma g3_F_dvd (hm : 0 < m) (hq : IsPrimitiveRoot q m) : g3_fc m ∣ g3_F m q := by
  have hq0 : q ≠ 0 := hq.ne_zero hm.ne'
  have hr := g3_red_const hm hq (g3_F m q) fun z hz hz' w hw ↦ g3_F_inv hm hq hz hz' hw
  set f₀ := (g3_F m q %ₘ g3_fc m).coeff 0
  -- `F ≡ f₀(z)`
  have hFf : g3_fc m ∣ C f₀ - g3_F m q := by
    refine ⟨-(g3_F m q /ₘ g3_fc m), ?_⟩
    conv_lhs => rw [← hr]
    have := modByMonic_add_div (g3_F m q) (g3_fc m)
    linear_combination this
  have hval : ∀ z w : ℂ, w ^ m = 1 + z ^ m → f₀.eval z = g3_ev z w (g3_F m q) := by
    intro z w hw
    obtain ⟨d, hd⟩ := hFf
    have := congrArg (g3_ev z w) hd
    rw [map_sub, g3_ev_C, map_mul, g3_ev_fc, hw, sub_self, zero_mul, sub_eq_zero] at this
    exact this
  -- order at `x₂ = ∞`: `z^{m(m−1)+1} ∣ f₀`
  have hdvd0 : X ^ (m * (m - 1) + 1) ∣ f₀ :=
    ((g3_F_ord hm hq).of_dvd hFf).dvd hm (one_pow m)
  suffices hf0 : f₀ = 0 by
    rw [hf0, C_0] at hr
    exact (modByMonic_eq_zero_iff_dvd (g3_fc_monic hm)).1 hr
  by_contra hf0
  -- degree at `x₁ = ∞`
  set d := f₀.natDegree
  have hd : m * (m - 1) + 1 ≤ d := by
    have := natDegree_le_of_dvd hdvd0 hf0; rwa [natDegree_X_pow] at this
  set e := d - m * (m - 1)
  set g := f₀.reverse
  have hβγ := g3_sum_range_succ_id m
  set β := ∑ i ∈ range m, (i + 1) with hβ
  set γ := ∑ i ∈ range m, i with hγ
  -- the identity `s^{m²} g(s) x^{m(m−1)} = s^e (G − C_m s^{m²} x^{m(m−1)})` on the curve
  set h : ℂ[X][X] := C (X ^ (m * m) * g) * X ^ (m * (m - 1)) -
    C (X ^ e) * (g3_Gf m q - C (C (g3_Cm m q)) * g3_FZ ^ (m * m) * X ^ (m * (m - 1)))
  have hh : g3_fc m ∣ h := by
    refine g3_dvd_of_vanish hm hq _ fun s hs hs' x hx ↦ ?_
    have hx0 : x ≠ 0 := by rintro rfl; rw [zero_pow hm.ne'] at hx; exact hs' hx.symm
    have hsm : s ^ m ≠ 0 := pow_ne_zero _ hs
    -- `z = 1/s`, `w = x/s`
    have hw : (x / s) ^ m = 1 + (1 / s) ^ m := by
      rw [div_pow, div_pow, one_pow, hx]; field_simp; ring
    have h1 := hval (1 / s) (x / s) hw
    have h2 := g3_F_ev hm hq (one_div_ne_zero hs) (x / s)
    have h3 := g3_Gf_ev (m := m) (q := q) hs x
    rw [show x / s / (1 / s) = x by field_simp] at h2
    have hg : g.eval s * (1 / s) ^ d = f₀.eval (1 / s) := by
      let _ : Invertible (1 / s) := invertibleOfNonzero (one_div_ne_zero hs)
      have := eval₂_reverse_mul_pow (RingHom.id ℂ) (1 / s) f₀
      rw [invOf_eq_inv, one_div, inv_inv] at this
      simpa [eval₂_id, one_div] using this
    simp only [h, map_sub, map_mul, map_pow, g3_ev_C, g3_ev_X, eval_X]
    rw [← hβ] at h2
    rw [← hγ] at h3
    clear_value β γ
    rw [h3, eval_C]
    rw [← h1, ← hg] at h2
    have hde : d = m * (m - 1) + e := by omega
    rw [hde] at h2
    rw [← hβγ]
    simp only [div_pow] at h2
    linear_combination (norm := (field_simp; ring))
      s ^ (β + γ + 2 * (m * (m - 1)) + e) * h2
  -- orders at `(s, x) = (0, q^{−1})`
  have hq1 : q⁻¹ ^ m = 1 := by rw [inv_pow, hq.pow_eq_one, inv_one]
  have hZ : ∀ n, g3_Ord m q⁻¹ (g3_FZ ^ n) n := fun n ↦ by
    simpa using (g3_Ord_Z (m := m) (w₀ := q⁻¹)).pow n
  have hR : g3_Ord m q⁻¹ (C (X ^ e) * (g3_Gf m q -
      C (C (g3_Cm m q)) * g3_FZ ^ (m * m) * X ^ (m * (m - 1)))) (e + m * m) := by
    rw [C_pow]
    refine (hZ e).mul ((g3_Gf_ord hm hq).sub ?_)
    have := ((hZ (m * m)).mul_left (C (C (g3_Cm m q)))).mul (g3_Ord_zero (X ^ (m * (m - 1))))
    simpa using this
  have hL : g3_Ord m q⁻¹ (X ^ (m * (m - 1)) * C (X ^ (m * m) * g)) (e + m * m) := by
    refine hR.of_dvd ?_
    rw [mul_comm]; exact hh
  have hL' := (hL.of_mul_unit (by simp [hq0])).dvd hm hq1
  rw [pow_add, mul_comm (X ^ e)] at hL'
  have hXe : X ^ e ∣ g := (mul_dvd_mul_iff_left (pow_ne_zero _ X_ne_zero)).1 hL'
  have hX : (X : ℂ[X]) ∣ g := (dvd_pow_self X (by omega)).trans hXe
  rw [X_dvd_iff, coeff_zero_reverse] at hX
  exact hf0 (leadingCoeff_eq_zero.1 hX)

/-! ### The constant `C_m(q)` -/

lemma g3_two_mul_sum_succ (m : ℕ) : 2 * ∑ i ∈ range m, (i + 1) = m * (m + 1) := by
  induction m with
  | zero => simp
  | succ m ih => rw [sum_range_succ, mul_add, ih]; ring

lemma g3_six_mul_sum_sq (m : ℕ) : 6 * ∑ i ∈ range m, (i + 1) ^ 2 = m * (m + 1) * (2 * m + 1) := by
  induction m with
  | zero => simp
  | succ m ih => rw [sum_range_succ, mul_add, ih]; ring

/-- The addendum's form `C_m(q) = (−1)^{m(m+1)/2} q^{m(m+1)(2m+1)/6} Π_{i=1}^{m−1} (1 − q^i)^i`. -/
lemma g3_Cm_eq (m : ℕ) (q : ℂ) : g3_Cm m q = (-1) ^ (m * (m + 1) / 2) *
    q ^ (m * (m + 1) * (2 * m + 1) / 6) * ∏ i ∈ Ico 1 m, (1 - q ^ i) ^ i := by
  have h1 : m * (m + 1) / 2 = ∑ i ∈ range m, (i + 1) := by
    rw [← g3_two_mul_sum_succ]; omega
  have h2 : m * (m + 1) * (2 * m + 1) / 6 = ∑ i ∈ range m, (i + 1) ^ 2 := by
    rw [← g3_six_mul_sum_sq]; omega
  have h3 : ∏ i ∈ Ico 1 m, (1 - q ^ i) ^ i = ∏ i ∈ range m, (1 - q ^ i) ^ i := by
    rcases Nat.eq_zero_or_pos m with rfl | hm
    · simp
    · rw [prod_Ico_eq_prod_range]
      obtain ⟨k, rfl⟩ : ∃ k, m = k + 1 := ⟨m - 1, by omega⟩
      rw [prod_range_succ' (fun i ↦ (1 - q ^ i) ^ i), pow_zero, mul_one, Nat.add_sub_cancel]
      exact prod_congr rfl fun i _ ↦ by rw [add_comm]
  rw [g3_Cm, prod_mul_distrib, h1, h2, h3, mul_comm]
  congr 1
  rw [← prod_pow_eq_pow_sum, ← prod_pow_eq_pow_sum, ← prod_mul_distrib]
  exact prod_congr rfl fun i _ ↦ by rw [neg_pow, ← pow_mul, sq]

/-- `Π_{i=1}^{m−1} (1 − q^i) = m`. -/
lemma g3_prod_one_sub_pow (hm : 0 < m) (hq : IsPrimitiveRoot q m) :
    ∏ i ∈ Ico 1 m, (1 - q ^ i) = m := by
  have h := g3_prod_one_sub_X hm hq
  obtain ⟨k, rfl⟩ : ∃ k, m = k + 1 := ⟨m - 1, by omega⟩
  rw [prod_range_succ', pow_zero, C_1, one_mul, ← mul_neg_geom_sum, mul_comm] at h
  have h' := mul_left_cancel₀ (by
    intro h0; have := congrArg (eval 0) h0; simp at this) h
  have := congrArg (eval 1) h'
  simp only [eval_prod, eval_sub, eval_one, eval_mul, eval_C, eval_X, mul_one] at this
  rw [prod_Ico_eq_prod_range, Nat.add_sub_cancel]
  rw [prod_congr rfl fun i _ ↦ by rw [add_comm 1 i], this]
  simp

/-- `|C_m(q)|² = m^m`. -/
lemma g3_Cm_norm_sq (hm : 0 < m) (hq : IsPrimitiveRoot q m) : ‖g3_Cm m q‖ ^ 2 = (m : ℝ) ^ m := by
  have hq1 : ‖q‖ = 1 := hq.norm'_eq_one hm.ne'
  set a : ℕ → ℝ := fun i ↦ ‖1 - q ^ i‖
  have hrefl : ∀ i ∈ Ico 1 m, a (m - i) = a i := fun i hi ↦ by
    have hi := mem_Ico.1 hi
    have e : 1 - q ^ (m - i) = -q ^ (m - i) * (1 - q ^ i) := by
      have : q ^ (m - i) * q ^ i = 1 := by rw [← pow_add, Nat.sub_add_cancel hi.2.le, hq.pow_eq_one]
      linear_combination -this
    simp only [a]; rw [e, norm_mul, norm_neg, norm_pow, hq1, one_pow, one_mul]
  have hnorm : ‖g3_Cm m q‖ = ∏ i ∈ Ico 1 m, a i ^ i := by
    rw [g3_Cm_eq, norm_mul, norm_mul, norm_pow, norm_neg, norm_one, one_pow, one_mul, norm_pow,
      hq1, one_pow, one_mul, norm_prod]
    simp only [norm_pow, a]
  have hpair : ∏ i ∈ Ico 1 m, a i ^ i = ∏ i ∈ Ico 1 m, a i ^ (m - i) := by
    have := prod_Ico_reflect (fun j ↦ a j ^ (m - j)) 1 (n := m) (m := m) (by omega)
    rw [show m + 1 - m = 1 by omega, show m + 1 - 1 = m by omega] at this
    rw [← this]
    refine prod_congr rfl fun i hi ↦ ?_
    rw [hrefl i hi, Nat.sub_sub_self (mem_Ico.1 hi).2.le]
  have hprod : ∏ i ∈ Ico 1 m, a i = m := by
    simp only [a]; rw [← norm_prod, g3_prod_one_sub_pow hm hq]; simp
  rw [hnorm, sq]
  conv_lhs => arg 2; rw [hpair]
  rw [← prod_mul_distrib, prod_congr rfl fun i hi ↦ by
    rw [← pow_add, Nat.add_sub_cancel' (mem_Ico.1 hi).2.le], prod_pow, hprod]

lemma g3_Cm_norm (hm : 0 < m) (hq : IsPrimitiveRoot q m) :
    ‖g3_Cm m q‖ = (m : ℝ) ^ ((m : ℝ) / 2) := by
  have h := g3_Cm_norm_sq hm hq
  have hm0 : (0 : ℝ) ≤ m := Nat.cast_nonneg m
  rw [← Real.sqrt_sq (norm_nonneg _), h, Real.sqrt_eq_rpow, ← Real.rpow_natCast,
    ← Real.rpow_mul hm0]
  ring_nf

/-! ### The identity -/

/-- The product identity on the curve, with `C_m` as in `g3_Cm`. -/
theorem g3_fermat_identity (hm : 0 < m) (hq : IsPrimitiveRoot q m) {x₁ x₂ : ℂ} (h₁ : x₁ ≠ 0)
    (h₂ : x₂ ≠ 0) (hC : (1 - x₁ ^ m) * (1 - x₂ ^ m) = 1) :
    g3_T2 m q x₁ x₂ ^ m * g3_P2 m q x₁ x₂ =
      g3_Cm m q * x₁ ^ ((m : ℤ) * (m - 3) / 2) * x₂ ^ (m * (m + 1) / 2) := by
  set z := x₁ / x₂
  have hz : z ≠ 0 := div_ne_zero h₁ h₂
  have hw : x₁ ^ m = 1 + z ^ m := by
    simp only [z, div_pow]; field_simp; linear_combination hC
  have hz' : 1 + z ^ m ≠ 0 := by rw [← hw]; exact pow_ne_zero _ h₁
  have h0 : g3_ev z x₁ (g3_F m q) = 0 := by
    obtain ⟨d, hd⟩ := g3_F_dvd hm hq
    rw [hd, map_mul, g3_ev_fc, hw, sub_self, zero_mul]
  have he := g3_F_ev hm hq hz x₁
  rw [h0, zero_mul, show x₁ / z = x₂ by simp only [z]; field_simp] at he
  have hk : z ^ (m * (m - 1)) ≠ 0 := pow_ne_zero _ hz
  have he' := (mul_eq_zero.1 he.symm).resolve_left hk
  set β := ∑ i ∈ range m, (i + 1) with hβ
  have hβ2 : m * (m + 1) / 2 = β := by rw [← g3_two_mul_sum_succ]; omega
  have hexp : (m : ℤ) * (m - 3) / 2 = ((m * (m - 1) : ℕ) : ℤ) - (β : ℤ) := by
    have h2β := g3_two_mul_sum_succ m
    rw [← hβ] at h2β
    rcases Nat.eq_zero_or_pos m with rfl | hm'
    · simp at h2β; simp [h2β]
    obtain ⟨k, rfl⟩ : ∃ k, m = k + 1 := ⟨m - 1, by omega⟩
    have : ((k + 1 : ℕ) : ℤ) * ((k + 1 : ℕ) - 3) = 2 * (((k + 1) * (k + 1 - 1) : ℕ) - β) := by
      have h2β' : (2 : ℤ) * β = (k + 1) * (k + 1 + 1) := by exact_mod_cast h2β
      push_cast [Nat.add_sub_cancel]; linear_combination h2β'
    rw [this, Int.mul_ediv_cancel_left _ two_ne_zero]
  rw [hexp, hβ2, zpow_sub₀ h₁, zpow_natCast, zpow_natCast]
  have hzβ : z ^ β ≠ 0 := pow_ne_zero _ hz
  simp only [z, div_pow] at he'
  field_simp
  field_simp at he'
  linear_combination he'

/-- **v242 Lemma P326 (a)**, the Fermat-curve product identity: for `m ≥ 1`, a primitive `m`-th
root of unity `q₀` and `(x₁, x₂) ∈ (ℂ^×)²` with `(1 − x₁^m)(1 − x₂^m) = 1`,
`T_m(x₁, x₂)^m P_m(x₁, x₂) = C_m(q₀) x₁^{m(m−3)/2} x₂^{m(m+1)/2}` with
`C_m(q₀) = (−1)^{m(m+1)/2} q₀^{m(m+1)(2m+1)/6} Π_{i=1}^{m−1} (1 − q₀^i)^i`, and
`|C_m(q₀)| = m^{m/2}`.

Scope: `T_m` is `g3_T2`, `P_m` is `g3_P2`; the exponent `m(m−3)/2` is an integer (it is
negative for `m = 1, 2`). The proof is algebraic, not the addendum's Liouville argument: the
diagonal-shift invariance (Step 1) makes `Φ − C_m` a polynomial in `z = x₁/x₂` modulo the
curve, Step 2.1 removes the poles at `x₁ = x₂ = 0`, and local orders at `x₂ = ∞` and
`x₁ = ∞` (Steps 2.2, 2.3) force it to vanish (see the module docstring). Nothing omitted.

[formalises: v242 Lemma P326 (a)] -/
theorem lemmaP326_a (hm : 0 < m) (hq : IsPrimitiveRoot q m) {x₁ x₂ : ℂ} (h₁ : x₁ ≠ 0)
    (h₂ : x₂ ≠ 0) (hC : (1 - x₁ ^ m) * (1 - x₂ ^ m) = 1) :
    g3_T2 m q x₁ x₂ ^ m * g3_P2 m q x₁ x₂ =
      (-1) ^ (m * (m + 1) / 2) * q ^ (m * (m + 1) * (2 * m + 1) / 6) *
        (∏ i ∈ Ico 1 m, (1 - q ^ i) ^ i) * x₁ ^ ((m : ℤ) * (m - 3) / 2) *
          x₂ ^ (m * (m + 1) / 2) ∧
    ‖(-1) ^ (m * (m + 1) / 2) * q ^ (m * (m + 1) * (2 * m + 1) / 6) *
        ∏ i ∈ Ico 1 m, (1 - q ^ i) ^ i‖ = (m : ℝ) ^ ((m : ℝ) / 2) := by
  rw [← g3_Cm_eq]
  exact ⟨g3_fermat_identity hm hq h₁ h₂ hC, g3_Cm_norm hm hq⟩

end

end MockTheta.G3
