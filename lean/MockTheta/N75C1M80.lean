module

public import MockTheta.LemmaP224
import Mathlib.Tactic

/-!
# v202 Observation M80 in the notation of v202

v202 defines the weights `ψ̃_r` in `Q` by `ψ̃₀ = 0`, `ψ̃₁ = 1`,
`ψ̃_{r+1}(x) = (x/Q + 1/x)ψ̃_r(x) − (x/Q − Q/x)ψ̃_r(x/Q) − Q⁻¹ψ̃_{r−1}(x)`, and `ψ_r` is `ψ̃_r` at
`Q = 1/q`; so `ψ_{r+1}(x) = (qx + 1/x)ψ_r(x) − (qx − 1/(qx))ψ_r(qx) − qψ_{r−1}(x)`, Laurent
polynomials in `x⁻¹`. Corollary 65 of v203 (`V152.corollary65`) is stated for the weights
`psiY` written as polynomials in `y = 1/x`. Here the map `y ↦ x⁻¹` (`n75_c1_iota`) carries `psiY` to
the `ψ_r` of v202 (`n75_c1_iota_psiY`), and Observation M80 follows.
-/

@[expose] public section

open Finset LaurentPolynomial

namespace MockTheta.N75

open MockTheta.V152

variable {F : Type*} [Field F]

/-- `y ↦ x⁻¹`: the polynomials in `y` as the Laurent polynomials in `x⁻¹`. -/
noncomputable def n75_c1_iota : Polynomial F →+* F[T;T⁻¹] := Polynomial.eval₂RingHom C (T (-1))

lemma n75_c1_iota_X : n75_c1_iota (Polynomial.X : Polynomial F) = T (-1) := by
  simp [n75_c1_iota]

lemma n75_c1_iota_C (a : F) : n75_c1_iota (Polynomial.C a) = C a := by
  simp [n75_c1_iota]

lemma n75_c1_iota_eq (p : Polynomial F) : n75_c1_iota p = invert (Polynomial.toLaurent p) := by
  have h : n75_c1_iota = ((invert : F[T;T⁻¹] ≃ₐ[F] F[T;T⁻¹]) : F[T;T⁻¹] →+* F[T;T⁻¹]).comp
      (Polynomial.toLaurent : Polynomial F →+* F[T;T⁻¹]) := by
    refine Polynomial.ringHom_ext (fun a ↦ ?_) ?_
    · simp [n75_c1_iota_C]
    · simp [n75_c1_iota_X]
  rw [h]; rfl

lemma n75_c1_iota_injective : Function.Injective (n75_c1_iota (F := F)) := by
  intro p p' hp
  rw [n75_c1_iota_eq, n75_c1_iota_eq] at hp
  exact Polynomial.toLaurent_injective (invert.injective hp)

/-- `y ↦ y/q` is `x ↦ qx`. -/
lemma n75_c1_iota_comp (q : F) (hq : q ≠ 0) (p : Polynomial F) :
    n75_c1_iota (p.comp (Polynomial.C q⁻¹ * Polynomial.X)) =
      sb (Units.mk0 q hq) (n75_c1_iota p) := by
  have h1 : n75_c1_iota (p.comp (Polynomial.C q⁻¹ * Polynomial.X)) =
      Polynomial.eval₂ C (C q⁻¹ * T (-1)) p := by
    simp only [n75_c1_iota, Polynomial.coe_eval₂RingHom, Polynomial.eval₂_comp,
      Polynomial.eval₂_mul, Polynomial.eval₂_C, Polynomial.eval₂_X]
  have h2 : sb (Units.mk0 q hq) (n75_c1_iota p) =
      Polynomial.eval₂ ((sb (Units.mk0 q hq)).comp C) (sb (Units.mk0 q hq) (T (-1))) p := by
    simp only [n75_c1_iota, Polynomial.coe_eval₂RingHom]
    exact Polynomial.hom_eval₂ p C (sb (Units.mk0 q hq)) (T (-1))
  rw [h1, h2, sb_T_neg_one]
  have h3 : (sb (Units.mk0 q hq)).comp C = (C : F →+* F[T;T⁻¹]) := by
    ext a; simp [sb_C]
  rw [h3]
  simp

lemma n75_c1_iota_divX (q : F) (p : Polynomial F) :
    n75_c1_iota (Polynomial.divX (p - p.comp (Polynomial.C q⁻¹ * Polynomial.X))) =
      T 1 * n75_c1_iota (p - p.comp (Polynomial.C q⁻¹ * Polynomial.X)) := by
  set g := p - p.comp (Polynomial.C q⁻¹ * Polynomial.X)
  have hg0 : g.coeff 0 = 0 := by
    simp [g, Polynomial.coeff_zero_eq_eval_zero, Polynomial.eval_comp]
  have h := Polynomial.X_mul_divX_add g
  rw [hg0, map_zero, add_zero] at h
  have h' := congrArg n75_c1_iota h
  rw [map_mul, n75_c1_iota_X] at h'
  rw [← h', ← mul_assoc, ← T_add]
  simp

/-- The operator of v203 in `y` is the operator of v202 in `x`. -/
lemma n75_c1_iota_Zy (q : F) (hq : q ≠ 0) (p : Polynomial F) :
    n75_c1_iota (Zy q p) = (C q * T 1 + T (-1)) * n75_c1_iota p -
      (C q * T 1 - C q⁻¹ * T (-1)) * sb (Units.mk0 q hq) (n75_c1_iota p) := by
  rw [Zy, map_add, map_add, map_mul (n75_c1_iota) (Polynomial.C q), n75_c1_iota_divX, map_mul,
    map_mul,
    map_mul, map_sub, n75_c1_iota_comp q hq, n75_c1_iota_X, n75_c1_iota_C, n75_c1_iota_C]
  ring

/-- `ψ_r = ι(psiY q r)`: `psiY` satisfies the recurrence of v202 at `Q = 1/q`. -/
lemma n75_c1_iota_psiY (q : F) (hq : q ≠ 0) (r : ℕ) :
    n75_c1_iota (psiY q (r + 2)) = (C q * T 1 + T (-1)) * n75_c1_iota (psiY q (r + 1)) -
      (C q * T 1 - C q⁻¹ * T (-1)) * sb (Units.mk0 q hq) (n75_c1_iota (psiY q (r + 1))) -
      C q * n75_c1_iota (psiY q r) := by
  rw [psiY, map_sub, n75_c1_iota_Zy q hq, map_mul, n75_c1_iota_C]

/-- `(1 − qx²)·D_r = x^{1−r} − q^r·x^{1+r}`: `D_r` is `x^{1−r}(1 − q^r x^{2r})/(1 − qx²)`. -/
lemma n75_c1_Dx_closed (q : F) (r : ℕ) :
    (1 - C q * T 2) * Dx q r = T (1 - r) - C (q ^ r) * T (1 + r) := by
  induction r with
  | zero => simp [Dx]
  | succ m ih =>
    rw [Dx_succ, mul_add, mul_left_comm, ih]
    have e1 : (T (-1) : F[T;T⁻¹]) * T (1 - m) = T (1 - ((m + 1 : ℕ) : ℤ)) := by
      rw [← T_add]; congr 1; push_cast; ring
    have e2 : (T (-1) : F[T;T⁻¹]) * T (1 + m) = T m := by
      rw [← T_add]; congr 1; ring
    have e3 : (T 2 : F[T;T⁻¹]) * T m = T (1 + ((m + 1 : ℕ) : ℤ)) := by
      rw [← T_add]; congr 1; push_cast; ring
    rw [mul_sub, e1, mul_left_comm, e2, pow_succ, map_mul]
    linear_combination (-(C q * C (q ^ m) : F[T;T⁻¹])) * e3

/-- **Observation M80** (v202): let `𝒯` be the linear map on the Laurent polynomials in `x⁻¹`
with `𝒯[x^{−J}(xq; q)_j(−xq; q)_{j′}] = (q^{J(J+1)/2}/(−q; q)_J)·x^{−J}·(xq^{1−j}; q)_{2j}·
(−xq^{1−j′}; q)_{2j′}`, `J = j + j′`. Then `𝒯ψ_r = x^{1−r}(1 − q^r x^{2r})/(1 − qx²)`.

Scope: over a field `F` with `q ≠ 0` and `1 + q^{n+1} ≠ 0` (so that `(−q; q)_J ≠ 0`); `ψ_r` is
any sequence of Laurent polynomials in `x` with `ψ₀ = 0`, `ψ₁ = 1` and the recurrence of v202 at
`Q = 1/q` (`F(x) ↦ F(qx)` is `sb`); the Laurent polynomials in `x⁻¹` are the image of `F[y]` under
`y ↦ x⁻¹` (`n75_c1_iota`, injective), `𝒯` is any linear map on `F[y]` with the stated values (`Wy`,
`Ix` of v203); the quotient is stated multiplied out: `(1 − qx²)·𝒯ψ_r = x^{1−r} − q^r x^{1+r}`,
and `𝒯ψ_r` is the sum `D_r = Σ_{t<r} q^t x^{1−r+2t}`. Proof: Corollary 65 of v203.
[formalises: v202 Observation M80] -/
theorem n75_c1_obsM80 (q : F) (hq : q ≠ 0) (h : ∀ n : ℕ, 1 + q ^ (n + 1) ≠ 0)
    (ψ : ℕ → F[T;T⁻¹]) (h0 : ψ 0 = 0) (h1 : ψ 1 = 1)
    (hrec : ∀ r : ℕ, ψ (r + 2) = (C q * T 1 + T (-1)) * ψ (r + 1) -
      (C q * T 1 - C q⁻¹ * T (-1)) * sb (Units.mk0 q hq) (ψ (r + 1)) - C q * ψ r)
    (L : Polynomial F →ₗ[F] F[T;T⁻¹]) (hL : ∀ j j' : ℕ, L (Wy q j j') = Ix q j j') (r : ℕ) :
    n75_c1_iota (psiY q r) = ψ r ∧ L (psiY q r) = Dx q r ∧
      (1 - C q * T 2) * L (psiY q r) = T (1 - r) - C (q ^ r) * T (1 + r) := by
  have hψ : ∀ r, n75_c1_iota (psiY q r) = ψ r ∧ n75_c1_iota (psiY q (r + 1)) = ψ (r + 1) := by
    intro r
    induction r with
    | zero => exact ⟨by simp [psiY, h0], by simp [psiY, h1]⟩
    | succ m ih =>
      refine ⟨ih.2, ?_⟩
      rw [show m + 1 + 1 = m + 2 from rfl, n75_c1_iota_psiY q hq, ih.1, ih.2, hrec]
  have hT : L = Tb q := (lemmaP224 q hq h).1.2 L hL
  have hD : L (psiY q r) = Dx q r := by rw [hT]; exact corollary65 q hq h r
  exact ⟨(hψ r).1, hD, by rw [hD, n75_c1_Dx_closed]⟩

end MockTheta.N75
