module

public import MockTheta.N77OP373Fr
public import QSeries.LinearAlgebra.ShiftCocycle
import Mathlib.Tactic

/-!
# v275 Lemma P373 (i), part 2: the rational shift cocycle `𝐌_{n,s}`

For `(n, s) ∈ ℤ²` the matrix `𝐌_{n,s}(z, y; q)` is the explicit product of the step matrices
`𝐀_y`, `𝐀_y⁻¹` (in `z ↦ zq`) and `𝐁_y`, `𝐁_y⁻¹` (in `y ↦ yq`):
`𝐌_{n,s}(z, y) = 𝐌^𝐀_n(z, y)·𝐌^𝐁_s(zqⁿ, y)`, with `𝐌^𝐀_n(z, y) = 𝐀(z)𝐀(zq)⋯𝐀(zq^{n−1})` for
`n ≥ 0` and `𝐀⁻¹(zq⁻¹)⋯𝐀⁻¹(zq^{n})` for `n < 0` (the inverses written out, `n77_oo_Ai`,
`n77_oo_Bi`), and likewise in `y` for `𝐌^𝐁`. So `𝐌_{n,s}` is defined everywhere and depends only on
`(z, y, q)`.

* `n77_oo_M_one_zero`, `n77_oo_M_zero_one`: `𝐌_{1,0} = 𝐀_y`, `𝐌_{0,1} = 𝐁_y`;
* `n77_oo_M_add`: the `ℤ²`-cocycle law at *good* points (`q, z, y ≠ 0`, `y ∉ q^ℤ`);
* `n77_oo_M_unique`: uniqueness of a cocycle with these generators;
* `n77_oo_M_conj`: real coefficients, `conj 𝐌_{n,s}(z, y; q) = 𝐌_{n,s}(z̄, ȳ; q̄)`;
* `n77_oo_M_col`: first column `(1, 0, 0)ᵀ`;
* `n77_oo_M_diff`: the entries are holomorphic in `(z, y, q)` where `q, z, y ≠ 0` and
  `1 − yq^j ≠ 0` for `0 ≤ j < s` (the denominators are monomials times such factors).
-/

@[expose] public section

open Complex QSeries.LinearAlgebra

noncomputable section

namespace MockTheta.N77

/-! ### Definitions -/

/-- `(z, y) ↦ (zq, y)`. -/
def n77_oo_eZ (q : ℂ) (p : ℂ × ℂ) : ℂ × ℂ := (p.1 * q, p.2)

/-- `(z, y) ↦ (zq⁻¹, y)`. -/
def n77_oo_eZi (q : ℂ) (p : ℂ × ℂ) : ℂ × ℂ := (p.1 * q⁻¹, p.2)

/-- `(z, y) ↦ (z, yq)`. -/
def n77_oo_eY (q : ℂ) (p : ℂ × ℂ) : ℂ × ℂ := (p.1, p.2 * q)

/-- `(z, y) ↦ (z, yq⁻¹)`. -/
def n77_oo_eYi (q : ℂ) (p : ℂ × ℂ) : ℂ × ℂ := (p.1, p.2 * q⁻¹)

/-- `𝐌^𝐀_n(z, y)`: the `𝐀_y`-products along `z ↦ zq`. -/
def n77_oo_MA (q : ℂ) (n : ℤ) (z y : ℂ) : Matrix (Fin 3) (Fin 3) ℂ :=
  shiftProd (n77_oo_eZ q) (n77_oo_eZi q) (fun p ↦ n77_oo_A q p.2 p.1)
    (fun p ↦ n77_oo_Ai q p.2 p.1) n (z, y)

/-- `𝐌^𝐁_s(z, y)`: the `𝐁_y`-products along `y ↦ yq`. -/
def n77_oo_MB (q : ℂ) (s : ℤ) (z y : ℂ) : Matrix (Fin 3) (Fin 3) ℂ :=
  shiftProd (n77_oo_eY q) (n77_oo_eYi q) (fun p ↦ n77_oo_B q p.2 p.1)
    (fun p ↦ n77_oo_Bi q p.2 p.1) s (z, y)

/-- **The rational shift cocycle** `𝐌_{n,s}(z, y; q) = 𝐌^𝐀_n(z, y)·𝐌^𝐁_s(zqⁿ, y)`. -/
def n77_oo_M (q : ℂ) (n s : ℤ) (z y : ℂ) : Matrix (Fin 3) (Fin 3) ℂ :=
  n77_oo_MA q n z y * n77_oo_MB q s (z * q ^ n) y

/-- `𝐌_{n,s}(P)` at `P = (x, a, c₀)`: `z = e(a)`, `y = −q·e(c₀)`, `q = e(x)`. -/
def n77_oo_MP (n s : ℤ) (x a c₀ : ℂ) : Matrix (Fin 3) (Fin 3) ℂ :=
  n77_oo_M (MockTheta.Z9.z9_Q x) n s (cexp (2 * Real.pi * I * a)) (MockTheta.N34.n34_l_yv x c₀)

/-- Good points: `q, z, y ≠ 0` and `yq^k ≠ 1` for all `k ∈ ℤ`. -/
def n77_oo_good (q z y : ℂ) : Prop := q ≠ 0 ∧ z ≠ 0 ∧ y ≠ 0 ∧ ∀ k : ℤ, y * q ^ k ≠ 1

/-! ### Values -/

lemma n77_oo_M_zero (q z y : ℂ) : n77_oo_M q 0 0 z y = 1 := by
  simp [n77_oo_M, n77_oo_MA, n77_oo_MB, shiftProd_zero]

lemma n77_oo_M_one_zero (q z y : ℂ) : n77_oo_M q 1 0 z y = n77_oo_A q y z := by
  simp [n77_oo_M, n77_oo_MA, n77_oo_MB, shiftProd_zero, shiftProd_one]

lemma n77_oo_M_zero_one (q z y : ℂ) : n77_oo_M q 0 1 z y = n77_oo_B q y z := by
  simp [n77_oo_M, n77_oo_MA, n77_oo_MB, shiftProd_zero, shiftProd_one]

lemma n77_oo_M_neg_one_zero (q z y : ℂ) :
    n77_oo_M q (-1) 0 z y = n77_oo_Ai q y (z * q⁻¹) := by
  simp [n77_oo_M, n77_oo_MA, n77_oo_MB, shiftProd_zero, shiftProd_neg_one, n77_oo_eZi]

lemma n77_oo_M_zero_neg_one (q z y : ℂ) :
    n77_oo_M q 0 (-1) z y = n77_oo_Bi q (y * q⁻¹) z := by
  simp [n77_oo_M, n77_oo_MA, n77_oo_MB, shiftProd_zero, shiftProd_neg_one, n77_oo_eYi]

/-! ### Good points and the unit-valued cocycle -/

lemma n77_oo_good_mulZ {q z y : ℂ} (hq : q ≠ 0) (c : ℂ) (hc : c ≠ 0) :
    n77_oo_good q (z * c) y ↔ n77_oo_good q z y := by
  unfold n77_oo_good
  constructor
  · rintro ⟨h1, h2, h3, h4⟩; exact ⟨h1, left_ne_zero_of_mul h2, h3, h4⟩
  · rintro ⟨h1, h2, h3, h4⟩; exact ⟨h1, mul_ne_zero h2 hc, h3, h4⟩

lemma n77_oo_good_mulY {q z y : ℂ} (hq : q ≠ 0) (m : ℤ) :
    n77_oo_good q z (y * q ^ m) ↔ n77_oo_good q z y := by
  have hqm : q ^ m ≠ 0 := zpow_ne_zero m hq
  unfold n77_oo_good
  constructor
  · rintro ⟨h1, h2, h3, h4⟩; refine ⟨h1, h2, left_ne_zero_of_mul h3, fun k ↦ ?_⟩
    have := h4 (k - m); rwa [mul_assoc, ← zpow_add₀ hq, add_sub_cancel] at this
  · rintro ⟨h1, h2, h3, h4⟩; refine ⟨h1, h2, mul_ne_zero h3 hqm, fun k ↦ ?_⟩
    rw [mul_assoc, ← zpow_add₀ hq]; exact h4 _

/-- The permutation `(z, y) ↦ (zq, y)`. -/
def n77_oo_EZ (q : ℂ) (hq : q ≠ 0) : Equiv.Perm (ℂ × ℂ) :=
  Equiv.prodCongr (Equiv.mulRight₀ q hq) (Equiv.refl ℂ)

/-- The permutation `(z, y) ↦ (z, yq)`. -/
def n77_oo_EY (q : ℂ) (hq : q ≠ 0) : Equiv.Perm (ℂ × ℂ) :=
  Equiv.prodCongr (Equiv.refl ℂ) (Equiv.mulRight₀ q hq)

lemma n77_oo_EZ_zpow {q : ℂ} (hq : q ≠ 0) (n : ℤ) (p : ℂ × ℂ) :
    (n77_oo_EZ q hq ^ n) p = (p.1 * q ^ n, p.2) := by
  induction n using Int.induction_on generalizing p with
  | zero => simp
  | succ i ih =>
    rw [zpow_add_one, Equiv.Perm.mul_apply, ih, zpow_add_one₀ hq]
    simp [n77_oo_EZ, mul_assoc, mul_comm q]
  | pred i ih =>
    rw [zpow_sub_one, Equiv.Perm.mul_apply, ih, zpow_sub_one₀ hq, Equiv.Perm.inv_def]
    simp [n77_oo_EZ, mul_assoc, mul_comm q⁻¹]

lemma n77_oo_EY_zpow {q : ℂ} (hq : q ≠ 0) (n : ℤ) (p : ℂ × ℂ) :
    (n77_oo_EY q hq ^ n) p = (p.1, p.2 * q ^ n) := by
  induction n using Int.induction_on generalizing p with
  | zero => simp
  | succ i ih =>
    rw [zpow_add_one, Equiv.Perm.mul_apply, ih, zpow_add_one₀ hq]
    simp [n77_oo_EY, mul_assoc, mul_comm q]
  | pred i ih =>
    rw [zpow_sub_one, Equiv.Perm.mul_apply, ih, zpow_sub_one₀ hq, Equiv.Perm.inv_def]
    simp [n77_oo_EY, mul_assoc, mul_comm q⁻¹]

open Classical in
/-- `𝐀_y` as a unit at good points (and `1` elsewhere). -/
def n77_oo_Au (q : ℂ) (p : ℂ × ℂ) : (Matrix (Fin 3) (Fin 3) ℂ)ˣ :=
  if h : n77_oo_good q p.1 p.2 then
    Matrix.nonsingInvUnit (n77_oo_A q p.2 p.1)
      (isUnit_iff_ne_zero.2 (n77_oo_A_det_ne h.1 h.2.2.1 h.2.1))
  else 1

lemma n77_oo_good_one {q z y : ℂ} (h : n77_oo_good q z y) : y ≠ 1 := by
  have := h.2.2.2 0; simpa using this

open Classical in
/-- `𝐁_y` as a unit at good points (and `1` elsewhere). -/
def n77_oo_Bu (q : ℂ) (p : ℂ × ℂ) : (Matrix (Fin 3) (Fin 3) ℂ)ˣ :=
  if h : n77_oo_good q p.1 p.2 then
    Matrix.nonsingInvUnit (n77_oo_B q p.2 p.1)
      (isUnit_iff_ne_zero.2 (n77_oo_B_det_ne h.1 h.2.2.1 (n77_oo_good_one h) h.2.1))
  else 1

lemma n77_oo_Au_val {q : ℂ} {p : ℂ × ℂ} (h : n77_oo_good q p.1 p.2) :
    (n77_oo_Au q p : Matrix (Fin 3) (Fin 3) ℂ) = n77_oo_A q p.2 p.1 := by
  rw [n77_oo_Au, dif_pos h]; rfl

lemma n77_oo_Au_inv {q : ℂ} {p : ℂ × ℂ} (h : n77_oo_good q p.1 p.2) :
    (↑(n77_oo_Au q p)⁻¹ : Matrix (Fin 3) (Fin 3) ℂ) = n77_oo_Ai q p.2 p.1 := by
  rw [n77_oo_Au, dif_pos h, ← n77_oo_A_inv h.1 h.2.2.1 h.2.1]; rfl

lemma n77_oo_Bu_val {q : ℂ} {p : ℂ × ℂ} (h : n77_oo_good q p.1 p.2) :
    (n77_oo_Bu q p : Matrix (Fin 3) (Fin 3) ℂ) = n77_oo_B q p.2 p.1 := by
  rw [n77_oo_Bu, dif_pos h]; rfl

lemma n77_oo_Bu_inv {q : ℂ} {p : ℂ × ℂ} (h : n77_oo_good q p.1 p.2) :
    (↑(n77_oo_Bu q p)⁻¹ : Matrix (Fin 3) (Fin 3) ℂ) = n77_oo_Bi q p.2 p.1 := by
  rw [n77_oo_Bu, dif_pos h, ← n77_oo_B_inv h.1 h.2.2.1 (n77_oo_good_one h) h.2.1]; rfl

lemma n77_oo_good_EZ {q : ℂ} (hq : q ≠ 0) (p : ℂ × ℂ) :
    n77_oo_good q (n77_oo_EZ q hq p).1 (n77_oo_EZ q hq p).2 ↔ n77_oo_good q p.1 p.2 :=
  n77_oo_good_mulZ hq q hq

lemma n77_oo_good_EZs {q : ℂ} (hq : q ≠ 0) (p : ℂ × ℂ) :
    n77_oo_good q ((n77_oo_EZ q hq).symm p).1 ((n77_oo_EZ q hq).symm p).2 ↔
      n77_oo_good q p.1 p.2 :=
  n77_oo_good_mulZ hq q⁻¹ (inv_ne_zero hq)

lemma n77_oo_good_EY {q : ℂ} (hq : q ≠ 0) (p : ℂ × ℂ) :
    n77_oo_good q (n77_oo_EY q hq p).1 (n77_oo_EY q hq p).2 ↔ n77_oo_good q p.1 p.2 := by
  have := n77_oo_good_mulY (z := p.1) (y := p.2) hq 1
  rwa [zpow_one] at this

lemma n77_oo_good_EYs {q : ℂ} (hq : q ≠ 0) (p : ℂ × ℂ) :
    n77_oo_good q ((n77_oo_EY q hq).symm p).1 ((n77_oo_EY q hq).symm p).2 ↔
      n77_oo_good q p.1 p.2 := by
  have := n77_oo_good_mulY (z := p.1) (y := p.2) hq (-1)
  rwa [zpow_neg_one] at this

lemma n77_oo_EZ_comm {q : ℂ} (hq : q ≠ 0) :
    n77_oo_EZ q hq * n77_oo_EY q hq = n77_oo_EY q hq * n77_oo_EZ q hq := by
  ext p <;> rfl

lemma n77_oo_AuBu_comm {q : ℂ} (hq : q ≠ 0) (p : ℂ × ℂ) :
    n77_oo_Au q p * n77_oo_Bu q (n77_oo_EZ q hq p) =
      n77_oo_Bu q p * n77_oo_Au q (n77_oo_EY q hq p) := by
  by_cases h : n77_oo_good q p.1 p.2
  · have h1 := (n77_oo_good_EZ hq p).2 h
    have h2 := (n77_oo_good_EY hq p).2 h
    ext1
    rw [Units.val_mul, Units.val_mul, n77_oo_Au_val h, n77_oo_Bu_val h1, n77_oo_Bu_val h,
      n77_oo_Au_val h2]
    exact n77_oo_AB_comm h.1 h.2.2.1 (n77_oo_good_one h) h.2.1
  · have h1 : ¬ n77_oo_good q (n77_oo_EZ q hq p).1 (n77_oo_EZ q hq p).2 :=
      fun h' ↦ h ((n77_oo_good_EZ hq p).1 h')
    have h2 : ¬ n77_oo_good q (n77_oo_EY q hq p).1 (n77_oo_EY q hq p).2 :=
      fun h' ↦ h ((n77_oo_good_EY hq p).1 h')
    rw [n77_oo_Au, n77_oo_Au, n77_oo_Bu, n77_oo_Bu, dif_neg h, dif_neg h1, dif_neg h2,
      dif_neg h]

lemma n77_oo_MA_eq {q : ℂ} (hq : q ≠ 0) (n : ℤ) {z y : ℂ} (h : n77_oo_good q z y) :
    n77_oo_MA q n z y = ↑(shiftCoc (n77_oo_EZ q hq) (n77_oo_Au q) n (z, y)) :=
  shiftProd_eq_shiftCoc (n77_oo_EZ q hq) (fun _ ↦ rfl) (fun _ ↦ rfl)
    (fun p ↦ n77_oo_good q p.1 p.2)
    (fun p hp ↦ ⟨(n77_oo_good_EZ hq p).2 hp, (n77_oo_good_EZs hq p).2 hp⟩) (n77_oo_Au q)
    (fun _ hp ↦ (n77_oo_Au_val hp).symm) (fun _ hp ↦ (n77_oo_Au_inv hp).symm) n h

lemma n77_oo_MB_eq {q : ℂ} (hq : q ≠ 0) (s : ℤ) {z y : ℂ} (h : n77_oo_good q z y) :
    n77_oo_MB q s z y = ↑(shiftCoc (n77_oo_EY q hq) (n77_oo_Bu q) s (z, y)) :=
  shiftProd_eq_shiftCoc (n77_oo_EY q hq) (fun _ ↦ rfl) (fun _ ↦ rfl)
    (fun p ↦ n77_oo_good q p.1 p.2)
    (fun p hp ↦ ⟨(n77_oo_good_EY hq p).2 hp, (n77_oo_good_EYs hq p).2 hp⟩) (n77_oo_Bu q)
    (fun _ hp ↦ (n77_oo_Bu_val hp).symm) (fun _ hp ↦ (n77_oo_Bu_inv hp).symm) s h

/-- At good points `𝐌_{n,s}` is the `ℤ²`-cocycle of the units `𝐀_y`, `𝐁_y`. -/
lemma n77_oo_M_eq {q : ℂ} (hq : q ≠ 0) (n s : ℤ) {z y : ℂ} (h : n77_oo_good q z y) :
    n77_oo_M q n s z y =
      ↑(shiftCoc2 (n77_oo_EZ q hq) (n77_oo_EY q hq) (n77_oo_Au q) (n77_oo_Bu q) n s (z, y)) := by
  have h' : n77_oo_good q (z * q ^ n) y := (n77_oo_good_mulZ hq _ (zpow_ne_zero n hq)).2 h
  rw [n77_oo_M, n77_oo_MA_eq hq n h, n77_oo_MB_eq hq s h', shiftCoc2, Units.val_mul,
    n77_oo_EZ_zpow]

/-- **The `ℤ²`-cocycle law** (v275 Lemma P373 (i)): at good points,
`𝐌_{n₁+n₂, s₁+s₂}(z, y) = 𝐌_{n₁,s₁}(z, y)·𝐌_{n₂,s₂}(zq^{n₁}, yq^{s₁})`. -/
theorem n77_oo_M_add {q z y : ℂ} (h : n77_oo_good q z y) (n₁ s₁ n₂ s₂ : ℤ) :
    n77_oo_M q (n₁ + n₂) (s₁ + s₂) z y =
      n77_oo_M q n₁ s₁ z y * n77_oo_M q n₂ s₂ (z * q ^ n₁) (y * q ^ s₁) := by
  have hq := h.1
  have h' : n77_oo_good q (z * q ^ n₁) (y * q ^ s₁) :=
    (n77_oo_good_mulZ hq _ (zpow_ne_zero _ hq)).2 ((n77_oo_good_mulY hq s₁).2 h)
  rw [n77_oo_M_eq hq _ _ h, n77_oo_M_eq hq _ _ h, n77_oo_M_eq hq _ _ h',
    shiftCoc2_add (n77_oo_EZ_comm hq) (n77_oo_AuBu_comm hq), Units.val_mul, n77_oo_EY_zpow,
    n77_oo_EZ_zpow]

/-- `𝐌_{n,s}(z, y)·𝐌_{−n,−s}(zqⁿ, yqˢ) = 1` at good points. -/
lemma n77_oo_M_mul_neg {q z y : ℂ} (h : n77_oo_good q z y) (n s : ℤ) :
    n77_oo_M q n s z y * n77_oo_M q (-n) (-s) (z * q ^ n) (y * q ^ s) = 1 := by
  rw [← n77_oo_M_add h, add_neg_cancel, add_neg_cancel, n77_oo_M_zero]

/-- `𝐌_{n,s}(z, y)⁻¹ = 𝐌_{−n,−s}(zqⁿ, yqˢ)` at good points. -/
lemma n77_oo_M_inv {q z y : ℂ} (h : n77_oo_good q z y) (n s : ℤ) :
    (n77_oo_M q n s z y)⁻¹ = n77_oo_M q (-n) (-s) (z * q ^ n) (y * q ^ s) :=
  Matrix.inv_eq_right_inv (n77_oo_M_mul_neg h n s)

lemma n77_oo_M_det_ne {q z y : ℂ} (h : n77_oo_good q z y) (n s : ℤ) :
    (n77_oo_M q n s z y).det ≠ 0 := by
  intro h0
  have := congrArg Matrix.det (n77_oo_M_mul_neg h n s)
  rw [Matrix.det_mul, h0, zero_mul, Matrix.det_one] at this
  exact zero_ne_one this

/-- **Uniqueness**: a family `N_{n,s}` satisfying the cocycle law at good points with
`N_{1,0} = 𝐀_y` and `N_{0,1} = 𝐁_y` is `𝐌`. -/
theorem n77_oo_M_unique {q : ℂ} (N : ℤ → ℤ → ℂ → ℂ → Matrix (Fin 3) (Fin 3) ℂ)
    (hN : ∀ z y, n77_oo_good q z y → ∀ n₁ s₁ n₂ s₂ : ℤ,
      N (n₁ + n₂) (s₁ + s₂) z y = N n₁ s₁ z y * N n₂ s₂ (z * q ^ n₁) (y * q ^ s₁))
    (h10 : ∀ z y, n77_oo_good q z y → N 1 0 z y = n77_oo_A q y z)
    (h01 : ∀ z y, n77_oo_good q z y → N 0 1 z y = n77_oo_B q y z)
    (n s : ℤ) {z y : ℂ} (h : n77_oo_good q z y) : N n s z y = n77_oo_M q n s z y := by
  have hq := h.1
  -- `N_{0,0} = 1`
  have h00 : ∀ z y, n77_oo_good q z y → N 0 0 z y = 1 := by
    intro z y hg
    have e := hN z y hg 0 0 1 0
    simp only [add_zero, zero_add, zpow_zero, mul_one] at e
    rw [h10 z y hg] at e
    have hA := n77_oo_A_mul_Ai hg.1 hg.2.2.1 hg.2.1
    calc N 0 0 z y = N 0 0 z y * (n77_oo_A q y z * n77_oo_Ai q y z) := by rw [hA, mul_one]
      _ = 1 := by rw [← mul_assoc, ← e, hA]
  -- along `n` with `s = 0`
  have hn : ∀ n : ℤ, ∀ z y, n77_oo_good q z y → N n 0 z y = n77_oo_M q n 0 z y := by
    intro n
    induction n using Int.induction_on with
    | zero => intro z y hg; rw [h00 z y hg, n77_oo_M_zero]
    | succ i ih =>
      intro z y hg
      have hg' := (n77_oo_good_mulZ hq _ (zpow_ne_zero (i : ℤ) hq)).2 hg
      have e := hN z y hg i 0 1 0
      rw [add_zero, zpow_zero, mul_one] at e
      have e3 := n77_oo_M_add hg i 0 1 0
      rw [add_zero, zpow_zero, mul_one, n77_oo_M_one_zero] at e3
      rw [e, ih z y hg, h10 _ _ hg', e3]
    | pred i ih =>
      intro z y hg
      have hg' := (n77_oo_good_mulZ hq _ (zpow_ne_zero (-(i : ℤ) - 1) hq)).2 hg
      have e := hN z y hg (-(i : ℤ) - 1) 0 1 0
      rw [add_zero, zpow_zero, mul_one, show -(i : ℤ) - 1 + 1 = -i by ring, ih z y hg,
        h10 _ _ hg'] at e
      have e2 := n77_oo_M_add hg (-(i : ℤ) - 1) 0 1 0
      rw [add_zero, zpow_zero, mul_one, show -(i : ℤ) - 1 + 1 = -i by ring,
        n77_oo_M_one_zero, e] at e2
      have hd := n77_oo_A_det_ne hq hg'.2.2.1 hg'.2.1
      have := congrArg (· * (n77_oo_A q y (z * q ^ (-(i : ℤ) - 1)))⁻¹) e2
      simpa [Matrix.mul_assoc, Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.2 hd)] using this
  -- along `s`
  have hs : ∀ s : ℤ, ∀ z y, n77_oo_good q z y → N 0 s z y = n77_oo_M q 0 s z y := by
    intro s
    induction s using Int.induction_on with
    | zero => intro z y hg; rw [h00 z y hg, n77_oo_M_zero]
    | succ i ih =>
      intro z y hg
      have hg' := (n77_oo_good_mulY hq (i : ℤ)).2 hg
      have e := hN z y hg 0 i 0 1
      rw [add_zero, zpow_zero, mul_one] at e
      have e3 := n77_oo_M_add hg 0 i 0 1
      rw [add_zero, zpow_zero, mul_one, n77_oo_M_zero_one] at e3
      rw [e, ih z y hg, h01 _ _ hg', e3]
    | pred i ih =>
      intro z y hg
      have hg' := (n77_oo_good_mulY hq (-(i : ℤ) - 1)).2 hg
      have e := hN z y hg 0 (-(i : ℤ) - 1) 0 1
      rw [add_zero, zpow_zero, mul_one, show -(i : ℤ) - 1 + 1 = -i by ring, ih z y hg,
        h01 _ _ hg'] at e
      have e2 := n77_oo_M_add hg 0 (-(i : ℤ) - 1) 0 1
      rw [add_zero, zpow_zero, mul_one, show -(i : ℤ) - 1 + 1 = -i by ring,
        n77_oo_M_zero_one, e] at e2
      have hd := n77_oo_B_det_ne hq hg'.2.2.1 (n77_oo_good_one hg') hg'.2.1
      have := congrArg (· * (n77_oo_B q (y * q ^ (-(i : ℤ) - 1)) z)⁻¹) e2
      simpa [Matrix.mul_assoc, Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.2 hd)] using this
  have hg' := (n77_oo_good_mulZ hq _ (zpow_ne_zero n hq)).2 h
  have e := hN z y h n 0 0 s
  rw [add_zero, zero_add, zpow_zero, mul_one] at e
  have e3 := n77_oo_M_add h n 0 0 s
  rw [add_zero, zero_add, zpow_zero, mul_one] at e3
  rw [e, hn n z y h, hs s _ _ hg', e3]

/-! ### Real coefficients and the first column -/

lemma n77_oo_A_map (q y z : ℂ) :
    (n77_oo_A q y z).map (starRingEnd ℂ) =
      n77_oo_A (starRingEnd ℂ q) (starRingEnd ℂ y) (starRingEnd ℂ z) := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [n77_oo_A]

lemma n77_oo_Ai_map (q y z : ℂ) :
    (n77_oo_Ai q y z).map (starRingEnd ℂ) =
      n77_oo_Ai (starRingEnd ℂ q) (starRingEnd ℂ y) (starRingEnd ℂ z) := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [n77_oo_Ai]

lemma n77_oo_B_map (q y z : ℂ) :
    (n77_oo_B q y z).map (starRingEnd ℂ) =
      n77_oo_B (starRingEnd ℂ q) (starRingEnd ℂ y) (starRingEnd ℂ z) := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [n77_oo_B]

lemma n77_oo_Bi_map (q y z : ℂ) :
    (n77_oo_Bi q y z).map (starRingEnd ℂ) =
      n77_oo_Bi (starRingEnd ℂ q) (starRingEnd ℂ y) (starRingEnd ℂ z) := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [n77_oo_Bi]

/-- **Real coefficients** (v275 Lemma P373 (i)): `conj 𝐌_{n,s}(z, y; q) = 𝐌_{n,s}(z̄, ȳ; q̄)`. -/
theorem n77_oo_M_conj (q : ℂ) (n s : ℤ) (z y : ℂ) :
    (n77_oo_M q n s z y).map (starRingEnd ℂ) =
      n77_oo_M (starRingEnd ℂ q) n s (starRingEnd ℂ z) (starRingEnd ℂ y) := by
  set ψ : Matrix (Fin 3) (Fin 3) ℂ →* Matrix (Fin 3) (Fin 3) ℂ :=
    (RingHom.mapMatrix (starRingEnd ℂ)).toMonoidHom
  set φ : ℂ × ℂ → ℂ × ℂ := fun p ↦ (starRingEnd ℂ p.1, starRingEnd ℂ p.2)
  have hA : ∀ m z y, ψ (n77_oo_MA q m z y) =
      n77_oo_MA (starRingEnd ℂ q) m (starRingEnd ℂ z) (starRingEnd ℂ y) := fun m z y ↦
    shiftProd_map φ ψ (fun p ↦ by simp [φ, n77_oo_eZ]) (fun p ↦ by simp [φ, n77_oo_eZi])
      (fun p ↦ n77_oo_A_map _ _ _) (fun p ↦ n77_oo_Ai_map _ _ _) m (z, y)
  have hB : ∀ m z y, ψ (n77_oo_MB q m z y) =
      n77_oo_MB (starRingEnd ℂ q) m (starRingEnd ℂ z) (starRingEnd ℂ y) := fun m z y ↦
    shiftProd_map φ ψ (fun p ↦ by simp [φ, n77_oo_eY]) (fun p ↦ by simp [φ, n77_oo_eYi])
      (fun p ↦ n77_oo_B_map _ _ _) (fun p ↦ n77_oo_Bi_map _ _ _) m (z, y)
  change ψ (n77_oo_M q n s z y) = _
  rw [n77_oo_M, map_mul, hA, hB, n77_oo_M, map_mul, map_zpow₀]

/-- Matrices with first column `(1, 0, 0)ᵀ`. -/
def n77_oo_colSub : Submonoid (Matrix (Fin 3) (Fin 3) ℂ) where
  carrier := {M | M 0 0 = 1 ∧ M 1 0 = 0 ∧ M 2 0 = 0}
  mul_mem' := by
    rintro M N ⟨h1, h2, h3⟩ ⟨k1, k2, k3⟩
    simp [Matrix.mul_apply, Fin.sum_univ_three, h1, h2, h3, k1, k2, k3]
  one_mem' := by simp

/-- **First column** (v275 Lemma P373 (i)): `𝐌_{n,s}` has first column `(1, 0, 0)ᵀ`. -/
theorem n77_oo_M_col (q : ℂ) (n s : ℤ) (z y : ℂ) :
    n77_oo_M q n s z y 0 0 = 1 ∧ n77_oo_M q n s z y 1 0 = 0 ∧ n77_oo_M q n s z y 2 0 = 0 := by
  have hA : n77_oo_MA q n z y ∈ n77_oo_colSub :=
    shiftProd_mem _ (fun p ↦ by simp [n77_oo_colSub, n77_oo_A])
      (fun p ↦ by simp [n77_oo_colSub, n77_oo_Ai]) n _
  have hB : n77_oo_MB q s (z * q ^ n) y ∈ n77_oo_colSub :=
    shiftProd_mem _ (fun p ↦ by simp [n77_oo_colSub, n77_oo_B])
      (fun p ↦ by simp [n77_oo_colSub, n77_oo_Bi]) s _
  exact n77_oo_colSub.mul_mem hA hB

/-! ### Holomorphy of the entries -/

section Diff

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]

/-- All entries of `t ↦ F t` are complex differentiable at `t₀`. -/
def n77_oo_DA (F : E → Matrix (Fin 3) (Fin 3) ℂ) (t₀ : E) : Prop :=
  ∀ i j, DifferentiableAt ℂ (fun t ↦ F t i j) t₀

lemma n77_oo_DA_mul {F G : E → Matrix (Fin 3) (Fin 3) ℂ} {t₀ : E} (hF : n77_oo_DA F t₀)
    (hG : n77_oo_DA G t₀) : n77_oo_DA (fun t ↦ F t * G t) t₀ := by
  intro i j
  simp only [Matrix.mul_apply, Fin.sum_univ_three]
  exact (((hF i 0).mul (hG 0 j)).add ((hF i 1).mul (hG 1 j))).add ((hF i 2).mul (hG 2 j))

lemma n77_oo_DA_one {t₀ : E} : n77_oo_DA (fun _ ↦ (1 : Matrix (Fin 3) (Fin 3) ℂ)) t₀ :=
  fun _ _ ↦ differentiableAt_const _

variable {qf zf yf : E → ℂ} {t₀ : E}

lemma n77_oo_DA_A (hq : DifferentiableAt ℂ qf t₀) (hz : DifferentiableAt ℂ zf t₀)
    (hy : DifferentiableAt ℂ yf t₀) (hq0 : qf t₀ ≠ 0) (hz0 : zf t₀ ≠ 0) (hy0 : yf t₀ ≠ 0) :
    n77_oo_DA (fun t ↦ n77_oo_A (qf t) (yf t) (zf t)) t₀ := by
  have h : DifferentiableAt ℂ (fun t ↦ 1 / (zf t * qf t * yf t)) t₀ := by
    fun_prop (disch := exact mul_ne_zero (mul_ne_zero hz0 hq0) hy0)
  have h' : DifferentiableAt ℂ (fun t ↦ 1 / yf t) t₀ := by fun_prop (disch := exact hy0)
  intro i j
  fin_cases i <;> fin_cases j <;> simp [n77_oo_A] <;> first
    | exact h | exact h.neg | exact h' | fun_prop

lemma n77_oo_DA_Ai (hq : DifferentiableAt ℂ qf t₀) (hz : DifferentiableAt ℂ zf t₀)
    (hy : DifferentiableAt ℂ yf t₀) : n77_oo_DA (fun t ↦ n77_oo_Ai (qf t) (yf t) (zf t)) t₀ := by
  intro i j
  fin_cases i <;> fin_cases j <;> simp [n77_oo_Ai] <;> fun_prop

lemma n77_oo_DA_B (hq : DifferentiableAt ℂ qf t₀) (hz : DifferentiableAt ℂ zf t₀)
    (hy : DifferentiableAt ℂ yf t₀) (hq0 : qf t₀ ≠ 0) (hz0 : zf t₀ ≠ 0) (hy1 : yf t₀ ≠ 1) :
    n77_oo_DA (fun t ↦ n77_oo_B (qf t) (yf t) (zf t)) t₀ := by
  have h1 : 1 - yf t₀ ≠ 0 := sub_ne_zero.2 (Ne.symm hy1)
  have hd : DifferentiableAt ℂ (fun t ↦ 1 - yf t) t₀ := (differentiableAt_const _).sub hy
  have h : DifferentiableAt ℂ (fun t ↦ 1 / (zf t * qf t * (1 - yf t))) t₀ := by
    fun_prop (disch := exact mul_ne_zero (mul_ne_zero hz0 hq0) h1)
  have h' : DifferentiableAt ℂ (fun t ↦ 1 / (1 - yf t)) t₀ := by fun_prop (disch := exact h1)
  have h'' : DifferentiableAt ℂ (fun t ↦ yf t / (1 - yf t)) t₀ := by
    fun_prop (disch := exact h1)
  intro i j
  fin_cases i <;> fin_cases j <;> simp [n77_oo_B] <;> first
    | exact h | exact h.neg | exact h' | exact h''.neg | fun_prop

lemma n77_oo_DA_Bi (hq : DifferentiableAt ℂ qf t₀) (hz : DifferentiableAt ℂ zf t₀)
    (hy : DifferentiableAt ℂ yf t₀) (hy0 : yf t₀ ≠ 0) :
    n77_oo_DA (fun t ↦ n77_oo_Bi (qf t) (yf t) (zf t)) t₀ := by
  have hd : DifferentiableAt ℂ (fun t ↦ 1 - yf t) t₀ := (differentiableAt_const _).sub hy
  have h1 : DifferentiableAt ℂ (fun t ↦ 1 / yf t) t₀ := by fun_prop (disch := exact hy0)
  have h2 : DifferentiableAt ℂ (fun t ↦ (1 - yf t) / yf t) t₀ := by
    fun_prop (disch := exact hy0)
  have h3 : DifferentiableAt ℂ (fun t ↦ zf t * qf t * (1 - yf t) / yf t) t₀ := by
    fun_prop (disch := exact hy0)
  intro i j
  fin_cases i <;> fin_cases j <;> simp [n77_oo_Bi] <;> first
    | exact h1 | exact h2.neg | exact h3 | fun_prop

lemma n77_oo_eZ_iter (q : ℂ) (k : ℕ) (p : ℂ × ℂ) : (n77_oo_eZ q)^[k] p = (p.1 * q ^ k, p.2) := by
  induction k generalizing p with
  | zero => simp
  | succ k ih =>
    rw [Function.iterate_succ_apply, ih]; ext <;> simp [n77_oo_eZ, pow_succ] <;> ring

lemma n77_oo_eZi_iter (q : ℂ) (k : ℕ) (p : ℂ × ℂ) :
    (n77_oo_eZi q)^[k] p = (p.1 * q⁻¹ ^ k, p.2) := by
  induction k generalizing p with
  | zero => simp
  | succ k ih =>
    rw [Function.iterate_succ_apply, ih]; ext <;> simp [n77_oo_eZi, pow_succ] <;> ring

lemma n77_oo_eY_iter (q : ℂ) (k : ℕ) (p : ℂ × ℂ) : (n77_oo_eY q)^[k] p = (p.1, p.2 * q ^ k) := by
  induction k generalizing p with
  | zero => simp
  | succ k ih =>
    rw [Function.iterate_succ_apply, ih]; ext <;> simp [n77_oo_eY, pow_succ] <;> ring

lemma n77_oo_eYi_iter (q : ℂ) (k : ℕ) (p : ℂ × ℂ) :
    (n77_oo_eYi q)^[k] p = (p.1, p.2 * q⁻¹ ^ k) := by
  induction k generalizing p with
  | zero => simp
  | succ k ih =>
    rw [Function.iterate_succ_apply, ih]; ext <;> simp [n77_oo_eYi, pow_succ] <;> ring

lemma n77_oo_DA_MA (hq : DifferentiableAt ℂ qf t₀) (hz : DifferentiableAt ℂ zf t₀)
    (hy : DifferentiableAt ℂ yf t₀) (hq0 : qf t₀ ≠ 0) (hz0 : zf t₀ ≠ 0) (hy0 : yf t₀ ≠ 0)
    (n : ℤ) : n77_oo_DA (fun t ↦ n77_oo_MA (qf t) n (zf t) (yf t)) t₀ := by
  rcases n with n | n
  · induction n with
    | zero => exact n77_oo_DA_one
    | succ k ih =>
      have e : ∀ t, n77_oo_MA (qf t) ((k + 1 : ℕ) : ℤ) (zf t) (yf t) =
          n77_oo_MA (qf t) (k : ℤ) (zf t) (yf t) *
            n77_oo_A (qf t) (yf t) (zf t * qf t ^ k) := fun t ↦ by
        rw [n77_oo_MA, shiftProd_natCast_succ, n77_oo_eZ_iter]; rfl
      change n77_oo_DA (fun t ↦ n77_oo_MA (qf t) ((k + 1 : ℕ) : ℤ) (zf t) (yf t)) t₀
      rw [funext e]
      exact n77_oo_DA_mul ih (n77_oo_DA_A hq (hz.mul (hq.pow k)) hy hq0
        (mul_ne_zero hz0 (pow_ne_zero k hq0)) hy0)
  · have e0 : ∀ m : ℕ, ∀ t, n77_oo_MA (qf t) (-(m : ℤ)) (zf t) (yf t) =
        shiftProdNat (n77_oo_eZi (qf t)) ((fun p ↦ n77_oo_Ai (qf t) p.2 p.1) ∘ n77_oo_eZi (qf t))
          m (zf t, yf t) := by
      intro m t; rcases m with _ | m
      · rfl
      · rfl
    have : n77_oo_DA (fun t ↦ n77_oo_MA (qf t) (-((n + 1 : ℕ) : ℤ)) (zf t) (yf t)) t₀ := by
      simp only [e0]
      induction n + 1 with
      | zero => exact n77_oo_DA_one
      | succ k ih =>
        simp only [shiftProdNat, Function.comp_apply, n77_oo_eZi_iter, n77_oo_eZi]
        exact n77_oo_DA_mul ih (n77_oo_DA_Ai hq ((hz.mul ((hq.inv hq0).pow k)).mul (hq.inv hq0))
          hy)
    exact this

lemma n77_oo_DA_MB (hq : DifferentiableAt ℂ qf t₀) (hz : DifferentiableAt ℂ zf t₀)
    (hy : DifferentiableAt ℂ yf t₀) (hq0 : qf t₀ ≠ 0) (hz0 : zf t₀ ≠ 0) (hy0 : yf t₀ ≠ 0)
    (s : ℤ) (hy1 : ∀ j : ℕ, (j : ℤ) < s → yf t₀ * qf t₀ ^ j ≠ 1) :
    n77_oo_DA (fun t ↦ n77_oo_MB (qf t) s (zf t) (yf t)) t₀ := by
  rcases s with s | s
  · induction s with
    | zero => exact n77_oo_DA_one
    | succ k ih =>
      have e : ∀ t, n77_oo_MB (qf t) ((k + 1 : ℕ) : ℤ) (zf t) (yf t) =
          n77_oo_MB (qf t) (k : ℤ) (zf t) (yf t) *
            n77_oo_B (qf t) (yf t * qf t ^ k) (zf t) := fun t ↦ by
        rw [n77_oo_MB, shiftProd_natCast_succ, n77_oo_eY_iter]; rfl
      change n77_oo_DA (fun t ↦ n77_oo_MB (qf t) ((k + 1 : ℕ) : ℤ) (zf t) (yf t)) t₀
      rw [funext e]
      simp only [Int.ofNat_eq_coe] at hy1 ih
      refine n77_oo_DA_mul (ih fun j hj ↦ hy1 j (by push_cast at hj ⊢; omega))
        (n77_oo_DA_B hq hz (hy.mul (hq.pow k)) hq0 hz0 (hy1 k (by push_cast; omega)))
  · have e0 : ∀ m : ℕ, ∀ t, n77_oo_MB (qf t) (-(m : ℤ)) (zf t) (yf t) =
        shiftProdNat (n77_oo_eYi (qf t)) ((fun p ↦ n77_oo_Bi (qf t) p.2 p.1) ∘ n77_oo_eYi (qf t))
          m (zf t, yf t) := by
      intro m t; rcases m with _ | m
      · rfl
      · rfl
    have : n77_oo_DA (fun t ↦ n77_oo_MB (qf t) (-((s + 1 : ℕ) : ℤ)) (zf t) (yf t)) t₀ := by
      simp only [e0]
      induction s + 1 with
      | zero => exact n77_oo_DA_one
      | succ k ih =>
        simp only [shiftProdNat, Function.comp_apply, n77_oo_eYi_iter, n77_oo_eYi]
        exact n77_oo_DA_mul ih (n77_oo_DA_Bi hq hz
          ((hy.mul ((hq.inv hq0).pow k)).mul (hq.inv hq0))
          (mul_ne_zero (mul_ne_zero hy0 (pow_ne_zero _ (inv_ne_zero hq0))) (inv_ne_zero hq0)))
    exact this

/-- **Holomorphy** (v275 Lemma P373 (i)): the entries of `𝐌_{n,s}(z, y; q)` are holomorphic
functions of holomorphic `(z, y, q)` wherever `q, z, y ≠ 0` and `yq^j ≠ 1` for `0 ≤ j < s`
(the denominators are monomials in `z, y, q` times the factors `1 − yq^j`). -/
theorem n77_oo_M_diff (hq : DifferentiableAt ℂ qf t₀) (hz : DifferentiableAt ℂ zf t₀)
    (hy : DifferentiableAt ℂ yf t₀) (hq0 : qf t₀ ≠ 0) (hz0 : zf t₀ ≠ 0) (hy0 : yf t₀ ≠ 0)
    (n s : ℤ) (hy1 : ∀ j : ℕ, (j : ℤ) < s → yf t₀ * qf t₀ ^ j ≠ 1) (i j : Fin 3) :
    DifferentiableAt ℂ (fun t ↦ n77_oo_M (qf t) n s (zf t) (yf t) i j) t₀ :=
  n77_oo_DA_mul (n77_oo_DA_MA hq hz hy hq0 hz0 hy0 n)
    (n77_oo_DA_MB (zf := fun t ↦ zf t * qf t ^ n) hq (hz.mul (hq.zpow (Or.inl hq0))) hy hq0
      (mul_ne_zero hz0 (zpow_ne_zero n hq0)) hy0 s hy1) i j

end Diff

/-! ### At points `P = (x, a, c₀)` -/

open MockTheta.Z9 MockTheta.N34 MockTheta.N54 in
lemma n77_oo_e_add_zmul (a x : ℂ) (n : ℤ) :
    cexp (2 * Real.pi * I * (a + n * x)) = cexp (2 * Real.pi * I * a) * z9_Q x ^ n := by
  rw [z9_Q, ← Complex.exp_int_mul, ← Complex.exp_add]; ring_nf

open MockTheta.Z9 MockTheta.N34 MockTheta.N54 in
lemma n77_oo_yv_add_zmul (x c₀ : ℂ) (s : ℤ) :
    n34_l_yv x (c₀ + s * x) = n34_l_yv x c₀ * z9_Q x ^ s := by
  rw [n34_l_yv, n34_l_yv, z9_Q, ← Complex.exp_int_mul, mul_add, Complex.exp_add]; ring_nf

/-- Good points `P`: `y q^k ≠ 1` for all `k ∈ ℤ` (`q, z, y ≠ 0` always hold). -/
def n77_oo_goodP (x c₀ : ℂ) : Prop :=
  ∀ k : ℤ, MockTheta.N34.n34_l_yv x c₀ * MockTheta.Z9.z9_Q x ^ k ≠ 1

open MockTheta.Z9 MockTheta.N34 MockTheta.N54 in
lemma n77_oo_good_of {x : ℂ} (a : ℂ) {c₀ : ℂ} (h : n77_oo_goodP x c₀) :
    n77_oo_good (z9_Q x) (cexp (2 * Real.pi * I * a)) (n34_l_yv x c₀) :=
  ⟨Complex.exp_ne_zero _, Complex.exp_ne_zero _, n54_y_yv_ne x c₀, h⟩

/-- **The cocycle law at points**: for good `P`,
`𝐌_{n₁+n₂, s₁+s₂}(P) = 𝐌_{n₁,s₁}(P)·𝐌_{n₂,s₂}(σ_x^{n₁}τ_x^{s₁}P)`. -/
theorem n77_oo_MP_add {x a c₀ : ℂ} (h : n77_oo_goodP x c₀) (n₁ s₁ n₂ s₂ : ℤ) :
    n77_oo_MP (n₁ + n₂) (s₁ + s₂) x a c₀ =
      n77_oo_MP n₁ s₁ x a c₀ * n77_oo_MP n₂ s₂ x (a + n₁ * x) (c₀ + s₁ * x) := by
  rw [n77_oo_MP, n77_oo_MP, n77_oo_MP, n77_oo_M_add (n77_oo_good_of a h), n77_oo_e_add_zmul,
    n77_oo_yv_add_zmul]

/-- The good condition is invariant under `τ_x`. -/
lemma n77_oo_goodP_add {x c₀ : ℂ} (h : n77_oo_goodP x c₀) (s : ℤ) :
    n77_oo_goodP x (c₀ + s * x) := by
  intro k
  have hq : MockTheta.Z9.z9_Q x ≠ 0 := Complex.exp_ne_zero _
  rw [n77_oo_yv_add_zmul, mul_assoc, ← zpow_add₀ hq]
  exact h _

lemma n77_oo_MP_one_zero (x a c₀ : ℂ) : n77_oo_MP 1 0 x a c₀ = n77_oo_AP x a c₀ :=
  n77_oo_M_one_zero _ _ _

lemma n77_oo_MP_zero_one (x a c₀ : ℂ) : n77_oo_MP 0 1 x a c₀ = n77_oo_BP x a c₀ :=
  n77_oo_M_zero_one _ _ _

/-- `𝐌_{n,s}` is invariant under `σ₁`, `τ₁` and `T`. -/
lemma n77_oo_MP_inv1 (n s : ℤ) (x a c₀ : ℂ) :
    n77_oo_MP n s x (a + 1) c₀ = n77_oo_MP n s x a c₀ ∧
    n77_oo_MP n s x a (c₀ + 1) = n77_oo_MP n s x a c₀ ∧
    n77_oo_MP n s (x + 1) a c₀ = n77_oo_MP n s x a c₀ := by
  have e1 : ∀ t : ℂ, cexp (2 * Real.pi * I * (t + 1)) = cexp (2 * Real.pi * I * t) := fun t ↦ by
    rw [mul_add, mul_one, Complex.exp_add, Complex.exp_two_pi_mul_I, mul_one]
  refine ⟨by rw [n77_oo_MP, n77_oo_MP, e1], ?_, ?_⟩
  · rw [n77_oo_MP, n77_oo_MP, MockTheta.N34.n34_l_yv, MockTheta.N34.n34_l_yv, e1]
  · simp only [n77_oo_MP, MockTheta.N34.n34_l_yv, MockTheta.Z9.z9_Q, e1]

open MockTheta.Z9 MockTheta.N34 MockTheta.N54 in
/-- Real coefficients at points: `conj 𝐌_{n,s}(ρ₀P) = 𝐌_{n,s}(P)`, `ρ₀P = (−x̄, 1 − ā, −c̄₀)`. -/
lemma n77_oo_MP_conj (n s : ℤ) (x a c₀ : ℂ) :
    (n77_oo_MP n s (-(starRingEnd ℂ x)) (1 - starRingEnd ℂ a) (-(starRingEnd ℂ c₀))).map
      (starRingEnd ℂ) = n77_oo_MP n s x a c₀ := by
  rw [n77_oo_MP, n77_oo_M_conj, n77_oo_MP]
  have e : ∀ t : ℂ, starRingEnd ℂ (cexp (2 * Real.pi * I * t)) =
      cexp (2 * Real.pi * I * -(starRingEnd ℂ t)) := n54_y_conj_cexp2
  have e1 : cexp (2 * Real.pi * I * (a - 1)) = cexp (2 * Real.pi * I * a) := by
    rw [mul_sub, mul_one, Complex.exp_sub, Complex.exp_two_pi_mul_I, div_one]
  congr 1
  · rw [z9_Q, e, z9_Q]; simp
  · rw [e]; simp only [map_sub, map_one, Complex.conj_conj, neg_sub]; exact e1
  · rw [n34_l_yv, n34_l_yv, map_mul, map_neg, z9_Q, z9_Q, e, e]; simp

open MockTheta.Z9 MockTheta.N34 MockTheta.N54 in
/-- **The commutation at points** (v275 Lemma P373 (i)):
`𝐀_y(P)·𝐁_y(σ_xP) = 𝐁_y(P)·𝐀_y(τ_xP)` wherever `y ≠ 1`. -/
theorem n77_oo_APBP_comm {x a c₀ : ℂ} (hy1 : n34_l_yv x c₀ ≠ 1) :
    n77_oo_AP x a c₀ * n77_oo_BP x (a + x) c₀ = n77_oo_BP x a c₀ * n77_oo_AP x a (c₀ + x) := by
  have ez := n77_oo_e_add_zmul a x 1
  have ey := n77_oo_yv_add_zmul x c₀ 1
  simp only [Int.cast_one, one_mul, zpow_one] at ez ey
  rw [n77_oo_AP, n77_oo_BP, n77_oo_BP, n77_oo_AP, ez, ey]
  exact n77_oo_AB_comm (Complex.exp_ne_zero _) (n54_y_yv_ne x c₀) hy1 (Complex.exp_ne_zero _)

open MockTheta.Z9 MockTheta.N34 MockTheta.N37 MockTheta.N54 in
/-- **v275 Lemma P373 (i).** For `Im x > 0` the frame `𝐉(P)` (`n37_frame`) satisfies
`𝐉(σ₁P) = Π𝐉(P)`, `𝐉(τ₁P) = Π𝐉(P)`, `𝐉(σ_xP) = Λ_σ(P)𝐉(P)𝐀_y(P)` and, where `y ≠ 1`,
`𝐉(τ_xP) = Λ_τ(P)𝐉(P)𝐁_y(P)`; `𝐀_y(P)𝐁_y(σ_xP) = 𝐁_y(P)𝐀_y(τ_xP)` where `y ≠ 1`; the rational
matrices `𝐌_{n,s}` (`n77_oo_M`, depending only on `(z, y, q)`) have `𝐌_{1,0} = 𝐀_y`,
`𝐌_{0,1} = 𝐁_y`, satisfy the `ℤ²`-cocycle law at good points and are the unique such family,
have real coefficients and first column `(1, 0, 0)ᵀ`, and are holomorphic in `(q, z, y)` wherever
`q, z, y ≠ 0` and `1 − yq^j ≠ 0` (`0 ≤ j < s`).

Scope: `P = (x, a, c₀)` in Lean coordinates (`a = a₀ + ½`, `c₀ = κ − x/2`); "meromorphically in
`κ`" for `τ_x` is the identity at every `κ` with `y ≠ 1` (`𝐁_y` has a pole at `y = 1`). The
cocycle law and uniqueness are stated at good points (`q, z, y ≠ 0`, `y ∉ q^ℤ`), where all the
step matrices are invertible; the denominators are described by the holomorphy statement.
[formalises: v275 Lemma P373 (i)] -/
theorem n77_oo_P373_i :
    (∀ x a c₀ : ℂ, 0 < x.im →
      n37_frame x (a + 1) c₀ = n77_oo_Pi * n37_frame x a c₀ ∧
      n37_frame x a (c₀ + 1) = n77_oo_Pi * n37_frame x a c₀ ∧
      n37_frame x (a + x) c₀ = n77_oo_LsP x a c₀ * n37_frame x a c₀ * n77_oo_AP x a c₀ ∧
      (n34_l_yv x c₀ ≠ 1 →
        n37_frame x a (c₀ + x) = n77_oo_LtP x a c₀ * n37_frame x a c₀ * n77_oo_BP x a c₀)) ∧
    (∀ x a c₀ : ℂ, n34_l_yv x c₀ ≠ 1 →
      n77_oo_AP x a c₀ * n77_oo_BP x (a + x) c₀ = n77_oo_BP x a c₀ * n77_oo_AP x a (c₀ + x)) ∧
    (∀ q z y : ℂ, n77_oo_M q 1 0 z y = n77_oo_A q y z ∧ n77_oo_M q 0 1 z y = n77_oo_B q y z) ∧
    (∀ q z y : ℂ, n77_oo_good q z y → ∀ n₁ s₁ n₂ s₂ : ℤ,
      n77_oo_M q (n₁ + n₂) (s₁ + s₂) z y =
        n77_oo_M q n₁ s₁ z y * n77_oo_M q n₂ s₂ (z * q ^ n₁) (y * q ^ s₁)) ∧
    (∀ (q : ℂ) (N : ℤ → ℤ → ℂ → ℂ → Matrix (Fin 3) (Fin 3) ℂ),
      (∀ z y, n77_oo_good q z y → ∀ n₁ s₁ n₂ s₂ : ℤ,
        N (n₁ + n₂) (s₁ + s₂) z y = N n₁ s₁ z y * N n₂ s₂ (z * q ^ n₁) (y * q ^ s₁)) →
      (∀ z y, n77_oo_good q z y → N 1 0 z y = n77_oo_A q y z) →
      (∀ z y, n77_oo_good q z y → N 0 1 z y = n77_oo_B q y z) →
      ∀ (n s : ℤ) (z y : ℂ), n77_oo_good q z y → N n s z y = n77_oo_M q n s z y) ∧
    (∀ (q : ℂ) (n s : ℤ) (z y : ℂ), (n77_oo_M q n s z y).map (starRingEnd ℂ) =
      n77_oo_M (starRingEnd ℂ q) n s (starRingEnd ℂ z) (starRingEnd ℂ y)) ∧
    (∀ (q : ℂ) (n s : ℤ) (z y : ℂ),
      n77_oo_M q n s z y 0 0 = 1 ∧ n77_oo_M q n s z y 1 0 = 0 ∧ n77_oo_M q n s z y 2 0 = 0) ∧
    (∀ (n s : ℤ) (p : ℂ × ℂ × ℂ), p.1 ≠ 0 → p.2.1 ≠ 0 → p.2.2 ≠ 0 →
      (∀ j : ℕ, (j : ℤ) < s → p.2.2 * p.1 ^ j ≠ 1) → ∀ i j : Fin 3,
      DifferentiableAt ℂ (fun t : ℂ × ℂ × ℂ ↦ n77_oo_M t.1 n s t.2.1 t.2.2 i j) p) :=
  ⟨fun x a c₀ hx ↦ ⟨n77_oo_frame_s1 x a c₀, n77_oo_frame_t1 x a c₀, n77_oo_frame_sx hx a c₀,
      n77_oo_frame_tx hx a c₀⟩,
    fun _ _ _ hy ↦ n77_oo_APBP_comm hy,
    fun q z y ↦ ⟨n77_oo_M_one_zero q z y, n77_oo_M_zero_one q z y⟩,
    fun _ _ _ h ↦ n77_oo_M_add h,
    fun _ N hN h10 h01 n s _ _ h ↦ n77_oo_M_unique N hN h10 h01 n s h,
    n77_oo_M_conj, n77_oo_M_col,
    fun n s p h1 h2 h3 h4 i j ↦ n77_oo_M_diff (by fun_prop) (by fun_prop) (by fun_prop) h1 h2 h3
      n s h4 i j⟩

end MockTheta.N77
