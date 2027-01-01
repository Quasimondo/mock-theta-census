module

public import Mathlib.LinearAlgebra.ExteriorPower.Basic
public import Mathlib.LinearAlgebra.TensorProduct.Basic
public import Mathlib.Data.Finsupp.Basic
public import MockTheta.Z8U
public import QSeries.Analytic.BlochWigner
import Mathlib.Tactic

/-!
# v183 Lemma P177: the saddles as elements of the Bloch group (the algebra)

* (i) `Λ²(F^×) ⊗ ℚ` is modelled as `⋀[ℚ]^2 M` with `M = ℚ ⊗[ℤ] Additive Fˣ` (`n75_FQ`); the class
  of `z ≠ 0` is `1 ⊗ z` (`n75_vec`, `0` for `z = 0`), so roots of unity, in particular `±1`, map
  to `0`. `z ∧ w` is `n75_wedge z w`. For a solution `(x, y)` of
  `(1 + x)^{ε₁} = s₁x^a y^b`, `(1 + y)^{ε₂} = s₂x^b y^c` (signs `s_i` roots of unity):
  `ε₁·(−x) ∧ (1 + x) + ε₂·(−y) ∧ (1 + y) = 0`; in one variable `(−x) ∧ (1 + x) = 0`. With
  `δ[z] = z ∧ (1 − z)` on `ℤ[F]` (`n75_delta`) this says `δξ = 0` for `ξ = ε₁[−x] + ε₂[−y]`.
* (ii) `k_c(V) = −cV²/2 + Li₂(−e^{−V}) + π²/12` has its maximum on `V ≥ 0` at `v_c = −log y_c`,
  `y_c ∈ (0, 1)` the unique positive root of `y^c(1 + y) = 1`, and
  `k_c(v_c) = π²/12 + L(−y_c)` with the Rogers dilogarithm `L(x) = Li₂(x) + ½·log|x|·log(1 − x)`;
  for `c = 1`: `π²/60`.
* (iii) the mirror `x → 1/x` maps the equation `σx^α y^b = 1 + x` to `σX^{α−1}y^{−b}(1 + X) = 1`,
  `δ[1/z] = −δ[z]`, so `δ` of the mirror element `−[−1/x] + ε₂[−y]` is `δξ`, and
  `D(1/z) = −D(z)` for the Bloch–Wigner function.
-/

@[expose] public section

open TensorProduct
open scoped Real

noncomputable section

namespace MockTheta.N75

open MockTheta.V189

/-! ### (i) The model of `Λ²(F^×) ⊗ ℚ` -/

/-- `F^× ⊗ ℚ`, as the `ℚ`-module `ℚ ⊗[ℤ] Additive Fˣ`. -/
abbrev n75_FQ (F : Type*) [Field F] := ℚ ⊗[ℤ] Additive Fˣ

variable {F : Type*} [Field F]

open Classical in
/-- The class of `z ∈ F` in `F^× ⊗ ℚ` (`0` for `z = 0`). -/
def n75_vec (z : F) : n75_FQ F :=
  if h : z = 0 then 0 else (1 : ℚ) ⊗ₜ Additive.ofMul (Units.mk0 z h)

/-- `z ∧ w` in `⋀[ℚ]^2 (F^× ⊗ ℚ)`. -/
def n75_wedge (z w : F) : ⋀[ℚ]^2 (n75_FQ F) := exteriorPower.ιMulti ℚ 2 ![n75_vec z, n75_vec w]

lemma n75_wedge_coe (z w : F) : (n75_wedge z w : ExteriorAlgebra ℚ (n75_FQ F)) =
    ExteriorAlgebra.ι ℚ (n75_vec z) * ExteriorAlgebra.ι ℚ (n75_vec w) := by
  simp [n75_wedge, ExteriorAlgebra.ιMulti_apply]

lemma n75_vec_ne {z : F} (h : z ≠ 0) :
    n75_vec z = (1 : ℚ) ⊗ₜ Additive.ofMul (Units.mk0 z h) := by
  simp [n75_vec, h]

lemma n75_vec_zero : n75_vec (0 : F) = 0 := by
  simp [n75_vec]

lemma n75_vec_mul {u v : F} (hu : u ≠ 0) (hv : v ≠ 0) :
    n75_vec (u * v) = n75_vec u + n75_vec v := by
  rw [n75_vec_ne (mul_ne_zero hu hv), n75_vec_ne hu, n75_vec_ne hv, ← tmul_add, ← ofMul_mul]
  congr 2
  ext
  simp

lemma n75_vec_zpow {u : F} (hu : u ≠ 0) (n : ℤ) : n75_vec (u ^ n) = n • n75_vec u := by
  rw [n75_vec_ne (zpow_ne_zero n hu), n75_vec_ne hu, ← tmul_smul]
  congr 1
  rw [← ofMul_zpow]
  congr 1
  ext
  simp

lemma n75_vec_pow {u : F} (hu : u ≠ 0) (n : ℕ) : n75_vec (u ^ n) = n • n75_vec u := by
  have := n75_vec_zpow hu n
  rw [zpow_natCast] at this
  rw [this, natCast_zsmul]

lemma n75_vec_one : n75_vec (1 : F) = 0 := by
  have h := n75_vec_mul (one_ne_zero (α := F)) one_ne_zero
  rw [mul_one] at h
  simpa using h

/-- Roots of unity (in particular `±1`) die in `F^× ⊗ ℚ`. -/
lemma n75_vec_root {s : F} {n : ℕ} (hn : 0 < n) (hs : s ^ n = 1) : n75_vec s = 0 := by
  have hs0 : s ≠ 0 := by rintro rfl; simp [zero_pow hn.ne'] at hs
  have h := n75_vec_pow hs0 n
  rw [hs, n75_vec_one] at h
  have h2 : (n : ℚ) • n75_vec s = 0 := by rw [Nat.cast_smul_eq_nsmul]; exact h.symm
  exact (smul_eq_zero.mp h2).resolve_left (by exact_mod_cast hn.ne')

lemma n75_vec_neg_one : n75_vec (-1 : F) = 0 := n75_vec_root two_pos (by norm_num)

lemma n75_vec_neg (u : F) : n75_vec (-u) = n75_vec u := by
  rcases eq_or_ne u 0 with rfl | hu
  · simp
  rw [neg_eq_neg_one_mul, n75_vec_mul (by norm_num) hu, n75_vec_neg_one, zero_add]

lemma n75_vec_inv (u : F) : n75_vec u⁻¹ = -n75_vec u := by
  rcases eq_or_ne u 0 with rfl | hu
  · simp [n75_vec_zero]
  have := n75_vec_zpow hu (-1)
  rw [zpow_neg_one] at this
  rw [this, neg_one_zsmul]

/-- Shorthand for the product `ι a * ι b` in the exterior algebra. -/
local notation "ιι" a:max b:max => ExteriorAlgebra.ι ℚ a * ExteriorAlgebra.ι ℚ b

lemma n75_wedge_zsmul (z w : F) (n : ℤ) :
    ((n • n75_wedge z w : ⋀[ℚ]^2 (n75_FQ F)) : ExteriorAlgebra ℚ (n75_FQ F)) =
      ιι (n75_vec z) (n • n75_vec w) := by
  rw [Submodule.coe_smul_of_tower, n75_wedge_coe, map_zsmul, mul_smul_comm]

/-- **Lemma P177 (i)**, two variables: for `x, y, 1 + x, 1 + y ≠ 0`, roots of unity `s₁, s₂`
and `(1 + x)^{ε₁} = s₁x^a y^b`, `(1 + y)^{ε₂} = s₂x^b y^c`:
`ε₁·(−x) ∧ (1 + x) + ε₂·(−y) ∧ (1 + y) = 0` in `⋀[ℚ]^2 (F^× ⊗ ℚ)`. -/
theorem n75_P177_i_two {x y s₁ s₂ : F} {ε₁ ε₂ a b c : ℤ} {n₁ n₂ : ℕ} (hx : x ≠ 0) (hy : y ≠ 0)
    (hx1 : 1 + x ≠ 0) (hy1 : 1 + y ≠ 0) (hn₁ : 0 < n₁) (hs₁ : s₁ ^ n₁ = 1) (hn₂ : 0 < n₂)
    (hs₂ : s₂ ^ n₂ = 1) (e₁ : (1 + x) ^ ε₁ = s₁ * x ^ a * y ^ b)
    (e₂ : (1 + y) ^ ε₂ = s₂ * x ^ b * y ^ c) :
    ε₁ • n75_wedge (-x) (1 + x) + ε₂ • n75_wedge (-y) (1 + y) = 0 := by
  have hs₁0 : s₁ ≠ 0 := by rintro rfl; simp [zero_pow hn₁.ne'] at hs₁
  have hs₂0 : s₂ ≠ 0 := by rintro rfl; simp [zero_pow hn₂.ne'] at hs₂
  have v₁ : ε₁ • n75_vec (1 + x) = a • n75_vec x + b • n75_vec y := by
    rw [← n75_vec_zpow hx1, e₁, n75_vec_mul (mul_ne_zero hs₁0 (zpow_ne_zero _ hx))
      (zpow_ne_zero _ hy), n75_vec_mul hs₁0 (zpow_ne_zero _ hx), n75_vec_root hn₁ hs₁,
      n75_vec_zpow hx, n75_vec_zpow hy, zero_add]
  have v₂ : ε₂ • n75_vec (1 + y) = b • n75_vec x + c • n75_vec y := by
    rw [← n75_vec_zpow hy1, e₂, n75_vec_mul (mul_ne_zero hs₂0 (zpow_ne_zero _ hx))
      (zpow_ne_zero _ hy), n75_vec_mul hs₂0 (zpow_ne_zero _ hx), n75_vec_root hn₂ hs₂,
      n75_vec_zpow hx, n75_vec_zpow hy, zero_add]
  apply Subtype.ext
  rw [Submodule.coe_add, n75_wedge_zsmul, n75_wedge_zsmul, v₁, v₂, n75_vec_neg, n75_vec_neg,
    Submodule.coe_zero]
  simp only [map_add, map_zsmul, mul_add, mul_smul_comm, ExteriorAlgebra.ι_sq_zero, smul_zero,
    zero_add, add_zero]
  rw [← smul_add, ExteriorAlgebra.ι_add_mul_swap, smul_zero]

/-- **Lemma P177 (i)**, one variable: for `x, 1 + x ≠ 0`, `ε ≠ 0`, a root of unity `s` and
`(1 + x)^ε = s·x^c`: `(−x) ∧ (1 + x) = 0`. -/
theorem n75_P177_i_one {x s : F} {ε c : ℤ} {n : ℕ} (hx : x ≠ 0) (hx1 : 1 + x ≠ 0) (hε : ε ≠ 0)
    (hn : 0 < n) (hs : s ^ n = 1) (e : (1 + x) ^ ε = s * x ^ c) :
    n75_wedge (-x) (1 + x) = 0 := by
  have hs0 : s ≠ 0 := by rintro rfl; simp [zero_pow hn.ne'] at hs
  have v : ε • n75_vec (1 + x) = c • n75_vec x := by
    rw [← n75_vec_zpow hx1, e, n75_vec_mul hs0 (zpow_ne_zero _ hx), n75_vec_root hn hs,
      n75_vec_zpow hx, zero_add]
  have h : ε • n75_wedge (-x) (1 + x) = 0 := by
    apply Subtype.ext
    rw [n75_wedge_zsmul, v, n75_vec_neg, Submodule.coe_zero, map_zsmul, mul_smul_comm,
      ExteriorAlgebra.ι_sq_zero, smul_zero]
  have h2 : (ε : ℚ) • n75_wedge (-x) (1 + x) = 0 := by rw [Int.cast_smul_eq_zsmul]; exact h
  exact (smul_eq_zero.mp h2).resolve_left (by exact_mod_cast hε)

/-- The map `δ : ℤ[F] → ⋀[ℚ]^2 (F^× ⊗ ℚ)`, `[z] ↦ z ∧ (1 − z)`, whose kernel modulo the
five-term relations is the Bloch group (tensored with `ℚ`). -/
def n75_delta : (F →₀ ℤ) →+ ⋀[ℚ]^2 (n75_FQ F) :=
  Finsupp.liftAddHom fun z ↦ zmultiplesHom _ (n75_wedge z (1 - z))

lemma n75_delta_single (z : F) (n : ℤ) :
    n75_delta (Finsupp.single z n) = n • n75_wedge z (1 - z) := by
  simp [n75_delta]

/-- **Lemma P177 (i)** in terms of `δ`: `ξ = ε₁[−x] + ε₂[−y]` has `δξ = 0`. -/
theorem n75_P177_i_delta {x y s₁ s₂ : F} {ε₁ ε₂ a b c : ℤ} {n₁ n₂ : ℕ} (hx : x ≠ 0)
    (hy : y ≠ 0) (hx1 : 1 + x ≠ 0) (hy1 : 1 + y ≠ 0) (hn₁ : 0 < n₁) (hs₁ : s₁ ^ n₁ = 1)
    (hn₂ : 0 < n₂) (hs₂ : s₂ ^ n₂ = 1) (e₁ : (1 + x) ^ ε₁ = s₁ * x ^ a * y ^ b)
    (e₂ : (1 + y) ^ ε₂ = s₂ * x ^ b * y ^ c) :
    n75_delta (Finsupp.single (-x) ε₁ + Finsupp.single (-y) ε₂) = 0 := by
  rw [map_add, n75_delta_single, n75_delta_single, sub_neg_eq_add, sub_neg_eq_add]
  exact n75_P177_i_two hx hy hx1 hy1 hn₁ hs₁ hn₂ hs₂ e₁ e₂

/-- Scope: `Λ²(F^×) ⊗ ℚ` is `⋀[ℚ]^2 (ℚ ⊗[ℤ] Additive Fˣ)`, `F` any field. The signs `s₁, s₂`
may be any roots of unity (the text: `±1`), `ε₁, ε₂, a, b, c` any integers. Not formalised: the
Bloch group itself (the five-term relations) and the volume as a Bloch–Wigner value (classical).
[formalises: v183 Lemma P177 (i)] -/
theorem n75_P177_i {x y s₁ s₂ : F} {ε₁ ε₂ a b c : ℤ} {n₁ n₂ : ℕ} (hx : x ≠ 0) (hy : y ≠ 0)
    (hx1 : 1 + x ≠ 0) (hy1 : 1 + y ≠ 0) (hn₁ : 0 < n₁) (hs₁ : s₁ ^ n₁ = 1) (hn₂ : 0 < n₂)
    (hs₂ : s₂ ^ n₂ = 1) (e₁ : (1 + x) ^ ε₁ = s₁ * x ^ a * y ^ b)
    (e₂ : (1 + y) ^ ε₂ = s₂ * x ^ b * y ^ c) :
    (ε₁ • n75_wedge (-x) (1 + x) + ε₂ • n75_wedge (-y) (1 + y) = 0 ∧
      n75_delta (Finsupp.single (-x) ε₁ + Finsupp.single (-y) ε₂) = 0) ∧
    ∀ {z t : F} {ε d : ℤ} {n : ℕ}, z ≠ 0 → 1 + z ≠ 0 → ε ≠ 0 → 0 < n → t ^ n = 1 →
      (1 + z) ^ ε = t * z ^ d → n75_wedge (-z) (1 + z) = 0 :=
  ⟨⟨n75_P177_i_two hx hy hx1 hy1 hn₁ hs₁ hn₂ hs₂ e₁ e₂,
    n75_P177_i_delta hx hy hx1 hy1 hn₁ hs₁ hn₂ hs₂ e₁ e₂⟩,
    fun hz hz1 hε hn ht e ↦ n75_P177_i_one hz hz1 hε hn ht e⟩

/-! ### (ii) The exponent `k_c(v_c)` and the Rogers dilogarithm -/

/-- `k_c(V) = −cV²/2 + Li₂(−e^{−V}) + π²/12`. -/
def n75_k (c : ℕ) (V : ℝ) : ℝ := -(c : ℝ) * V ^ 2 / 2 + Li2R (-Real.exp (-V)) + π ^ 2 / 12

/-- The Rogers dilogarithm `L(x) = Li₂(x) + ½·log|x|·log(1 − x)` (Mathlib's `Real.log` is
`log|x|`), used here for `−1 ≤ x < 0`. -/
def n75_rogersL (x : ℝ) : ℝ := Li2R x + Real.log x * Real.log (1 - x) / 2

/-- The identity of (ii) at a positive root of `y^c(1 + y) = 1`. -/
theorem n75_k_root {c : ℕ} {y : ℝ} (hy : 0 < y) (h : y ^ c * (1 + y) = 1) :
    n75_k c (-Real.log y) = π ^ 2 / 12 + n75_rogersL (-y) := by
  have hl : (c : ℝ) * Real.log y + Real.log (1 + y) = 0 := by
    have := congrArg Real.log h
    rwa [Real.log_mul (by positivity) (by positivity), Real.log_pow, Real.log_one] at this
  rw [n75_k, n75_rogersL, neg_neg, Real.exp_log hy, Real.log_neg_eq_log, sub_neg_eq_add]
  linear_combination (-(Real.log y) / 2) * hl

lemma n75_root_exists_unique {c : ℕ} (hc0 : 0 < c) :
    ∃! y : ℝ, 0 < y ∧ y ^ c * (1 + y) = 1 := by
  have hmono : StrictMonoOn (fun y : ℝ ↦ y ^ c * (1 + y)) (Set.Ici 0) := by
    intro a ha b hb hab
    simp only [Set.mem_Ici] at ha hb
    have : a ^ c ≤ b ^ c := pow_le_pow_left₀ ha hab.le c
    have : 0 < b ^ c := pow_pos (by linarith) c
    nlinarith
  obtain ⟨y, hy, hy1⟩ : ∃ y ∈ Set.Icc (0 : ℝ) 1, y ^ c * (1 + y) = 1 := by
    have hc : ContinuousOn (fun y : ℝ ↦ y ^ c * (1 + y)) (Set.Icc 0 1) := by fun_prop
    have := intermediate_value_Icc (zero_le_one) hc
    exact this ⟨by simp [zero_pow hc0.ne'], by norm_num⟩
  have hy0 : 0 < y := by
    rcases eq_or_lt_of_le hy.1 with h | h
    · subst h; simp [zero_pow hc0.ne'] at hy1
    · exact h
  refine ⟨y, ⟨hy0, hy1⟩, fun z ⟨hz, hz1⟩ ↦ ?_⟩
  exact hmono.injOn (Set.mem_Ici.2 hz.le) (Set.mem_Ici.2 hy0.le) (hz1.trans hy1.symm)

lemma n75_root_lt_one {c : ℕ} {y : ℝ} (hy : 0 < y) (h : y ^ c * (1 + y) = 1) : y < 1 := by
  by_contra hle
  push Not at hle
  have : 1 ≤ y ^ c := one_le_pow₀ hle
  nlinarith

lemma n75_hasDerivAt_k (c : ℕ) {V : ℝ} (hV : 0 < V) :
    HasDerivAt (n75_k c) (-(c : ℝ) * V + Real.log (1 + Real.exp (-V))) V := by
  have hx : |-Real.exp (-V)| < 1 := by
    rw [abs_neg, abs_of_pos (Real.exp_pos _)]
    exact (Real.exp_lt_exp.2 (by linarith : -V < 0)).trans_eq Real.exp_zero
  have h1 : HasDerivAt (fun u ↦ -Real.exp (-u)) (Real.exp (-V)) V := by
    convert ((hasDerivAt_neg V).exp).neg using 1; ring
  have h2 : HasDerivAt (fun V : ℝ ↦ -(c : ℝ) * V ^ 2 / 2) (-(c : ℝ) * V) V := by
    convert ((hasDerivAt_pow 2 V).const_mul (-(c : ℝ))).div_const 2 using 1; push_cast; ring
  have h := (h2.add ((hasDerivAt_Li2R hx).comp V h1)).add_const (π ^ 2 / 12)
  refine h.congr_deriv ?_
  have h3 := mul_Li2d hx
  rw [show 1 - -Real.exp (-V) = 1 + Real.exp (-V) by ring] at h3
  linear_combination -h3

lemma n75_continuousOn_k (c : ℕ) : ContinuousOn (n75_k c) (Set.Ici 0) := by
  have hL : ContinuousOn (fun V : ℝ ↦ Li2R (-Real.exp (-V))) (Set.Ici 0) := by
    refine continuousOn_Li2R.comp (by fun_prop : Continuous fun u : ℝ ↦ -Real.exp (-u)).continuousOn
      fun u hu ↦ ?_
    have : Real.exp (-u) ≤ 1 := Real.exp_le_one_iff.2 (by simp at hu; linarith)
    exact ⟨by linarith, by linarith [Real.exp_pos (-u)]⟩
  exact ((by fun_prop : Continuous fun V : ℝ ↦ -(c : ℝ) * V ^ 2 / 2).continuousOn.add hL).add
    continuousOn_const

/-- `v_c = −log y_c` maximises `k_c` on `V ≥ 0`. -/
theorem n75_k_le {c : ℕ} {y : ℝ} (hy : 0 < y) (h : y ^ c * (1 + y) = 1) {V : ℝ} (hV : 0 ≤ V) :
    n75_k c V ≤ n75_k c (-Real.log y) := by
  set v := -Real.log y with hv
  have hy1 := n75_root_lt_one hy h
  have hv0 : 0 < v := by rw [hv]; linarith [Real.log_neg hy hy1]
  have hcv : (c : ℝ) * v = Real.log (1 + Real.exp (-v)) := by
    have := congrArg Real.log h
    rw [Real.log_mul (by positivity) (by positivity), Real.log_pow, Real.log_one] at this
    rw [hv, neg_neg, Real.exp_log hy]; linarith
  have hd : ∀ W, 0 < W → HasDerivAt (n75_k c) (-(c : ℝ) * W + Real.log (1 + Real.exp (-W))) W :=
    fun W hW ↦ n75_hasDerivAt_k c hW
  have hg : ∀ W W', W ≤ W' →
      Real.log (1 + Real.exp (-W')) ≤ Real.log (1 + Real.exp (-W)) := fun W W' hW ↦
    Real.log_le_log (by positivity) (by linarith [Real.exp_le_exp.2 (neg_le_neg hW)])
  have hc0 : (0 : ℝ) ≤ c := Nat.cast_nonneg c
  rcases le_total V v with hVv | hVv
  · have hm : MonotoneOn (n75_k c) (Set.Icc 0 v) := by
      refine monotoneOn_of_deriv_nonneg (convex_Icc 0 v)
        ((n75_continuousOn_k c).mono Set.Icc_subset_Ici_self) ?_ ?_
      · intro W hW
        rw [interior_Icc] at hW
        exact (hd W hW.1).differentiableAt.differentiableWithinAt
      · intro W hW
        rw [interior_Icc] at hW
        rw [(hd W hW.1).deriv]
        have := hg W v hW.2.le
        nlinarith [hW.2]
    exact hm ⟨hV, hVv⟩ ⟨hv0.le, le_rfl⟩ hVv
  · have hm : AntitoneOn (n75_k c) (Set.Ici v) := by
      refine antitoneOn_of_deriv_nonpos (convex_Ici v)
        ((n75_continuousOn_k c).mono (Set.Ici_subset_Ici.2 hv0.le)) ?_ ?_
      · intro W hW
        rw [interior_Ici] at hW
        exact (hd W (hv0.trans hW)).differentiableAt.differentiableWithinAt
      · intro W hW
        rw [interior_Ici] at hW
        rw [(hd W (hv0.trans hW)).deriv]
        have := hg v W (le_of_lt hW)
        nlinarith [Set.mem_Ioi.1 hW]
    exact hm (Set.mem_Ici.2 le_rfl) (Set.mem_Ici.2 hVv) hVv

/-- `c = 1`: `y₁ = 1/φ` and `k₁(v₁) = π²/12 + L(−1/φ) = π²/60`. -/
theorem n75_k_one :
    Real.goldenRatio⁻¹ ^ 1 * (1 + Real.goldenRatio⁻¹) = 1 ∧
      n75_k 1 (-Real.log Real.goldenRatio⁻¹) = π ^ 2 / 60 := by
  have h1 := MockTheta.Z8.z8_one_add_inv_gold
  have h0 := Real.goldenRatio_pos
  have hroot : Real.goldenRatio⁻¹ ^ 1 * (1 + Real.goldenRatio⁻¹) = 1 := by
    rw [h1, pow_one, inv_mul_cancel₀ h0.ne']
  refine ⟨hroot, ?_⟩
  rw [n75_k_root (inv_pos.2 h0) hroot, n75_rogersL, MockTheta.Z8.z8_Li2R_neg_inv_gold,
    sub_neg_eq_add, h1, Real.log_neg_eq_log, Real.log_inv]
  ring

/-- Scope: `c ≥ 1` a natural number (the text: `c = 1, 2, 3`), `L(x) = Li₂(x) + ½·log|x|·log(1−x)`
with the series `Li₂ = Li2R`; `y_c` is the unique positive root of `y^c(1 + y) = 1`, it lies in
`(0, 1)`, and `v_c = −log y_c` maximises `k_c` on `[0, ∞)`. Not formalised: the clause "the
volumes are `|D(−y)|` at the complex roots" (an interpretation; the field data are numerical).
[formalises: v183 Lemma P177 (ii)] -/
theorem n75_P177_ii {c : ℕ} (hc : 0 < c) :
    ∃ y : ℝ, (0 < y ∧ y < 1 ∧ y ^ c * (1 + y) = 1) ∧
      (∀ z : ℝ, 0 < z → z ^ c * (1 + z) = 1 → z = y) ∧
      (∀ V : ℝ, 0 ≤ V → n75_k c V ≤ n75_k c (-Real.log y)) ∧
      n75_k c (-Real.log y) = π ^ 2 / 12 + n75_rogersL (-y) := by
  obtain ⟨y, ⟨hy, h⟩, hu⟩ := n75_root_exists_unique hc
  exact ⟨y, ⟨hy, n75_root_lt_one hy h, h⟩, fun z hz hz1 ↦ hu z ⟨hz, hz1⟩,
    fun V hV ↦ n75_k_le hy h hV, n75_k_root hy h⟩

/-! ### (iii) The mirror `x → 1/x` -/

/-- The mirror equation: `σx^α y^b = 1 + x` gives `σX^{α−1}y^{−b}(1 + X) = 1` for `X = 1/x`. -/
lemma n75_mirror_eq {σ x y : F} {α b : ℤ} (hx : x ≠ 0) (hy : y ≠ 0) (hσ : σ ^ 2 = 1)
    (h : σ * x ^ α * y ^ b = 1 + x) : σ * x⁻¹ ^ (α - 1) * y ^ (-b) * (1 + x⁻¹) = 1 := by
  have hxa : x⁻¹ ^ (α - 1) * (1 + x⁻¹) = x ^ (-α) * (1 + x) := by
    rw [inv_zpow', neg_sub, zpow_sub₀ hx, zpow_one, zpow_neg]
    field_simp
    ring
  calc _ = σ * (x⁻¹ ^ (α - 1) * (1 + x⁻¹)) * y ^ (-b) := by ring
    _ = σ * (x ^ (-α) * (σ * x ^ α * y ^ b)) * y ^ (-b) := by rw [hxa, h]
    _ = 1 := by
      rw [zpow_neg, zpow_neg]
      field_simp
      linear_combination hσ

/-- `δ[1/z] = −δ[z]`. -/
lemma n75_delta_inv (z : F) :
    n75_delta (Finsupp.single z⁻¹ 1) = -n75_delta (Finsupp.single z 1) := by
  rw [n75_delta_single, n75_delta_single, one_smul, one_smul]
  rcases eq_or_ne z 0 with rfl | hz
  · apply Subtype.ext; simp [n75_wedge_coe, n75_vec_zero, n75_vec_one]
  rcases eq_or_ne z 1 with rfl | hz1
  · apply Subtype.ext; simp [n75_wedge_coe, n75_vec_zero, n75_vec_one]
  have hz1' : z - 1 ≠ 0 := sub_ne_zero.2 hz1
  have e : n75_vec (1 - z⁻¹) = n75_vec (1 - z) - n75_vec z := by
    rw [show 1 - z⁻¹ = (z - 1) * z⁻¹ by field_simp, n75_vec_mul hz1' (inv_ne_zero hz),
      n75_vec_inv, ← n75_vec_neg (z - 1), neg_sub, ← sub_eq_add_neg]
  apply Subtype.ext
  rw [Submodule.coe_neg, n75_wedge_coe, n75_wedge_coe, e, n75_vec_inv]
  simp only [map_neg, map_sub, neg_mul, mul_sub, ExteriorAlgebra.ι_sq_zero, neg_zero, sub_zero]

/-- `D(1/z) = −D(z)` for the Bloch–Wigner function. -/
lemma n75_blochWigner_inv (z : ℂ) :
    QSeries.Analytic.blochWigner z⁻¹ = -QSeries.Analytic.blochWigner z := by
  rcases eq_or_ne z 0 with rfl | hz
  · simp [QSeries.Analytic.blochWigner, QSeries.Analytic.bwDisc, QSeries.Analytic.li2]
  unfold QSeries.Analytic.blochWigner
  rw [norm_inv, inv_inv]
  rcases lt_trichotomy ‖z‖ 1 with h | h | h
  · have h1 : ¬ ‖z‖⁻¹ ≤ 1 := not_le.2 (one_lt_inv₀ (norm_pos_iff.2 hz) |>.2 h)
    simp only [h1, h.le, ↓reduceIte]
  · have hc : z⁻¹ = (starRingEnd ℂ) z := by
      rw [Complex.inv_def, ← Complex.sq_norm, h]; simp
    simp only [h, inv_one, le_rfl, ↓reduceIte]
    rw [hc, QSeries.Analytic.bwDisc_conj (le_of_eq h)]
  · have h1 : ‖z‖⁻¹ ≤ 1 := inv_le_one_of_one_le₀ h.le
    simp only [h1, not_le.2 h, ↓reduceIte, neg_neg]

/-- Scope: `F` any field, `σ² = 1` (a sign); the equation `σx^α y^b = 1 + x` of the variable
with the factor `1/(−q)` and its mirror `σX^{α−1}y^{−b}(1 + X) = 1`; the other equation contains
`x^b = X^{−b}` literally. `ξ = [−x] + ε₂[−y]`, mirror element `ξ′ = −[−X] + ε₂[−y]`; that
`ξ′ = ξ` in the Bloch group (`[1/z] = −[z]`, a five-term consequence) is formalised on `δ` and
on the Bloch–Wigner function `D`. Not formalised: the Bloch group modulo five-term relations.
[formalises: v183 Lemma P177 (iii)] -/
theorem n75_P177_iii {σ x y : F} {α b ε₂ : ℤ} (hx : x ≠ 0) (hy : y ≠ 0) (hσ : σ ^ 2 = 1)
    (h : σ * x ^ α * y ^ b = 1 + x) :
    σ * x⁻¹ ^ (α - 1) * y ^ (-b) * (1 + x⁻¹) = 1 ∧ x ^ b = x⁻¹ ^ (-b) ∧
      n75_delta (-Finsupp.single (-x⁻¹) 1 + Finsupp.single (-y) ε₂) =
        n75_delta (Finsupp.single (-x) 1 + Finsupp.single (-y) ε₂) ∧
      ∀ w : ℂ, -QSeries.Analytic.blochWigner (-w⁻¹) = QSeries.Analytic.blochWigner (-w) := by
  refine ⟨n75_mirror_eq hx hy hσ h, by rw [inv_zpow', neg_neg], ?_, fun w ↦ ?_⟩
  · rw [map_add, map_add, map_neg, neg_inv, n75_delta_inv, neg_neg]
  · rw [neg_inv, n75_blochWigner_inv, neg_neg]

end MockTheta.N75
