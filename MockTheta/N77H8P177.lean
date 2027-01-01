module

public import MockTheta.N77HP177
public import MockTheta.N77H8BW
public import Mathlib.LinearAlgebra.Finsupp.LinearCombination
public import Mathlib.LinearAlgebra.Quotient.Basic
import Mathlib.Tactic

/-!
# v183 Lemma P177: the Bloch group modulo the five-term relations, and the one-variable volumes

`ℚ[F] = F →₀ ℚ`, `δ_ℚ[z] = z ∧ (1 − z) ∈ Λ²(F^×) ⊗ ℚ` (`n77_h8_deltaQ`), and the five-term
element `R(x, y) = [x] + [y] + [(1 − x)/(1 − xy)] + [1 − xy] + [(1 − y)/(1 − xy)]`
(`n77_h8_five`). `δ_ℚ R(x, y) = 0` (`n77_h8_delta_five`), and `δ_ℚ[0] = δ_ℚ[1] = 0`, so `δ_ℚ`
descends to the pre-Bloch group `𝒫(F)_ℚ = ℚ[F]/⟨R(x, y), [0], [1]⟩` (`n77_h8_pre`,
`n77_h8_deltaBar`), and the Bloch group `ℬ(F)_ℚ` is the kernel of the induced map
(`n77_h8_bloch`). Since `ℚ` is flat over `ℤ`, this is the Bloch group tensored with `ℚ`.

The element `ξ = ε₁[−x] + ε₂[−y]` of a saddle lies in `ℬ(F)_ℚ` (`n77_h8_xi_mem`).
-/

@[expose] public section

open TensorProduct Finsupp
open scoped Real

noncomputable section

namespace MockTheta.N77

open MockTheta.N75

variable {F : Type*} [Field F]

/-- `δ_ℚ : ℚ[F] → Λ²(F^×) ⊗ ℚ`, `[z] ↦ z ∧ (1 − z)`. -/
def n77_h8_deltaQ (F : Type*) [Field F] : (F →₀ ℚ) →ₗ[ℚ] ⋀[ℚ]^2 (n75_FQ F) :=
  Finsupp.linearCombination ℚ fun z ↦ n75_wedge z (1 - z)

lemma n77_h8_deltaQ_single (z : F) (c : ℚ) :
    n77_h8_deltaQ F (Finsupp.single z c) = c • n75_wedge z (1 - z) := by
  simp [n77_h8_deltaQ]

/-- The five-term element `[x] + [y] + [(1 − x)/(1 − xy)] + [1 − xy] + [(1 − y)/(1 − xy)]`. -/
def n77_h8_five (x y : F) : F →₀ ℚ :=
  Finsupp.single x 1 + Finsupp.single y 1 + Finsupp.single ((1 - x) / (1 - x * y)) 1 +
    Finsupp.single (1 - x * y) 1 + Finsupp.single ((1 - y) / (1 - x * y)) 1

/-- The relations: the five-term elements at admissible `(x, y)`, and `[0]`, `[1]`. -/
def n77_h8_rel (F : Type*) [Field F] : Submodule ℚ (F →₀ ℚ) :=
  Submodule.span ℚ {f | (∃ x y : F, x ≠ 0 ∧ y ≠ 0 ∧ 1 - x ≠ 0 ∧ 1 - y ≠ 0 ∧ 1 - x * y ≠ 0 ∧
    f = n77_h8_five x y) ∨ f = Finsupp.single 0 1 ∨ f = Finsupp.single 1 1}

local notation "ιι" a:max b:max => ExteriorAlgebra.ι ℚ a * ExteriorAlgebra.ι ℚ b

lemma n77_h8_vec_div {u v : F} (hu : u ≠ 0) (hv : v ≠ 0) :
    n75_vec (u / v) = n75_vec u - n75_vec v := by
  rw [div_eq_mul_inv, n75_vec_mul hu (inv_ne_zero hv), n75_vec_inv, sub_eq_add_neg]

/-- **The five-term relation lies in the kernel of `δ`**: `δ_ℚ R(x, y) = 0`. -/
theorem n77_h8_delta_five {x y : F} (hx : x ≠ 0) (hy : y ≠ 0) (hx1 : 1 - x ≠ 0)
    (hy1 : 1 - y ≠ 0) (hxy : 1 - x * y ≠ 0) : n77_h8_deltaQ F (n77_h8_five x y) = 0 := by
  have e3 : 1 - (1 - x) / (1 - x * y) = x * (1 - y) / (1 - x * y) := by
    rw [eq_div_iff hxy, sub_mul, div_mul_cancel₀ _ hxy]; ring
  have e4 : 1 - (1 - x * y) = x * y := by ring
  have e5 : 1 - (1 - y) / (1 - x * y) = y * (1 - x) / (1 - x * y) := by
    rw [eq_div_iff hxy, sub_mul, div_mul_cancel₀ _ hxy]; ring
  have v3 : n75_vec ((1 - x) / (1 - x * y)) = n75_vec (1 - x) - n75_vec (1 - x * y) :=
    n77_h8_vec_div hx1 hxy
  have v3' : n75_vec (x * (1 - y) / (1 - x * y)) =
      n75_vec x + n75_vec (1 - y) - n75_vec (1 - x * y) := by
    rw [n77_h8_vec_div (mul_ne_zero hx hy1) hxy, n75_vec_mul hx hy1]
  have v4 : n75_vec (x * y) = n75_vec x + n75_vec y := n75_vec_mul hx hy
  have v5 : n75_vec ((1 - y) / (1 - x * y)) = n75_vec (1 - y) - n75_vec (1 - x * y) :=
    n77_h8_vec_div hy1 hxy
  have v5' : n75_vec (y * (1 - x) / (1 - x * y)) =
      n75_vec y + n75_vec (1 - x) - n75_vec (1 - x * y) := by
    rw [n77_h8_vec_div (mul_ne_zero hy hx1) hxy, n75_vec_mul hy hx1]
  simp only [n77_h8_five, map_add, n77_h8_deltaQ_single, one_smul]
  apply Subtype.ext
  simp only [Submodule.coe_add, Submodule.coe_zero, n75_wedge_coe]
  rw [e3, e4, e5, v3, v3', v4, v5, v5']
  set A := ExteriorAlgebra.ι ℚ (n75_vec x)
  set B := ExteriorAlgebra.ι ℚ (n75_vec y)
  set C := ExteriorAlgebra.ι ℚ (n75_vec (1 - x))
  set D := ExteriorAlgebra.ι ℚ (n75_vec (1 - y))
  set E := ExteriorAlgebra.ι ℚ (n75_vec (1 - x * y))
  simp only [map_add, map_sub]
  have s1 : A * C + C * A = 0 := ExteriorAlgebra.ι_add_mul_swap _ _
  have s2 : B * D + D * B = 0 := ExteriorAlgebra.ι_add_mul_swap _ _
  have s3 : C * D + D * C = 0 := ExteriorAlgebra.ι_add_mul_swap _ _
  have s4 : C * E + E * C = 0 := ExteriorAlgebra.ι_add_mul_swap _ _
  have s5 : D * E + E * D = 0 := ExteriorAlgebra.ι_add_mul_swap _ _
  have s6 : E * E = 0 := ExteriorAlgebra.ι_sq_zero _
  have key : A * C + B * D + (C - E) * (A + D - E) + E * (A + B) + (D - E) * (B + C - E) =
      (A * C + C * A) + (B * D + D * B) + (C * D + D * C) - (C * E + E * C) -
        (D * E + E * D) + 2 * (E * E) := by noncomm_ring
  rw [key, s1, s2, s3, s4, s5, s6]
  simp

lemma n77_h8_rel_le_ker : n77_h8_rel F ≤ LinearMap.ker (n77_h8_deltaQ F) := by
  rw [n77_h8_rel, Submodule.span_le]
  rintro f (⟨x, y, hx, hy, hx1, hy1, hxy, rfl⟩ | rfl | rfl)
  · exact n77_h8_delta_five hx hy hx1 hy1 hxy
  · apply Subtype.ext
    simp [n77_h8_deltaQ_single, n75_wedge_coe, n75_vec_zero]
  · apply Subtype.ext
    simp [n77_h8_deltaQ_single, n75_wedge_coe, n75_vec_zero, n75_vec_one]

/-- The pre-Bloch group `𝒫(F)_ℚ = ℚ[F]/⟨five-term relations, [0], [1]⟩`. -/
abbrev n77_h8_pre (F : Type*) [Field F] := (F →₀ ℚ) ⧸ n77_h8_rel F

/-- `δ` on the pre-Bloch group. -/
def n77_h8_deltaBar (F : Type*) [Field F] : n77_h8_pre F →ₗ[ℚ] ⋀[ℚ]^2 (n75_FQ F) :=
  (n77_h8_rel F).liftQ (n77_h8_deltaQ F) n77_h8_rel_le_ker

/-- The Bloch group `ℬ(F)_ℚ = ker(δ : 𝒫(F)_ℚ → Λ²(F^×) ⊗ ℚ)`. -/
def n77_h8_bloch (F : Type*) [Field F] : Submodule ℚ (n77_h8_pre F) :=
  LinearMap.ker (n77_h8_deltaBar F)

lemma n77_h8_deltaBar_mk (f : F →₀ ℚ) :
    n77_h8_deltaBar F (Submodule.Quotient.mk f) = n77_h8_deltaQ F f := rfl

/-- **The saddle element is in the Bloch group**: for a solution of the two saddle equations,
the class of `ξ = ε₁[−x] + ε₂[−y]` lies in `ℬ(F)_ℚ`; in one variable, `[−x]` does. -/
theorem n77_h8_xi_mem {x y s₁ s₂ : F} {ε₁ ε₂ a b c : ℤ} {n₁ n₂ : ℕ} (hx : x ≠ 0)
    (hy : y ≠ 0) (hx1 : 1 + x ≠ 0) (hy1 : 1 + y ≠ 0) (hn₁ : 0 < n₁) (hs₁ : s₁ ^ n₁ = 1)
    (hn₂ : 0 < n₂) (hs₂ : s₂ ^ n₂ = 1) (e₁ : (1 + x) ^ ε₁ = s₁ * x ^ a * y ^ b)
    (e₂ : (1 + y) ^ ε₂ = s₂ * x ^ b * y ^ c) :
    Submodule.Quotient.mk (p := n77_h8_rel F)
      (Finsupp.single (-x) (ε₁ : ℚ) + Finsupp.single (-y) (ε₂ : ℚ)) ∈ n77_h8_bloch F := by
  rw [n77_h8_bloch, LinearMap.mem_ker, n77_h8_deltaBar_mk, map_add, n77_h8_deltaQ_single,
    n77_h8_deltaQ_single, Int.cast_smul_eq_zsmul, Int.cast_smul_eq_zsmul, sub_neg_eq_add,
    sub_neg_eq_add]
  exact n75_P177_i_two hx hy hx1 hy1 hn₁ hs₁ hn₂ hs₂ e₁ e₂

theorem n77_h8_xi_mem_one {x s : F} {ε c : ℤ} {n : ℕ} (hx : x ≠ 0) (hx1 : 1 + x ≠ 0)
    (hε : ε ≠ 0) (hn : 0 < n) (hs : s ^ n = 1) (e : (1 + x) ^ ε = s * x ^ c) :
    Submodule.Quotient.mk (p := n77_h8_rel F) (Finsupp.single (-x) (1 : ℚ)) ∈
      n77_h8_bloch F := by
  rw [n77_h8_bloch, LinearMap.mem_ker, n77_h8_deltaBar_mk, n77_h8_deltaQ_single, one_smul,
    sub_neg_eq_add]
  exact n75_P177_i_one hx hx1 hε hn hs e

/-- The Bloch–Wigner function at a complex place `σ`, extended linearly to `ℚ[F]`. -/
def n77_h8_Dsigma (σ : F →+* ℂ) (f : F →₀ ℚ) : ℝ :=
  f.sum fun z q ↦ (q : ℝ) * QSeries.Analytic.blochWigner (σ z)

/-- The volume `|ε₁D(−σx) + ε₂D(−σy)|` is `|D_σ(ξ)|` for the representative `ξ`. -/
lemma n77_h8_Dsigma_xi (σ : F →+* ℂ) (x y : F) (ε₁ ε₂ : ℤ) :
    n77_h8_Dsigma σ (Finsupp.single (-x) (ε₁ : ℚ) + Finsupp.single (-y) (ε₂ : ℚ)) =
      ε₁ * QSeries.Analytic.blochWigner (-σ x) + ε₂ * QSeries.Analytic.blochWigner (-σ y) := by
  rw [n77_h8_Dsigma, Finsupp.sum_add_index' (fun _ ↦ by simp) (fun _ _ _ ↦ by push_cast; ring),
    Finsupp.sum_single_index (by simp), Finsupp.sum_single_index (by simp), map_neg, map_neg]
  push_cast; ring

/-- `D_σ` on `ℚ[F]`: `[z] ↦ D(σz)`, `ℚ`-linear. -/
def n77_h8_DQ (σ : F →+* ℂ) : (F →₀ ℚ) →ₗ[ℚ] ℝ :=
  Finsupp.linearCombination ℚ fun z ↦ QSeries.Analytic.blochWigner (σ z)

lemma n77_h8_DQ_single (σ : F →+* ℂ) (z : F) (c : ℚ) :
    n77_h8_DQ σ (Finsupp.single z c) = c • QSeries.Analytic.blochWigner (σ z) := by
  simp [n77_h8_DQ]

/-- `D_σ` kills the relations, by the five-term relation of the Bloch–Wigner function. -/
lemma n77_h8_rel_le_ker_D (σ : F →+* ℂ) : n77_h8_rel F ≤ LinearMap.ker (n77_h8_DQ σ) := by
  rw [n77_h8_rel, Submodule.span_le]
  rintro f (⟨x, y, hx, hy, hx1, hy1, hxy, rfl⟩ | rfl | rfl)
  · have h1 : ∀ {u : F}, 1 - u ≠ 0 → σ u ≠ 1 := fun {u} hu e ↦ by
      have : σ (1 - u) = 0 := by rw [map_sub, map_one, e, sub_self]
      exact hu ((map_eq_zero σ).1 this)
    have hs : σ x * σ y ≠ 1 := by rw [← map_mul]; exact h1 hxy
    have := MockTheta.N77.n77_h8_bw_five ((map_ne_zero σ).2 hx) ((map_ne_zero σ).2 hy) (h1 hx1)
      (h1 hy1) hs
    simp only [SetLike.mem_coe, LinearMap.mem_ker, n77_h8_five, map_add, n77_h8_DQ_single,
      one_smul, map_div₀, map_sub, map_one, map_mul]
    simpa [MockTheta.N77.n77_h8_fsum] using this
  · simp only [SetLike.mem_coe, LinearMap.mem_ker, n77_h8_DQ_single, one_smul, map_zero]
    exact_mod_cast QSeries.Analytic.blochWigner_ofReal 0
  · simp only [SetLike.mem_coe, LinearMap.mem_ker, n77_h8_DQ_single, one_smul, map_one]
    exact_mod_cast QSeries.Analytic.blochWigner_ofReal 1

/-- The Bloch–Wigner function at the complex place `σ` on the pre-Bloch group `𝒫(F)_ℚ`. -/
def n77_h8_DBar (σ : F →+* ℂ) : n77_h8_pre F →ₗ[ℚ] ℝ :=
  (n77_h8_rel F).liftQ (n77_h8_DQ σ) (n77_h8_rel_le_ker_D σ)

/-- The volume of a saddle is the value of `D_σ` on the class of `ξ`. -/
lemma n77_h8_DBar_xi (σ : F →+* ℂ) (x y : F) (ε₁ ε₂ : ℤ) :
    n77_h8_DBar σ (Submodule.Quotient.mk
      (Finsupp.single (-x) (ε₁ : ℚ) + Finsupp.single (-y) (ε₂ : ℚ))) =
      ε₁ * QSeries.Analytic.blochWigner (-σ x) + ε₂ * QSeries.Analytic.blochWigner (-σ y) := by
  rw [n77_h8_DBar, Submodule.liftQ_apply, map_add, n77_h8_DQ_single, n77_h8_DQ_single, map_neg,
    map_neg]
  simp only [Rat.smul_def, Rat.cast_intCast]

/-- (ii), the one-variable saddle of the factor `(−q)` with `s = +1`: `x^c = (1 + x)^{−1}`
exactly when `x^c(1 + x) = 1` (the polynomial of `y_c`); at real roots the volume
`|D(−x)|` is `0`. -/
lemma n77_h8_one_var (c : ℕ) {x : ℂ} (hx1 : 1 + x ≠ 0) :
    (x ^ c = (1 + x)⁻¹ ↔ x ^ c * (1 + x) = 1) ∧
      ∀ r : ℝ, QSeries.Analytic.blochWigner (-(r : ℂ)) = 0 := by
  refine ⟨⟨fun h ↦ by rw [h, inv_mul_cancel₀ hx1], fun h ↦ eq_inv_of_mul_eq_one_left h⟩,
    fun r ↦ ?_⟩
  rw [← Complex.ofReal_neg]; exact QSeries.Analytic.blochWigner_ofReal _

/-- **v183 Lemma P177.** (i) For a solution `(x, y)` of `(1 + x)^{ε₁} = s₁x^a y^b`,
`(1 + y)^{ε₂} = s₂x^b y^c` in a field `F` (`s₁, s₂` roots of unity):
`ε₁·(−x) ∧ (1 + x) + ε₂·(−y) ∧ (1 + y) = 0` in `Λ²(F^×) ⊗ ℚ`; the class of `ξ = ε₁[−x] + ε₂[−y]`
lies in the Bloch group `ℬ(F)_ℚ = ker(δ : 𝒫(F)_ℚ → Λ²(F^×) ⊗ ℚ)`, `𝒫(F)_ℚ` the quotient of
`ℚ[F]` by the five-term relations (which `δ` kills); the same in one variable. The Bloch–Wigner
function `D` satisfies the five-term relation, so at a complex place `σ` it is a function `D_σ` on
`𝒫(F)_ℚ`, and the volume `|ε₁D(−σx) + ε₂D(−σy)|` is `|D_σ(ξ)|`. (ii) `y_c` (the unique positive
root of `y^c(1 + y) = 1`) gives `v_c = −log y_c`, the maximum of `k_c` on `V ≥ 0`, and
`k_c(v_c) = π²/12 + L(−y_c)`; the one-variable saddle equation of the factor `(−q)` with `s = +1`,
`x^c = (1 + x)^{−1}`, is `x^c(1 + x) = 1`, the same polynomial, and its real roots have volume `0`.
(iii) The mirror `x → 1/x` maps the saddle equations to those of the mirror class and keeps `δξ`,
and `D(−1/w) = −D(−w)`.

Scope: as in `n77_hh_lemmaP177` for (i)–(iii) (any field `F`, signs any roots of unity, `c ≥ 1`).
"The real root" of (ii) is read as the positive root `y_c = e^{−v_c}` (for odd `c` there is also
a real root `< −1`). The five-term relation of `D` (`N77H8BW.n77_h8_bw_five`, proved from the
derivative `dD = −Im(W dz)`, `W = log|1 − z|/z + log|z|/(1 − z)`) is the classical input the text
names. Not formalised: the numerical volumes at the complex roots (the text's table, not part of
the lemma).
[formalises: v183 Lemma P177] -/
theorem n77_h8_lemmaP177 :
    ((∀ {F : Type*} [Field F] {x y s₁ s₂ : F} {ε₁ ε₂ a b c : ℤ} {n₁ n₂ : ℕ}, x ≠ 0 → y ≠ 0 →
      1 + x ≠ 0 → 1 + y ≠ 0 → 0 < n₁ → s₁ ^ n₁ = 1 → 0 < n₂ → s₂ ^ n₂ = 1 →
      (1 + x) ^ ε₁ = s₁ * x ^ a * y ^ b → (1 + y) ^ ε₂ = s₂ * x ^ b * y ^ c →
      (ε₁ • n75_wedge (-x) (1 + x) + ε₂ • n75_wedge (-y) (1 + y) = 0 ∧
        n75_delta (Finsupp.single (-x) ε₁ + Finsupp.single (-y) ε₂) = 0) ∧
      ∀ {z t : F} {ε d : ℤ} {n : ℕ}, z ≠ 0 → 1 + z ≠ 0 → ε ≠ 0 → 0 < n → t ^ n = 1 →
        (1 + z) ^ ε = t * z ^ d → n75_wedge (-z) (1 + z) = 0) ∧
    (∀ {c : ℕ}, 0 < c →
      ∃ y : ℝ, (0 < y ∧ y < 1 ∧ y ^ c * (1 + y) = 1) ∧
        (∀ z : ℝ, 0 < z → z ^ c * (1 + z) = 1 → z = y) ∧
        (∀ V : ℝ, 0 ≤ V → n75_k c V ≤ n75_k c (-Real.log y)) ∧
        n75_k c (-Real.log y) = π ^ 2 / 12 + n75_rogersL (-y)) ∧
    (∀ {F : Type*} [Field F] {σ x y : F} {α b ε₂ : ℤ}, x ≠ 0 → y ≠ 0 → σ ^ 2 = 1 →
      σ * x ^ α * y ^ b = 1 + x →
      σ * x⁻¹ ^ (α - 1) * y ^ (-b) * (1 + x⁻¹) = 1 ∧ x ^ b = x⁻¹ ^ (-b) ∧
        n75_delta (-Finsupp.single (-x⁻¹) 1 + Finsupp.single (-y) ε₂) =
          n75_delta (Finsupp.single (-x) 1 + Finsupp.single (-y) ε₂) ∧
        ∀ w : ℂ, -QSeries.Analytic.blochWigner (-w⁻¹) = QSeries.Analytic.blochWigner (-w))) ∧
    (∀ {F : Type*} [Field F] {x y : F}, x ≠ 0 → y ≠ 0 → 1 - x ≠ 0 → 1 - y ≠ 0 →
      1 - x * y ≠ 0 → n77_h8_deltaQ F (n77_h8_five x y) = 0) ∧
    (∀ {x y : ℂ}, x ≠ 0 → y ≠ 0 → x ≠ 1 → y ≠ 1 → x * y ≠ 1 → n77_h8_fsum x y = 0) ∧
    (∀ {F : Type*} [Field F] {x y s₁ s₂ : F} {ε₁ ε₂ a b c : ℤ} {n₁ n₂ : ℕ}, x ≠ 0 → y ≠ 0 →
      1 + x ≠ 0 → 1 + y ≠ 0 → 0 < n₁ → s₁ ^ n₁ = 1 → 0 < n₂ → s₂ ^ n₂ = 1 →
      (1 + x) ^ ε₁ = s₁ * x ^ a * y ^ b → (1 + y) ^ ε₂ = s₂ * x ^ b * y ^ c →
      Submodule.Quotient.mk (p := n77_h8_rel F)
        (Finsupp.single (-x) (ε₁ : ℚ) + Finsupp.single (-y) (ε₂ : ℚ)) ∈ n77_h8_bloch F ∧
      ∀ σ : F →+* ℂ,
        n77_h8_DBar σ (Submodule.Quotient.mk
          (Finsupp.single (-x) (ε₁ : ℚ) + Finsupp.single (-y) (ε₂ : ℚ))) =
          ε₁ * QSeries.Analytic.blochWigner (-σ x) +
            ε₂ * QSeries.Analytic.blochWigner (-σ y)) ∧
    (∀ {F : Type*} [Field F] {x s : F} {ε c : ℤ} {n : ℕ}, x ≠ 0 → 1 + x ≠ 0 → ε ≠ 0 → 0 < n →
      s ^ n = 1 → (1 + x) ^ ε = s * x ^ c →
      Submodule.Quotient.mk (p := n77_h8_rel F) (Finsupp.single (-x) (1 : ℚ)) ∈
        n77_h8_bloch F) ∧
    (∀ (c : ℕ) {x : ℂ}, 1 + x ≠ 0 →
      (x ^ c = (1 + x)⁻¹ ↔ x ^ c * (1 + x) = 1) ∧
        ∀ r : ℝ, QSeries.Analytic.blochWigner (-(r : ℂ)) = 0) :=
  ⟨n77_hh_lemmaP177, fun hx hy hx1 hy1 hxy ↦ n77_h8_delta_five hx hy hx1 hy1 hxy,
    fun hx hy hx1 hy1 hxy ↦ n77_h8_bw_five hx hy hx1 hy1 hxy,
    fun hx hy hx1 hy1 hn₁ hs₁ hn₂ hs₂ e₁ e₂ ↦
      ⟨n77_h8_xi_mem hx hy hx1 hy1 hn₁ hs₁ hn₂ hs₂ e₁ e₂, fun σ ↦ n77_h8_DBar_xi σ _ _ _ _⟩,
    fun hx hx1 hε hn hs e ↦ n77_h8_xi_mem_one hx hx1 hε hn hs e,
    fun c _ hx1 ↦ n77_h8_one_var c hx1⟩

end MockTheta.N77
