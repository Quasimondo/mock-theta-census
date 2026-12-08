module

public import Mathlib.Analysis.SpecialFunctions.Pow.Complex
public import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.Tactic

/-!
# Laws `G = N + M·G′` under an involution (Propositions H, X; Lemma P70)

v39 (Proposition H) studies the law `G(τ) = N(τ) + M(τ)·G(−1/τ)` on a half-plane, where `N` is a
vector and `M` a matrix, through `E(τ) = M(τ)·M(−1/τ)`. Nothing analytic enters: the proofs use
only that `τ ↦ −1/τ` is an involution of the half-plane. Here the half-plane is any type `X` with
an involution `σ`, the matrices are any ring `A` acting on a vector space `V` over a field `𝕜`
(for example `Module.End 𝕜 V`, or matrices), and `G′ = G ∘ σ`.

* `propH_i` … `propH_iv_neg`, `propH_iv_pos`: **Proposition H** (v39), (i)–(iv); together
  `propositionH`.
* `propositionX_i`: **Proposition X (i)** (v38): `c(τ)·c(−1/τ) = ±1` for
  `c(τ) = e^{πi/4} τ^{−1/2}` (principal branch), `+1` above and `−1` below the real axis.
* `propositionX_ii`, `propositionX_iii`: **Proposition X (ii), (iii)**: the law
  `G = c·𝒮·G′ + N` with `𝒮² = 1` forces `N + c·𝒮·N′ = 0` above the axis when it has a solution,
  any homogeneous solution may be added there; below the axis it has exactly one solution,
  `½·(N + c·𝒮·N′)`. Together `propositionX`.
* `lemmaP70`: **Lemma P70** (v93): `g(x) = x⁻¹·N·g(−1/x) + ψ(x)` with `N² = 1` on the lower
  half-plane gives `2·g(x) = ψ(x) + x⁻¹·N·ψ(−1/x)`.
-/

open Complex

@[expose] public section

namespace MockTheta

section propH

variable {X 𝕜 A V : Type*} [Field 𝕜] [CharZero 𝕜] [Ring A] [Algebra 𝕜 A] [AddCommGroup V]
  [Module A V] [Module 𝕜 V] [IsScalarTower 𝕜 A V]

/-- `G` solves the law `G = N + M·G′`, `G′ = G ∘ σ`. -/
def IsLawSol (σ : X → X) (M : X → A) (N G : X → V) : Prop :=
  ∀ x, G x = N x + M x • G (σ x)

/-- The candidate solution `G_c = ¾N + ¼E·N + ½M·N′` of Proposition H (ii). -/
noncomputable def lawGc (σ : X → X) (M : X → A) (N : X → V) (x : X) : V :=
  (3 / 4 : 𝕜) • N x + (1 / 4 : 𝕜) • ((M x * M (σ x)) • N x) + (1 / 2 : 𝕜) • (M x • N (σ x))

omit [CharZero 𝕜] in
lemma smul_kSmul (a : A) (c : 𝕜) (v : V) : a • c • v = c • a • v := smul_comm a c v

variable (σ : X → X) (hσ : ∀ x, σ (σ x) = x) (M : X → A) (N : X → V)
include hσ

/-- **Proposition H (i)** (v39): every solution satisfies `(1 − E)·G = N + M·N′`,
`E = M·M′`.

[formalises: v39 Proposition H (i)] -/
theorem propH_i {G : X → V} (hG : IsLawSol σ M N G) (x : X) :
    G x - (M x * M (σ x)) • G x = N x + M x • N (σ x) := by
  have h2 := hG (σ x)
  rw [hσ] at h2
  have h : G x = N x + M x • N (σ x) + (M x * M (σ x)) • G x := by
    conv_lhs => rw [hG x]
    rw [h2, smul_add, mul_smul]
    abel
  exact sub_eq_of_eq_add h

/-- **Proposition H (iii)** (v39): two solutions differ by a `D` with `D = M·D′`, and every such
`D` satisfies `D = E·D`; conversely, adding such a `D` to a solution gives a solution.

[formalises: v39 Proposition H (iii)] -/
theorem propH_iii {G₁ G₂ : X → V} (h₁ : IsLawSol σ M N G₁) (h₂ : IsLawSol σ M N G₂) :
    (∀ x, (G₁ - G₂) x = M x • (G₁ - G₂) (σ x)) ∧
      ∀ x, (G₁ - G₂) x = (M x * M (σ x)) • (G₁ - G₂) x := by
  have hD : ∀ x, (G₁ - G₂) x = M x • (G₁ - G₂) (σ x) := fun x ↦ by
    simp only [Pi.sub_apply, smul_sub]
    rw [h₁ x, h₂ x]
    abel
  refine ⟨hD, fun x ↦ ?_⟩
  conv_lhs => rw [hD x, hD (σ x), hσ, ← mul_smul]

omit hσ in
theorem propH_iii' {G D : X → V} (hG : IsLawSol σ M N G) (hD : ∀ x, D x = M x • D (σ x)) :
    IsLawSol σ M N (G + D) := fun x ↦ by
  simp only [Pi.add_apply, smul_add]
  rw [hG x, hD x]
  abel

/-- **Proposition H (ii)** (v39), sufficiency: if `(1 + E)·(N + M·N′) = 0` then
`G_c = ¾N + ¼E·N + ½M·N′` solves the law. -/
theorem propH_ii_sol (hc : ∀ x, N x + M x • N (σ x) + (M x * M (σ x)) • (N x + M x • N (σ x)) = 0) :
    IsLawSol σ M N (lawGc (𝕜 := 𝕜) σ M N) := fun x ↦ by
  have h := hc x
  simp only [lawGc, hσ, smul_add, smul_kSmul, ← mul_smul, mul_assoc] at h ⊢
  generalize M x • N (σ x) = u at h ⊢
  generalize (M x * M (σ x)) • N x = w at h ⊢
  generalize (M x * (M (σ x) * M x)) • N (σ x) = t at h ⊢
  linear_combination (norm := module) (-(1 / 4 : 𝕜)) • h

include 𝕜 in
/-- **Proposition H (ii)** (v39): when `E² = 1`, a solution exists if and only if
`(1 + E)·(N + M·N′) = 0`, and then `G_c` is one.

[formalises: v39 Proposition H (ii)] -/
theorem propH_ii (hE : ∀ x, M x * M (σ x) * (M x * M (σ x)) = 1) :
    (∃ G, IsLawSol σ M N G) ↔
      ∀ x, N x + M x • N (σ x) + (M x * M (σ x)) • (N x + M x • N (σ x)) = 0 := by
  refine ⟨fun ⟨G, hG⟩ x ↦ ?_, fun hc ↦ ⟨_, propH_ii_sol (𝕜 := 𝕜) σ hσ M N hc⟩⟩
  rw [← propH_i σ hσ M N hG x, smul_sub, ← mul_smul, hE, one_smul]
  abel

/-- **Proposition H (iv)** (v39), `E = −1`: the solution exists and is unique, `G = ½(N + M·N′)`.

[formalises: v39 Proposition H (iv)] -/
theorem propH_iv_neg (h2 : (2 : 𝕜) ≠ 0) (hE : ∀ x, M x * M (σ x) = -1) :
    IsLawSol σ M N (fun x ↦ (1 / 2 : 𝕜) • (N x + M x • N (σ x))) ∧
      ∀ G, IsLawSol σ M N G → G = fun x ↦ (1 / 2 : 𝕜) • (N x + M x • N (σ x)) := by
  have hu : ∀ {G : X → V}, IsLawSol σ M N G → ∀ x, G x = (1 / 2 : 𝕜) • (N x + M x • N (σ x)) := by
    intro G hG x
    have h := propH_i σ hσ M N hG x
    rw [hE, neg_smul, one_smul, sub_neg_eq_add] at h
    rw [← h, ← two_smul 𝕜, smul_smul, one_div, inv_mul_cancel₀ h2, one_smul]
  obtain ⟨G, hG⟩ := (propH_ii (𝕜 := 𝕜) σ hσ M N (fun x ↦ by rw [hE]; simp)).mpr
    fun x ↦ by rw [hE, neg_smul, one_smul, add_neg_cancel]
  have hG' : G = fun x ↦ (1 / 2 : 𝕜) • (N x + M x • N (σ x)) := funext (hu hG)
  exact ⟨hG' ▸ hG, fun G' hG'' ↦ funext (hu hG'')⟩

/-- **Proposition H (iv)** (v39), `E = +1`: a solution exists if and only if `N + M·N′ = 0`,
and then `½N` is one.

[formalises: v39 Proposition H (iv)] -/
theorem propH_iv_pos (h2 : (2 : 𝕜) ≠ 0) (hE : ∀ x, M x * M (σ x) = 1) :
    ((∃ G, IsLawSol σ M N G) ↔ ∀ x, N x + M x • N (σ x) = 0) ∧
      ((∀ x, N x + M x • N (σ x) = 0) → IsLawSol σ M N fun x ↦ (1 / 2 : 𝕜) • N x) := by
  have h2' : ∀ v : V, (2 : 𝕜) • v = 0 → v = 0 := fun v hv ↦ by
    rwa [smul_eq_zero, or_iff_right h2] at hv
  refine ⟨?_, fun hc x ↦ ?_⟩
  · rw [propH_ii (𝕜 := 𝕜) σ hσ M N (fun x ↦ by rw [hE, one_mul])]
    refine forall_congr' fun x ↦ ?_
    rw [hE, one_smul, ← two_smul 𝕜]
    exact ⟨h2' _, fun h ↦ by rw [h, smul_zero]⟩
  · have h := hc x
    have hσx := hc (σ x)
    rw [hσ] at hσx
    have : M x • N (σ x) = -N x := eq_neg_of_add_eq_zero_right h
    rw [smul_kSmul, this]
    module

/-- **Proposition H** (v39), (i)–(iv) together, for a law `G = N + M·G′` under an involution.

[formalises: v39 Proposition H] -/
theorem propositionH :
    (∀ G, IsLawSol σ M N G → ∀ x, G x - (M x * M (σ x)) • G x = N x + M x • N (σ x)) ∧
    ((∀ x, M x * M (σ x) * (M x * M (σ x)) = 1) →
      ((∃ G, IsLawSol σ M N G) ↔
        ∀ x, N x + M x • N (σ x) + (M x * M (σ x)) • (N x + M x • N (σ x)) = 0)) ∧
    ((∀ x, N x + M x • N (σ x) + (M x * M (σ x)) • (N x + M x • N (σ x)) = 0) →
      IsLawSol σ M N (lawGc (𝕜 := 𝕜) σ M N)) ∧
    (∀ G₁ G₂, IsLawSol σ M N G₁ → IsLawSol σ M N G₂ →
      (∀ x, (G₁ - G₂) x = M x • (G₁ - G₂) (σ x)) ∧
        ∀ x, (G₁ - G₂) x = (M x * M (σ x)) • (G₁ - G₂) x) ∧
    (∀ G D, IsLawSol σ M N G → (∀ x, D x = M x • D (σ x)) → IsLawSol σ M N (G + D)) ∧
    ((∀ x, M x * M (σ x) = -1) →
      IsLawSol σ M N (fun x ↦ (1 / 2 : 𝕜) • (N x + M x • N (σ x))) ∧
      ∀ G, IsLawSol σ M N G → G = fun x ↦ (1 / 2 : 𝕜) • (N x + M x • N (σ x))) ∧
    ((∀ x, M x * M (σ x) = 1) →
      ((∃ G, IsLawSol σ M N G) ↔ ∀ x, N x + M x • N (σ x) = 0) ∧
      ((∀ x, N x + M x • N (σ x) = 0) → IsLawSol σ M N fun x ↦ (1 / 2 : 𝕜) • N x)) :=
  ⟨fun _ hG ↦ propH_i σ hσ M N hG, propH_ii (𝕜 := 𝕜) σ hσ M N,
    propH_ii_sol (𝕜 := 𝕜) σ hσ M N, fun _ _ h₁ h₂ ↦ propH_iii σ hσ M N h₁ h₂,
    fun _ _ hG hD ↦ propH_iii' σ M N hG hD,
    fun hE ↦ propH_iv_neg (𝕜 := 𝕜) σ hσ M N two_ne_zero hE,
    fun hE ↦ propH_iv_pos (𝕜 := 𝕜) σ hσ M N two_ne_zero hE⟩

end propH

/-! ## Proposition X (v38) -/

/-- `c(τ) = e^{(Real.pi : ℂ)i/4}·τ^{−1/2}`, principal branch (v38). -/
noncomputable def cX (τ : ℂ) : ℂ := exp ((Real.pi : ℂ) * I / 4) * τ ^ (-(1 / 2 : ℂ))

lemma cX_mul_aux (τ : ℂ) (hτ : τ ≠ 0) :
    cX τ * cX (-τ⁻¹) = exp ((Real.pi : ℂ) * I / 2) *
      exp (-(1 / 2 : ℂ) * ((arg (-τ⁻¹) + arg τ : ℝ) * I)) := by
  have hτ' : -τ⁻¹ ≠ 0 := neg_ne_zero.mpr (inv_ne_zero hτ)
  simp only [cX, cpow_def_of_ne_zero hτ, cpow_def_of_ne_zero hτ', log, norm_neg, norm_inv]
  rw [Real.log_inv]
  rw [show exp ((Real.pi : ℂ) * I / 2) = exp ((Real.pi : ℂ) * I / 4) * exp ((Real.pi : ℂ) * I / 4)
    by rw [← exp_add]; ring_nf]
  simp only [← exp_add]
  congr 1
  push_cast
  ring

/-- **Proposition X (i)** (v38): `c(τ)·c(−1/τ) = +1` for `Im τ > 0` and `−1` for `Im τ < 0`.

[formalises: v38 Proposition X (i)] -/
theorem propositionX_i (τ : ℂ) :
    (0 < τ.im → cX τ * cX (-1 / τ) = 1) ∧ (τ.im < 0 → cX τ * cX (-1 / τ) = -1) := by
  have hdiv : -1 / τ = -τ⁻¹ := by rw [neg_div, one_div]
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · have hτ : τ ≠ 0 := fun h0 ↦ by simp [h0] at h
    have hpi : arg τ ≠ Real.pi := fun h' ↦ by linarith [(arg_eq_pi_iff.mp h').2]
    have hinv : (τ⁻¹).im < 0 := by
      rw [inv_im, neg_div, neg_lt_zero]
      exact div_pos h (normSq_pos.mpr hτ)
    have ha : arg (-τ⁻¹) + arg τ = Real.pi := by
      rw [arg_neg_eq_arg_add_pi_of_im_neg hinv, arg_inv]
      simp only [hpi, ↓reduceIte]
      ring
    rw [hdiv, cX_mul_aux τ hτ, ha, ← exp_add]
    convert exp_zero using 2
    ring
  · have hτ : τ ≠ 0 := fun h0 ↦ by simp [h0] at h
    have hpi : arg τ ≠ Real.pi := fun h' ↦ by linarith [(arg_eq_pi_iff.mp h').2]
    have hinv : 0 < (τ⁻¹).im := by
      rw [inv_im, neg_div, neg_pos]
      exact div_neg_of_neg_of_pos h (normSq_pos.mpr hτ)
    have ha : arg (-τ⁻¹) + arg τ = -Real.pi := by
      rw [arg_neg_eq_arg_sub_pi_of_im_pos hinv, arg_inv]
      simp only [hpi, ↓reduceIte]
      ring
    rw [hdiv, cX_mul_aux τ hτ, ha, ← exp_add, ← exp_pi_mul_I]
    congr 1
    push_cast
    ring

/-! ## The half-planes, and the laws with a scalar times a matrix -/

lemma im_neg_one_div (τ : ℂ) : (-1 / τ).im = τ.im / normSq τ := by
  simp [div_eq_mul_inv, inv_im]

/-- `τ ↦ −1/τ` on the half-plane `{τ | s·Im τ > 0}`, `s = ±1`. -/
noncomputable def halfInv {s : ℝ} (τ : {τ : ℂ // 0 < s * τ.im}) : {τ : ℂ // 0 < s * τ.im} :=
  ⟨-1 / τ, by
    have hτ : (τ : ℂ) ≠ 0 := fun h ↦ by have := τ.2; simp [h] at this
    rw [im_neg_one_div, mul_div_assoc']
    exact div_pos τ.2 (normSq_pos.mpr hτ)⟩

lemma halfInv_halfInv {s : ℝ} (τ : {τ : ℂ // 0 < s * τ.im}) : halfInv (halfInv τ) = τ := by
  have hτ : (τ : ℂ) ≠ 0 := fun h ↦ by have := τ.2; simp [h] at this
  apply Subtype.ext
  simp only [halfInv]
  field_simp

/-- The upper half-plane, as `{τ | 1·Im τ > 0}`. -/
abbrev UHP := {τ : ℂ // 0 < (1 : ℝ) * τ.im}

/-- The lower half-plane, as `{τ | (−1)·Im τ > 0}`. -/
abbrev LHP := {τ : ℂ // 0 < (-1 : ℝ) * τ.im}

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- The law `G(τ) = N(τ) + c(τ)·𝒮·G(−1/τ)` written with matrices is `IsLawSol` for the linear
maps `c(τ)·𝒮`. -/
lemma isLawSol_matrix {X : Type*} (σ : X → X) (c : X → ℂ) (S : Matrix ι ι ℂ) (N G : X → ι → ℂ) :
    IsLawSol σ (fun x ↦ c x • Matrix.toLin' S) N G ↔
      ∀ x, G x = N x + c x • S.mulVec (G (σ x)) := by
  simp [IsLawSol, Module.End.smul_def, Matrix.toLin'_apply]

lemma E_matrix (a b : ℂ) (S T : Matrix ι ι ℂ) :
    (a • Matrix.toLin' S) * (b • Matrix.toLin' T) = (a * b) • Matrix.toLin' (S * T) := by
  rw [smul_mul_smul_comm, Matrix.toLin'_mul]
  rfl

/-- **Proposition X (ii)** (v38): above the axis, if the law `G = c·𝒮·G′ + N` (`𝒮² = 1`) has a
solution then `N + c·𝒮·N′ = 0`, and every `D = c·𝒮·D′` can be added to a solution.

[formalises: v38 Proposition X (ii)] -/
theorem propositionX_ii (S : Matrix ι ι ℂ) (hS : S * S = 1) (N : UHP → ι → ℂ) :
    ((∃ G : UHP → ι → ℂ, ∀ τ, G τ = cX τ • S.mulVec (G (halfInv τ)) + N τ) →
        ∀ τ, N τ + cX τ • S.mulVec (N (halfInv τ)) = 0) ∧
      ∀ G D : UHP → ι → ℂ, (∀ τ, G τ = cX τ • S.mulVec (G (halfInv τ)) + N τ) →
        (∀ τ, D τ = cX τ • S.mulVec (D (halfInv τ))) →
        ∀ τ, (G + D) τ = cX τ • S.mulVec ((G + D) (halfInv τ)) + N τ := by
  have hE : ∀ τ : UHP,
      (cX τ • Matrix.toLin' S) * (cX (halfInv τ) • Matrix.toLin' S) = 1 := fun τ ↦ by
    rw [E_matrix, hS, Matrix.toLin'_one, show ((halfInv τ : UHP) : ℂ) = -1 / (τ : ℂ) from rfl,
      (propositionX_i τ).1 (by simpa using τ.2), one_smul]
    rfl
  have hlaw : ∀ G : UHP → ι → ℂ, (∀ τ, G τ = cX τ • S.mulVec (G (halfInv τ)) + N τ) ↔
      IsLawSol halfInv (fun τ ↦ cX τ • Matrix.toLin' S) N G := fun G ↦ by
    rw [isLawSol_matrix]
    exact forall_congr' fun τ ↦ by rw [add_comm (N τ)]
  refine ⟨fun ⟨G, hG⟩ ↦ ?_, fun G D hG hD ↦ ?_⟩
  · have := ((propH_iv_pos (𝕜 := ℂ) halfInv halfInv_halfInv _ N two_ne_zero hE).1).mp
      ⟨G, (hlaw G).mp hG⟩
    simpa [Module.End.smul_def, LinearMap.smul_apply, Matrix.toLin'_apply] using this
  · have := propH_iii' halfInv (fun τ ↦ cX τ • Matrix.toLin' S) N ((hlaw G).mp hG)
      (D := D) (fun τ ↦ by simpa [Module.End.smul_def, Matrix.toLin'_apply] using hD τ)
    exact (hlaw _).mpr this

/-- **Proposition X (iii)** (v38): below the axis the law `G = c·𝒮·G′ + N` (`𝒮² = 1`) has exactly
one solution, `G = ½·(N + c·𝒮·N′)`.

[formalises: v38 Proposition X (iii)] -/
theorem propositionX_iii (S : Matrix ι ι ℂ) (hS : S * S = 1)
    (N : LHP → ι → ℂ) :
    ∃! G : LHP → ι → ℂ,
      ∀ τ, G τ = cX τ • S.mulVec (G (halfInv τ)) + N τ := by
  have hE : ∀ τ : LHP,
      (cX τ • Matrix.toLin' S) * (cX (halfInv τ) • Matrix.toLin' S) = -1 := fun τ ↦ by
    rw [E_matrix, hS, Matrix.toLin'_one, show ((halfInv τ : LHP) : ℂ) = -1 / (τ : ℂ) from rfl,
      (propositionX_i τ).2 (by have := τ.2; simp at this; linarith)]
    ext v i
    simp
  have hlaw : ∀ G : LHP → ι → ℂ, (∀ τ, G τ = cX τ • S.mulVec (G (halfInv τ)) + N τ) ↔
      IsLawSol halfInv (fun τ ↦ cX τ • Matrix.toLin' S) N G := fun G ↦ by
    rw [isLawSol_matrix]
    exact forall_congr' fun τ ↦ by rw [add_comm (N τ)]
  obtain ⟨h1, h2⟩ := propH_iv_neg (𝕜 := ℂ) halfInv halfInv_halfInv _ N two_ne_zero hE
  exact ⟨_, (hlaw _).mpr h1, fun G hG ↦ h2 G ((hlaw G).mp hG)⟩

/-- **Proposition X** (v38), (i)–(iii) together.

[formalises: v38 Proposition X] -/
theorem propositionX (S : Matrix ι ι ℂ) (hS : S * S = 1) :
    (∀ τ : ℂ, (0 < τ.im → cX τ * cX (-1 / τ) = 1) ∧ (τ.im < 0 → cX τ * cX (-1 / τ) = -1)) ∧
    (∀ N : UHP → ι → ℂ,
      ((∃ G : UHP → ι → ℂ, ∀ τ, G τ = cX τ • S.mulVec (G (halfInv τ)) + N τ) →
        ∀ τ, N τ + cX τ • S.mulVec (N (halfInv τ)) = 0) ∧
      ∀ G D : UHP → ι → ℂ, (∀ τ, G τ = cX τ • S.mulVec (G (halfInv τ)) + N τ) →
        (∀ τ, D τ = cX τ • S.mulVec (D (halfInv τ))) →
        ∀ τ, (G + D) τ = cX τ • S.mulVec ((G + D) (halfInv τ)) + N τ) ∧
    (∀ N : LHP → ι → ℂ, ∃! G : LHP → ι → ℂ, ∀ τ, G τ = cX τ • S.mulVec (G (halfInv τ)) + N τ) :=
  ⟨propositionX_i, propositionX_ii S hS, propositionX_iii S hS⟩

/-- **Lemma P70** (v93): on the lower half-plane, `g(x) = x⁻¹·N·g(−1/x) + ψ(x)` with `N² = 1`
gives `2·g(x) = ψ(x) + x⁻¹·N·ψ(−1/x)`; in particular `ψ = 0` forces `g = 0`.

[formalises: v93 Lemma P70] -/
theorem lemmaP70 (Nm : Matrix ι ι ℂ) (hN : Nm * Nm = 1)
    (g ψ : LHP → ι → ℂ)
    (hg : ∀ x, g x = (x : ℂ)⁻¹ • Nm.mulVec (g (halfInv x)) + ψ x) :
    (∀ x, (2 : ℂ) • g x = ψ x + (x : ℂ)⁻¹ • Nm.mulVec (ψ (halfInv x))) ∧
      ((∀ x, ψ x = 0) → g = 0) := by
  have hE : ∀ x : LHP,
      ((x : ℂ)⁻¹ • Matrix.toLin' Nm) * (((halfInv x : ℂ))⁻¹ • Matrix.toLin' Nm) = -1 := fun x ↦ by
    have hx : (x : ℂ) ≠ 0 := fun h ↦ by have := x.2; simp [h] at this
    rw [E_matrix, hN, Matrix.toLin'_one]
    have : (x : ℂ)⁻¹ * ((halfInv x : ℂ))⁻¹ = -1 := by
      simp only [halfInv]
      field_simp
    rw [this]
    ext v i
    simp
  have hlaw : IsLawSol halfInv (fun x ↦ (x : ℂ)⁻¹ • Matrix.toLin' Nm) ψ g := by
    rw [isLawSol_matrix]
    exact fun x ↦ by rw [add_comm (ψ x)]; exact hg x
  have h := (propH_iv_neg (𝕜 := ℂ) halfInv halfInv_halfInv _ ψ two_ne_zero hE).2 g hlaw
  have h2 : ∀ x, (2 : ℂ) • g x = ψ x + (x : ℂ)⁻¹ • Nm.mulVec (ψ (halfInv x)) := fun x ↦ by
    rw [h]
    simp only [Module.End.smul_def, LinearMap.smul_apply, Matrix.toLin'_apply, smul_smul]
    norm_num
  refine ⟨h2, fun h0 ↦ funext fun x ↦ ?_⟩
  have := h2 x
  rw [h0, h0, Matrix.mulVec_zero, smul_zero, add_zero, smul_eq_zero] at this
  exact this.resolve_left two_ne_zero

end MockTheta
