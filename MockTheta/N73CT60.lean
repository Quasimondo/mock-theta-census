module

public import MockTheta.N73CT59d
public import MockTheta.N73CT60a
public import MockTheta.N19P306
import Mathlib.Tactic

/-!
# v70 Theorem 60: the solutions of `(F)` and `(Ψ)` of the shape

`A^f = (q^{11/60}f₁, q^{−1/60}f₀)`, `B^F = (p^{−1/120}(F₀(p) − 1), p^{71/120}F₁(p))`,
`A^ψ = (2q^{11/60}ψ₁, 2q^{−1/60}ψ₀)`, `B^φ = (p^{−1/120}φ₀(−p), p^{−49/120}φ₁(−p))`;
`(F)`: `A(τ) = M(τ) + 2(π/t)^{1/2}·K·B(σ)`, `(Ψ)`: `A(τ) = −M(τ) + 2(π/t)^{1/2}·𝒮·B(σ)`, with the
Mordell integrals `M = (M₁, M₀)` of Theorem 17 of v24 (`N16.n16_M`). Theorem 16 of v24 is
`N19.n19_thm16`.
-/

@[expose] public section

open Complex Set Filter Metric QSeries.Modular MockTheta.N6 MockTheta.N60 MockTheta.N16
  MockTheta.N19
open scoped Real Topology

noncomputable section

namespace MockTheta.N73

/-- `A^f = (q^{11/60}f₁(q), q^{−1/60}f₀(q))`. -/
def n73c_Af (τ : ℂ) : Fin 2 → ℂ :=
  ![qOf (11 * τ / 60) * n6_c101_f1 (qOf τ), qOf (-τ / 60) * n6_c101_f0 (qOf τ)]

/-- `B^F = (p^{−1/120}(F₀(p) − 1), p^{71/120}F₁(p))`, `p^a = e^{πiaσ}`. -/
def n73c_BF (s : ℂ) : Fin 2 → ℂ :=
  ![qOf (-s / 240) * (n6_c101_F0 (qOf (s / 2)) - 1), qOf (71 * s / 240) * n6_c101_F1 (qOf (s / 2))]

/-- `A^ψ = (2q^{11/60}ψ₁(q), 2q^{−1/60}ψ₀(q))`. -/
def n73c_Apsi (τ : ℂ) : Fin 2 → ℂ :=
  ![2 * (qOf (11 * τ / 60) * n6_c101_psi1 (qOf τ)), 2 * (qOf (-τ / 60) * n6_c101_psi0 (qOf τ))]

/-- `B^φ = (p^{−1/120}φ₀(−p), p^{−49/120}φ₁(−p))`. -/
def n73c_Bphi (s : ℂ) : Fin 2 → ℂ :=
  ![qOf (-s / 240) * n6_c101_phi0 (-qOf (s / 2)),
    qOf (-49 * s / 240) * n6_c101_phi1 (-qOf (s / 2))]

/-- The law `(F)`: `A(τ) = M(τ) + √2(−iτ)^{−1/2}·K·B(−1/τ)`. -/
def n73c_LawF (A B : ℂ → Fin 2 → ℂ) : Prop :=
  ∀ τ : ℂ, 0 < τ.im → A τ = n16_M τ + n73c_cF τ • Matrix.mulVec n73c_KMat (B (-1 / τ))

/-- The law `(Ψ)`: `A(τ) = −M(τ) + √2(−iτ)^{−1/2}·𝒮·B(−1/τ)`. -/
def n73c_LawPsi (A B : ℂ → Fin 2 → ℂ) : Prop :=
  ∀ τ : ℂ, 0 < τ.im → A τ = -n16_M τ + n73c_cF τ • Matrix.mulVec rrSMat (B (-1 / τ))

/-- `√2(−iτ)^{−1/2} = 2(π/t)^{1/2}`. -/
lemma n73c_cF_eq {τ : ℂ} (hτ : 0 < τ.im) : n73c_cF τ = 2 * (π / n16_t τ) ^ (1 / 2 : ℂ) := by
  have hz := n73c_negI_ne hτ
  have hπ : (π : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
  have e : (π : ℂ) / n16_t τ = ((1 / 2 : ℝ) : ℂ) * (-I * τ)⁻¹ := by
    rw [n16_t]; push_cast; field_simp
  rw [e, n16_sqrt_real_mul (by norm_num) (inv_ne_zero hz), inv_cpow _ _ (n73c_arg_negI_ne hτ),
    n73c_cF, cpow_neg]
  have h2 : (√(1 / 2 : ℝ) : ℂ) * 2 = √2 := by
    have : √(1 / 2 : ℝ) * 2 = √2 := by
      rw [show (1 / 2 : ℝ) = (√2 / 2) ^ 2 by rw [div_pow, Real.sq_sqrt (by norm_num)]; norm_num,
        Real.sqrt_sq (by positivity)]
      ring
    exact_mod_cast this
  rw [← h2]; ring

lemma n73c_cF_cos {τ : ℂ} (hτ : 0 < τ.im) :
    n73c_cF τ * rrCosA = 2 * n16_cP τ ∧ n73c_cF τ * rrCosB = 2 * n16_cM τ := by
  rw [n73c_cF_eq hτ, n16_cP_eq hτ, n16_cM_eq hτ]
  constructor <;> ring

/-- Theorem 16 of v24 in the vector form `(F)`. -/
lemma n73c_LawF_f : n73c_LawF n73c_Af n73c_BF := by
  intro τ hτ
  obtain ⟨f1, -, f0, -⟩ := n19_thm16 hτ
  obtain ⟨cA, cB⟩ := n73c_cF_cos hτ
  ext i; fin_cases i
  · simp only [n73c_Af, n73c_BF, n73c_KMat, Fin.zero_eta, Pi.add_apply, Pi.smul_apply,
      smul_eq_mul, Matrix.mulVec, dotProduct, Fin.sum_univ_two, Matrix.of_apply,
      Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one,
      Matrix.empty_val']
    rw [f1]
    linear_combination (-(qOf (-(-1 / τ) / 240) * (n6_c101_F0 (qOf (-1 / τ / 2)) - 1))) * cA +
      (qOf (71 * (-1 / τ) / 240) * n6_c101_F1 (qOf (-1 / τ / 2))) * cB
  · simp only [n73c_Af, n73c_BF, n73c_KMat, Fin.mk_one, Pi.add_apply, Pi.smul_apply,
      smul_eq_mul, Matrix.mulVec, dotProduct, Fin.sum_univ_two, Matrix.of_apply,
      Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one,
      Matrix.empty_val']
    rw [f0]
    linear_combination (-(qOf (-(-1 / τ) / 240) * (n6_c101_F0 (qOf (-1 / τ / 2)) - 1))) * cB -
      (qOf (71 * (-1 / τ) / 240) * n6_c101_F1 (qOf (-1 / τ / 2))) * cA

/-- Theorem 16 of v24 in the vector form `(Ψ)`. -/
lemma n73c_LawPsi_psi : n73c_LawPsi n73c_Apsi n73c_Bphi := by
  intro τ hτ
  obtain ⟨-, p1, -, p0⟩ := n19_thm16 hτ
  obtain ⟨cA, cB⟩ := n73c_cF_cos hτ
  ext i; fin_cases i
  · simp only [n73c_Apsi, n73c_Bphi, rrSMat, Fin.zero_eta, Pi.add_apply, Pi.neg_apply,
      Pi.smul_apply, smul_eq_mul, Matrix.mulVec, dotProduct, Fin.sum_univ_two, Matrix.of_apply,
      Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one,
      Matrix.empty_val']
    rw [p1]
    linear_combination (-(qOf (-(-1 / τ) / 240) * n6_c101_phi0 (-qOf (-1 / τ / 2)))) * cA -
      (qOf (-49 * (-1 / τ) / 240) * n6_c101_phi1 (-qOf (-1 / τ / 2))) * cB
  · simp only [n73c_Apsi, n73c_Bphi, rrSMat, Fin.mk_one, Pi.add_apply, Pi.neg_apply,
      Pi.smul_apply, smul_eq_mul, Matrix.mulVec, dotProduct, Fin.sum_univ_two, Matrix.of_apply,
      Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one,
      Matrix.empty_val']
    rw [p0]
    linear_combination (-(qOf (-(-1 / τ) / 240) * n6_c101_phi0 (-qOf (-1 / τ / 2)))) * cB +
      (qOf (-49 * (-1 / τ) / 240) * n6_c101_phi1 (-qOf (-1 / τ / 2))) * cA

/-! ### The shapes -/

lemma n73c_Sh_q {l : ℝ} {m : ℕ} {F : ℂ → ℂ} (hF : DifferentiableOn ℂ F (ball 0 1)) :
    n73c_Sh l m (F 0) (fun τ ↦ qOf (l * τ) * F (qOf (τ / m))) :=
  ⟨F, hF, rfl, fun τ _ ↦ by simp only [qOf]; ring_nf⟩

lemma n73c_diff_negc {F : ℂ → ℂ} (hF : DifferentiableOn ℂ F (ball 0 1)) :
    DifferentiableOn ℂ (fun x ↦ F (-x)) (ball 0 1) :=
  hF.comp (differentiableOn_neg _) fun x hx ↦ by simpa using hx

lemma n73c_Sh_Af0 : n73c_Sh (11 / 60) 1 1 (fun τ ↦ n73c_Af τ 0) :=
  ((n73c_Sh_q n73c_differentiableOn_f1).congr_c n73c_f1_zero).congr fun τ _ ↦ by
    simp only [n73c_Af]; push_cast; ring_nf

lemma n73c_Sh_Af1 : n73c_Sh (-1 / 60) 1 1 (fun τ ↦ n73c_Af τ 1) :=
  ((n73c_Sh_q n73c_differentiableOn_f0).congr_c n73c_f0_zero).congr fun τ _ ↦ by
    simp only [n73c_Af]; push_cast; ring_nf

lemma n73c_Sh_BF0 : n73c_Sh (-1 / 240) 2 0 (fun s ↦ n73c_BF s 0) :=
  ((n73c_Sh_q (F := fun x ↦ n6_c101_F0 x - 1)
    (n73c_differentiableOn_F0.sub_const 1)).congr_c (by simp [n73c_F0_zero])).congr
    fun τ _ ↦ by simp only [n73c_BF]; push_cast; ring_nf

lemma n73c_Sh_BF1 : n73c_Sh (71 / 240) 2 1 (fun s ↦ n73c_BF s 1) :=
  ((n73c_Sh_q n73c_differentiableOn_F1).congr_c n73c_F1_zero).congr fun τ _ ↦ by
    simp only [n73c_BF]; push_cast; ring_nf

lemma n73c_Sh_Apsi0 : n73c_Sh (11 / 60) 1 2 (fun τ ↦ n73c_Apsi τ 0) :=
  (((n73c_Sh_q n73c_differentiableOn_psi1).const_mul 2).congr_c (by simp [n73c_psi1_zero])).congr
    fun τ _ ↦ by simp only [n73c_Apsi]; push_cast; ring_nf

lemma n73c_Sh_Apsi1 : n73c_Sh (-1 / 60) 1 0 (fun τ ↦ n73c_Apsi τ 1) :=
  (((n73c_Sh_q n73c_differentiableOn_psi0).const_mul 2).congr_c (by simp [n73c_psi0_zero])).congr
    fun τ _ ↦ by simp only [n73c_Apsi]; push_cast; ring_nf

lemma n73c_Sh_Bphi0 : n73c_Sh (-1 / 240) 2 1 (fun s ↦ n73c_Bphi s 0) :=
  ((n73c_Sh_q (n73c_diff_negc n73c_differentiableOn_phi0)).congr_c
    (by simp [n73c_phi0_zero])).congr fun τ _ ↦ by simp only [n73c_Bphi]; push_cast; ring_nf

lemma n73c_Sh_Bphi1 : n73c_Sh (71 / 240) 2 (-1) (fun s ↦ n73c_Bphi s 1) := by
  refine ((n73c_Sh_q (F := fun x ↦ -n73c_phi1q (-x))
    (n73c_diff_negc n73c_differentiableOn_phi1q).neg).congr_c
    (by simp [n73c_phi1q_zero])).congr fun τ _ ↦ ?_
  simp only [n73c_Bphi, n73c_phi1_eq, qOf, Matrix.cons_val_one, Matrix.cons_val_zero]
  have e : cexp (2 * π * I * (-49 * τ / 240)) * cexp (2 * π * I * (τ / 2)) =
      cexp (2 * π * I * ((71 / 240 : ℝ) * τ)) := by
    rw [← Complex.exp_add]; push_cast; ring_nf
  rw [← e]; push_cast; ring

lemma n73c_shape_sub {l : ℝ} {m : ℕ} {y₁ y₂ : ℂ → ℂ} (h₁ : n60e_Shape l m y₁)
    (h₂ : n60e_Shape l m y₂) : n60e_Shape l m (fun τ ↦ y₁ τ - y₂ τ) := by
  obtain ⟨_, a⟩ := n73c_Sh.of_shape h₁
  obtain ⟨_, b⟩ := n73c_Sh.of_shape h₂
  exact (a.sub b).shape

lemma n73c_shape_add {l : ℝ} {m : ℕ} {y₁ y₂ : ℂ → ℂ} (h₁ : n60e_Shape l m y₁)
    (h₂ : n60e_Shape l m y₂) : n60e_Shape l m (fun τ ↦ y₁ τ + y₂ τ) := by
  obtain ⟨_, a⟩ := n73c_Sh.of_shape h₁
  obtain ⟨_, b⟩ := n73c_Sh.of_shape h₂
  exact (a.add b).shape

lemma n73c_ShapeAB_add {A₁ B₁ A₂ B₂ : ℂ → Fin 2 → ℂ} (h₁ : n73c_ShapeAB A₁ B₁)
    (h₂ : n73c_ShapeAB A₂ B₂) : n73c_ShapeAB (fun τ ↦ A₁ τ + A₂ τ) (fun s ↦ B₁ s + B₂ s) :=
  ⟨n73c_shape_add h₁.1 h₂.1, n73c_shape_add h₁.2.1 h₂.2.1, n73c_shape_add h₁.2.2.1 h₂.2.2.1,
    n73c_shape_add h₁.2.2.2 h₂.2.2.2⟩

lemma n73c_ShapeAB_sub {A₁ B₁ A₂ B₂ : ℂ → Fin 2 → ℂ} (h₁ : n73c_ShapeAB A₁ B₁)
    (h₂ : n73c_ShapeAB A₂ B₂) : n73c_ShapeAB (fun τ ↦ A₁ τ - A₂ τ) (fun s ↦ B₁ s - B₂ s) :=
  ⟨n73c_shape_sub h₁.1 h₂.1, n73c_shape_sub h₁.2.1 h₂.2.1, n73c_shape_sub h₁.2.2.1 h₂.2.2.1,
    n73c_shape_sub h₁.2.2.2 h₂.2.2.2⟩

lemma n73c_ShapeAB_f : n73c_ShapeAB n73c_Af n73c_BF :=
  ⟨n73c_Sh_Af0.shape, n73c_Sh_Af1.shape, n73c_Sh_BF0.shape, n73c_Sh_BF1.shape⟩

lemma n73c_ShapeAB_psi : n73c_ShapeAB n73c_Apsi n73c_Bphi :=
  ⟨n73c_Sh_Apsi0.shape, n73c_Sh_Apsi1.shape, n73c_Sh_Bphi0.shape, n73c_Sh_Bphi1.shape⟩

/-! ### Theorem 60 -/

lemma n73c_HF_of_LawF {A₁ B₁ A₂ B₂ : ℂ → Fin 2 → ℂ} (h₁ : n73c_LawF A₁ B₁)
    (h₂ : n73c_LawF A₂ B₂) : n73c_HF (fun τ ↦ A₁ τ - A₂ τ) (fun s ↦ B₁ s - B₂ s) := by
  intro τ hτ
  dsimp only
  rw [h₁ τ hτ, h₂ τ hτ, Matrix.mulVec_sub, smul_sub]; abel

lemma n73c_HPsi_of_LawPsi {A₁ B₁ A₂ B₂ : ℂ → Fin 2 → ℂ} (h₁ : n73c_LawPsi A₁ B₁)
    (h₂ : n73c_LawPsi A₂ B₂) : n73c_HPsi (fun τ ↦ A₁ τ - A₂ τ) (fun s ↦ B₁ s - B₂ s) := by
  intro τ hτ
  dsimp only
  rw [h₁ τ hτ, h₂ τ hτ, Matrix.mulVec_sub, smul_sub]; abel

lemma n73c_LawF_add {A₁ B₁ A₂ B₂ : ℂ → Fin 2 → ℂ} (h₁ : n73c_LawF A₁ B₁)
    (h₂ : n73c_HF A₂ B₂) : n73c_LawF (fun τ ↦ A₁ τ + A₂ τ) (fun s ↦ B₁ s + B₂ s) := by
  intro τ hτ
  dsimp only
  rw [h₁ τ hτ, h₂ τ hτ, Matrix.mulVec_add, smul_add]; abel

lemma n73c_LawPsi_add {A₁ B₁ A₂ B₂ : ℂ → Fin 2 → ℂ} (h₁ : n73c_LawPsi A₁ B₁)
    (h₂ : n73c_HPsi A₂ B₂) : n73c_LawPsi (fun τ ↦ A₁ τ + A₂ τ) (fun s ↦ B₁ s + B₂ s) := by
  intro τ hτ
  dsimp only
  rw [h₁ τ hτ, h₂ τ hτ, Matrix.mulVec_add, smul_add]; abel

lemma n73c_coef {l : ℝ} {m : ℕ} {a b c : ℂ} {y z : ℂ → ℂ} (hy : n73c_Sh l m a y)
    (hz : n73c_Sh l m b z) : n73c_Sh l m (a + b * c) (fun τ ↦ y τ + c * z τ) :=
  (hy.add (hz.const_mul c)).congr_c (by ring)

/-- **Theorem 60** of v70 (given Theorem 16 of v24, which is proved: `N19.n19_thm16`). The pairs
of the shape that satisfy `(F)` are `(A^f + c·A_h, B^F + c·B_h)`; those that satisfy `(Ψ)` are
`(A^ψ + c·A_h, B^φ + c·diag(1, −1)·B_h)`. The leading coefficients (of `q^{11/60}`, `q^{−1/60}`,
`p^{−1/120}`, `p^{71/120}`) are `(1 + 3c, 1 + c, c, 1 + 2c)` for `(F)` and
`(2 + 3c, c, 1 + c, −1 − 2c)` for `(Ψ)`; so each of the four constant terms determines `c`.

Scope: "the shape" is `n73c_ShapeAB`; `(F)`, `(Ψ)` are `n73c_LawF`, `n73c_LawPsi`, with the
Mordell integrals `M = (M₁, M₀)` as `N16.n16_M` and `2(π/t)^{1/2}` written `√2(−iτ)^{−1/2}`
(`n73c_cF_eq`); equalities on `Im τ > 0`, `Im σ > 0`; the leading coefficients via `n73c_Sh`
(the coefficient of `p^{−1/120}` in `B^F` is `0`, of `q^{−1/60}` in `A^ψ` is `0`). The sentence
"so Ramanujan's functions are the only power series with …" is the case `c = 0` with
`n73c_Sh.unique`, not stated separately.
[formalises: v70 Theorem 60] -/
theorem n73c_theorem60 :
    (∀ c : ℂ, n73c_ShapeAB (fun τ ↦ n73c_Af τ + c • n73c_Ah τ) (fun s ↦ n73c_BF s + c • n73c_Bh s) ∧
      n73c_LawF (fun τ ↦ n73c_Af τ + c • n73c_Ah τ) (fun s ↦ n73c_BF s + c • n73c_Bh s)) ∧
    (∀ A B : ℂ → Fin 2 → ℂ, n73c_ShapeAB A B → n73c_LawF A B →
      ∃ c : ℂ, (∀ τ : ℂ, 0 < τ.im → A τ = n73c_Af τ + c • n73c_Ah τ) ∧
        ∀ s : ℂ, 0 < s.im → B s = n73c_BF s + c • n73c_Bh s) ∧
    (∀ c : ℂ, n73c_ShapeAB (fun τ ↦ n73c_Apsi τ + c • n73c_Ah τ)
        (fun s ↦ n73c_Bphi s + c • n73c_dg n73c_Bh s) ∧
      n73c_LawPsi (fun τ ↦ n73c_Apsi τ + c • n73c_Ah τ)
        (fun s ↦ n73c_Bphi s + c • n73c_dg n73c_Bh s)) ∧
    (∀ A B : ℂ → Fin 2 → ℂ, n73c_ShapeAB A B → n73c_LawPsi A B →
      ∃ c : ℂ, (∀ τ : ℂ, 0 < τ.im → A τ = n73c_Apsi τ + c • n73c_Ah τ) ∧
        ∀ s : ℂ, 0 < s.im → B s = n73c_Bphi s + c • n73c_dg n73c_Bh s) ∧
    (∀ c : ℂ,
      n73c_Sh (11 / 60) 1 (1 + 3 * c) (fun τ ↦ (n73c_Af τ + c • n73c_Ah τ) 0) ∧
      n73c_Sh (-1 / 60) 1 (1 + c) (fun τ ↦ (n73c_Af τ + c • n73c_Ah τ) 1) ∧
      n73c_Sh (-1 / 240) 2 c (fun s ↦ (n73c_BF s + c • n73c_Bh s) 0) ∧
      n73c_Sh (71 / 240) 2 (1 + 2 * c) (fun s ↦ (n73c_BF s + c • n73c_Bh s) 1)) ∧
    (∀ c : ℂ,
      n73c_Sh (11 / 60) 1 (2 + 3 * c) (fun τ ↦ (n73c_Apsi τ + c • n73c_Ah τ) 0) ∧
      n73c_Sh (-1 / 60) 1 c (fun τ ↦ (n73c_Apsi τ + c • n73c_Ah τ) 1) ∧
      n73c_Sh (-1 / 240) 2 (1 + c) (fun s ↦ (n73c_Bphi s + c • n73c_dg n73c_Bh s) 0) ∧
      n73c_Sh (71 / 240) 2 (-1 - 2 * c)
        (fun s ↦ (n73c_Bphi s + c • n73c_dg n73c_Bh s) 1)) := by
  obtain ⟨t1, t2, t3, t4, -⟩ := n73c_theorem59
  have hdg : n73c_Sh (71 / 240) 2 (-2) (fun s ↦ n73c_dg n73c_Bh s 1) :=
    (n73c_Sh_Bh1.const_mul (-1)).congr_c (by ring) |>.congr fun s _ ↦ by simp [n73c_dg]
  have hdg0 : n73c_Sh (-1 / 240) 2 1 (fun s ↦ n73c_dg n73c_Bh s 0) :=
    n73c_Sh_Bh0.congr fun s _ ↦ by simp [n73c_dg]
  refine ⟨fun c ↦ ⟨n73c_ShapeAB_add n73c_ShapeAB_f (t1 c).1,
      n73c_LawF_add n73c_LawF_f (t1 c).2⟩, fun A B hs hl ↦ ?_,
    fun c ↦ ⟨n73c_ShapeAB_add n73c_ShapeAB_psi (t3 c).1,
      n73c_LawPsi_add n73c_LawPsi_psi (t3 c).2⟩, fun A B hs hl ↦ ?_,
    fun c ↦ ⟨?_, ?_, ?_, ?_⟩, fun c ↦ ⟨?_, ?_, ?_, ?_⟩⟩
  · obtain ⟨c, hA, hB⟩ := t2 _ _ (n73c_ShapeAB_sub hs n73c_ShapeAB_f)
      (n73c_HF_of_LawF hl n73c_LawF_f)
    exact ⟨c, fun τ hτ ↦ by rw [← hA τ hτ]; abel, fun s hs' ↦ by rw [← hB s hs']; abel⟩
  · obtain ⟨c, hA, hB⟩ := t4 _ _ (n73c_ShapeAB_sub hs n73c_ShapeAB_psi)
      (n73c_HPsi_of_LawPsi hl n73c_LawPsi_psi)
    exact ⟨c, fun τ hτ ↦ by rw [← hA τ hτ]; abel, fun s hs' ↦ by rw [← hB s hs']; abel⟩
  · exact ((n73c_coef n73c_Sh_Af0 n73c_Sh_Ah0).congr_c (by ring)).congr fun _ _ ↦ by simp
  · exact ((n73c_coef n73c_Sh_Af1 n73c_Sh_Ah1).congr_c (by ring)).congr fun _ _ ↦ by simp
  · exact ((n73c_coef n73c_Sh_BF0 n73c_Sh_Bh0).congr_c (by ring)).congr fun _ _ ↦ by simp
  · exact ((n73c_coef n73c_Sh_BF1 n73c_Sh_Bh1).congr_c (by ring)).congr fun _ _ ↦ by simp
  · exact ((n73c_coef n73c_Sh_Apsi0 n73c_Sh_Ah0).congr_c (by ring)).congr fun _ _ ↦ by simp
  · exact ((n73c_coef n73c_Sh_Apsi1 n73c_Sh_Ah1).congr_c (by ring)).congr fun _ _ ↦ by simp
  · exact ((n73c_coef n73c_Sh_Bphi0 hdg0).congr_c (by ring)).congr fun _ _ ↦ by simp
  · exact ((n73c_coef n73c_Sh_Bphi1 hdg).congr_c (by ring)).congr fun _ _ ↦ by simp

end MockTheta.N73
