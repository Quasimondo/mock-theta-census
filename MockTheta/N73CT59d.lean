module

public import MockTheta.N73CT59c
import Mathlib.Tactic

/-!
# v70 Lemma P32 and Theorem 59

`n73c_lemmaP32`: the decomposition of a solution `(A, B)` of `(H_F)` of the shape along the
Rogers–Ramanujan vectors, with the relations between the coefficients and the leading terms of
`β₀`, `β₁`. `n73c_theorem59`: the solutions of the shape of `(H_F)` are `c·(A_h, B_h)`, those of
`(H_Ψ)` are `c·(A_h, diag(1, −1)·B_h)`, with the leading coefficients `3, 1` of `A_h` and `1, 2`
of `B_h`.
-/

@[expose] public section

open Complex Set Filter Metric QSeries.Modular MockTheta.N60
open scoped Real Topology

noncomputable section

namespace MockTheta.N73

/-- The law `(H_Ψ)`: `A(τ) = √2(−iτ)^{−1/2}·𝒮·B(−1/τ)`. -/
def n73c_HPsi (A B : ℂ → Fin 2 → ℂ) : Prop :=
  ∀ τ : ℂ, 0 < τ.im → A τ = n73c_cF τ • Matrix.mulVec rrSMat (B (-1 / τ))

/-- `diag(1, −1)·B`. -/
def n73c_dg (B : ℂ → Fin 2 → ℂ) (s : ℂ) : Fin 2 → ℂ := ![B s 0, -B s 1]

lemma n73c_dg_dg (B : ℂ → Fin 2 → ℂ) : n73c_dg (n73c_dg B) = B := by
  funext s; ext i; fin_cases i <;> simp [n73c_dg]

lemma n73c_S_eq_K_dg (v : Fin 2 → ℂ) :
    Matrix.mulVec rrSMat v = Matrix.mulVec n73c_KMat ![v 0, -v 1] := by
  ext i; fin_cases i <;>
    simp [rrSMat, n73c_KMat, Matrix.mulVec, dotProduct, Fin.sum_univ_two]

lemma n73c_HPsi_iff (A B : ℂ → Fin 2 → ℂ) : n73c_HPsi A B ↔ n73c_HF A (n73c_dg B) := by
  simp only [n73c_HPsi, n73c_HF, n73c_S_eq_K_dg, n73c_dg]

lemma n73c_shape_neg {l : ℝ} {m : ℕ} {y : ℂ → ℂ} (h : n60e_Shape l m y) :
    n60e_Shape l m (fun τ ↦ -y τ) := by
  obtain ⟨F, hF, e⟩ := h
  exact ⟨fun x ↦ -F x, hF.neg, fun τ hτ ↦ by dsimp only; rw [e τ hτ]; ring⟩

lemma n73c_shape_smul {l : ℝ} {m : ℕ} {y : ℂ → ℂ} (h : n60e_Shape l m y) (c : ℂ) :
    n60e_Shape l m (fun τ ↦ c * y τ) := by
  obtain ⟨F, hF, e⟩ := h
  exact ⟨fun x ↦ c * F x, hF.const_mul c, fun τ hτ ↦ by dsimp only; rw [e τ hτ]; ring⟩

lemma n73c_ShapeAB_dg {A B : ℂ → Fin 2 → ℂ} (h : n73c_ShapeAB A B) :
    n73c_ShapeAB A (n73c_dg B) :=
  ⟨h.1, h.2.1, h.2.2.1, n73c_shape_neg h.2.2.2⟩

lemma n73c_ShapeAB_smul {A B : ℂ → Fin 2 → ℂ} (h : n73c_ShapeAB A B) (c : ℂ) :
    n73c_ShapeAB (fun τ ↦ c • A τ) (fun s ↦ c • B s) :=
  ⟨n73c_shape_smul h.1 c, n73c_shape_smul h.2.1 c, n73c_shape_smul h.2.2.1 c,
    n73c_shape_smul h.2.2.2 c⟩

lemma n73c_HF_smul {A B : ℂ → Fin 2 → ℂ} (h : n73c_HF A B) (c : ℂ) :
    n73c_HF (fun τ ↦ c • A τ) (fun s ↦ c • B s) := by
  intro τ hτ
  simp only [h τ hτ, Matrix.mulVec_smul, smul_comm c]

/-- **Lemma P32** of v70. Let `(A, B)` have the shape and satisfy `(H_F)`. Then
`A = α₀(−𝔥, 𝔤)ᵀ + α₁D(−𝔥, 𝔤)ᵀ` (at `τ`) and `B = β₀(𝔥, 𝔤)ᵀ + β₁D(𝔥, 𝔤)ᵀ` (at `σ`) with `α₀`,
`α₁` holomorphic and power series in `q`, `β₀ = p^{−3/8}ps(p)`, `β₁ = p^{−3/8}ps(p)` with
leading coefficients `b/12` and `5b` where `B₁ = p^{−1/120}(b + …)`, and
`α₀(τ) = √2(−iτ)^{−1/2}β₀(σ)`, `α₁(τ) = √2(−iτ)^{−1/2}τ²β₁(σ)`.

Scope: `α₀ = n73c_al0 A`, `α₁ = n73c_al1 A`, `β₀ = n73c_be0 B`, `β₁ = n73c_be1 B` (the formulas of
the proof); "power series in `q`" is `n73c_Sh 0 1`, `p^{−3/8}ps(p)` is `n73c_Sh (−3/16) 2`
(`p = e^{πiσ}`); `2(π/t)^{1/2}` is written `√2(−iτ)^{−1/2}`; (RR) is proved, not assumed.
[formalises: v70 Lemma P32] -/
theorem n73c_lemmaP32 {A B : ℂ → Fin 2 → ℂ} (hs : n73c_ShapeAB A B) (hl : n73c_HF A B) :
    (∀ τ : ℂ, 0 < τ.im →
      A τ 0 = n73c_al0 A τ * (-rrH τ) + n73c_al1 A τ * n73c_D (fun z ↦ -rrH z) τ ∧
      A τ 1 = n73c_al0 A τ * rrG τ + n73c_al1 A τ * n73c_D rrG τ) ∧
    (∀ s : ℂ, 0 < s.im →
      B s 0 = n73c_be0 B s * rrH s + n73c_be1 B s * n73c_D rrH s ∧
      B s 1 = n73c_be0 B s * rrG s + n73c_be1 B s * n73c_D rrG s) ∧
    (∃ c, n73c_Sh 0 1 c (n73c_al0 A)) ∧ (∃ c, n73c_Sh 0 1 c (n73c_al1 A)) ∧
    (∀ b : ℂ, n73c_Sh (-1 / 240) 2 b (fun s ↦ B s 0) →
      n73c_Sh (-3 / 16) 2 (b / 12) (n73c_be0 B) ∧ n73c_Sh (-3 / 16) 2 (5 * b) (n73c_be1 B)) ∧
    (∀ τ : ℂ, 0 < τ.im → n73c_al0 A τ = n73c_cF τ * n73c_be0 B (-1 / τ) ∧
      n73c_al1 A τ = n73c_cF τ * τ ^ 2 * n73c_be1 B (-1 / τ)) := by
  obtain ⟨⟨a0, ha0⟩, ⟨a1, ha1⟩, ⟨b1, hb1⟩⟩ := (⟨n73c_Sh.of_shape hs.1,
    n73c_Sh.of_shape hs.2.1, n73c_Sh.of_shape hs.2.2.2⟩ : (∃ c, _) ∧ (∃ c, _) ∧ (∃ c, _))
  have heta : ∀ τ : ℂ, 0 < τ.im → ModularForm.eta τ ^ 4 ≠ 0 := fun τ hτ ↦ n73c_eta4_ne hτ
  refine ⟨fun τ hτ ↦ ?_, fun s hs' ↦ n73c_B_decomp B hs', ?_, ?_, fun b hb0 ↦ ⟨?_, ?_⟩,
    fun τ hτ ↦ n73c_al_rel hl hτ⟩
  · obtain ⟨d0, d1⟩ := n73c_A_decomp A hτ
    rw [n73c_D_neg]
    exact ⟨by rw [d0]; ring, d1⟩
  · have h1 : n73c_Sh (1 / 6) 1 _ (fun τ ↦ A τ 0 * n73c_D rrG τ) :=
      (ha0.mul n73c_Sh_DrrG).congr_l (by norm_num)
    have h2 : n73c_Sh (1 / 6) 1 _ (fun τ ↦ A τ 1 * n73c_D rrH τ) :=
      (ha1.mul n73c_Sh_DrrH).congr_l (by norm_num)
    have h := (((h1.add h2).const_mul 5).div n73c_Sh_eta4 one_pos heta one_ne_zero).congr_l
      (by norm_num : (1 / 6 : ℝ) - 1 / 6 = 0)
    exact ⟨_, h.congr fun τ _ ↦ by simp [n73c_al0]⟩
  · have h1 : n73c_Sh (1 / 6) 1 _ (fun τ ↦ rrH τ * A τ 1) :=
      (n73c_Sh_rrH.mul ha1).congr_l (by norm_num)
    have h2 : n73c_Sh (1 / 6) 1 _ (fun τ ↦ rrG τ * A τ 0) :=
      (n73c_Sh_rrG.mul ha0).congr_l (by norm_num)
    have h := (((h1.add h2).const_mul (-5)).div n73c_Sh_eta4 one_pos heta one_ne_zero).congr_l
      (by norm_num : (1 / 6 : ℝ) - 1 / 6 = 0)
    exact ⟨_, h.congr fun τ _ ↦ by simp [n73c_al1]⟩
  · have h1 : n73c_Sh (-1 / 48) 2 0 (fun s ↦ B s 1 * n73c_D rrH s) :=
      ((hb1.mul n73c_Sh_DrrH.two).lower two_pos).congr_l (by norm_num)
    have h2 : n73c_Sh (-1 / 48) 2 _ (fun s ↦ B s 0 * n73c_D rrG s) :=
      (hb0.mul n73c_Sh_DrrG.two).congr_l (by norm_num)
    have h := (((h1.sub h2).const_mul 5).div n73c_Sh_eta4_two two_pos heta one_ne_zero).congr_l
      (by norm_num : (-1 / 48 : ℝ) - 1 / 6 = -3 / 16)
    exact (h.congr_c (by ring)).congr fun τ _ ↦ by simp [n73c_be0]
  · have h1 : n73c_Sh (-1 / 48) 2 _ (fun s ↦ rrG s * B s 0) :=
      (n73c_Sh_rrG.two.mul hb0).congr_l (by norm_num)
    have h2 : n73c_Sh (-1 / 48) 2 0 (fun s ↦ rrH s * B s 1) :=
      ((n73c_Sh_rrH.two.mul hb1).lower two_pos).congr_l (by norm_num)
    have h := (((h1.sub h2).const_mul 5).div n73c_Sh_eta4_two two_pos heta one_ne_zero).congr_l
      (by norm_num : (-1 / 48 : ℝ) - 1 / 6 = -3 / 16)
    exact (h.congr_c (by ring)).congr fun τ _ ↦ by simp [n73c_be1]

/-- **Theorem 59** of v70. With `A_h = ⅔·h₁·[ℰ·(−𝔥, 𝔤) − 30·D(−𝔥, 𝔤)](τ)` and
`B_h = (1/12)·h̃₁·[ℰ̃·(𝔥, 𝔤) + 60·D(𝔥, 𝔤)](σ)`: the pairs of the shape that satisfy `(H_F)` are
`c·(A_h, B_h)`, and those that satisfy `(H_Ψ)` are `c·(A_h, diag(1, −1)·B_h)`, `c` a constant;
`A_h = (3q^{11/60}(1 + …), q^{−1/60}(1 + …))`, `B_h = (p^{−1/120}(1 + …), 2p^{71/120}(1 + …))`.

Scope: "the shape" is `n73c_ShapeAB`; `(H_F)`, `(H_Ψ)` with `2(π/t)^{1/2} = √2(−iτ)^{−1/2}`
(`n73c_HF`, `n73c_HPsi`); equalities on `Im τ > 0`, `Im σ > 0`; the leading coefficients via
`n73c_Sh`. (RR), (E) are proved. The proof differs from the text at `α₀`: `α₀/h₁ − c₀ℰ` is shown
to vanish by the valence argument `QSeries.Modular.eq_zero_of_gamma0Two` (a form of weight `2`
for `τ ↦ τ + 1`, `τ ↦ τ/(1 − 2τ)` decaying at `∞`, bounded at `0`), and `α₁/h₁ − c₁` likewise
in weight `0`; so neither the zeros of `ℰ` (Lemma P31 (b), (V)) nor (Γ₂) are needed.
[formalises: v70 Theorem 59] -/
theorem n73c_theorem59 :
    (∀ c : ℂ, n73c_ShapeAB (fun τ ↦ c • n73c_Ah τ) (fun s ↦ c • n73c_Bh s) ∧
      n73c_HF (fun τ ↦ c • n73c_Ah τ) (fun s ↦ c • n73c_Bh s)) ∧
    (∀ A B : ℂ → Fin 2 → ℂ, n73c_ShapeAB A B → n73c_HF A B →
      ∃ c : ℂ, (∀ τ : ℂ, 0 < τ.im → A τ = c • n73c_Ah τ) ∧
        ∀ s : ℂ, 0 < s.im → B s = c • n73c_Bh s) ∧
    (∀ c : ℂ, n73c_ShapeAB (fun τ ↦ c • n73c_Ah τ) (fun s ↦ c • n73c_dg n73c_Bh s) ∧
      n73c_HPsi (fun τ ↦ c • n73c_Ah τ) (fun s ↦ c • n73c_dg n73c_Bh s)) ∧
    (∀ A B : ℂ → Fin 2 → ℂ, n73c_ShapeAB A B → n73c_HPsi A B →
      ∃ c : ℂ, (∀ τ : ℂ, 0 < τ.im → A τ = c • n73c_Ah τ) ∧
        ∀ s : ℂ, 0 < s.im → B s = c • n73c_dg n73c_Bh s) ∧
    n73c_Sh (11 / 60) 1 3 (fun τ ↦ n73c_Ah τ 0) ∧ n73c_Sh (-1 / 60) 1 1 (fun τ ↦ n73c_Ah τ 1) ∧
    n73c_Sh (-1 / 240) 2 1 (fun s ↦ n73c_Bh s 0) ∧
    n73c_Sh (71 / 240) 2 2 (fun s ↦ n73c_Bh s 1) := by
  have hdgs : ∀ c : ℂ, (fun s ↦ c • n73c_dg n73c_Bh s) = n73c_dg (fun s ↦ c • n73c_Bh s) := by
    intro c; funext s; ext i; fin_cases i <;> simp [n73c_dg]
  refine ⟨fun c ↦ ⟨n73c_ShapeAB_smul n73c_ShapeAB_h c, n73c_HF_smul n73c_HF_h c⟩,
    fun A B hs hl ↦ n73c_theorem59_F_unique hs hl, fun c ↦ ?_, fun A B hs hl ↦ ?_,
    n73c_Sh_Ah0, n73c_Sh_Ah1, n73c_Sh_Bh0, n73c_Sh_Bh1⟩
  · rw [hdgs, n73c_HPsi_iff, n73c_dg_dg]
    exact ⟨n73c_ShapeAB_dg (n73c_ShapeAB_smul n73c_ShapeAB_h c), n73c_HF_smul n73c_HF_h c⟩
  · rw [n73c_HPsi_iff] at hl
    obtain ⟨c, hA, hB⟩ := n73c_theorem59_F_unique (n73c_ShapeAB_dg hs) hl
    refine ⟨c, hA, fun s hs' ↦ ?_⟩
    have := hB s hs'
    ext i; fin_cases i
    · have h0 := congrFun this 0
      simpa [n73c_dg] using h0
    · have h1 := congrFun this 1
      simp [n73c_dg] at h1 ⊢
      linear_combination -h1

end MockTheta.N73
