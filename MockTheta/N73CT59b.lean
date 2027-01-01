module

public import MockTheta.N73CT59a
import Mathlib.Tactic

/-!
# v70 Theorem 59, first part: `(A_h, B_h)` solves `(H_F)`

`A_h = ⅔·h₁·[ℰ·(−𝔥, 𝔤) − 30·D(−𝔥, 𝔤)]` (at `τ`), `B_h = (1/12)·h̃₁·[ℰ̃·(𝔥, 𝔤) + 60·D(𝔥, 𝔤)]`
(at `σ`). The law `(H_F)`: `A(τ) = 2(π/t)^{1/2}·K·B(−1/τ)` with `2(π/t)^{1/2} = √2(−iτ)^{−1/2}`
(`t = −2πiτ`). The shapes: `A_h = (3q^{11/60}(1 + …), q^{−1/60}(1 + …))`,
`B_h = (p^{−1/120}(1 + …), 2p^{71/120}(1 + …))`.
-/

@[expose] public section

open Complex Set Filter Metric QSeries.Modular MockTheta.N60
open scoped Real Topology

noncomputable section

namespace MockTheta.N73

/-- `2(π/t)^{1/2} = √2·(−iτ)^{−1/2}`. -/
def n73c_cF (τ : ℂ) : ℂ := (Real.sqrt 2 : ℂ) * (-I * τ) ^ (-(1 / 2) : ℂ)

/-- `A_h = ⅔·h₁·[ℰ·(−𝔥, 𝔤) − 30·D(−𝔥, 𝔤)]`. -/
def n73c_Ah (τ : ℂ) : Fin 2 → ℂ :=
  ![2 / 3 * n73c_h1 τ * (30 * n73c_D rrH τ - n73c_calE τ * rrH τ),
    2 / 3 * n73c_h1 τ * (n73c_calE τ * rrG τ - 30 * n73c_D rrG τ)]

/-- `B_h = (1/12)·h̃₁·[ℰ̃·(𝔥, 𝔤) + 60·D(𝔥, 𝔤)]`. -/
def n73c_Bh (s : ℂ) : Fin 2 → ℂ :=
  ![1 / 12 * n73c_h1t s * (n73c_calEt s * rrH s + 60 * n73c_D rrH s),
    1 / 12 * n73c_h1t s * (n73c_calEt s * rrG s + 60 * n73c_D rrG s)]

/-- The law `(H_F)`: `A(τ) = √2(−iτ)^{−1/2}·K·B(−1/τ)`. -/
def n73c_HF (A B : ℂ → Fin 2 → ℂ) : Prop :=
  ∀ τ : ℂ, 0 < τ.im → A τ = n73c_cF τ • Matrix.mulVec n73c_KMat (B (-1 / τ))

/-- The shape of the laws: `A = (q^{11/60}ps(q), q^{−1/60}ps(q))`,
`B = (p^{−1/120}ps(p), p^{71/120}ps(p))`, `p = e^{πiσ}`. -/
def n73c_ShapeAB (A B : ℂ → Fin 2 → ℂ) : Prop :=
  n60e_Shape (11 / 60) 1 (fun τ ↦ A τ 0) ∧ n60e_Shape (-1 / 60) 1 (fun τ ↦ A τ 1) ∧
    n60e_Shape (-1 / 240) 2 (fun s ↦ B s 0) ∧ n60e_Shape (71 / 240) 2 (fun s ↦ B s 1)

lemma n73c_negI_ne {τ : ℂ} (hτ : 0 < τ.im) : -I * τ ≠ 0 :=
  mul_ne_zero (neg_ne_zero.2 I_ne_zero) (n73c_ne_zero hτ)

lemma n73c_arg_negI_ne {τ : ℂ} (hτ : 0 < τ.im) : (-I * τ).arg ≠ π := by
  intro h
  have := (Complex.arg_eq_pi_iff.1 h).1
  have e : (-I * τ).re = τ.im := by simp
  rw [e] at this; linarith

/-- `√2(−iτ)^{−1/2}·h̃₁(−1/τ) = −4h₁(τ)/τ²`. -/
lemma n73c_cF_h1t {τ : ℂ} (hτ : 0 < τ.im) :
    n73c_cF τ * n73c_h1t (-1 / τ) = -4 * n73c_h1 τ / τ ^ 2 := by
  have hτ0 := n73c_ne_zero hτ
  have hz := n73c_negI_ne hτ
  set L := Complex.log (-I * τ)
  have hσ : -I * (-1 / τ) = (-I * τ)⁻¹ := by field_simp; exact I_sq
  have hlog : Complex.log (-I * (-1 / τ)) = -L := by
    rw [hσ, Complex.log_inv]; exact n73c_arg_negI_ne hτ
  rw [n73c_h1_law hτ, n73c_cF]
  have hz' : -I * (-1 / τ) ≠ 0 := by rw [hσ]; exact inv_ne_zero hz
  rw [cpow_def_of_ne_zero hz (-(1 / 2)), cpow_def_of_ne_zero hz' (-(3 / 2)), hlog]
  have h2 : (2 : ℂ) ^ (-(3 / 2) : ℂ) = cexp (Real.log 2 * -(3 / 2)) := by
    rw [cpow_def_of_ne_zero two_ne_zero, show (2 : ℂ) = ((2 : ℝ) : ℂ) by norm_num,
      ← ofReal_log (by norm_num)]
  have hs2 : (Real.sqrt 2 : ℂ) = cexp (Real.log 2 / 2) := by
    rw [Real.sqrt_eq_rpow, Real.rpow_def_of_pos two_pos, ofReal_exp]; push_cast; ring_nf
  rw [h2, hs2]
  have hL : cexp L = -I * τ := Complex.exp_log hz
  have key : cexp (Real.log 2 / 2) * cexp (L * -(1 / 2)) * τ ^ 2 =
      -4 * (cexp (Real.log 2 * -(3 / 2)) * cexp (-L * -(3 / 2))) := by
    have e4 : cexp (Real.log 2 / 2) = 4 * cexp (Real.log 2 * -(3 / 2)) := by
      have : (4 : ℂ) = cexp (2 * Real.log 2) := by
        rw [show (2 : ℂ) * Real.log 2 = ((2 * Real.log 2 : ℝ) : ℂ) by push_cast; ring,
          ← ofReal_exp, show 2 * Real.log 2 = Real.log 4 by
            rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]; norm_num,
          Real.exp_log (by norm_num)]; norm_num
      rw [this, ← Complex.exp_add]; congr 1; ring
    have eL : cexp (L * -(1 / 2)) * τ ^ 2 = -cexp (-L * -(3 / 2)) := by
      have : cexp (L * -(1 / 2)) = cexp (-L * -(3 / 2)) * (cexp L)⁻¹ ^ 2 := by
        rw [← Complex.exp_neg, ← Complex.exp_nat_mul, ← Complex.exp_add]; congr 1; push_cast; ring
      rw [this, hL]
      field_simp
      rw [I_sq]; norm_num
    rw [e4, mul_assoc, eL]; ring
  rw [eq_div_iff (pow_ne_zero 2 hτ0)]
  linear_combination n73c_h1t (-1 / τ) * key

lemma n73c_Bh_eq (s : ℂ) : n73c_Bh s = (1 / 12 * n73c_h1t s) •
    (n73c_calEt s • ![rrH s, rrG s] + (60 : ℂ) • ![n73c_D rrH s, n73c_D rrG s]) := by
  ext i; fin_cases i <;> simp [n73c_Bh]

lemma n73c_D_neg (f : ℂ → ℂ) (τ : ℂ) : n73c_D (fun z ↦ -f z) τ = -n73c_D f τ := by
  simp [n73c_D, neg_div]

lemma n73c_calEt_law {τ : ℂ} (hτ : 0 < τ.im) :
    n73c_calEt (-1 / τ) = -2 * τ ^ 2 * n73c_calE τ := by
  rw [n73c_calE_law hτ]
  have := n73c_ne_zero hτ
  field_simp

/-- `(A_h, B_h)` satisfies `(H_F)`. -/
lemma n73c_HF_h : n73c_HF n73c_Ah n73c_Bh := by
  intro τ hτ
  have hτ0 := n73c_ne_zero hτ
  rw [n73c_Bh_eq, Matrix.mulVec_smul, Matrix.mulVec_add, Matrix.mulVec_smul, Matrix.mulVec_smul,
    n73c_K_law hτ, n73c_K_D_law hτ, n73c_D_neg, n73c_calEt_law hτ]
  have hc := n73c_cF_h1t hτ
  ext i; fin_cases i
  · simp [n73c_Ah]
    linear_combination (norm := skip) (-(1 / 12 * (2 * τ ^ 2 * n73c_calE τ * rrH τ -
      60 * τ ^ 2 * n73c_D rrH τ))) * hc
    field_simp; ring
  · simp [n73c_Ah]
    linear_combination (norm := skip) (-(1 / 12 * (60 * τ ^ 2 * n73c_D rrG τ -
      2 * τ ^ 2 * n73c_calE τ * rrG τ))) * hc
    field_simp; ring

/-- The shapes of `A_h`, `B_h` with their leading coefficients. -/
lemma n73c_Sh_Ah0 : n73c_Sh (11 / 60) 1 3 (fun τ ↦ n73c_Ah τ 0) := by
  have h := ((n73c_Sh_DrrH.const_mul 30).sub ((n73c_Sh_calE.mul n73c_Sh_rrH).congr_l
    (by norm_num))) |> fun h ↦ (n73c_Sh_h1.mul h).const_mul (2 / 3)
  refine ((h.congr_l (by norm_num)).congr_c (by norm_num)).congr fun τ _ ↦ ?_
  simp [n73c_Ah]; ring

lemma n73c_Sh_Ah1 : n73c_Sh (-1 / 60) 1 1 (fun τ ↦ n73c_Ah τ 1) := by
  have h := (((n73c_Sh_calE.mul n73c_Sh_rrG).congr_l (by norm_num)).sub
    (n73c_Sh_DrrG.const_mul 30)) |> fun h ↦ (n73c_Sh_h1.mul h).const_mul (2 / 3)
  refine ((h.congr_l (by norm_num)).congr_c (by norm_num)).congr fun τ _ ↦ ?_
  simp [n73c_Ah]; ring

lemma n73c_Sh_Bh0 : n73c_Sh (-1 / 240) 2 1 (fun s ↦ n73c_Bh s 0) := by
  have h := (((n73c_Sh_calEt.mul n73c_Sh_rrH.two).congr_l (by norm_num)).add
    (n73c_Sh_DrrH.two.const_mul 60)) |> fun h ↦ (n73c_Sh_h1t.mul h).const_mul (1 / 12)
  refine ((h.congr_l (by norm_num)).congr_c (by norm_num)).congr fun τ _ ↦ ?_
  simp [n73c_Bh]; ring

lemma n73c_Sh_Bh1 : n73c_Sh (71 / 240) 2 2 (fun s ↦ n73c_Bh s 1) := by
  -- `𝔤 + 60·D𝔤` has leading coefficient `0` and only even powers of `p`
  have h0 : n73c_Sh (-1 / 60) 1 0 (fun τ ↦ rrG τ + 60 * n73c_D rrG τ) := by
    have := n73c_Sh_rrG.add (n73c_Sh_DrrG.const_mul 60)
    exact this.congr_c (by norm_num)
  obtain ⟨c', hc'⟩ := h0.raise one_pos
  have h1 : n73c_Sh (29 / 60) 2 0 (fun τ ↦ rrG τ + 60 * n73c_D rrG τ) :=
    (hc'.two.lower two_pos).congr_l (by norm_num :
      (-1 / 60 + 1 / ((1 : ℕ) : ℝ)) - 1 / ((2 : ℕ) : ℝ) = 29 / 60)
  have h2 : n73c_Sh (29 / 60) 2 24 (fun τ ↦ (n73c_calEt τ - 1) * rrG τ) :=
    ((n73c_Sh_calEt_sub.mul n73c_Sh_rrG.two).congr_l
      (by norm_num : (1 / 2 : ℝ) + -1 / 60 = 29 / 60)).congr_c (by norm_num)
  have h := (h2.add h1) |> fun h ↦ (n73c_Sh_h1t.mul h).const_mul (1 / 12)
  refine ((h.congr_l (by norm_num)).congr_c (by norm_num)).congr fun τ _ ↦ ?_
  simp [n73c_Bh]; ring

lemma n73c_ShapeAB_h : n73c_ShapeAB n73c_Ah n73c_Bh :=
  ⟨n73c_Sh_Ah0.shape, n73c_Sh_Ah1.shape, n73c_Sh_Bh0.shape, n73c_Sh_Bh1.shape⟩

end MockTheta.N73
