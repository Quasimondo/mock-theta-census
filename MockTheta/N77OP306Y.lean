module

public import MockTheta.N77OP374S
public import QSeries.Analytic.SlitContinuation2
import Mathlib.Tactic

/-!
# The comparison matrix of two words and its uniqueness on `ℍ⁻`

For two words `ŵ₁, ŵ₂` with the same matrix and `ŵ₁·P = τ₁^{r₀}τ_x^{s₀}(ŵ₂·P)`, the matrix
`𝐘(P) = Ω_{ŵ₂}(P)·𝐌_{0,s₀}(ŵ₂·P)·Ω_{ŵ₁}(P)⁻¹` (`n77_oo_Yw`) satisfies
`𝐘(λ_{m,n;0,0}P) = 𝐌_{n,0}(P)⁻¹·𝐘(P)·𝐌_{n,0}(P)` (`n77_oo_Yw_lat`, Lemma P373 (iii) and the
`ℤ²`-cocycle law of `𝐌`), hence `𝐘(σ₁P) = 𝐘(P)` and `𝐀_y(P)𝐘(σ_xP) = 𝐘(P)𝐀_y(P)`.
`n77_oo_Y_one`: such a matrix function, holomorphic in `x` on an open preconnected set meeting
`ℍ⁻` and entire in `a` there, is `I₃` (Lemma P372 (ii) and continuation).
-/

@[expose] public section

open Complex Set Filter Topology
open scoped Real

noncomputable section

namespace MockTheta.N77

open MockTheta.Z9 MockTheta.N34 MockTheta.N37 MockTheta.N39 MockTheta.N54 QSeries.Analytic
  QSeries.Modular

/-- `𝐘(P) = Ω_{ŵ₂}(P)·𝐌_{0,s₀}(ŵ₂·P)·Ω_{ŵ₁}(P)⁻¹`. -/
def n77_oo_Yw (w₁ w₂ : List n77_oo_Gen) (s₀ : ℤ) (p : ℂ × ℂ × ℂ) : Matrix (Fin 3) (Fin 3) ℂ :=
  n77_oo_wOm w₂ p * n77_oo_MP 0 s₀ (n77_oo_wact w₂ p).1 (n77_oo_wact w₂ p).2.1
    (n77_oo_wact w₂ p).2.2 * (n77_oo_wOm w₁ p)⁻¹

lemma n77_oo_wgood_end {w : List n77_oo_Gen} :
    ∀ {p : ℂ × ℂ × ℂ}, n77_oo_wgood w p →
      n77_oo_goodP (n77_oo_wact w p).1 (n77_oo_wact w p).2.2 := by
  induction w with
  | nil => intro p h; exact h
  | cons g w ih => intro p h; exact ih h.2.2

lemma n77_oo_lv_zero (M : Matrix (Fin 2) (Fin 2) ℤ) : n77_oo_lv M (0, 0) = (0, 0) := by
  simp [n77_oo_lv]

lemma n77_oo_lam_zero (m n : ℤ) (p : ℂ × ℂ × ℂ) :
    n77_oo_lam m n 0 0 p = (p.1, p.2.1 + m + n * p.1, p.2.2) := by
  simp [n77_oo_lam]

/-- **Covariance of the comparison matrix**: `𝐘(λP) = 𝐌_{n,0}(P)⁻¹·𝐘(P)·𝐌_{n,0}(P)` for
`λ = σ₁^m σ_x^n`. -/
theorem n77_oo_Yw_lat {w₁ w₂ : List n77_oo_Gen} (hw : n77_oo_wmat w₁ = n77_oo_wmat w₂)
    {r₀ s₀ : ℤ} {p : ℂ × ℂ × ℂ} (h₁ : n77_oo_wgood w₁ p) (h₂ : n77_oo_wgood w₂ p)
    (hrel : n77_oo_wact w₁ p = n77_oo_lam 0 0 r₀ s₀ (n77_oo_wact w₂ p)) (m n : ℤ) :
    n77_oo_Yw w₁ w₂ s₀ (n77_oo_lam m n 0 0 p) =
      (n77_oo_MP n 0 p.1 p.2.1 p.2.2)⁻¹ * n77_oo_Yw w₁ w₂ s₀ p * n77_oo_MP n 0 p.1 p.2.1 p.2.2 := by
  obtain ⟨x, a, c⟩ := p
  have hp := n77_oo_wgood_P h₂
  have hg2 := n77_oo_wgood_end h₂
  have hO1 := n77_oo_wOm_lat h₁ m n 0 0
  have hO2 := n77_oo_wOm_lat h₂ m n 0 0
  have hA2 := n77_oo_wact_lat h₂ m n 0 0
  rw [hw, n77_oo_lv_zero] at hO1
  rw [n77_oo_lv_zero] at hO2 hA2
  rw [hrel] at hO1
  unfold n77_oo_Yw
  rw [hO1, hO2, hA2]
  set n' := (n77_oo_lv (n77_oo_wmat w₂) (m, n)).2
  set m' := (n77_oo_lv (n77_oo_wmat w₂) (m, n)).1
  generalize n77_oo_wact w₂ (x, a, c) = Q at hg2 ⊢
  obtain ⟨x₂, a₂, c₂⟩ := Q
  simp only [n77_oo_lam, Int.cast_zero, zero_mul, add_zero] at hg2 ⊢
  -- the cocycle identity
  have hc1 := n77_oo_MP_add (a := a₂) hg2 n' 0 0 s₀
  have hc2 := n77_oo_MP_add (a := a₂) hg2 0 s₀ n' 0
  simp only [add_zero, zero_add, Int.cast_zero, zero_mul] at hc1 hc2
  have hQ1 : n77_oo_goodP x₂ (c₂ + s₀ * x₂) := n77_oo_goodP_add hg2 s₀
  have hu1 := n77_oo_MP_unit hQ1 n' 0 a₂
  have hint : n77_oo_MP n' 0 x₂ a₂ (c₂ + r₀ + s₀ * x₂) = n77_oo_MP n' 0 x₂ a₂ (c₂ + s₀ * x₂) := by
    have := n77_oo_MP_int n' 0 x₂ a₂ (c₂ + s₀ * x₂) 0 r₀
    rw [Int.cast_zero, add_zero, show c₂ + s₀ * x₂ + r₀ = c₂ + r₀ + s₀ * x₂ by ring] at this
    exact this
  have hint2 : n77_oo_MP 0 s₀ x₂ (a₂ + m' + n' * x₂) c₂ = n77_oo_MP 0 s₀ x₂ (a₂ + n' * x₂) c₂ := by
    have := n77_oo_MP_int 0 s₀ x₂ (a₂ + n' * x₂) c₂ m' 0
    rw [Int.cast_zero, add_zero, show a₂ + n' * x₂ + m' = a₂ + m' + n' * x₂ by ring] at this
    exact this
  have hu := n77_oo_MP_unit hp n 0 a
  rw [hint, hint2, Matrix.mul_inv_rev, Matrix.mul_inv_rev,
    Matrix.nonsing_inv_nonsing_inv _ hu]
  have key : n77_oo_MP n' 0 x₂ a₂ c₂ * n77_oo_MP 0 s₀ x₂ (a₂ + n' * x₂) c₂ *
      (n77_oo_MP n' 0 x₂ a₂ (c₂ + s₀ * x₂))⁻¹ = n77_oo_MP 0 s₀ x₂ a₂ c₂ := by
    rw [← hc1, hc2, Matrix.mul_assoc, Matrix.mul_nonsing_inv _ hu1, Matrix.mul_one]
  calc _ = (n77_oo_MP n 0 x a c)⁻¹ * n77_oo_wOm w₂ (x, a, c) *
        (n77_oo_MP n' 0 x₂ a₂ c₂ * n77_oo_MP 0 s₀ x₂ (a₂ + n' * x₂) c₂ *
          (n77_oo_MP n' 0 x₂ a₂ (c₂ + s₀ * x₂))⁻¹) * (n77_oo_wOm w₁ (x, a, c))⁻¹ *
        n77_oo_MP n 0 x a c := by simp only [Matrix.mul_assoc]
    _ = _ := by rw [key]; simp only [Matrix.mul_assoc]

/-- `𝐘(σ₁P) = 𝐘(P)`. -/
lemma n77_oo_Yw_s1 {w₁ w₂ : List n77_oo_Gen} (hw : n77_oo_wmat w₁ = n77_oo_wmat w₂)
    {r₀ s₀ : ℤ} {x a c₀ : ℂ} (h₁ : n77_oo_wgood w₁ (x, a, c₀)) (h₂ : n77_oo_wgood w₂ (x, a, c₀))
    (hrel : n77_oo_wact w₁ (x, a, c₀) = n77_oo_lam 0 0 r₀ s₀ (n77_oo_wact w₂ (x, a, c₀))) :
    n77_oo_Yw w₁ w₂ s₀ (x, a + 1, c₀) = n77_oo_Yw w₁ w₂ s₀ (x, a, c₀) := by
  have h := n77_oo_Yw_lat hw h₁ h₂ hrel 1 0
  rw [n77_oo_lam_zero] at h
  simp only [Int.cast_one, Int.cast_zero, zero_mul, add_zero] at h
  rw [h]
  simp [n77_oo_MP, n77_oo_M_zero]

/-- `𝐀_y(P)·𝐘(σ_xP) = 𝐘(P)·𝐀_y(P)`. -/
lemma n77_oo_Yw_sx {w₁ w₂ : List n77_oo_Gen} (hw : n77_oo_wmat w₁ = n77_oo_wmat w₂)
    {r₀ s₀ : ℤ} {x a c₀ : ℂ} (h₁ : n77_oo_wgood w₁ (x, a, c₀)) (h₂ : n77_oo_wgood w₂ (x, a, c₀))
    (hrel : n77_oo_wact w₁ (x, a, c₀) = n77_oo_lam 0 0 r₀ s₀ (n77_oo_wact w₂ (x, a, c₀))) :
    n77_oo_AP x a c₀ * n77_oo_Yw w₁ w₂ s₀ (x, a + x, c₀) =
      n77_oo_Yw w₁ w₂ s₀ (x, a, c₀) * n77_oo_AP x a c₀ := by
  have h := n77_oo_Yw_lat hw h₁ h₂ hrel 0 1
  rw [n77_oo_lam_zero] at h
  simp only [Int.cast_one, Int.cast_zero, one_mul, add_zero] at h
  rw [n77_oo_MP_one_zero] at h
  rw [h]
  simp only [← Matrix.mul_assoc]
  rw [Matrix.mul_nonsing_inv _ (n77_oo_AP_unit x a c₀), Matrix.one_mul]

/-! ### Uniqueness -/

/-- **A matrix function with the covariance of `𝐘` is `I₃`**: holomorphic in `x` on an open
preconnected `V` meeting `ℍ⁻`; for `x ∈ V ∩ ℍ⁻` off a countable set: entire and `1`-periodic in
`a`, `𝐀_y(P)𝐘(σ_xP) = 𝐘(P)𝐀_y(P)`, first column `(1, 0, 0)`, `y ∉ {1, q⁻¹, q⁻², …}`. -/
theorem n77_oo_Y_one {Y : ℂ → ℂ → Matrix (Fin 3) (Fin 3) ℂ} {c₀ : ℂ} {V : Set ℂ}
    (hVo : IsOpen V) (hVp : IsPreconnected V) (hV1 : ∃ x ∈ V, x.im < 0) {C : Set ℂ}
    (hC : C.Countable) (hdx : ∀ a, ∀ x ∈ V, n77_oo_DA (fun t ↦ Y t a) x)
    (hda : ∀ x ∈ V, x.im < 0 → x ∉ C → ∀ a, n77_oo_DA (fun b ↦ Y x b) a)
    (hper : ∀ x ∈ V, x.im < 0 → x ∉ C → ∀ a, Y x (a + 1) = Y x a)
    (htw : ∀ x ∈ V, x.im < 0 → x ∉ C → ∀ a,
      n77_oo_AP x a c₀ * Y x (a + x) = Y x a * n77_oo_AP x a c₀)
    (hcol : ∀ x ∈ V, x.im < 0 → x ∉ C → ∀ a, Y x a 0 0 = 1 ∧ Y x a 1 0 = 0 ∧ Y x a 2 0 = 0)
    (hy : ∀ x ∈ V, x.im < 0 → x ∉ C → ∀ m : ℕ, n34_l_yv x c₀ * z9_Q x ^ m ≠ 1) :
    ∀ x ∈ V, ∀ a, Y x a = 1 := by
  intro x hx a
  ext i j
  refine eqOn_of_preconnected_lower (f := fun t ↦ Y t a i j)
    (g := fun _ ↦ (1 : Matrix (Fin 3) (Fin 3) ℂ) i j) hVo hVp hV1
    (fun t ht ↦ (hdx a t ht i j).differentiableWithinAt) (differentiableOn_const _) hC
    (fun t ht hti htC ↦ ?_) x hx
  have h1 := n77_oo_P372_periodic (x := t) (y := n34_l_yv t c₀) (n77_oo_norm_q hti)
    (n54_y_yv_ne t c₀) (hy t ht hti htC) (fun b ↦ Y t b)
    (fun i j b ↦ hda t ht hti htC b i j) (hper t ht hti htC) (hcol t ht hti htC)
    (htw t ht hti htC) a
  simp only [h1]

end MockTheta.N77
