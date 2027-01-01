module

public import MockTheta.N73CT59b
public import QSeries.Modular.Gamma0TwoVanish
import Mathlib.Tactic

/-!
# v70 Lemma P32 and the uniqueness half of Theorem 59

For `(A, B)` of the shape with `(H_F)`: with `W = 𝔤D𝔥 − 𝔥D𝔤 = η⁴/5`,
`α₀ = 5(A₁D𝔤 + A₂D𝔥)/η⁴`, `α₁ = −5(𝔥A₂ + 𝔤A₁)/η⁴` (at `τ`), `β₀ = 5(B₂D𝔥 − B₁D𝔤)/η⁴`,
`β₁ = 5(𝔤B₁ − 𝔥B₂)/η⁴` (at `σ`), `A = α₀(−𝔥, 𝔤) + α₁D(−𝔥, 𝔤)`, `B = β₀(𝔥, 𝔤) + β₁D(𝔥, 𝔤)`,
and `α₀(τ) = √2(−iτ)^{−1/2}β₀(σ)`, `α₁(τ) = √2(−iτ)^{−1/2}τ²β₁(σ)` (Lemma P32).

Theorem 59: `α₁/h₁` (weight `0`) and `α₀/h₁ − c₀ℰ` (weight `2`) are invariant under `τ ↦ τ + 1`
and `τ ↦ τ/(1 − 2τ)`, decay at `∞` and are bounded at `0`; so they vanish
(`QSeries.Modular.eq_zero_of_gamma0Two`; this replaces the argument with the zeros of `ℰ`, Lemma
P31 (b), and (Γ₂) in the text). The leading term of `B₂` gives `c₁ = −30c₀`.
-/

@[expose] public section

open Complex Set Filter Metric QSeries.Modular MockTheta.N60
open scoped Real Topology

noncomputable section

namespace MockTheta.N73

/-- `α₀ = 5(A₁D𝔤 + A₂D𝔥)/η⁴`. -/
def n73c_al0 (A : ℂ → Fin 2 → ℂ) (τ : ℂ) : ℂ :=
  5 * (A τ 0 * n73c_D rrG τ + A τ 1 * n73c_D rrH τ) / ModularForm.eta τ ^ 4

/-- `α₁ = −5(𝔥A₂ + 𝔤A₁)/η⁴`. -/
def n73c_al1 (A : ℂ → Fin 2 → ℂ) (τ : ℂ) : ℂ :=
  -(5 * (rrH τ * A τ 1 + rrG τ * A τ 0)) / ModularForm.eta τ ^ 4

/-- `β₀ = 5(B₂D𝔥 − B₁D𝔤)/η⁴`. -/
def n73c_be0 (B : ℂ → Fin 2 → ℂ) (s : ℂ) : ℂ :=
  5 * (B s 1 * n73c_D rrH s - B s 0 * n73c_D rrG s) / ModularForm.eta s ^ 4

/-- `β₁ = 5(𝔤B₁ − 𝔥B₂)/η⁴`. -/
def n73c_be1 (B : ℂ → Fin 2 → ℂ) (s : ℂ) : ℂ :=
  5 * (rrG s * B s 0 - rrH s * B s 1) / ModularForm.eta s ^ 4

lemma n73c_eta4_ne {τ : ℂ} (hτ : 0 < τ.im) : ModularForm.eta τ ^ 4 ≠ 0 :=
  pow_ne_zero _ (n73c_eta_ne hτ)

/-- `A = α₀(−𝔥, 𝔤) + α₁D(−𝔥, 𝔤)`. -/
lemma n73c_A_decomp (A : ℂ → Fin 2 → ℂ) {τ : ℂ} (hτ : 0 < τ.im) :
    A τ 0 = -(n73c_al0 A τ * rrH τ) - n73c_al1 A τ * n73c_D rrH τ ∧
    A τ 1 = n73c_al0 A τ * rrG τ + n73c_al1 A τ * n73c_D rrG τ := by
  have hW := n73c_rrW hτ
  have he := n73c_eta_ne hτ
  simp only [n73c_al0, n73c_al1]
  constructor
  · linear_combination (norm := skip) (-5 * A τ 0 / ModularForm.eta τ ^ 4) * hW
    field_simp; ring
  · linear_combination (norm := skip) (-5 * A τ 1 / ModularForm.eta τ ^ 4) * hW
    field_simp; ring

/-- `B = β₀(𝔥, 𝔤) + β₁D(𝔥, 𝔤)`. -/
lemma n73c_B_decomp (B : ℂ → Fin 2 → ℂ) {s : ℂ} (hs : 0 < s.im) :
    B s 0 = n73c_be0 B s * rrH s + n73c_be1 B s * n73c_D rrH s ∧
    B s 1 = n73c_be0 B s * rrG s + n73c_be1 B s * n73c_D rrG s := by
  have hW := n73c_rrW hs
  have he := n73c_eta_ne hs
  simp only [n73c_be0, n73c_be1]
  constructor
  · linear_combination (norm := skip) (-5 * B s 0 / ModularForm.eta s ^ 4) * hW
    field_simp; ring
  · linear_combination (norm := skip) (-5 * B s 1 / ModularForm.eta s ^ 4) * hW
    field_simp; ring

/-- `(H_F)` in terms of `β₀`, `β₁` at `σ = −1/τ`. -/
lemma n73c_A_of_HF {A B : ℂ → Fin 2 → ℂ} (hl : n73c_HF A B) {τ : ℂ} (hτ : 0 < τ.im) :
    A τ 0 = n73c_cF τ * (-(n73c_be0 B (-1 / τ) * rrH τ) -
      n73c_be1 B (-1 / τ) * τ ^ 2 * n73c_D rrH τ) ∧
    A τ 1 = n73c_cF τ * (n73c_be0 B (-1 / τ) * rrG τ +
      n73c_be1 B (-1 / τ) * τ ^ 2 * n73c_D rrG τ) := by
  have hσ : 0 < (-1 / τ).im := im_neg_inv_pos hτ
  obtain ⟨d0, d1⟩ := n73c_B_decomp B hσ
  have hv : B (-1 / τ) = n73c_be0 B (-1 / τ) • ![rrH (-1 / τ), rrG (-1 / τ)] +
      n73c_be1 B (-1 / τ) • ![n73c_D rrH (-1 / τ), n73c_D rrG (-1 / τ)] := by
    ext i; fin_cases i
    · simp [d0]
    · simp [d1]
  have h := hl τ hτ
  rw [hv, Matrix.mulVec_add, Matrix.mulVec_smul, Matrix.mulVec_smul, n73c_K_law hτ,
    n73c_K_D_law hτ, n73c_D_neg] at h
  constructor
  · have := congrFun h 0
    simp at this
    rw [this]; ring
  · have := congrFun h 1
    simp at this
    rw [this]; ring

/-- **Lemma P32** relations: `α₀(τ) = √2(−iτ)^{−1/2}β₀(σ)`, `α₁(τ) = √2(−iτ)^{−1/2}τ²β₁(σ)`. -/
lemma n73c_al_rel {A B : ℂ → Fin 2 → ℂ} (hl : n73c_HF A B) {τ : ℂ} (hτ : 0 < τ.im) :
    n73c_al0 A τ = n73c_cF τ * n73c_be0 B (-1 / τ) ∧
    n73c_al1 A τ = n73c_cF τ * τ ^ 2 * n73c_be1 B (-1 / τ) := by
  obtain ⟨a0, a1⟩ := n73c_A_of_HF hl hτ
  have hW := n73c_rrW hτ
  have he := n73c_eta_ne hτ
  simp only [n73c_al0, n73c_al1, a0, a1]
  constructor
  · linear_combination (norm := skip) (5 * n73c_cF τ * n73c_be0 B (-1 / τ) /
      ModularForm.eta τ ^ 4) * hW
    field_simp; ring
  · linear_combination (norm := skip) (5 * n73c_cF τ * τ ^ 2 * n73c_be1 B (-1 / τ) /
      ModularForm.eta τ ^ 4) * hW
    field_simp; ring

/-- `α₀/h₁`. -/
def n73c_g0 (A : ℂ → Fin 2 → ℂ) (τ : ℂ) : ℂ := n73c_al0 A τ / n73c_h1 τ

/-- `α₁/h₁`. -/
def n73c_g1 (A : ℂ → Fin 2 → ℂ) (τ : ℂ) : ℂ := n73c_al1 A τ / n73c_h1 τ

/-- `β₀/h̃₁`. -/
def n73c_gt0 (B : ℂ → Fin 2 → ℂ) (s : ℂ) : ℂ := n73c_be0 B s / n73c_h1t s

/-- `β₁/h̃₁`. -/
def n73c_gt1 (B : ℂ → Fin 2 → ℂ) (s : ℂ) : ℂ := n73c_be1 B s / n73c_h1t s

lemma n73c_Sh_eta4 : n73c_Sh (1 / 6) 1 1 (fun τ ↦ ModularForm.eta τ ^ 4) :=
  ((n73c_Sh_eta.pow 4).congr_l (by norm_num)).congr_c (by norm_num)

lemma n73c_Sh_eta4_two : n73c_Sh (1 / 6) 2 1 (fun τ ↦ ModularForm.eta τ ^ 4) :=
  ((n73c_Sh_eta.two.pow 4).congr_l (by norm_num)).congr_c (by norm_num)

lemma n73c_Sh_g {A B : ℂ → Fin 2 → ℂ} (hs : n73c_ShapeAB A B) :
    (∃ c, n73c_Sh 0 1 c (n73c_g0 A)) ∧ (∃ c, n73c_Sh 0 1 c (n73c_g1 A)) ∧
    (∃ c, n73c_Sh 0 2 c (n73c_gt0 B)) ∧ (∃ c, n73c_Sh 0 2 c (n73c_gt1 B)) := by
  obtain ⟨⟨a0, ha0⟩, ⟨a1, ha1⟩, ⟨b0, hb0⟩, ⟨b1, hb1⟩⟩ := (⟨n73c_Sh.of_shape hs.1,
    n73c_Sh.of_shape hs.2.1, n73c_Sh.of_shape hs.2.2.1, n73c_Sh.of_shape hs.2.2.2⟩ :
    (∃ c, _) ∧ (∃ c, _) ∧ (∃ c, _) ∧ (∃ c, _))
  have heta : ∀ τ : ℂ, 0 < τ.im → ModularForm.eta τ ^ 4 ≠ 0 := fun τ hτ ↦ n73c_eta4_ne hτ
  have g0 : ∃ c, n73c_Sh 0 1 c (n73c_g0 A) := by
    have h1 : n73c_Sh (1 / 6) 1 _ (fun τ ↦ A τ 0 * n73c_D rrG τ) :=
      (ha0.mul n73c_Sh_DrrG).congr_l (by norm_num)
    have h2 : n73c_Sh (1 / 6) 1 _ (fun τ ↦ A τ 1 * n73c_D rrH τ) :=
      (ha1.mul n73c_Sh_DrrH).congr_l (by norm_num)
    have h := ((((h1.add h2).const_mul 5).div n73c_Sh_eta4 one_pos heta one_ne_zero).div
      n73c_Sh_h1 one_pos (fun τ hτ ↦ n73c_h1_ne hτ) one_ne_zero).congr_l
      (by norm_num : (1 / 6 : ℝ) - 1 / 6 - 0 = 0)
    exact ⟨_, h.congr fun τ _ ↦ by simp [n73c_g0, n73c_al0]⟩
  have g1 : ∃ c, n73c_Sh 0 1 c (n73c_g1 A) := by
    have h1 : n73c_Sh (1 / 6) 1 _ (fun τ ↦ rrH τ * A τ 1) :=
      (n73c_Sh_rrH.mul ha1).congr_l (by norm_num)
    have h2 : n73c_Sh (1 / 6) 1 _ (fun τ ↦ rrG τ * A τ 0) :=
      (n73c_Sh_rrG.mul ha0).congr_l (by norm_num)
    have h := ((((h1.add h2).const_mul (-5)).div n73c_Sh_eta4 one_pos heta one_ne_zero).div
      n73c_Sh_h1 one_pos (fun τ hτ ↦ n73c_h1_ne hτ) one_ne_zero).congr_l
      (by norm_num : (1 / 6 : ℝ) - 1 / 6 - 0 = 0)
    exact ⟨_, h.congr fun τ _ ↦ by simp [n73c_g1, n73c_al1]⟩
  have g2 : ∃ c, n73c_Sh 0 2 c (n73c_gt0 B) := by
    have h1 : n73c_Sh (-1 / 48) 2 0 (fun s ↦ B s 1 * n73c_D rrH s) :=
      ((hb1.mul n73c_Sh_DrrH.two).lower two_pos).congr_l (by norm_num)
    have h2 : n73c_Sh (-1 / 48) 2 _ (fun s ↦ B s 0 * n73c_D rrG s) :=
      (hb0.mul n73c_Sh_DrrG.two).congr_l (by norm_num)
    have h := ((((h1.sub h2).const_mul 5).div n73c_Sh_eta4_two two_pos heta one_ne_zero).div
      n73c_Sh_h1t two_pos (fun τ hτ ↦ n73c_h1t_ne hτ) one_ne_zero).congr_l
      (by norm_num : (-1 / 48 : ℝ) - 1 / 6 - (-3 / 16) = 0)
    exact ⟨_, h.congr fun τ _ ↦ by simp [n73c_gt0, n73c_be0]⟩
  have g3 : ∃ c, n73c_Sh 0 2 c (n73c_gt1 B) := by
    have h1 : n73c_Sh (-1 / 48) 2 _ (fun s ↦ rrG s * B s 0) :=
      (n73c_Sh_rrG.two.mul hb0).congr_l (by norm_num)
    have h2 : n73c_Sh (-1 / 48) 2 0 (fun s ↦ rrH s * B s 1) :=
      ((n73c_Sh_rrH.two.mul hb1).lower two_pos).congr_l (by norm_num)
    have h := ((((h1.sub h2).const_mul 5).div n73c_Sh_eta4_two two_pos heta one_ne_zero).div
      n73c_Sh_h1t two_pos (fun τ hτ ↦ n73c_h1t_ne hτ) one_ne_zero).congr_l
      (by norm_num : (-1 / 48 : ℝ) - 1 / 6 - (-3 / 16) = 0)
    exact ⟨_, h.congr fun τ _ ↦ by simp [n73c_gt1, n73c_be1]⟩
  exact ⟨g0, g1, g2, g3⟩

/-- `α₁/h₁ = −4·(β₁/h̃₁)(σ)` and `α₀/h₁ = −4σ²·(β₀/h̃₁)(σ)`. -/
lemma n73c_g_rel {A B : ℂ → Fin 2 → ℂ} (hl : n73c_HF A B) {τ : ℂ} (hτ : 0 < τ.im) :
    n73c_g0 A τ = (-1 / τ) ^ 2 * (-4 * n73c_gt0 B (-1 / τ)) ∧
    n73c_g1 A τ = -4 * n73c_gt1 B (-1 / τ) := by
  obtain ⟨r0, r1⟩ := n73c_al_rel hl hτ
  have hc := n73c_cF_h1t hτ
  have hτ0 := n73c_ne_zero hτ
  have hh := n73c_h1_ne hτ
  have hht := n73c_h1t_ne (im_neg_inv_pos hτ)
  have hc2 : n73c_cF τ * n73c_h1t (-1 / τ) * τ ^ 2 = -4 * n73c_h1 τ := by
    rw [hc]; field_simp
  have hc' : n73c_cF τ = -4 * n73c_h1 τ / (τ ^ 2 * n73c_h1t (-1 / τ)) := by
    rw [eq_div_iff (mul_ne_zero (pow_ne_zero 2 hτ0) hht)]; linear_combination hc2
  simp only [n73c_g0, n73c_g1, n73c_gt0, n73c_gt1, r0, r1, hc']
  constructor <;> field_simp

/-- From `f(τ) = σ^k φ(σ)` (`σ = −1/τ`) with `φ(σ + 2) = φ(σ)`:
`f(τ/(1 − 2τ)) = (1 − 2τ)^k f(τ)`. -/
lemma n73c_U_of_rep {f φ : ℂ → ℂ} {k : ℕ}
    (hf : ∀ τ : ℂ, 0 < τ.im → f τ = (-1 / τ) ^ k * φ (-1 / τ))
    (hφ : ∀ s : ℂ, 0 < s.im → φ (s + 2) = φ s) :
    ∀ τ : ℂ, 0 < τ.im → f (τ / (1 - 2 * τ)) = (1 - 2 * τ) ^ k * f τ := by
  intro τ hτ
  have hτ0 := n73c_ne_zero hτ
  have h12 : 1 - 2 * τ ≠ 0 := fun h ↦ by
    have := congrArg Complex.im h; simp at this; linarith
  have hU := im_div_one_sub_two_mul_pos hτ
  have e : -1 / (τ / (1 - 2 * τ)) = -1 / τ + 2 := by field_simp; ring
  rw [hf _ hU, hf _ hτ, e, hφ _ (im_neg_inv_pos hτ),
    show -1 / τ + 2 = (1 - 2 * τ) * (-1 / τ) by field_simp; ring, mul_pow]
  ring

lemma n73c_period_two {c : ℂ} {y : ℂ → ℂ} (h : n73c_Sh 0 2 c y) :
    ∀ s : ℂ, 0 < s.im → y (s + 2) = y s := by
  intro s hs
  have := h.add_period two_pos hs
  simpa using this

lemma n73c_period_one {c : ℂ} {y : ℂ → ℂ} (h : n73c_Sh 0 1 c y) :
    ∀ s : ℂ, 0 < s.im → y (s + 1) = y s := by
  intro s hs
  have := h.add_period one_pos hs
  simpa using this

lemma n73c_dec_of_Sh {c : ℂ} {y : ℂ → ℂ} (h : n73c_Sh 0 1 c y) :
    ∃ C Y₀ : ℝ, ∀ τ : ℂ, Y₀ ≤ τ.im → ‖y τ - c‖ ≤ C * Real.exp (-(2 * π * 1 * τ.im)) := by
  obtain ⟨M, -, hM⟩ := h.sub_bound one_pos
  refine ⟨M, 1, fun τ hτ ↦ ?_⟩
  have := hM τ hτ
  simp only [Complex.ofReal_zero, mul_zero, zero_mul, Complex.exp_zero, mul_one] at this
  convert this using 3; push_cast; ring

lemma n73c_bdd_of_Sh {c : ℂ} {y : ℂ → ℂ} (h : n73c_Sh 0 2 c y) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ τ : ℂ, 1 ≤ τ.im → ‖y τ‖ ≤ M := by
  obtain ⟨M, hM0, hM⟩ := h.bound two_pos
  exact ⟨M, hM0, fun τ hτ ↦ by simpa using hM τ hτ⟩

lemma n73c_calE_rep {τ : ℂ} (hτ : 0 < τ.im) :
    n73c_calE τ = (-1 / τ) ^ 2 * (-(1 / 2) * n73c_calEt (-1 / τ)) := by
  rw [n73c_calE_law hτ]; ring

/-- The two vanishing steps: `α₁/h₁ = c₁` and `α₀/h₁ = c₀ℰ`. -/
lemma n73c_g_const {A B : ℂ → Fin 2 → ℂ} (hs : n73c_ShapeAB A B) (hl : n73c_HF A B) :
    ∃ c₀ c₁ : ℂ, (∀ τ : ℂ, 0 < τ.im → n73c_g0 A τ = c₀ * n73c_calE τ) ∧
      ∀ τ : ℂ, 0 < τ.im → n73c_g1 A τ = c₁ := by
  obtain ⟨⟨c₀, h0⟩, ⟨c₁, h1⟩, ⟨d₀, ht0⟩, ⟨d₁, ht1⟩⟩ := n73c_Sh_g hs
  refine ⟨c₀, c₁, ?_, ?_⟩
  · -- weight 2
    set G : ℂ → ℂ := fun τ ↦ n73c_g0 A τ - c₀ * n73c_calE τ with hG
    have hdG : DifferentiableOn ℂ G {z : ℂ | 0 < z.im} :=
      (h0.differentiableOn one_pos).sub ((n73c_Sh_calE.differentiableOn one_pos).const_mul c₀)
    have hT : ∀ τ : ℂ, 0 < τ.im → G (τ + 1) = G τ := fun τ hτ ↦ by
      simp only [hG, n73c_period_one h0 τ hτ, n73c_period_one n73c_Sh_calE τ hτ]
    have hU : ∀ τ : ℂ, 0 < τ.im → G (τ / (1 - 2 * τ)) = (1 - 2 * τ) ^ 2 * G τ := by
      intro τ hτ
      have a := n73c_U_of_rep (k := 2) (f := n73c_g0 A) (φ := fun s ↦ -4 * n73c_gt0 B s)
        (fun τ hτ ↦ (n73c_g_rel hl hτ).1)
        (fun s hs ↦ by simp only [n73c_period_two ht0 s hs]) τ hτ
      have b := n73c_U_of_rep (k := 2) (f := n73c_calE) (φ := fun s ↦ -(1 / 2) * n73c_calEt s)
        (fun τ hτ ↦ n73c_calE_rep hτ)
        (fun s hs ↦ by simp only [n73c_period_two n73c_Sh_calEt s hs]) τ hτ
      simp only [hG, a, b]; ring
    have hdec : ∃ C Y₀ : ℝ, ∀ τ : ℂ, Y₀ ≤ τ.im →
        ‖G τ‖ ≤ C * Real.exp (-(2 * π * 1 * τ.im)) := by
      obtain ⟨C₁, Y₁, h₁⟩ := n73c_dec_of_Sh h0
      obtain ⟨C₂, Y₂, h₂⟩ := n73c_dec_of_Sh n73c_Sh_calE
      refine ⟨C₁ + ‖c₀‖ * C₂, max Y₁ Y₂, fun τ hτ ↦ ?_⟩
      have a := h₁ τ ((le_max_left _ _).trans hτ)
      have b := h₂ τ ((le_max_right _ _).trans hτ)
      have e : G τ = (n73c_g0 A τ - c₀) - c₀ * (n73c_calE τ - 1) := by simp only [hG]; ring
      rw [e]
      refine (norm_sub_le _ _).trans ?_
      rw [norm_mul]
      have := mul_le_mul_of_nonneg_left b (norm_nonneg c₀)
      nlinarith
    have hS : ∃ C Y₀ : ℝ, ∀ τ : ℂ, Y₀ ≤ τ.im → ‖g2vS 2 G τ‖ ≤ C := by
      obtain ⟨M₁, -, hM₁⟩ := n73c_bdd_of_Sh ht0
      obtain ⟨M₂, -, hM₂⟩ := n73c_bdd_of_Sh n73c_Sh_calEt
      refine ⟨4 * M₁ + ‖c₀‖ / 2 * M₂, 1, fun τ hτ ↦ ?_⟩
      have hτ0 : 0 < τ.im := by linarith
      have hτn := n73c_ne_zero hτ0
      have e : g2vS 2 G τ = -4 * n73c_gt0 B τ + c₀ / 2 * n73c_calEt τ := by
        simp only [g2vS, hG]
        rw [(n73c_g_rel hl (im_neg_inv_pos hτ0)).1, n73c_calE_rep (im_neg_inv_pos hτ0),
          n73c_neg_inv_neg_inv hτ0]
        field_simp; ring
      rw [e]
      refine (norm_add_le _ _).trans ?_
      rw [norm_mul, norm_mul, show ‖(-4 : ℂ)‖ = 4 by norm_num, norm_div,
        show ‖(2 : ℂ)‖ = 2 by norm_num]
      have := hM₁ τ hτ
      have := hM₂ τ hτ
      gcongr
    have hz := eq_zero_of_gamma0Two (k := 2) (by norm_num) hdG hT hU hdec hS (by norm_num)
    intro τ hτ
    have := hz τ hτ
    simp only [hG] at this
    exact sub_eq_zero.1 this
  · -- weight 0
    set G : ℂ → ℂ := fun τ ↦ n73c_g1 A τ - c₁ with hG
    have hdG : DifferentiableOn ℂ G {z : ℂ | 0 < z.im} :=
      (h1.differentiableOn one_pos).sub_const c₁
    have hT : ∀ τ : ℂ, 0 < τ.im → G (τ + 1) = G τ := fun τ hτ ↦ by
      simp only [hG, n73c_period_one h1 τ hτ]
    have hU : ∀ τ : ℂ, 0 < τ.im → G (τ / (1 - 2 * τ)) = (1 - 2 * τ) ^ 0 * G τ := by
      intro τ hτ
      have a := n73c_U_of_rep (k := 0) (f := n73c_g1 A) (φ := fun s ↦ -4 * n73c_gt1 B s)
        (fun τ hτ ↦ by rw [pow_zero, one_mul]; exact (n73c_g_rel hl hτ).2)
        (fun s hs ↦ by simp only [n73c_period_two ht1 s hs]) τ hτ
      simp only [hG, a]; ring
    have hdec : ∃ C Y₀ : ℝ, ∀ τ : ℂ, Y₀ ≤ τ.im →
        ‖G τ‖ ≤ C * Real.exp (-(2 * π * 1 * τ.im)) := n73c_dec_of_Sh h1
    have hS : ∃ C Y₀ : ℝ, ∀ τ : ℂ, Y₀ ≤ τ.im → ‖g2vS 0 G τ‖ ≤ C := by
      obtain ⟨M₁, -, hM₁⟩ := n73c_bdd_of_Sh ht1
      refine ⟨4 * M₁ + ‖c₁‖, 1, fun τ hτ ↦ ?_⟩
      have hτ0 : 0 < τ.im := by linarith
      have e : g2vS 0 G τ = -4 * n73c_gt1 B τ - c₁ := by
        simp only [g2vS, hG, pow_zero, inv_one, one_mul]
        rw [(n73c_g_rel hl (im_neg_inv_pos hτ0)).2, n73c_neg_inv_neg_inv hτ0]
      rw [e]
      refine (norm_sub_le _ _).trans ?_
      rw [norm_mul, show ‖(-4 : ℂ)‖ = 4 by norm_num]
      have := hM₁ τ hτ
      gcongr
    have hz := eq_zero_of_gamma0Two (k := 0) (by norm_num) hdG hT hU hdec hS (by norm_num)
    intro τ hτ
    have := hz τ hτ
    simp only [hG] at this
    exact sub_eq_zero.1 this

/-- **Theorem 59**, uniqueness for `(H_F)`: a pair of the shape with `(H_F)` is `c·(A_h, B_h)`. -/
theorem n73c_theorem59_F_unique {A B : ℂ → Fin 2 → ℂ} (hs : n73c_ShapeAB A B)
    (hl : n73c_HF A B) : ∃ c : ℂ, (∀ τ : ℂ, 0 < τ.im → A τ = c • n73c_Ah τ) ∧
      ∀ s : ℂ, 0 < s.im → B s = c • n73c_Bh s := by
  obtain ⟨c₀, c₁, hg0, hg1⟩ := n73c_g_const hs hl
  have hgt1 : ∀ s : ℂ, 0 < s.im → n73c_be1 B s = -(c₁ / 4) * n73c_h1t s := by
    intro s hs'
    have hτ := im_neg_inv_pos hs'
    have r := (n73c_g_rel hl hτ).2
    rw [hg1 _ hτ, n73c_neg_inv_neg_inv hs'] at r
    have := n73c_h1t_ne hs'
    simp only [n73c_gt1] at r
    field_simp at r ⊢
    linear_combination r
  have hgt0 : ∀ s : ℂ, 0 < s.im → n73c_be0 B s = c₀ / 8 * n73c_calEt s * n73c_h1t s := by
    intro s hs'
    have hτ := im_neg_inv_pos hs'
    have r := (n73c_g_rel hl hτ).1
    rw [hg0 _ hτ, n73c_calE_rep hτ, n73c_neg_inv_neg_inv hs'] at r
    have := n73c_h1t_ne hs'
    have := n73c_ne_zero hs'
    simp only [n73c_gt0] at r
    field_simp at r ⊢
    linear_combination r
  have hal0 : ∀ τ : ℂ, 0 < τ.im → n73c_al0 A τ = c₀ * n73c_calE τ * n73c_h1 τ := by
    intro τ hτ
    have r := hg0 τ hτ
    have := n73c_h1_ne hτ
    simp only [n73c_g0] at r
    field_simp at r; rw [r]; ring
  have hal1 : ∀ τ : ℂ, 0 < τ.im → n73c_al1 A τ = c₁ * n73c_h1 τ := by
    intro τ hτ
    have r := hg1 τ hτ
    have := n73c_h1_ne hτ
    simp only [n73c_g1] at r
    field_simp at r; rw [r]; ring
  -- the leading term of `B₂`
  have hrel : c₀ / 8 + c₁ / 240 = 0 := by
    obtain ⟨b1, hb1⟩ := n73c_Sh.of_shape hs.2.2.2
    have h1 : n73c_Sh (-49 / 240) 2 0 (fun s ↦ B s 1) :=
      (hb1.lower two_pos).congr_l (by norm_num)
    have h2 := (n73c_Sh_h1t.mul ((((n73c_Sh_calEt.mul n73c_Sh_rrG.two).congr_l
      (by norm_num : (0 : ℝ) + -1 / 60 = -1 / 60)).const_mul (c₀ / 8)).sub
      (n73c_Sh_DrrG.two.const_mul (c₁ / 4))))
    have h3 : n73c_Sh (-49 / 240) 2 (1 * (c₀ / 8 * (1 * 1) - c₁ / 4 * (-1 / 60)))
        (fun s ↦ B s 1) := by
      refine (h2.congr_l (by norm_num)).congr fun s hs' ↦ ?_
      rw [(n73c_B_decomp B hs').2, hgt0 s hs', hgt1 s hs']
      ring
    have := n73c_Sh.unique h3 h1 two_pos
    linear_combination this
  refine ⟨3 * c₀ / 2, fun τ hτ ↦ ?_, fun s hs' ↦ ?_⟩
  · obtain ⟨d0, d1⟩ := n73c_A_decomp A hτ
    have hc₁ : c₁ = -30 * c₀ := by linear_combination 240 * hrel
    ext i; fin_cases i
    · simp only [Fin.zero_eta, Pi.smul_apply, smul_eq_mul, n73c_Ah, Matrix.cons_val_zero]
      rw [d0, hal0 τ hτ, hal1 τ hτ, hc₁]; ring
    · simp only [Fin.mk_one, Pi.smul_apply, smul_eq_mul, n73c_Ah, Matrix.cons_val_one,
        Matrix.cons_val_zero]
      rw [d1, hal0 τ hτ, hal1 τ hτ, hc₁]; ring
  · obtain ⟨d0, d1⟩ := n73c_B_decomp B hs'
    have hc₁ : c₁ = -30 * c₀ := by linear_combination 240 * hrel
    ext i; fin_cases i
    · simp only [Fin.zero_eta, Pi.smul_apply, smul_eq_mul, n73c_Bh, Matrix.cons_val_zero]
      rw [d0, hgt0 s hs', hgt1 s hs', hc₁]; ring
    · simp only [Fin.mk_one, Pi.smul_apply, smul_eq_mul, n73c_Bh, Matrix.cons_val_one,
        Matrix.cons_val_zero]
      rw [d1, hgt0 s hs', hgt1 s hs', hc₁]; ring

end MockTheta.N73
