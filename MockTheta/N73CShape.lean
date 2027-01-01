module

public import MockTheta.N60EShape
import Mathlib.Tactic

/-!
# Shapes `q^λ·(c + O(q^{1/m}))` with the leading coefficient

`n73c_Sh l m c y`: `y(τ) = e^{2πiλτ}·F(e^{2πiτ/m})` on `Im τ > 0` with `F` holomorphic on the
unit disc and `F(0) = c`. Closed under products, sums, constant multiples, `D = (2πi)⁻¹·d/dτ`
(leading coefficient `λc`), inverses (if `y ≠ 0` and `c ≠ 0`), raising the exponent when
`c = 0`, and the substitutions `τ ↦ τ/2`, `m ↦ 2m`. `n73c_Sh.tendsto`: `e^{−2πiλτ}y(τ) → c` as
`Im τ → ∞`; `n73c_Sh.sub_bound`: `|y(τ) − c·e^{2πiλτ}| ≤ M·e^{−2π(λ + 1/m) Im τ}`.
-/

@[expose] public section

open Complex Set Filter Metric Asymptotics MockTheta.N60
open scoped Real Topology

noncomputable section

namespace MockTheta.N73

/-- `y = q^λ·(c + O(q^{1/m}))`: `y(τ) = e^{2πiλτ}F(e^{2πiτ/m})`, `F` holomorphic on the unit disc,
`F(0) = c`. -/
def n73c_Sh (l : ℝ) (m : ℕ) (c : ℂ) (y : ℂ → ℂ) : Prop :=
  ∃ F : ℂ → ℂ, DifferentiableOn ℂ F (ball 0 1) ∧ F 0 = c ∧
    ∀ τ : ℂ, 0 < τ.im → y τ = cexp (2 * π * I * l * τ) * F (cexp (2 * π * I * τ / m))

namespace n73c_Sh

variable {l l₁ l₂ : ℝ} {m : ℕ} {c c₁ c₂ : ℂ} {y y₁ y₂ : ℂ → ℂ}

lemma shape (h : n73c_Sh l m c y) : n60e_Shape l m y := by
  obtain ⟨F, hF, -, e⟩ := h; exact ⟨F, hF, e⟩

lemma congr (h : n73c_Sh l m c y₁) (e : ∀ τ : ℂ, 0 < τ.im → y₁ τ = y₂ τ) :
    n73c_Sh l m c y₂ := by
  obtain ⟨F, hF, h0, h⟩ := h
  exact ⟨F, hF, h0, fun τ hτ ↦ (e τ hτ).symm.trans (h τ hτ)⟩

lemma congr_l (hl : l₁ = l₂) (h : n73c_Sh l₁ m c y) : n73c_Sh l₂ m c y := hl ▸ h

lemma congr_c (hc : c₁ = c₂) (h : n73c_Sh l m c₁ y) : n73c_Sh l m c₂ y := hc ▸ h

lemma mul (h₁ : n73c_Sh l₁ m c₁ y₁) (h₂ : n73c_Sh l₂ m c₂ y₂) :
    n73c_Sh (l₁ + l₂) m (c₁ * c₂) (fun τ ↦ y₁ τ * y₂ τ) := by
  obtain ⟨F₁, hF₁, h₁0, e₁⟩ := h₁
  obtain ⟨F₂, hF₂, h₂0, e₂⟩ := h₂
  refine ⟨fun x ↦ F₁ x * F₂ x, hF₁.mul hF₂, by simp [h₁0, h₂0], fun τ hτ ↦ ?_⟩
  dsimp only
  rw [e₁ τ hτ, e₂ τ hτ]
  have : cexp (2 * π * I * ((l₁ + l₂ : ℝ) : ℂ) * τ) =
      cexp (2 * π * I * l₁ * τ) * cexp (2 * π * I * l₂ * τ) := by
    rw [← Complex.exp_add]; push_cast; ring_nf
  rw [this]; ring

lemma add (h₁ : n73c_Sh l m c₁ y₁) (h₂ : n73c_Sh l m c₂ y₂) :
    n73c_Sh l m (c₁ + c₂) (fun τ ↦ y₁ τ + y₂ τ) := by
  obtain ⟨F₁, hF₁, h₁0, e₁⟩ := h₁
  obtain ⟨F₂, hF₂, h₂0, e₂⟩ := h₂
  exact ⟨fun x ↦ F₁ x + F₂ x, hF₁.add hF₂, by simp [h₁0, h₂0], fun τ hτ ↦ by
    dsimp only; rw [e₁ τ hτ, e₂ τ hτ]; ring⟩

lemma sub (h₁ : n73c_Sh l m c₁ y₁) (h₂ : n73c_Sh l m c₂ y₂) :
    n73c_Sh l m (c₁ - c₂) (fun τ ↦ y₁ τ - y₂ τ) := by
  obtain ⟨F₁, hF₁, h₁0, e₁⟩ := h₁
  obtain ⟨F₂, hF₂, h₂0, e₂⟩ := h₂
  exact ⟨fun x ↦ F₁ x - F₂ x, hF₁.sub hF₂, by simp [h₁0, h₂0], fun τ hτ ↦ by
    dsimp only; rw [e₁ τ hτ, e₂ τ hτ]; ring⟩

lemma const_mul (h : n73c_Sh l m c y) (k : ℂ) : n73c_Sh l m (k * c) (fun τ ↦ k * y τ) := by
  obtain ⟨F, hF, h0, e⟩ := h
  exact ⟨fun x ↦ k * F x, hF.const_mul k, by simp [h0], fun τ hτ ↦ by dsimp only; rw [e τ hτ]; ring⟩

lemma const (m : ℕ) (k : ℂ) : n73c_Sh 0 m k (fun _ ↦ k) :=
  ⟨fun _ ↦ k, differentiableOn_const k, rfl, fun τ _ ↦ by simp⟩

lemma exp (l : ℝ) (m : ℕ) : n73c_Sh l m 1 (fun τ ↦ cexp (2 * π * I * l * τ)) :=
  ⟨fun _ ↦ 1, differentiableOn_const 1, rfl, fun τ _ ↦ by simp⟩

/-- Raise the exponent by `k/m` when the leading coefficient is `0`. -/
lemma raise (h : n73c_Sh l m 0 y) (hm : 0 < m) : ∃ c', n73c_Sh (l + 1 / m) m c' y := by
  obtain ⟨F, hF, h0, e⟩ := h
  have hd : DifferentiableOn ℂ (dslope F 0) (ball 0 1) :=
    (differentiableOn_dslope (isOpen_ball.mem_nhds (mem_ball_self one_pos))).2 hF
  refine ⟨dslope F 0 0, dslope F 0, hd, rfl, fun τ hτ ↦ ?_⟩
  have hs := sub_smul_dslope F 0 (cexp (2 * π * I * τ / m))
  rw [h0, sub_zero, sub_zero, smul_eq_mul] at hs
  rw [e τ hτ, ← hs]
  have hm' : (m : ℂ) ≠ 0 := by exact_mod_cast hm.ne'
  have : cexp (2 * π * I * ((l + 1 / m : ℝ) : ℂ) * τ) =
      cexp (2 * π * I * l * τ) * cexp (2 * π * I * τ / m) := by
    rw [← Complex.exp_add]; congr 1; push_cast; field_simp
  rw [this]; ring

/-- Lower the exponent by `1/m` (leading coefficient `0`). -/
lemma lower (h : n73c_Sh l m c y) (hm : 0 < m) : n73c_Sh (l - 1 / m) m 0 y := by
  obtain ⟨F, hF, -, e⟩ := h
  refine ⟨fun x ↦ x * F x, differentiableOn_id.mul hF, by simp, fun τ hτ ↦ ?_⟩
  rw [e τ hτ]
  have hm' : (m : ℂ) ≠ 0 := by exact_mod_cast hm.ne'
  have : cexp (2 * π * I * l * τ) =
      cexp (2 * π * I * ((l - 1 / m : ℝ) : ℂ) * τ) * cexp (2 * π * I * τ / m) := by
    rw [← Complex.exp_add]; congr 1; push_cast; field_simp; ring
  rw [this]; ring

/-- `D y = (2πi)⁻¹ y′` has leading coefficient `λc`. -/
lemma deriv (h : n73c_Sh l m c y) (hm : 0 < m) :
    n73c_Sh l m (l * c) (fun τ ↦ _root_.deriv y τ / (2 * π * I)) := by
  obtain ⟨F, hF, h0, e⟩ := h
  have hm' : (m : ℂ) ≠ 0 := by exact_mod_cast hm.ne'
  have hπ : (2 * π * I : ℂ) ≠ 0 := by simp [Real.pi_ne_zero, I_ne_zero]
  refine ⟨fun x ↦ l * F x + x / m * _root_.deriv F x, ?_, by simp [h0], fun τ hτ ↦ ?_⟩
  · exact (hF.const_mul _).add ((differentiableOn_id.div_const _).mul (hF.deriv isOpen_ball))
  have hq := n60e_q_mem_ball hm hτ
  have hFd : DifferentiableAt ℂ F (cexp (2 * π * I * τ / m)) :=
    hF.differentiableAt (isOpen_ball.mem_nhds hq)
  have hev : y =ᶠ[𝓝 τ] fun z ↦ cexp (2 * π * I * l * z) * F (cexp (2 * π * I * z / m)) := by
    filter_upwards [(isOpen_lt continuous_const Complex.continuous_im).mem_nhds hτ] with z hz
    exact e z hz
  dsimp only
  rw [hev.deriv_eq]
  have h1 : HasDerivAt (fun z ↦ cexp (2 * π * I * l * z))
      (cexp (2 * π * I * l * τ) * (2 * π * I * l)) τ := by
    have := ((hasDerivAt_id τ).const_mul (2 * π * I * l)).cexp
    simpa using this
  have h2 : HasDerivAt (fun z ↦ cexp (2 * π * I * z / m))
      (cexp (2 * π * I * τ / m) * (2 * π * I / m)) τ := by
    have := (((hasDerivAt_id τ).const_mul (2 * π * I)).div_const (m : ℂ)).cexp
    convert this using 2 <;> simp
  have h3 : HasDerivAt (fun z ↦ cexp (2 * π * I * l * z) * F (cexp (2 * π * I * z / m)))
      (cexp (2 * π * I * l * τ) * (2 * π * I * l) * F (cexp (2 * π * I * τ / m)) +
        cexp (2 * π * I * l * τ) * (_root_.deriv F (cexp (2 * π * I * τ / m)) *
          (cexp (2 * π * I * τ / m) * (2 * π * I / m)))) τ :=
    h1.mul (hFd.hasDerivAt.comp τ h2)
  rw [h3.deriv]
  field_simp

lemma deriv_D (h : n73c_Sh l m c y) (hm : 0 < m) :
    n73c_Sh l m (l * c) (fun τ ↦ _root_.deriv y τ / (2 * π * I)) := h.deriv hm

lemma exists_tau {m : ℕ} (hm : 0 < m) {x : ℂ} (hx : x ∈ ball (0 : ℂ) 1) (hx0 : x ≠ 0) :
    ∃ τ : ℂ, 0 < τ.im ∧ cexp (2 * π * I * τ / m) = x := by
  have hm' : (m : ℂ) ≠ 0 := by exact_mod_cast hm.ne'
  refine ⟨m * Complex.log x / (2 * π * I), ?_, ?_⟩
  · have hlog : (Complex.log x).re < 0 := by
      rw [Complex.log_re]
      exact Real.log_neg (norm_pos_iff.2 hx0) (mem_ball_zero_iff.1 hx)
    have e : m * Complex.log x / (2 * π * I) =
        ((m / (2 * π) : ℝ) : ℂ) * (-I * Complex.log x) := by
      push_cast; field_simp; rw [I_sq]; ring
    rw [e, im_ofReal_mul]
    have : (-I * Complex.log x).im = -(Complex.log x).re := by simp
    rw [this]
    have : (0 : ℝ) < m := by exact_mod_cast hm
    have : 0 < m / (2 * π) := by positivity
    nlinarith
  · rw [show 2 * π * I * (m * Complex.log x / (2 * π * I)) / m = Complex.log x by
      field_simp [Real.pi_ne_zero, I_ne_zero]]
    exact Complex.exp_log hx0

/-- Inverse of a nonvanishing function with nonzero leading coefficient. -/
lemma inv (h : n73c_Sh l m c y) (hm : 0 < m) (hy : ∀ τ : ℂ, 0 < τ.im → y τ ≠ 0) (hc : c ≠ 0) :
    n73c_Sh (-l) m c⁻¹ (fun τ ↦ (y τ)⁻¹) := by
  obtain ⟨F, hF, h0, e⟩ := h
  have hF0 : ∀ x ∈ ball (0 : ℂ) 1, F x ≠ 0 := by
    intro x hx
    by_cases hx0 : x = 0
    · rw [hx0, h0]; exact hc
    obtain ⟨τ, hτ, rfl⟩ := exists_tau hm hx hx0
    intro hF
    exact hy τ hτ (by rw [e τ hτ, hF, mul_zero])
  refine ⟨fun x ↦ (F x)⁻¹, hF.inv hF0, by simp [h0], fun τ hτ ↦ ?_⟩
  dsimp only
  rw [e τ hτ, mul_inv, ← Complex.exp_neg]
  congr 2; push_cast; ring

lemma div (h₁ : n73c_Sh l₁ m c₁ y₁) (h₂ : n73c_Sh l₂ m c₂ y₂) (hm : 0 < m)
    (hy : ∀ τ : ℂ, 0 < τ.im → y₂ τ ≠ 0) (hc : c₂ ≠ 0) :
    n73c_Sh (l₁ - l₂) m (c₁ / c₂) (fun τ ↦ y₁ τ / y₂ τ) := by
  have := h₁.mul (h₂.inv hm hy hc)
  simpa [div_eq_mul_inv, sub_eq_add_neg] using this

lemma pow (h : n73c_Sh l m c y) (n : ℕ) : n73c_Sh (n * l) m (c ^ n) (fun τ ↦ y τ ^ n) := by
  induction n with
  | zero => simpa using const m 1
  | succ n ih =>
    have := ih.mul h
    refine (this.congr_l (by push_cast; ring)).congr fun τ _ ↦ by ring

/-- `y(τ/2)`: from `m = 1` to `m = 2`, exponent halved. -/
lemma half (h : n73c_Sh l 1 c y) : n73c_Sh (l / 2) 2 c (fun τ ↦ y (τ / 2)) := by
  obtain ⟨F, hF, h0, e⟩ := h
  refine ⟨F, hF, h0, fun τ hτ ↦ ?_⟩
  have hτ2 : 0 < (τ / 2).im := by simpa using half_pos hτ
  dsimp only
  rw [e _ hτ2]
  have a : 2 * π * I * (l : ℂ) * (τ / 2) = 2 * π * I * ((l / 2 : ℝ) : ℂ) * τ := by
    push_cast; ring
  have b : 2 * π * I * (τ / 2) / ((1 : ℕ) : ℂ) = 2 * π * I * τ / ((2 : ℕ) : ℂ) := by
    push_cast; ring
  rw [a, b]

/-- From `m = 1` to `m = 2` without changing the variable. -/
lemma two (h : n73c_Sh l 1 c y) : n73c_Sh l 2 c y := by
  obtain ⟨F, hF, h0, e⟩ := h
  refine ⟨fun x ↦ F (x ^ 2), ?_, by simp [h0], fun τ hτ ↦ ?_⟩
  · refine hF.comp (differentiableOn_pow 2) fun x hx ↦ ?_
    rw [mem_ball_zero_iff] at hx ⊢
    rw [norm_pow]; nlinarith [norm_nonneg x]
  dsimp only
  rw [e τ hτ, ← Complex.exp_nat_mul]
  congr 3; push_cast; ring

/-- `y(2τ)`: exponent doubled. -/
lemma dbl (h : n73c_Sh l 1 c y) : n73c_Sh (2 * l) 1 c (fun τ ↦ y (2 * τ)) := by
  obtain ⟨F, hF, h0, e⟩ := h
  refine ⟨fun x ↦ F (x ^ 2), ?_, by simp [h0], fun τ hτ ↦ ?_⟩
  · refine hF.comp (differentiableOn_pow 2) fun x hx ↦ ?_
    rw [mem_ball_zero_iff] at hx ⊢
    rw [norm_pow]; nlinarith [norm_nonneg x]
  have hτ2 : 0 < (2 * τ).im := by simpa using hτ
  dsimp only
  rw [e _ hτ2, ← Complex.exp_nat_mul]
  have a : 2 * π * I * (l : ℂ) * (2 * τ) = 2 * π * I * ((2 * l : ℝ) : ℂ) * τ := by
    push_cast; ring
  have b : 2 * π * I * (2 * τ) / ((1 : ℕ) : ℂ) =
      ((2 : ℕ) : ℂ) * (2 * π * I * τ / ((1 : ℕ) : ℂ)) := by
    push_cast; ring
  rw [a, b]

lemma bound (h : n73c_Sh l m c y) (hm : 0 < m) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ τ : ℂ, 1 ≤ τ.im → ‖y τ‖ ≤ M * Real.exp (-(2 * π * l * τ.im)) :=
  h.shape.bound hm

/-- `|y(τ) − c·e^{2πiλτ}| ≤ M·e^{−2π(λ + 1/m) Im τ}` for `Im τ ≥ 1`. -/
lemma sub_bound (h : n73c_Sh l m c y) (hm : 0 < m) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ τ : ℂ, 1 ≤ τ.im →
      ‖y τ - c * cexp (2 * π * I * l * τ)‖ ≤ M * Real.exp (-(2 * π * (l + 1 / m) * τ.im)) := by
  have h' : n73c_Sh l m 0 (fun τ ↦ y τ - c * cexp (2 * π * I * l * τ)) := by
    have := h.sub ((exp l m).const_mul c)
    simpa using this
  obtain ⟨c', hc'⟩ := h'.raise hm
  exact hc'.bound hm

lemma differentiableOn (h : n73c_Sh l m c y) (hm : 0 < m) :
    DifferentiableOn ℂ y {z : ℂ | 0 < z.im} := h.shape.differentiableOn hm

/-- `e^{−2πiλτ}y(τ) → c` as `Im τ → ∞`. -/
lemma tendsto (h : n73c_Sh l m c y) (hm : 0 < m) :
    Tendsto (fun τ ↦ cexp (-(2 * π * I * l * τ)) * y τ) (comap Complex.im atTop) (𝓝 c) := by
  obtain ⟨F, hF, h0, e⟩ := h
  have hq : Tendsto (fun τ : ℂ ↦ cexp (2 * π * I * τ / m)) (comap Complex.im atTop) (𝓝 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    have hm' : (0 : ℝ) < m := by exact_mod_cast hm
    have : Tendsto (fun τ : ℂ ↦ Real.exp (-(2 * π * τ.im / m))) (comap Complex.im atTop)
        (𝓝 0) := by
      refine Real.tendsto_exp_neg_atTop_nhds_zero.comp ?_
      refine Tendsto.atTop_div_const hm' ?_
      exact (tendsto_comap.const_mul_atTop (by positivity : (0 : ℝ) < 2 * π))
    refine this.congr fun τ ↦ ?_
    rw [n60e_norm_q hm]
  have hc : ContinuousAt F 0 :=
    (hF.differentiableAt (isOpen_ball.mem_nhds (mem_ball_self one_pos))).continuousAt
  rw [← h0]
  refine (hc.tendsto.comp hq).congr' ?_
  filter_upwards [preimage_mem_comap (Ioi_mem_atTop (0 : ℝ))] with τ hτ
  simp only [Function.comp, e τ hτ, ← mul_assoc, ← Complex.exp_add, neg_add_cancel,
    Complex.exp_zero, one_mul]

lemma of_shape (h : n60e_Shape l m y) : ∃ c, n73c_Sh l m c y := by
  obtain ⟨F, hF, e⟩ := h; exact ⟨F 0, F, hF, rfl, e⟩

instance : (comap Complex.im atTop).NeBot :=
  Filter.NeBot.comap_of_surj atTop_neBot (fun y ↦ ⟨y * I, by simp⟩)

/-- The leading coefficient is unique. -/
lemma unique (h₁ : n73c_Sh l m c₁ y) (h₂ : n73c_Sh l m c₂ y) (hm : 0 < m) : c₁ = c₂ :=
  tendsto_nhds_unique (h₁.tendsto hm) (h₂.tendsto hm)

/-- `y(τ + m) = e^{2πiλm} y(τ)`. -/
lemma add_period (h : n73c_Sh l m c y) (hm : 0 < m) {τ : ℂ} (hτ : 0 < τ.im) :
    y (τ + m) = cexp (2 * π * I * l * m) * y τ := h.shape.add_period hm hτ

end n73c_Sh

end MockTheta.N73
