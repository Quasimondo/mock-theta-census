module

public import MockTheta.N77PV274H
import Mathlib.Tactic

/-!
# v274 Lemma P371 (i): the canonical decomposition

* `n77_pp_dbar_add`, `n77_pp_dbar_sub`, `n77_pp_dbar_const_mul`, `n77_pp_dbar_sum`,
  `n77_pp_dbar_mul_holo`: linearity of `∂/∂τ̄`;
* `n77_pp_Pop_spanE`, `n77_pp_Iop_Ker`, `n77_pp_antider_spanP`: the operators on spans
  (on `D`, where the integrals converge);
* `n77_pp_shadow_step`: for `g = a + g⁰` and a kernel `K = K_P + K_E`, the kernel
  `\bar a (−2i P[K_P] + P_ℓ[K_E]) + I_{g⁰,ℓ}[K]` has `∂/∂τ̄ = y^{−ℓ} \bar g K`;
* `n77_pp_lemmaP371i` (tagged).
-/

@[expose] public section

open Complex Filter Topology Set MeasureTheory Metric
open scoped Real ComplexConjugate Interval

noncomputable section

namespace MockTheta.N77

/-! ### Linearity of `∂/∂τ̄` -/

lemma n77_pp_dbar_add {f g : ℂ → ℂ} {τ : ℂ} (hf : DifferentiableAt ℝ f τ)
    (hg : DifferentiableAt ℝ g τ) :
    n77_pp_dbar (fun z ↦ f z + g z) τ = n77_pp_dbar f τ + n77_pp_dbar g τ := by
  have h : HasFDerivAt (fun z ↦ f z + g z) _ τ := hf.hasFDerivAt.add hg.hasFDerivAt
  rw [n77_pp_dbar_of_hasFDerivAt h, n77_pp_dbar, n77_pp_dbar]
  simp only [add_apply]
  ring

lemma n77_pp_dbar_sub {f g : ℂ → ℂ} {τ : ℂ} (hf : DifferentiableAt ℝ f τ)
    (hg : DifferentiableAt ℝ g τ) :
    n77_pp_dbar (fun z ↦ f z - g z) τ = n77_pp_dbar f τ - n77_pp_dbar g τ := by
  have h : HasFDerivAt (fun z ↦ f z - g z) _ τ := hf.hasFDerivAt.sub hg.hasFDerivAt
  rw [n77_pp_dbar_of_hasFDerivAt h, n77_pp_dbar, n77_pp_dbar]
  simp only [sub_apply]
  ring

lemma n77_pp_dbar_const_mul {f : ℂ → ℂ} {τ : ℂ} (hf : DifferentiableAt ℝ f τ) (b : ℂ) :
    n77_pp_dbar (fun z ↦ b * f z) τ = b * n77_pp_dbar f τ := by
  simp only [n77_pp_dbar]
  rw [fderiv_const_mul hf]
  simp only [smul_apply, smul_eq_mul]
  ring

lemma n77_pp_dbar_sum {ι : Type*} (s : Finset ι) {F : ι → ℂ → ℂ} {τ : ℂ}
    (h : ∀ i ∈ s, DifferentiableAt ℝ (F i) τ) :
    n77_pp_dbar (fun z ↦ ∑ i ∈ s, F i z) τ = ∑ i ∈ s, n77_pp_dbar (F i) τ := by
  have e : (∑ i ∈ s, F i) = fun z ↦ ∑ i ∈ s, F i z := funext fun z ↦ Finset.sum_apply z s F
  have h' : HasFDerivAt (fun z ↦ ∑ i ∈ s, F i z) _ τ :=
    e ▸ HasFDerivAt.sum fun i hi ↦ (h i hi).hasFDerivAt
  rw [n77_pp_dbar_of_hasFDerivAt h']
  simp only [n77_pp_dbar, sum_apply, ← Finset.sum_div, Finset.mul_sum,
    ← Finset.sum_add_distrib]

lemma n77_pp_dbar_mul_holo {h k : ℂ → ℂ} {τ : ℂ} (hh : DifferentiableAt ℂ h τ)
    (hk : DifferentiableAt ℝ k τ) :
    n77_pp_dbar (fun z ↦ h z * k z) τ = h τ * n77_pp_dbar k τ := by
  rw [n77_pp_dbar_mul_hol hh hk.hasFDerivAt, n77_pp_dbar]

lemma n77_pp_dbar_congr {f g : ℂ → ℂ} {τ : ℂ} (h : f =ᶠ[𝓝 τ] g) :
    n77_pp_dbar f τ = n77_pp_dbar g τ := by
  simp only [n77_pp_dbar, h.fderiv_eq]

/-! ### Spans -/

lemma n77_pp_spanE_le : n77_pp_SpanE ≤ n77_pp_Ker :=
  Submodule.span_mono subset_union_left

lemma n77_pp_spanP_le : n77_pp_SpanP ≤ n77_pp_Ker :=
  Submodule.span_mono subset_union_right

lemma n77_pp_Ker_split {K : ℂ → ℝ → ℂ} (hK : K ∈ n77_pp_Ker) :
    ∃ Kp ∈ n77_pp_SpanP, ∃ Ke ∈ n77_pp_SpanE, K = Kp + Ke := by
  have : n77_pp_Ker = n77_pp_SpanE ⊔ n77_pp_SpanP := Submodule.span_union _ _
  rw [this, Submodule.mem_sup] at hK
  obtain ⟨Ke, hKe, Kp, hKp, rfl⟩ := hK
  exact ⟨Kp, hKp, Ke, hKe, add_comm _ _⟩

/-- `P_ℓ` on the span of the type (E) kernels, on `D`. -/
lemma n77_pp_Pop_spanE (ℓ : ℝ) {Ke : ℂ → ℝ → ℂ} (hKe : Ke ∈ n77_pp_SpanE) :
    ∃ E ∈ n77_pp_SpanE, ∀ τ : ℂ, ∀ t : ℝ, 0 < τ.im → τ.im < 2 * t →
      n77_pp_Pop ℓ Ke τ t = E τ t := by
  induction hKe using Submodule.span_induction with
  | mem K hK => exact ⟨_, Submodule.subset_span (n77_pp_KE.PE hK), fun _ _ _ _ ↦ rfl⟩
  | zero => exact ⟨0, Submodule.zero_mem _, fun τ t _ _ ↦ by simp [n77_pp_Pop]⟩
  | add K₁ K₂ h₁ h₂ i₁ i₂ =>
    obtain ⟨E₁, hE₁, e₁⟩ := i₁
    obtain ⟨E₂, hE₂, e₂⟩ := i₂
    refine ⟨E₁ + E₂, Submodule.add_mem _ hE₁ hE₂, fun τ t hτ ht ↦ ?_⟩
    obtain ⟨c₁, hc₁, g₁⟩ := n77_pp_spanE_good h₁
    obtain ⟨c₂, hc₂, g₂⟩ := n77_pp_spanE_good h₂
    have i₁ := n77_pp_good_int (by linarith : 0 < 0 + c₁)
      (n77_pp_good_mul (n77_pp_good_mono_fun (-ℓ) 0) g₁) hτ ht
    have i₂ := n77_pp_good_int (by linarith : 0 < 0 + c₂)
      (n77_pp_good_mul (n77_pp_good_mono_fun (-ℓ) 0) g₂) hτ ht
    simp only [n77_pp_mono, pow_zero, mul_one] at i₁ i₂
    rw [Pi.add_apply, Pi.add_apply, ← e₁ τ t hτ ht, ← e₂ τ t hτ ht]
    simp only [n77_pp_Pop, Pi.add_apply, mul_add]
    rw [integral_add i₁ i₂]
    ring
  | smul a K _ i =>
    obtain ⟨E, hE, e⟩ := i
    refine ⟨a • E, Submodule.smul_mem _ _ hE, fun τ t hτ ht ↦ ?_⟩
    rw [Pi.smul_apply, Pi.smul_apply, smul_eq_mul, ← e τ t hτ ht]
    simp only [n77_pp_Pop, Pi.smul_apply, smul_eq_mul]
    have : (fun u : ℝ ↦ ((u ^ (-ℓ) : ℝ) : ℂ) * (a * K τ u)) =
        fun u ↦ a * (((u ^ (-ℓ) : ℝ) : ℂ) * K τ u) := funext fun u ↦ by ring
    rw [this, integral_const_mul]; ring

/-- `I_{g⁰,ℓ}` on the kernels, on `D`. -/
lemma n77_pp_Iop_Ker {g₀ : ℂ → ℂ} (hg : n77_pp_Cusp0 g₀) (ℓ : ℝ) {K : ℂ → ℝ → ℂ}
    (hK : K ∈ n77_pp_Ker) :
    ∃ E ∈ n77_pp_SpanE, ∀ τ : ℂ, ∀ t : ℝ, 0 < τ.im → τ.im < 2 * t →
      n77_pp_Iop g₀ ℓ K τ t = E τ t := by
  obtain ⟨cg, hcg, hG⟩ := n77_pp_good_cusp hg
  induction hK using Submodule.span_induction with
  | mem K hK =>
    rcases hK with hK | ⟨⟨a, m⟩, rfl⟩
    · exact ⟨_, Submodule.subset_span (n77_pp_KE.IE hg hK), fun _ _ _ _ ↦ rfl⟩
    · exact ⟨_, Submodule.subset_span (n77_pp_KE.Imono (a := a) (m := m) (ℓ := ℓ) hg),
        fun _ _ _ _ ↦ rfl⟩
  | zero => exact ⟨0, Submodule.zero_mem _, fun τ t _ _ ↦ by simp [n77_pp_Iop]⟩
  | add K₁ K₂ h₁ h₂ i₁ i₂ =>
    obtain ⟨E₁, hE₁, e₁⟩ := i₁
    obtain ⟨E₂, hE₂, e₂⟩ := i₂
    refine ⟨E₁ + E₂, Submodule.add_mem _ hE₁ hE₂, fun τ t hτ ht ↦ ?_⟩
    have i₁ := n77_pp_good_int (by linarith : 0 < 0 + cg + 0)
      (n77_pp_good_mul (n77_pp_good_mul (n77_pp_good_mono_fun (-ℓ) 0) hG)
        (n77_pp_Ker_good h₁)) hτ ht
    have i₂ := n77_pp_good_int (by linarith : 0 < 0 + cg + 0)
      (n77_pp_good_mul (n77_pp_good_mul (n77_pp_good_mono_fun (-ℓ) 0) hG)
        (n77_pp_Ker_good h₂)) hτ ht
    simp only [n77_pp_mono, pow_zero, mul_one] at i₁ i₂
    rw [Pi.add_apply, Pi.add_apply, ← e₁ τ t hτ ht, ← e₂ τ t hτ ht]
    simp only [n77_pp_Iop, Pi.add_apply, mul_add]
    rw [integral_add i₁ i₂]
    ring
  | smul a K _ i =>
    obtain ⟨E, hE, e⟩ := i
    refine ⟨a • E, Submodule.smul_mem _ _ hE, fun τ t hτ ht ↦ ?_⟩
    rw [Pi.smul_apply, Pi.smul_apply, smul_eq_mul, ← e τ t hτ ht]
    simp only [n77_pp_Iop, Pi.smul_apply, smul_eq_mul]
    have : (fun u : ℝ ↦ ((u ^ (-ℓ) : ℝ) : ℂ) * conj (g₀ (conj (τ - 2 * I * u))) * (a * K τ u)) =
        fun u ↦ a * (((u ^ (-ℓ) : ℝ) : ℂ) * conj (g₀ (conj (τ - 2 * I * u))) * K τ u) :=
      funext fun u ↦ by ring
    rw [this, integral_const_mul]; ring

/-- Antiderivatives of `t^{−ℓ} K_P(t)` for `K_P` in the span of the monomials. -/
lemma n77_pp_antider_spanP (ℓ : ℝ) {Kp : ℂ → ℝ → ℂ} (hKp : Kp ∈ n77_pp_SpanP) :
    ∃ R ∈ n77_pp_SpanP, ∀ t : ℝ, 0 < t →
      HasDerivAt (fun s ↦ R 0 s) (((t ^ (-ℓ) : ℝ) : ℂ) * Kp 0 t) t := by
  induction hKp using Submodule.span_induction with
  | mem K hK =>
    obtain ⟨⟨a, m⟩, rfl⟩ := hK
    obtain ⟨R, hR, hd⟩ := n77_pp_antider (a - ℓ) m
    refine ⟨R, hR, fun t ht ↦ ?_⟩
    convert hd t ht using 1
    simp only [n77_pp_mono]
    rw [sub_eq_add_neg, Real.rpow_add ht]
    push_cast
    ring
  | zero => exact ⟨0, Submodule.zero_mem _, fun t _ ↦ by simpa using hasDerivAt_const t (0 : ℂ)⟩
  | add K₁ K₂ _ _ i₁ i₂ =>
    obtain ⟨R₁, hR₁, d₁⟩ := i₁
    obtain ⟨R₂, hR₂, d₂⟩ := i₂
    refine ⟨R₁ + R₂, Submodule.add_mem _ hR₁ hR₂, fun t ht ↦ ?_⟩
    have := (d₁ t ht).add (d₂ t ht)
    convert this using 1
    simp only [Pi.add_apply]; ring
  | smul a K _ i =>
    obtain ⟨R, hR, d⟩ := i
    refine ⟨a • R, Submodule.smul_mem _ _ hR, fun t ht ↦ ?_⟩
    have := (d t ht).const_mul a
    convert this using 1
    simp only [Pi.smul_apply, smul_eq_mul]; ring

/-! ### One shadow term -/

/-- For `g = a + g⁰` (`g⁰` as in `n77_pp_Cusp0`), `ℓ`, and a kernel `K = K_P + K_E`, there is a
kernel `K' = K'_P + K'_E` with `∂/∂τ̄ K'(τ; Im τ) = y^{−ℓ} \overline{g(τ)} K(τ; Im τ)` on `ℍ`
(namely `\bar a (−2i P[K_P] + P_ℓ[K_E]) + I_{g⁰,ℓ}[K]` on `D`). -/
lemma n77_pp_shadow_step {g₀ : ℂ → ℂ} (hg : n77_pp_Cusp0 g₀) (a : ℂ) (ℓ : ℝ)
    {Kp Ke : ℂ → ℝ → ℂ} (hKp : Kp ∈ n77_pp_SpanP) (hKe : Ke ∈ n77_pp_SpanE) :
    ∃ Kp' ∈ n77_pp_SpanP, ∃ Ke' ∈ n77_pp_SpanE, ∀ τ₀ : ℂ, 0 < τ₀.im →
      DifferentiableAt ℝ (fun τ ↦ (Kp' + Ke') τ τ.im) τ₀ ∧
      n77_pp_dbar (fun τ ↦ (Kp' + Ke') τ τ.im) τ₀ =
        ((τ₀.im ^ (-ℓ) : ℝ) : ℂ) * conj (a + g₀ τ₀) * (Kp + Ke) τ₀ τ₀.im := by
  obtain ⟨R, hR, hRd⟩ := n77_pp_antider_spanP ℓ hKp
  obtain ⟨E₁, hE₁, e₁⟩ := n77_pp_Pop_spanE ℓ hKe
  have hK : Kp + Ke ∈ n77_pp_Ker :=
    Submodule.add_mem _ (n77_pp_spanP_le hKp) (n77_pp_spanE_le hKe)
  obtain ⟨E₂, hE₂, e₂⟩ := n77_pp_Iop_Ker hg ℓ hK
  refine ⟨(conj a * (-2 * I)) • R, Submodule.smul_mem _ _ hR, conj a • E₁ + E₂,
    Submodule.add_mem _ (Submodule.smul_mem _ _ hE₁) hE₂, fun τ₀ h0 ↦ ?_⟩
  -- the operator form
  set T : ℂ → ℂ := fun τ ↦ conj a * ((-2 * I * R τ τ.im) + n77_pp_Pop ℓ Ke τ τ.im) +
    n77_pp_Iop g₀ ℓ (Kp + Ke) τ τ.im
  have hD : ∀ τ : ℂ, 0 < τ.im → τ.im < 2 * τ.im := fun τ h ↦ by linarith
  have heq : (fun τ ↦ ((conj a * (-2 * I)) • R + (conj a • E₁ + E₂)) τ τ.im) =ᶠ[𝓝 τ₀] T := by
    filter_upwards [(isOpen_lt continuous_const continuous_im).mem_nhds h0] with τ hτ
    simp only [T, Pi.add_apply, Pi.smul_apply, smul_eq_mul, e₁ τ τ.im hτ (hD τ hτ),
      e₂ τ τ.im hτ (hD τ hτ)]
    ring
  obtain ⟨dR, vR⟩ := n77_pp_dbar_P hR (q := fun s ↦ ((s ^ (-ℓ) : ℝ) : ℂ) * Kp 0 s)
    (hRd τ₀.im h0)
  obtain ⟨cE, hcE, gE⟩ := n77_pp_spanE_good hKe
  obtain ⟨-, hP⟩ := n77_pp_Pop_good ℓ hcE gE
  obtain ⟨dP, vP⟩ := hP τ₀ h0
  obtain ⟨-, -, -, hI⟩ := n77_pp_Iop_good hg ℓ le_rfl (n77_pp_Ker_good hK)
  obtain ⟨dI, vI⟩ := hI τ₀ h0
  have dRP : DifferentiableAt ℝ (fun τ ↦ (-2 * I * R τ τ.im) + n77_pp_Pop ℓ Ke τ τ.im) τ₀ :=
    dR.add dP
  have dT : DifferentiableAt ℝ T τ₀ := (dRP.const_mul _).add dI
  refine ⟨dT.congr_of_eventuallyEq heq, ?_⟩
  rw [n77_pp_dbar_congr heq]
  simp only [T]
  rw [n77_pp_dbar_add (dRP.const_mul _) dI, n77_pp_dbar_const_mul dRP,
    n77_pp_dbar_add dR dP, vR, vP, vI, n77_pp_spanP_const hKp 0 τ₀]
  simp only [Pi.add_apply, map_add]
  ring

end MockTheta.N77

end
