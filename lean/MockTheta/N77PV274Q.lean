module

public import MockTheta.N77PV274P
import Mathlib.Tactic

/-!
# v274 Lemma P371 (i) with periodicity, and kernels without the constant monomial

* `n77_pp_CompP hp d χ F`: completed forms of depth `≤ d` whose components and shadow factors are
  periodic with period `hp` and characters (`F(τ + hp) = χ F(τ)`), as in Lemma P371.
* `n77_pp_P371iP_aux`: the decomposition of Lemma P371 (i) with characters on every term; the
  terms whose character differs from `χ` are removed by the Vandermonde argument of the proof
  (`n77_pp_vandermonde`), so `f_can` and the lift are periodic.
* `n77_pp_lemmaP371i_whole`, `n77_pp_lemmaP371_whole` (tagged).
-/

@[expose] public section

open Complex Filter Topology Set MeasureTheory Metric
open scoped Real ComplexConjugate Interval

noncomputable section

namespace MockTheta.N77

open MockTheta.N67

/-- `f(τ + hp) = χ f(τ)` on `ℍ`. -/
def n77_pp_FChar (hp : ℝ) (χ : ℂ) (f : ℂ → ℂ) : Prop :=
  ∀ τ : ℂ, 0 < τ.im → f (τ + hp) = χ * f τ

/-- `K(τ + hp; t) = χ K(τ; t)` for `τ ∈ U_t`. -/
def n77_pp_KChar (hp : ℝ) (χ : ℂ) (K : ℂ → ℝ → ℂ) : Prop :=
  ∀ (t : ℝ) (τ : ℂ), τ ∈ n77_pp_U t → K (τ + hp) t = χ * K τ t

/-- Components of completed forms of depth `≤ d` with period `hp` and character `χ`, whose
shadow factors and lower-depth components are periodic with period `hp` and characters. -/
inductive n77_pp_CompP (hp : ℝ) : ℕ → ℂ → (ℂ → ℂ) → Prop
  | zero {F : ℂ → ℂ} {k : ℝ} {χ : ℂ} : DifferentiableOn ℂ F {τ | 0 < τ.im} →
      n77_nn_cuspGrowth k F → n77_pp_FChar hp χ F → n77_pp_CompP hp 0 χ F
  | lift {d : ℕ} {χ : ℂ} {F : ℂ → ℂ} : n77_pp_CompP hp d χ F → n77_pp_CompP hp (d + 1) χ F
  | step {d N : ℕ} {F : ℂ → ℂ} {k : ℝ} {χ : ℂ} (ℓ r : Fin N → ℝ) (g H : Fin N → ℂ → ℂ)
      (χg χH : Fin N → ℂ) :
      (∀ τ : ℂ, 0 < τ.im → DifferentiableAt ℝ F τ) → n77_nn_cuspGrowth k F →
      n77_pp_FChar hp χ F → (∀ j, n77_pp_HolMF (g j) (r j)) →
      (∀ j, n77_pp_FChar hp (χg j) (g j)) → (∀ j, n77_pp_CompP hp d (χH j) (H j)) →
      (∀ τ : ℂ, 0 < τ.im →
        n77_pp_dbar F τ = ∑ j, ((τ.im ^ (-ℓ j) : ℝ) : ℂ) * conj (g j τ) * H j τ) →
      n77_pp_CompP hp (d + 1) χ F

lemma n77_pp_compP_comp {hp : ℝ} {d : ℕ} {χ : ℂ} {F : ℂ → ℂ} (hF : n77_pp_CompP hp d χ F) :
    n77_pp_Comp d F := by
  induction hF with
  | zero hd hg _ => exact .zero hd hg
  | lift _ ih => exact .lift ih
  | step ℓ r g H _ _ hdF hgF _ hgm _ _ hdbar ih => exact .step ℓ r g H hdF hgF hgm ih hdbar

/-- A periodic function with a nonzero limit at `∞` has trivial character. -/
lemma n77_pp_const_char {g : ℂ → ℂ} {a χ : ℂ} {hp : ℝ}
    (hlim : Tendsto g (comap im atTop) (𝓝 a)) (hper : n77_pp_FChar hp χ g) (ha : a ≠ 0) :
    χ = 1 := by
  have : (comap im atTop).NeBot := comap_neBot fun s hs ↦ by
    obtain ⟨x, hx⟩ := Filter.nonempty_of_mem hs
    exact ⟨x * I, by simpa using hx⟩
  have h1 : Tendsto (fun τ ↦ g (τ + hp)) (comap im atTop) (𝓝 a) := by
    refine hlim.comp ?_
    rw [tendsto_comap_iff]
    have : (im ∘ fun τ : ℂ ↦ τ + hp) = im := by funext τ; simp
    rw [this]; exact tendsto_comap
  have h2 : Tendsto (fun τ ↦ g (τ + hp)) (comap im atTop) (𝓝 (χ * a)) := by
    refine (hlim.const_mul χ).congr' ?_
    filter_upwards [preimage_mem_comap (Ioi_mem_atTop (0 : ℝ))] with τ hτ
    exact (hper τ hτ).symm
  have h3 := tendsto_nhds_unique h1 h2
  have : (χ - 1) * a = 0 := by linear_combination -h3
  exact sub_eq_zero.1 ((mul_eq_zero.1 this).resolve_right ha)

lemma n77_pp_dbar_translate (G : ℂ → ℂ) (c τ : ℂ) :
    n77_pp_dbar (fun z ↦ G (z + c)) τ = n77_pp_dbar G (τ + c) := by
  simp only [n77_pp_dbar, fderiv_comp_add_right]

lemma n77_pp_dbar_zero (τ : ℂ) : n77_pp_dbar (fun _ ↦ (0 : ℂ)) τ = 0 := by
  simp [n77_pp_dbar]

/-- The Vandermonde step: if `Σ_θ θ^m D_θ = χ^m Σ_θ D_θ` for all `m`, then `D_θ = 0` for
`θ ≠ χ`. -/
lemma n77_pp_vandermonde {Θ : Finset ℂ} {D : ℂ → ℂ} {χ : ℂ}
    (h : ∀ m : ℕ, ∑ θ ∈ Θ, θ ^ m * D θ = χ ^ m * ∑ θ ∈ Θ, D θ) {θ₀ : ℂ} (h₀ : θ₀ ∈ Θ)
    (hne : θ₀ ≠ χ) : D θ₀ = 0 := by
  classical
  set p : Polynomial ℂ := ∏ θ ∈ (insert χ Θ).erase θ₀, (Polynomial.X - Polynomial.C θ)
  have hev : ∀ x, p.eval x = ∏ θ ∈ (insert χ Θ).erase θ₀, (x - θ) := fun x ↦ by
    simp [p, Polynomial.eval_prod]
  have key : ∑ θ ∈ Θ, p.eval θ * D θ = p.eval χ * ∑ θ ∈ Θ, D θ := by
    simp only [Polynomial.eval_eq_sum_range, Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    calc ∑ θ ∈ Θ, p.coeff i * θ ^ i * D θ = p.coeff i * ∑ θ ∈ Θ, θ ^ i * D θ := by
          rw [Finset.mul_sum]; simp only [mul_assoc]
      _ = _ := by rw [h i]; ring
  have hχ : p.eval χ = 0 := by
    rw [hev]
    exact Finset.prod_eq_zero (Finset.mem_erase.2 ⟨hne.symm, Finset.mem_insert_self _ _⟩)
      (sub_self _)
  have hs : ∑ θ ∈ Θ, p.eval θ * D θ = p.eval θ₀ * D θ₀ := by
    refine Finset.sum_eq_single θ₀ (fun θ hθ hne' ↦ ?_) (fun h ↦ absurd h₀ h)
    rw [hev, Finset.prod_eq_zero (Finset.mem_erase.2 ⟨hne', Finset.mem_insert_of_mem hθ⟩)
      (sub_self _), zero_mul]
  have hp0 : p.eval θ₀ ≠ 0 := by
    rw [hev]
    exact Finset.prod_ne_zero_iff.2 fun θ hθ ↦ sub_ne_zero.2 (Finset.ne_of_mem_erase hθ).symm
  rw [hs, hχ, zero_mul] at key
  exact (mul_eq_zero.1 key).resolve_left hp0

/-- The shadow step of Lemma P371 (i) with the antiderivative `R` and the outputs explicit. -/
lemma n77_pp_stepX {g₀ : ℂ → ℂ} (hg : n77_pp_Cusp0 g₀) (a : ℂ) (ℓ : ℝ)
    {Kp Ke R : ℂ → ℝ → ℂ} (hKp : Kp ∈ n77_pp_SpanP) (hKe : Ke ∈ n77_pp_SpanE)
    (hR : R ∈ n77_pp_SpanP)
    (hRd : ∀ t : ℝ, 0 < t → HasDerivAt (fun s ↦ R 0 s) (((t ^ (-ℓ) : ℝ) : ℂ) * Kp 0 t) t) :
    ∃ E ∈ n77_pp_SpanE, (∀ τ : ℂ, ∀ t : ℝ, 0 < τ.im → τ.im < 2 * t →
      E τ t = conj a * n77_pp_Pop ℓ Ke τ t + n77_pp_Iop g₀ ℓ (Kp + Ke) τ t) ∧
      ∀ τ₀ : ℂ, 0 < τ₀.im →
      DifferentiableAt ℝ (fun τ ↦ ((conj a * (-2 * I)) • R + E) τ τ.im) τ₀ ∧
      n77_pp_dbar (fun τ ↦ ((conj a * (-2 * I)) • R + E) τ τ.im) τ₀ =
        ((τ₀.im ^ (-ℓ) : ℝ) : ℂ) * conj (a + g₀ τ₀) * (Kp + Ke) τ₀ τ₀.im := by
  obtain ⟨E₁, hE₁, e₁⟩ := n77_pp_Pop_spanE ℓ hKe
  have hK : Kp + Ke ∈ n77_pp_Ker :=
    Submodule.add_mem _ (n77_pp_spanP_le hKp) (n77_pp_spanE_le hKe)
  obtain ⟨E₂, hE₂, e₂⟩ := n77_pp_Iop_Ker hg ℓ hK
  refine ⟨conj a • E₁ + E₂, Submodule.add_mem _ (Submodule.smul_mem _ _ hE₁) hE₂,
    fun τ t hτ ht ↦ ?_, fun τ₀ h0 ↦ ?_⟩
  · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, e₁ τ t hτ ht, e₂ τ t hτ ht]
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

lemma n77_pp_U_add {t : ℝ} {τ : ℂ} (hτ : τ ∈ n77_pp_U t) (c : ℝ) : τ + c ∈ n77_pp_U t := by
  simpa [n77_pp_U] using hτ

lemma n77_pp_U_mono {t u : ℝ} {τ : ℂ} (hτ : τ ∈ n77_pp_U t) (h : t < u) : τ ∈ n77_pp_U u :=
  ⟨hτ.1, by linarith [hτ.2]⟩

/-- Characters of the outputs of the shadow step. -/
lemma n77_pp_stepX_char {g₀ : ℂ → ℂ} {a χg χK : ℂ} {hp ℓ : ℝ}
    (hgp : ∀ w : ℂ, 0 < w.im → g₀ (w + hp) = χg * g₀ w) (ha : a ≠ 0 → χg = 1)
    {Kp Ke R E : ℂ → ℝ → ℂ}
    (hcp : n77_pp_KChar hp χK Kp) (hce : n77_pp_KChar hp χK Ke) (hcR : n77_pp_KChar hp χK R)
    (hE : ∀ τ : ℂ, ∀ t : ℝ, 0 < τ.im → τ.im < 2 * t →
      E τ t = conj a * n77_pp_Pop ℓ Ke τ t + n77_pp_Iop g₀ ℓ (Kp + Ke) τ t) :
    n77_pp_KChar hp (conj χg * χK) ((conj a * (-2 * I)) • R) ∧
    n77_pp_KChar hp (conj χg * χK) E := by
  constructor
  · intro t τ hτ
    simp only [Pi.smul_apply, smul_eq_mul]
    by_cases h : a = 0
    · simp [h]
    · rw [ha h, hcR t τ hτ, map_one, one_mul]; ring
  · intro t τ hτ
    have hτ' := n77_pp_U_add hτ hp
    rw [hE _ _ hτ'.1 hτ'.2, hE _ _ hτ.1 hτ.2]
    have hP : n77_pp_Pop ℓ Ke (τ + hp) t = χK * n77_pp_Pop ℓ Ke τ t := by
      simp only [n77_pp_Pop]
      rw [setIntegral_congr_fun measurableSet_Ioi
        (g := fun u ↦ χK * (((u ^ (-ℓ) : ℝ) : ℂ) * Ke τ u)) ?_, integral_const_mul]
      · ring
      · intro u hu
        simp only
        rw [hce u τ (n77_pp_U_mono hτ hu)]; ring
    have hI : n77_pp_Iop g₀ ℓ (Kp + Ke) (τ + hp) t =
        conj χg * χK * n77_pp_Iop g₀ ℓ (Kp + Ke) τ t := by
      simp only [n77_pp_Iop]
      rw [setIntegral_congr_fun measurableSet_Ioi (g := fun u ↦ (conj χg * χK) *
        (((u ^ (-ℓ) : ℝ) : ℂ) * conj (g₀ (conj (τ - 2 * I * u))) * (Kp + Ke) τ u)) ?_,
        integral_const_mul]
      · ring
      · intro u hu
        have hu' : t < u := hu
        have hU := n77_pp_U_mono hτ hu'
        have hw : 0 < (conj (τ - 2 * I * u)).im := by simp; linarith [hτ.2]
        have hc : conj (τ + hp - 2 * I * u) = conj (τ - 2 * I * u) + hp := by
          simp only [map_sub, map_add, map_mul, Complex.conj_ofReal, Complex.conj_I, map_ofNat]
          ring
        simp only [Pi.add_apply]
        rw [hc, hgp _ hw, hcp u τ hU, hce u τ hU, map_mul]
        ring
    rw [hP, hI]
    by_cases h : a = 0
    · simp [h]
    · rw [ha h, map_one]; ring

/-- Lemma P371 (i) with characters: the decomposition `F = f + Σ_ν h_ν (K_{P,ν} + K_{E,ν})`
with `f` periodic with the character of `F`, and every term periodic with the same character. -/
theorem n77_pp_P371iP_aux {hp : ℝ} : ∀ (d : ℕ) (χ : ℂ) (F : ℂ → ℂ), n77_pp_CompP hp d χ F →
    ∃ f : ℂ → ℂ, n77_pp_Can d f ∧ DifferentiableOn ℂ f {τ | 0 < τ.im} ∧ n77_pp_FChar hp χ f ∧
    ∃ (M : ℕ) (h : Fin M → ℂ → ℂ) (Kp Ke : Fin M → ℂ → ℝ → ℂ) (χh χK : Fin M → ℂ),
      (∀ i, n77_pp_Can (d - 1) (h i) ∧ DifferentiableOn ℂ (h i) {τ | 0 < τ.im} ∧
        n77_pp_FChar hp (χh i) (h i)) ∧
      (∀ i, Kp i ∈ n77_pp_SpanP ∧ Ke i ∈ n77_pp_SpanE) ∧
      (∀ i, n77_pp_KChar hp (χK i) (Kp i) ∧ n77_pp_KChar hp (χK i) (Ke i)) ∧
      (∀ i, χh i * χK i = χ) ∧
      ∀ τ : ℂ, 0 < τ.im → F τ = f τ + ∑ i, h i τ * (Kp i + Ke i) τ τ.im := by
  intro d χ F hF
  induction hF with
  | zero hd hg hc =>
    exact ⟨_, .zero (.zero hd hg), hd, hc, 0, fun i ↦ i.elim0, fun i ↦ i.elim0,
      fun i ↦ i.elim0, fun i ↦ i.elim0, fun i ↦ i.elim0, fun i ↦ i.elim0, fun i ↦ i.elim0,
      fun i ↦ i.elim0, fun i ↦ i.elim0, fun τ _ ↦ by simp⟩
  | @lift d χ F _ ih =>
    obtain ⟨f, hf, hfd, hfc, M, h, Kp, Ke, χh, χK, hh, hK, hKc, hpr, hdec⟩ := ih
    refine ⟨f, hf.lift, hfd, hfc, M, h, Kp, Ke, χh, χK,
      fun i ↦ ⟨?_, (hh i).2.1, (hh i).2.2⟩, hK, hKc, hpr, hdec⟩
    rcases Nat.eq_zero_or_pos d with rfl | hd
    · exact (hh i).1
    · have := (hh i).1.lift
      rwa [Nat.sub_add_cancel hd] at this
  | @step d N F k χ ℓ r g H χg χH hdF hgF hcF hgm hcg hH hdbar ih =>
    classical
    choose fj hfj hfjd hfjc M h Kp Ke χh χK hh hK hKc hpr hHdec using ih
    have hc : ∀ j, ∃ a : ℂ, n77_pp_Cusp0 (fun z ↦ g j z - a) ∧
        Tendsto (g j) (comap im atTop) (𝓝 a) := fun j ↦ by
      obtain ⟨a, ha⟩ := n77_pp_const_term (hgm j)
      exact ⟨a, ⟨g j, r j, a, hgm j, ha, fun z ↦ rfl⟩, ha⟩
    choose a ha hlim using hc
    have ha1 : ∀ j, a j ≠ 0 → χg j = 1 := fun j h0 ↦ n77_pp_const_char (hlim j) (hcg j) h0
    have hgp : ∀ j (w : ℂ), 0 < w.im → g j (w + hp) - a j = χg j * (g j w - a j) := by
      intro j w hw
      rw [hcg j w hw]
      by_cases h0 : a j = 0
      · rw [h0]; ring
      · rw [ha1 j h0]; ring
    let hh' : ∀ j, Fin (M j + 1) → ℂ → ℂ := fun j ↦ Fin.cons (fj j) (h j)
    let KP' : ∀ j, Fin (M j + 1) → ℂ → ℝ → ℂ := fun j ↦ Fin.cons (n77_pp_mono 0 0) (Kp j)
    let KE' : ∀ j, Fin (M j + 1) → ℂ → ℝ → ℂ := fun j ↦ Fin.cons 0 (Ke j)
    let χh' : ∀ j, Fin (M j + 1) → ℂ := fun j ↦ Fin.cons (χH j) (χh j)
    let χK' : ∀ j, Fin (M j + 1) → ℂ := fun j ↦ Fin.cons 1 (χK j)
    have hexp : ∀ j (τ : ℂ), 0 < τ.im →
        H j τ = ∑ i, hh' j i τ * (KP' j i + KE' j i) τ τ.im := by
      intro j τ hτ
      rw [Fin.sum_univ_succ, hHdec j τ hτ]
      simp [hh', KP', KE', n77_pp_mono]
    have hKP' : ∀ j i, KP' j i ∈ n77_pp_SpanP ∧ KE' j i ∈ n77_pp_SpanE := by
      intro j i
      refine Fin.cases ?_ (fun i ↦ ?_) i
      · exact ⟨Submodule.subset_span ⟨(0, 0), rfl⟩, Submodule.zero_mem _⟩
      · simpa [KP', KE'] using hK j i
    have hh'p : ∀ j i, n77_pp_Can d (hh' j i) ∧ DifferentiableOn ℂ (hh' j i) {τ | 0 < τ.im} ∧
        n77_pp_FChar hp (χh' j i) (hh' j i) := by
      intro j i
      refine Fin.cases ?_ (fun i ↦ ?_) i
      · exact ⟨by simpa [hh'] using hfj j, by simpa [hh'] using hfjd j,
          by simpa [hh', χh'] using hfjc j⟩
      · have h1 := hh j i
        refine ⟨?_, by simpa [hh'] using h1.2.1, by simpa [hh', χh'] using h1.2.2⟩
        simp only [hh', Fin.cons_succ]
        rcases Nat.eq_zero_or_pos d with rfl | hd
        · exact h1.1
        · have := h1.1.lift
          rwa [Nat.sub_add_cancel hd] at this
    have hKc' : ∀ j i, n77_pp_KChar hp (χK' j i) (KP' j i) ∧
        n77_pp_KChar hp (χK' j i) (KE' j i) := by
      intro j i
      refine Fin.cases ?_ (fun i ↦ ?_) i
      · refine ⟨fun t τ _ ↦ ?_, fun t τ _ ↦ ?_⟩ <;> simp [KP', KE', χK', n77_pp_mono]
      · simpa [KP', KE', χK'] using hKc j i
    set ι := Σ j : Fin N, Fin (M j + 1)
    have hstep : ∀ x : ι, ∃ Kp2 ∈ n77_pp_SpanP, ∃ Ke2 ∈ n77_pp_SpanE,
        (n77_pp_KChar hp (conj (χg x.1) * χK' x.1 x.2) Kp2 ∧
          n77_pp_KChar hp (conj (χg x.1) * χK' x.1 x.2) Ke2) ∧
        ∀ τ₀ : ℂ, 0 < τ₀.im →
        DifferentiableAt ℝ (fun τ ↦ (Kp2 + Ke2) τ τ.im) τ₀ ∧
        n77_pp_dbar (fun τ ↦ (Kp2 + Ke2) τ τ.im) τ₀ =
          ((τ₀.im ^ (-ℓ x.1) : ℝ) : ℂ) * conj (a x.1 + (g x.1 τ₀ - a x.1)) *
            (KP' x.1 x.2 + KE' x.1 x.2) τ₀ τ₀.im := by
      intro x
      obtain ⟨hp1, he1⟩ := hKP' x.1 x.2
      obtain ⟨cp, ce⟩ := hKc' x.1 x.2
      by_cases hχ : χK' x.1 x.2 = 1
      · obtain ⟨R, hR, hRd⟩ := n77_pp_antider_spanP (ℓ x.1) hp1
        obtain ⟨E, hE, hEf, hEd⟩ := n77_pp_stepX (ha x.1) (a x.1) (ℓ x.1) hp1 he1 hR hRd
        have hcR : n77_pp_KChar hp (χK' x.1 x.2) R := fun t τ _ ↦ by
          rw [hχ, one_mul]; exact n77_pp_spanP_const hR _ _ _
        obtain ⟨c1, c2⟩ := n77_pp_stepX_char (hgp x.1) (ha1 x.1) cp ce hcR hEf
        exact ⟨_, Submodule.smul_mem _ _ hR, E, hE, ⟨c1, c2⟩, hEd⟩
      · have hz : ∀ (t : ℝ) (τ : ℂ), τ ∈ n77_pp_U t → KP' x.1 x.2 τ t = 0 := by
          intro t τ hτ
          have e1 := cp t τ hτ
          rw [n77_pp_spanP_const hp1 (τ + hp) τ t] at e1
          have : (χK' x.1 x.2 - 1) * KP' x.1 x.2 τ t = 0 := by linear_combination -e1
          exact (mul_eq_zero.1 this).resolve_left (sub_ne_zero.2 hχ)
        have hRd0 : ∀ t : ℝ, 0 < t → HasDerivAt (fun s ↦ (0 : ℂ → ℝ → ℂ) 0 s)
            (((t ^ (-ℓ x.1) : ℝ) : ℂ) * (0 : ℂ → ℝ → ℂ) 0 t) t := fun t _ ↦ by
          simpa using hasDerivAt_const t (0 : ℂ)
        obtain ⟨E, hE, hEf, hEd⟩ := n77_pp_stepX (ha x.1) (a x.1) (ℓ x.1)
          (Submodule.zero_mem _) he1 (Submodule.zero_mem _) hRd0
        have h0c : n77_pp_KChar hp (χK' x.1 x.2) (0 : ℂ → ℝ → ℂ) := fun t τ _ ↦ by simp
        obtain ⟨c1, c2⟩ := n77_pp_stepX_char (hgp x.1) (ha1 x.1) h0c ce h0c hEf
        refine ⟨_, Submodule.smul_mem _ _ (Submodule.zero_mem _), E, hE, ⟨c1, c2⟩,
          fun τ₀ h0 ↦ ⟨(hEd τ₀ h0).1, ?_⟩⟩
        rw [(hEd τ₀ h0).2]
        have : KP' x.1 x.2 τ₀ τ₀.im = 0 := hz _ _ ⟨h0, by linarith⟩
        simp [this]
    choose Kp2 hKp2 Ke2 hKe2 hc2 hd2 using hstep
    set hx : ι → ℂ → ℂ := fun x ↦ hh' x.1 x.2
    set θ : ι → ℂ := fun x ↦ χh' x.1 x.2 * (conj (χg x.1) * χK' x.1 x.2)
    obtain ⟨T, hT⟩ : ∃ T : ι → ℂ → ℂ, T = fun x τ ↦ hx x τ * (Kp2 x + Ke2 x) τ τ.im :=
      ⟨_, rfl⟩
    have hhol : ∀ x (τ₀ : ℂ), 0 < τ₀.im → DifferentiableAt ℂ (hx x) τ₀ := fun x τ₀ h0 ↦
      (hh'p x.1 x.2).2.1.differentiableAt (n77_pp_upper_open.mem_nhds h0)
    have hdT : ∀ x (τ₀ : ℂ), 0 < τ₀.im → DifferentiableAt ℝ (T x) τ₀ := fun x τ₀ h0 ↦ by
      rw [hT]; exact ((hhol x τ₀ h0).restrictScalars ℝ).mul (hd2 x τ₀ h0).1
    have hFsum : ∀ τ₀ : ℂ, 0 < τ₀.im → n77_pp_dbar F τ₀ = ∑ x, n77_pp_dbar (T x) τ₀ := by
      intro τ₀ h0
      have e1 : ∀ x : ι, n77_pp_dbar (T x) τ₀ =
          hx x τ₀ * (((τ₀.im ^ (-ℓ x.1) : ℝ) : ℂ) * conj (g x.1 τ₀) *
            (KP' x.1 x.2 + KE' x.1 x.2) τ₀ τ₀.im) := fun x ↦ by
        rw [hT, n77_pp_dbar_mul_holo (hhol x τ₀ h0) (hd2 x τ₀ h0).1, (hd2 x τ₀ h0).2,
          add_sub_cancel]
      simp only [e1]
      rw [hdbar τ₀ h0, Fintype.sum_sigma]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [hexp j τ₀ h0, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      simp only [hx]
      ring
    have hTchar : ∀ x (τ : ℂ), 0 < τ.im → T x (τ + hp) = θ x * T x τ := by
      intro x τ hτ
      have hU : τ ∈ n77_pp_U τ.im := ⟨hτ, by linarith⟩
      have him : (τ + (hp : ℂ)).im = τ.im := by simp
      simp only [hT, hx, him, Pi.add_apply]
      rw [(hh'p x.1 x.2).2.2 τ hτ, (hc2 x).1 _ _ hU, (hc2 x).2 _ _ hU]
      simp only [θ]; ring
    have hTm : ∀ x (m : ℕ) (τ : ℂ), 0 < τ.im →
        T x (τ + ((m * hp : ℝ) : ℂ)) = θ x ^ m * T x τ := by
      intro x m
      induction m with
      | zero => intro τ _; simp
      | succ m ih =>
        intro τ hτ
        have e : τ + (((↑(m + 1) : ℝ) * hp : ℝ) : ℂ) = (τ + ((m * hp : ℝ) : ℂ)) + (hp : ℂ) := by
          push_cast; ring
        rw [e, hTchar x _ (by simpa using hτ), ih τ hτ]; ring
    have hFm : ∀ (m : ℕ) (τ : ℂ), 0 < τ.im → F (τ + ((m * hp : ℝ) : ℂ)) = χ ^ m * F τ := by
      intro m
      induction m with
      | zero => intro τ _; simp
      | succ m ih =>
        intro τ hτ
        have e : τ + (((↑(m + 1) : ℝ) * hp : ℝ) : ℂ) = (τ + ((m * hp : ℝ) : ℂ)) + (hp : ℂ) := by
          push_cast; ring
        rw [e, hcF _ (by simpa using hτ), ih τ hτ]; ring
    set Θ : Finset ℂ := Finset.univ.image θ
    set S : ℂ → ℂ → ℂ := fun θ' τ ↦ ∑ x ∈ Finset.univ.filter (fun x ↦ θ x = θ'), T x τ
    have hdS : ∀ θ' (τ₀ : ℂ), 0 < τ₀.im → DifferentiableAt ℝ (S θ') τ₀ := fun θ' τ₀ h0 ↦
      n77_pp_diffAt_sum _ fun x _ ↦ hdT x τ₀ h0
    have hDS : ∀ θ' (τ₀ : ℂ), 0 < τ₀.im → n77_pp_dbar (S θ') τ₀ =
        ∑ x ∈ Finset.univ.filter (fun x ↦ θ x = θ'), n77_pp_dbar (T x) τ₀ := fun θ' τ₀ h0 ↦
      n77_pp_dbar_sum _ fun x _ ↦ hdT x τ₀ h0
    have hSm : ∀ θ' (m : ℕ) (τ : ℂ), 0 < τ.im →
        S θ' (τ + ((m * hp : ℝ) : ℂ)) = θ' ^ m * S θ' τ := by
      intro θ' m τ hτ
      simp only [S, Finset.mul_sum]
      refine Finset.sum_congr rfl fun x hx' ↦ ?_
      rw [hTm x m τ hτ, (Finset.mem_filter.1 hx').2]
    have hDSm : ∀ θ' (m : ℕ) (τ : ℂ), 0 < τ.im →
        n77_pp_dbar (S θ') (τ + ((m * hp : ℝ) : ℂ)) = θ' ^ m * n77_pp_dbar (S θ') τ := by
      intro θ' m τ hτ
      rw [← n77_pp_dbar_translate]
      have heq : (fun z ↦ S θ' (z + ((m * hp : ℝ) : ℂ))) =ᶠ[𝓝 τ] fun z ↦ θ' ^ m * S θ' z := by
        filter_upwards [n77_pp_upper_open.mem_nhds hτ] with z hz
        exact hSm θ' m z hz
      rw [n77_pp_dbar_congr heq, n77_pp_dbar_const_mul (hdS θ' τ hτ)]
    have hDFm : ∀ (m : ℕ) (τ : ℂ), 0 < τ.im →
        n77_pp_dbar F (τ + ((m * hp : ℝ) : ℂ)) = χ ^ m * n77_pp_dbar F τ := by
      intro m τ hτ
      rw [← n77_pp_dbar_translate]
      have heq : (fun z ↦ F (z + ((m * hp : ℝ) : ℂ))) =ᶠ[𝓝 τ] fun z ↦ χ ^ m * F z := by
        filter_upwards [n77_pp_upper_open.mem_nhds hτ] with z hz
        exact hFm m z hz
      rw [n77_pp_dbar_congr heq, n77_pp_dbar_const_mul (hdF τ hτ)]
    have hFS : ∀ τ₀ : ℂ, 0 < τ₀.im →
        n77_pp_dbar F τ₀ = ∑ θ' ∈ Θ, n77_pp_dbar (S θ') τ₀ := by
      intro τ₀ h0
      rw [hFsum τ₀ h0]
      simp only [hDS _ τ₀ h0]
      exact (Finset.sum_fiberwise_of_maps_to
        (fun x _ ↦ Finset.mem_image_of_mem θ (Finset.mem_univ x)) _).symm
    have hvan : ∀ θ' ∈ Θ, θ' ≠ χ → ∀ τ₀ : ℂ, 0 < τ₀.im → n77_pp_dbar (S θ') τ₀ = 0 := by
      intro θ' hθ' hne τ₀ h0
      refine n77_pp_vandermonde (D := fun θ ↦ n77_pp_dbar (S θ) τ₀) (fun m ↦ ?_) hθ' hne
      have hτm : 0 < (τ₀ + ((m * hp : ℝ) : ℂ)).im := by simpa using h0
      change ∑ θ ∈ Θ, θ ^ m * n77_pp_dbar (S θ) τ₀ = χ ^ m * ∑ θ ∈ Θ, n77_pp_dbar (S θ) τ₀
      rw [← hFS τ₀ h0, ← hDFm m τ₀ h0, hFS _ hτm]
      exact Finset.sum_congr rfl fun θ _ ↦ (hDSm θ m τ₀ h0).symm
    have hSχ0 : ∀ τ₀ : ℂ, 0 < τ₀.im →
        ∑ θ' ∈ Θ, n77_pp_dbar (S θ') τ₀ = n77_pp_dbar (S χ) τ₀ := by
      intro τ₀ h0
      refine Finset.sum_eq_single χ (fun θ' hθ' hne ↦ hvan θ' hθ' hne τ₀ h0) (fun hχ ↦ ?_)
      have : S χ = fun _ ↦ 0 := by
        funext τ
        change ∑ x ∈ Finset.univ.filter (fun x ↦ θ x = χ), T x τ = 0
        refine Finset.sum_eq_zero fun x hx' ↦ absurd ?_ hχ
        rw [← (Finset.mem_filter.1 hx').2]
        exact Finset.mem_image_of_mem θ (Finset.mem_univ x)
      rw [this, n77_pp_dbar_zero]
    set f : ℂ → ℂ := fun τ ↦ F τ - S χ τ
    have hfd : DifferentiableOn ℂ f {τ | 0 < τ.im} := by
      intro τ₀ h0
      have hdf : DifferentiableAt ℝ f τ₀ := (hdF τ₀ h0).sub (hdS χ τ₀ h0)
      have hdb : n77_pp_dbar f τ₀ = 0 := by
        simp only [f]
        rw [n77_pp_dbar_sub (hdF τ₀ h0) (hdS χ τ₀ h0), hFS τ₀ h0, hSχ0 τ₀ h0, sub_self]
      exact (n77_pp_hol_of_dbar hdf hdb).differentiableWithinAt
    have hfc : n77_pp_FChar hp χ f := fun τ hτ ↦ by
      have h1 := hSm χ 1 τ hτ
      have h2 := hFm 1 τ hτ
      simp only [Nat.cast_one, one_mul, pow_one] at h1 h2
      simp only [f]; rw [h1, h2]; ring
    set ι' := {x : ι // θ x = χ}
    set e := Fintype.equivFin ι'
    have hsumE : ∀ τ : ℂ, ∑ i : Fin (Fintype.card ι'), T (e.symm i).1 τ = S χ τ := by
      intro τ
      rw [e.symm.sum_comp (fun y : ι' ↦ T y.1 τ)]
      exact (Finset.sum_subtype _ (fun x ↦ by simp) (fun x ↦ T x τ)).symm
    have hFdec : ∀ τ : ℂ, 0 < τ.im → F τ = f τ + ∑ i : Fin (Fintype.card ι'),
        hx (e.symm i).1 τ * (Kp2 (e.symm i).1 + Ke2 (e.symm i).1) τ τ.im := fun τ _ ↦ by
      have := hsumE τ
      simp only [hT] at this
      rw [this]; simp only [f]; ring
    have hComp : n77_pp_Comp (d + 1) F :=
      n77_pp_compP_comp (.step ℓ r g H χg χH hdF hgF hcF hgm hcg hH hdbar)
    have hCan : n77_pp_Can (d + 1) f :=
      .step (fun i ↦ hx (e.symm i).1) (fun i ↦ Kp2 (e.symm i).1 + Ke2 (e.symm i).1) hComp hfd
        (fun i ↦ (hh'p _ _).1)
        (fun i ↦ Submodule.add_mem _ (n77_pp_spanP_le (hKp2 _)) (n77_pp_spanE_le (hKe2 _)))
        hFdec
    exact ⟨f, hCan, hfd, hfc, Fintype.card ι', fun i ↦ hx (e.symm i).1,
      fun i ↦ Kp2 (e.symm i).1, fun i ↦ Ke2 (e.symm i).1,
      fun i ↦ χh' (e.symm i).1.1 (e.symm i).1.2,
      fun i ↦ conj (χg (e.symm i).1.1) * χK' (e.symm i).1.1 (e.symm i).1.2,
      fun i ↦ hh'p _ _, fun i ↦ ⟨hKp2 _, hKe2 _⟩, fun i ↦ hc2 _, fun i ↦ (e.symm i).2, hFdec⟩

/-- A kernel in the span of the monomials is a constant plus a kernel without the constant
monomial. -/
lemma n77_pp_spanP_split {K : ℂ → ℝ → ℂ} (hK : K ∈ n77_pp_SpanP) :
    ∃ c : ℂ, K - c • n77_pp_mono 0 0 ∈ n77_pp_SpanP1 := by
  induction hK using Submodule.span_induction with
  | mem K hK =>
    obtain ⟨p, rfl⟩ := hK
    by_cases hp : p = (0, 0)
    · subst hp; exact ⟨1, by simp⟩
    · refine ⟨0, ?_⟩
      rw [zero_smul, sub_zero]
      exact Submodule.subset_span (Set.mem_range_self (⟨p, hp⟩ : {q : ℝ × ℕ // q ≠ (0, 0)}))
  | zero => exact ⟨0, by simp⟩
  | add K₁ K₂ _ _ h₁ h₂ =>
    obtain ⟨c₁, h₁⟩ := h₁
    obtain ⟨c₂, h₂⟩ := h₂
    refine ⟨c₁ + c₂, ?_⟩
    have : K₁ + K₂ - (c₁ + c₂) • n77_pp_mono 0 0 =
        (K₁ - c₁ • n77_pp_mono 0 0) + (K₂ - c₂ • n77_pp_mono 0 0) := by
      rw [add_smul]; abel
    rw [this]; exact Submodule.add_mem _ h₁ h₂
  | smul a K _ h =>
    obtain ⟨c, h⟩ := h
    refine ⟨a * c, ?_⟩
    rw [mul_smul, ← smul_sub]
    exact Submodule.smul_mem _ _ h

lemma n77_pp_compP_zero {hp : ℝ} {d : ℕ} {χ : ℂ} {G : ℂ → ℂ} (hG : n77_pp_CompP hp d χ G) :
    d = 0 → DifferentiableOn ℂ G {τ | 0 < τ.im} := by
  induction hG with
  | zero hd _ _ => exact fun _ ↦ hd
  | lift _ _ => exact fun h ↦ absurd h (Nat.succ_ne_zero _)
  | step _ _ _ _ _ _ _ _ _ _ _ _ _ _ => exact fun h ↦ absurd h (Nat.succ_ne_zero _)

lemma n77_pp_compP_char {hp : ℝ} {d : ℕ} {χ : ℂ} {G : ℂ → ℂ} (hG : n77_pp_CompP hp d χ G) :
    n77_pp_FChar hp χ G := by
  induction hG with
  | zero _ _ hc => exact hc
  | lift _ ih => exact ih
  | step _ _ _ _ _ _ _ _ hc _ _ _ _ _ => exact hc

/-- **Lemma P371 (i)** (v274), with the periodicity. Let `F` be a component of a completed form
of depth `≤ d` with `F(τ + h) = e^{2πiκ} F(τ)`. Then `F(τ) = f_can(τ) + g_can(τ; y)` with
`f_can` holomorphic on `ℍ`, `f_can(τ + h) = e^{2πiκ} f_can(τ)`, and
`g_can(τ; t) = Σ_ν h_ν(τ) K_ν(τ; t)`, where each `K_ν` is a kernel without the constant monomial
and each `h_ν` is a holomorphic canonical holomorphic part of depth `≤ d − 1`; the lift
`f_can(τ) + g_can(τ; t)` is holomorphic in `τ ∈ U_t` and satisfies the same periodicity there.

Scope: completed forms are `n77_pp_CompP h d (e^{2πiκ}) F` (`n77_pp_Comp` with the components
`F`, `H_j` and the shadow factors `g_j` periodic with the common period `h` and characters, as
in an eigenbasis of `ρ(T^h)`); kernels lie in `n77_pp_Ker1` (`𝒦_+^d` without the constant
monomial; a constant term `c h_ν` is a holomorphic summand of `f_can`). In the proof, the terms
whose character differs from `e^{2πiκ}` are removed by the Vandermonde argument of the text (after
the construction instead of before it: their `∂_τ̄` vanishes, so they are holomorphic).

[formalises: v274 Lemma P371 (i)] -/
theorem n77_pp_lemmaP371i_whole {hp κ : ℝ} {d : ℕ} {F : ℂ → ℂ}
    (hF : n77_pp_CompP hp d (cexp (2 * π * I * κ)) F) :
    ∃ f : ℂ → ℂ, DifferentiableOn ℂ f {τ | 0 < τ.im} ∧ n77_pp_Can d f ∧
    n77_pp_FChar hp (cexp (2 * π * I * κ)) f ∧
    ∃ (M : ℕ) (h : Fin M → ℂ → ℂ) (K : Fin M → ℂ → ℝ → ℂ),
      (∀ i, n77_pp_Can (d - 1) (h i) ∧ DifferentiableOn ℂ (h i) {τ | 0 < τ.im}) ∧
      (∀ i, K i ∈ n77_pp_Ker1) ∧ (d = 0 → M = 0) ∧
      (∀ t : ℝ, DifferentiableOn ℂ (n77_pp_Lift f h K t) (n77_pp_U t)) ∧
      (∀ t : ℝ, ∀ τ ∈ n77_pp_U t,
        n77_pp_Lift f h K t (τ + hp) = cexp (2 * π * I * κ) * n77_pp_Lift f h K t τ) ∧
      ∀ τ : ℂ, 0 < τ.im → F τ = n77_pp_Lift f h K τ.im τ := by
  classical
  set χ := cexp (2 * π * I * κ)
  have hU : ∀ t : ℝ, n77_pp_U t ⊆ {τ : ℂ | 0 < τ.im} := fun t τ hτ ↦ hτ.1
  rcases Nat.eq_zero_or_pos d with rfl | hd
  · have hF0 := n77_pp_compP_zero hF rfl
    refine ⟨F, hF0, .zero (n77_pp_compP_comp hF), n77_pp_compP_char hF, 0,
      fun i ↦ i.elim0, fun i ↦ i.elim0, fun i ↦ i.elim0, fun i ↦ i.elim0, fun _ ↦ rfl,
      fun t ↦ ?_, fun t τ _ ↦ ?_, fun τ _ ↦ by simp [n77_pp_Lift]⟩
    · have e : n77_pp_Lift F (fun i ↦ i.elim0) (fun i ↦ i.elim0) t = F := by
        funext τ; simp [n77_pp_Lift]
      rw [e]; exact hF0.mono (hU t)
    · simpa [n77_pp_Lift] using n77_pp_compP_char hF τ (hU t ‹_›)
  obtain ⟨d', rfl⟩ : ∃ d', d = d' + 1 := ⟨d - 1, by omega⟩
  obtain ⟨f₀, -, hf₀d, hf₀c, M, h, Kp, Ke, χh, χK, hh, hK, hKc, hpr, hdec⟩ :=
    n77_pp_P371iP_aux (hp := hp) (d' + 1) χ F hF
  choose c hc using fun i ↦ n77_pp_spanP_split (hK i).1
  set c' : Fin M → ℂ := fun i ↦ if χK i = 1 then c i else 0
  set Kp1 : Fin M → ℂ → ℝ → ℂ := fun i ↦ if χK i = 1 then Kp i - c i • n77_pp_mono 0 0 else 0
  set K : Fin M → ℂ → ℝ → ℂ := fun i ↦ Kp1 i + Ke i
  set f : ℂ → ℂ := fun τ ↦ f₀ τ + ∑ i, c' i * h i τ
  have hKp1 : ∀ i, Kp1 i ∈ n77_pp_SpanP1 := fun i ↦ by
    simp only [Kp1]; split_ifs
    · exact hc i
    · exact Submodule.zero_mem _
  have hK1 : ∀ i, K i ∈ n77_pp_Ker1 := fun i ↦
    Submodule.add_mem _ (Submodule.mem_sup_left (hKp1 i)) (Submodule.mem_sup_right (hK i).2)
  have hzero : ∀ i, χK i ≠ 1 → ∀ (t : ℝ) (τ : ℂ), τ ∈ n77_pp_U t → Kp i τ t = 0 := by
    intro i hχ t τ hτ
    have e1 := (hKc i).1 t τ hτ
    rw [n77_pp_spanP_const (hK i).1 (τ + hp) τ t] at e1
    have : (χK i - 1) * Kp i τ t = 0 := by linear_combination -e1
    exact (mul_eq_zero.1 this).resolve_left (sub_ne_zero.2 hχ)
  have hKc1 : ∀ i, n77_pp_KChar hp (χK i) (K i) := by
    intro i t τ hτ
    simp only [K, Kp1, Pi.add_apply]
    rw [(hKc i).2 t τ hτ]
    split_ifs with hχ
    · simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, hχ, one_mul]
      rw [n77_pp_spanP_const (hK i).1 (τ + hp) τ t]
      simp [n77_pp_mono]
    · simp only [Pi.zero_apply, zero_add]
  have hc'χ : ∀ i, c' i * χh i = c' i * χ := by
    intro i
    simp only [c']
    split_ifs with hχ
    · rw [← hpr i, hχ, mul_one]
    · simp
  have hfd : DifferentiableOn ℂ f {τ | 0 < τ.im} := by
    have e : (∑ i, fun τ ↦ c' i * h i τ) = fun τ ↦ ∑ i, c' i * h i τ :=
      funext fun τ ↦ Finset.sum_apply τ _ _
    refine hf₀d.add ?_
    rw [← e]
    exact DifferentiableOn.sum fun i _ ↦ (hh i).2.1.const_mul _
  have hfc : n77_pp_FChar hp χ f := fun τ hτ ↦ by
    simp only [f]
    rw [hf₀c τ hτ, mul_add, Finset.mul_sum]
    congr 1
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [(hh i).2.2 τ hτ, ← mul_assoc, hc'χ i]; ring
  -- the new decomposition agrees with the old one on `D`
  have hterm : ∀ i (t : ℝ) (τ : ℂ), τ ∈ n77_pp_U t →
      h i τ * (Kp i + Ke i) τ t = c' i * h i τ + h i τ * K i τ t := by
    intro i t τ hτ
    simp only [K, Kp1, c', Pi.add_apply]
    split_ifs with hχ
    · simp [n77_pp_mono]; ring
    · simp [hzero i hχ t τ hτ]
  refine ⟨f, hfd, .step h K (n77_pp_compP_comp hF) hfd (fun i ↦ (hh i).1)
    (fun i ↦ n77_pp_Ker1_le (hK1 i)) (fun τ hτ ↦ ?_), hfc, M, h, K,
    fun i ↦ ⟨(hh i).1, (hh i).2.1⟩, hK1, fun h0 ↦ absurd h0 (Nat.succ_ne_zero _),
    fun t ↦ ?_, fun t τ hτ ↦ ?_, fun τ hτ ↦ ?_⟩
  · rw [hdec τ hτ]
    simp only [f, add_assoc, ← Finset.sum_add_distrib]
    congr 1
    exact Finset.sum_congr rfl fun i _ ↦ hterm i τ.im τ ⟨hτ, by linarith⟩
  · refine (hfd.mono (hU t)).add ?_
    have e : (∑ i, fun τ ↦ h i τ * K i τ t) = fun τ ↦ ∑ i, h i τ * K i τ t :=
      funext fun τ ↦ Finset.sum_apply τ _ _
    rw [← e]
    exact DifferentiableOn.sum fun i _ ↦ ((hh i).2.1.mono (hU t)).mul
      ((n77_pp_Ker_good (n77_pp_Ker1_le (hK1 i))).2.1 t)
  · have e1 : n77_pp_Lift f h K t (τ + hp) = f (τ + hp) + ∑ i, h i (τ + hp) * K i (τ + hp) t :=
      rfl
    have e2 : n77_pp_Lift f h K t τ = f τ + ∑ i, h i τ * K i τ t := rfl
    rw [e1, e2, hfc τ hτ.1, mul_add χ (f τ) (∑ i, h i τ * K i τ t), Finset.mul_sum]
    refine congrArg (χ * f τ + ·) (Finset.sum_congr rfl fun i _ ↦ ?_)
    rw [(hh i).2.2 τ hτ.1, hKc1 i t τ hτ, ← hpr i]; ring
  · simp only [n77_pp_Lift]
    rw [hdec τ hτ]
    simp only [f, add_assoc, ← Finset.sum_add_distrib]
    congr 1
    exact Finset.sum_congr rfl fun i _ ↦ hterm i τ.im τ ⟨hτ, by linarith⟩

/-- **Lemma P371** (v274), (i) and (ii) together: every component `F` of a completed form of
depth `≤ d` with period `h` and character `e^{2πiκ}` has a canonical decomposition
`F = f_can + g_can` as in (i), and `f_can` is the unique holomorphic part of any decomposition
with these properties; it is read off from the `y → ∞` expansion
`c_N(y) = a(N) + Σ c_{N,α,m} y^α (log y)^m + O(e^{−δy})` (`(α, m) ≠ (0, 0)`) of the Fourier
coefficients of `F`, `f_can = Σ_N a(N) e^{2πi(N+κ)τ/h}`, and `a(N) = 0` for all sufficiently
negative `N`.

Scope: as in `n77_pp_lemmaP371i_whole` and `n77_pp_lemmaP371ii`.

[formalises: v274 Lemma P371] -/
theorem n77_pp_lemmaP371_whole {hp κ : ℝ} (hp0 : 0 < hp) {d : ℕ} {F : ℂ → ℂ}
    (hF : n77_pp_CompP hp d (cexp (2 * π * I * κ)) F) :
    ∃ f : ℂ → ℂ, n77_pp_Can d f ∧ n77_pp_PerDec hp κ F f ∧
    (∀ N : ℤ, ∃ P ∈ n77_pp_SpanP1, ∃ C δ : ℝ, 0 < δ ∧ ∀ y : ℝ, 1 ≤ y →
      ‖n77_pp_coef hp κ F y N - n77_pp_coef hp κ f 1 N - P 0 y‖ ≤ C * Real.exp (-(δ * y))) ∧
    (∀ τ : ℂ, 0 < τ.im →
      HasSum (fun N : ℤ ↦ n77_pp_coef hp κ f 1 N * cexp (2 * π * I * (N + κ) * τ / hp))
        (f τ)) ∧
    (∀ (N : ℤ) (a : ℂ), ∀ P ∈ n77_pp_SpanP1, ∀ C δ : ℝ, 0 < δ → (∀ y : ℝ, 1 ≤ y →
      ‖n77_pp_coef hp κ F y N - a - P 0 y‖ ≤ C * Real.exp (-(δ * y))) →
        a = n77_pp_coef hp κ f 1 N) ∧
    (∀ f' : ℂ → ℂ, n77_pp_PerDec hp κ F f' → ∀ τ : ℂ, 0 < τ.im → f' τ = f τ) ∧
    ∃ N₀ : ℤ, ∀ N : ℤ, N ≤ N₀ → n77_pp_coef hp κ f 1 N = 0 := by
  obtain ⟨f, hfd, hCan, hfc, M, h, K, hh, hK, -, -, hper, hdec⟩ := n77_pp_lemmaP371i_whole hF
  have hD : n77_pp_PerDec hp κ F f :=
    ⟨hfd, hfc, M, h, K, fun i ↦ (hh i).2, hK, hper, hdec⟩
  obtain ⟨h1, -, h3, h4, h5, h6⟩ := n77_pp_lemmaP371ii hp0 hD
  obtain ⟨-, k, hg⟩ := n77_pp_comp_props (n77_pp_compP_comp hF)
  obtain ⟨C, D, y₀, hC⟩ := hg 1
  refine ⟨f, hCan, hD, h1, h3, h4, h5, h6 ⟨C, D, y₀, fun τ hτ hy ↦ ?_⟩⟩
  have := hC τ hτ hy
  rwa [n77_pp_slash_one] at this

/-- **Theorem 305** (v274), (a) and (b) together.

Scope: as in `n77_pp_theorem305a` and `n77_pp_theorem305b_whole`.

[formalises: v274 Theorem 305] -/
theorem n77_pp_theorem305_whole :
    ((∀ (d : ℕ) (f : ℂ → ℂ), n77_pp_Can d f → ∀ α : ℚ, n77_pp_MGat α f) ∧
    (∀ (α : ℝ) (f g : ℂ → ℂ), n77_pp_MGat α f → n77_pp_MGat α g →
      n77_pp_MGat α (fun x ↦ f x + g x) ∧ n77_pp_MGat α (fun x ↦ f x * g x)) ∧
    (∀ f : ℂ → ℂ, n77_nn_WHF f → ∀ α : ℚ, n77_pp_MGat α f) ∧
    (∀ f : ℂ → ℂ, n67_c_falseTheta f → ∀ α : ℝ, n77_pp_MGat α f) ∧
    (∀ f : ℂ → ℂ, n77_pp_ClassD f → ∀ α : ℚ, n77_pp_MGat α f)) ∧
    ((∀ (d : ℕ) (f : ℂ → ℂ), n77_pp_MockDW d f → ∀ α : ℚ, n77_pp_MGat α f) ∧
    (∀ (f F : ℂ → ℂ) (k : ℝ) (M : ℕ) (h : Fin M → ℂ → ℂ) (K : Fin M → ℂ → ℝ → ℂ),
      ContinuousOn F {τ | 0 < τ.im} → n77_nn_cuspGrowth k F → (∀ i, n77_pp_MockDW 0 (h i)) →
      (∀ i, K i ∈ n77_pp_KerPW) →
      (∀ τ : ℂ, 0 < τ.im → f τ = F τ - ∑ i, h i τ * K i τ τ.im) →
      ∀ α : ℚ, n77_pp_MGat α f)) :=
  ⟨n77_pp_theorem305a, n77_pp_theorem305b_whole⟩

end MockTheta.N77

end
