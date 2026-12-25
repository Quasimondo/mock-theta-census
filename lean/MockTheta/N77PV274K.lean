module

public import MockTheta.N77PV274J
public import QSeries.Analytic.StripFourier
public import QSeries.Analytic.PowLogIndep
import Mathlib.Tactic

/-!
# v274 Lemma P371 (ii): uniqueness via the `y → ∞` Fourier expansion

For a decomposition `F(τ) = f(τ) + Σ_ν h_ν(τ) K_ν(τ; y)` as in Lemma P371 (i) (`f`, `h_ν`
holomorphic, `K_ν` kernels without the constant monomial, `f` and the lift
`f(τ) + Σ_ν h_ν(τ) K_ν(τ; t)` periodic with character `e^{2πiκ}` under `τ ↦ τ + h`),
`n77_pp_PerDec`:

* `n77_pp_expansion`: the Fourier coefficients `c_N(y)` of `F` are
  `a(N) + Σ c_{N,α,m} y^α (log y)^m + O(e^{−δy})` with `(α, m) ≠ (0, 0)` and `a(N)` the
  Fourier coefficients of `f` (at height `1`, hence at every height);
* `n77_pp_lemmaP371ii` (tagged): this expansion, `f = Σ_N a(N) e^{2πi(N+κ)τ/h}`, uniqueness of
  `a(N)` and of `f`, and `a(N) = 0` for `N ≪ 0` when `F` has exponential growth at `∞`.

The proof works with the lift: its Fourier coefficients are independent of the height in the
strip `U_t`; at height `t` they are those of `F`, at height `1` those of `f` plus power-logs
in `t` plus `O(e^{−ct})` from the type (E) kernels (their bound in `n77_pp_Good`).
-/

@[expose] public section

open Complex Filter Topology Set MeasureTheory Metric QSeries.Analytic
open scoped Real ComplexConjugate Interval

noncomputable section

namespace MockTheta.N77

/-! ### Kernels without the constant monomial -/

/-- The span of the monomials `t^a (log t)^m` with `(a, m) ≠ (0, 0)`. -/
def n77_pp_SpanP1 : Submodule ℂ (ℂ → ℝ → ℂ) :=
  Submodule.span ℂ (range fun p : {q : ℝ × ℕ // q ≠ (0, 0)} ↦ n77_pp_mono p.1.1 p.1.2)

/-- Kernels without the constant monomial: `span(monomials ≠ 1) + span(type (E))`. -/
def n77_pp_Ker1 : Submodule ℂ (ℂ → ℝ → ℂ) := n77_pp_SpanP1 ⊔ n77_pp_SpanE

lemma n77_pp_spanP1_le : n77_pp_SpanP1 ≤ n77_pp_SpanP :=
  Submodule.span_mono (by rintro _ ⟨p, rfl⟩; exact ⟨p.1, rfl⟩)

lemma n77_pp_Ker1_le : n77_pp_Ker1 ≤ n77_pp_Ker :=
  sup_le (n77_pp_spanP1_le.trans n77_pp_spanP_le) n77_pp_spanE_le

lemma n77_pp_spanP1_rep {p : ℂ → ℝ → ℂ} (hp : p ∈ n77_pp_SpanP1) :
    ∃ β : (ℝ × ℕ) →₀ ℂ, β (0, 0) = 0 ∧
      ∀ τ y, p τ y = β.sum fun q b ↦ b * (powLog q y : ℂ) := by
  induction hp using Submodule.span_induction with
  | mem K hK =>
    obtain ⟨⟨q, hq⟩, rfl⟩ := hK
    refine ⟨Finsupp.single q 1, ?_, fun τ y ↦ ?_⟩
    · simp [hq]
    · simp [Finsupp.sum_single_index, n77_pp_mono, powLog]
  | zero => exact ⟨0, rfl, fun τ y ↦ by simp⟩
  | add K₁ K₂ _ _ h₁ h₂ =>
    obtain ⟨β₁, e₁, r₁⟩ := h₁
    obtain ⟨β₂, e₂, r₂⟩ := h₂
    refine ⟨β₁ + β₂, by simp [e₁, e₂], fun τ y ↦ ?_⟩
    rw [Pi.add_apply, Pi.add_apply, r₁, r₂,
      Finsupp.sum_add_index' (fun _ ↦ zero_mul _) (fun _ _ _ ↦ add_mul _ _ _)]
  | smul a K _ h =>
    obtain ⟨β, e, r⟩ := h
    refine ⟨a • β, by simp [e], fun τ y ↦ ?_⟩
    rw [Pi.smul_apply, Pi.smul_apply, smul_eq_mul, r,
      Finsupp.sum_smul_index' (fun _ ↦ zero_mul _), Finsupp.mul_sum]
    simp only [smul_eq_mul, mul_assoc]

/-- A constant plus a power-log sum without constant term is not exponentially small unless the
constant vanishes. -/
lemma n77_pp_const_zero {c : ℂ} {p : ℂ → ℝ → ℂ} (hp : p ∈ n77_pp_SpanP1) {C δ : ℝ} (hδ : 0 < δ)
    (h : ∀ᶠ y in atTop, ‖c + p 0 y‖ ≤ C * Real.exp (-(δ * y))) : c = 0 := by
  obtain ⟨β, hβ0, hβ⟩ := n77_pp_spanP1_rep hp
  set γ := β + Finsupp.single (0, 0) c
  have hγ : ∀ y, c + p 0 y = ∑ q ∈ γ.support, γ q * (powLog q y : ℂ) := by
    intro y
    have : γ.sum (fun q b ↦ b * (powLog q y : ℂ)) = p 0 y + c := by
      simp only [γ]
      rw [Finsupp.sum_add_index' (fun _ ↦ zero_mul _) (fun _ _ _ ↦ add_mul _ _ _),
        Finsupp.sum_single_index (zero_mul _), ← hβ 0 y]
      simp [powLog]
    rw [Finsupp.sum] at this
    rw [this, add_comm]
  have h0 := powLog_coeff_zero γ.support γ hδ (by simpa only [hγ] using h)
  by_contra hc
  have hγ0 : γ (0, 0) = c := by simp [γ, hβ0]
  have hmem : (0, 0) ∈ γ.support := by rw [Finsupp.mem_support_iff, hγ0]; exact hc
  exact hc (hγ0 ▸ h0 _ hmem)

/-! ### Fourier coefficients with a character -/

/-- `e^{−2πiκw/h}`. -/
def n77_pp_tw (hp κ : ℝ) (w : ℂ) : ℂ := cexp (-2 * π * I * κ * w / hp)

/-- The Fourier coefficient `(1/h) ∫_0^h G(x + iy) e^{−2πi(N+κ)(x+iy)/h} dx`. -/
def n77_pp_coef (hp κ : ℝ) (G : ℂ → ℂ) (y : ℝ) (N : ℤ) : ℂ :=
  stripFourierCoeff hp (fun w ↦ G w * n77_pp_tw hp κ w) y N

lemma n77_pp_tw_diff (hp κ : ℝ) : Differentiable ℂ (n77_pp_tw hp κ) := by
  unfold n77_pp_tw; fun_prop

lemma n77_pp_tw_per {hp : ℝ} (hp0 : 0 < hp) (κ : ℝ) (w : ℂ) :
    cexp (2 * π * I * κ) * n77_pp_tw hp κ (w + hp) = n77_pp_tw hp κ w := by
  have : (hp : ℂ) ≠ 0 := by exact_mod_cast hp0.ne'
  simp only [n77_pp_tw, ← Complex.exp_add]
  congr 1
  field_simp
  ring

lemma n77_pp_twist_per {hp : ℝ} (hp0 : 0 < hp) {κ : ℝ} {G : ℂ → ℂ} {w : ℂ}
    (h : G (w + hp) = cexp (2 * π * I * κ) * G w) :
    G (w + hp) * n77_pp_tw hp κ (w + hp) = G w * n77_pp_tw hp κ w := by
  rw [h, mul_assoc, mul_comm (G w), ← mul_assoc, n77_pp_tw_per hp0, mul_comm]

lemma n77_pp_tw_norm {hp : ℝ} (κ t y : ℝ) :
    ‖n77_pp_tw hp κ (t + y * I)‖ = Real.exp (2 * π * κ * y / hp) := by
  rw [n77_pp_tw, Complex.norm_exp]
  congr 1
  have : (-2 * π * I * κ * (t + y * I) / hp : ℂ) =
      ((2 * π * κ * y / hp : ℝ) : ℂ) + ((-2 * π * κ * t / hp : ℝ) : ℂ) * I := by
    push_cast; ring_nf; rw [I_sq]; ring
  rw [this, add_re, ofReal_re, re_ofReal_mul, I_re, mul_zero, add_zero]

lemma n77_pp_tw_inv (hp κ : ℝ) (w : ℂ) :
    n77_pp_tw hp κ w * cexp (2 * π * I * κ * w / hp) = 1 := by
  rw [n77_pp_tw, ← Complex.exp_add, ← Complex.exp_zero]
  congr 1
  ring

lemma n77_pp_line_cont {g : ℂ → ℂ} {S : Set ℂ} (hS : IsOpen S) (hg : DifferentiableOn ℂ g S)
    {y : ℝ} (hy : ∀ t : ℝ, (t : ℂ) + y * I ∈ S) : Continuous fun t : ℝ ↦ g (t + y * I) := by
  refine continuous_iff_continuousAt.2 fun t ↦ ?_
  exact (hg.continuousOn.continuousAt (hS.mem_nhds (hy t))).comp
    (f := fun s : ℝ ↦ (s : ℂ) + y * I) (by fun_prop)

lemma n77_pp_line_mem {y : ℝ} (hy : 0 < y) (t : ℝ) : (t : ℂ) + y * I ∈ {τ : ℂ | 0 < τ.im} := by
  simpa using hy

lemma n77_pp_line_memU {y s : ℝ} (hy : 0 < y) (hs : y < 2 * s) (t : ℝ) :
    (t : ℂ) + y * I ∈ n77_pp_U s := by
  simp only [n77_pp_U, mem_ofPred_eq, add_im, ofReal_im, mul_im, ofReal_re, I_im, mul_one,
    I_re, mul_zero, add_zero, zero_add]
  exact ⟨hy, hs⟩

lemma n77_pp_common_pos {M : ℕ} (c : Fin M → ℝ) (hc : ∀ i, 0 < c i) :
    ∃ c₀ : ℝ, 0 < c₀ ∧ ∀ i, c₀ ≤ c i := by
  rcases Nat.eq_zero_or_pos M with rfl | hM
  · exact ⟨1, one_pos, fun i ↦ i.elim0⟩
  · obtain ⟨i₀, -, hi⟩ := Finset.univ.exists_min_image c ⟨⟨0, hM⟩, Finset.mem_univ _⟩
    exact ⟨c i₀, hc i₀, fun i ↦ hi i (Finset.mem_univ _)⟩

/-- The coefficients of a holomorphic function on `ℍ` with character `e^{2πiκ}` do not depend
on the height. -/
lemma n77_pp_coef_height {hp κ : ℝ} (hp0 : 0 < hp) {f : ℂ → ℂ}
    (hf : DifferentiableOn ℂ f {τ | 0 < τ.im})
    (hfp : ∀ τ : ℂ, 0 < τ.im → f (τ + hp) = cexp (2 * π * I * κ) * f τ) (N : ℤ) {y : ℝ}
    (hy : 0 < y) : n77_pp_coef hp κ f y N = n77_pp_coef hp κ f 1 N := by
  refine stripFourierCoeff_eq (a := 0) (b := max y 1 + 1) hp0 ?_ ?_ N
    ⟨hy, by linarith [le_max_left y 1]⟩ ⟨one_pos, by linarith [le_max_right y 1]⟩
  · exact (hf.mono (s := {w : ℂ | 0 < w.im ∧ w.im < max y 1 + 1}) fun w hw ↦ hw.1).mul
      (n77_pp_tw_diff hp κ).differentiableOn
  · exact fun w h1 _ ↦ n77_pp_twist_per hp0 (hfp w h1)

/-- The Fourier expansion `f(τ) = Σ_N a(N) e^{2πi(N+κ)τ/h}`. -/
lemma n77_pp_hasSum {hp κ : ℝ} (hp0 : 0 < hp) {f : ℂ → ℂ}
    (hf : DifferentiableOn ℂ f {τ | 0 < τ.im})
    (hfp : ∀ τ : ℂ, 0 < τ.im → f (τ + hp) = cexp (2 * π * I * κ) * f τ) {τ : ℂ}
    (hτ : 0 < τ.im) :
    HasSum (fun N : ℤ ↦ n77_pp_coef hp κ f 1 N * cexp (2 * π * I * (N + κ) * τ / hp)) (f τ) := by
  have h := (hasSum_stripFourier (a := 0) (b := max τ.im 1 + 1) hp0
    ((hf.mono (s := {w : ℂ | 0 < w.im ∧ w.im < max τ.im 1 + 1}) fun w hw ↦ hw.1).mul
      (n77_pp_tw_diff hp κ).differentiableOn)
    (fun w h1 _ ↦ n77_pp_twist_per hp0 (hfp w h1))
    ⟨one_pos, by linarith [le_max_right τ.im 1]⟩
    ⟨hτ, by linarith [le_max_left τ.im 1]⟩).mul_right (cexp (2 * π * I * κ * τ / hp))
  convert h using 1
  · funext N
    rw [n77_pp_coef, mul_assoc (stripFourierCoeff _ _ _ _), ← Complex.exp_add]
    congr 2
    ring
  · rw [Pi.mul_apply, mul_assoc, n77_pp_tw_inv, mul_one]

/-! ### Decompositions -/

/-- The lift `f(τ) + Σ_ν h_ν(τ) K_ν(τ; t)`. -/
def n77_pp_Lift (f : ℂ → ℂ) {M : ℕ} (hh : Fin M → ℂ → ℂ) (K : Fin M → ℂ → ℝ → ℂ) (t : ℝ) :
    ℂ → ℂ :=
  fun τ ↦ f τ + ∑ i, hh i τ * K i τ t

/-- A decomposition of `F` as in Lemma P371 (i), with period `h` and character `e^{2πiκ}`:
`f`, `h_ν` holomorphic on `ℍ`, kernels `K_ν` without the constant monomial, `f` and the lift
periodic with the character, `F(τ) = f(τ) + Σ_ν h_ν(τ) K_ν(τ; Im τ)`. -/
def n77_pp_PerDec (hp κ : ℝ) (F f : ℂ → ℂ) : Prop :=
  DifferentiableOn ℂ f {τ | 0 < τ.im} ∧
  (∀ τ : ℂ, 0 < τ.im → f (τ + hp) = cexp (2 * π * I * κ) * f τ) ∧
  ∃ (M : ℕ) (hh : Fin M → ℂ → ℂ) (K : Fin M → ℂ → ℝ → ℂ),
    (∀ i, DifferentiableOn ℂ (hh i) {τ | 0 < τ.im}) ∧ (∀ i, K i ∈ n77_pp_Ker1) ∧
    (∀ t : ℝ, ∀ τ ∈ n77_pp_U t,
      n77_pp_Lift f hh K t (τ + hp) = cexp (2 * π * I * κ) * n77_pp_Lift f hh K t τ) ∧
    ∀ τ : ℂ, 0 < τ.im → F τ = n77_pp_Lift f hh K τ.im τ

/-- The coefficient at height `1` of `h(τ) K(τ; y)` for a good kernel `K` of rate `c` is
`O(e^{−cy})`. -/
lemma n77_pp_Eterm_bound {hp κ c : ℝ} (hp0 : 0 < hp) (hc : 0 < c) {Ke : ℂ → ℝ → ℂ}
    (hKe : n77_pp_Good c Ke) {g : ℂ → ℂ} (hg : DifferentiableOn ℂ g {τ | 0 < τ.im}) (N : ℤ) :
    ∃ D : ℝ, ∀ y : ℝ, 1 ≤ y →
      ‖n77_pp_coef hp κ (fun w ↦ g w * Ke w y) 1 N‖ ≤ D * Real.exp (-(c * y)) := by
  obtain ⟨-, -, A, hA, hb⟩ := hKe
  obtain ⟨C, hC, hbC⟩ := hb 1 one_pos
  have hgc := n77_pp_line_cont n77_pp_upper_open hg (n77_pp_line_mem one_pos)
  obtain ⟨H₀, hH₀⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := hp)).exists_bound_of_continuousOn
    hgc.continuousOn
  set H := max H₀ 0
  obtain ⟨Kb, hKb, hKbb⟩ := n77_pp_rpow_exp_le hA hc
  set E := Real.exp (2 * π * κ * 1 / hp)
  refine ⟨H * C * 2 * Real.exp c * Kb * E * Real.exp (2 * π * N * 1 / hp), fun y hy ↦ ?_⟩
  have hy0 : 0 < y := by linarith
  have hB : ∀ t ∈ Icc 0 hp, ‖g (t + (1 : ℝ) * I) * Ke (t + (1 : ℝ) * I) y *
      n77_pp_tw hp κ (t + (1 : ℝ) * I)‖ ≤
        H * C * 2 * Real.exp c * Kb * E * Real.exp (-(c * y)) := by
    intro t ht
    have him : ((t : ℂ) + (1 : ℝ) * I).im = 1 := by simp
    have hK := hbC (t + (1 : ℝ) * I) y (by rw [him]; exact one_pos) (by rw [him]; linarith)
    rw [him] at hK
    have hgb : ‖g (t + (1 : ℝ) * I)‖ ≤ H := (hH₀ t ht).trans (le_max_left _ _)
    have hA1 : y ^ (-A) ≤ y ^ A := by
      have h1 : y ^ (-A) ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos hy (by linarith)
      have h2 : 1 ≤ y ^ A := Real.one_le_rpow hy hA
      linarith
    have hKb' : y ^ A * Real.exp (-(c * y)) ≤ Kb := hKbb y hy0
    have hexp : Real.exp (-(c * (2 * y - 1))) = Real.exp c * Real.exp (-(c * y)) *
        Real.exp (-(c * y)) := by
      rw [← Real.exp_add, ← Real.exp_add]; ring_nf
    have hKe' : ‖Ke (t + (1 : ℝ) * I) y‖ ≤ C * 2 * Real.exp c * Kb * Real.exp (-(c * y)) := by
      refine hK.trans ?_
      rw [hexp]
      have hC2 : C * (y ^ A + y ^ (-A)) ≤ C * (2 * y ^ A) := by gcongr; linarith
      calc C * (y ^ A + y ^ (-A)) * (Real.exp c * Real.exp (-(c * y)) * Real.exp (-(c * y)))
          ≤ C * (2 * y ^ A) * (Real.exp c * Real.exp (-(c * y)) * Real.exp (-(c * y))) := by
            gcongr
        _ = C * 2 * Real.exp c * (y ^ A * Real.exp (-(c * y))) * Real.exp (-(c * y)) := by ring
        _ ≤ C * 2 * Real.exp c * Kb * Real.exp (-(c * y)) := by gcongr
    rw [norm_mul, norm_mul, n77_pp_tw_norm]
    have hH0 : 0 ≤ H := le_max_right _ _
    calc ‖g (t + (1 : ℝ) * I)‖ * ‖Ke (t + (1 : ℝ) * I) y‖ * E
        ≤ H * (C * 2 * Real.exp c * Kb * Real.exp (-(c * y))) * E := by gcongr
      _ = H * C * 2 * Real.exp c * Kb * E * Real.exp (-(c * y)) := by ring
  have := stripFourierCoeff_norm_le (g := fun w ↦ g w * Ke w y * n77_pp_tw hp κ w) hp0 hB N
  refine this.trans (le_of_eq ?_)
  ring

/-- **The expansion of the Fourier coefficients.** -/
theorem n77_pp_expansion {hp κ : ℝ} (hp0 : 0 < hp) {F f : ℂ → ℂ} (hD : n77_pp_PerDec hp κ F f)
    (N : ℤ) : ∃ p ∈ n77_pp_SpanP1, ∃ C δ : ℝ, 0 < δ ∧ ∀ y : ℝ, 1 ≤ y →
      ‖n77_pp_coef hp κ F y N - n77_pp_coef hp κ f 1 N - p 0 y‖ ≤ C * Real.exp (-(δ * y)) := by
  obtain ⟨hf, -, M, hh, K, hhd, hK, hper, hF⟩ := hD
  have hsplit : ∀ i, ∃ Kp ∈ n77_pp_SpanP1, ∃ Ke ∈ n77_pp_SpanE, K i = Kp + Ke := fun i ↦ by
    obtain ⟨Kp, hKp, Ke, hKe, e⟩ := Submodule.mem_sup.1 (hK i)
    exact ⟨Kp, hKp, Ke, hKe, e.symm⟩
  choose Kp hKp Ke hKe hKs using hsplit
  have hgood : ∀ i, ∃ c : ℝ, 0 < c ∧ n77_pp_Good c (Ke i) := fun i ↦ n77_pp_spanE_good (hKe i)
  choose c hc hcg using hgood
  obtain ⟨c₀, hc₀, hc₀le⟩ := n77_pp_common_pos c hc
  have hb : ∀ i, ∃ D : ℝ, ∀ y : ℝ, 1 ≤ y →
      ‖n77_pp_coef hp κ (fun w ↦ hh i w * Ke i w y) 1 N‖ ≤ D * Real.exp (-(c₀ * y)) :=
    fun i ↦ n77_pp_Eterm_bound hp0 hc₀ (n77_pp_good_mono (hc₀le i) (hcg i)) (hhd i) N
  choose D hD using hb
  refine ⟨∑ i, n77_pp_coef hp κ (hh i) 1 N • Kp i,
    Submodule.sum_mem _ fun i _ ↦ Submodule.smul_mem _ _ (hKp i), ∑ i, D i, c₀, hc₀,
    fun y hy ↦ ?_⟩
  have hy0 : 0 < y := by linarith
  set L := n77_pp_Lift f hh K y
  -- the coefficients of `F` at height `y` are those of the lift
  have e1 : n77_pp_coef hp κ F y N = n77_pp_coef hp κ L y N := by
    refine stripFourierCoeff_congr (fun t ↦ ?_) N
    have him : ((t : ℂ) + y * I).im = y := by simp
    rw [hF _ (by rw [him]; exact hy0), him]
  -- the lift is holomorphic on `U_y`
  have hKd : ∀ i, DifferentiableOn ℂ (fun τ ↦ K i τ y) (n77_pp_U y) := fun i ↦
    (n77_pp_Ker_good (n77_pp_Ker1_le (hK i))).2.1 y
  have hUH : n77_pp_U y ⊆ {τ : ℂ | 0 < τ.im} := fun τ hτ ↦ hτ.1
  have hLd : DifferentiableOn ℂ L (n77_pp_U y) := by
    refine (hf.mono hUH).add ?_
    exact DifferentiableOn.fun_sum fun i _ ↦ ((hhd i).mono hUH).mul (hKd i)
  -- height independence in the strip
  have e2 : n77_pp_coef hp κ L y N = n77_pp_coef hp κ L 1 N := by
    refine stripFourierCoeff_eq (a := 0) (b := 2 * y) hp0
      (hLd.mul (n77_pp_tw_diff hp κ).differentiableOn) ?_ N ⟨hy0, by linarith⟩
      ⟨one_pos, by linarith⟩
    exact fun w h1 h2 ↦ n77_pp_twist_per hp0 (hper y w ⟨h1, h2⟩)
  -- at height `1`
  have hc1 : ∀ g : ℂ → ℂ, DifferentiableOn ℂ g {τ | 0 < τ.im} →
      Continuous fun t : ℝ ↦ g (t + (1 : ℝ) * I) := fun g hg ↦
    n77_pp_line_cont n77_pp_upper_open hg (n77_pp_line_mem one_pos)
  have hcU : ∀ g : ℂ → ℂ, DifferentiableOn ℂ g (n77_pp_U y) →
      Continuous fun t : ℝ ↦ g (t + (1 : ℝ) * I) := fun g hg ↦
    n77_pp_line_cont (n77_pp_U_open y) hg (n77_pp_line_memU one_pos (by linarith))
  have htw := (n77_pp_tw_diff hp κ).differentiableOn (s := n77_pp_U y)
  have htw' := (n77_pp_tw_diff hp κ).differentiableOn (s := {τ : ℂ | 0 < τ.im})
  have hKed : ∀ i, DifferentiableOn ℂ (fun τ ↦ Ke i τ y) (n77_pp_U y) := fun i ↦
    (hcg i).2.1 y
  have e3 : n77_pp_coef hp κ L 1 N = n77_pp_coef hp κ f 1 N + ∑ i,
      (n77_pp_coef hp κ (hh i) 1 N * Kp i 0 y +
        n77_pp_coef hp κ (fun w ↦ hh i w * Ke i w y) 1 N) := by
    have hcongr : ∀ t : ℝ, L (t + (1 : ℝ) * I) * n77_pp_tw hp κ (t + (1 : ℝ) * I) =
        f (t + (1 : ℝ) * I) * n77_pp_tw hp κ (t + (1 : ℝ) * I) +
        ∑ i, (Kp i 0 y * (hh i (t + (1 : ℝ) * I) * n77_pp_tw hp κ (t + (1 : ℝ) * I)) +
          hh i (t + (1 : ℝ) * I) * Ke i (t + (1 : ℝ) * I) y *
            n77_pp_tw hp κ (t + (1 : ℝ) * I)) := by
      intro t
      simp only [L, n77_pp_Lift, hKs, Pi.add_apply, add_mul, Finset.sum_mul]
      congr 1
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [n77_pp_spanP_const (n77_pp_spanP1_le (hKp i)) _ 0]
      ring
    rw [n77_pp_coef, stripFourierCoeff_congr (f₂ := fun w ↦ f w * n77_pp_tw hp κ w +
      ∑ i, (Kp i 0 y * (hh i w * n77_pp_tw hp κ w) + hh i w * Ke i w y * n77_pp_tw hp κ w))
      hcongr N]
    have hA : Continuous fun t : ℝ ↦ f (t + (1 : ℝ) * I) * n77_pp_tw hp κ (t + (1 : ℝ) * I) :=
      hc1 _ (hf.mul htw')
    have hBi : ∀ i, Continuous fun t : ℝ ↦
        Kp i 0 y * (hh i (t + (1 : ℝ) * I) * n77_pp_tw hp κ (t + (1 : ℝ) * I)) := fun i ↦
      continuous_const.mul (hc1 _ ((hhd i).mul htw'))
    have hCi : ∀ i, Continuous fun t : ℝ ↦
        hh i (t + (1 : ℝ) * I) * Ke i (t + (1 : ℝ) * I) y *
          n77_pp_tw hp κ (t + (1 : ℝ) * I) := fun i ↦
      hcU (fun w ↦ hh i w * Ke i w y * n77_pp_tw hp κ w)
        ((((hhd i).mono hUH).mul (hKed i)).mul htw)
    rw [stripFourierCoeff_add hA (continuous_finsetSum _ fun i _ ↦ (hBi i).add (hCi i)),
      stripFourierCoeff_sum _ (fun i _ ↦ (hBi i).add (hCi i))]
    congr 1
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [stripFourierCoeff_add (hBi i) (hCi i), stripFourierCoeff_const_mul]
    simp only [n77_pp_coef]
    ring
  rw [e1, e2, e3]
  have hp0y : (∑ i, n77_pp_coef hp κ (hh i) 1 N • Kp i) 0 y =
      ∑ i, n77_pp_coef hp κ (hh i) 1 N * Kp i 0 y := by
    simp [Finset.sum_apply, Pi.smul_apply]
  rw [hp0y, Finset.sum_add_distrib]
  rw [show ∀ a b c : ℂ, a + (b + c) - a - b = c from fun a b c ↦ by ring, Finset.sum_mul]
  exact (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ ↦ hD i y hy)

lemma n77_pp_exp_add_le {C₁ C₂ δ₁ δ₂ y : ℝ} (hy : 0 ≤ y) :
    C₁ * Real.exp (-(δ₁ * y)) + C₂ * Real.exp (-(δ₂ * y)) ≤
      (|C₁| + |C₂|) * Real.exp (-(min δ₁ δ₂ * y)) := by
  have h1 : Real.exp (-(δ₁ * y)) ≤ Real.exp (-(min δ₁ δ₂ * y)) := by
    gcongr; exact min_le_left _ _
  have h2 : Real.exp (-(δ₂ * y)) ≤ Real.exp (-(min δ₁ δ₂ * y)) := by
    gcongr; exact min_le_right _ _
  have e1 : C₁ * Real.exp (-(δ₁ * y)) ≤ |C₁| * Real.exp (-(min δ₁ δ₂ * y)) :=
    (mul_le_mul_of_nonneg_right (le_abs_self _) (Real.exp_pos _).le).trans
      (mul_le_mul_of_nonneg_left h1 (abs_nonneg _))
  have e2 : C₂ * Real.exp (-(δ₂ * y)) ≤ |C₂| * Real.exp (-(min δ₁ δ₂ * y)) :=
    (mul_le_mul_of_nonneg_right (le_abs_self _) (Real.exp_pos _).le).trans
      (mul_le_mul_of_nonneg_left h2 (abs_nonneg _))
  linarith

/-- **Lemma P371 (ii)** (v274). Let `F(τ) = f(τ) + Σ_ν h_ν(τ) K_ν(τ; y)` be a decomposition as in
Lemma P371 (i) (`n77_pp_PerDec`: period `h > 0`, character `e^{2πiκ}`), and let
`c_N(y) = (1/h) ∫_0^h F(x + iy) e^{−2πi(N+κ)(x+iy)/h} dx`. Then for every `N ∈ ℤ` there are a
power-log sum `P_N(y) = Σ c_{N,α,m} y^α (log y)^m` over finitely many `(α, m) ≠ (0, 0)`, `C`
and `δ > 0` with `c_N(y) = a(N) + P_N(y) + O(e^{−δy})` for `y ≥ 1`, where `a(N)` are the Fourier
coefficients of `f` (the same at every height); `f(τ) = Σ_N a(N) e^{2πi(N+κ)τ/h}`; the constant
`a(N)` in any such expansion is unique, so `f` depends only on `F`: any other decomposition
`F = f' + Σ h'_μ K'_μ` with the same period and character has `f' = f`; and if
`|F(τ)| ≤ C e^{D Im τ}` for `Im τ ≥ y₀`, then `a(N) = 0` for all sufficiently negative `N`.

Scope: the decompositions are assumed to have the properties stated in Lemma P371 (i)
(periodicity of `f` and of the lift, kernels in the span of the type (E) kernels and of the
monomials `t^α (log t)^m` with `(α, m) ≠ (0, 0)`); their existence is `n77_pp_lemmaP371i`
without the periodicity and with the constant monomial allowed.

[formalises: v274 Lemma P371 (ii, for decompositions with the properties of (i))] -/
theorem n77_pp_lemmaP371ii {hp κ : ℝ} (hp0 : 0 < hp) {F f : ℂ → ℂ}
    (hD : n77_pp_PerDec hp κ F f) :
    (∀ N : ℤ, ∃ P ∈ n77_pp_SpanP1, ∃ C δ : ℝ, 0 < δ ∧ ∀ y : ℝ, 1 ≤ y →
      ‖n77_pp_coef hp κ F y N - n77_pp_coef hp κ f 1 N - P 0 y‖ ≤ C * Real.exp (-(δ * y))) ∧
    (∀ (N : ℤ) (y : ℝ), 0 < y → n77_pp_coef hp κ f y N = n77_pp_coef hp κ f 1 N) ∧
    (∀ τ : ℂ, 0 < τ.im →
      HasSum (fun N : ℤ ↦ n77_pp_coef hp κ f 1 N * cexp (2 * π * I * (N + κ) * τ / hp))
        (f τ)) ∧
    (∀ (N : ℤ) (a : ℂ), ∀ P ∈ n77_pp_SpanP1, ∀ C δ : ℝ, 0 < δ → (∀ y : ℝ, 1 ≤ y →
      ‖n77_pp_coef hp κ F y N - a - P 0 y‖ ≤ C * Real.exp (-(δ * y))) →
        a = n77_pp_coef hp κ f 1 N) ∧
    (∀ f' : ℂ → ℂ, n77_pp_PerDec hp κ F f' → ∀ τ : ℂ, 0 < τ.im → f' τ = f τ) ∧
    ((∃ C D y₀ : ℝ, ∀ τ : ℂ, 0 < τ.im → y₀ ≤ τ.im → ‖F τ‖ ≤ C * Real.exp (D * τ.im)) →
      ∃ N₀ : ℤ, ∀ N : ℤ, N ≤ N₀ → n77_pp_coef hp κ f 1 N = 0) := by
  obtain ⟨hf, hfp, -⟩ := id hD
  -- uniqueness of the constant term
  have huniq : ∀ (N : ℤ) (a : ℂ), ∀ P ∈ n77_pp_SpanP1, ∀ C δ : ℝ, 0 < δ → (∀ y : ℝ, 1 ≤ y →
      ‖n77_pp_coef hp κ F y N - a - P 0 y‖ ≤ C * Real.exp (-(δ * y))) →
        a = n77_pp_coef hp κ f 1 N := by
    intro N a P hP C δ hδ hb
    obtain ⟨P₀, hP₀, C₀, δ₀, hδ₀, hb₀⟩ := n77_pp_expansion hp0 hD N
    have hdiff : P₀ - P ∈ n77_pp_SpanP1 := Submodule.sub_mem _ hP₀ hP
    have := n77_pp_const_zero (c := n77_pp_coef hp κ f 1 N - a) hdiff
      (lt_min hδ₀ hδ) (C := |C₀| + |C|) ?_
    · exact (sub_eq_zero.1 this).symm
    filter_upwards [eventually_ge_atTop 1] with y hy
    have e : n77_pp_coef hp κ f 1 N - a + (P₀ - P) 0 y =
        (n77_pp_coef hp κ F y N - a - P 0 y) -
          (n77_pp_coef hp κ F y N - n77_pp_coef hp κ f 1 N - P₀ 0 y) := by
      simp only [Pi.sub_apply]; ring
    rw [e]
    refine (norm_sub_le _ _).trans ?_
    have := n77_pp_exp_add_le (C₁ := C₀) (C₂ := C) (δ₁ := δ₀) (δ₂ := δ) (by linarith : (0:ℝ) ≤ y)
    linarith [hb y hy, hb₀ y hy]
  refine ⟨fun N ↦ n77_pp_expansion hp0 hD N, fun N y hy ↦ n77_pp_coef_height hp0 hf hfp N hy,
    fun τ hτ ↦ n77_pp_hasSum hp0 hf hfp hτ, huniq, ?_, ?_⟩
  · intro f' hD' τ hτ
    obtain ⟨hf', hfp', -⟩ := id hD'
    have hcoef : ∀ N, n77_pp_coef hp κ f' 1 N = n77_pp_coef hp κ f 1 N := by
      intro N
      obtain ⟨P, hP, C, δ, hδ, hb⟩ := n77_pp_expansion hp0 hD' N
      exact huniq N _ P hP C δ hδ hb
    have h1 := n77_pp_hasSum hp0 hf' hfp' hτ
    simp only [hcoef] at h1
    exact h1.unique (n77_pp_hasSum hp0 hf hfp hτ)
  · rintro ⟨C, D, y₀, hF⟩
    obtain ⟨N₀, hN₀⟩ : ∃ N₀ : ℤ, D + 2 * π * (N₀ + κ) / hp ≤ -1 := by
      refine ⟨⌊(-1 - D) * hp / (2 * π) - κ⌋, ?_⟩
      have h := Int.floor_le ((-1 - D) * hp / (2 * π) - κ)
      have hpi : 0 < 2 * π := by positivity
      have : 2 * π * ((⌊(-1 - D) * hp / (2 * π) - κ⌋ : ℝ) + κ) / hp ≤ -1 - D := by
        rw [div_le_iff₀ hp0]
        have h' : ((⌊(-1 - D) * hp / (2 * π) - κ⌋ : ℝ) + κ) ≤ (-1 - D) * hp / (2 * π) := by
          linarith
        calc 2 * π * ((⌊(-1 - D) * hp / (2 * π) - κ⌋ : ℝ) + κ)
            ≤ 2 * π * ((-1 - D) * hp / (2 * π)) := by gcongr
          _ = (-1 - D) * hp := by field_simp
      linarith
    refine ⟨N₀, fun N hN ↦ ?_⟩
    obtain ⟨P, hP, C₀, δ₀, hδ₀, hb₀⟩ := n77_pp_expansion hp0 hD N
    have hexpo : D + 2 * π * (N + κ) / hp ≤ -1 := by
      have : (N : ℝ) ≤ N₀ := by exact_mod_cast hN
      have : 2 * π * ((N : ℝ) + κ) / hp ≤ 2 * π * ((N₀ : ℝ) + κ) / hp := by gcongr
      linarith
    -- the coefficient of `F` decays
    have hcF : ∀ y : ℝ, 1 ≤ y → y₀ ≤ y →
        ‖n77_pp_coef hp κ F y N‖ ≤ |C| * Real.exp (-(1 * y)) := by
      intro y hy hy₀
      have hy0 : 0 < y := by linarith
      have hB : ∀ t ∈ Icc 0 hp, ‖F (t + y * I) * n77_pp_tw hp κ (t + y * I)‖ ≤
          |C| * Real.exp (D * y) * Real.exp (2 * π * κ * y / hp) := by
        intro t _
        have him : ((t : ℂ) + y * I).im = y := by simp
        rw [norm_mul, n77_pp_tw_norm]
        have := hF (t + y * I) (by rw [him]; exact hy0) (by rw [him]; exact hy₀)
        rw [him] at this
        gcongr
        exact this.trans (mul_le_mul_of_nonneg_right (le_abs_self _) (Real.exp_pos _).le)
      refine (stripFourierCoeff_norm_le hp0 hB N).trans ?_
      rw [mul_assoc, mul_assoc, ← Real.exp_add, ← Real.exp_add]
      gcongr
      have : D * y + (2 * π * κ * y / hp + 2 * π * N * y / hp) =
          (D + 2 * π * (N + κ) / hp) * y := by field_simp; ring
      rw [this]
      nlinarith
    have hz := n77_pp_const_zero (c := n77_pp_coef hp κ f 1 N) hP (lt_min one_pos hδ₀)
      (C := |(|C|)| + |C₀|) ?_
    · exact hz
    filter_upwards [eventually_ge_atTop (max 1 y₀)] with y hy
    have hy1 : 1 ≤ y := (le_max_left _ _).trans hy
    have hy₀ : y₀ ≤ y := (le_max_right _ _).trans hy
    have e : n77_pp_coef hp κ f 1 N + P 0 y = n77_pp_coef hp κ F y N -
        (n77_pp_coef hp κ F y N - n77_pp_coef hp κ f 1 N - P 0 y) := by ring
    rw [e]
    refine (norm_sub_le _ _).trans ?_
    have := n77_pp_exp_add_le (C₁ := |C|) (C₂ := C₀) (δ₁ := 1) (δ₂ := δ₀)
      (by linarith : (0:ℝ) ≤ y)
    linarith [hcF y hy1 hy₀, hb₀ y hy1]

end MockTheta.N77

end
