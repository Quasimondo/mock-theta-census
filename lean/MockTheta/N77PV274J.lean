module

public import MockTheta.N77PV274I
import Mathlib.Tactic

/-!
# v274 Lemma P371 (i): existence of the canonical decomposition

`n77_pp_P371i_aux`: by induction over the depth, every component `F` of a completed form of
depth `≤ d` (`n77_pp_Comp`) is `F = f + Σ_ν h_ν (K_{P,ν} + K_{E,ν})(τ; Im τ)` with `f`
holomorphic and a canonical holomorphic part (`n77_pp_Can`), `h_ν` holomorphic canonical parts
of depth `≤ d − 1` and `K_{P,ν}`, `K_{E,ν}` in the spans of the monomials and of the type (E)
kernels. `n77_pp_lemmaP371i` (tagged).
-/

@[expose] public section

open Complex Filter Topology Set MeasureTheory Metric
open scoped Real ComplexConjugate Interval

noncomputable section

namespace MockTheta.N77

lemma n77_pp_diffAt_sum {ι : Type*} (s : Finset ι) {F : ι → ℂ → ℂ} {τ : ℂ}
    (h : ∀ i ∈ s, DifferentiableAt ℝ (F i) τ) :
    DifferentiableAt ℝ (fun z ↦ ∑ i ∈ s, F i z) τ := by
  have e : (∑ i ∈ s, F i) = fun z ↦ ∑ i ∈ s, F i z := funext fun z ↦ Finset.sum_apply z s F
  exact e ▸ DifferentiableAt.sum h

lemma n77_pp_upper_open : IsOpen {τ : ℂ | 0 < τ.im} := isOpen_lt continuous_const continuous_im

theorem n77_pp_P371i_aux : ∀ (d : ℕ) (F : ℂ → ℂ), n77_pp_Comp d F →
    ∃ f : ℂ → ℂ, n77_pp_Can d f ∧ DifferentiableOn ℂ f {τ | 0 < τ.im} ∧
    ∃ (M : ℕ) (h : Fin M → ℂ → ℂ) (Kp Ke : Fin M → ℂ → ℝ → ℂ),
      (∀ i, n77_pp_Can (d - 1) (h i) ∧ DifferentiableOn ℂ (h i) {τ | 0 < τ.im}) ∧
      (∀ i, Kp i ∈ n77_pp_SpanP ∧ Ke i ∈ n77_pp_SpanE) ∧
      ∀ τ : ℂ, 0 < τ.im → F τ = f τ + ∑ i, h i τ * (Kp i + Ke i) τ τ.im := by
  intro d F hF
  induction hF with
  | zero hd hg =>
    exact ⟨_, .zero (.zero hd hg), hd, 0, fun i ↦ i.elim0, fun i ↦ i.elim0, fun i ↦ i.elim0,
      fun i ↦ i.elim0, fun i ↦ i.elim0, fun τ _ ↦ by simp⟩
  | @lift d F _ ih =>
    obtain ⟨f, hf, hfd, M, h, Kp, Ke, hh, hK, hdec⟩ := ih
    refine ⟨f, hf.lift, hfd, M, h, Kp, Ke, fun i ↦ ⟨?_, (hh i).2⟩, hK, hdec⟩
    rcases Nat.eq_zero_or_pos d with rfl | hd
    · exact (hh i).1
    · have := (hh i).1.lift
      rwa [Nat.sub_add_cancel hd] at this
  | @step d N F k ℓ r g H hdF hgF hgm hH hdbar ih =>
    choose fj hfj hfjd M h Kp Ke hh hK hHdec using ih
    have hc : ∀ j, ∃ a : ℂ, n77_pp_Cusp0 (fun z ↦ g j z - a) := fun j ↦ by
      obtain ⟨a, ha⟩ := n77_pp_const_term (hgm j)
      exact ⟨a, g j, r j, a, hgm j, ha, fun z ↦ rfl⟩
    choose a ha using hc
    let hh' : ∀ j, Fin (M j + 1) → ℂ → ℂ := fun j ↦ Fin.cons (fj j) (h j)
    let KP' : ∀ j, Fin (M j + 1) → ℂ → ℝ → ℂ := fun j ↦ Fin.cons (n77_pp_mono 0 0) (Kp j)
    let KE' : ∀ j, Fin (M j + 1) → ℂ → ℝ → ℂ := fun j ↦ Fin.cons 0 (Ke j)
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
    have hh'p : ∀ j i, n77_pp_Can d (hh' j i) ∧ DifferentiableOn ℂ (hh' j i) {τ | 0 < τ.im} := by
      intro j i
      refine Fin.cases ?_ (fun i ↦ ?_) i
      · exact ⟨by simpa [hh'] using hfj j, by simpa [hh'] using hfjd j⟩
      · have h1 := hh j i
        refine ⟨?_, by simpa [hh'] using h1.2⟩
        simp only [hh', Fin.cons_succ]
        rcases Nat.eq_zero_or_pos d with rfl | hd
        · exact h1.1
        · have := h1.1.lift
          rwa [Nat.sub_add_cancel hd] at this
    set ι := Σ j : Fin N, Fin (M j + 1)
    have hstep : ∀ x : ι, ∃ Kp' ∈ n77_pp_SpanP, ∃ Ke' ∈ n77_pp_SpanE, ∀ τ₀ : ℂ, 0 < τ₀.im →
        DifferentiableAt ℝ (fun τ ↦ (Kp' + Ke') τ τ.im) τ₀ ∧
        n77_pp_dbar (fun τ ↦ (Kp' + Ke') τ τ.im) τ₀ =
          ((τ₀.im ^ (-ℓ x.1) : ℝ) : ℂ) * conj (a x.1 + (g x.1 τ₀ - a x.1)) *
            (KP' x.1 x.2 + KE' x.1 x.2) τ₀ τ₀.im := fun x ↦
      n77_pp_shadow_step (ha x.1) (a x.1) (ℓ x.1) (hKP' x.1 x.2).1 (hKP' x.1 x.2).2
    choose Kp2 hKp2 Ke2 hKe2 hd2 using hstep
    set hx : ι → ℂ → ℂ := fun x ↦ hh' x.1 x.2
    set f : ℂ → ℂ := fun τ ↦ F τ - ∑ x, hx x τ * (Kp2 x + Ke2 x) τ τ.im
    have hhol : ∀ x (τ₀ : ℂ), 0 < τ₀.im → DifferentiableAt ℂ (hx x) τ₀ := fun x τ₀ h0 ↦
      (hh'p x.1 x.2).2.differentiableAt (n77_pp_upper_open.mem_nhds h0)
    have hfd : DifferentiableOn ℂ f {τ | 0 < τ.im} := by
      intro τ₀ h0
      have hdx : ∀ x, DifferentiableAt ℝ (fun τ ↦ hx x τ * (Kp2 x + Ke2 x) τ τ.im) τ₀ :=
        fun x ↦ ((hhol x τ₀ h0).restrictScalars ℝ).mul (hd2 x τ₀ h0).1
      have hsum := n77_pp_diffAt_sum Finset.univ (fun x _ ↦ hdx x)
      have hdf : DifferentiableAt ℝ f τ₀ := (hdF τ₀ h0).sub hsum
      have hdb : n77_pp_dbar f τ₀ = 0 := by
        simp only [f]
        rw [n77_pp_dbar_sub (hdF τ₀ h0) hsum, n77_pp_dbar_sum Finset.univ (fun x _ ↦ hdx x),
          hdbar τ₀ h0]
        have e1 : ∀ x : ι, n77_pp_dbar (fun τ ↦ hx x τ * (Kp2 x + Ke2 x) τ τ.im) τ₀ =
            hx x τ₀ * (((τ₀.im ^ (-ℓ x.1) : ℝ) : ℂ) * conj (g x.1 τ₀) *
              (KP' x.1 x.2 + KE' x.1 x.2) τ₀ τ₀.im) := fun x ↦ by
          rw [n77_pp_dbar_mul_holo (hhol x τ₀ h0) (hd2 x τ₀ h0).1, (hd2 x τ₀ h0).2,
            add_sub_cancel]
        simp only [e1]
        rw [Fintype.sum_sigma, ← Finset.sum_sub_distrib]
        refine Finset.sum_eq_zero fun j _ ↦ ?_
        rw [hexp j τ₀ h0, Finset.mul_sum, ← Finset.sum_sub_distrib]
        refine Finset.sum_eq_zero fun i _ ↦ ?_
        simp only [hx]
        ring
      exact (n77_pp_hol_of_dbar hdf hdb).differentiableWithinAt
    -- reindex over `Fin`
    set e := Fintype.equivFin ι
    have hsumE : ∀ τ : ℂ, ∑ i : Fin (Fintype.card ι),
        hx (e.symm i) τ * (Kp2 (e.symm i) + Ke2 (e.symm i)) τ τ.im =
        ∑ x, hx x τ * (Kp2 x + Ke2 x) τ τ.im := fun τ ↦
      e.symm.sum_comp (fun x ↦ hx x τ * (Kp2 x + Ke2 x) τ τ.im)
    have hFdec : ∀ τ : ℂ, 0 < τ.im → F τ = f τ + ∑ i : Fin (Fintype.card ι),
        hx (e.symm i) τ * (Kp2 (e.symm i) + Ke2 (e.symm i)) τ τ.im := fun τ _ ↦ by
      rw [hsumE]; simp only [f]; ring
    have hComp : n77_pp_Comp (d + 1) F := .step ℓ r g H hdF hgF hgm hH hdbar
    have hCan : n77_pp_Can (d + 1) f :=
      .step (fun i ↦ hx (e.symm i)) (fun i ↦ Kp2 (e.symm i) + Ke2 (e.symm i)) hComp hfd
        (fun i ↦ (hh'p _ _).1)
        (fun i ↦ Submodule.add_mem _ (n77_pp_spanP_le (hKp2 _)) (n77_pp_spanE_le (hKe2 _)))
        hFdec
    exact ⟨f, hCan, hfd, Fintype.card ι, fun i ↦ hx (e.symm i), fun i ↦ Kp2 (e.symm i),
      fun i ↦ Ke2 (e.symm i), fun i ↦ hh'p _ _, fun i ↦ ⟨hKp2 _, hKe2 _⟩, hFdec⟩

/-- **Lemma P371 (i)** (v274). Every component `F` of a completed mock modular form of depth
`≤ d` admits a decomposition `F(τ) = f_can(τ) + g_can(τ; y)` with `f_can` holomorphic on `ℍ`
(a canonical holomorphic part, `n77_pp_Can d`) and
`g_can(τ; t) = Σ_ν h_ν(τ) K_ν(τ; t)`, where each `K_ν` is a kernel and each `h_ν` is a
holomorphic canonical holomorphic part of depth `≤ d − 1`; the lift
`f_can(τ) + g_can(τ; t)` is holomorphic in `τ ∈ U_t = {0 < Im τ < 2t}`.

Scope: completed forms are `n77_pp_Comp` (see `n77_pp_theorem305a`; condition (1) is not used,
so the periodicity `f_can(τ + h) = e^{2πiκ} f_can(τ)` is not stated); the kernels `K_ν` lie in
`n77_pp_Ker` (the span of the monomials and the type (E) kernels, which contains `𝒦_+^d`), each
written as `K_{P,ν} + K_{E,ν}` with `K_{P,ν}` in the span of the monomials and `K_{E,ν}` in the
span of the type (E) kernels; for `d = 0` there are no terms.

[formalises: v274 Lemma P371 (i, without the periodicity of f_can)] -/
theorem n77_pp_lemmaP371i (d : ℕ) (F : ℂ → ℂ) (hF : n77_pp_Comp d F) :
    ∃ f : ℂ → ℂ, DifferentiableOn ℂ f {τ | 0 < τ.im} ∧ n77_pp_Can d f ∧
    ∃ (M : ℕ) (h : Fin M → ℂ → ℂ) (K : Fin M → ℂ → ℝ → ℂ),
      (∀ i, n77_pp_Can (d - 1) (h i) ∧ DifferentiableOn ℂ (h i) {τ | 0 < τ.im}) ∧
      (∀ i, K i ∈ n77_pp_Ker) ∧ (d = 0 → M = 0) ∧
      (∀ t : ℝ, DifferentiableOn ℂ (fun τ ↦ f τ + ∑ i, h i τ * K i τ t) (n77_pp_U t)) ∧
      ∀ τ : ℂ, 0 < τ.im → F τ = f τ + ∑ i, h i τ * K i τ τ.im := by
  rcases Nat.eq_zero_or_pos d with rfl | hd
  · -- depth `0`: `F` itself is holomorphic
    have hF0 : DifferentiableOn ℂ F {τ | 0 < τ.im} := by
      obtain ⟨f, -, hfd, M, h, Kp, Ke, -, -, -⟩ := n77_pp_P371i_aux 0 F hF
      clear f hfd M h Kp Ke
      -- a depth `0` form is holomorphic
      have key : ∀ d (G : ℂ → ℂ), n77_pp_Comp d G → d = 0 →
          DifferentiableOn ℂ G {τ | 0 < τ.im} := by
        intro d G hG
        induction hG with
        | zero hd _ => exact fun _ ↦ hd
        | lift _ _ => exact fun h ↦ absurd h (Nat.succ_ne_zero _)
        | step _ _ _ _ _ _ _ _ _ _ => exact fun h ↦ absurd h (Nat.succ_ne_zero _)
      exact key 0 F hF rfl
    refine ⟨F, hF0, .zero hF, 0, fun i ↦ i.elim0, fun i ↦ i.elim0, fun i ↦ i.elim0,
      fun i ↦ i.elim0, fun _ ↦ rfl, fun t ↦ ?_, fun τ _ ↦ by simp⟩
    simpa using hF0.mono (fun τ (hτ : τ ∈ n77_pp_U t) ↦ hτ.1)
  · obtain ⟨f, hf, hfd, M, h, Kp, Ke, hh, hK, hdec⟩ := n77_pp_P371i_aux d F hF
    refine ⟨f, hfd, hf, M, h, fun i ↦ Kp i + Ke i, hh,
      fun i ↦ Submodule.add_mem _ (n77_pp_spanP_le (hK i).1) (n77_pp_spanE_le (hK i).2),
      fun h0 ↦ absurd h0 hd.ne', fun t ↦ ?_, hdec⟩
    have hU : n77_pp_U t ⊆ {τ | 0 < τ.im} := fun τ hτ ↦ hτ.1
    refine (hfd.mono hU).add ?_
    have e : (∑ i, fun τ ↦ h i τ * (Kp i + Ke i) τ t) =
        fun τ ↦ ∑ i, h i τ * (Kp i + Ke i) τ t :=
      funext fun τ ↦ Finset.sum_apply τ _ _
    rw [← e]
    refine DifferentiableOn.sum fun i _ ↦ ((hh i).2.mono hU).mul ?_
    exact (n77_pp_Ker_good (Submodule.add_mem _ (n77_pp_spanP_le (hK i).1)
      (n77_pp_spanE_le (hK i).2))).2.1 t

end MockTheta.N77

end
