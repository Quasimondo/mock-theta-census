module

public import MockTheta.N77Y1Cmp
import Mathlib.Tactic

/-!
# Part II, Corollary 10.9, last sentence: the v33 cocycle law for all signs

For `g₁, g₂ ∈ Γ₀(2)` such that none of `g₁, g₂, g₁g₂` is `±Tⁿ` (lower left entries `≠ 0`), the
v33 cocycle `Ω_g^{v33}` (Theorem 24 (i) for `C > 0`, (iii) for `C < 0`) satisfies
`Ω_{g₁g₂}(P) = Ω_{g₂}(P)·Ω_{g₁}(g₂·P)` exactly: on `Im x < 0` (from the comparison with the
general-`y` cocycle, `n77_y1_cmp`, and its covariance), on every open preconnected subset of
`U = {x ∈ D_{g₂}, g₂·x ∈ D_{g₁}, x ∈ D_{g₁g₂}}` meeting `ℍ⁻`, and on all of `U` when
`U ∩ ℝ ≠ ∅` (`U` is then connected).
-/

@[expose] public section

open Complex Set Filter Topology Metric
open scoped Real ComplexConjugate

noncomputable section

namespace MockTheta.N77

open MockTheta.Z9 MockTheta.N34 MockTheta.N37 MockTheta.N39 MockTheta.N54 MockTheta.N58
  QSeries.Analytic QSeries.Modular

lemma n77_y1_lam_uniq4 {m n r s m' n' r' s' : ℤ} {q : ℂ × ℂ × ℂ} (hq : q.1.im ≠ 0)
    (h : n77_oo_lam m n r s q = n77_oo_lam m' n' r' s' q) :
    m = m' ∧ n = n' ∧ r = r' ∧ s = s' := by
  obtain ⟨x, a, c⟩ := q
  have h2 := congrArg (fun p : ℂ × ℂ × ℂ ↦ p.2.1) h
  simp only [n77_oo_lam] at h2
  have h1 : n77_oo_lam 0 0 m n (x, 0, a) = n77_oo_lam 0 0 m' n' (x, 0, a) := by
    simp only [n77_oo_lam, Prod.mk.injEq]
    exact ⟨trivial, trivial, h2⟩
  obtain ⟨hm, hn⟩ := n77_oo_lam_uniq (q := (x, 0, a)) hq h1
  subst hm hn
  obtain ⟨hr, hs⟩ := n77_oo_lam_uniq2 hq h
  exact ⟨rfl, rfl, hr, hs⟩

lemma n77_y1_im_lower {A B C D : ℤ} (hdet : A * D - B * C = 1) {x : ℂ} (hx : x.im < 0) :
    ((A * x + B) / (C * x + D)).im < 0 := by
  have h := (n54_f_act_upper !![A, B; C, D] (by simp [Matrix.det_fin_two_of]; linarith)
    (P := (conj x, 0)) (by simpa using hx)).2
  simp only [n54_f_act, n54_f_den, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.empty_val', Matrix.cons_val_fin_one] at h
  have e : ((A : ℂ) * x + B) / (C * x + D) = conj ((A * conj x + B) / (C * conj x + D)) := by
    simp [map_div₀]
  rw [e, Complex.conj_im]
  linarith

lemma n77_y1_im_ne {A B C D : ℤ} (hdet : A * D - B * C = 1) {x : ℂ} (hx : x.im ≠ 0) :
    ((A * x + B) / (C * x + D)).im ≠ 0 := by
  rcases lt_or_gt_of_ne hx with h | h
  · exact (n77_y1_im_lower hdet h).ne
  · have h' := (n54_f_act_upper !![A, B; C, D] (by simp [Matrix.det_fin_two_of]; linarith)
      (P := (x, 0)) h).2
    simp only [n54_f_act, n54_f_den, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.empty_val', Matrix.cons_val_fin_one] at h'
    exact h'.ne'

lemma n77_y1_Pg_comp {A₁ B₁ C₁ D₁ A₂ B₂ C₂ D₂ : ℤ} {x : ℂ} (hd₂ : (C₂ : ℂ) * x + D₂ ≠ 0)
    (a : ℂ) :
    n77_oo_Pg A₁ B₁ C₁ D₁ (n77_oo_Pg A₂ B₂ C₂ D₂ x a).1 (n77_oo_Pg A₂ B₂ C₂ D₂ x a).2.1 =
      n77_oo_Pg (A₁ * A₂ + B₁ * C₂) (A₁ * B₂ + B₁ * D₂) (C₁ * A₂ + D₁ * C₂)
        (C₁ * B₂ + D₁ * D₂) x a := by
  have e : (C₁ : ℂ) * ((A₂ * x + B₂) / (C₂ * x + D₂)) + D₁ =
      (((C₁ * A₂ + D₁ * C₂ : ℤ) : ℂ) * x + ((C₁ * B₂ + D₁ * D₂ : ℤ) : ℂ)) / (C₂ * x + D₂) := by
    rw [eq_div_iff hd₂, add_mul, mul_assoc, div_mul_cancel₀ _ hd₂]
    push_cast
    ring
  simp only [n77_oo_Pg]
  rw [e]
  refine Prod.ext ?_ (Prod.ext ?_ rfl)
  · simp only
    rw [div_div_eq_mul_div, add_mul, mul_assoc, div_mul_cancel₀ _ hd₂]
    congr 1
    push_cast
    ring
  · simp only
    rw [div_div_div_cancel_right₀ hd₂]

/-- **The cocycle law on the lower half-plane**, for all signs. -/
theorem n77_y1_cocycle_lower {A₁ B₁ C₁ D₁ A₂ B₂ C₂ D₂ : ℤ} (h₁ : A₁ * D₁ - B₁ * C₁ = 1)
    (h₂ : A₂ * D₂ - B₂ * C₂ = 1) (e₁ : Even C₁) (e₂ : Even C₂) (hC₁ : C₁ ≠ 0) (hC₂ : C₂ ≠ 0)
    (hC₁₂ : C₁ * A₂ + D₁ * C₂ ≠ 0) {ps₁ ps₂ ps₁₂ : List (ℤ × ℤ)} {n₁ n₂ n₁₂ : ℤ}
    (hW₁ : n77_y1_Wd A₁ B₁ C₁ D₁ ps₁ n₁) (hW₂ : n77_y1_Wd A₂ B₂ C₂ D₂ ps₂ n₂)
    (hW₁₂ : n77_y1_Wd (A₁ * A₂ + B₁ * C₂) (A₁ * B₂ + B₁ * D₂) (C₁ * A₂ + D₁ * C₂)
      (C₁ * B₂ + D₁ * D₂) ps₁₂ n₁₂) :
    ∀ x : ℂ, x.im < 0 → ∀ a : ℂ,
      n77_y1_Om33 (C₁ * A₂ + D₁ * C₂) ps₁₂ n₁₂ (x, a) =
        n77_y1_Om33 C₂ ps₂ n₂ (x, a) *
          n77_y1_Om33 C₁ ps₁ n₁ (n54_f_act !![A₂, B₂; C₂, D₂] (x, a)) := by
  obtain ⟨u₁, hu₁⟩ := n77_y1_word_exists !![A₁, B₁; C₁, D₁]
    (by rw [Matrix.det_fin_two_of]; exact h₁)
  obtain ⟨u₂, hu₂⟩ := n77_y1_word_exists !![A₂, B₂; C₂, D₂]
    (by rw [Matrix.det_fin_two_of]; exact h₂)
  have hu₁₂ : n77_oo_wmat (u₂ ++ u₁) = !![A₁ * A₂ + B₁ * C₂, A₁ * B₂ + B₁ * D₂;
      C₁ * A₂ + D₁ * C₂, C₁ * B₂ + D₁ * D₂] := by
    rw [n77_oo_wmat_append, hu₁, hu₂, Matrix.mul_fin_two]
  have h₁₂ : (A₁ * A₂ + B₁ * C₂) * (C₁ * B₂ + D₁ * D₂) - (A₁ * B₂ + B₁ * D₂) *
      (C₁ * A₂ + D₁ * C₂) = 1 := by linear_combination (A₁ * D₁ - B₁ * C₁) * h₂ + h₁
  have e₁₂ : Even (C₁ * A₂ + D₁ * C₂) := (e₁.mul_right _).add (e₂.mul_left _)
  obtain ⟨m₁, r₁, s₁, H₁⟩ := n77_y1_cmp hu₁ e₁ hC₁ hW₁
  obtain ⟨m₂, r₂, s₂, H₂⟩ := n77_y1_cmp hu₂ e₂ hC₂ hW₂
  obtain ⟨m, r, s, H⟩ := n77_y1_cmp hu₁₂ e₁₂ hC₁₂ hW₁₂
  intro x hx a
  have hxi : x.im ≠ 0 := ne_of_lt hx
  have hd₂ : (C₂ : ℂ) * x + D₂ ≠ 0 := slitPlane_ne_zero (n77_y1_slit_of_im hC₂ hxi)
  set R₂ := n77_oo_Pg A₂ B₂ C₂ D₂ x a with hR₂
  set R := n77_oo_Pg (A₁ * A₂ + B₁ * C₂) (A₁ * B₂ + B₁ * D₂) (C₁ * A₂ + D₁ * C₂)
    (C₁ * B₂ + D₁ * D₂) x a with hR
  obtain ⟨P₂, O₂⟩ := H₂ x hx a
  have hx₂ : R₂.1.im < 0 := n77_y1_im_lower h₂ hx
  obtain ⟨P₁, O₁⟩ := H₁ R₂.1 hx₂ R₂.2.1
  rw [n77_y1_Pg_comp hd₂ a] at P₁ O₁
  have P₁' : n77_oo_wact u₁ R₂ = n77_oo_lam m₁ (C₁ / 2) r₁ s₁ R := P₁
  have O₁' : n77_oo_wOm u₁ R₂ = n77_y1_Om33 C₁ ps₁ n₁ (R₂.1, R₂.2.1) *
      n77_oo_MP (C₁ / 2) s₁ R.1 R.2.1 R.2.2 := O₁
  obtain ⟨P, O⟩ := H x hx a
  have hRi : R.1.im ≠ 0 := (n77_y1_im_lower h₁₂ hx).ne
  have gR : n77_oo_goodP R.1 R.2.2 := n77_oo_goodP_zero hRi
  have gR₂ : n77_oo_goodP R₂.1 R₂.2.2 := n77_oo_goodP_zero hx₂.ne
  have gw : n77_oo_wgood u₁ R₂ := n77_oo_wgood_zero u₁ hx₂.ne R₂.2.1
  have cov := n77_oo_wOm_lat gw m₂ (C₂ / 2) r₂ s₂
  have lat := n77_oo_wact_lat gw m₂ (C₂ / 2) r₂ s₂
  have eO := n77_oo_wOm_append u₂ u₁ (x, a, 0)
  have eA := n77_oo_wact_append u₂ u₁ (x, a, 0)
  rw [P₂] at eO eA
  rw [cov, O₁', P₁'] at eO
  rw [lat, P₁', n77_y1_lam_lam, P] at eA
  obtain ⟨-, hn, -, hs⟩ := n77_y1_lam_uniq4 hRi eA
  have hcomb := n77_oo_MP_comb gR (C₁ / 2) s₁ (n77_oo_lv (n77_oo_wmat u₁) (m₂, C₂ / 2)).2
    (n77_oo_lv (n77_oo_wmat u₁) (r₂, s₂)).2 m₁ r₁
  rw [add_comm (C₁ / 2), add_comm s₁, ← hn, ← hs] at hcomb
  have hu₂M := n77_oo_MP_unit gR₂ (C₂ / 2) s₂ R₂.2.1
  have hRM := n77_oo_MP_unit gR ((C₁ * A₂ + D₁ * C₂) / 2) s R.2.1
  have hact : n54_f_act !![A₂, B₂; C₂, D₂] (x, a) = (R₂.1, R₂.2.1) := by
    simp [n54_f_act, n54_f_den, hR₂, n77_oo_Pg]
  rw [hact]
  have key : n77_y1_Om33 (C₁ * A₂ + D₁ * C₂) ps₁₂ n₁₂ (x, a) *
      n77_oo_MP ((C₁ * A₂ + D₁ * C₂) / 2) s R.1 R.2.1 R.2.2 =
      n77_y1_Om33 C₂ ps₂ n₂ (x, a) * n77_y1_Om33 C₁ ps₁ n₁ (R₂.1, R₂.2.1) *
        n77_oo_MP ((C₁ * A₂ + D₁ * C₂) / 2) s R.1 R.2.1 R.2.2 := by
    rw [← O, eO, O₂, ← hcomb]
    simp only [Matrix.mul_assoc]
    rw [Matrix.mul_nonsing_inv_cancel_left _ _ hu₂M]
  have := congrArg (· * (n77_oo_MP ((C₁ * A₂ + D₁ * C₂) / 2) s R.1 R.2.1 R.2.2)⁻¹) key
  simpa only [Matrix.mul_nonsing_inv_cancel_right _ _ hRM] using this

/-! ### Holomorphy and continuation -/

lemma n77_y1_Om33_holo {A B C D : ℤ} {ps : List (ℤ × ℤ)} {n₀ : ℤ}
    (hW : n77_y1_Wd A B C D ps n₀) (i j : Fin 3) :
    DifferentiableOn ℂ (fun p : ℂ × ℂ ↦ n77_y1_Om33 C ps n₀ (p.2, p.1) i j)
      {p | (C : ℂ) * p.2 + D ∈ slitPlane} := by
  rcases hW with ⟨hp, -, hpos⟩ | ⟨hn, -, hpos⟩
  · simp only [n77_y1_Om33, hp, ↓reduceIte]
    exact n54_f_OmW_holo ps hpos i j
  · have hn' : ¬0 < C := not_lt.2 hn.le
    simp only [n77_y1_Om33, hn', ↓reduceIte]
    have hH := n54_f_OmW_holo ps hpos
    have hs : IsOpen {q : ℂ × ℂ | ((-C : ℤ) : ℂ) * (-q.2) + D ∈ slitPlane} :=
      isOpen_slitPlane.preimage (by fun_prop)
    have hG : DifferentiableOn ℂ (fun q : ℂ × ℂ ↦ n54_f_OmW ps n₀ (-q.2, -q.1) i j)
        {q : ℂ × ℂ | ((-C : ℤ) : ℂ) * (-q.2) + D ∈ slitPlane} :=
      (hH i j).comp (f := fun q : ℂ × ℂ ↦ (-q.1, -q.2)) (by fun_prop) (fun q hq ↦ hq)
    refine ((QSeries.Analytic.differentiableOn_conj_conj_prod hs hG).mono ?_).congr ?_
    · intro p hp
      simp only [Set.mem_preimage, Set.mem_ofPred_eq, QSeries.Analytic.conjPair] at hp ⊢
      rw [← n54_f_conj_slit]
      convert hp using 1
      push_cast; simp
    · intro p _
      simp [n54_f_OmC, QSeries.Analytic.conjPair]

lemma n77_y1_diff_mul {U : Set ℂ} {M N : ℂ → Matrix (Fin 3) (Fin 3) ℂ}
    (hM : ∀ k l, DifferentiableOn ℂ (fun x ↦ M x k l) U)
    (hN : ∀ k l, DifferentiableOn ℂ (fun x ↦ N x k l) U) (i j : Fin 3) :
    DifferentiableOn ℂ (fun x ↦ (M x * N x) i j) U := by
  simp only [Matrix.mul_apply, Fin.sum_univ_three]
  exact (((hM i 0).mul (hN 0 j)).add ((hM i 1).mul (hN 1 j))).add ((hM i 2).mul (hN 2 j))

/-- `U = {x : x ∈ D_{g₂}, g₂·x ∈ D_{g₁}, x ∈ D_{g₁g₂}}`. -/
def n77_y1_U (_A₁ _B₁ C₁ D₁ A₂ B₂ C₂ D₂ : ℤ) : Set ℂ :=
  {x | (C₂ : ℂ) * x + D₂ ∈ slitPlane ∧
    (C₁ : ℂ) * ((A₂ * x + B₂) / (C₂ * x + D₂)) + D₁ ∈ slitPlane ∧
    ((C₁ * A₂ + D₁ * C₂ : ℤ) : ℂ) * x + ((C₁ * B₂ + D₁ * D₂ : ℤ) : ℂ) ∈ slitPlane}

/-- **The cocycle law on every open preconnected `V ⊆ U` meeting `ℍ⁻`.** -/
theorem n77_y1_cocycle_conn {A₁ B₁ C₁ D₁ A₂ B₂ C₂ D₂ : ℤ} (h₁ : A₁ * D₁ - B₁ * C₁ = 1)
    (h₂ : A₂ * D₂ - B₂ * C₂ = 1) (e₁ : Even C₁) (e₂ : Even C₂) (hC₁ : C₁ ≠ 0) (hC₂ : C₂ ≠ 0)
    (hC₁₂ : C₁ * A₂ + D₁ * C₂ ≠ 0) {ps₁ ps₂ ps₁₂ : List (ℤ × ℤ)} {n₁ n₂ n₁₂ : ℤ}
    (hW₁ : n77_y1_Wd A₁ B₁ C₁ D₁ ps₁ n₁) (hW₂ : n77_y1_Wd A₂ B₂ C₂ D₂ ps₂ n₂)
    (hW₁₂ : n77_y1_Wd (A₁ * A₂ + B₁ * C₂) (A₁ * B₂ + B₁ * D₂) (C₁ * A₂ + D₁ * C₂)
      (C₁ * B₂ + D₁ * D₂) ps₁₂ n₁₂)
    {V : Set ℂ} (hVo : IsOpen V) (hVp : IsPreconnected V)
    (hVU : V ⊆ n77_y1_U A₁ B₁ C₁ D₁ A₂ B₂ C₂ D₂) (hV1 : ∃ x ∈ V, x.im < 0) :
    ∀ x ∈ V, ∀ a : ℂ,
      n77_y1_Om33 (C₁ * A₂ + D₁ * C₂) ps₁₂ n₁₂ (x, a) =
        n77_y1_Om33 C₂ ps₂ n₂ (x, a) *
          n77_y1_Om33 C₁ ps₁ n₁ (n54_f_act !![A₂, B₂; C₂, D₂] (x, a)) := by
  have hlow := n77_y1_cocycle_lower h₁ h₂ e₁ e₂ hC₁ hC₂ hC₁₂ hW₁ hW₂ hW₁₂
  have hact : ∀ x a : ℂ, n54_f_act !![A₂, B₂; C₂, D₂] (x, a) =
      ((A₂ * x + B₂) / (C₂ * x + D₂), a / (C₂ * x + D₂)) := fun x a ↦ by
    simp [n54_f_act, n54_f_den]
  intro x hx a
  obtain ⟨z₀, hz₀, hz₀n⟩ := hV1
  have hφ : DifferentiableOn ℂ (fun t : ℂ ↦ (a / (C₂ * t + D₂), (A₂ * t + B₂) / (C₂ * t + D₂)))
      V := fun t ht ↦ by
    have hd := slitPlane_ne_zero (hVU ht).1
    have hden : DifferentiableAt ℂ (fun t : ℂ ↦ (C₂ : ℂ) * t + D₂) t := by fun_prop
    have hnum : DifferentiableAt ℂ (fun t : ℂ ↦ (A₂ : ℂ) * t + B₂) t := by fun_prop
    exact (((differentiableAt_const a).div hden hd).prodMk
      (hnum.div hden hd)).differentiableWithinAt
  have hF₂ : ∀ k l, DifferentiableOn ℂ (fun t ↦ n77_y1_Om33 C₂ ps₂ n₂ (t, a) k l) V :=
    fun k l ↦ (n77_y1_Om33_holo hW₂ k l).comp (f := fun t : ℂ ↦ (a, t))
      (by fun_prop) (fun t ht ↦ (hVU ht).1)
  have hF₁ : ∀ k l, DifferentiableOn ℂ (fun t ↦ n77_y1_Om33 C₁ ps₁ n₁
      ((A₂ * t + B₂) / (C₂ * t + D₂), a / (C₂ * t + D₂)) k l) V :=
    fun k l ↦ (n77_y1_Om33_holo hW₁ k l).comp hφ (fun t ht ↦ (hVU ht).2.1)
  have hF₁₂ : ∀ k l, DifferentiableOn ℂ
      (fun t ↦ n77_y1_Om33 (C₁ * A₂ + D₁ * C₂) ps₁₂ n₁₂ (t, a) k l) V :=
    fun k l ↦ (n77_y1_Om33_holo hW₁₂ k l).comp (f := fun t : ℂ ↦ (a, t))
      (by fun_prop) (fun t ht ↦ (hVU ht).2.2)
  rw [hact]
  ext i j
  refine ((hF₁₂ i j).analyticOnNhd hVo).eqOn_of_preconnected_of_eventuallyEq
    ((n77_y1_diff_mul hF₂ hF₁ i j).analyticOnNhd hVo) hVp hz₀ ?_ hx
  filter_upwards [n77_y1_lower_open.mem_nhds hz₀n] with y hy
  have := hlow y hy a
  rw [hact] at this
  exact congrArg (fun M : Matrix (Fin 3) (Fin 3) ℂ ↦ M i j) this

/-! ### Connectedness of `U` when it meets `ℝ` -/

lemma n77_y1_U_open (A₁ B₁ C₁ D₁ A₂ B₂ C₂ D₂ : ℤ) :
    IsOpen (n77_y1_U A₁ B₁ C₁ D₁ A₂ B₂ C₂ D₂) := by
  refine isOpen_iff_mem_nhds.2 fun x hx ↦ ?_
  have hd := slitPlane_ne_zero hx.1
  have c1 : ContinuousAt (fun t : ℂ ↦ (C₂ : ℂ) * t + D₂) x := by fun_prop
  have c2 : ContinuousAt (fun t : ℂ ↦ (C₁ : ℂ) * ((A₂ * t + B₂) / (C₂ * t + D₂)) + D₁) x :=
    ((continuousAt_const.mul ((by fun_prop : ContinuousAt (fun t : ℂ ↦ (A₂ : ℂ) * t + B₂) x).div
      c1 hd)).add continuousAt_const)
  have c3 : ContinuousAt (fun t : ℂ ↦ ((C₁ * A₂ + D₁ * C₂ : ℤ) : ℂ) * t +
      ((C₁ * B₂ + D₁ * D₂ : ℤ) : ℂ)) x := by fun_prop
  filter_upwards [c1.preimage_mem_nhds (isOpen_slitPlane.mem_nhds hx.1),
    c2.preimage_mem_nhds (isOpen_slitPlane.mem_nhds hx.2.1),
    c3.preimage_mem_nhds (isOpen_slitPlane.mem_nhds hx.2.2)] with t h1 h2 h3
  exact ⟨h1, h2, h3⟩

lemma n77_y1_U_nonreal {A₁ B₁ C₁ D₁ A₂ B₂ C₂ D₂ : ℤ} (h₂ : A₂ * D₂ - B₂ * C₂ = 1)
    (hC₁ : C₁ ≠ 0) (hC₂ : C₂ ≠ 0) (hC₁₂ : C₁ * A₂ + D₁ * C₂ ≠ 0) {x : ℂ} (hx : x.im ≠ 0) :
    x ∈ n77_y1_U A₁ B₁ C₁ D₁ A₂ B₂ C₂ D₂ :=
  ⟨n77_y1_slit_of_im hC₂ hx, n77_y1_slit_of_im hC₁ (n77_y1_im_ne h₂ hx),
    n77_y1_slit_of_im hC₁₂ hx⟩

lemma n77_y1_U_real {A₁ B₁ C₁ D₁ A₂ B₂ C₂ D₂ : ℤ} (t : ℝ) :
    (t : ℂ) ∈ n77_y1_U A₁ B₁ C₁ D₁ A₂ B₂ C₂ D₂ ↔
      0 < (C₂ : ℝ) * t + D₂ ∧ 0 < ((C₁ * A₂ + D₁ * C₂ : ℤ) : ℝ) * t + (C₁ * B₂ + D₁ * D₂ : ℤ) := by
  have e1 : (C₂ : ℂ) * t + D₂ = (((C₂ : ℝ) * t + D₂ : ℝ) : ℂ) := by push_cast; ring
  have e2 : (C₁ : ℂ) * ((A₂ * t + B₂) / (C₂ * t + D₂)) + D₁ =
      (((C₁ : ℝ) * ((A₂ * t + B₂) / (C₂ * t + D₂)) + D₁ : ℝ) : ℂ) := by push_cast; ring
  have e3 : ((C₁ * A₂ + D₁ * C₂ : ℤ) : ℂ) * t + ((C₁ * B₂ + D₁ * D₂ : ℤ) : ℂ) =
      ((((C₁ * A₂ + D₁ * C₂ : ℤ) : ℝ) * t + (C₁ * B₂ + D₁ * D₂ : ℤ) : ℝ) : ℂ) := by
    push_cast; ring
  simp only [n77_y1_U, Set.mem_ofPred_eq]
  rw [e2, e1, e3]
  simp only [Complex.ofReal_mem_slitPlane]
  constructor
  · rintro ⟨h1, h2, h3⟩; exact ⟨h1, h3⟩
  · rintro ⟨h1, h3⟩
    refine ⟨h1, ?_, h3⟩
    have e : (C₁ : ℝ) * ((A₂ * t + B₂) / (C₂ * t + D₂)) + D₁ =
        (((C₁ * A₂ + D₁ * C₂ : ℤ) : ℝ) * t + (C₁ * B₂ + D₁ * D₂ : ℤ)) / (C₂ * t + D₂) := by
      rw [eq_div_iff (ne_of_gt h1), add_mul, mul_assoc, div_mul_cancel₀ _ (ne_of_gt h1)]
      push_cast
      ring
    rw [e]
    exact div_pos h3 h1

lemma n77_y1_U_pre {A₁ B₁ C₁ D₁ A₂ B₂ C₂ D₂ : ℤ} (h₂ : A₂ * D₂ - B₂ * C₂ = 1)
    (hC₁ : C₁ ≠ 0) (hC₂ : C₂ ≠ 0) (hC₁₂ : C₁ * A₂ + D₁ * C₂ ≠ 0)
    (h₀ : ∃ t : ℝ, 0 < (C₂ : ℝ) * t + D₂ ∧
      0 < ((C₁ * A₂ + D₁ * C₂ : ℤ) : ℝ) * t + (C₁ * B₂ + D₁ * D₂ : ℤ)) :
    IsPreconnected (n77_y1_U A₁ B₁ C₁ D₁ A₂ B₂ C₂ D₂) := by
  obtain ⟨t₀, ht₀⟩ := h₀
  have h0U : (t₀ : ℂ) ∈ n77_y1_U A₁ B₁ C₁ D₁ A₂ B₂ C₂ D₂ := (n77_y1_U_real t₀).2 ht₀
  refine isPreconnected_of_forall (t₀ : ℂ) fun y hy ↦
    ⟨segment ℝ (t₀ : ℂ) y, ?_, left_mem_segment ℝ _ _, right_mem_segment ℝ _ _,
      (convex_segment _ _).isPreconnected⟩
  rintro z ⟨α, β, hα, hβ, hαβ, rfl⟩
  by_cases hyi : y.im = 0
  · have hyr : y = (y.re : ℂ) := by apply Complex.ext <;> simp [hyi]
    rw [hyr] at hy ⊢
    obtain ⟨hy1, hy2⟩ := (n77_y1_U_real y.re).1 hy
    have hz : α • (t₀ : ℂ) + β • ((y.re : ℝ) : ℂ) = ((α * t₀ + β * y.re : ℝ) : ℂ) := by
      apply Complex.ext <;> simp
    rw [hz, n77_y1_U_real]
    obtain ⟨h1, h2⟩ := ht₀
    constructor
    · have e : (C₂ : ℝ) * (α * t₀ + β * y.re) + D₂ =
          α * ((C₂ : ℝ) * t₀ + D₂) + β * ((C₂ : ℝ) * y.re + D₂) := by
        linear_combination (-(D₂ : ℝ)) * hαβ
      rw [e]
      rcases hα.lt_or_eq with hα' | hα'
      · exact add_pos_of_pos_of_nonneg (mul_pos hα' h1) (mul_nonneg hβ hy1.le)
      · rw [← hα'] at hαβ ⊢; rw [zero_add] at hαβ; rw [hαβ]; linarith
    · set E : ℝ := ((C₁ * A₂ + D₁ * C₂ : ℤ) : ℝ)
      set F : ℝ := ((C₁ * B₂ + D₁ * D₂ : ℤ) : ℝ)
      have e : E * (α * t₀ + β * y.re) + F = α * (E * t₀ + F) + β * (E * y.re + F) := by
        linear_combination (-F) * hαβ
      rw [e]
      rcases hα.lt_or_eq with hα' | hα'
      · exact add_pos_of_pos_of_nonneg (mul_pos hα' h2) (mul_nonneg hβ hy2.le)
      · rw [← hα'] at hαβ ⊢; rw [zero_add] at hαβ; rw [hαβ]; linarith
  · rcases hβ.lt_or_eq with hβ' | hβ'
    · refine n77_y1_U_nonreal h₂ hC₁ hC₂ hC₁₂ ?_
      simp only [add_im, Complex.real_smul, mul_im, ofReal_re, ofReal_im, zero_mul, add_zero,
        mul_zero, zero_add]
      exact mul_ne_zero hβ'.ne' hyi
    · rw [← hβ', add_zero] at hαβ
      rw [← hβ', hαβ, one_smul, zero_smul, add_zero]
      exact h0U

/-- **Part II paper (papers/zfamily-2-modular-group), Corollary 10.9, last sentence.** Let
`g₁ = (A₁ B₁; C₁ D₁)`, `g₂ = (A₂ B₂; C₂ D₂) ∈ Γ₀(2)` be such that none of `g₁`, `g₂`, `g₁g₂` is
`±Tⁿ`, i.e. the lower left entries `C₁`, `C₂`, `C₁₂ = C₁A₂ + D₁C₂` are `≠ 0`; write
`g₁g₂ = (A₁₂ B₁₂; C₁₂ D₁₂)`. Let `Ω_g` be the v33 `Γ₀(2)` cocycle (Theorem 24 of v33, the
paper's Theorem `thm:group`; `n77_y1_Om33`): `n54_f_OmW` along a positive word of `g` if
`C > 0`, `conj Ω_{g*}(−ā, −x̄)` along a positive word of `g* = (A −B; −C D)` if `C < 0`, for any
positive words (`n77_y1_Wd`; they exist by `n77_y1_Wd_exists`). Then the cocycle law of the
paper's Theorem `thm:cocycle` (ii) (Theorem 30 of v37) holds **exactly**, for all signs:
`Ω_{g₁g₂}(P) = Ω_{g₂}(P)·Ω_{g₁}(g₂·P)`, `P = (x, a)`,
(a) for all `a` and all `x` with `Im x < 0`;
(b) for all `a` and all `x` in any open preconnected `V ⊆ U` that meets `ℍ⁻`, where
`U = {x : x ∈ D_{g₂}, g₂·x ∈ D_{g₁}, x ∈ D_{g₁g₂}}` (`n77_y1_U`);
(c) for all `a` and all `x ∈ U` if `U ∩ ℝ ≠ ∅`, i.e. some real `t` has `C₂t + D₂ > 0` and
`C₁₂t + D₁₂ > 0` (then `U` is connected).

Scope: Lean points `(x, a)`. The paper states the law "up to rational matrices `𝐌_{n,s}` at the
end point"; the proof (Corollary 142 for both signs on `ℍ⁻`, `n77_y1_cmp`, for words `ĝ₁`,
`ĝ₂` and the concatenated word `ĝ₂ĝ₁` of `g₁g₂`, with the covariance `n77_oo_wOm_lat`) shows
that these matrices cancel, so no correction occurs. Not proved: the law on `ℍ⁺` when
`U ∩ ℝ = ∅` (then `U` consists of the two half-planes, and Corollary 142 on `ℍ⁺` would need the
family cocycle continued across `D_g ∩ ℝ`). -/
theorem n77_y1_cor109_cocycle (A₁ B₁ C₁ D₁ A₂ B₂ C₂ D₂ : ℤ) (h₁ : A₁ * D₁ - B₁ * C₁ = 1)
    (h₂ : A₂ * D₂ - B₂ * C₂ = 1) (e₁ : Even C₁) (e₂ : Even C₂) (hC₁ : C₁ ≠ 0) (hC₂ : C₂ ≠ 0)
    (hC₁₂ : C₁ * A₂ + D₁ * C₂ ≠ 0) {ps₁ ps₂ ps₁₂ : List (ℤ × ℤ)} {n₁ n₂ n₁₂ : ℤ}
    (hW₁ : n77_y1_Wd A₁ B₁ C₁ D₁ ps₁ n₁) (hW₂ : n77_y1_Wd A₂ B₂ C₂ D₂ ps₂ n₂)
    (hW₁₂ : n77_y1_Wd (A₁ * A₂ + B₁ * C₂) (A₁ * B₂ + B₁ * D₂) (C₁ * A₂ + D₁ * C₂)
      (C₁ * B₂ + D₁ * D₂) ps₁₂ n₁₂) :
    (∀ x : ℂ, x.im < 0 → ∀ a : ℂ,
      n77_y1_Om33 (C₁ * A₂ + D₁ * C₂) ps₁₂ n₁₂ (x, a) =
        n77_y1_Om33 C₂ ps₂ n₂ (x, a) *
          n77_y1_Om33 C₁ ps₁ n₁ (n54_f_act !![A₂, B₂; C₂, D₂] (x, a))) ∧
    (∀ V : Set ℂ, IsOpen V → IsPreconnected V → V ⊆ n77_y1_U A₁ B₁ C₁ D₁ A₂ B₂ C₂ D₂ →
      (∃ x ∈ V, x.im < 0) → ∀ x ∈ V, ∀ a : ℂ,
      n77_y1_Om33 (C₁ * A₂ + D₁ * C₂) ps₁₂ n₁₂ (x, a) =
        n77_y1_Om33 C₂ ps₂ n₂ (x, a) *
          n77_y1_Om33 C₁ ps₁ n₁ (n54_f_act !![A₂, B₂; C₂, D₂] (x, a))) ∧
    ((∃ t : ℝ, 0 < (C₂ : ℝ) * t + D₂ ∧
      0 < ((C₁ * A₂ + D₁ * C₂ : ℤ) : ℝ) * t + (C₁ * B₂ + D₁ * D₂ : ℤ)) →
      ∀ x ∈ n77_y1_U A₁ B₁ C₁ D₁ A₂ B₂ C₂ D₂, ∀ a : ℂ,
      n77_y1_Om33 (C₁ * A₂ + D₁ * C₂) ps₁₂ n₁₂ (x, a) =
        n77_y1_Om33 C₂ ps₂ n₂ (x, a) *
          n77_y1_Om33 C₁ ps₁ n₁ (n54_f_act !![A₂, B₂; C₂, D₂] (x, a))) := by
  refine ⟨n77_y1_cocycle_lower h₁ h₂ e₁ e₂ hC₁ hC₂ hC₁₂ hW₁ hW₂ hW₁₂,
    fun V hVo hVp hVU hV1 ↦ n77_y1_cocycle_conn h₁ h₂ e₁ e₂ hC₁ hC₂ hC₁₂ hW₁ hW₂ hW₁₂ hVo hVp
      hVU hV1, fun h₀ ↦ n77_y1_cocycle_conn h₁ h₂ e₁ e₂ hC₁ hC₂ hC₁₂ hW₁ hW₂ hW₁₂
      (n77_y1_U_open _ _ _ _ _ _ _ _) (n77_y1_U_pre h₂ hC₁ hC₂ hC₁₂ h₀) subset_rfl
      ⟨-I, n77_y1_U_nonreal h₂ hC₁ hC₂ hC₁₂ (by simp), by simp⟩⟩

end MockTheta.N77
