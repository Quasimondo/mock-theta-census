module

public import MockTheta.N77Y2Up
import Mathlib.Tactic

/-!
# Part II, Corollary 10.9, last sentence, on the whole domain `U`

The comparison on `ℍ⁺` for both signs (`n77_y2_cmp_up`; for `C < 0` by reflection, as in
`n77_y1_cmp_neg`), the cocycle law on `ℍ⁺` (`n77_y2_cocycle_upper`, as in
`n77_y1_cocycle_lower`), and the law on all of `U` (`n77_y2_cor109_cocycle`): non-real points
by the two half-planes, real points by `n77_y1_cor109_cocycle` (c).
-/

@[expose] public section

open Complex Set Filter Topology Metric
open scoped Real ComplexConjugate

noncomputable section

namespace MockTheta.N77

open MockTheta.Z9 MockTheta.N34 MockTheta.N37 MockTheta.N39 MockTheta.N54 MockTheta.N58
  QSeries.Analytic QSeries.Modular

/-- **Comparison for `C < 0`** on `Im x > 0`, by reflection (as `n77_y1_cmp_neg`). -/
theorem n77_y2_cmp_neg_up {u : List n77_oo_Gen} {A B C D : ℤ}
    (hu : n77_oo_wmat u = !![A, B; C, D]) (heven : Even C) (hC : C < 0)
    {ps : List (ℤ × ℤ)} {n₁ : ℤ} (hw : wordSigma ps n₁ = !![A, -B; -C, D])
    (hpos : ∀ t ∈ ps.tails, ∀ p l, t = p :: l → n54_f_StepPos (-C) D n₁ p l) :
    ∃ m r s : ℤ, ∀ x : ℂ, 0 < x.im → ∀ a : ℂ,
      n77_oo_wact u (x, a, 0) = n77_oo_lam m (C / 2) r s (n77_oo_Pg A B C D x a) ∧
      n77_oo_wOm u (x, a, 0) = n54_f_OmC ps n₁ (x, a) *
        n77_oo_MP (C / 2) s (n77_oo_Pg A B C D x a).1 (n77_oo_Pg A B C D x a).2.1
          (n77_oo_Pg A B C D x a).2.2 := by
  have hdet := n77_oo_wmat_det u
  rw [hu, Matrix.det_fin_two_of] at hdet
  have hdet' : (A : ℂ) * D - B * C = 1 := by exact_mod_cast hdet
  have hu' := n77_y1_wmat_sw hu
  obtain ⟨m', r', s', H⟩ := n77_y2_cmp_pos_up hu' heven.neg (by omega) hw hpos
  have hC2 : -C / 2 = -(C / 2) := Int.neg_ediv_of_dvd (even_iff_two_dvd.1 heven)
  have hCC : C + -(C / 2) = C / 2 := by obtain ⟨k, hk⟩ := heven; omega
  refine ⟨1 - m' - A, -r', s', fun x hx a ↦ ?_⟩
  have hxi : x.im ≠ 0 := hx.ne'
  have hd : (C : ℂ) * x + D ≠ 0 := slitPlane_ne_zero (n77_y1_slit_of_im hC.ne hxi)
  set x' : ℂ := -conj x with hx'd
  have hx' : 0 < x'.im := by simpa [x'] using hx
  have hd' : ((-C : ℤ) : ℂ) * x' + D ≠ 0 :=
    slitPlane_ne_zero (n77_y1_slit_of_im (by omega) hx'.ne')
  have hP : n77_oo_rho0 (x, a, 0) = (x', 1 - conj a, 0) := by simp [n77_oo_rho0_eq, x']
  obtain ⟨H1, H2⟩ := H x' hx' (1 - conj a)
  set Rs := n77_oo_Pg A (-B) (-C) D x' (-conj a) with hRs
  set Q : ℂ × ℂ × ℂ := ((A * x + B) / (C * x + D), a / (C * x + D) + 1, 0) with hQ
  have hdc : (C : ℂ) * conj x + D ≠ 0 := by
    intro h; apply hd
    have := congrArg conj h
    simpa using this
  have hRQ : Rs = n77_oo_rho0 Q := by
    simp only [hRs, hQ, n77_oo_Pg, n77_oo_rho0_eq, x', Prod.mk.injEq, map_div₀, map_add,
      map_mul, map_intCast, map_one, map_zero, neg_zero]
    push_cast
    refine ⟨?_, ?_, trivial⟩
    · field_simp
      ring
    · field_simp
      ring
  have hdet'' : A * D - -B * -C = 1 := by linear_combination hdet
  have hshift : n77_oo_Pg A (-B) (-C) D x' (1 - conj a) = n77_oo_lam A C 0 0 Rs := by
    rw [show 1 - conj a = -conj a + 1 by ring, n77_y1_Pg_add1 hdet'' hd', neg_neg]
  have hXs : Rs.1.im ≠ 0 := by
    have e := congrArg (·.1) H1
    simp only [n77_oo_lam, hshift] at e
    rw [← e]; exact n77_oo_wact_im (n77_y1_sw u) (p := (x', 1 - conj a, 0)) hx'.ne'
  have gRs : n77_oo_goodP Rs.1 Rs.2.2 := n77_oo_goodP_zero hXs
  have hD' : ((-C : ℤ) : ℂ) * x' + D ∈ slitPlane := n77_y1_slit_of_im (by omega) hx'.ne'
  have LC := (n58_lemmaC ps n₁ hw hpos hD' (-conj a)).2
  have br : n58_c_M (qOf ((A * x' + ((-B : ℤ) : ℂ)) / (((-C : ℤ) : ℂ) * x' + D)))
      (cexp (2 * π * I * (-conj a / (((-C : ℤ) : ℂ) * x' + D)))) (-(-C)) =
      n77_oo_MP C 0 Rs.1 Rs.2.1 Rs.2.2 := by
    rw [neg_neg]
    exact n77_oo_cM_eq hXs Rs.2.1 C
  rw [br, show -conj a + 1 = 1 - conj a by ring] at LC
  have hM := n77_oo_MP_comb gRs C 0 (-C / 2) s' A 0
  rw [hC2, hCC, zero_add] at hM
  -- the cocycle of the reflected word at `ρ₀P`
  have hW : n77_oo_wOm (n77_y1_sw u) (n77_oo_rho0 (x, a, 0)) =
      n54_f_OmW ps n₁ (x', -conj a) * n77_oo_MP (C / 2) s' Rs.1 Rs.2.1 Rs.2.2 := by
    rw [hP, H2, LC, hshift, hC2, Matrix.mul_assoc, ← hM]
  rw [n77_y1_wOm_sw, n77_oo_rho0_rho0] at hW
  have hW2 := congrArg (fun M : Matrix (Fin 3) (Fin 3) ℂ ↦ M.map conj) hW
  simp only [Matrix.map_mul] at hW2
  -- the point relation
  have hA : n77_oo_wact (n77_y1_sw u) (n77_oo_rho0 (x, a, 0)) =
      n77_oo_lam (m' + A) (C / 2) (r' + 0) (s' + 0) Rs := by
    rw [hP, H1, hshift, n77_y1_lam_lam, hC2, add_comm (-(C / 2)) C, hCC]
  rw [n77_y1_wact_sw, n77_oo_rho0_rho0] at hA
  have hA2 := congrArg n77_oo_rho0 hA
  rw [n77_oo_rho0_rho0, n77_y1_rho0_lam, hRQ, n77_oo_rho0_rho0] at hA2
  have hQP : Q = n77_oo_lam 1 0 0 0 (n77_oo_Pg A B C D x a) := by
    simp [hQ, n77_oo_lam, n77_oo_Pg]
  have hMQ : n77_oo_MP (C / 2) s' Q.1 Q.2.1 Q.2.2 = n77_oo_MP (C / 2) s'
      (n77_oo_Pg A B C D x a).1 (n77_oo_Pg A B C D x a).2.1 (n77_oo_Pg A B C D x a).2.2 := by
    have := n77_oo_MP_int (C / 2) s' ((A * x + B) / (C * x + D)) (a / (C * x + D)) 0 1 0
    simpa [hQ, n77_oo_Pg] using this
  refine ⟨?_, ?_⟩
  · rw [hA2, hQP, n77_y1_lam_lam]
    exact n77_y1_lam_congr _ (by ring) (by ring) (by ring) (by ring)
  · have e1 : ((n77_oo_wOm u (x, a, 0)).map conj).map conj = n77_oo_wOm u (x, a, 0) := by
      ext i j; simp
    rw [e1] at hW2
    rw [hW2, hRQ]
    have hc : ∀ q : ℂ × ℂ × ℂ, (n77_oo_MP (C / 2) s' (n77_oo_rho0 q).1 (n77_oo_rho0 q).2.1
        (n77_oo_rho0 q).2.2).map conj = n77_oo_MP (C / 2) s' q.1 q.2.1 q.2.2 := by
      rintro ⟨q1, q2, q3⟩
      rw [n77_oo_rho0_eq]
      exact n77_oo_MP_conj (C / 2) s' q1 q2 q3
    rw [hc Q, hMQ]
    rfl

lemma n77_y2_im_upper {A B C D : ℤ} (hdet : A * D - B * C = 1) {x : ℂ} (hx : 0 < x.im) :
    0 < ((A * x + B) / (C * x + D)).im := by
  have h' := (n54_f_act_upper !![A, B; C, D] (by simp [Matrix.det_fin_two_of]; linarith)
    (P := (x, 0)) hx).2
  simpa only [n54_f_act, n54_f_den, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.empty_val', Matrix.cons_val_fin_one] using h'

/-- **Comparison for both signs** on `Im x > 0`. -/
theorem n77_y2_cmp_up {u : List n77_oo_Gen} {A B C D : ℤ}
    (hu : n77_oo_wmat u = !![A, B; C, D]) (heven : Even C) (_hC : C ≠ 0)
    {ps : List (ℤ × ℤ)} {n₁ : ℤ} (hW : n77_y1_Wd A B C D ps n₁) :
    ∃ m r s : ℤ, ∀ x : ℂ, 0 < x.im → ∀ a : ℂ,
      n77_oo_wact u (x, a, 0) = n77_oo_lam m (C / 2) r s (n77_oo_Pg A B C D x a) ∧
      n77_oo_wOm u (x, a, 0) = n77_y1_Om33 C ps n₁ (x, a) *
        n77_oo_MP (C / 2) s (n77_oo_Pg A B C D x a).1 (n77_oo_Pg A B C D x a).2.1
          (n77_oo_Pg A B C D x a).2.2 := by
  rcases hW with ⟨hp, hw, hpos⟩ | ⟨hn, hw, hpos⟩
  · simp only [n77_y1_Om33, hp, ↓reduceIte]
    exact n77_y2_cmp_pos_up hu heven hp hw hpos
  · have hn' : ¬0 < C := not_lt.2 hn.le
    simp only [n77_y1_Om33, hn', ↓reduceIte]
    exact n77_y2_cmp_neg_up hu heven hn hw hpos

/-- **The cocycle law on the upper half-plane**, for all signs. -/
theorem n77_y2_cocycle_upper {A₁ B₁ C₁ D₁ A₂ B₂ C₂ D₂ : ℤ} (h₁ : A₁ * D₁ - B₁ * C₁ = 1)
    (h₂ : A₂ * D₂ - B₂ * C₂ = 1) (e₁ : Even C₁) (e₂ : Even C₂) (hC₁ : C₁ ≠ 0) (hC₂ : C₂ ≠ 0)
    (hC₁₂ : C₁ * A₂ + D₁ * C₂ ≠ 0) {ps₁ ps₂ ps₁₂ : List (ℤ × ℤ)} {n₁ n₂ n₁₂ : ℤ}
    (hW₁ : n77_y1_Wd A₁ B₁ C₁ D₁ ps₁ n₁) (hW₂ : n77_y1_Wd A₂ B₂ C₂ D₂ ps₂ n₂)
    (hW₁₂ : n77_y1_Wd (A₁ * A₂ + B₁ * C₂) (A₁ * B₂ + B₁ * D₂) (C₁ * A₂ + D₁ * C₂)
      (C₁ * B₂ + D₁ * D₂) ps₁₂ n₁₂) :
    ∀ x : ℂ, 0 < x.im → ∀ a : ℂ,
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
  obtain ⟨m₁, r₁, s₁, H₁⟩ := n77_y2_cmp_up hu₁ e₁ hC₁ hW₁
  obtain ⟨m₂, r₂, s₂, H₂⟩ := n77_y2_cmp_up hu₂ e₂ hC₂ hW₂
  obtain ⟨m, r, s, H⟩ := n77_y2_cmp_up hu₁₂ e₁₂ hC₁₂ hW₁₂
  intro x hx a
  have hxi : x.im ≠ 0 := hx.ne'
  have hd₂ : (C₂ : ℂ) * x + D₂ ≠ 0 := slitPlane_ne_zero (n77_y1_slit_of_im hC₂ hxi)
  set R₂ := n77_oo_Pg A₂ B₂ C₂ D₂ x a with hR₂
  set R := n77_oo_Pg (A₁ * A₂ + B₁ * C₂) (A₁ * B₂ + B₁ * D₂) (C₁ * A₂ + D₁ * C₂)
    (C₁ * B₂ + D₁ * D₂) x a with hR
  obtain ⟨P₂, O₂⟩ := H₂ x hx a
  have hx₂ : 0 < R₂.1.im := n77_y2_im_upper h₂ hx
  obtain ⟨P₁, O₁⟩ := H₁ R₂.1 hx₂ R₂.2.1
  rw [n77_y1_Pg_comp hd₂ a] at P₁ O₁
  have P₁' : n77_oo_wact u₁ R₂ = n77_oo_lam m₁ (C₁ / 2) r₁ s₁ R := P₁
  have O₁' : n77_oo_wOm u₁ R₂ = n77_y1_Om33 C₁ ps₁ n₁ (R₂.1, R₂.2.1) *
      n77_oo_MP (C₁ / 2) s₁ R.1 R.2.1 R.2.2 := O₁
  obtain ⟨P, O⟩ := H x hx a
  have hRi : R.1.im ≠ 0 := (n77_y2_im_upper h₁₂ hx).ne'
  have gR : n77_oo_goodP R.1 R.2.2 := n77_oo_goodP_zero hRi
  have gR₂ : n77_oo_goodP R₂.1 R₂.2.2 := n77_oo_goodP_zero hx₂.ne'
  have gw : n77_oo_wgood u₁ R₂ := n77_oo_wgood_zero u₁ hx₂.ne' R₂.2.1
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


/-- **Part II paper (papers/zfamily-2-modular-group), Corollary 10.9, last sentence, on the whole
domain U.** Let `g₁ = (A₁ B₁; C₁ D₁)`, `g₂ = (A₂ B₂; C₂ D₂) ∈ Γ₀(2)` be such that none of `g₁`,
`g₂`, `g₁g₂` is `±Tⁿ` (lower left entries `C₁`, `C₂`, `C₁₂ = C₁A₂ + D₁C₂` are `≠ 0`), and let
`Ω_g` be the v33 `Γ₀(2)` cocycle along positive words (`n77_y1_Om33`, `n77_y1_Wd`). Then
`Ω_{g₁g₂}(P) = Ω_{g₂}(P)·Ω_{g₁}(g₂·P)`, `P = (x, a)`, exactly, for all `a` and all `x` in
`U = {x : x ∈ D_{g₂}, g₂·x ∈ D_{g₁}, x ∈ D_{g₁g₂}}` (`n77_y1_U`), with no connectivity
hypothesis.

Scope: Lean points `(x, a)`. The paper's "up to rational matrices `𝐌_{n,s}` at the end point"
is sharpened: the matrices cancel. On `ℍ⁻` this is `n77_y1_cocycle_lower`; on `ℍ⁺` it is
`n77_y2_cocycle_upper`, whose input, Corollary 142 on `ℍ⁺` (`n77_y2_cmp_pos_up`), is obtained as
in the paper ("`D_g` is connected") by continuing the comparison across one real point of
`D_g` with the holomorphy of the canonical word at `c₀ = 0` (`n58_y_cor_yq`); at real points of
`U` the law is `n77_y1_cor109_cocycle` (c). Supersedes the connectivity hypotheses of
`n77_y1_cor109_cocycle` (b), (c). -/
theorem n77_y2_cor109_cocycle (A₁ B₁ C₁ D₁ A₂ B₂ C₂ D₂ : ℤ) (h₁ : A₁ * D₁ - B₁ * C₁ = 1)
    (h₂ : A₂ * D₂ - B₂ * C₂ = 1) (e₁ : Even C₁) (e₂ : Even C₂) (hC₁ : C₁ ≠ 0) (hC₂ : C₂ ≠ 0)
    (hC₁₂ : C₁ * A₂ + D₁ * C₂ ≠ 0) {ps₁ ps₂ ps₁₂ : List (ℤ × ℤ)} {n₁ n₂ n₁₂ : ℤ}
    (hW₁ : n77_y1_Wd A₁ B₁ C₁ D₁ ps₁ n₁) (hW₂ : n77_y1_Wd A₂ B₂ C₂ D₂ ps₂ n₂)
    (hW₁₂ : n77_y1_Wd (A₁ * A₂ + B₁ * C₂) (A₁ * B₂ + B₁ * D₂) (C₁ * A₂ + D₁ * C₂)
      (C₁ * B₂ + D₁ * D₂) ps₁₂ n₁₂) :
    ∀ x ∈ n77_y1_U A₁ B₁ C₁ D₁ A₂ B₂ C₂ D₂, ∀ a : ℂ,
      n77_y1_Om33 (C₁ * A₂ + D₁ * C₂) ps₁₂ n₁₂ (x, a) =
        n77_y1_Om33 C₂ ps₂ n₂ (x, a) *
          n77_y1_Om33 C₁ ps₁ n₁ (n54_f_act !![A₂, B₂; C₂, D₂] (x, a)) := by
  intro x hx a
  rcases lt_trichotomy x.im 0 with h | h | h
  · exact n77_y1_cocycle_lower h₁ h₂ e₁ e₂ hC₁ hC₂ hC₁₂ hW₁ hW₂ hW₁₂ x h a
  · have hxr : x = ((x.re : ℝ) : ℂ) := Complex.ext (by simp) (by simp [h])
    have hU := hx
    rw [hxr] at hU
    exact (n77_y1_cor109_cocycle A₁ B₁ C₁ D₁ A₂ B₂ C₂ D₂ h₁ h₂ e₁ e₂ hC₁ hC₂ hC₁₂ hW₁ hW₂
      hW₁₂).2.2 ⟨x.re, (n77_y1_U_real x.re).1 hU⟩ x hx a
  · exact n77_y2_cocycle_upper h₁ h₂ e₁ e₂ hC₁ hC₂ hC₁₂ hW₁ hW₂ hW₁₂ x h a

end MockTheta.N77
