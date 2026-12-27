module

public import MockTheta.N77Y1Star
import Mathlib.Tactic

/-!
# Part II, Corollary 10.9: the comparison on the lower half-plane, both signs

* `n77_y1_T306_zero`: Theorem 306 (iii) at `c₀ = 0` at every `x` with `Im x ≠ 0` (the
  neighbourhood condition of `n77_oo_T306_iii` holds there);
* `n77_y1_cmp`: for `g = (A B; C D) ∈ Γ₀(2)` with `C ≠ 0`, any word `u` of `g` and the v33
  cocycle `Ω_g^{v33}` (Theorem 24 (i) for `C > 0`, (iii) for `C < 0`): on `Im x < 0`,
  `u·(x, a, 0) = λ_{m, C/2; r, s}(P_g)` and `Ω_u(x, a, 0) = Ω_g^{v33}(x, a)·𝐌_{C/2, s}(P_g)`.
-/

@[expose] public section

open Complex Set Filter Topology Metric
open scoped Real ComplexConjugate MatrixGroups

noncomputable section

namespace MockTheta.N77

open MockTheta.Z9 MockTheta.N34 MockTheta.N37 MockTheta.N39 MockTheta.N54 MockTheta.N58
  QSeries.Analytic QSeries.Modular

/-! ### Openness of the fine conditions in all variables -/

section Open

variable {X : Type*} [TopologicalSpace X]

lemma n77_y1_gact_cont (g : n77_oo_Gen) {f : X → ℂ × ℂ × ℂ} {t : X}
    (hf : ContinuousAt f t) (hx : g = .S ∨ g = .Si → (f t).1 ≠ 0) :
    ContinuousAt (fun u ↦ n77_oo_gact g (f u)) t := by
  have h1 : ContinuousAt (fun u ↦ (f u).1) t := continuousAt_fst.comp hf
  have h2 : ContinuousAt (fun u ↦ (f u).2.1) t :=
    (continuous_fst.comp continuous_snd).continuousAt.comp hf
  have h3 : ContinuousAt (fun u ↦ (f u).2.2) t :=
    (continuous_snd.comp continuous_snd).continuousAt.comp hf
  cases g with
  | S =>
    have h0 := hx (Or.inl rfl)
    simp only [n77_oo_gact, n37_Sa, n37_Sc]
    exact (continuousAt_const.div h1 h0).prodMk
      ((((h2.sub continuousAt_const).div h1 h0).add continuousAt_const).prodMk
        (((h3.add continuousAt_const).div h1 h0).add continuousAt_const))
  | Si =>
    have h0 := hx (Or.inr rfl)
    simp only [n77_oo_gact, n77_oo_Sia, n77_oo_Sic]
    exact (continuousAt_const.div h1 h0).prodMk
      ((continuousAt_const.sub ((h2.sub continuousAt_const).div h1 h0)).prodMk
        (((continuousAt_const.sub h3).div h1 h0).sub continuousAt_const))
  | T => simp only [n77_oo_gact]; exact (h1.add continuousAt_const).prodMk (h2.prodMk h3)
  | Ti => simp only [n77_oo_gact]; exact (h1.sub continuousAt_const).prodMk (h2.prodMk h3)

lemma n77_y1_R_cont {f : X → ℂ × ℂ × ℂ} {u : X} (hf : ContinuousAt f u) (hX : (f u).1 ≠ 0) :
    ContinuousAt (fun v ↦ (n77_oo_RX (f v).1, n77_oo_RA (f v).1 (f v).2.1,
      n77_oo_RC (f v).1 (f v).2.2)) u := by
  have h1 : ContinuousAt (fun v ↦ (f v).1) u := continuousAt_fst.comp hf
  have h2 : ContinuousAt (fun v ↦ (f v).2.1) u :=
    (continuous_fst.comp continuous_snd).continuousAt.comp hf
  have h3 : ContinuousAt (fun v ↦ (f v).2.2) u :=
    (continuous_snd.comp continuous_snd).continuousAt.comp hf
  have cj : ∀ {g : X → ℂ}, ContinuousAt g u → ContinuousAt (fun v ↦ starRingEnd ℂ (g v)) u :=
    fun hg ↦ Complex.continuous_conj.continuousAt.comp hg
  unfold n77_oo_RX n77_oo_RA n77_oo_RC n37_Sa n37_Sc
  refine ContinuousAt.prodMk (cj (continuousAt_const.div h1 hX)).neg
    (ContinuousAt.prodMk (continuousAt_const.sub (cj (((h2.sub continuousAt_const).div h1 hX).add
      continuousAt_const))) (cj (((h3.add continuousAt_const).div h1 hX).add
      continuousAt_const)).neg)

lemma n77_y1_lfine_ev {g : n77_oo_Gen} {f : X → ℂ × ℂ × ℂ} {t : X} (hf : ContinuousAt f t)
    (h : n77_oo_lfine g (f t)) : ∀ᶠ u in 𝓝 t, n77_oo_lfine g (f u) := by
  have m := fun {φ : X → ℂ × ℂ × ℂ} (hφ : ContinuousAt φ t) (hm : φ t ∈ n39_Om) ↦
    hφ.preimage_mem_nhds (n39_Om_open.mem_nhds hm)
  cases g with
  | S =>
    have h0 := n77_oo_lfine_ne h (Or.inl rfl)
    filter_upwards [m hf h.1, m (n77_y1_R_cont hf h0) h.2] with u h1 h2
    exact ⟨h1, h2⟩
  | Si =>
    have h0 := n77_oo_lfine_ne h (Or.inr rfl)
    have hS := n77_y1_gact_cont .Si hf fun _ ↦ h0
    have hR : ContinuousAt (fun u ↦ (-(starRingEnd ℂ (f u).1), 1 - starRingEnd ℂ (f u).2.1,
        -(starRingEnd ℂ (f u).2.2))) t := by
      have hc : Continuous (fun p : ℂ × ℂ × ℂ ↦ (-(starRingEnd ℂ p.1), 1 - starRingEnd ℂ p.2.1,
          -(starRingEnd ℂ p.2.2))) := by fun_prop
      exact hc.continuousAt.comp hf
    filter_upwards [m hS h.1, m hR h.2] with u h1 h2
    exact ⟨h1, h2⟩
  | T => exact Eventually.of_forall fun _ ↦ trivial
  | Ti => exact Eventually.of_forall fun _ ↦ trivial

lemma n77_y1_wact_cont {w : List n77_oo_Gen} :
    ∀ {f : X → ℂ × ℂ × ℂ} {t : X}, ContinuousAt f t → n77_oo_wfine w (f t) →
      ContinuousAt (fun u ↦ n77_oo_wact w (f u)) t := by
  induction w with
  | nil => intro f t hf _; exact hf
  | cons g w ih =>
    intro f t hf h
    exact ih (n77_y1_gact_cont g hf (n77_oo_lfine_hx h.1)) h.2

lemma n77_y1_wfine_ev {w : List n77_oo_Gen} :
    ∀ {f : X → ℂ × ℂ × ℂ} {t : X}, ContinuousAt f t → n77_oo_wfine w (f t) →
      ∀ᶠ u in 𝓝 t, n77_oo_wfine w (f u) := by
  induction w with
  | nil => intro f t _ _; exact Eventually.of_forall fun _ ↦ trivial
  | cons g w ih =>
    intro f t hf h
    filter_upwards [n77_y1_lfine_ev hf h.1,
      ih (n77_y1_gact_cont g hf (n77_oo_lfine_hx h.1)) h.2] with u h1 h2
    exact ⟨h1, h2⟩

lemma n77_y1_Mfine_ev {s : ℤ} {f : X → ℂ × ℂ × ℂ} {t : X} (hf : ContinuousAt f t)
    (h : n77_oo_Mfine s (f t)) : ∀ᶠ u in 𝓝 t, n77_oo_Mfine s (f u) := by
  have hc : ∀ j : ℕ, ContinuousAt (fun u ↦ n34_l_yv (f u).1 (f u).2.2 * z9_Q (f u).1 ^ j) t := by
    intro j
    have h1 : ContinuousAt (fun u ↦ (f u).1) t := continuousAt_fst.comp hf
    have h3 : ContinuousAt (fun u ↦ (f u).2.2) t :=
      (continuous_snd.comp continuous_snd).continuousAt.comp hf
    unfold n34_l_yv z9_Q
    fun_prop
  have hev : ∀ j ∈ Finset.range s.toNat, ∀ᶠ u in 𝓝 t,
      n34_l_yv (f u).1 (f u).2.2 * z9_Q (f u).1 ^ j ≠ 1 := fun j hj ↦
    (hc j).eventually_ne (h j (by simp at hj; omega))
  filter_upwards [(Filter.eventually_all_finset _).2 hev] with u hu j hj
  exact hu j (by simp; omega)

end Open

lemma n77_y1_Mfine_of_goodP {p : ℂ × ℂ × ℂ} (h : n77_oo_goodP p.1 p.2.2) (s : ℤ) :
    n77_oo_Mfine s p := fun j _ ↦ by
  have := h j
  rwa [zpow_natCast] at this

/-- The neighbourhood condition of Theorem 306 from the conditions at one point `(x, 0)`. -/
lemma n77_y1_Tfine_ball {w₁ w₂ : List n77_oo_Gen} {s : ℤ} {x : ℂ}
    (h₁ : n77_oo_wfine w₁ (x, 0, 0)) (h₂ : n77_oo_wfine w₂ (x, 0, 0))
    (hM : n77_oo_Mfine s (n77_oo_wact w₂ (x, 0, 0))) :
    ∃ ε > 0, ∀ᶠ c in 𝓝 (0 : ℂ), ∀ x' ∈ ball x ε, n77_oo_Tfine w₁ w₂ s x' c := by
  set f : ℂ × ℂ → ℂ × ℂ × ℂ := fun q ↦ (q.1, 0, q.2) with hfd
  have hf : Continuous f := by fun_prop
  have ev : ∀ᶠ q in 𝓝 ((x, 0) : ℂ × ℂ), n77_oo_Tfine w₁ w₂ s q.1 q.2 := by
    have e1 := n77_y1_wfine_ev (w := w₁) (f := f) (t := (x, 0)) hf.continuousAt h₁
    have e2 := n77_y1_wfine_ev (w := w₂) (f := f) (t := (x, 0)) hf.continuousAt h₂
    have e3 := n77_y1_Mfine_ev (s := s)
      (n77_y1_wact_cont (w := w₂) (f := f) (t := (x, 0)) hf.continuousAt h₂) hM
    filter_upwards [e1, e2, e3] with q a b c
    exact ⟨a, b, c⟩
  rw [nhds_prod_eq] at ev
  obtain ⟨U, hU, V, hV, hUV⟩ := mem_prod_iff.1 ev
  obtain ⟨ε, hε, hb⟩ := Metric.mem_nhds_iff.1 hU
  refine ⟨ε, hε, ?_⟩
  filter_upwards [hV] with c hc x' hx'
  exact hUV (mk_mem_prod (hb hx') hc)

/-- **Theorem 306 (iii) at `c₀ = 0`** at every `x` with `Im x ≠ 0`. -/
theorem n77_y1_T306_zero {u₁ u₂ u₁₂ : List n77_oo_Gen}
    (hw : n77_oo_wmat u₁ * n77_oo_wmat u₂ = n77_oo_wmat u₁₂) :
    ∃ r₀ s₀ : ℤ, (∀ p : ℂ × ℂ × ℂ, p.1.im ≠ 0 →
      n77_oo_wact u₁ (n77_oo_wact u₂ p) = n77_oo_lam 0 0 r₀ s₀ (n77_oo_wact u₁₂ p)) ∧
    ∀ x : ℂ, x.im ≠ 0 → ∀ a : ℂ,
      n77_oo_wOm u₂ (x, a, 0) * n77_oo_wOm u₁ (n77_oo_wact u₂ (x, a, 0)) =
        n77_oo_wOm u₁₂ (x, a, 0) *
          n77_oo_MP 0 s₀ (n77_oo_wact u₁₂ (x, a, 0)).1 (n77_oo_wact u₁₂ (x, a, 0)).2.1
            (n77_oo_wact u₁₂ (x, a, 0)).2.2 := by
  obtain ⟨h1, h2⟩ := n77_oo_T306_iii hw
  obtain ⟨⟨r₀, s₀⟩, hrel, -⟩ := h1
  refine ⟨r₀, s₀, hrel, fun x hx a ↦ ?_⟩
  obtain ⟨ε, hε, hU⟩ := n77_y1_Tfine_ball (s := s₀) (n77_y1_wfine_zero (u₂ ++ u₁) hx 0)
    (n77_y1_wfine_zero u₁₂ hx 0)
    (n77_y1_Mfine_of_goodP (n77_oo_wgood_end (n77_oo_wgood_zero u₁₂ hx 0)) s₀)
  exact (h2 r₀ s₀ hrel).1 x 0 ε hε hU a

/-! ### Words exist -/

lemma n77_y1_word_exists (M : Matrix (Fin 2) (Fin 2) ℤ) (hM : M.det = 1) :
    ∃ u : List n77_oo_Gen, n77_oo_wmat u = M := by
  obtain ⟨γ, hγM⟩ : ∃ γ : SL(2, ℤ), (γ : Matrix (Fin 2) (Fin 2) ℤ) = M := ⟨⟨M, hM⟩, rfl⟩
  rw [← hγM]
  clear hγM hM
  have hγ : γ ∈ (Subgroup.closure ({ModularGroup.S, ModularGroup.T} :
      Set SL(2, ℤ))).toSubmonoid := by
    rw [SpecialLinearGroup.SL2Z_generators]; exact Subgroup.mem_top γ
  rw [Subgroup.closure_toSubmonoid] at hγ
  induction hγ using Submonoid.closure_induction with
  | one => exact ⟨[], by simp [n77_oo_wmat]⟩
  | mul g h _ _ hg hh =>
    obtain ⟨u, hu⟩ := hg
    obtain ⟨v, hv⟩ := hh
    exact ⟨v ++ u, by rw [n77_oo_wmat_append, hu, hv, Matrix.SpecialLinearGroup.coe_mul]⟩
  | mem g hg =>
    rcases hg with hg | hg
    · rcases hg with rfl | rfl
      · exact ⟨[.S], by simp [n77_oo_wmat, n77_oo_gmat, ModularGroup.coe_S]⟩
      · exact ⟨[.T], by simp [n77_oo_wmat, n77_oo_gmat, ModularGroup.coe_T]⟩
    · rw [Set.mem_inv] at hg
      rcases hg with hg | hg
      · refine ⟨[.Si], ?_⟩
        rw [← inv_inv g, hg]
        simp [n77_oo_wmat, n77_oo_gmat, ModularGroup.coe_S, Matrix.SpecialLinearGroup.coe_inv,
          Matrix.adjugate_fin_two]
      · refine ⟨[.Ti], ?_⟩
        rw [← inv_inv g, hg, ModularGroup.coe_T_inv]
        simp [n77_oo_wmat, n77_oo_gmat]

/-! ### The v33 cocycle for both signs -/

/-- The v33 `Γ₀(2)` cocycle `Ω_g^{v33}` (Theorem 24 of v33) along the word `(ps, n₀)`: for
`C > 0` the product `n54_f_OmW` along the word of `g`, for `C < 0` its reflection
`n54_f_OmC` (`conj Ω_{g*}(−ā, −x̄)`, `(ps, n₀)` a word of `g* = (A −B; −C D)`). -/
def n77_y1_Om33 (C : ℤ) (ps : List (ℤ × ℤ)) (n₀ : ℤ) (P : ℂ × ℂ) : Matrix (Fin 3) (Fin 3) ℂ :=
  if 0 < C then n54_f_OmW ps n₀ P else n54_f_OmC ps n₀ P

/-- `(ps, n₀)` is a positive word (Lemma W of v33 with the positivity of `n54_f_wordPos`) of `g`
if `C > 0`, of `g* = (A −B; −C D)` if `C < 0`. -/
def n77_y1_Wd (A B C D : ℤ) (ps : List (ℤ × ℤ)) (n₀ : ℤ) : Prop :=
  (0 < C ∧ wordSigma ps n₀ = !![A, B; C, D] ∧
    ∀ t ∈ ps.tails, ∀ p l, t = p :: l → n54_f_StepPos C D n₀ p l) ∨
  (C < 0 ∧ wordSigma ps n₀ = !![A, -B; -C, D] ∧
    ∀ t ∈ ps.tails, ∀ p l, t = p :: l → n54_f_StepPos (-C) D n₀ p l)

lemma n77_y1_Wd_exists {A B C D : ℤ} (hdet : A * D - B * C = 1) (heven : Even C) (hC : C ≠ 0) :
    ∃ ps n₀, n77_y1_Wd A B C D ps n₀ := by
  rcases lt_or_gt_of_ne hC with hC | hC
  · obtain ⟨ps, n₀, hw, -, hpos⟩ :=
      n54_f_wordPos A (-B) (-C) D (by linear_combination hdet) (by omega) heven.neg
    exact ⟨ps, n₀, Or.inr ⟨hC, hw.symm, hpos⟩⟩
  · obtain ⟨ps, n₀, hw, -, hpos⟩ := n54_f_wordPos A B C D hdet hC heven
    exact ⟨ps, n₀, Or.inl ⟨hC, hw.symm, hpos⟩⟩

lemma n77_y1_slit_of_im {C D : ℤ} (hC : C ≠ 0) {x : ℂ} (hx : x.im ≠ 0) :
    (C : ℂ) * x + D ∈ slitPlane :=
  mem_slitPlane_iff.2 (Or.inr (by simp [hC, hx]))

lemma n77_y1_lower_open : IsOpen {x : ℂ | x.im < 0} := isOpen_lt continuous_im continuous_const

lemma n77_y1_lower_pre : IsPreconnected {x : ℂ | x.im < 0} :=
  (convex_halfSpace_im_lt 0).isPreconnected

lemma n77_y1_Pg_add1 {A B C D : ℤ} (hdet : A * D - B * C = 1) {x : ℂ}
    (hd : (C : ℂ) * x + D ≠ 0) (a : ℂ) :
    n77_oo_Pg A B C D x (a + 1) = n77_oo_lam A (-C) 0 0 (n77_oo_Pg A B C D x a) := by
  have hdet' : (A : ℂ) * D - B * C = 1 := by exact_mod_cast hdet
  simp only [n77_oo_Pg, n77_oo_lam, Prod.mk.injEq]
  refine ⟨trivial, ?_, by simp⟩
  push_cast
  generalize hdd : (C : ℂ) * x + D = d at hd ⊢
  field_simp
  linear_combination -hdet' + (A : ℂ) * hdd

lemma n77_y1_odd_A {A B C D : ℤ} (hdet : A * D - B * C = 1) (heven : Even C) :
    1 - A = 2 * ((1 - A) / 2) := by
  have hAodd : Odd A := by
    have h1 : Odd (A * D) := by
      have : A * D = B * C + 1 := by linarith
      rw [this]; exact (heven.mul_left B).add_one
    exact (Int.odd_mul.1 h1).1
  obtain ⟨k, hk⟩ := hAodd
  omega

/-- **Comparison for `C > 0`** on `Im x < 0` (Corollary 142 with `V = ℍ⁻`, no hypotheses). -/
theorem n77_y1_cmp_pos {u : List n77_oo_Gen} {A B C D : ℤ}
    (hu : n77_oo_wmat u = !![A, B; C, D]) (heven : Even C) (hC : C ≠ 0)
    {ps : List (ℤ × ℤ)} {n₁ : ℤ} (hw : wordSigma ps n₁ = !![A, B; C, D])
    (hpos : ∀ t ∈ ps.tails, ∀ p l, t = p :: l → n54_f_StepPos C D n₁ p l) :
    ∃ m r s : ℤ, ∀ x : ℂ, x.im < 0 → ∀ a : ℂ,
      n77_oo_wact u (x, a, 0) = n77_oo_lam m (C / 2) r s (n77_oo_Pg A B C D x a) ∧
      n77_oo_wOm u (x, a, 0) = n54_f_OmW ps n₁ (x, a) *
        n77_oo_MP (C / 2) s (n77_oo_Pg A B C D x a).1 (n77_oo_Pg A B C D x a).2.1
          (n77_oo_Pg A B C D x a).2.2 := by
  have hdet := n77_oo_wmat_det u
  rw [hu, Matrix.det_fin_two_of] at hdet
  have hm := n77_y1_odd_A hdet heven
  have hn : C = 2 * (C / 2) := (Int.two_mul_ediv_two_of_even heven).symm
  obtain ⟨⟨r, s⟩, hrel, -⟩ := n77_oo_C142_pt hu heven hm hn
  refine ⟨(1 - A) / 2, r, s, fun x hx a ↦ ⟨hrel x a hx.ne, ?_⟩⟩
  refine n77_oo_C142_main hu hw hpos hrel n77_y1_lower_open n77_y1_lower_pre
    (fun x hx ↦ n77_y1_slit_of_im hC (ne_of_lt hx)) ⟨-I, by simp⟩
    (fun x' hx' ↦ ⟨n77_y1_wfine_zero u (ne_of_lt hx') 0, ?_⟩) x hx a
  have hX : (n77_oo_Pg A B C D x' 0).1.im ≠ 0 := by
    have e := congrArg (·.1) (hrel x' 0 (ne_of_lt hx'))
    simp only [n77_oo_lam] at e
    rw [← e]; exact n77_oo_wact_im u (p := (x', 0, 0)) (ne_of_lt hx')
  exact n77_y1_Mfine_of_goodP (p := n77_oo_Pg A B C D x' 0) (n77_oo_goodP_zero hX) s

lemma n77_y1_lam_congr {m n r s m' n' r' s' : ℤ} (p : ℂ × ℂ × ℂ) (h1 : m = m') (h2 : n = n')
    (h3 : r = r') (h4 : s = s') : n77_oo_lam m n r s p = n77_oo_lam m' n' r' s' p := by
  subst h1 h2 h3 h4; rfl

/-- **Comparison for `C < 0`** on `Im x < 0`, by reflection (Corollary 142 for `g*` at
`ρ₀P`, the reflected word, Lemma C of v37 for the shift `a ↦ a + 1`). -/
theorem n77_y1_cmp_neg {u : List n77_oo_Gen} {A B C D : ℤ}
    (hu : n77_oo_wmat u = !![A, B; C, D]) (heven : Even C) (hC : C ≠ 0)
    {ps : List (ℤ × ℤ)} {n₁ : ℤ} (hw : wordSigma ps n₁ = !![A, -B; -C, D])
    (hpos : ∀ t ∈ ps.tails, ∀ p l, t = p :: l → n54_f_StepPos (-C) D n₁ p l) :
    ∃ m r s : ℤ, ∀ x : ℂ, x.im < 0 → ∀ a : ℂ,
      n77_oo_wact u (x, a, 0) = n77_oo_lam m (C / 2) r s (n77_oo_Pg A B C D x a) ∧
      n77_oo_wOm u (x, a, 0) = n54_f_OmC ps n₁ (x, a) *
        n77_oo_MP (C / 2) s (n77_oo_Pg A B C D x a).1 (n77_oo_Pg A B C D x a).2.1
          (n77_oo_Pg A B C D x a).2.2 := by
  have hdet := n77_oo_wmat_det u
  rw [hu, Matrix.det_fin_two_of] at hdet
  have hdet' : (A : ℂ) * D - B * C = 1 := by exact_mod_cast hdet
  have hu' := n77_y1_wmat_sw hu
  obtain ⟨m', r', s', H⟩ := n77_y1_cmp_pos hu' heven.neg (by omega) hw hpos
  have hC2 : -C / 2 = -(C / 2) := Int.neg_ediv_of_dvd (even_iff_two_dvd.1 heven)
  have hCC : C + -(C / 2) = C / 2 := by obtain ⟨k, hk⟩ := heven; omega
  refine ⟨1 - m' - A, -r', s', fun x hx a ↦ ?_⟩
  have hxi : x.im ≠ 0 := ne_of_lt hx
  have hd : (C : ℂ) * x + D ≠ 0 := slitPlane_ne_zero (n77_y1_slit_of_im hC hxi)
  set x' : ℂ := -conj x with hx'd
  have hx' : x'.im < 0 := by simpa [x'] using hx
  have hd' : ((-C : ℤ) : ℂ) * x' + D ≠ 0 :=
    slitPlane_ne_zero (n77_y1_slit_of_im (by omega) (ne_of_lt hx'))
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
    rw [← e]; exact n77_oo_wact_im (n77_y1_sw u) (p := (x', 1 - conj a, 0)) (ne_of_lt hx')
  have gRs : n77_oo_goodP Rs.1 Rs.2.2 := n77_oo_goodP_zero hXs
  have hD' : ((-C : ℤ) : ℂ) * x' + D ∈ slitPlane := n77_y1_slit_of_im (by omega) (ne_of_lt hx')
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

/-- **Comparison for both signs** on `Im x < 0`. -/
theorem n77_y1_cmp {u : List n77_oo_Gen} {A B C D : ℤ}
    (hu : n77_oo_wmat u = !![A, B; C, D]) (heven : Even C) (hC : C ≠ 0)
    {ps : List (ℤ × ℤ)} {n₁ : ℤ} (hW : n77_y1_Wd A B C D ps n₁) :
    ∃ m r s : ℤ, ∀ x : ℂ, x.im < 0 → ∀ a : ℂ,
      n77_oo_wact u (x, a, 0) = n77_oo_lam m (C / 2) r s (n77_oo_Pg A B C D x a) ∧
      n77_oo_wOm u (x, a, 0) = n77_y1_Om33 C ps n₁ (x, a) *
        n77_oo_MP (C / 2) s (n77_oo_Pg A B C D x a).1 (n77_oo_Pg A B C D x a).2.1
          (n77_oo_Pg A B C D x a).2.2 := by
  rcases hW with ⟨hp, hw, hpos⟩ | ⟨hn, hw, hpos⟩
  · simp only [n77_y1_Om33, hp, ↓reduceIte]
    exact n77_y1_cmp_pos hu heven hC hw hpos
  · have hn' : ¬0 < C := not_lt.2 hn.le
    simp only [n77_y1_Om33, hn', ↓reduceIte]
    exact n77_y1_cmp_neg hu heven hC hw hpos

end MockTheta.N77
