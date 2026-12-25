module

public import MockTheta.N77OP306K
import Mathlib.Tactic

/-!
# v275 Theorem 306 (iv): the normalized cocycle and the strict cocycle on `Γ_θ`

`α_g = ½(AB mod 2)`, `β_g = ½(CD mod 2)`, and the canonical action
`g ⋆ (a₀, κ, x) = (a₀/(Cx+D), κ/(Cx+D) + α_g + β_g·(g·x), g·x)`, in Lean coordinates
`(x, a, c₀)` with `a₀ = a − ½`, `κ = c₀ + x/2` (`n77_oo_star`).
-/

@[expose] public section

open Complex Set Filter Topology Metric
open scoped Real ComplexConjugate

noncomputable section

namespace MockTheta.N77

open MockTheta.Z9 MockTheta.N34 MockTheta.N37 MockTheta.N39 MockTheta.N54 QSeries.Analytic

/-- `α_g = ½(AB mod 2)`. -/
def n77_oo_al (g : Matrix (Fin 2) (Fin 2) ℤ) : ℂ := ((g 0 0 * g 0 1 % 2 : ℤ) : ℂ) / 2

/-- `β_g = ½(CD mod 2)`. -/
def n77_oo_be (g : Matrix (Fin 2) (Fin 2) ℤ) : ℂ := ((g 1 0 * g 1 1 % 2 : ℤ) : ℂ) / 2

/-- The canonical action `g ⋆ P` in coordinates `(x, a, c₀)`. -/
def n77_oo_star (g : Matrix (Fin 2) (Fin 2) ℤ) (p : ℂ × ℂ × ℂ) : ℂ × ℂ × ℂ :=
  ((g 0 0 * p.1 + g 0 1) / (g 1 0 * p.1 + g 1 1),
    1 / 2 + (p.2.1 - 1 / 2) / (g 1 0 * p.1 + g 1 1),
    (p.2.2 + p.1 / 2) / (g 1 0 * p.1 + g 1 1) + n77_oo_al g +
      (n77_oo_be g - 1 / 2) * ((g 0 0 * p.1 + g 0 1) / (g 1 0 * p.1 + g 1 1)))

lemma n77_oo_even_split {U n : ℤ} (h : Even (U - n)) : ∃ r : ℤ, U = 2 * r + n % 2 := by
  obtain ⟨k, hk⟩ := h
  refine ⟨k + n / 2, ?_⟩
  omega

/-- **`ĝ·P = τ₁^{r_g}τ_x^{s_g}(g ⋆ P)`** with unique `(r_g, s_g) ∈ ℤ²`. -/
theorem n77_oo_star_rel (w : List n77_oo_Gen) :
    ∃! rs : ℤ × ℤ, ∀ p : ℂ × ℂ × ℂ, p.1.im ≠ 0 →
      n77_oo_wact w p = n77_oo_lam 0 0 rs.1 rs.2 (n77_oo_star (n77_oo_wmat w) p) := by
  obtain ⟨U, V, hU, hV, hf⟩ := n77_oo_wact_form w
  obtain ⟨r, hr⟩ := n77_oo_even_split hU
  obtain ⟨s, hs⟩ := n77_oo_even_split hV
  have hex : ∀ p : ℂ × ℂ × ℂ, p.1.im ≠ 0 →
      n77_oo_wact w p = n77_oo_lam 0 0 r s (n77_oo_star (n77_oo_wmat w) p) := by
    rintro ⟨x, a, c⟩ hx
    rw [hf x a c hx]
    have hr' : (U : ℂ) = 2 * r + ((n77_oo_wmat w 0 0 * n77_oo_wmat w 0 1 % 2 : ℤ) : ℂ) := by
      exact_mod_cast hr
    have hs' : (V : ℂ) = 2 * s + ((n77_oo_wmat w 1 0 * n77_oo_wmat w 1 1 % 2 : ℤ) : ℂ) := by
      exact_mod_cast hs
    simp only [n77_oo_form, n77_oo_star, n77_oo_lam, n77_oo_al, n77_oo_be, Prod.mk.injEq,
      Int.cast_zero, add_zero, zero_mul]
    refine ⟨trivial, trivial, ?_⟩
    rw [hr', hs']
    ring
  refine ⟨(r, s), hex, fun rs h ↦ ?_⟩
  have hp : ((I, (0 : ℂ), (0 : ℂ)) : ℂ × ℂ × ℂ).1.im ≠ 0 := by simp
  have hq : (n77_oo_star (n77_oo_wmat w) (I, 0, 0)).1.im ≠ 0 := by
    have e := congrArg (·.1) (hex _ hp)
    simp only [n77_oo_lam] at e
    rw [← e]; exact n77_oo_wact_im w hp
  obtain ⟨h1, h2⟩ := n77_oo_lam_uniq hq ((h _ hp).symm.trans (hex _ hp))
  exact Prod.ext h1 h2

/-- The shift `(r_g, s_g)` of a word relative to `g ⋆ P`. -/
lemma n77_oo_star_shift {w w' : List n77_oo_Gen} (hw : n77_oo_wmat w = n77_oo_wmat w')
    {r s r' s' r₀ s₀ : ℤ}
    (h : ∀ p : ℂ × ℂ × ℂ, p.1.im ≠ 0 →
      n77_oo_wact w p = n77_oo_lam 0 0 r s (n77_oo_star (n77_oo_wmat w) p))
    (h' : ∀ p : ℂ × ℂ × ℂ, p.1.im ≠ 0 →
      n77_oo_wact w' p = n77_oo_lam 0 0 r' s' (n77_oo_star (n77_oo_wmat w') p))
    (hrel : ∀ p : ℂ × ℂ × ℂ, p.1.im ≠ 0 →
      n77_oo_wact w p = n77_oo_lam 0 0 r₀ s₀ (n77_oo_wact w' p)) : s = s₀ + s' := by
  have hp : ((I, (0 : ℂ), (0 : ℂ)) : ℂ × ℂ × ℂ).1.im ≠ 0 := by simp
  have hq : (n77_oo_star (n77_oo_wmat w) (I, 0, 0)).1.im ≠ 0 := by
    have e := congrArg (·.1) (h _ hp)
    simp only [n77_oo_lam] at e
    rw [← e]; exact n77_oo_wact_im w hp
  have e := (h _ hp).symm.trans ((hrel _ hp).trans (by rw [h' _ hp, n77_oo_lam_lam, ← hw]))
  exact (n77_oo_lam_uniq hq e).2

/-- The relation `ŵ·P = τ₁^{r₀}τ_x^{s₀}(ŵ′·P)` extends to real `x` where both words are given by
their formulas (by continuity from `x + it`, `t → 0⁺`). -/
lemma n77_oo_wrel_all {w w' : List n77_oo_Gen} {r₀ s₀ : ℤ}
    (hrel : ∀ p : ℂ × ℂ × ℂ, p.1.im ≠ 0 →
      n77_oo_wact w p = n77_oo_lam 0 0 r₀ s₀ (n77_oo_wact w' p))
    {p : ℂ × ℂ × ℂ} (h₁ : n77_oo_wfine w p) (h₂ : n77_oo_wfine w' p) :
    n77_oo_wact w p = n77_oo_lam 0 0 r₀ s₀ (n77_oo_wact w' p) := by
  rcases ne_or_eq p.1.im 0 with hp | hp
  · exact hrel p hp
  set f : ℂ → ℂ × ℂ × ℂ := fun t ↦ (p.1 + t * I, p.2.1, p.2.2)
  have hf : DifferentiableAt ℂ f 0 := by fun_prop
  have hf0 : f 0 = p := by simp [f]
  have d1 := (n77_oo_wOm_DA (w := w) hf (by rwa [hf0])).2
  have d2 := (n77_oo_wOm_DA (w := w') hf (by rwa [hf0])).2
  have hl : ContinuousAt (fun q : ℂ × ℂ × ℂ ↦ n77_oo_lam 0 0 r₀ s₀ q) (n77_oo_wact w' (f 0)) := by
    unfold n77_oo_lam; fun_prop
  set u : ℕ → ℂ := fun n ↦ ((1 / ((n : ℝ) + 1) : ℝ) : ℂ)
  have hu : Tendsto u atTop (𝓝 0) := by
    have := (Complex.continuous_ofReal.tendsto 0).comp tendsto_one_div_add_atTop_nhds_zero_nat
    rw [Complex.ofReal_zero] at this
    exact this
  have t1 := d1.continuousAt.tendsto.comp hu
  have t2 := (hl.tendsto.comp d2.continuousAt.tendsto).comp hu
  have e : (fun t ↦ n77_oo_wact w (f t)) ∘ u =
      ((fun q ↦ n77_oo_lam 0 0 r₀ s₀ q) ∘ fun t ↦ n77_oo_wact w' (f t)) ∘ u := by
    funext n
    refine hrel _ ?_
    simp only [f, u, add_im, mul_im, ofReal_re, I_im, mul_one, ofReal_im, I_re, mul_zero,
      add_zero, hp, zero_add]
    positivity
  rw [e] at t1
  have := tendsto_nhds_unique t1 t2
  simpa [hf0] using this

/-- **Word independence of the normalized cocycle** `Ω̃_g(P) = Ω_ĝ(P)·𝐌_{0,−s_g}(ĝ·P)`: at
every point with a disc of good points as in `n77_oo_T306_loc`. -/
theorem n77_oo_norm_indep {w w' : List n77_oo_Gen} (hw : n77_oo_wmat w = n77_oo_wmat w')
    {r s r' s' r₀ s₀ : ℤ}
    (h : ∀ p : ℂ × ℂ × ℂ, p.1.im ≠ 0 →
      n77_oo_wact w p = n77_oo_lam 0 0 r s (n77_oo_star (n77_oo_wmat w) p))
    (h' : ∀ p : ℂ × ℂ × ℂ, p.1.im ≠ 0 →
      n77_oo_wact w' p = n77_oo_lam 0 0 r' s' (n77_oo_star (n77_oo_wmat w') p))
    (hrel : ∀ p : ℂ × ℂ × ℂ, p.1.im ≠ 0 →
      n77_oo_wact w p = n77_oo_lam 0 0 r₀ s₀ (n77_oo_wact w' p))
    {x c₀ : ℂ} {ε : ℝ} (hε : 0 < ε)
    (hU : ∀ᶠ c in 𝓝 c₀, ∀ x' ∈ ball x ε, n77_oo_Tfine w w' s₀ x' c) (a : ℂ)
    (hg : n77_oo_goodP (n77_oo_wact w' (x, a, c₀)).1 (n77_oo_wact w' (x, a, c₀)).2.2) :
    n77_oo_wOm w (x, a, c₀) * n77_oo_MP 0 (-s) (n77_oo_wact w (x, a, c₀)).1
        (n77_oo_wact w (x, a, c₀)).2.1 (n77_oo_wact w (x, a, c₀)).2.2 =
      n77_oo_wOm w' (x, a, c₀) * n77_oo_MP 0 (-s') (n77_oo_wact w' (x, a, c₀)).1
        (n77_oo_wact w' (x, a, c₀)).2.1 (n77_oo_wact w' (x, a, c₀)).2.2 := by
  have hs := n77_oo_star_shift hw h h' hrel
  obtain ⟨f1, f2, -⟩ := n77_oo_Tfine_a (hU.self_of_nhds x (mem_ball_self hε)) a
  rw [n77_oo_T306_loc hw hrel hε hU a, Matrix.mul_assoc, n77_oo_wrel_all hrel f1 f2,
    n77_oo_MP_lam hg, hs]
  congr 2
  ring

/-! ### The theta group -/

/-- `Γ_θ`: `AB ≡ CD ≡ 0 (mod 2)`. -/
def n77_oo_theta (g : Matrix (Fin 2) (Fin 2) ℤ) : Prop :=
  Even (g 0 0 * g 0 1) ∧ Even (g 1 0 * g 1 1)

lemma n77_oo_even_zmod {n : ℤ} : Even n ↔ (n : ZMod 2) = 0 := by
  rw [even_iff_two_dvd, ZMod.intCast_zmod_eq_zero_iff_dvd]; norm_num

/-- `Γ_θ` is closed under products. -/
lemma n77_oo_theta_mul {g h : Matrix (Fin 2) (Fin 2) ℤ} (hg : g.det = 1) (hh : h.det = 1)
    (tg : n77_oo_theta g) (th : n77_oo_theta h) : n77_oo_theta (g * h) := by
  rw [Matrix.det_fin_two] at hg hh
  have key : ∀ a b c d e f k l : ZMod 2, a * d - b * c = 1 → e * l - f * k = 1 → a * b = 0 →
      c * d = 0 → e * f = 0 → k * l = 0 →
      (a * e + b * k) * (a * f + b * l) = 0 ∧ (c * e + d * k) * (c * f + d * l) = 0 := by
    decide
  have hg' := congrArg (fun n : ℤ ↦ (n : ZMod 2)) hg
  have hh' := congrArg (fun n : ℤ ↦ (n : ZMod 2)) hh
  obtain ⟨tg1, tg2⟩ := tg
  obtain ⟨th1, th2⟩ := th
  rw [n77_oo_even_zmod] at tg1 tg2 th1 th2
  push_cast at hg' hh' tg1 tg2 th1 th2
  obtain ⟨k1, k2⟩ := key _ _ _ _ _ _ _ _ hg' hh' tg1 tg2 th1 th2
  simp only [n77_oo_theta, n77_oo_even_zmod, Matrix.mul_apply, Fin.sum_univ_two]
  push_cast
  exact ⟨k1, k2⟩

lemma n77_oo_al_theta {g : Matrix (Fin 2) (Fin 2) ℤ} (h : n77_oo_theta g) :
    n77_oo_al g = 0 ∧ n77_oo_be g = 0 := by
  obtain ⟨h1, h2⟩ := h
  rw [Int.even_iff] at h1 h2
  simp [n77_oo_al, n77_oo_be, h1, h2]

/-- **`⋆` is a strict action of `Γ_θ`**: `g ⋆ (h ⋆ P) = (gh) ⋆ P`. -/
theorem n77_oo_star_mul {g h : Matrix (Fin 2) (Fin 2) ℤ} (hg : g.det = 1) (hh : h.det = 1)
    (tg : n77_oo_theta g) (th : n77_oo_theta h) {p : ℂ × ℂ × ℂ}
    (d1 : (h 1 0 : ℂ) * p.1 + h 1 1 ≠ 0)
    (d2 : (g 1 0 : ℂ) * ((h 0 0 * p.1 + h 0 1) / (h 1 0 * p.1 + h 1 1)) + g 1 1 ≠ 0) :
    n77_oo_star g (n77_oo_star h p) = n77_oo_star (g * h) p := by
  obtain ⟨ag, bg⟩ := n77_oo_al_theta tg
  obtain ⟨ah, bh⟩ := n77_oo_al_theta th
  obtain ⟨agh, bgh⟩ := n77_oo_al_theta (n77_oo_theta_mul hg hh tg th)
  rw [Matrix.det_fin_two] at hh
  have hh' : (h 0 0 : ℂ) * h 1 1 - h 0 1 * h 1 0 = 1 := by exact_mod_cast hh
  obtain ⟨x, a, c⟩ := p
  simp only at d1 d2
  have d3 : ((g * h) 1 0 : ℂ) * x + (g * h) 1 1 ≠ 0 := by
    simp only [Matrix.mul_apply, Fin.sum_univ_two]; push_cast
    have : (g 1 0 : ℂ) * ((h 0 0 * x + h 0 1) / (h 1 0 * x + h 1 1)) + g 1 1 =
        ((g 1 0 * h 0 0 + g 1 1 * h 1 0) * x + (g 1 0 * h 0 1 + g 1 1 * h 1 1)) /
          (h 1 0 * x + h 1 1) := by
      rw [mul_div_assoc', div_add' _ _ _ d1]; congr 1; ring
    rw [this] at d2
    exact fun h0 ↦ d2 (by rw [h0, zero_div])
  simp only [n77_oo_star, ag, bg, ah, bh, agh, bgh, add_zero, zero_sub]
  simp only [Matrix.mul_apply, Fin.sum_univ_two] at d3 ⊢
  push_cast at d3 ⊢
  have e : (g 1 0 : ℂ) * ((h 0 0 * x + h 0 1) / (h 1 0 * x + h 1 1)) + g 1 1 =
      ((g 1 0 * h 0 0 + g 1 1 * h 1 0) * x + (g 1 0 * h 0 1 + g 1 1 * h 1 1)) /
        (h 1 0 * x + h 1 1) := by
    rw [mul_div_assoc', div_add' _ _ _ d1]; congr 1; ring
  rw [e]
  have hXD : (h 0 0 * x + h 0 1) / (h 1 0 * x + h 1 1) * (h 1 0 * x + h 1 1) =
      (h 0 0 : ℂ) * x + h 0 1 := div_mul_cancel₀ _ d1
  generalize (h 0 0 * x + h 0 1) / (h 1 0 * x + h 1 1) = X at hXD ⊢
  generalize hE : ((g 1 0 * h 0 0 + g 1 1 * h 1 0) * x + (g 1 0 * h 0 1 + g 1 1 * h 1 1) : ℂ) = E
    at d3 ⊢
  generalize hD : (h 1 0 : ℂ) * x + h 1 1 = D at d1 hXD ⊢
  have h1 : (g 0 0 * X + g 0 1) / (E / D) =
      ((g 0 0 * h 0 0 + g 0 1 * h 1 0) * x + (g 0 0 * h 0 1 + g 0 1 * h 1 1)) / E := by
    rw [div_div_eq_mul_div]; congr 1
    linear_combination (g 0 0 : ℂ) * hXD - (g 0 1 : ℂ) * hD
  refine Prod.ext h1 (Prod.ext ?_ ?_)
  · simp only; field_simp; ring
  · simp only
    rw [h1]
    field_simp
    ring

/-- The normalized cocycle `Ω̃_g(P) = Ω_ĝ(P)·𝐌_{0,−s_g}(ĝ·P)`. -/
def n77_oo_Omt (w : List n77_oo_Gen) (s : ℤ) (p : ℂ × ℂ × ℂ) : Matrix (Fin 3) (Fin 3) ℂ :=
  n77_oo_wOm w p * n77_oo_MP 0 (-s) (n77_oo_wact w p).1 (n77_oo_wact w p).2.1
    (n77_oo_wact w p).2.2

lemma n77_oo_goodP_lam {R : ℂ × ℂ × ℂ} (h : n77_oo_goodP R.1 R.2.2) (r s : ℤ) :
    n77_oo_goodP (n77_oo_lam 0 0 r s R).1 (n77_oo_lam 0 0 r s R).2.2 := by
  intro k
  have := n77_oo_goodP_add h s k
  have e : n34_l_yv R.1 (R.2.2 + r + s * R.1) = n34_l_yv R.1 (R.2.2 + s * R.1) := by
    unfold n34_l_yv
    rw [show 2 * (π : ℂ) * I * (R.2.2 + r + s * R.1) =
      2 * π * I * (R.2.2 + s * R.1) + r * (2 * π * I) by ring, Complex.exp_add,
      Complex.exp_int_mul_two_pi_mul_I, mul_one]
  simp only [n77_oo_lam, Int.cast_zero, add_zero, zero_mul]
  rw [e]; exact this

lemma n77_oo_MP_lamL {R : ℂ × ℂ × ℂ} (hR : n77_oo_goodP R.1 R.2.2) (r₂ s₂ s₁ : ℤ) :
    n77_oo_MP 0 s₁ (n77_oo_lam 0 0 r₂ s₂ R).1 (n77_oo_lam 0 0 r₂ s₂ R).2.1
      (n77_oo_lam 0 0 r₂ s₂ R).2.2 =
      (n77_oo_MP 0 s₂ R.1 R.2.1 R.2.2)⁻¹ * n77_oo_MP 0 (s₂ + s₁) R.1 R.2.1 R.2.2 := by
  rw [← n77_oo_MP_lam hR, Matrix.nonsing_inv_mul_cancel_left _ _ (n77_oo_MP_unit hR 0 s₂ _)]

/-- **The strict cocycle on `Γ_θ`**: `Ω̃_{g₂}(P)·Ω̃_{g₁}(g₂ ⋆ P) = Ω̃_{g₁g₂}(P)`. -/
theorem n77_oo_strict {u₁ u₂ u₁₂ : List n77_oo_Gen}
    (hw : n77_oo_wmat u₁ * n77_oo_wmat u₂ = n77_oo_wmat u₁₂)
    (t₁ : n77_oo_theta (n77_oo_wmat u₁)) (t₂ : n77_oo_theta (n77_oo_wmat u₂))
    {r₁ s₁ r₂ s₂ r₁₂ s₁₂ r₀ s₀ : ℤ}
    (h₁ : ∀ p : ℂ × ℂ × ℂ, p.1.im ≠ 0 →
      n77_oo_wact u₁ p = n77_oo_lam 0 0 r₁ s₁ (n77_oo_star (n77_oo_wmat u₁) p))
    (h₂ : ∀ p : ℂ × ℂ × ℂ, p.1.im ≠ 0 →
      n77_oo_wact u₂ p = n77_oo_lam 0 0 r₂ s₂ (n77_oo_star (n77_oo_wmat u₂) p))
    (h₁₂ : ∀ p : ℂ × ℂ × ℂ, p.1.im ≠ 0 →
      n77_oo_wact u₁₂ p = n77_oo_lam 0 0 r₁₂ s₁₂ (n77_oo_star (n77_oo_wmat u₁₂) p))
    (hrel : ∀ p : ℂ × ℂ × ℂ, p.1.im ≠ 0 →
      n77_oo_wact u₁ (n77_oo_wact u₂ p) = n77_oo_lam 0 0 r₀ s₀ (n77_oo_wact u₁₂ p))
    {x c₀ : ℂ} (hx : x.im ≠ 0) {ε : ℝ} (hε : 0 < ε)
    (hU : ∀ᶠ c in 𝓝 c₀, ∀ x' ∈ ball x ε, n77_oo_Tfine (u₂ ++ u₁) u₁₂ s₀ x' c) (a : ℂ)
    (hg : n77_oo_wgood u₁ (n77_oo_star (n77_oo_wmat u₂) (x, a, c₀))) :
    n77_oo_Omt u₂ s₂ (x, a, c₀) * n77_oo_Omt u₁ s₁ (n77_oo_star (n77_oo_wmat u₂) (x, a, c₀)) =
      n77_oo_Omt u₁₂ s₁₂ (x, a, c₀) := by
  set P : ℂ × ℂ × ℂ := (x, a, c₀)
  set Q := n77_oo_star (n77_oo_wmat u₂) P
  have hP : P.1.im ≠ 0 := hx
  have hQ : Q.1.im ≠ 0 := by
    have e := congrArg (·.1) (h₂ P hP)
    simp only [n77_oo_lam] at e
    rw [← e]; exact n77_oo_wact_im u₂ hP
  have hR : n77_oo_star (n77_oo_wmat u₁₂) P = n77_oo_star (n77_oo_wmat u₁) Q := by
    rw [← hw]
    refine (n77_oo_star_mul (n77_oo_wmat_det u₁) (n77_oo_wmat_det u₂) t₁ t₂ ?_ ?_).symm
    · have hd := n77_oo_wmat_det u₂; rw [Matrix.det_fin_two] at hd
      exact n77_oo_den_ne hd hx
    · have hd := n77_oo_wmat_det u₁; rw [Matrix.det_fin_two] at hd
      exact n77_oo_den_ne hd hQ
  set R := n77_oo_star (n77_oo_wmat u₁) Q
  have hRi : R.1.im ≠ 0 := by
    have e := congrArg (·.1) (h₁ Q hQ)
    simp only [n77_oo_lam] at e
    rw [← e]; exact n77_oo_wact_im u₁ hQ
  have gQ : n77_oo_goodP Q.1 Q.2.2 := n77_oo_wgood_P hg
  have gu1 := n77_oo_wgood_end hg
  have e1 : n77_oo_wact u₁ Q = n77_oo_lam 0 0 r₁ s₁ R := h₁ Q hQ
  have e2 : n77_oo_wact u₂ P = n77_oo_lam 0 0 r₂ s₂ Q := h₂ P hP
  have e12 : n77_oo_wact u₁₂ P = n77_oo_lam 0 0 r₁₂ s₁₂ R := by rw [h₁₂ P hP, hR]
  have gR : n77_oo_goodP R.1 R.2.2 := by
    have := n77_oo_goodP_lam (R := n77_oo_lam 0 0 r₁ s₁ R) (by rw [← e1]; exact gu1) (-r₁) (-s₁)
    rwa [n77_oo_lam_lam, neg_add_cancel, neg_add_cancel, n77_oo_lam_zero0] at this
  -- the lattice law for `u₁` at `Q`
  have lat := n77_oo_wOm_lat hg 0 0 r₂ s₂
  have lact := n77_oo_wact_lat hg 0 0 r₂ s₂
  rw [n77_oo_lv_zero] at lat lact
  dsimp only at lat lact
  set r₂' := (n77_oo_lv (n77_oo_wmat u₁) (r₂, s₂)).1
  set s₂' := (n77_oo_lv (n77_oo_wmat u₁) (r₂, s₂)).2
  rw [← e2] at lat lact
  -- the shifts
  have hs : s₂' + s₁ = s₀ + s₁₂ := by
    have a1 : n77_oo_wact u₁ (n77_oo_wact u₂ P) = n77_oo_lam 0 0 (r₂' + r₁) (s₂' + s₁) R := by
      rw [lact, e1, n77_oo_lam_lam]
    have a2 : n77_oo_wact u₁ (n77_oo_wact u₂ P) = n77_oo_lam 0 0 (r₀ + r₁₂) (s₀ + s₁₂) R := by
      rw [hrel P hP, e12, n77_oo_lam_lam]
    exact (n77_oo_lam_uniq hRi (a1.symm.trans a2)).2
  -- Theorem 306 (iii)
  have h3 := ((n77_oo_T306_iii hw).2 r₀ s₀ hrel).1 x c₀ ε hε hU a
  unfold n77_oo_Omt
  rw [e2, n77_oo_MP_lamL gQ, add_neg_cancel, n77_oo_MP_zero, Matrix.mul_one]
  have uQ := n77_oo_MP_unit gQ 0 s₂ Q.2.1
  have hl : (n77_oo_MP 0 s₂ Q.1 Q.2.1 Q.2.2)⁻¹ * n77_oo_wOm u₁ Q =
      n77_oo_wOm u₁ (n77_oo_wact u₂ P) *
        (n77_oo_MP 0 s₂' (n77_oo_wact u₁ Q).1 (n77_oo_wact u₁ Q).2.1 (n77_oo_wact u₁ Q).2.2)⁻¹ := by
    rw [lat, Matrix.mul_nonsing_inv_cancel_right _ _ (n77_oo_MP_unit gu1 0 s₂' _)]
  rw [Matrix.mul_assoc, ← Matrix.mul_assoc _ (n77_oo_wOm u₁ Q), hl, e1]
  simp only [← Matrix.mul_assoc]
  rw [h3, e12]
  simp only [Matrix.mul_assoc]
  congr 1
  rw [n77_oo_MP_lamL gR, n77_oo_MP_lamL gR, n77_oo_MP_lamL gR, n77_oo_MP_lamL gR,
    show s₁₂ + s₀ = s₁ + s₂' by omega, show s₁ + -s₁ = 0 by ring,
    show s₁₂ + -s₁₂ = 0 by ring, n77_oo_MP_zero, Matrix.mul_one, Matrix.mul_one]
  have u1 := n77_oo_MP_unit gR 0 s₁ R.2.1
  have u2 := n77_oo_MP_unit gR 0 (s₁ + s₂') R.2.1
  rw [Matrix.mul_inv_rev, Matrix.nonsing_inv_nonsing_inv _ u1]
  simp only [Matrix.mul_assoc]
  rw [Matrix.mul_nonsing_inv_cancel_left _ _ u2, Matrix.mul_nonsing_inv _ u1, Matrix.mul_one]

/-- `α_g, β_g` vanish on `Γ_θ`, which is closed under products, and `⋆` is a strict action of
`Γ_θ` (where the denominators do not vanish). -/
theorem n77_oo_theta_action {g h : Matrix (Fin 2) (Fin 2) ℤ} (hg : g.det = 1) (hh : h.det = 1)
    (tg : n77_oo_theta g) (th : n77_oo_theta h) :
    n77_oo_theta (g * h) ∧ (n77_oo_al g = 0 ∧ n77_oo_be g = 0) ∧
      ∀ p : ℂ × ℂ × ℂ, (h 1 0 : ℂ) * p.1 + h 1 1 ≠ 0 →
        (g 1 0 : ℂ) * ((h 0 0 * p.1 + h 0 1) / (h 1 0 * p.1 + h 1 1)) + g 1 1 ≠ 0 →
        n77_oo_star g (n77_oo_star h p) = n77_oo_star (g * h) p :=
  ⟨n77_oo_theta_mul hg hh tg th, n77_oo_al_theta tg,
    fun _ d1 d2 ↦ n77_oo_star_mul hg hh tg th d1 d2⟩

/-- **v275 Theorem 306 (iv)** (normalized word-independent cocycle and strict cocycle on `Γ_θ`).
With `α_g = ½(AB mod 2)`, `β_g = ½(CD mod 2)` and `g ⋆ P` (`n77_oo_star`): for every word `ĝ`,
`ĝ·P = τ₁^{r_g}τ_x^{s_g}(g ⋆ P)` for unique `(r_g, s_g)` (`n77_oo_star_rel`); the normalized
cocycle `Ω̃_g(P) = Ω_ĝ(P)·𝐌_{0,−s_g}(ĝ·P)` does not depend on the word (`n77_oo_norm_indep`); on
`Γ_θ`, `α_g = β_g = 0`, `⋆` is a strict action (`n77_oo_theta_action`) and
`Ω̃_{g₂}(P)·Ω̃_{g₁}(g₂ ⋆ P) = Ω̃_{g₁g₂}(P)` (`n77_oo_strict`).

Scope: Lean coordinates `P = (x, a, c₀)` with `a₀ = a − ½`, `κ = c₀ + x/2`. "On `ℂ × ℂ × D_g`"
is read as in `n77_oo_T306_iii`: at every `x` with a disc on which, for `c` near `c₀`, the factors
are given by their formulas (`n77_oo_Tfine`), and `y ∉ q^ℤ` at the end point; real `x` included
for the word independence. The strict cocycle is stated for `Im x ≠ 0` (both half planes) and at
points where the lattice law of Lemma P373 (iii) applies to `ĝ₁` at `g₂ ⋆ P` (`n77_oo_wgood`).
The exclusion `g ≠ −Tⁿ` is not needed.
[formalises: v275 Theorem 306 (iv)] -/
theorem n77_oo_T306_iv :
    type_of% @n77_oo_star_rel ∧ type_of% @n77_oo_norm_indep ∧ type_of% @n77_oo_theta_action ∧
      type_of% @n77_oo_strict :=
  ⟨n77_oo_star_rel, n77_oo_norm_indep, n77_oo_theta_action, n77_oo_strict⟩

/-- **v275 Theorem 306**: parts (i)–(iv) (`n77_oo_T306_i`, `n77_oo_T306_ii`, `n77_oo_T306_iii`,
`n77_oo_T306_iv`, with their scopes).
[formalises: v275 Theorem 306] -/
theorem n77_oo_T306 :
    type_of% @n77_oo_T306_i ∧ type_of% @n77_oo_T306_ii ∧ type_of% @n77_oo_T306_iii ∧
      type_of% @n77_oo_T306_iv :=
  ⟨n77_oo_T306_i, n77_oo_T306_ii, n77_oo_T306_iii, n77_oo_T306_iv⟩

end MockTheta.N77
