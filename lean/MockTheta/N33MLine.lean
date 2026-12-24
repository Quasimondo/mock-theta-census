module

public import MockTheta.N33MInv
public import MockTheta.N33MBound
public import MockTheta.N28P58
public import QSeries.Analytic.GaussLine
import Mathlib.Tactic

/-!
# v35 Lemma E′ near a point of the positive real axis

On a line `L = y₀ + e^{−iδ}ℝ` that contains no pole of `Ψ = 1/Φ_b` (no zero of `Φ_b`) for all
`x` near `a > 0`:

* `n33_m_psi_bound`: `|Ψ(y)| ≤ C` for `s ≤ 0` and `|e^{πiy²}Ψ(y)| ≤ C` for `s ≥ 0`,
  `y = y₀ + s·e^{−iδ}`, uniformly for `x` near `a`. The far part is `n33_m_bound_far`; the
  part `s ≥ 0` uses the inversion relation `n33_m_Psi_inversion` at the points where `−y` is not
  a pole of `Ψ` (all but countably many) and the continuity of `Ψ` along `L`.
* `n33_m_kernel_bound`: `|1/(1 + e^{2πy/b}/w̃)| ≤ K` on `L`, `w̃ = e^{2πic₀/x}`, uniformly for
  `(x, c₀)` near `(a, c₀*)`, if `L` contains no kernel pole there.
* `n33_m_lemmaE`: both together.

For the lines of v35 (`n28_adm`): heights (`n33_m_good_of_ht`, `n33_m_ker_ne_zero`) and the
openness of admissibility (`n33_m_adm_eventually`).
-/

@[expose] public section

open Complex Set Filter Topology MeasureTheory Metric
open scoped Real

noncomputable section

namespace MockTheta.N33

open MockTheta.Z9 MockTheta.N29 MockTheta.N27 MockTheta.N28 QSeries.Analytic

/-! ### Compactness and density helpers -/

/-- A continuous function that is `≤ C` frequently near `s` is `≤ C` at `s`. -/
lemma n33_m_le_of_frequently {g : ℝ → ℝ} {s C : ℝ} (hg : ContinuousAt g s)
    (h : ∃ᶠ s' in 𝓝 s, g s' ≤ C) : g s ≤ C := by
  have hne : (𝓝 s ⊓ 𝓟 {s' : ℝ | g s' ≤ C}).NeBot := frequently_iff_neBot.1 h
  have h1 : Tendsto g (𝓝 s ⊓ 𝓟 {s' : ℝ | g s' ≤ C}) (𝓝 (g s)) :=
    hg.tendsto.mono_left inf_le_left
  exact le_of_tendsto h1 (eventually_inf_principal.2 (Eventually.of_forall fun _ h ↦ h))

/-- The points `s` of the line `y₀ + s·e` at which `−y` is a pole of `Ψ` form a countable set. -/
lemma n33_m_bad_countable (x y₀ : ℂ) {e : ℂ} (he : e ≠ 0) :
    {s : ℝ | ¬ n29_good x (-(y₀ + s * e))}.Countable := by
  have hS : (range fun p : ℕ × ℕ ↦
      I * ((p.1 + 1 / 2) / z9_b x + (p.2 + 1 / 2) * z9_b x)).Countable := countable_range _
  have hinj : Function.Injective fun s : ℝ ↦ y₀ + s * e := by
    intro s t h
    have : (s : ℂ) * e = t * e := by simpa using h
    exact_mod_cast mul_right_cancel₀ he this
  refine (hS.preimage hinj).mono ?_
  intro s hs
  simp only [n29_good, not_forall, not_not, mem_ofPred_eq] at hs
  obtain ⟨m, n, h⟩ := hs
  refine ⟨(m, n), ?_⟩
  simp only
  rw [← neg_neg (y₀ + s * e), h, neg_neg]

/-! ### Lemma E′: the bounds for `Ψ` -/

/-- **Lemma E′ near `a > 0`, the bounds for `Ψ`**: if the line `y₀ + e^{−iδ}ℝ` contains no pole of
`Ψ` for all `x` near `a`, then `|Ψ(y)| ≤ C` for `s ≤ 0` and `|e^{πiy²}Ψ(y)| ≤ C` for `s ≥ 0`,
uniformly for `x` near `a`. -/
theorem n33_m_psi_bound {a δ c : ℝ} (ha : 0 < a) (hδ : 0 < δ) (hδ2 : δ < π / 2) (hc : 0 < c)
    (hc1 : c < 1) (hca : c < ((a : ℂ)⁻¹).re) {y₀ : ℂ}
    (hgood : ∀ᶠ x in 𝓝 (a : ℂ), ∀ s : ℝ, n29_good x (y₀ + s * cexp (-(δ * I)))) :
    ∃ C > 0, ∀ᶠ x in 𝓝 (a : ℂ), ∀ s : ℝ,
      (s ≤ 0 → ‖n29_Psi x c (y₀ + s * cexp (-(δ * I)))‖ ≤ C) ∧
      (0 ≤ s → ‖cexp (π * I * (y₀ + s * cexp (-(δ * I))) ^ 2) *
        n29_Psi x c (y₀ + s * cexp (-(δ * I)))‖ ≤ C) := by
  have hpi := Real.pi_pos
  have ha' : 0 < (a : ℂ).re := by simpa using ha
  have hane : (a : ℂ) ≠ 0 := by exact_mod_cast ha.ne'
  set e := cexp (-(δ * I))
  have he : e ≠ 0 := Complex.exp_ne_zero _
  have hne : ‖e‖ = 1 := norm_cexp_neg_mul_I δ
  obtain ⟨C₁, hC₁, s₁, hs₁, hf1⟩ := n33_m_bound_far ha hδ hδ2 hc hc1 hca y₀
  obtain ⟨C₂, hC₂, s₂, hs₂, hf2⟩ := n33_m_bound_far ha hδ hδ2 hc hc1 hca (-y₀)
  set C₀ := ‖n29_Psi (a : ℂ) c 0‖ + 1
  have hP0 : ContinuousAt (fun x ↦ ‖n29_Psi x c 0‖) (a : ℂ) :=
    ((n29_continuousAt_Psi ha' hc hc1 hca (n33_m_good_zero ha')).comp (x := (a : ℂ))
      (f := fun x ↦ (x, (0 : ℂ))) (by fun_prop)).norm
  have ev0 : ∀ᶠ x in 𝓝 (a : ℂ), ‖n29_Psi x c 0‖ < C₀ := hP0.eventually (gt_mem_nhds (by simp [C₀]))
  have ev1 : ∀ᶠ x in 𝓝 (a : ℂ), 0 < x.re :=
    continuousAt_const.eventually_lt continuous_re.continuousAt ha'
  have ev2 : ∀ᶠ x in 𝓝 (a : ℂ), c < (x⁻¹).re :=
    continuousAt_const.eventually_lt (continuous_re.continuousAt.comp (continuousAt_inv₀ hane))
      hca
  obtain ⟨ρ, hρ, hball⟩ := Metric.eventually_nhds_iff.1
    (ev0.and (ev1.and (ev2.and (hgood.and (hf1.and hf2)))))
  -- the compact part
  set S₀ := s₁ + s₂ + 1
  set S := closedBall (a : ℂ) (ρ / 2) ×ˢ Icc (-S₀) S₀
  have hS : IsCompact S := (isCompact_closedBall _ _).prod isCompact_Icc
  have hsub : ∀ x ∈ closedBall (a : ℂ) (ρ / 2), dist x a < ρ := fun x hx ↦
    lt_of_le_of_lt (mem_closedBall.1 hx) (by linarith)
  have hcont : ContinuousOn (fun q : ℂ × ℝ ↦ ‖n29_Psi q.1 c (y₀ + q.2 * e)‖) S := by
    intro q hq
    obtain ⟨-, h1, h2, h3, -⟩ := hball (hsub q.1 hq.1)
    have := (n29_continuousAt_Psi h1 hc hc1 h2 (h3 q.2)).comp
      (f := fun q : ℂ × ℝ ↦ (q.1, y₀ + q.2 * e)) (x := q) (by fun_prop)
    exact (continuous_norm.continuousAt.comp this).continuousWithinAt
  have hSne : S.Nonempty := ⟨((a : ℂ), 0), mem_closedBall_self (by linarith),
    ⟨by linarith, by linarith⟩⟩
  obtain ⟨q₀, hq₀, hmax⟩ := hS.exists_isMaxOn hSne hcont
  set C₃ := ‖n29_Psi q₀.1 c (y₀ + q₀.2 * e)‖
  have hC₃ : 0 ≤ C₃ := norm_nonneg _
  set G := Real.exp (π * (‖y₀‖ + S₀) ^ 2)
  have hG1 : 1 ≤ G := Real.one_le_exp (by positivity)
  refine ⟨C₁ + C₃ * G + C₀ ^ 2 * C₂, by positivity, ?_⟩
  have hball2 : ball (a : ℂ) (ρ / 2) ∈ 𝓝 (a : ℂ) := ball_mem_nhds _ (by linarith)
  filter_upwards [hball2] with x hx
  have hx' : dist x a < ρ := lt_trans (mem_ball.1 hx) (by linarith)
  obtain ⟨h0, h1, h2, h3, h4, h5⟩ := hball hx'
  have hxS : ∀ s : ℝ, -S₀ ≤ s → s ≤ S₀ → ‖n29_Psi x c (y₀ + s * e)‖ ≤ C₃ := fun s hs1 hs2 ↦
    isMaxOn_iff.1 hmax (x, s) ⟨mem_closedBall.2 (mem_ball.1 hx).le, ⟨hs1, hs2⟩⟩
  have hexp : ∀ s : ℝ, ‖cexp (π * I * (y₀ + s * e) ^ 2)‖ ≤ Real.exp (π * (‖y₀‖ + |s|) ^ 2) := by
    intro s
    rw [Complex.norm_exp]
    apply Real.exp_le_exp.2
    have hy : ‖y₀ + s * e‖ ≤ ‖y₀‖ + |s| := by
      calc _ ≤ ‖y₀‖ + ‖(s : ℂ) * e‖ := norm_add_le _ _
        _ = _ := by rw [norm_mul, hne, mul_one, norm_real, Real.norm_eq_abs]
    have h6 : (π * I * (y₀ + s * e) ^ 2).re = -(π * ((y₀ + s * e) ^ 2).im) := by
      simp only [mul_re, mul_im, ofReal_re, ofReal_im, I_re, I_im]; ring
    rw [h6]
    have h7 : -((y₀ + s * e) ^ 2).im ≤ ‖y₀ + s * e‖ ^ 2 := by
      have := abs_im_le_norm ((y₀ + s * e) ^ 2); rw [norm_pow] at this
      linarith [neg_abs_le ((y₀ + s * e) ^ 2).im]
    have h8 : ‖y₀ + s * e‖ ^ 2 ≤ (‖y₀‖ + |s|) ^ 2 := by gcongr
    nlinarith
  intro s
  constructor
  · intro hs
    rcases le_or_gt s (-s₁) with hs' | hs'
    · have := (h4 s hs').2
      have : 0 ≤ C₃ * G + C₀ ^ 2 * C₂ := by positivity
      linarith
    · have := hxS s (by linarith) (by linarith)
      have : C₃ ≤ C₃ * G := le_mul_of_one_le_right hC₃ hG1
      have : 0 ≤ C₀ ^ 2 * C₂ := by positivity
      linarith
  · intro hs
    rcases le_or_gt s S₀ with hs' | hs'
    · have h6 := hxS s (by linarith) hs'
      have h7 : Real.exp (π * (‖y₀‖ + |s|) ^ 2) ≤ G := by
        apply Real.exp_le_exp.2
        rw [abs_of_nonneg hs]
        have : ‖y₀‖ + s ≤ ‖y₀‖ + S₀ := by linarith
        have : 0 ≤ ‖y₀‖ + s := by positivity
        gcongr
      rw [norm_mul]
      have : ‖cexp (π * I * (y₀ + s * e) ^ 2)‖ * ‖n29_Psi x c (y₀ + s * e)‖ ≤ G * C₃ :=
        mul_le_mul ((hexp s).trans h7) h6 (norm_nonneg _) (by positivity)
      have : 0 ≤ C₀ ^ 2 * C₂ := by positivity
      nlinarith
    · -- the far part `s > s₂`, by the inversion relation and continuity along the line
      set g : ℝ → ℝ := fun s ↦ ‖cexp (π * I * (y₀ + s * e) ^ 2) * n29_Psi x c (y₀ + s * e)‖
      have hgc : ∀ s, ContinuousAt g s := by
        intro s
        have hP := (n29_continuousAt_Psi h1 hc hc1 h2 (h3 s)).comp
          (f := fun s : ℝ ↦ (x, y₀ + s * e)) (x := s) (by fun_prop)
        exact (((by fun_prop : Continuous fun s : ℝ ↦
          cexp (π * I * (y₀ + s * e) ^ 2)).continuousAt).mul hP).norm
      have hfar : ∀ s', s₂ < s' → n29_good x (-(y₀ + s' * e)) → g s' ≤ C₀ ^ 2 * C₂ := by
        intro s' hs' hg'
        have hinv := n33_m_Psi_inversion h1 hc hc1 h2 (h3 s') hg'
        have e1 : -(y₀ + s' * e) = -y₀ + ((-s' : ℝ) : ℂ) * e := by push_cast; ring
        have hlow := (h5 (-s') (by linarith)).1
        rw [← e1] at hlow
        have hkey : g s' * ‖n29_Psi x c (-(y₀ + s' * e))‖ = ‖n29_Psi x c 0‖ ^ 2 := by
          simp only [g]
          rw [← norm_mul, mul_assoc, hinv, ← mul_assoc, mul_comm (cexp _), mul_assoc,
            ← Complex.exp_add, add_neg_cancel, Complex.exp_zero, mul_one, norm_pow]
        have hpos : 0 < C₂⁻¹ := inv_pos.2 hC₂
        have hg0 : 0 ≤ g s' := norm_nonneg _
        have h7 : g s' * C₂⁻¹ ≤ C₀ ^ 2 := by
          calc g s' * C₂⁻¹ ≤ g s' * ‖n29_Psi x c (-(y₀ + s' * e))‖ :=
                mul_le_mul_of_nonneg_left hlow hg0
            _ = ‖n29_Psi x c 0‖ ^ 2 := hkey
            _ ≤ C₀ ^ 2 := by gcongr
        have := mul_le_mul_of_nonneg_right h7 hC₂.le
        rwa [mul_assoc, inv_mul_cancel₀ hC₂.ne', mul_one] at this
      have hgs : g s ≤ C₀ ^ 2 * C₂ := by
        refine n33_m_le_of_frequently (hgc s) ?_
        rw [frequently_iff]
        intro U hU
        have hV : U ∩ Ioi s₂ ∈ 𝓝 s := inter_mem hU (Ioi_mem_nhds (by linarith))
        obtain ⟨ε, hε, hεV⟩ := Metric.mem_nhds_iff.1 hV
        obtain ⟨s', hs'b, hs'g⟩ := ((n33_m_bad_countable x y₀ he).dense_compl ℝ).inter_open_nonempty
          _ isOpen_ball ⟨s, mem_ball_self hε⟩
        have hs'V := hεV hs'b
        simp only [mem_compl_iff, mem_ofPred_eq, not_not] at hs'g
        exact ⟨s', hs'V.1, hfar s' hs'V.2 hs'g⟩
      have : 0 ≤ C₁ + C₃ * G := by positivity
      change g s ≤ _
      linarith

/-- `|Ψ(y)| ≤ C·e^{K|s|}` on the whole line, from `n33_m_psi_bound`. -/
lemma n33_m_psi_exp_le {x y₀ : ℂ} {c δ C s : ℝ} (hδ : 0 < δ) (hδ2 : δ < π / 2)
    (h1 : s ≤ 0 → ‖n29_Psi x c (y₀ + s * cexp (-(δ * I)))‖ ≤ C)
    (h2 : 0 ≤ s → ‖cexp (π * I * (y₀ + s * cexp (-(δ * I))) ^ 2) *
      n29_Psi x c (y₀ + s * cexp (-(δ * I)))‖ ≤ C) :
    ‖n29_Psi x c (y₀ + s * cexp (-(δ * I)))‖ ≤
      C * Real.exp (π * ‖y₀‖ ^ 2) * Real.exp (2 * π * ‖y₀‖ * |s|) := by
  have hpi := Real.pi_pos
  set y := y₀ + s * cexp (-(δ * I))
  have hE : 1 ≤ Real.exp (π * ‖y₀‖ ^ 2) * Real.exp (2 * π * ‖y₀‖ * |s|) := by
    rw [← Real.exp_add]; exact Real.one_le_exp (by positivity)
  rcases le_or_gt s 0 with hs | hs
  · have hC : 0 ≤ C := (norm_nonneg _).trans (h1 hs)
    calc _ ≤ C := h1 hs
      _ ≤ C * (Real.exp (π * ‖y₀‖ ^ 2) * Real.exp (2 * π * ‖y₀‖ * |s|)) :=
          le_mul_of_one_le_right hC hE
      _ = _ := by ring
  · have h := h2 hs.le
    have hC : 0 ≤ C := (norm_nonneg _).trans h
    have e1 : n29_Psi x c y = cexp (-(π * I * y ^ 2)) * (cexp (π * I * y ^ 2) * n29_Psi x c y) := by
      rw [← mul_assoc, ← Complex.exp_add, neg_add_cancel, Complex.exp_zero, one_mul]
    have hG : ‖cexp (-(π * I * y ^ 2))‖ ≤
        Real.exp (π * ‖y₀‖ ^ 2) * Real.exp (2 * π * ‖y₀‖ * |s|) := by
      rw [Complex.norm_exp, ← Real.exp_add]
      apply Real.exp_le_exp.2
      have h3 : (-(π * I * y ^ 2)).re = π * (y ^ 2).im := by
        simp only [neg_re, mul_re, mul_im, ofReal_re, ofReal_im, I_re, I_im]; ring
      rw [h3]
      have h4 := gaussLine_im_sq_le y₀ δ s
      have h5 : 0 ≤ Real.sin (2 * δ) * s ^ 2 :=
        mul_nonneg (Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)).le (sq_nonneg _)
      nlinarith
    rw [e1, norm_mul]
    calc _ ≤ (Real.exp (π * ‖y₀‖ ^ 2) * Real.exp (2 * π * ‖y₀‖ * |s|)) * C :=
          mul_le_mul hG h (norm_nonneg _) (by positivity)
      _ = _ := by ring

/-! ### Lemma E′: the kernel -/

lemma n33_m_one_add_exp_ge {Z : ℂ} (h : 1 ≤ |Z.re|) : 1 / 2 ≤ ‖1 + cexp Z‖ := by
  have h3 : |1 - Real.exp Z.re| ≤ ‖1 + cexp Z‖ := by
    have := abs_norm_sub_norm_le (1 : ℂ) (-cexp Z)
    rw [norm_one, norm_neg, Complex.norm_exp, sub_neg_eq_add] at this
    exact this
  have he1 : 2 ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
  refine le_trans ?_ h3
  rcases le_or_gt 0 Z.re with h4 | h4
  · rw [abs_of_nonneg h4] at h
    have : Real.exp 1 ≤ Real.exp Z.re := Real.exp_le_exp.2 h
    rw [abs_of_nonpos (by linarith)]; linarith
  · rw [abs_of_neg h4] at h
    have h5 : Real.exp Z.re ≤ Real.exp (-1) := Real.exp_le_exp.2 (by linarith)
    have h6 : Real.exp (-1) ≤ 1 / 2 := by
      rw [Real.exp_neg, inv_le_comm₀ (Real.exp_pos _) (by norm_num)]; linarith
    rw [abs_of_pos (by linarith [Real.exp_pos Z.re])]; linarith

/-- **Lemma E′ near `(a, c₀)`, the kernel**: if the line `y₀ + e^{−iδ}ℝ` contains no pole of
`1/(1 + e^{2πy/b}/w̃)`, `w̃ = e^{2πic₀/x}`, for all `(x, c₀)` near `(a, c₀*)`, then the kernel
is bounded on the line, uniformly near `(a, c₀*)`. -/
theorem n33_m_kernel_bound {a δ : ℝ} (ha : 0 < a) (hδ : 0 < δ) (hδ2 : δ < π / 2) {y₀ c₀ : ℂ}
    (hne : ∀ᶠ p in 𝓝 ((a : ℂ), c₀), ∀ s : ℝ,
      1 + cexp (2 * π * (y₀ + s * cexp (-(δ * I))) / z9_b p.1) / cexp (2 * π * I * p.2 / p.1) ≠ 0) :
    ∃ K > 0, ∀ᶠ p in 𝓝 ((a : ℂ), c₀), ∀ s : ℝ,
      ‖(1 + cexp (2 * π * (y₀ + s * cexp (-(δ * I))) / z9_b p.1) /
        cexp (2 * π * I * p.2 / p.1))⁻¹‖ ≤ K := by
  have hpi := Real.pi_pos
  have ha' : 0 < (a : ℂ).re := by simpa using ha
  have hane : (a : ℂ) ≠ 0 := by exact_mod_cast ha.ne'
  set e := cexp (-(δ * I))
  have he : e = cexp (((-δ : ℝ) : ℂ) * I) := by simp [e]
  set sa := Real.sqrt a
  have hsa : 0 < sa := Real.sqrt_pos.2 ha
  have hcos := Real.cos_pos_of_mem_Ioo ⟨by linarith, hδ2⟩
  set γ₁ := Real.cos δ / (2 * sa)
  have hγ₁ : 0 < γ₁ := by positivity
  have hcb : ContinuousAt z9_b (a : ℂ) := (n29_differentiableAt_b ha').continuousAt
  have hb0 := n29_b_real ha
  have hb0ne : z9_b (a : ℂ) ≠ 0 := n29_b_ne ha'
  have hγ0 : γ₁ < (e / z9_b (a : ℂ)).re := by
    rw [hb0, he, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin]
    rw [show ((Real.cos (-δ) : ℂ) + (Real.sin (-δ) : ℂ) * I) / (sa : ℂ) =
      ((Real.cos (-δ) / sa : ℝ) : ℂ) + ((Real.sin (-δ) / sa : ℝ) : ℂ) * I by push_cast; ring]
    simp only [add_re, ofReal_re, mul_re, ofReal_im, I_re, I_im, mul_zero, mul_one, sub_zero,
      Real.cos_neg, γ₁]
    rw [add_zero, div_lt_div_iff₀ (by positivity) hsa]; nlinarith
  -- `z = 2πy/b − 2πic₀/x = z₀(p) + 2πs·e/b`
  set z₀ : ℂ × ℂ → ℂ := fun p ↦ 2 * π * y₀ / z9_b p.1 - 2 * π * I * p.2 / p.1
  have hz₀ : ContinuousAt z₀ ((a : ℂ), c₀) := by
    have h1 : ContinuousAt (fun p : ℂ × ℂ ↦ z9_b p.1) ((a : ℂ), c₀) :=
      hcb.comp (f := fun p : ℂ × ℂ ↦ p.1) continuous_fst.continuousAt
    exact (continuousAt_const.div h1 hb0ne).sub
      ((continuousAt_const.mul continuous_snd.continuousAt).div continuous_fst.continuousAt hane)
  set R := |(z₀ ((a : ℂ), c₀)).re| + 1
  have ev1 : ∀ᶠ p in 𝓝 ((a : ℂ), c₀), |(z₀ p).re| < R :=
    ((continuous_abs.continuousAt).comp ((continuous_re.continuousAt).comp hz₀)).eventually
      (gt_mem_nhds (by simp [R]))
  have hc2 : ContinuousAt (fun p : ℂ × ℂ ↦ (e / z9_b p.1).re) ((a : ℂ), c₀) := by
    have h : ContinuousAt (fun x : ℂ ↦ (e / z9_b x).re) (a : ℂ) :=
      continuous_re.continuousAt.comp (continuousAt_const.div hcb hb0ne)
    exact h.comp_of_eq (f := fun p : ℂ × ℂ ↦ p.1) (x := ((a : ℂ), c₀))
      continuous_fst.continuousAt rfl
  have ev2 : ∀ᶠ p in 𝓝 ((a : ℂ), c₀), γ₁ < (e / z9_b p.1).re :=
    hc2.eventually (lt_mem_nhds hγ0)
  have ev3 : ∀ᶠ p in 𝓝 ((a : ℂ), c₀), z9_b p.1 ≠ 0 ∧ p.1 ≠ 0 :=
    ((hcb.comp_of_eq (f := fun p : ℂ × ℂ ↦ p.1) (x := ((a : ℂ), c₀))
      continuous_fst.continuousAt rfl).eventually_ne hb0ne).and
      (continuous_fst.continuousAt.eventually_ne hane)
  have ev0 : ∀ᶠ p in 𝓝 ((a : ℂ), c₀), 0 < p.1.re :=
    continuousAt_const.eventually_lt (continuous_re.comp continuous_fst).continuousAt ha'
  obtain ⟨ρ, hρ, hball⟩ := Metric.eventually_nhds_iff.1
    (ev0.and (ev1.and (ev2.and (ev3.and hne))))
  set S₀ := (R + 1) / (2 * π * γ₁)
  have hS₀ : 0 ≤ S₀ := by positivity
  have hkey : ∀ p : ℂ × ℂ, z9_b p.1 ≠ 0 → p.1 ≠ 0 → ∀ s : ℝ,
      cexp (2 * π * (y₀ + s * e) / z9_b p.1) / cexp (2 * π * I * p.2 / p.1) =
        cexp (z₀ p + ((2 * π * s : ℝ) : ℂ) * (e / z9_b p.1)) := by
    intro p hb hx s
    rw [← Complex.exp_sub]; congr 1; simp only [z₀]; push_cast; field_simp; ring
  -- the compact part
  set S := closedBall ((a : ℂ), c₀) (ρ / 2) ×ˢ Icc (-S₀) S₀
  have hS : IsCompact S := (isCompact_closedBall _ _).prod isCompact_Icc
  have hsub : ∀ p ∈ closedBall ((a : ℂ), c₀) (ρ / 2), dist p ((a : ℂ), c₀) < ρ := fun p hp ↦
    lt_of_le_of_lt (mem_closedBall.1 hp) (by linarith)
  set F : (ℂ × ℂ) × ℝ → ℝ := fun q ↦ ‖1 + cexp (2 * π * (y₀ + q.2 * e) /
      z9_b q.1.1) / cexp (2 * π * I * q.1.2 / q.1.1)‖
  have hcont : ContinuousOn F S := by
    intro q hq
    obtain ⟨hx', -, -, ⟨hb, hx⟩, -⟩ := hball (hsub q.1 hq.1)
    have hbd : ContinuousAt (fun q : (ℂ × ℂ) × ℝ ↦ z9_b q.1.1) q :=
      (n29_differentiableAt_b hx').continuousAt.comp (f := fun q : (ℂ × ℂ) × ℝ ↦ q.1.1)
        (by fun_prop)
    refine ContinuousAt.continuousWithinAt ?_
    refine (continuous_norm.continuousAt).comp (continuousAt_const.add ?_)
    refine ContinuousAt.div (ContinuousAt.cexp ?_) (ContinuousAt.cexp ?_) (Complex.exp_ne_zero _)
    · exact (by fun_prop : ContinuousAt (fun q : (ℂ × ℂ) × ℝ ↦ 2 * π * (y₀ + q.2 * e)) q).div
        hbd hb
    · exact (by fun_prop : ContinuousAt (fun q : (ℂ × ℂ) × ℝ ↦ 2 * π * I * q.1.2) q).div
        (by fun_prop) hx
  have hSne : S.Nonempty := ⟨(((a : ℂ), c₀), 0), mem_closedBall_self (by linarith),
    ⟨by linarith, hS₀⟩⟩
  obtain ⟨q₀, hq₀, hmin⟩ := hS.exists_isMinOn hSne hcont
  have hm : 0 < F q₀ := by
    obtain ⟨-, -, -, -, h⟩ := hball (hsub q₀.1 hq₀.1)
    exact norm_pos_iff.2 (h q₀.2)
  set m := min (1 / 2) (F q₀)
  have hm0 : 0 < m := lt_min (by norm_num) hm
  refine ⟨m⁻¹, inv_pos.2 hm0, ?_⟩
  filter_upwards [ball_mem_nhds ((a : ℂ), c₀) (by linarith : 0 < ρ / 2)] with p hp s
  have hp' : dist p ((a : ℂ), c₀) < ρ := lt_trans (mem_ball.1 hp) (by linarith)
  obtain ⟨-, h1, h2, ⟨hb, hx⟩, -⟩ := hball hp'
  rw [norm_inv]
  refine inv_anti₀ hm0 ?_
  rcases le_or_gt |s| S₀ with hs | hs
  · have := isMinOn_iff.1 hmin (p, s) ⟨mem_closedBall.2 (mem_ball.1 hp).le, abs_le.1 hs⟩
    exact (min_le_right _ _).trans this
  · refine (min_le_left _ _).trans ?_
    rw [hkey p hb hx s]
    apply n33_m_one_add_exp_ge
    rw [add_re, re_ofReal_mul]
    have hRS : R + 1 = 2 * π * γ₁ * S₀ := by
      simp only [S₀]; field_simp
    obtain ⟨h1a, h1b⟩ := abs_lt.1 h1
    rcases le_or_gt 0 s with hs0 | hs0
    · rw [abs_of_nonneg hs0] at hs
      have h3 : 2 * π * s * γ₁ ≤ 2 * π * s * (e / z9_b p.1).re :=
        mul_le_mul_of_nonneg_left h2.le (by positivity)
      have h4 : 2 * π * γ₁ * S₀ < 2 * π * γ₁ * s :=
        mul_lt_mul_of_pos_left hs (by positivity)
      rw [abs_of_nonneg (by nlinarith)]; nlinarith
    · rw [abs_of_neg hs0] at hs
      have h3 : 2 * π * s * (e / z9_b p.1).re ≤ 2 * π * s * γ₁ :=
        mul_le_mul_of_nonpos_left h2.le (by nlinarith)
      have h4 : 2 * π * γ₁ * S₀ < 2 * π * γ₁ * (-s) :=
        mul_lt_mul_of_pos_left hs (by positivity)
      rw [abs_of_neg (by nlinarith)]; nlinarith

/-! ### Lemma E′ -/

/-- **Lemma E′ of v35 near a point `a > 0` of the positive real axis.** Let `0 < δ < π/2`,
`y₀ ∈ ℂ`, and suppose that the line `L = y₀ + e^{−iδ}ℝ` contains no zero of `Φ_b` (no pole of
the continuation `Ψ` of `1/Φ_b`, `n29_Psi`) for all `x` near `a`, and no pole of the kernel
`1/(1 + e^{2πy/b}/w̃)`, `w̃ = e^{2πic₀/x}`, for all `(x, c₀)` near `(a, c₀*)`. Then there is
`C` with `|1/Φ_b(y)| ≤ C` for `s ≤ 0`, `|e^{πiy²}/Φ_b(y)| ≤ C` for `s ≥ 0` and
`|1/(1 + e^{2πy/b}/w̃)| ≤ C` on `L`, `y = y₀ + s·e^{−iδ}`, for all `(x, c₀)` near `(a, c₀*)`.

Scope: the compact family of the text is replaced by a neighbourhood of one point `x = a > 0`
of the positive real axis with `δ` and `y₀` fixed (other points of the cut plane and families of
lines `(δ, y₀)` are not covered), and `w̃` is parametrised as `e^{2πic₀/x}`; the
hypotheses "no zero of `Φ_b` on `L`" and "no kernel pole on `L`" are required on a
neighbourhood (`n33_m_adm_eventually` gives them for the admissible lines). `1/Φ_b` is `Ψ`, the
continuation built from Faddeev's integral, which is `1/Φ_b` by the product formulas off the
axis (`n29_inv_Phi_upper`, `n29_inv_Phi_lower`).
[formalises: v35 Lemma E′ (near the positive real axis)] -/
theorem n33_m_lemmaE {a δ c : ℝ} (ha : 0 < a) (hδ : 0 < δ) (hδ2 : δ < π / 2) (hc : 0 < c)
    (hc1 : c < 1) (hca : c < ((a : ℂ)⁻¹).re) {y₀ c₀ : ℂ}
    (hgood : ∀ᶠ x in 𝓝 (a : ℂ), ∀ s : ℝ, n29_good x (y₀ + s * cexp (-(δ * I))))
    (hker : ∀ᶠ p in 𝓝 ((a : ℂ), c₀), ∀ s : ℝ,
      1 + cexp (2 * π * (y₀ + s * cexp (-(δ * I))) / z9_b p.1) / cexp (2 * π * I * p.2 / p.1) ≠ 0) :
    ∃ C > 0, ∀ᶠ p in 𝓝 ((a : ℂ), c₀), ∀ s : ℝ,
      (s ≤ 0 → ‖n29_Psi p.1 c (y₀ + s * cexp (-(δ * I)))‖ ≤ C) ∧
      (0 ≤ s → ‖cexp (π * I * (y₀ + s * cexp (-(δ * I))) ^ 2) *
        n29_Psi p.1 c (y₀ + s * cexp (-(δ * I)))‖ ≤ C) ∧
      ‖(1 + cexp (2 * π * (y₀ + s * cexp (-(δ * I))) / z9_b p.1) /
        cexp (2 * π * I * p.2 / p.1))⁻¹‖ ≤ C := by
  obtain ⟨C, hC, hψ⟩ := n33_m_psi_bound ha hδ hδ2 hc hc1 hca hgood
  obtain ⟨K, hK, hk⟩ := n33_m_kernel_bound ha hδ hδ2 hker
  have hψ' : ∀ᶠ p in 𝓝 ((a : ℂ), c₀), ∀ s : ℝ,
      (s ≤ 0 → ‖n29_Psi p.1 c (y₀ + s * cexp (-(δ * I)))‖ ≤ C) ∧
      (0 ≤ s → ‖cexp (π * I * (y₀ + s * cexp (-(δ * I))) ^ 2) *
        n29_Psi p.1 c (y₀ + s * cexp (-(δ * I)))‖ ≤ C) :=
    (continuous_fst.tendsto ((a : ℂ), c₀)).eventually hψ
  refine ⟨max C K, lt_max_of_lt_left hC, ?_⟩
  filter_upwards [hψ', hk] with p h1 h2 s
  exact ⟨fun hs ↦ ((h1 s).1 hs).trans (le_max_left _ _),
    fun hs ↦ ((h1 s).2 hs).trans (le_max_left _ _), (h2 s).trans (le_max_right _ _)⟩

end MockTheta.N33
