module

public import MockTheta.LemmaP239
public import QSeries.Analytic.ConvExpReal
import Mathlib.Tactic

/-!
# `E` is holomorphic on `Ω′ = {Im u > 0, |Im s| < π·Im u}` (v232 §2)

Each term of `ρ̂(e^{iu}, s)` is holomorphic on `Ω′` (there `|e^{iu}e^{±is/(πn)}| < 1`), with bounds
uniform on compact subsets, so `ρ̂(e^{iu}, s)` is holomorphic on `Ω′` (`n76_qd_rhoP_diff`). `Ω′` is
open and star-shaped in `s` along real segments, so the convolution exponential `E = Econv` of
Lemma P239 of v210 is holomorphic on `Ω′` (`n76_qd_Econv_diff`, by
`QSeries.Analytic.convExp_differentiableOn_of_isStarR`). `Ω′` is not star-shaped for complex
factors, and it is not contained in the set `Ω` of v210.
-/

@[expose] public section

open Complex Set Filter Topology Metric
open scoped Real

noncomputable section

namespace MockTheta.N76

open MockTheta.V210

/-- `Ω′ = {(u, s) : Im u > 0, |Im s| < π·Im u}`. -/
def n76_qd_Om : Set (ℂ × ℂ) := {p | 0 < p.1.im ∧ |p.2.im| < π * p.1.im}

lemma n76_qd_isOpen_Om : IsOpen n76_qd_Om :=
  (isOpen_lt continuous_const (continuous_im.comp continuous_fst)).inter
    (isOpen_lt (continuous_abs.comp (continuous_im.comp continuous_snd))
      (continuous_const.mul (continuous_im.comp continuous_fst)))

lemma n76_qd_isStarR_Om : QSeries.Analytic.IsStarR n76_qd_Om := by
  rintro p ⟨h1, h2⟩ t ht
  refine ⟨h1, ?_⟩
  change |((t : ℂ) * p.2).im| < π * p.1.im
  rw [im_ofReal_mul, abs_mul, abs_of_nonneg ht.1]
  calc t * |p.2.im| ≤ 1 * |p.2.im| := by gcongr; exact ht.2
    _ < π * p.1.im := by rw [one_mul]; exact h2

/-- For real `|a| ≤ 1/π`, `Im(u + as) ≥ Im u − |Im s|/π`. -/
lemma n76_qd_im_lin {p : ℂ × ℂ} {a : ℝ} (ha : |a| ≤ 1 / π) :
    p.1.im - |p.2.im| / π ≤ (p.1 + (a : ℂ) * p.2).im := by
  rw [add_im, im_ofReal_mul]
  have h1 : |a * p.2.im| ≤ |p.2.im| / π := by
    rw [abs_mul]
    calc |a| * |p.2.im| ≤ 1 / π * |p.2.im| := by gcongr
      _ = |p.2.im| / π := by ring
  linarith [neg_abs_le (a * p.2.im)]

lemma n76_qd_coef_real (n : ℕ) :
    (1 / (π * ((n : ℂ) + 1)) : ℂ) = ((1 / (π * ((n : ℝ) + 1)) : ℝ) : ℂ) := by push_cast; rfl

lemma n76_qd_abs_coef_le (n : ℕ) : |1 / (π * ((n : ℝ) + 1))| ≤ 1 / π := by
  rw [abs_of_nonneg (by positivity)]
  exact one_div_le_one_div_of_le Real.pi_pos (le_mul_of_one_le_right Real.pi_pos.le
    (by have := (Nat.cast_nonneg n : (0 : ℝ) ≤ n); linarith))

/-- Uniform bounds on a compact subset of `Ω′`, for real `|a| ≤ 1/π`. -/
lemma n76_qd_compact_bounds {K : Set (ℂ × ℂ)} (hK : IsCompact K) (hKΩ : K ⊆ n76_qd_Om) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ p ∈ K, ∀ a : ℝ, |a| ≤ 1 / π →
      δ ≤ ‖1 - cexp (I * (p.1 + (a : ℂ) * p.2))‖ ∧ ‖cexp (I * (p.1 + (a : ℂ) * p.2))‖ ≤ 1 := by
  rcases K.eq_empty_or_nonempty with hE | hne
  · exact ⟨1, one_pos, fun p hp ↦ by simp [hE] at hp⟩
  obtain ⟨p0, hp0, hmin⟩ := hK.exists_isMinOn hne
    (f := fun p : ℂ × ℂ ↦ p.1.im - |p.2.im| / π) (by fun_prop)
  set η := p0.1.im - |p0.2.im| / π
  have hη : 0 < η := by
    obtain ⟨h1, h2⟩ := hKΩ hp0
    have : |p0.2.im| / π < p0.1.im := by rw [div_lt_iff₀ Real.pi_pos]; linarith
    simp only [η]; linarith
  have he : Real.exp (-η) < 1 := Real.exp_lt_one_iff.2 (by linarith)
  refine ⟨1 - Real.exp (-η), by linarith, fun p hp a ha ↦ ?_⟩
  have hv : η ≤ (p.1 + (a : ℂ) * p.2).im := (hmin hp).trans (n76_qd_im_lin ha)
  have hn : ‖cexp (I * (p.1 + (a : ℂ) * p.2))‖ ≤ Real.exp (-η) := by
    rw [norm_cexp_I_mul]; exact Real.exp_le_exp.2 (by linarith)
  refine ⟨?_, hn.trans he.le⟩
  have := norm_sub_norm_le (1 : ℂ) (cexp (I * (p.1 + (a : ℂ) * p.2)))
  rw [norm_one] at this
  linarith

lemma n76_qd_hasFDerivAt_fT {p : ℂ × ℂ}
    (hb : ∀ a : ℝ, |a| ≤ 1 / π → ‖cexp (I * (p.1 + (a : ℂ) * p.2))‖ < 1) (n : ℕ) :
    HasFDerivAt (fT n) (fT' n p) p := by
  have hne : ∀ a : ℝ, |a| ≤ 1 / π → 1 - cexp (I * (p.1 + (a : ℂ) * p.2)) ≠ 0 := by
    intro a ha h0
    have := hb a ha
    rw [← sub_eq_zero.1 h0, norm_one] at this
    exact lt_irrefl _ this
  have hpair : ∀ a : ℝ, |a| ≤ 1 / π → HasFDerivAt (fun q : ℂ × ℂ ↦ gy (q.1 + (a : ℂ) * q.2))
      (gy' (p.1 + (a : ℂ) * p.2) • Lin (a : ℂ)) p := by
    intro a ha
    have hL : HasFDerivAt (fun q : ℂ × ℂ ↦ q.1 + (a : ℂ) * q.2) (Lin (a : ℂ)) p :=
      (Lin (a : ℂ)).hasFDerivAt.congr_of_eventuallyEq
        (Eventually.of_forall fun q ↦ (Lin_apply (a : ℂ) q).symm)
    exact HasDerivAt.comp_hasFDerivAt (h₂ := gy) (f := fun q : ℂ × ℂ ↦ q.1 + (a : ℂ) * q.2) p
      (hasDerivAt_gy (hne a ha)) hL
  have ha := n76_qd_abs_coef_le n
  have ha' : |-(1 / (π * ((n : ℝ) + 1)))| ≤ 1 / π := by rw [abs_neg]; exact ha
  have h := ((hpair _ ha).add (hpair _ ha')).const_mul (1 / (2 * π ^ 2 * ((n : ℂ) + 1) ^ 2))
  have hf : fT n = fun q : ℂ × ℂ ↦ 1 / (2 * π ^ 2 * ((n : ℂ) + 1) ^ 2) *
      (gy (q.1 + (((1 / (π * ((n : ℝ) + 1)) : ℝ)) : ℂ) * q.2) +
        gy (q.1 + (((-(1 / (π * ((n : ℝ) + 1)))) : ℝ) : ℂ) * q.2)) := by
    funext q; rw [fT, rhoTerm_eq, n76_qd_coef_real]; push_cast; ring_nf
  have hf' : fT' n p = (1 / (2 * π ^ 2 * ((n : ℂ) + 1) ^ 2)) •
      (gy' (p.1 + (((1 / (π * ((n : ℝ) + 1)) : ℝ)) : ℂ) * p.2) •
          Lin (((1 / (π * ((n : ℝ) + 1)) : ℝ)) : ℂ) +
        gy' (p.1 + (((-(1 / (π * ((n : ℝ) + 1)))) : ℝ) : ℂ) * p.2) •
          Lin (((-(1 / (π * ((n : ℝ) + 1)))) : ℝ) : ℂ)) := by
    rw [fT', n76_qd_coef_real]; push_cast; rfl
  rw [hf, hf']; exact h

/-- Bounds for one term and its derivative at a point with the bounds for real `|a| ≤ 1/π`. -/
lemma n76_qd_term_bounds {δ : ℝ} (hδ : 0 < δ) {p : ℂ × ℂ}
    (hb : ∀ a : ℝ, |a| ≤ 1 / π →
      δ ≤ ‖1 - cexp (I * (p.1 + (a : ℂ) * p.2))‖ ∧ ‖cexp (I * (p.1 + (a : ℂ) * p.2))‖ ≤ 1)
    (n : ℕ) :
    ‖fT n p‖ ≤ 1 / (2 * π ^ 2 * ((n : ℝ) + 1) ^ 2) * (2 * (1 / δ)) ∧
      ‖fT' n p‖ ≤ 1 / (2 * π ^ 2 * ((n : ℝ) + 1) ^ 2) * (2 * (1 / δ ^ 2 * (1 + 1 / π))) := by
  have ha := n76_qd_abs_coef_le n
  have ha' : |-(1 / (π * ((n : ℝ) + 1)))| ≤ 1 / π := by rw [abs_neg]; exact ha
  have hg : ∀ a : ℝ, |a| ≤ 1 / π → ‖gy (p.1 + (a : ℂ) * p.2)‖ ≤ 1 / δ ∧
      ‖gy' (p.1 + (a : ℂ) * p.2)‖ ≤ 1 / δ ^ 2 := by
    intro a ha
    obtain ⟨h1, h2⟩ := hb a ha
    constructor
    · rw [gy, yf, norm_div]
      exact div_le_div₀ zero_le_one h2 hδ h1
    · rw [gy', norm_div, norm_mul, norm_I, one_mul, norm_pow]
      exact div_le_div₀ zero_le_one h2 (by positivity) (pow_le_pow_left₀ hδ.le h1 2)
  obtain ⟨g1, g1'⟩ := hg _ ha
  obtain ⟨g2, g2'⟩ := hg _ ha'
  have hc := norm_coef2 n
  have hl : ∀ a : ℝ, |a| ≤ 1 / π → ‖Lin (a : ℂ)‖ ≤ 1 + 1 / π := fun a ha ↦
    (norm_Lin_le _).trans (by rw [norm_real, Real.norm_eq_abs]; linarith)
  constructor
  · rw [fT, rhoTerm_eq, norm_mul, hc, n76_qd_coef_real,
      show -(((1 / (π * ((n : ℝ) + 1)) : ℝ)) : ℂ) = (((-(1 / (π * ((n : ℝ) + 1)))) : ℝ) : ℂ) by
        push_cast; ring]
    gcongr
    calc _ ≤ ‖gy (p.1 + (((1 / (π * ((n : ℝ) + 1)) : ℝ)) : ℂ) * p.2)‖ +
          ‖gy (p.1 + (((-(1 / (π * ((n : ℝ) + 1)))) : ℝ) : ℂ) * p.2)‖ := norm_add_le _ _
      _ ≤ 1 / δ + 1 / δ := add_le_add g1 g2
      _ = _ := by ring
  · rw [fT', norm_smul, hc, n76_qd_coef_real,
      show -(((1 / (π * ((n : ℝ) + 1)) : ℝ)) : ℂ) = (((-(1 / (π * ((n : ℝ) + 1)))) : ℝ) : ℂ) by
        push_cast; ring]
    gcongr
    calc _ ≤ ‖gy' (p.1 + (((1 / (π * ((n : ℝ) + 1)) : ℝ)) : ℂ) * p.2) •
            Lin (((1 / (π * ((n : ℝ) + 1)) : ℝ)) : ℂ)‖ +
          ‖gy' (p.1 + (((-(1 / (π * ((n : ℝ) + 1)))) : ℝ) : ℂ) * p.2) •
            Lin (((-(1 / (π * ((n : ℝ) + 1)))) : ℝ) : ℂ)‖ := norm_add_le _ _
      _ ≤ 1 / δ ^ 2 * (1 + 1 / π) + 1 / δ ^ 2 * (1 + 1 / π) := by
          rw [norm_smul, norm_smul]
          exact add_le_add (mul_le_mul g1' (hl _ ha) (norm_nonneg _) (by positivity))
            (mul_le_mul g2' (hl _ ha') (norm_nonneg _) (by positivity))
      _ = _ := by ring

/-- `(u, s) ↦ ρ̂(e^{iu}, s)` is holomorphic on `Ω′`. -/
theorem n76_qd_rhoP_diff : DifferentiableOn ℂ rhoP n76_qd_Om := by
  intro p0 hp0
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.1 n76_qd_isOpen_Om p0 hp0
  have hcb : closedBall p0 (ε / 2) ⊆ n76_qd_Om :=
    (closedBall_subset_ball (by linarith)).trans hball
  obtain ⟨δ, hδ, hb⟩ := n76_qd_compact_bounds (isCompact_closedBall p0 (ε / 2)) hcb
  have hu : Summable fun n : ℕ ↦
      1 / (2 * π ^ 2 * ((n : ℝ) + 1) ^ 2) * (2 * (1 / δ ^ 2 * (1 + 1 / π))) :=
    (summable_inv_sq.mul_left (1 / (2 * π ^ 2))).mul_right (2 * (1 / δ ^ 2 * (1 + 1 / π)))
      |>.congr fun n ↦ by
        have : (n : ℝ) + 1 ≠ 0 := by positivity
        field_simp
  have hu0 : Summable fun n : ℕ ↦ 1 / (2 * π ^ 2 * ((n : ℝ) + 1) ^ 2) * (2 * (1 / δ)) :=
    (summable_inv_sq.mul_left (1 / (2 * π ^ 2))).mul_right (2 * (1 / δ)) |>.congr fun n ↦ by
      have : (n : ℝ) + 1 ≠ 0 := by positivity
      field_simp
  have hsub : ball p0 (ε / 2) ⊆ closedBall p0 (ε / 2) := ball_subset_closedBall
  have hlt : ∀ p ∈ closedBall p0 (ε / 2), ∀ a : ℝ, |a| ≤ 1 / π →
      ‖cexp (I * (p.1 + (a : ℂ) * p.2))‖ < 1 := by
    intro p hp a ha
    have h1 := (hb p hp a ha).1
    have h2 := (hb p hp a ha).2
    by_contra hcon
    have he : ‖cexp (I * (p.1 + (a : ℂ) * p.2))‖ = 1 := le_antisymm h2 (not_lt.1 hcon)
    have h3 := norm_sub_norm_le (1 : ℂ) (cexp (I * (p.1 + (a : ℂ) * p.2)))
    have h4 := (hcb hp).1
    -- the norm is `e^{−Im(...)}` with positive imaginary part
    rw [norm_cexp_I_mul] at he
    have hv := n76_qd_im_lin (p := p) ha
    have hO := hcb hp
    have : |p.2.im| / π < p.1.im := by rw [div_lt_iff₀ Real.pi_pos]; linarith [hO.2]
    have hpos : 0 < (p.1 + (a : ℂ) * p.2).im := by linarith
    have := Real.exp_lt_one_iff.2 (show -(p.1 + (a : ℂ) * p.2).im < 0 by linarith)
    linarith
  have hD := hasFDerivAt_tsum_of_isPreconnected (f := fT) (f' := fT') hu isOpen_ball
    (convex_ball p0 (ε / 2)).isPreconnected
    (fun n x hx ↦ n76_qd_hasFDerivAt_fT (hlt x (hsub hx)) n)
    (fun n x hx ↦ (n76_qd_term_bounds hδ (hb x (hsub hx)) n).2) (mem_ball_self (by linarith))
    (Summable.of_norm_bounded hu0 fun n ↦ (n76_qd_term_bounds hδ (hb p0 (hsub (mem_ball_self
      (by linarith)))) n).1)
    (mem_ball_self (by linarith))
  have he : rhoP = fun p ↦ ∑' n, fT n p := by
    funext p; rfl
  rw [he]
  exact hD.differentiableAt.differentiableWithinAt

lemma n76_qd_convP_eq (n : ℕ) : convP n = QSeries.Analytic.convPow rhoP n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    funext p
    rw [convP, QSeries.Analytic.convPow, ← ih]
    rfl

lemma n76_qd_Econv_eq : Econv = QSeries.Analytic.convExp rhoP := by
  funext p
  rw [Econv, QSeries.Analytic.convExp]
  simp_rw [n76_qd_convP_eq]

/-- `E(u, s)` is holomorphic on `Ω′`. -/
theorem n76_qd_Econv_diff : DifferentiableOn ℂ Econv n76_qd_Om := by
  rw [n76_qd_Econv_eq]
  exact QSeries.Analytic.convExp_differentiableOn_of_isStarR n76_qd_isStarR_Om n76_qd_isOpen_Om
    n76_qd_rhoP_diff

lemma n76_qd_mem_Om_real {u : ℂ} (hu : 0 < u.im) (x : ℝ) : ((u, (x : ℂ)) : ℂ × ℂ) ∈ n76_qd_Om :=
  ⟨hu, by simp only [ofReal_im, abs_zero]; positivity⟩

end MockTheta.N76
