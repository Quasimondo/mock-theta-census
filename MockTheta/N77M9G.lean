module

public import MockTheta.N43G
import Mathlib.Tactic

/-!
# v276 Lemma P375 (2): v17 Lemma G for every pole distance `d ∈ (0, 1]`

Notation of `MockTheta.N43G`: `g(ζ) = ζ²/(1 + ζ)` (`N43.n43_g`),
`D_N(w) = Π_{j=1}^{N} g(e^{−ωⱼ})`, `ωⱼ = w + t(j − ½)` (`N43.n43_D`). Here
`c₃(d) = 2e^{−d/2}·sin(d/2)` (`n77_m9_c3`), `L(d) = 2 + 1/c₃(d)` (`n77_m9_L`).

* `n77_m9_one_add_exp_ge`: `|1 + e^{ω}| ≥ c₃(d)` if `ω` has distance `≥ d` from `iπ(2ℤ + 1)`;
* `n77_m9_lemmaG`: **Lemma P375 (2)**, `|g(e^{−ω})| ≤ ½·e^{L(d)|ω|}`;
* `n77_m9_corG`: the corresponding bound on `D_N` along a line `e^{iα}ℝ` with `N|t| ≤ c₁` and
  `π|cos α| − c₁ ≥ d`: `|D_N(w)| ≤ e^{−(ln 2 − L(d)c₁)N + L(d)c₁|w|/|t|}`.
-/

@[expose] public section

open Complex Set
open scoped Real

noncomputable section

namespace MockTheta.N77

open MockTheta.N43

/-- `c₃(d) = 2e^{−d/2}·sin(d/2)`. -/
def n77_m9_c3 (d : ℝ) : ℝ := 2 * Real.exp (-(d / 2)) * Real.sin (d / 2)

/-- `L(d) = 2 + 1/c₃(d)`. -/
def n77_m9_L (d : ℝ) : ℝ := 2 + 1 / n77_m9_c3 d

section dist

variable {d : ℝ}

lemma n77_m9_sin_pos (hd0 : 0 < d) (hd1 : d ≤ 1) : 0 < Real.sin (d / 2) :=
  Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith [Real.pi_gt_three])

lemma n77_m9_c3_pos (hd0 : 0 < d) (hd1 : d ≤ 1) : 0 < n77_m9_c3 d := by
  unfold n77_m9_c3; have := n77_m9_sin_pos hd0 hd1; positivity

lemma n77_m9_L_pos (hd0 : 0 < d) (hd1 : d ≤ 1) : 0 < n77_m9_L d := by
  unfold n77_m9_L; have := n77_m9_c3_pos hd0 hd1; positivity

lemma n77_m9_c3_sq : n77_m9_c3 d ^ 2 = 4 * Real.exp (-d) * Real.sin (d / 2) ^ 2 := by
  unfold n77_m9_c3
  have : Real.exp (-(d / 2)) ^ 2 = Real.exp (-d) := by rw [← Real.exp_nat_mul]; congr 1; ring
  rw [mul_pow, mul_pow, this]; ring

/-- `c₃(d) ≤ 1 − e^{−d}` (`sin ≤ sinh`). -/
lemma n77_m9_c3_le (hd0 : 0 < d) : n77_m9_c3 d ≤ 1 - Real.exp (-d) := by
  have hs : Real.sin (d / 2) ≤ Real.sinh (d / 2) :=
    (Real.sin_le (by linarith)).trans (Real.self_le_sinh_iff.2 (by linarith))
  have e : 1 - Real.exp (-d) = 2 * Real.exp (-(d / 2)) * Real.sinh (d / 2) := by
    rw [Real.sinh_eq]
    have e1 : Real.exp (-(d / 2)) * Real.exp (d / 2) = 1 := by rw [← Real.exp_add]; simp
    have e2 : Real.exp (-(d / 2)) * Real.exp (-(d / 2)) = Real.exp (-d) := by
      rw [← Real.exp_add]; congr 1; ring
    linear_combination -e1 + e2
  rw [e]; unfold n77_m9_c3
  exact mul_le_mul_of_nonneg_left hs (by positivity)

/-- `sin(x/2) ≥ (x/d)·sin(d/2)` for `0 ≤ x ≤ d ≤ 1` (concavity of `sin`). -/
lemma n77_m9_sin_mul_ge (hd0 : 0 < d) (hd1 : d ≤ 1) {x : ℝ} (h0 : 0 ≤ x) (h1 : x ≤ d) :
    x / d * Real.sin (d / 2) ≤ Real.sin (x / 2) := by
  have hc := strictConcaveOn_sin_Icc.concaveOn
  have hpi := Real.pi_gt_three
  have hxd : 0 ≤ x / d := div_nonneg h0 hd0.le
  have hxd1 : x / d ≤ 1 := (div_le_one hd0).2 h1
  have := hc.2 (show (0 : ℝ) ∈ Icc 0 π from ⟨le_rfl, by linarith⟩)
    (show (d / 2 : ℝ) ∈ Icc 0 π from ⟨by linarith, by linarith⟩)
    (show 0 ≤ 1 - x / d by linarith) hxd (by ring : 1 - x / d + x / d = 1)
  simp only [smul_eq_mul, mul_zero, zero_add, Real.sin_zero] at this
  rw [show x / d * (d / 2) = x / 2 by field_simp] at this
  linarith

/-- `|1 − e^η| ≥ c₃(d)` for `|η| ≥ d`, `|Im η| ≤ π`. -/
lemma n77_m9_one_sub_exp_ge (hd0 : 0 < d) (hd1 : d ≤ 1) {a b : ℝ} (hb : |b| ≤ π)
    (hη : d ≤ ‖(a : ℂ) + b * I‖) : n77_m9_c3 d ≤ ‖1 - cexp (a + b * I)‖ := by
  have hc3 := n77_m9_c3_pos hd0 hd1
  have hc3le := n77_m9_c3_le hd0
  have hnorm : ‖cexp (a + b * I)‖ = Real.exp a := by
    rw [Complex.norm_exp]; simp
  rcases le_or_gt a (-d) with ha | ha
  · have h1 : 1 - Real.exp a ≤ ‖1 - cexp (a + b * I)‖ := by
      have := norm_sub_norm_le (1 : ℂ) (cexp (a + b * I))
      rwa [norm_one, hnorm] at this
    have h2 : Real.exp a ≤ Real.exp (-d) := Real.exp_le_exp.2 ha
    linarith
  rcases le_or_gt d a with ha' | ha'
  · have h1 : Real.exp a - 1 ≤ ‖1 - cexp (a + b * I)‖ := by
      have := norm_sub_norm_le (cexp (a + b * I)) (1 : ℂ)
      rwa [norm_one, hnorm, norm_sub_rev] at this
    have h2 : Real.exp d ≤ Real.exp a := Real.exp_le_exp.2 ha'
    have h3 : 1 + d ≤ Real.exp d := by linarith [Real.add_one_le_exp d]
    have h5 : -d + 1 ≤ Real.exp (-d) := Real.add_one_le_exp (-d)
    linarith
  have hsq := n43_norm_sq_one_sub_exp a b
  have hea : Real.exp (-d) ≤ Real.exp a := Real.exp_le_exp.2 ha.le
  have hs0 := n77_m9_sin_pos hd0 hd1
  have habs : |Real.sin (b / 2)| = Real.sin (|b| / 2) := by
    rw [Real.abs_sin_eq_sin_abs_of_abs_le_pi (by
      rw [abs_div, abs_two]; linarith [abs_nonneg b, Real.pi_gt_three]), abs_div, abs_two]
  have key : n77_m9_c3 d ^ 2 ≤ ‖1 - cexp (a + b * I)‖ ^ 2 := by
    rw [hsq, n77_m9_c3_sq]
    rcases le_or_gt d |b| with hb1 | hb1
    · have hsb : Real.sin (d / 2) ≤ |Real.sin (b / 2)| := by
        rw [habs]
        exact Real.sin_le_sin_of_le_of_le_pi_div_two (by linarith [Real.pi_gt_three])
          (by linarith) (by linarith)
      have : Real.sin (d / 2) ^ 2 ≤ Real.sin (b / 2) ^ 2 := by
        rw [← sq_abs (Real.sin (b / 2))]; exact pow_le_pow_left₀ hs0.le hsb 2
      nlinarith [sq_nonneg (Real.exp a - 1), Real.exp_pos (-d)]
    · have hab : d ^ 2 ≤ a ^ 2 + b ^ 2 := by
        have hn : ‖(a : ℂ) + b * I‖ ^ 2 = a ^ 2 + b ^ 2 := by
          rw [Complex.sq_norm, normSq_apply]; simp; ring
        rw [← hn]; exact pow_le_pow_left₀ hd0.le hη 2
      have hsb : |b| / d * Real.sin (d / 2) ≤ |Real.sin (b / 2)| := by
        rw [habs]; exact n77_m9_sin_mul_ge hd0 hd1 (abs_nonneg b) hb1.le
      have hsb2 : b ^ 2 * (Real.sin (d / 2) / d) ^ 2 ≤ Real.sin (b / 2) ^ 2 := by
        rw [← sq_abs b, ← sq_abs (Real.sin (b / 2)), ← mul_pow]
        refine pow_le_pow_left₀ (mul_nonneg (abs_nonneg b) (div_nonneg hs0.le hd0.le)) ?_ 2
        calc |b| * (Real.sin (d / 2) / d) = |b| / d * Real.sin (d / 2) := by ring
          _ ≤ _ := hsb
      have hsinh : (Real.exp a - 1) ^ 2 = Real.exp a * (2 * Real.sinh (a / 2)) ^ 2 := by
        rw [Real.sinh_eq]
        have e1 : Real.exp a = Real.exp (a / 2) ^ 2 := by
          rw [← Real.exp_nat_mul]; congr 1; push_cast; ring
        have e2 : Real.exp (a / 2) * Real.exp (-(a / 2)) = 1 := by
          rw [← Real.exp_add]; simp
        rw [e1]
        linear_combination (2 * Real.exp (a / 2) ^ 2 -
          (Real.exp (a / 2) * Real.exp (-(a / 2)) + 1)) * e2
      have hsh : a ^ 2 ≤ (2 * Real.sinh (a / 2)) ^ 2 := by
        have h1 : |a / 2| ≤ |Real.sinh (a / 2)| := by
          rw [Real.abs_sinh]; exact Real.self_le_sinh_iff.2 (abs_nonneg _)
        have h2 : |a| ≤ |2 * Real.sinh (a / 2)| := by
          rw [abs_mul, abs_two]; rw [abs_div, abs_two] at h1; linarith
        rw [← sq_abs a, ← sq_abs (2 * Real.sinh (a / 2))]
        exact pow_le_pow_left₀ (abs_nonneg _) h2 2
      have hea0 := Real.exp_pos a
      set σ := Real.sin (d / 2) / d with hσ
      have hσd : σ * d = Real.sin (d / 2) := by simp only [σ]; field_simp
      have h4s : 4 * σ ^ 2 ≤ 1 := by
        have hsl : Real.sin (d / 2) ≤ d / 2 := Real.sin_le (by linarith)
        have : σ ≤ 1 / 2 := by
          simp only [σ]; rw [div_le_iff₀ hd0]; linarith
        have : 0 ≤ σ := by simp only [σ]; positivity
        nlinarith
      have k1 : Real.exp a * a ^ 2 ≤ (Real.exp a - 1) ^ 2 := by
        rw [hsinh]; exact mul_le_mul_of_nonneg_left hsh hea0.le
      have k2 : 4 * Real.exp a * (b ^ 2 * σ ^ 2) ≤ 4 * Real.exp a * Real.sin (b / 2) ^ 2 :=
        mul_le_mul_of_nonneg_left hsb2 (by positivity)
      have k3 : 4 * σ ^ 2 * a ^ 2 ≤ a ^ 2 := by nlinarith [sq_nonneg a]
      have k4 : 4 * Real.sin (d / 2) ^ 2 ≤ 4 * σ ^ 2 * (a ^ 2 + b ^ 2) := by
        rw [← hσd]; nlinarith [sq_nonneg σ]
      calc 4 * Real.exp (-d) * Real.sin (d / 2) ^ 2
          = Real.exp (-d) * (4 * Real.sin (d / 2) ^ 2) := by ring
        _ ≤ Real.exp a * (4 * Real.sin (d / 2) ^ 2) :=
          mul_le_mul_of_nonneg_right hea (by positivity)
        _ ≤ Real.exp a * (4 * σ ^ 2 * (a ^ 2 + b ^ 2)) := mul_le_mul_of_nonneg_left k4 hea0.le
        _ = Real.exp a * (4 * σ ^ 2 * a ^ 2) + 4 * Real.exp a * (b ^ 2 * σ ^ 2) := by ring
        _ ≤ Real.exp a * a ^ 2 + 4 * Real.exp a * (b ^ 2 * σ ^ 2) := by
          nlinarith [mul_le_mul_of_nonneg_left k3 hea0.le]
        _ ≤ _ := by linarith
  exact (pow_le_pow_iff_left₀ hc3.le (norm_nonneg _) two_ne_zero).1 key

/-- **`|1 + e^{ω}| ≥ c₃(d)`** if `ω` has distance `≥ d` from every `iπ(2m + 1)`. -/
theorem n77_m9_one_add_exp_ge (hd0 : 0 < d) (hd1 : d ≤ 1) {ω : ℂ}
    (h : ∀ m : ℤ, d ≤ ‖ω - I * π * (2 * m + 1)‖) : n77_m9_c3 d ≤ ‖1 + cexp ω‖ := by
  have hpi := Real.pi_pos
  set m : ℤ := ⌊ω.im / (2 * π)⌋
  have hm1 : (m : ℝ) ≤ ω.im / (2 * π) := Int.floor_le _
  have hm2 : ω.im / (2 * π) < m + 1 := Int.lt_floor_add_one _
  rw [le_div_iff₀ (by positivity)] at hm1
  rw [div_lt_iff₀ (by positivity)] at hm2
  set b : ℝ := ω.im - π * (2 * m + 1)
  have hb : |b| ≤ π := abs_le.2 ⟨by simp only [b]; nlinarith, by simp only [b]; nlinarith⟩
  have hω : ω = ((ω.re : ℝ) + b * I) + I * π * (2 * m + 1) := by
    apply Complex.ext <;> simp [b]
  have he : cexp (I * π * (2 * m + 1)) = -1 := by
    have : I * π * (2 * m + 1) = ((m : ℂ) * (2 * π * I)) + π * I := by ring
    rw [this, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, Complex.exp_pi_mul_I]; ring
  have e1 : 1 + cexp ω = 1 - cexp ((ω.re : ℝ) + b * I) := by
    rw [show cexp ω = cexp ((ω.re : ℝ) + b * I) * cexp (I * π * (2 * m + 1)) by
      rw [← Complex.exp_add, ← hω], he]
    ring
  rw [e1]
  refine n77_m9_one_sub_exp_ge hd0 hd1 hb ?_
  have hη : ω - I * π * (2 * m + 1) = (ω.re : ℂ) + b * I := by linear_combination hω
  have := h m
  rwa [hη] at this

/-- **v276 Lemma P375 (2)** (v17 Lemma G for a pole distance `d ∈ (0, 1]`): if every point of
the segment `[0, ω]` has distance `≥ d` from all points `iπ(2m + 1)`, then
`|g(e^{−ω})| ≤ ½·e^{L(d)|ω|}`, `L(d) = 2 + 1/c₃(d)`, `c₃(d) = 2e^{−d/2}·sin(d/2)`.

Scope: as stated; the proof is Grönwall's inequality for `F(s) = 2g(e^{−sω})` as in
`N43.n43_lemmaG` (`d = 1`).
[formalises: v276 Lemma P375 (2)] -/
theorem n77_m9_lemmaG (hd0 : 0 < d) (hd1 : d ≤ 1) {ω : ℂ}
    (h : ∀ s ∈ Icc (0 : ℝ) 1, ∀ m : ℤ, d ≤ ‖s * ω - I * π * (2 * m + 1)‖) :
    ‖n43_g (cexp (-ω))‖ ≤ 1 / 2 * Real.exp (n77_m9_L d * ‖ω‖) := by
  have hc3 := n77_m9_c3_pos hd0 hd1
  have hlow : ∀ s ∈ Icc (0 : ℝ) 1, n77_m9_c3 d ≤ ‖1 + cexp (s * ω)‖ := fun s hs ↦
    n77_m9_one_add_exp_ge hd0 hd1 (h s hs)
  have hne : ∀ s ∈ Icc (0 : ℝ) 1, 1 + cexp (s * ω) ≠ 0 := fun s hs h0 ↦ by
    have := hlow s hs; rw [h0, norm_zero] at this; linarith
  have hder : ∀ s ∈ Icc (0 : ℝ) 1, HasDerivAt (n43_F ω)
      (n43_F ω s * (ω * (-2 + 1 / (1 + cexp (s * ω))))) s := fun s hs ↦
    n43_hasDerivAt_F ω s (hne s hs)
  have hcont : ContinuousOn (n43_F ω) (Icc 0 1) := fun s hs ↦
    (hder s hs).continuousAt.continuousWithinAt
  have hbound : ∀ s ∈ Ico (0 : ℝ) 1,
      ‖n43_F ω s * (ω * (-2 + 1 / (1 + cexp (s * ω))))‖ ≤
        n77_m9_L d * ‖ω‖ * ‖n43_F ω s‖ + 0 := by
    intro s hs
    have hs' : s ∈ Icc (0 : ℝ) 1 := Ico_subset_Icc_self hs
    have h1 : ‖-2 + 1 / (1 + cexp (s * ω))‖ ≤ n77_m9_L d := by
      refine (norm_add_le _ _).trans ?_
      have h2 : ‖(-2 : ℂ)‖ = 2 := by norm_num
      rw [h2, norm_div, norm_one, n77_m9_L]
      have : 1 / ‖1 + cexp (s * ω)‖ ≤ 1 / n77_m9_c3 d :=
        one_div_le_one_div_of_le hc3 (hlow s hs')
      linarith
    rw [add_zero, norm_mul, norm_mul]
    have := mul_le_mul_of_nonneg_left h1 (norm_nonneg ω)
    nlinarith [norm_nonneg (n43_F ω s)]
  have hF0 : ‖n43_F ω 0‖ ≤ 1 := by
    unfold n43_F n43_g; norm_num
  have hG := norm_le_gronwallBound_of_norm_deriv_right_le hcont
    (fun s hs ↦ (hder s (Ico_subset_Icc_self hs)).hasDerivWithinAt) hF0 hbound 1
    ⟨by norm_num, le_rfl⟩
  rw [gronwallBound_ε0, sub_zero, one_mul, mul_one] at hG
  have e : n43_F ω 1 = 2 * n43_g (cexp (-ω)) := by unfold n43_F; simp
  rw [e, norm_mul] at hG
  norm_num at hG
  linarith

/-- **The bound on `D_N`**: for `N|t| ≤ c₁`, `w = ρe^{iα}` and `π|cos α| − c₁ ≥ d`,
`|D_N(w)| ≤ e^{−(ln 2 − L(d)c₁)N + L(d)c₁·|w|/|t|}`. -/
theorem n77_m9_corG (hd0 : 0 < d) (hd1 : d ≤ 1) {t : ℂ} (ht : t ≠ 0) {N : ℕ} {c₁ : ℝ}
    (_hc₁ : 0 ≤ c₁) (hN : N * ‖t‖ ≤ c₁) {α ρ : ℝ} (hα : d ≤ π * |Real.cos α| - c₁) :
    ‖n43_D t (ρ * cexp (α * I)) N‖ ≤
      Real.exp (-((Real.log 2 - n77_m9_L d * c₁) * N) +
        n77_m9_L d * c₁ * (‖(ρ : ℂ) * cexp (α * I)‖ / ‖t‖)) := by
  set w : ℂ := ρ * cexp (α * I)
  have hL := (n77_m9_L_pos hd0 hd1).le
  have htn : 0 < ‖t‖ := norm_pos_iff.2 ht
  have hfac : ∀ j ∈ Finset.range N,
      ‖n43_g (cexp (-(w + t * ((j : ℂ) + 1 - 1 / 2))))‖ ≤
        1 / 2 * Real.exp (n77_m9_L d * (‖w‖ + c₁)) := by
    intro j hj
    rw [Finset.mem_range] at hj
    have hj' : ‖t * ((j : ℂ) + 1 - 1 / 2)‖ ≤ c₁ := by
      rw [norm_mul, show (j : ℂ) + 1 - 1 / 2 = ((j + 1 / 2 : ℝ) : ℂ) by push_cast; ring,
        norm_real, Real.norm_of_nonneg (by positivity)]
      have : (j : ℝ) + 1 / 2 ≤ N := by
        have : (j : ℝ) + 1 ≤ N := by exact_mod_cast hj
        linarith
      nlinarith
    refine (n77_m9_lemmaG hd0 hd1 fun s hs m ↦ ?_).trans ?_
    · have e : (s : ℂ) * (w + t * ((j : ℂ) + 1 - 1 / 2)) =
          ((s * ρ : ℝ) : ℂ) * cexp (α * I) + s * (t * ((j : ℂ) + 1 - 1 / 2)) := by
        simp only [w]; push_cast; ring
      rw [e]
      have hz : ‖(s : ℂ) * (t * ((j : ℂ) + 1 - 1 / 2))‖ ≤ c₁ := by
        rw [norm_mul, norm_real, Real.norm_of_nonneg hs.1]
        nlinarith [hs.2, norm_nonneg (t * ((j : ℂ) + 1 - 1 / 2))]
      have := n43_dist_line (α := α) (ρ := s * ρ) m ((s : ℂ) * (t * ((j : ℂ) + 1 - 1 / 2)))
      linarith
    · gcongr
      exact (norm_add_le _ _).trans (by linarith)
  have hprod : ‖n43_D t w N‖ ≤ (1 / 2 * Real.exp (n77_m9_L d * (‖w‖ + c₁))) ^ N := by
    unfold n43_D
    rw [norm_prod]
    calc _ ≤ ∏ _j ∈ Finset.range N, 1 / 2 * Real.exp (n77_m9_L d * (‖w‖ + c₁)) :=
          Finset.prod_le_prod₀ (fun _ _ ↦ norm_nonneg _) hfac
      _ = _ := by rw [Finset.prod_const, Finset.card_range]
  have e2 : (1 / 2 : ℝ) = Real.exp (-Real.log 2) := by
    rw [Real.exp_neg, Real.exp_log (by norm_num)]; norm_num
  have e : (1 / 2 * Real.exp (n77_m9_L d * (‖w‖ + c₁))) ^ N =
      Real.exp (-(Real.log 2) * N + N * (n77_m9_L d * (‖w‖ + c₁))) := by
    rw [e2, ← Real.exp_add, ← Real.exp_nat_mul]; ring_nf
  rw [e] at hprod
  refine hprod.trans (Real.exp_le_exp.2 ?_)
  have hNw : N * ‖w‖ ≤ c₁ * (‖w‖ / ‖t‖) := by
    rw [mul_div_assoc', le_div_iff₀ htn]
    nlinarith [norm_nonneg w]
  nlinarith [mul_le_mul_of_nonneg_left hNw hL]

end dist

end MockTheta.N77
