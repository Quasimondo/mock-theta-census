module

public import MockTheta.N74DP102iii
public import MockTheta.Dilog
import Mathlib.Tactic

/-!
# v121 Lemma P102 (iii) for `G′(±1)`: `|G′(ε)| ≤ C·|t|^{−2}·e^{11π²/(60|t|)}` on the radius

Notation of `MockTheta.N74DG`: `p = −p₀`, `p₀ = e^{−ρ/2}`, `ρ = |t|`, `Q = p₀²`. The steps of v121:

* `n77_negq_le`: `(−p₀; Q)_n ≤ 2·e^{π²/(12ρ)}`, by comparing `Σ log(1 + e^{−(j+½)ρ})` with
  `∫ log(1 + e^{−u}) du = −Li₂(−e^{−u})` and `Li₂(−1) = −π²/12`;
* `n77_qq_ge`: `(Q; Q)_s ≥ exp(−(π²/6 − Li₂(e^{−b}))/ρ)` with `b = sρ`;
* `n77_h_le`: `h(b) = −b²/4 + π²/6 − Li₂(e^{−b}) ≤ π²/10`, with the maximum at
  `e^{−b/2} = 1/φ`, from `Li₂(1/φ²) = π²/15 − log²φ` (from `Li2R_inv_gold` and Euler's reflection);
* `n77_Gp_radius`: `|G′(ε)| ≤ 4·e^{11π²/(60ρ)}/(1 − p₀)²`.
-/

@[expose] public section

open Complex Finset Set
open scoped Real

noncomputable section

namespace MockTheta.N77

open MockTheta.V118C MockTheta.V189 MockTheta.N74
open Real (goldenRatio one_lt_goldenRatio goldenRatio_pos goldenRatio_sq)

/-- A mean value inequality: `(b − a)·f(b) ≤ F(b) − F(a)` if `F′ = f ≥ f(b)` on `(a, b)`. -/
lemma n77_step {F f : ℝ → ℝ} {a b : ℝ} (hab : a ≤ b) (hc : ContinuousOn F (Icc a b))
    (hd : ∀ s ∈ Ioo a b, HasDerivAt F (f s) s) (hm : ∀ s ∈ Ioo a b, f b ≤ f s) :
    (b - a) * f b ≤ F b - F a := by
  have hmono : MonotoneOn (fun s ↦ F s - s * f b) (Icc a b) := by
    refine monotoneOn_of_deriv_nonneg (convex_Icc a b) (hc.sub (by fun_prop)) ?_ ?_
    · rw [interior_Icc]
      intro s hs
      exact ((hd s hs).sub ((hasDerivAt_id s).mul_const (f b))).differentiableAt
        |>.differentiableWithinAt
    · rw [interior_Icc]
      intro s hs
      have hD : HasDerivAt (fun s ↦ F s - s * f b) (f s - f b) s := by
        convert (hd s hs).sub ((hasDerivAt_id' s).mul_const (f b)) using 1; ring
      rw [hD.deriv]
      have := hm s hs
      linarith
  have := hmono ⟨le_rfl, hab⟩ ⟨hab, le_rfl⟩ hab
  simp only at this
  linarith

lemma n77_hasDerivAt_Li2_neg {u : ℝ} (hu : 0 < u) :
    HasDerivAt (fun u ↦ Li2R (-Real.exp (-u))) (Real.log (1 + Real.exp (-u))) u := by
  have hx : |-Real.exp (-u)| < 1 := by
    rw [abs_neg, abs_of_pos (Real.exp_pos _)]; exact Real.exp_lt_one_iff.2 (by linarith)
  have h1 : HasDerivAt (fun u ↦ -Real.exp (-u)) (Real.exp (-u)) u := by
    convert ((hasDerivAt_neg' u).exp).neg using 1; ring
  have h := (hasDerivAt_Li2R hx).comp u h1
  have hm := mul_Li2d hx
  rw [sub_neg_eq_add] at hm
  convert h using 1
  · rfl
  · linear_combination hm

lemma n77_hasDerivAt_Li2_pos {u : ℝ} (hu : 0 < u) :
    HasDerivAt (fun u ↦ Li2R (Real.exp (-u))) (Real.log (1 - Real.exp (-u))) u := by
  have hx : |Real.exp (-u)| < 1 := by
    rw [abs_of_pos (Real.exp_pos _)]; exact Real.exp_lt_one_iff.2 (by linarith)
  have h1 : HasDerivAt (fun u ↦ Real.exp (-u)) (-Real.exp (-u)) u := by
    convert (hasDerivAt_neg' u).exp using 1; ring
  have h := (hasDerivAt_Li2R hx).comp u h1
  have hm := mul_Li2d hx
  convert h using 1
  · rfl
  · linear_combination hm

lemma n77_Li2_neg_one : Li2R (-1) = -(π ^ 2 / 12) := by
  have h := Li2R_dup (x := 1) (by norm_num)
  rw [one_pow, Li2R_one] at h
  linarith

/-- `Li₂` is monotone on `[−1, 0]`. -/
lemma n77_Li2_mono : MonotoneOn Li2R (Icc (-1) 0) := by
  refine monotoneOn_of_deriv_nonneg (convex_Icc _ _)
    (continuousOn_Li2R.mono (Icc_subset_Icc le_rfl (by norm_num))) ?_ ?_
  · rw [interior_Icc]
    intro s hs
    exact (hasDerivAt_Li2R (by rw [abs_lt]; constructor <;> linarith [hs.1, hs.2]))
      |>.differentiableAt.differentiableWithinAt
  · rw [interior_Icc]
    intro s hs
    have hx : |s| < 1 := by rw [abs_lt]; constructor <;> linarith [hs.1, hs.2]
    rw [(hasDerivAt_Li2R hx).deriv]
    have hm := mul_Li2d hx
    have hl : 0 < Real.log (1 - s) := Real.log_pos (by linarith [hs.2])
    by_contra hneg
    push Not at hneg
    nlinarith [hs.2]

/-- `(−p₀; Q)_n ≤ 2·e^{π²/(12ρ)}`. -/
theorem n77_negq_le {ρ : ℝ} (hρ : 0 < ρ) (n : ℕ) :
    ∏ i ∈ range n, (1 + Real.exp (-(ρ / 2)) ^ (2 * i + 1)) ≤
      2 * Real.exp (π ^ 2 / (12 * ρ)) := by
  set F : ℝ → ℝ := fun u ↦ Li2R (-Real.exp (-u))
  set f : ℝ → ℝ := fun u ↦ Real.log (1 + Real.exp (-u))
  have he : ∀ i : ℕ, Real.exp (-(ρ / 2)) ^ (2 * i + 1) = Real.exp (-(ρ * (i + 1 / 2))) := by
    intro i; rw [← Real.exp_nat_mul]; congr 1; push_cast; ring
  have hfa : ∀ {s b : ℝ}, s ≤ b → f b ≤ f s := fun {s b} h ↦
    Real.log_le_log (by positivity) (by
      have := Real.exp_le_exp.2 (show -b ≤ -s by linarith); linarith)
  have step : ∀ j : ℕ, 1 ≤ j →
      ρ * f (ρ * (j + 1 / 2)) ≤ F (ρ * (j + 1 / 2)) - F (ρ * ((j : ℝ) - 1 / 2)) := by
    intro j hj
    have hj' : (1 : ℝ) ≤ j := by exact_mod_cast hj
    have ha : 0 < ρ * ((j : ℝ) - 1 / 2) := by nlinarith
    have h := n77_step (F := F) (f := f) (a := ρ * ((j : ℝ) - 1 / 2)) (b := ρ * (j + 1 / 2))
      (by nlinarith)
      (fun s hs ↦ (n77_hasDerivAt_Li2_neg (by linarith [hs.1])).continuousAt.continuousWithinAt)
      (fun s hs ↦ n77_hasDerivAt_Li2_neg (by linarith [hs.1])) (fun s hs ↦ hfa hs.2.le)
    have e : ρ * (j + 1 / 2) - ρ * ((j : ℝ) - 1 / 2) = ρ := by ring
    rwa [e] at h
  have hsum : ∀ m : ℕ, ρ * ∑ i ∈ range (m + 1), f (ρ * (i + 1 / 2)) ≤
      ρ * Real.log 2 + F (ρ * (m + 1 / 2)) - F (ρ * (1 / 2)) := by
    intro m
    induction m with
    | zero =>
      simp only [zero_add, range_one, sum_singleton, Nat.cast_zero]
      have : f (ρ * (0 + 1 / 2)) ≤ Real.log 2 := by
        refine Real.log_le_log (by positivity) ?_
        have := Real.exp_le_one_iff.2 (show -(ρ * (0 + 1 / 2)) ≤ 0 by nlinarith); linarith
      nlinarith
    | succ m ih =>
      rw [sum_range_succ, mul_add]
      have := step (m + 1) (by omega)
      push_cast at this ⊢
      have e : ((m : ℝ) + 1 - 1 / 2) = m + 1 / 2 := by ring
      rw [e] at this
      linarith
  have hF0 : ∀ u : ℝ, 0 < u → F u ≤ 0 := fun u hu ↦ by
    have h := n77_Li2_mono ⟨by linarith [Real.exp_le_one_iff.2 (show -u ≤ 0 by linarith)],
      by linarith [Real.exp_pos (-u)]⟩ ⟨by norm_num, le_rfl⟩
      (by linarith [Real.exp_pos (-u)] : -Real.exp (-u) ≤ 0)
    rw [Li2R_zero] at h; exact h
  have hF1 : -(π ^ 2 / 12) ≤ F (ρ * (1 / 2)) := by
    rw [← n77_Li2_neg_one]
    have h1 : Real.exp (-(ρ * (1 / 2))) ≤ 1 := Real.exp_le_one_iff.2 (by nlinarith)
    have h2 := Real.exp_pos (-(ρ * (1 / 2)))
    exact n77_Li2_mono ⟨le_rfl, by norm_num⟩ ⟨by linarith, by linarith⟩ (by linarith)
  rcases n with _ | m
  · simp only [range_zero]
    have := Real.one_le_exp (show 0 ≤ π ^ 2 / (12 * ρ) by positivity); linarith
  · have hp : ∀ i ∈ range (m + 1), 0 < 1 + Real.exp (-(ρ / 2)) ^ (2 * i + 1) :=
      fun i _ ↦ by positivity
    rw [← Real.exp_log (prod_pos hp), Real.log_prod (fun i hi ↦ (hp i hi).ne')]
    have hS := hsum m
    have hF := hF0 (ρ * (m + 1 / 2)) (by positivity)
    have e : ∑ i ∈ range (m + 1), Real.log (1 + Real.exp (-(ρ / 2)) ^ (2 * i + 1)) =
        ∑ i ∈ range (m + 1), f (ρ * (i + 1 / 2)) := by
      refine sum_congr rfl fun i _ ↦ ?_; simp only [f, he]
    rw [e]
    have hle : ∑ i ∈ range (m + 1), f (ρ * (i + 1 / 2)) ≤ Real.log 2 + π ^ 2 / (12 * ρ) := by
      have h2 : ρ * ∑ i ∈ range (m + 1), f (ρ * (i + 1 / 2)) ≤
          ρ * (Real.log 2 + π ^ 2 / (12 * ρ)) := by
        have : ρ * (Real.log 2 + π ^ 2 / (12 * ρ)) = ρ * Real.log 2 + π ^ 2 / 12 := by
          field_simp
        linarith
      exact le_of_mul_le_mul_left h2 hρ
    calc Real.exp (∑ i ∈ range (m + 1), f (ρ * (i + 1 / 2)))
        ≤ Real.exp (Real.log 2 + π ^ 2 / (12 * ρ)) := Real.exp_le_exp.2 hle
      _ = 2 * Real.exp (π ^ 2 / (12 * ρ)) := by
          rw [Real.exp_add, Real.exp_log (by norm_num)]

/-- `(Q; Q)_s ≥ exp(−(π²/6 − Li₂(e^{−sρ}))/ρ)`. -/
theorem n77_qq_ge {ρ : ℝ} (hρ : 0 < ρ) (s : ℕ) :
    Real.exp (-((π ^ 2 / 6 - Li2R (Real.exp (-(s * ρ)))) / ρ)) ≤
      ∏ i ∈ range s, (1 - Real.exp (-ρ) ^ (i + 1)) := by
  set G : ℝ → ℝ := fun u ↦ Li2R (Real.exp (-u))
  set g : ℝ → ℝ := fun u ↦ -Real.log (1 - Real.exp (-u))
  have he : ∀ i : ℕ, Real.exp (-ρ) ^ (i + 1) = Real.exp (-(ρ * (i + 1))) := by
    intro i; rw [← Real.exp_nat_mul]; congr 1; push_cast; ring
  have hGc : ContinuousOn G (Ici 0) := by
    refine continuousOn_Li2R.comp (by fun_prop) fun u hu ↦ ?_
    have := Real.exp_le_one_iff.2 (show -u ≤ 0 by linarith [mem_Ici.1 hu])
    exact ⟨by linarith [Real.exp_pos (-u)], this⟩
  have step : ∀ k : ℕ, ρ * g (ρ * (k + 1)) ≤ G (ρ * k) - G (ρ * (k + 1)) := by
    intro k
    have hk : (0 : ℝ) ≤ k := Nat.cast_nonneg k
    have h := n77_step (F := fun u ↦ -G u) (f := g) (a := ρ * k) (b := ρ * (k + 1))
      (by nlinarith) (hGc.neg.mono fun u hu ↦ mem_Ici.2 (by nlinarith [hu.1]))
      (fun s hs ↦ (n77_hasDerivAt_Li2_pos (by nlinarith [hs.1])).neg)
      (fun s hs ↦ by
        have hs0 : 0 < s := by nlinarith [hs.1]
        simp only [g, neg_le_neg_iff]
        refine Real.log_le_log ?_ ?_
        · have := Real.exp_lt_one_iff.2 (show -s < 0 by linarith); linarith
        · have := Real.exp_le_exp.2 (show -(ρ * (k + 1)) ≤ -s by linarith [hs.2]); linarith)
    have e : ρ * (k + 1) - ρ * k = ρ := by ring
    rw [e] at h; linarith
  have hsum : ∀ m : ℕ, ρ * ∑ i ∈ range m, g (ρ * (i + 1)) ≤ G 0 - G (ρ * m) := by
    intro m
    induction m with
    | zero => simp
    | succ m ih =>
      rw [sum_range_succ, mul_add]
      have := step m
      push_cast
      linarith
  have hG0 : G 0 = π ^ 2 / 6 := by simp [G, Li2R_one]
  have hp : ∀ i ∈ range s, 0 < 1 - Real.exp (-ρ) ^ (i + 1) := fun i _ ↦ by
    have hi0 : (0 : ℝ) ≤ i := Nat.cast_nonneg i
    rw [he]; have := Real.exp_lt_one_iff.2 (show -(ρ * (i + 1)) < 0 by nlinarith); linarith
  rw [← Real.exp_log (prod_pos hp), Real.log_prod (fun i hi ↦ (hp i hi).ne')]
  refine Real.exp_le_exp.2 ?_
  have e : ∑ i ∈ range s, Real.log (1 - Real.exp (-ρ) ^ (i + 1)) =
      -∑ i ∈ range s, g (ρ * (i + 1)) := by
    rw [← sum_neg_distrib]; refine sum_congr rfl fun i _ ↦ ?_; simp only [g, he, neg_neg]
  rw [e, neg_le_neg_iff, le_div_iff₀ hρ, mul_comm]
  have := hsum s
  rw [hG0] at this
  have e2 : ρ * (s : ℝ) = s * ρ := mul_comm _ _
  simp only [G, e2] at this
  linarith

/-- `Li₂(1/φ²) = π²/15 − log²φ`. -/
lemma n77_Li2_gold_sq : Li2R (goldenRatio⁻¹ ^ 2) = π ^ 2 / 15 - (Real.log goldenRatio) ^ 2 := by
  have hφ : 1 < goldenRatio := one_lt_goldenRatio
  have hφ0 : 0 < goldenRatio := goldenRatio_pos
  have hsq : goldenRatio ^ 2 = goldenRatio + 1 := goldenRatio_sq
  have hi : goldenRatio⁻¹ = goldenRatio - 1 :=
    inv_eq_of_mul_eq_one_right (by nlinarith)
  have hi0 : 0 < goldenRatio⁻¹ := inv_pos.2 hφ0
  have hi1 : goldenRatio⁻¹ < 1 := inv_lt_one_of_one_lt₀ hφ
  have e1 := Li2R_reflection hi0 hi1
  have h1 : 1 - goldenRatio⁻¹ = goldenRatio⁻¹ ^ 2 := by rw [hi]; nlinarith
  rw [h1, Real.log_pow, Real.log_inv] at e1
  have e2 := Li2R_inv_gold
  push_cast at e1
  linarith

/-- `h(b) = −b²/4 + π²/6 − Li₂(e^{−b}) ≤ π²/10` for `b > 0`. -/
theorem n77_h_le {b : ℝ} (hb : 0 < b) :
    -(b ^ 2 / 4) + π ^ 2 / 6 - Li2R (Real.exp (-b)) ≤ π ^ 2 / 10 := by
  set L := Real.log goldenRatio
  have hφ : 1 < goldenRatio := one_lt_goldenRatio
  have hφ0 : 0 < goldenRatio := goldenRatio_pos
  have hsq : goldenRatio ^ 2 = goldenRatio + 1 := goldenRatio_sq
  have hL : 0 < L := Real.log_pos hφ
  set b₀ := 2 * L
  have hb₀ : 0 < b₀ := by positivity
  have hi : goldenRatio⁻¹ = goldenRatio - 1 :=
    inv_eq_of_mul_eq_one_right (by nlinarith)
  have hi0 : 0 < goldenRatio⁻¹ := inv_pos.2 hφ0
  have hg1 : goldenRatio⁻¹ ^ 2 + goldenRatio⁻¹ = 1 := by rw [hi]; nlinarith
  have hexpL : Real.exp (-L) = goldenRatio⁻¹ := by
    rw [Real.exp_neg, Real.exp_log hφ0]
  have hy : ∀ s : ℝ, Real.exp (-s) = Real.exp (-(s / 2)) ^ 2 := fun s ↦ by
    rw [← Real.exp_nat_mul]; congr 1; push_cast; ring
  have he₀ : Real.exp (-b₀) = goldenRatio⁻¹ ^ 2 := by
    rw [hy, show b₀ / 2 = L by simp only [b₀]; ring, hexpL]
  set H : ℝ → ℝ := fun s ↦ -(s ^ 2 / 4) - Li2R (Real.exp (-s))
  have hH : ∀ s : ℝ, 0 < s → HasDerivAt H (-(s / 2) - Real.log (1 - Real.exp (-s))) s :=
    fun s hs ↦ by
    have h := ((hasDerivAt_pow 2 s).div_const 4).neg.sub (n77_hasDerivAt_Li2_pos hs)
    convert h using 1; push_cast; ring
  -- the sign of `H′`
  have hsign : ∀ s : ℝ, 0 < s → (s ≤ b₀ → 0 ≤ -(s / 2) - Real.log (1 - Real.exp (-s))) ∧
      (b₀ ≤ s → -(s / 2) - Real.log (1 - Real.exp (-s)) ≤ 0) := by
    intro s hs
    set y := Real.exp (-(s / 2))
    have hy0 : 0 < y := Real.exp_pos _
    have hes : Real.exp (-s) = y ^ 2 := hy s
    have h1 : 0 < 1 - y ^ 2 := by
      rw [← hes]; have := Real.exp_lt_one_iff.2 (show -s < 0 by linarith); linarith
    have hly : Real.log y = -(s / 2) := Real.log_exp _
    rw [hes]
    constructor
    · intro hsb
      have hyφ : goldenRatio⁻¹ ≤ y := by
        rw [← hexpL]; exact Real.exp_le_exp.2 (by simp only [b₀] at hsb; linarith)
      have : 1 - y ^ 2 ≤ y := by nlinarith
      have := Real.log_le_log h1 this
      linarith
    · intro hsb
      have hyφ : y ≤ goldenRatio⁻¹ := by
        rw [← hexpL]; exact Real.exp_le_exp.2 (by simp only [b₀] at hsb; linarith)
      have : y ≤ 1 - y ^ 2 := by nlinarith
      have := Real.log_le_log hy0 this
      linarith
  have hHb : H b ≤ H b₀ := by
    rcases le_total b b₀ with hbb | hbb
    · have hm : MonotoneOn H (Icc b b₀) := by
        refine monotoneOn_of_deriv_nonneg (convex_Icc _ _)
          (fun s hs ↦ (hH s (by linarith [hs.1])).continuousAt.continuousWithinAt) ?_ ?_
        · rw [interior_Icc]; intro s hs
          exact (hH s (by linarith [hs.1])).differentiableAt.differentiableWithinAt
        · rw [interior_Icc]; intro s hs
          rw [(hH s (by linarith [hs.1])).deriv]
          exact (hsign s (by linarith [hs.1])).1 hs.2.le
      exact hm ⟨le_rfl, hbb⟩ ⟨hbb, le_rfl⟩ hbb
    · have hm : AntitoneOn H (Icc b₀ b) := by
        refine antitoneOn_of_deriv_nonpos (convex_Icc _ _)
          (fun s hs ↦ (hH s (by linarith [hs.1])).continuousAt.continuousWithinAt) ?_ ?_
        · rw [interior_Icc]; intro s hs
          exact (hH s (by linarith [hs.1])).differentiableAt.differentiableWithinAt
        · rw [interior_Icc]; intro s hs
          rw [(hH s (by linarith [hs.1])).deriv]
          exact (hsign s (by linarith [hs.1])).2 hs.1.le
      exact hm ⟨le_rfl, hbb⟩ ⟨hbb, le_rfl⟩ hbb
  have hHb₀ : H b₀ = -(π ^ 2 / 15) := by
    simp only [H, he₀, n77_Li2_gold_sq, b₀]; ring
  have : H b = -(b ^ 2 / 4) - Li2R (Real.exp (-b)) := rfl
  linarith

/-- `e^{−ρs²/4} ≤ e^{π²/(10ρ)}·(Q; Q)_s`. -/
theorem n77_gauss {ρ : ℝ} (hρ : 0 < ρ) (s : ℕ) :
    Real.exp (-(ρ * s ^ 2 / 4)) ≤ Real.exp (π ^ 2 / (10 * ρ)) *
      ∏ i ∈ range s, (1 - Real.exp (-ρ) ^ (i + 1)) := by
  rcases Nat.eq_zero_or_pos s with rfl | hs
  · have : 0 ≤ π ^ 2 / (10 * ρ) := by positivity
    have h1 := Real.one_le_exp this
    simpa using h1
  have hs' : (1 : ℝ) ≤ s := by exact_mod_cast hs
  have hqq := n77_qq_ge hρ s
  have hh := n77_h_le (b := s * ρ) (by positivity)
  set Li := Li2R (Real.exp (-(s * ρ)))
  refine le_trans ?_ (mul_le_mul_of_nonneg_left hqq (Real.exp_pos _).le)
  rw [← Real.exp_add]
  refine Real.exp_le_exp.2 ?_
  have key : -(ρ * s ^ 2 / 4) ≤ (π ^ 2 / 10 - (π ^ 2 / 6 - Li)) / ρ := by
    rw [le_div_iff₀ hρ]; nlinarith [hh]
  have e : (π ^ 2 / 10 - (π ^ 2 / 6 - Li)) / ρ = π ^ 2 / (10 * ρ) + -((π ^ 2 / 6 - Li) / ρ) := by
    field_simp; ring
  linarith

/-- `|G′(ε)| ≤ 4·e^{11π²/(60ρ)}/(1 − p₀)²` at `p = −p₀`, `p₀ = e^{−ρ/2}`, `|ε| ≤ 1`. -/
theorem n77_Gp_radius {ε : ℂ} (hε : ‖ε‖ ≤ 1) {ρ : ℝ} (hρ : 0 < ρ) :
    ‖n74_d_Gp ε (-(Real.exp (-(ρ / 2)) : ℂ))‖ ≤
      4 * Real.exp (11 * π ^ 2 / (60 * ρ)) / (1 - Real.exp (-(ρ / 2))) ^ 2 := by
  set p₀ := Real.exp (-(ρ / 2))
  have hp0 : 0 < p₀ := Real.exp_pos _
  have hp1 : p₀ < 1 := Real.exp_lt_one_iff.2 (by linarith)
  have hpn : ‖(-(p₀ : ℂ))‖ = p₀ := by rw [norm_neg, Complex.norm_real, Real.norm_of_nonneg hp0.le]
  have hpl : ‖(-(p₀ : ℂ))‖ < 1 := by rw [hpn]; exact hp1
  have hQ : p₀ ^ 2 = Real.exp (-ρ) := by
    simp only [p₀]; rw [← Real.exp_nat_mul]; congr 1; push_cast; ring
  set E := Real.exp (π ^ 2 / (10 * ρ))
  set E2 := 2 * Real.exp (π ^ 2 / (12 * ρ))
  -- `|a_n| ≤ e^{1/ρ}/(1 − p₀)`
  have ha : ∀ n : ℕ, ‖cω (-(p₀ : ℂ)) ((-(p₀ : ℂ)) ^ ((n : ℤ) + 1))‖ ≤ E / (1 - p₀) := by
    intro n
    have hb : ∀ s : ℕ, ‖cωt (-(p₀ : ℂ)) ((-(p₀ : ℂ)) ^ ((n : ℤ) + 1)) s‖ ≤ E * p₀ ^ s := by
      intro s
      rw [n74_d_cωt_norm, n74_d_qq_real, Complex.norm_real, hpn, norm_zpow, hpn]
      have hq := n77_gauss hρ s
      rw [← hQ] at hq
      have hq0 : 0 < ∏ j ∈ range s, (1 - (p₀ ^ 2) ^ (j + 1)) := by
        apply Finset.prod_pos; intro j _
        have : (p₀ ^ 2) ^ (j + 1) < 1 := pow_lt_one₀ (by positivity)
          (pow_lt_one₀ hp0.le hp1 (by norm_num)) (by omega)
        linarith
      rw [Real.norm_of_nonneg hq0.le, div_le_iff₀ hq0]
      have hz : (p₀ ^ ((n : ℤ) + 1)) ^ s ≤ p₀ ^ s := by
        rw [show ((n : ℤ) + 1) = ((n + 1 : ℕ) : ℤ) by push_cast; ring, zpow_natCast, ← pow_mul]
        exact pow_le_pow_of_le_one hp0.le hp1.le (by nlinarith)
      have hc : p₀ ^ (s + 1).choose 2 ≤ Real.exp (-(ρ * s ^ 2 / 4)) := by
        have h2 := n74_d_choose_two s
        simp only [p₀]
        rw [← Real.exp_nat_mul]
        refine Real.exp_le_exp.2 ?_
        have : ((s + 1).choose 2 : ℝ) = s * (s + 1) / 2 := by
          have := congrArg (fun m : ℕ ↦ (m : ℝ)) h2; push_cast at this; linarith
        rw [this]
        have : (0 : ℝ) ≤ s := Nat.cast_nonneg s
        nlinarith
      calc p₀ ^ (s + 1).choose 2 * (p₀ ^ ((n : ℤ) + 1)) ^ s
          ≤ p₀ ^ (s + 1).choose 2 * p₀ ^ s := by gcongr
        _ ≤ Real.exp (-(ρ * s ^ 2 / 4)) * p₀ ^ s := by gcongr
        _ ≤ E * (∏ j ∈ range s, (1 - (p₀ ^ 2) ^ (j + 1))) * p₀ ^ s := by gcongr
        _ = E * p₀ ^ s * ∏ j ∈ range s, (1 - (p₀ ^ 2) ^ (j + 1)) := by ring
    have hg := (hasSum_geometric_of_lt_one hp0.le hp1).mul_left E
    rw [← (hasSum_cω hpl _).tsum_eq]
    refine (tsum_of_norm_bounded hg hb).trans (le_of_eq ?_)
    ring
  -- the sum over `n`
  have hbn : ∀ n : ℕ, ‖(-ε * -(p₀ : ℂ)) ^ n * qPochhammer (-(p₀ : ℂ)) ((-(p₀ : ℂ)) ^ 2) n *
      n74_d_a (-(p₀ : ℂ)) n‖ ≤ E2 * (E / (1 - p₀)) * p₀ ^ n := by
    intro n
    rw [norm_mul, norm_mul, n74_d_qp1_real, Complex.norm_real, n74_d_a]
    have hq := n77_negq_le hρ n
    have h1 : ‖(-ε * -(p₀ : ℂ)) ^ n‖ ≤ p₀ ^ n := by
      rw [norm_pow, norm_mul, norm_neg, hpn]
      gcongr
      calc ‖ε‖ * p₀ ≤ 1 * p₀ := by gcongr
        _ = p₀ := one_mul _
    have h0 : 0 ≤ ∏ i ∈ range n, (1 + p₀ ^ (2 * i + 1)) :=
      Finset.prod_nonneg fun i _ ↦ by positivity
    rw [Real.norm_of_nonneg h0]
    calc ‖(-ε * -(p₀ : ℂ)) ^ n‖ * (∏ i ∈ range n, (1 + p₀ ^ (2 * i + 1))) *
          ‖cω (-(p₀ : ℂ)) ((-(p₀ : ℂ)) ^ ((n : ℤ) + 1))‖ ≤ p₀ ^ n * E2 * (E / (1 - p₀)) := by
          exact mul_le_mul (mul_le_mul h1 hq h0 (pow_nonneg hp0.le _)) (ha n)
            (norm_nonneg _) (by positivity)
      _ = E2 * (E / (1 - p₀)) * p₀ ^ n := by ring
  have hg := (hasSum_geometric_of_lt_one hp0.le hp1).mul_left (E2 * (E / (1 - p₀)))
  have hsum := tsum_of_norm_bounded hg hbn
  rw [n74_d_Gp, norm_mul, norm_mul, norm_neg]
  have h1p : ‖1 - -(p₀ : ℂ)‖ ≤ 2 := by
    rw [sub_neg_eq_add]
    calc ‖1 + (p₀ : ℂ)‖ ≤ 1 + p₀ := by
          have := norm_add_le (1 : ℂ) (p₀ : ℂ)
          rwa [norm_one, Complex.norm_real, Real.norm_of_nonneg hp0.le] at this
      _ ≤ 2 := by linarith
  have hEE : E2 * E = 2 * Real.exp (11 * π ^ 2 / (60 * ρ)) := by
    simp only [E, E2]; rw [mul_assoc, ← Real.exp_add]; congr 2; field_simp; ring
  calc ‖ε‖ * ‖1 - -(p₀ : ℂ)‖ * ‖∑' n : ℕ, (-ε * -(p₀ : ℂ)) ^ n *
        qPochhammer (-(p₀ : ℂ)) ((-(p₀ : ℂ)) ^ 2) n * n74_d_a (-(p₀ : ℂ)) n‖
      ≤ 1 * 2 * (E2 * (E / (1 - p₀)) * (1 - p₀)⁻¹) := by
        gcongr
    _ = 4 * Real.exp (11 * π ^ 2 / (60 * ρ)) / (1 - p₀) ^ 2 := by
        have : 1 - p₀ ≠ 0 := by linarith
        field_simp
        linear_combination 2 * hEE

/-- **v121 Lemma P102 (iii).** For `arg x = π/2` (`p = −p₀`, `0 < p₀ < 1`) and `ε = ±1`:
`|G(ε)| ≤ C·|t|^{−1}·e^{π²/(6|t|)}` and `|G′(ε)| ≤ C·|t|^{−2}·e^{11π²/(60|t|)}`.

Scope: `ρ = |t| ∈ (0, 1]`, `p₀ = e^{−ρ/2}`, and `|ε| ≤ 1` in place of `ε = ±1`; the bound for
`G` is `n74_d_lemmaP102_iii_G`. Supersedes the partial tag `(iii, the bound for G)`.
[formalises: v121 Lemma P102 (iii)] -/
theorem n77_P102_iii : ∃ C : ℝ, ∀ ε : ℂ, ‖ε‖ ≤ 1 → ∀ ρ : ℝ, 0 < ρ → ρ ≤ 1 →
    ‖n74_d_G ε (-(Real.exp (-(ρ / 2)) : ℂ))‖ ≤ C * ρ⁻¹ * Real.exp (π ^ 2 / (6 * ρ)) ∧
    ‖n74_d_Gp ε (-(Real.exp (-(ρ / 2)) : ℂ))‖ ≤
      C * (ρ ^ 2)⁻¹ * Real.exp (11 * π ^ 2 / (60 * ρ)) := by
  obtain ⟨C₁, hC₁⟩ := n74_d_lemmaP102_iii_G
  refine ⟨max C₁ 64, fun ε hε ρ hρ hρ1 ↦ ⟨?_, ?_⟩⟩
  · refine (hC₁ ε hε ρ hρ hρ1).trans ?_
    have : 0 ≤ ρ⁻¹ * Real.exp (π ^ 2 / (6 * ρ)) := by positivity
    have h := mul_le_mul_of_nonneg_right (le_max_left C₁ 64) this
    simpa only [mul_assoc] using h
  · refine (n77_Gp_radius hε hρ).trans ?_
    set E := Real.exp (11 * π ^ 2 / (60 * ρ))
    have hE : 0 < E := Real.exp_pos _
    have h1 := n74_d_one_sub_exp_ge (u := ρ / 2) (by positivity)
    have h2 : 3 / 4 ≤ Real.exp (-(ρ / 2 / 2)) := by
      have := Real.add_one_le_exp (-(ρ / 2 / 2)); linarith
    have h3 : ρ / 4 ≤ 1 - Real.exp (-(ρ / 2)) := by nlinarith
    have h4 : ρ ^ 2 / 16 ≤ (1 - Real.exp (-(ρ / 2))) ^ 2 := by
      have := pow_le_pow_left₀ (by positivity) h3 2
      linarith [show (ρ / 4) ^ 2 = ρ ^ 2 / 16 by ring]
    have hpos : 0 < (1 - Real.exp (-(ρ / 2))) ^ 2 := by nlinarith [sq_nonneg ρ]
    rw [div_le_iff₀ hpos]
    have h5 : 4 ≤ 64 * (ρ ^ 2)⁻¹ * (1 - Real.exp (-(ρ / 2))) ^ 2 := by
      have hρ2 : 0 < ρ ^ 2 := by positivity
      rw [mul_assoc, ← div_eq_inv_mul]
      have : ρ ^ 2 / 16 / ρ ^ 2 ≤ (1 - Real.exp (-(ρ / 2))) ^ 2 / ρ ^ 2 :=
        div_le_div_of_nonneg_right h4 hρ2.le
      have e : ρ ^ 2 / 16 / ρ ^ 2 = 1 / 16 := by field_simp
      linarith
    calc 4 * E ≤ 64 * (ρ ^ 2)⁻¹ * (1 - Real.exp (-(ρ / 2))) ^ 2 * E := by nlinarith
      _ ≤ max C₁ 64 * (ρ ^ 2)⁻¹ * (1 - Real.exp (-(ρ / 2))) ^ 2 * E := by
          gcongr; exact le_max_right _ _
      _ = max C₁ 64 * (ρ ^ 2)⁻¹ * E * (1 - Real.exp (-(ρ / 2))) ^ 2 := by ring

end MockTheta.N77
