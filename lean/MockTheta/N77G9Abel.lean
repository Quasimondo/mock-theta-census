module

public import Mathlib.Analysis.SpecialFunctions.Exp
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Algebra.BigOperators.Module
import Mathlib.Tactic

/-!
# Summation by parts with periodic coefficients

Partial sums of a periodic sequence with mean zero are bounded (`n77_g9_per_bdd`); hence
`Σ_{i≤r} c(i) f(i) = c̄ f(0) + (C(r) − c̄) f(r) + O(f(r) − f(r−1))` for convex increasing `f`
(`n77_g9_inner_abel`), and `|Σ_r π(r) h(r)| ≤ K(|h(0)| + 2Σ|h(r+1) − h(r)|)` for periodic `π`
with mean zero (`n77_g9_outer_abel`). Also the Gaussian sum `Σ_r (r+1) t e^{−tr²/4} ≤ 9`
(`n77_g9_gauss`) and the slowly varying factors `e^{−tg(r)}V(r)` (`n77_g9_hdiff`).
-/

@[expose] public section

open Finset

noncomputable section

namespace MockTheta.N77

/-- Sums over a period of a periodic sequence do not depend on the start. -/
lemma n77_g9_per_shift {M : Type*} [AddCommGroup M] {P : ℕ} {a : ℕ → M}
    (ha : ∀ i, a (i + P) = a i) (n : ℕ) : ∑ j ∈ range P, a (n + j) = ∑ j ∈ range P, a j := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [← ih]
    rcases Nat.eq_zero_or_pos P with rfl | hP
    · simp
    have e1 := sum_range_succ (fun j ↦ a (n + j)) P
    have e2 := sum_range_succ' (fun j ↦ a (n + j)) P
    have e3 : a (n + P) = a n := ha n
    simp only [add_zero] at e2
    have : ∑ j ∈ range P, a (n + 1 + j) = ∑ j ∈ range P, a (n + (j + 1)) :=
      sum_congr rfl fun j _ ↦ by rw [add_assoc, add_comm 1 j]
    rw [this]
    rw [e3] at e1
    exact add_right_cancel (e2.symm.trans e1)

/-- Partial sums of a periodic sequence with zero sum over a period are bounded. -/
lemma n77_g9_per_bdd {P : ℕ} (hP : 0 < P) {a : ℕ → ℂ} (ha : ∀ i, a (i + P) = a i)
    (h0 : ∑ j ∈ range P, a j = 0) (n : ℕ) :
    ‖∑ j ∈ range n, a j‖ ≤ ∑ j ∈ range P, ‖a j‖ := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    by_cases hn : n < P
    · exact (norm_sum_le _ _).trans (sum_le_sum_of_subset_of_nonneg
        (range_subset_range.mpr hn.le) fun _ _ _ ↦ norm_nonneg _)
    · push_neg at hn
      obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hn
      rw [sum_range_add, h0, zero_add]
      have : ∑ x ∈ range d, a (P + x) = ∑ x ∈ range d, a x :=
        sum_congr rfl fun x _ ↦ by rw [add_comm]; exact ha x
      rw [this]
      exact ih d (by omega)

/-- Bounded partial sums against a nonnegative increasing sequence. -/
lemma n77_g9_abel_bdd {b : ℕ → ℂ} {K : ℝ} (hb : ∀ n, ‖∑ i ∈ range n, b i‖ ≤ K) {g : ℕ → ℝ}
    (hg0 : ∀ i, 0 ≤ g i) (hg : Monotone g) (r : ℕ) :
    ‖∑ i ∈ range r, b i * g i‖ ≤ 2 * K * g (r - 1) := by
  have hK : 0 ≤ K := (norm_nonneg _).trans (hb 0)
  have e := sum_range_by_parts' (f := b) (g := fun i ↦ ((g i : ℝ) : ℂ)) (n := r)
  simp only [smul_eq_mul] at e
  rw [e]
  refine (norm_sub_le _ _).trans ?_
  have h1 : ‖(∑ i ∈ range r, b i) * ((g (r - 1) : ℝ) : ℂ)‖ ≤ K * g (r - 1) := by
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (hg0 _)]
    exact mul_le_mul_of_nonneg_right (hb r) (hg0 _)
  have h2 : ‖∑ i ∈ range (r - 1), (∑ j ∈ range (i + 1), b j) *
      (((g (i + 1) : ℝ) : ℂ) - ((g i : ℝ) : ℂ))‖ ≤ K * (g (r - 1) - g 0) := by
    refine (norm_sum_le _ _).trans ?_
    calc ∑ i ∈ range (r - 1), ‖(∑ j ∈ range (i + 1), b j) *
          (((g (i + 1) : ℝ) : ℂ) - ((g i : ℝ) : ℂ))‖
        ≤ ∑ i ∈ range (r - 1), K * (g (i + 1) - g i) := by
          refine sum_le_sum fun i _ ↦ ?_
          rw [norm_mul, ← Complex.ofReal_sub, Complex.norm_real,
            Real.norm_of_nonneg (sub_nonneg.mpr (hg (Nat.le_succ i)))]
          exact mul_le_mul_of_nonneg_right (hb _) (sub_nonneg.mpr (hg (Nat.le_succ i)))
      _ = K * (g (r - 1) - g 0) := by
          rw [← mul_sum, sum_range_sub (fun i ↦ g i)]
  have := mul_nonneg hK (hg0 0)
  nlinarith

/-- **Inner summation by parts.** For `c` periodic with zero sum over a period and `f` convex
increasing, `Σ_{i≤r} c(i) f(i) = c̄ f(0) + (C(r) − c̄) f(r) + E`, `|E| ≤ 2K(f(r) − f(r−1))`. -/
lemma n77_g9_inner_abel {P : ℕ} (hP : 0 < P) {c : ℕ → ℂ} (hc : ∀ i, c (i + P) = c i)
    (hc0 : ∑ j ∈ range P, c j = 0) {f : ℕ → ℝ} (hf : Monotone f)
    (hfc : ∀ i, f (i + 1) - f i ≤ f (i + 2) - f (i + 1)) (r : ℕ) :
    ‖∑ i ∈ range (r + 1), c i * f i
        - (∑ j ∈ range P, ∑ i ∈ range (j + 1), c i) / P * f 0
        - (∑ i ∈ range (r + 1), c i - (∑ j ∈ range P, ∑ i ∈ range (j + 1), c i) / P) * f r‖
      ≤ 2 * (∑ j ∈ range P, ‖∑ i ∈ range (j + 1), c i -
          (∑ j ∈ range P, ∑ i ∈ range (j + 1), c i) / P‖) * (f r - f (r - 1)) := by
  set C : ℕ → ℂ := fun j ↦ ∑ i ∈ range (j + 1), c i with hC
  set cb : ℂ := (∑ j ∈ range P, C j) / P with hcb
  have hCper : ∀ j, C (j + P) = C j := fun j ↦ by
    simp only [hC]
    rw [show j + P + 1 = (j + 1) + P by ring, sum_range_add, n77_g9_per_shift hc, hc0, add_zero]
  set b : ℕ → ℂ := fun j ↦ C j - cb with hb
  have hbper : ∀ j, b (j + P) = b j := fun j ↦ by simp only [hb, hCper]
  have hb0 : ∑ j ∈ range P, b j = 0 := by
    simp only [hb, sum_sub_distrib, sum_const, card_range, nsmul_eq_mul, hcb]
    have : (P : ℂ) ≠ 0 := by exact_mod_cast hP.ne'
    field_simp; ring
  set g : ℕ → ℝ := fun i ↦ f (i + 1) - f i with hg
  have hg0 : ∀ i, 0 ≤ g i := fun i ↦ sub_nonneg.mpr (hf (Nat.le_succ i))
  have hgm : Monotone g := monotone_nat_of_le_succ fun i ↦ by
    simp only [hg]; have := hfc i; ring_nf at this ⊢; linarith
  -- Abel
  have e := sum_range_by_parts' (f := c) (g := fun i ↦ ((f i : ℝ) : ℂ)) (n := r + 1)
  simp only [smul_eq_mul, Nat.add_sub_cancel] at e
  have e2 : ∑ i ∈ range r, (∑ j ∈ range (i + 1), c j) * (((f (i + 1) : ℝ) : ℂ) - ((f i : ℝ) : ℂ))
      = cb * ((f r : ℂ) - f 0) + ∑ i ∈ range r, b i * ((g i : ℝ) : ℂ) := by
    have : ∀ i, (∑ j ∈ range (i + 1), c j) * (((f (i + 1) : ℝ) : ℂ) - ((f i : ℝ) : ℂ)) =
        cb * (((f (i + 1) : ℝ) : ℂ) - ((f i : ℝ) : ℂ)) + b i * ((g i : ℝ) : ℂ) := fun i ↦ by
      simp only [hb, hg, hC]; push_cast; ring
    rw [sum_congr rfl fun i _ ↦ this i, sum_add_distrib, ← mul_sum,
      sum_range_sub (fun i ↦ ((f i : ℝ) : ℂ))]
  have key : ∑ i ∈ range (r + 1), c i * f i - cb * f 0 - (C r - cb) * f r =
      -∑ i ∈ range r, b i * ((g i : ℝ) : ℂ) := by
    rw [e, e2]; simp only [hC]; ring
  rw [key, norm_neg]
  have hbb : ∀ n, ‖∑ i ∈ range n, b i‖ ≤ ∑ j ∈ range P, ‖b j‖ :=
    n77_g9_per_bdd hP hbper hb0
  have := n77_g9_abel_bdd hbb hg0 hgm r
  rcases Nat.eq_zero_or_pos r with rfl | hr
  · simp
  · have hgr : g (r - 1) = f r - f (r - 1) := by
      simp only [hg]; rw [Nat.sub_add_cancel hr]
    rw [hgr] at this
    exact this

/-- **Outer summation by parts.** -/
lemma n77_g9_outer_abel {P : ℕ} (hP : 0 < P) {π : ℕ → ℂ} (hπ : ∀ i, π (i + P) = π i)
    (hπ0 : ∑ j ∈ range P, π j = 0) (h : ℕ → ℂ) (N : ℕ) :
    ‖∑ r ∈ range N, π r * h r‖ ≤
      (∑ j ∈ range P, ‖π j‖) * (‖h 0‖ + 2 * ∑ r ∈ range N, ‖h (r + 1) - h r‖) := by
  set K := ∑ j ∈ range P, ‖π j‖
  have hb : ∀ n, ‖∑ i ∈ range n, π i‖ ≤ K := n77_g9_per_bdd hP hπ hπ0
  have hK : 0 ≤ K := (norm_nonneg _).trans (hb 0)
  have e := sum_range_by_parts' (f := π) (g := h) (n := N)
  simp only [smul_eq_mul] at e
  rw [e]
  have hS : ∑ r ∈ range (N - 1), ‖h (r + 1) - h r‖ ≤ ∑ r ∈ range N, ‖h (r + 1) - h r‖ :=
    sum_le_sum_of_subset_of_nonneg (range_subset_range.mpr (Nat.sub_le _ _))
      fun _ _ _ ↦ norm_nonneg _
  have hh : ‖h (N - 1)‖ ≤ ‖h 0‖ + ∑ r ∈ range (N - 1), ‖h (r + 1) - h r‖ := by
    have : h (N - 1) = h 0 + ∑ r ∈ range (N - 1), (h (r + 1) - h r) := by
      rw [sum_range_sub]; ring
    rw [this]
    exact (norm_add_le _ _).trans (add_le_add le_rfl (norm_sum_le _ _))
  refine (norm_sub_le _ _).trans ?_
  have h1 : ‖(∑ i ∈ range N, π i) * h (N - 1)‖ ≤
      K * (‖h 0‖ + ∑ r ∈ range N, ‖h (r + 1) - h r‖) := by
    rw [norm_mul]
    exact mul_le_mul (hb N) (hh.trans (by linarith)) (norm_nonneg _) hK
  have h2 : ‖∑ i ∈ range (N - 1), (∑ j ∈ range (i + 1), π j) * (h (i + 1) - h i)‖ ≤
      K * ∑ r ∈ range N, ‖h (r + 1) - h r‖ := by
    refine (norm_sum_le _ _).trans ?_
    rw [mul_sum]
    refine (sum_le_sum fun i _ ↦ ?_).trans (sum_le_sum_of_subset_of_nonneg
      (range_subset_range.mpr (Nat.sub_le _ _)) fun i _ _ ↦ mul_nonneg hK (norm_nonneg _))
    rw [norm_mul]
    exact mul_le_mul_of_nonneg_right (hb _) (norm_nonneg _)
  nlinarith

/-- `r t e^{−tr²/4} ≤ 4(e^{−t(r−1)²/4} − e^{−tr²/4})`. -/
lemma n77_g9_gauss_step {t : ℝ} (ht : 0 ≤ t) (r : ℕ) :
    r * t * Real.exp (-(t * r ^ 2 / 4)) ≤
      4 * (Real.exp (-(t * ((r - 1 : ℕ) : ℝ) ^ 2 / 4)) - Real.exp (-(t * r ^ 2 / 4))) := by
  rcases Nat.eq_zero_or_pos r with rfl | hr
  · simp
  have hr1 : ((r - 1 : ℕ) : ℝ) = r - 1 := by rw [Nat.cast_sub hr]; simp
  rw [hr1]
  have e : Real.exp (-(t * ((r : ℝ) - 1) ^ 2 / 4)) =
      Real.exp (-(t * r ^ 2 / 4)) * Real.exp (t * (2 * r - 1) / 4) := by
    rw [← Real.exp_add]; congr 1; ring
  rw [e]
  have h1 := Real.add_one_le_exp (t * (2 * r - 1) / 4)
  have hE := Real.exp_pos (-(t * r ^ 2 / 4))
  have hr' : (1 : ℝ) ≤ r := by exact_mod_cast hr
  have : r * t ≤ 4 * (Real.exp (t * (2 * r - 1) / 4) - 1) := by nlinarith
  nlinarith

/-- **The Gaussian sum**: `Σ_{r<N} (r+1) t e^{−tr²/4} ≤ 8 + t`. -/
lemma n77_g9_gauss {t : ℝ} (ht : 0 ≤ t) (N : ℕ) :
    ∑ r ∈ range N, ((r : ℝ) + 1) * t * Real.exp (-(t * r ^ 2 / 4)) ≤ 8 + t := by
  set u : ℕ → ℝ := fun r ↦ Real.exp (-(t * (r : ℝ) ^ 2 / 4)) with hu
  have htel : ∀ N, ∑ r ∈ range N, (u (r - 1) - u r) = u 0 - u (N - 1) := by
    intro N
    induction N with
    | zero => simp
    | succ N ih =>
      rw [sum_range_succ, ih]
      rcases N with _ | N
      · simp
      · simp
  have hterm : ∀ r : ℕ,
      ((r : ℝ) + 1) * t * u r ≤ 8 * (u (r - 1) - u r) + if r = 0 then t else 0 := by
    intro r
    rcases Nat.eq_zero_or_pos r with rfl | hr
    · simp [hu]
    · have := n77_g9_gauss_step ht r
      have hr' : (1 : ℝ) ≤ r := by exact_mod_cast hr
      have hE : 0 ≤ Real.exp (-(t * (r : ℝ) ^ 2 / 4)) := (Real.exp_pos _).le
      simp only [if_neg hr.ne']
      simp only [hu] at this ⊢
      have h2 : ((r : ℝ) + 1) * t * Real.exp (-(t * (r : ℝ) ^ 2 / 4)) ≤
          2 * ((r : ℝ) * t * Real.exp (-(t * (r : ℝ) ^ 2 / 4))) := by
        have := mul_nonneg ht hE; nlinarith
      linarith
  calc ∑ r ∈ range N, ((r : ℝ) + 1) * t * Real.exp (-(t * r ^ 2 / 4))
      ≤ ∑ r ∈ range N, (8 * (u (r - 1) - u r) + if r = 0 then t else 0) :=
        sum_le_sum fun r _ ↦ hterm r
    _ = 8 * (u 0 - u (N - 1)) + ∑ r ∈ range N, (if r = 0 then t else 0) := by
        rw [sum_add_distrib, ← mul_sum, htel]
    _ ≤ 8 * 1 + t := by
        have h1 : u 0 = 1 := by simp [hu]
        have h2 : 0 ≤ u (N - 1) := (Real.exp_pos _).le
        have h3 : ∑ r ∈ range N, (if r = 0 then t else 0) ≤ t := by
          rw [sum_ite_eq' (range N) 0 (fun _ ↦ t)]
          split_ifs <;> linarith
        nlinarith
    _ = 8 + t := by ring

/-- **Slowly varying factors.** If `V(r+1) = V(r)ϱ(r)` with `|ϱ(r) − 1| ≤ Cϱ(r+1)te^{t(r+1)}`,
`|V(r)| ≤ C_V e^{t(r(r+1)/2 + Kr)}`, `r² ≤ g(r)`, `g(r+1) − g(r) ≤ G(r+1)`, then
`h(r) = e^{−tg(r)}V(r)` has `|h(r+1) − h(r)| ≤ C (r+1) t e^{−tr²/4}` for `0 < t ≤ 1`. -/
lemma n77_g9_hdiff {t : ℝ} (ht : 0 < t) (ht1 : t ≤ 1) {V ϱ : ℕ → ℂ} {g : ℕ → ℕ}
    {Cϱ CV K G : ℝ} (hK : 0 ≤ K) (hCV : 0 ≤ CV) (hCϱ : 0 ≤ Cϱ) (hG : 0 ≤ G)
    (hV : ∀ r, V (r + 1) = V r * ϱ r)
    (hϱ : ∀ r, ‖ϱ r - 1‖ ≤ Cϱ * ((r : ℝ) + 1) * t * Real.exp (t * ((r : ℝ) + 1)))
    (hVb : ∀ r, ‖V r‖ ≤ CV * Real.exp (t * ((r : ℝ) * (r + 1) / 2 + K * r)))
    (hg : ∀ r : ℕ, (r : ℝ) ^ 2 ≤ g r) (hgm : Monotone g)
    (hgd : ∀ r, ((g (r + 1) : ℕ) : ℝ) - g r ≤ G * ((r : ℝ) + 1)) (r : ℕ) :
    ‖(Real.exp (-(t * g (r + 1))) : ℂ) * V (r + 1) - (Real.exp (-(t * g r)) : ℂ) * V r‖ ≤
      CV * (Cϱ + G) * Real.exp ((K + 2) ^ 2 + 1) * (((r : ℝ) + 1) * t *
        Real.exp (-(t * r ^ 2 / 4))) := by
  have hgr : (g r : ℝ) ≤ g (r + 1) := by exact_mod_cast hgm (Nat.le_succ r)
  set a := Real.exp (-(t * g r))
  set a1 := Real.exp (-(t * g (r + 1)))
  have ha1 : a1 ≤ a := Real.exp_le_exp.mpr (by nlinarith)
  have ha10 : 0 ≤ a1 := (Real.exp_pos _).le
  have hdiff : a - a1 ≤ a * (t * (G * ((r : ℝ) + 1))) := by
    have : a1 = a * Real.exp (-(t * ((g (r + 1) : ℝ) - g r))) := by
      simp only [a, a1]; rw [← Real.exp_add]; congr 1; ring
    rw [this]
    have h1 := Real.add_one_le_exp (-(t * ((g (r + 1) : ℝ) - g r)))
    have ha := (Real.exp_pos (-(t * g r))).le
    have : t * ((g (r + 1) : ℝ) - g r) ≤ t * (G * ((r : ℝ) + 1)) :=
      mul_le_mul_of_nonneg_left (hgd r) ht.le
    nlinarith
  have e : (a1 : ℂ) * V (r + 1) - (a : ℂ) * V r =
      V r * ((a1 : ℂ) * (ϱ r - 1) - ((a - a1 : ℝ) : ℂ)) := by
    rw [hV]; push_cast; ring
  rw [e, norm_mul]
  have hin : ‖(a1 : ℂ) * (ϱ r - 1) - ((a - a1 : ℝ) : ℂ)‖ ≤
      a * (((r : ℝ) + 1) * t) * (Cϱ * Real.exp (t * ((r : ℝ) + 1)) + G) := by
    refine (norm_sub_le _ _).trans ?_
    rw [norm_mul, Complex.norm_real, Complex.norm_real, Real.norm_of_nonneg ha10,
      Real.norm_of_nonneg (by linarith)]
    have h1 : a1 * ‖ϱ r - 1‖ ≤ a * (Cϱ * ((r : ℝ) + 1) * t * Real.exp (t * ((r : ℝ) + 1))) :=
      mul_le_mul ha1 (hϱ r) (norm_nonneg _) (Real.exp_pos _).le
    nlinarith
  have hE1 : 1 ≤ Real.exp (t * ((r : ℝ) + 1)) := Real.one_le_exp (by positivity)
  have hrt : 0 ≤ ((r : ℝ) + 1) * t := by positivity
  calc ‖V r‖ * ‖(a1 : ℂ) * (ϱ r - 1) - ((a - a1 : ℝ) : ℂ)‖
      ≤ (CV * Real.exp (t * ((r : ℝ) * (r + 1) / 2 + K * r))) *
        (a * (((r : ℝ) + 1) * t) * (Cϱ * Real.exp (t * ((r : ℝ) + 1)) + G)) :=
        mul_le_mul (hVb r) hin (norm_nonneg _) (by positivity)
    _ ≤ (CV * Real.exp (t * ((r : ℝ) * (r + 1) / 2 + K * r))) *
        (a * (((r : ℝ) + 1) * t) * ((Cϱ + G) * Real.exp (t * ((r : ℝ) + 1)))) := by
        gcongr; nlinarith
    _ = CV * (Cϱ + G) * (((r : ℝ) + 1) * t) *
        Real.exp (t * ((r : ℝ) * (r + 1) / 2 + K * r) - t * g r + t * ((r : ℝ) + 1)) := by
        simp only [a]; rw [Real.exp_add, Real.exp_sub, Real.exp_neg]; field_simp
    _ ≤ CV * (Cϱ + G) * (((r : ℝ) + 1) * t) *
        Real.exp ((K + 2) ^ 2 + 1 + -(t * r ^ 2 / 4)) := by
        refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (by positivity)
        have hgr' := hg r
        have hr0 : (0 : ℝ) ≤ r := r.cast_nonneg
        have h4 : t * ((r : ℝ) * (r + 1) / 2 + K * r) - t * g r + t * ((r : ℝ) + 1) ≤
            t * (-(r : ℝ) ^ 2 / 4 + ((K + 2) ^ 2 + 1)) := by
          have : (r : ℝ) * (r + 1) / 2 + K * r - g r + (r + 1) ≤
              -(r : ℝ) ^ 2 / 4 + ((K + 2) ^ 2 + 1) := by
            nlinarith [sq_nonneg ((r : ℝ) / 2 - (K + 3 / 2))]
          have := mul_le_mul_of_nonneg_left this ht.le
          linarith
        have h5 : t * ((K + 2) ^ 2 + 1) ≤ (K + 2) ^ 2 + 1 := by
          have : 0 ≤ (K + 2) ^ 2 + 1 := by positivity
          nlinarith
        nlinarith
    _ = _ := by rw [Real.exp_add]; ring

end MockTheta.N77
