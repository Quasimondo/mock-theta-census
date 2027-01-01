module

public import QSeries.Analytic.BoundaryTaylor
public import Mathlib.Analysis.Calculus.Taylor
public import Mathlib.Analysis.Calculus.MeanValue
public import Mathlib.Analysis.Asymptotics.Lemmas
import Mathlib.Tactic

/-!
# One-sided smoothness of a series of holomorphic functions on a real segment

Let `τ n` be holomorphic on an open `W n ⊆ ℂ`, bounded by `M n` on the discs of radius `ρ n`
about the points `t ∈ [a, b] ⊆ ℝ`, with `Σ_n M n/ρ nᵏ < ∞` for every `k` (`SegmentData`). Then
`g(t) = Σ_n τ n (t)` is `C^∞` on `[a, b]`, its derivatives within `[a, b]` are the termwise
derivatives `Σ_n τ n⁽ᵏ⁾(t)`, which are bounded on `[a, b]` (`SegmentData.tower`), and Taylor's
formula at `a` holds with remainder `O((t − a)ᴷ)` (`SegmentData.taylor`). The discs about the
end points may leave the region where the series converges (radii `ρ n → 0` are allowed).

The real-variable step (`hasDerivWithinAt_of_sq_bound`, `hasDerivWithinAt_tower`): a tower
`G k` with `‖G k x − G k t − (x − t)G (k+1) t‖ ≤ D k (x − t)²` on `[a, b]` is a tower of
derivatives within `[a, b]`.
-/

@[expose] public section

namespace QSeries.Analytic

open Metric Set Filter Topology Asymptotics
open scoped ContDiff

noncomputable section

/-- A quadratic Taylor bound on `s` gives the derivative within `s`. -/
theorem hasDerivWithinAt_of_sq_bound {G G' : ℝ → ℂ} {s : Set ℝ} {t D : ℝ}
    (h : ∀ x ∈ s, ‖G x - G t - (x - t) • G' t‖ ≤ D * (x - t) ^ 2) :
    HasDerivWithinAt G (G' t) s t := by
  rw [hasDerivWithinAt_iff_isLittleO]
  have h1 : (fun x ↦ G x - G t - (x - t) • G' t) =O[𝓝[s] t] fun x ↦ ‖x - t‖ ^ 2 := by
    refine IsBigO.of_bound D ?_
    filter_upwards [self_mem_nhdsWithin] with x hx
    rw [Real.norm_eq_abs, abs_of_nonneg (by positivity), Real.norm_eq_abs, sq_abs]
    exact h x hx
  exact h1.trans_isLittleO ((isLittleO_pow_sub_sub t one_lt_two).mono nhdsWithin_le_nhds)

/-- Termwise: `‖g x − g t − (x − t)g' t‖ ≤ V(x − t)²` on an interval when `|g''| ≤ V`. -/
theorem sq_bound_of_deriv2 {g g' g'' : ℝ → ℂ} {a b V : ℝ}
    (hg : ∀ t ∈ Icc a b, HasDerivAt g (g' t) t) (hg' : ∀ t ∈ Icc a b, HasDerivAt g' (g'' t) t)
    (hV : ∀ t ∈ Icc a b, ‖g'' t‖ ≤ V) {t x : ℝ} (ht : t ∈ Icc a b) (hx : x ∈ Icc a b) :
    ‖g x - g t - (x - t) • g' t‖ ≤ V * (x - t) ^ 2 := by
  have hconv : Convex ℝ (Icc a b) := convex_Icc a b
  have h1 : ∀ y ∈ Icc a b, ‖g' y - g' t‖ ≤ V * ‖y - t‖ := fun y hy ↦
    hconv.norm_image_sub_le_of_norm_hasDerivWithin_le (fun u hu ↦ (hg' u hu).hasDerivWithinAt)
      hV ht hy
  have hsub : uIcc t x ⊆ Icc a b := hconv.ordConnected.uIcc_subset ht hx
  set h : ℝ → ℂ := fun y ↦ g y - (y - t) • g' t
  have hd : ∀ y ∈ uIcc t x, HasDerivWithinAt h (g' y - g' t) (uIcc t x) y := fun y hy ↦ by
    have := ((hg y (hsub hy)).sub (((hasDerivAt_id y).sub_const t).smul_const
      (g' t))).hasDerivWithinAt (s := uIcc t x)
    convert this using 1
    · ext u; simp [h]
    · simp
  have hb : ∀ y ∈ uIcc t x, ‖g' y - g' t‖ ≤ V * ‖x - t‖ := fun y hy ↦ by
    refine (h1 y (hsub hy)).trans ?_
    have hV0 : 0 ≤ V := (norm_nonneg _).trans (hV t ht)
    gcongr
    rw [Real.norm_eq_abs, Real.norm_eq_abs]
    rcases le_total t x with htx | htx
    · rw [uIcc_of_le htx] at hy
      rw [abs_of_nonneg (by linarith [hy.1]), abs_of_nonneg (by linarith)]; linarith [hy.2]
    · rw [uIcc_of_ge htx] at hy
      rw [abs_of_nonpos (by linarith [hy.2]), abs_of_nonpos (by linarith)]; linarith [hy.1]
  have := (convex_uIcc t x).norm_image_sub_le_of_norm_hasDerivWithin_le hd hb left_mem_uIcc
    right_mem_uIcc
  have e : h x - h t = g x - g t - (x - t) • g' t := by simp [h]; ring
  rw [e] at this
  calc _ ≤ V * ‖x - t‖ * ‖x - t‖ := this
    _ = V * (x - t) ^ 2 := by rw [Real.norm_eq_abs, mul_assoc, ← sq, sq_abs]

/-- A tower `G k` with quadratic Taylor bounds on `[a, b]` is `C^∞` there, with
`iteratedDerivWithin k (G 0) = G k` on `[a, b]`. -/
theorem hasDerivWithinAt_tower {G : ℕ → ℝ → ℂ} {a b : ℝ} (hab : a < b) {D : ℕ → ℝ}
    (h : ∀ k, ∀ t ∈ Icc a b, ∀ x ∈ Icc a b,
      ‖G k x - G k t - (x - t) • G (k + 1) t‖ ≤ D k * (x - t) ^ 2) :
    (∀ k, ∀ t ∈ Icc a b, HasDerivWithinAt (G k) (G (k + 1) t) (Icc a b) t) ∧
    (∀ k, ∀ t ∈ Icc a b, iteratedDerivWithin k (G 0) (Icc a b) t = G k t) ∧
    ContDiffOn ℝ ∞ (G 0) (Icc a b) := by
  have hU := uniqueDiffOn_Icc hab
  have hD : ∀ k, ∀ t ∈ Icc a b, HasDerivWithinAt (G k) (G (k + 1) t) (Icc a b) t :=
    fun k t ht ↦ hasDerivWithinAt_of_sq_bound (h k t ht)
  have hI : ∀ k, ∀ t ∈ Icc a b, iteratedDerivWithin k (G 0) (Icc a b) t = G k t := by
    intro k
    induction k with
    | zero => intro t _; simp
    | succ k ih =>
      intro t ht
      rw [iteratedDerivWithin_succ, derivWithin_congr ih (ih t ht)]
      exact (hD k t ht).derivWithin (hU t ht)
  refine ⟨hD, hI, contDiffOn_of_differentiableOn_deriv fun k _ t ht ↦ ?_⟩
  exact (hD k t ht).differentiableWithinAt.congr (fun x hx ↦ hI k x hx) (hI k t ht)

variable {τ : ℕ → ℂ → ℂ} {W : ℕ → Set ℂ} {ρ M : ℕ → ℝ} {a b : ℝ}

/-- The data: `τ n` holomorphic on open `W n`, discs of radius `ρ n` about `[a, b]` inside `W n`
with `‖τ n‖ ≤ M n` there, and `Σ M n/ρ nᵏ < ∞`. -/
structure SegmentData (τ : ℕ → ℂ → ℂ) (W : ℕ → Set ℂ) (ρ M : ℕ → ℝ) (a b : ℝ) : Prop where
  isOpen : ∀ n, IsOpen (W n)
  diff : ∀ n, DifferentiableOn ℂ (τ n) (W n)
  pos : ∀ n, 0 < ρ n
  sub : ∀ n, ∀ t ∈ Icc a b, closedBall (t : ℂ) (ρ n) ⊆ W n
  bound : ∀ n, ∀ t ∈ Icc a b, ∀ y ∈ closedBall (t : ℂ) (ρ n), ‖τ n y‖ ≤ M n
  summ : ∀ k, Summable fun n ↦ M n / ρ n ^ k

/-- The termwise derivative bound on `[a, b]`. -/
theorem SegmentData.norm_le (hd : SegmentData τ W ρ M a b) (k n : ℕ) {t : ℝ}
    (ht : t ∈ Icc a b) :
    ‖iteratedDeriv k (τ n) (t : ℂ)‖ ≤ k.factorial * (M n / ρ n ^ k) := by
  rw [← mul_div_assoc]
  exact norm_iteratedDeriv_le_of_closedBall (hd.diff n) (hd.pos n) (hd.sub n t ht)
    (hd.bound n t ht) k

/-- Real derivative of `t ↦ τ n⁽ᵏ⁾(t)`. -/
theorem SegmentData.hasDerivAt (hd : SegmentData τ W ρ M a b) (k n : ℕ) {t : ℝ}
    (ht : t ∈ Icc a b) :
    HasDerivAt (fun x : ℝ ↦ iteratedDeriv k (τ n) (x : ℂ)) (iteratedDeriv (k + 1) (τ n) t) t := by
  have htW : (t : ℂ) ∈ W n := hd.sub n t ht (mem_closedBall_self (hd.pos n).le)
  have ha := analyticOnNhd_iteratedDeriv_of_open (hd.isOpen n) (hd.diff n) k _ htW
  have h := ha.differentiableAt.hasDerivAt
  rw [← iteratedDeriv_succ] at h
  exact h.comp_ofReal

/-- **One-sided smoothness of a series on a real segment.** -/
theorem SegmentData.tower (hd : SegmentData τ W ρ M a b) (hab : a < b) :
    (∀ k, ∀ t ∈ Icc a b, Summable fun n ↦ iteratedDeriv k (τ n) (t : ℂ)) ∧
    (∀ k, ∀ t ∈ Icc a b, iteratedDerivWithin k (fun x : ℝ ↦ ∑' n, τ n (x : ℂ)) (Icc a b) t =
      ∑' n, iteratedDeriv k (τ n) (t : ℂ)) ∧
    ContDiffOn ℝ ∞ (fun x : ℝ ↦ ∑' n, τ n (x : ℂ)) (Icc a b) ∧
    (∀ k, ∃ C : ℝ, ∀ t ∈ Icc a b, ‖∑' n, iteratedDeriv k (τ n) (t : ℂ)‖ ≤ C) := by
  set V : ℕ → ℕ → ℝ := fun k n ↦ k.factorial * (M n / ρ n ^ k)
  have hVs : ∀ k, Summable (V k) := fun k ↦ (hd.summ k).mul_left _
  have hS : ∀ k, ∀ t ∈ Icc a b, Summable fun n ↦ iteratedDeriv k (τ n) (t : ℂ) :=
    fun k t ht ↦ Summable.of_norm_bounded (hVs k) fun n ↦ hd.norm_le k n ht
  set G : ℕ → ℝ → ℂ := fun k x ↦ ∑' n, iteratedDeriv k (τ n) (x : ℂ)
  have hq : ∀ k, ∀ t ∈ Icc a b, ∀ x ∈ Icc a b,
      ‖G k x - G k t - (x - t) • G (k + 1) t‖ ≤ (∑' n, V (k + 2) n) * (x - t) ^ 2 := by
    intro k t ht x hx
    have e : G k x - G k t - (x - t) • G (k + 1) t = ∑' n, (iteratedDeriv k (τ n) (x : ℂ) -
        iteratedDeriv k (τ n) (t : ℂ) - (x - t) • iteratedDeriv (k + 1) (τ n) (t : ℂ)) := by
      rw [Summable.tsum_sub ((hS k x hx).sub (hS k t ht)) ((hS (k + 1) t ht).const_smul _),
        Summable.tsum_sub (hS k x hx) (hS k t ht), Summable.tsum_const_smul _ (hS (k + 1) t ht)]
    rw [e, ← tsum_mul_right]
    refine tsum_of_norm_bounded ((hVs (k + 2)).mul_right _).hasSum fun n ↦ ?_
    exact sq_bound_of_deriv2 (fun u hu ↦ hd.hasDerivAt k n hu)
      (fun u hu ↦ hd.hasDerivAt (k + 1) n hu)
      (fun u hu ↦ hd.norm_le (k + 2) n hu) ht hx
  obtain ⟨-, hI, hC⟩ := hasDerivWithinAt_tower hab hq
  refine ⟨hS, fun k t ht ↦ hI k t ht, hC, fun k ↦ ⟨∑' n, V k n, fun t ht ↦ ?_⟩⟩
  exact tsum_of_norm_bounded (hVs k).hasSum fun n ↦ hd.norm_le k n ht

/-- **Taylor's formula at `a`** for the series: `‖g(t) − Σ_{k<K} g⁽ᵏ⁾(a)(t − a)ᵏ/k!‖ ≤ C(t − a)ᴷ`
with `g⁽ᵏ⁾(a) = Σ_n τ n⁽ᵏ⁾(a)`. -/
theorem SegmentData.taylor (hd : SegmentData τ W ρ M a b) (hab : a < b) (K : ℕ) :
    ∃ C : ℝ, ∀ t ∈ Icc a b, ‖∑' n, τ n (t : ℂ) - ∑ k ∈ Finset.range K,
      ((k.factorial : ℝ)⁻¹ * (t - a) ^ k) • ∑' n, iteratedDeriv k (τ n) (a : ℂ)‖ ≤
        C * (t - a) ^ K := by
  obtain ⟨hS, hI, hC, hB⟩ := hd.tower hab
  have ha : a ∈ Icc a b := ⟨le_rfl, hab.le⟩
  rcases K with _ | K
  · obtain ⟨C, hC0⟩ := hB 0
    refine ⟨C, fun t ht ↦ ?_⟩
    simpa using hC0 t ht
  obtain ⟨C, hCb⟩ := hB (K + 1)
  refine ⟨C / K.factorial, fun t ht ↦ ?_⟩
  have h := taylor_mean_remainder_bound (n := K) (hC.of_le (by exact_mod_cast le_top)) ht
    (C := C) fun y hy ↦ by rw [hI (K + 1) y hy]; exact hCb y hy
  rw [taylor_within_apply] at h
  have e : ∑ k ∈ Finset.range (K + 1), ((k.factorial : ℝ)⁻¹ * (t - a) ^ k) •
      iteratedDerivWithin k (fun x : ℝ ↦ ∑' n, τ n (x : ℂ)) (Icc a b) a =
      ∑ k ∈ Finset.range (K + 1), ((k.factorial : ℝ)⁻¹ * (t - a) ^ k) •
        ∑' n, iteratedDeriv k (τ n) (a : ℂ) :=
    Finset.sum_congr rfl fun k _ ↦ by rw [hI k a ha]
  rw [e] at h
  calc _ ≤ C * (t - a) ^ (K + 1) / K.factorial := h
    _ = C / K.factorial * (t - a) ^ (K + 1) := by ring

end

end QSeries.Analytic
