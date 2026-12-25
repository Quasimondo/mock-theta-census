module

public import MockTheta.N77DBorel
public import QSeries.Analytic.AsymptoticPolyUnique
import Mathlib.Tactic

/-!
# The coefficients of `𝔟*` (v230 §1, proof of Lemma P298 (a))

`𝔟*_j·(2j − 1)!! = √2·2^j·H_j`, `H_j = Σ_{i≤j}(2(j − i) − 1)!!·h_{i,2(j−i)}`, where
`a(𝗌)ε_i(u(𝗌)) = Σ_k h_{i,k}𝗌^k` (`n77_bj_eq`). The proof compares two expansions of
`√2·𝔟*(w²/2)` as `w → 0⁺`: the Taylor series of `𝔟*`, and the kernel expansion
(`QSeries.Analytic.betaKernel_expansion`) with the Beta integral.
-/

@[expose] public section

open Complex Filter Topology Set Metric Finset
open scoped Interval Real

noncomputable section

namespace MockTheta.N77

open MockTheta.V190 MockTheta.V210 MockTheta.N76 QSeries.Analytic

/-- A finite sum of monomials, sorted by degree. -/
lemma n77_fiber {ι : Type*} (s : Finset ι) (c : ι → ℂ) (e : ι → ℕ) (L : ℕ)
    (he : ∀ i ∈ s, e i < L) (x : ℂ) :
    ∑ i ∈ s, c i * x ^ e i = ∑ k ∈ range L, (∑ i ∈ s with e i = k, c i) * x ^ k := by
  rw [← Finset.sum_fiberwise_of_maps_to (g := e) (t := range L) fun i hi ↦ mem_range.2 (he i hi)]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [Finset.sum_mul]
  refine Finset.sum_congr rfl fun i hi ↦ ?_
  rw [(Finset.mem_filter.1 hi).2]

/-- `[w^{2m}](f(w) + f(−w)) = 2[w^{2m}]f`. -/
lemma n77_tc_even {f : ℂ → ℂ} (hf : AnalyticAt ℂ f 0) (m : ℕ) :
    taylorCoeff (fun w ↦ f w + f (-w)) (2 * m) = 2 * taylorCoeff f (2 * m) := by
  have h1 : ContDiffAt ℂ (2 * m) f 0 := hf.contDiffAt
  have hf' : AnalyticAt ℂ (fun w ↦ f (-w)) 0 := by
    have : AnalyticAt ℂ f (-0) := by rwa [neg_zero]
    exact this.comp (by fun_prop)
  have h2 : ContDiffAt ℂ (2 * m) (fun w ↦ f (-w)) 0 := hf'.contDiffAt
  have e : (fun w ↦ f w + f (-w)) = f + fun w ↦ f (-w) := rfl
  simp only [taylorCoeff]
  rw [e, iteratedDeriv_add h1 h2, iteratedDeriv_comp_neg, neg_zero, pow_mul]
  simp only [even_two, Even.neg_pow, one_pow, one_smul]
  ring

/-- `H_j = Σ_{i≤j}(2(j − i) − 1)!!·[𝗌^{2(j−i)}](a(𝗌)ε_i(u(𝗌)))`. -/
def n77_H (A U : ℂ → ℂ) (j : ℕ) : ℂ :=
  ∑ i ∈ range (j + 1), tcoef (fun s ↦ n77_aS A U s * n76_mEps (U s) i) (2 * (j - i)) *
    ((2 * (j - i) - 1).doubleFactorial : ℂ)

section Coeff

variable {Φ Φ1 A U : ℂ → ℂ} {u0 : ℂ} {V : Set ℂ} (h : n77_Sad Φ Φ1 A u0 V) {r : ℝ}
  (hr : ∀ s ∈ ball (0 : ℂ) r, U s ∈ V ∧ AnalyticAt ℂ U s ∧ r < π * infDist (U s) S2pi)
  (hr0 : 0 < r)
include h hr hr0

lemma n77_mS_diff : DifferentiableOn ℂ (fun q : ℂ × ℂ ↦ n77_mS A U q.1 q.2)
    (ball 0 r ×ˢ ball 0 r) :=
  (n77_K_diff h hr).add (n77_Kneg_diff h hr)

lemma n77_aS_an : AnalyticAt ℂ (n77_aS A U) 0 := by
  have hd : DifferentiableOn ℂ (n77_aS A U) (ball 0 r) := fun s hs ↦
    (n77_aS_diff h hr hs).differentiableWithinAt
  exact hd.analyticAt (ball_mem_nhds 0 hr0)

omit h hr hr0 in
lemma n77_tc_K (p : ℂ) (b : ℕ) :
    taylorCoeff (n77_K A U p) b = (b.factorial : ℂ)⁻¹ * (n77_aS A U p * n76_mE (U p) b) := by
  have e : n77_K A U p = fun x ↦ n77_aS A U p * Econv (U p, x) := rfl
  simp only [taylorCoeff, e, iteratedDeriv_const_mul_field, n76_mE]
  ring

/-- `[p^{2m}][x^b](a(p)E(u(p), x) + a(−p)E(u(−p), x)) = 2h_{b+1,2m}/b!`. -/
lemma n77_kappa (m b : ℕ) :
    taylorCoeff (fun p ↦ taylorCoeff (n77_mS A U p) b) (2 * m) =
      2 * ((b.factorial : ℂ)⁻¹ *
        tcoef (fun s ↦ n77_aS A U s * n76_mEps (U s) (b + 1)) (2 * m)) := by
  set c : ℂ → ℂ := fun p ↦ taylorCoeff (n77_K A U p) b
  have hS : IsOpen (ball (0 : ℂ) r ×ˢ ball (0 : ℂ) r) := isOpen_ball.prod isOpen_ball
  have hc : AnalyticAt ℂ c 0 :=
    (differentiableOn_taylorCoeff_param hS (n77_K_diff h hr)
      (fun a ha ↦ ⟨ha, mem_ball_self hr0⟩) b).analyticAt (ball_mem_nhds 0 hr0)
  have hx : ∀ p ∈ ball (0 : ℂ) r, ContDiffAt ℂ b (n77_K A U p) 0 := by
    intro p hp
    have hd : DifferentiableOn ℂ (n77_K A U p) (ball 0 r) := by
      have h1 : DifferentiableOn ℂ (fun x : ℂ ↦ ((p, x) : ℂ × ℂ)) (ball 0 r) := by fun_prop
      exact ((n77_K_diff h hr).comp h1 fun x hx ↦ ⟨hp, hx⟩).congr fun x _ ↦ rfl
    exact (hd.analyticAt (ball_mem_nhds 0 hr0)).contDiffAt
  have e : (fun p ↦ taylorCoeff (n77_mS A U p) b) =ᶠ[𝓝 0] fun p ↦ c p + c (-p) := by
    filter_upwards [ball_mem_nhds (0 : ℂ) hr0] with p hp
    have hp' : -p ∈ ball (0 : ℂ) r := by
      rw [mem_ball_zero_iff, norm_neg]; exact mem_ball_zero_iff.1 hp
    have e2 : n77_mS A U p = n77_K A U p + n77_K A U (-p) := rfl
    simp only [c, taylorCoeff, e2, iteratedDeriv_add (hx p hp) (hx (-p) hp'), add_div]
  rw [show taylorCoeff (fun p ↦ taylorCoeff (n77_mS A U p) b) (2 * m) =
    tcoef (fun p ↦ taylorCoeff (n77_mS A U p) b) (2 * m) from rfl, n77_tcoef_congr e]
  rw [show tcoef (fun p ↦ c p + c (-p)) (2 * m) = taylorCoeff (fun p ↦ c p + c (-p)) (2 * m)
    from rfl]
  rw [n77_tc_even hc]
  congr 1
  have e3 : c = fun p ↦ (b.factorial : ℂ)⁻¹ * (n77_aS A U p * n76_mEps (U p) (b + 1)) := by
    funext p; simp only [c, n77_tc_K, n76_mEps]
  simp only [e3, taylorCoeff, tcoef, iteratedDeriv_const_mul_field]
  ring

/-- **The coefficients of `𝔟*`**: `𝔟*_j·(2j − 1)!! = √2·2^j·H_j`. -/
theorem n77_bj_eq (j : ℕ) :
    n77_bj A U j * ((2 * j - 1).doubleFactorial : ℂ) = √2 * 2 ^ j * n77_H A U j := by
  set N := j + 1
  set ρ := min r 1
  have hρ : 0 < ρ := lt_min hr0 one_pos
  have hρ1 : ρ ≤ 1 := min_le_right _ _
  have hρr : ρ ≤ r := min_le_left _ _
  obtain ⟨hbd, hbsq⟩ := n77_bB_diff h hr hr0
  have hs2 : ((√2 : ℝ) : ℂ) ≠ 0 := ofReal_ne_zero.2 (by positivity)
  have hs2sq : ((√2 : ℝ) : ℂ) * ((√2 : ℝ) : ℂ) = 2 := by
    rw [← ofReal_mul, Real.mul_self_sqrt (by norm_num)]; push_cast; ring
  -- the Taylor expansion of `𝔟*`
  set R := ρ ^ 2 / 4
  have hR : 0 < R := by positivity
  have hdR : DifferentiableOn ℂ (n77_bB A U) (closedBall 0 R) :=
    hbd.mono (closedBall_subset_ball (by simp only [R]; linarith [pow_pos hρ 2]))
  obtain ⟨B, hB⟩ := (isCompact_sphere (0 : ℂ) R).exists_bound_of_continuousOn
    (hdR.continuousOn.mono sphere_subset_closedBall)
  -- the expansion of the kernel
  obtain ⟨CK, wK, hwK, hK⟩ := betaKernel_expansion hr0 (n77_mS_diff h hr hr0) (2 * N)
  -- the expansion of `a(w) + a(−w)`
  set a2 : ℂ → ℂ := fun w ↦ n77_aS A U w + n77_aS A U (-w)
  have ha2d : DifferentiableOn ℂ a2 (closedBall 0 (r / 2)) := by
    intro w hw
    have hw' : w ∈ ball (0 : ℂ) r := closedBall_subset_ball (by linarith) hw
    have hw'' : -w ∈ ball (0 : ℂ) r := by
      rw [mem_ball_zero_iff, norm_neg]; exact mem_ball_zero_iff.1 hw'
    exact ((n77_aS_diff h hr hw').add
      ((n77_aS_diff h hr hw'').comp w (by fun_prop))).differentiableWithinAt
  obtain ⟨Ba, hBa⟩ := (isCompact_sphere (0 : ℂ) (r / 2)).exists_bound_of_continuousOn
    (ha2d.continuousOn.mono sphere_subset_closedBall)
  set w₁ := min (min (ρ / 2) wK) (min (r / 4) 1)
  have hw₁ : 0 < w₁ := lt_min (lt_min (by positivity) hwK) (lt_min (by positivity) one_pos)
  set c : ℕ → ℂ := fun k ↦ √2 * n77_bj A U k / 2 ^ k
  set t : ℕ → ℂ := fun a ↦ taylorCoeff a2 a
  set g : ℕ × ℕ → ℂ := fun q ↦ taylorCoeff (fun p ↦ taylorCoeff (n77_mS A U p) q.2) q.1 *
    (betaK q.1 q.2 : ℂ)
  set s2 := range (2 * N) ×ˢ range (2 * N)
  set dA : ℕ → ℂ := fun k ↦ ∑ i ∈ range N with 2 * i = k, c i
  set dB : ℕ → ℂ := fun k ↦ (∑ a ∈ range (2 * N) with a = k, t a) +
    ∑ q ∈ s2 with q.1 + 2 * q.2 + 2 = k, g q
  have hAB := apu_coeff_eq (F := fun x : ℝ ↦ (√2 : ℂ) * n77_Bw A U x) (d := dA) (e := dB)
    (L := 2 * N) (L' := 6 * N) (n := 2 * N) le_rfl (by omega) one_ne_zero hw₁ hw₁
    (C := √2 * (2 * B / (2 * R) ^ N)) (C' := 2 * Ba / (r / 2) ^ (2 * N) + |CK|) ?_ ?_
    (2 * j) (by omega)
  rotate_left
  · -- the expansion from the Taylor series of `𝔟*`
    intro x hx hx1
    have hxρ : x ≤ ρ / 2 := hx1.trans ((min_le_left _ _).trans (min_le_left _ _))
    have hxb : (x : ℂ) ∈ ball (0 : ℂ) ρ := by
      rw [mem_ball_zero_iff, Complex.norm_real, Real.norm_of_nonneg hx.le]; linarith
    have hσ : ‖(x : ℂ) ^ 2 / 2‖ ≤ R / 2 := by
      rw [norm_div, norm_pow, Complex.norm_real, Real.norm_of_nonneg hx.le, RCLike.norm_ofNat]
      simp only [R]; nlinarith
    have hT := norm_sub_taylor_le_of_sphere hR hdR hB N hσ
    rw [hbsq _ hxb] at hT
    have e : ∑ k ∈ range (2 * N), dA k * (1 * (x : ℂ)) ^ k =
        (√2 : ℂ) * ∑ k ∈ range N, iteratedDeriv k (n77_bB A U) 0 / k.factorial *
          ((x : ℂ) ^ 2 / 2) ^ k := by
      simp only [one_mul, dA]
      rw [← n77_fiber (range N) c (fun i ↦ 2 * i) (2 * N) (fun i hi ↦ by
        have := mem_range.1 hi; omega) (x : ℂ), Finset.mul_sum]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      simp only [c, n77_bj, div_pow, ← pow_mul]
      ring
    rw [e, ← mul_sub, norm_mul, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
    rw [mul_assoc]
    gcongr
    refine hT.trans (le_of_eq ?_)
    rw [norm_div, norm_pow, Complex.norm_real, Real.norm_of_nonneg hx.le, RCLike.norm_ofNat]
    rw [div_pow, div_pow, ← pow_mul, mul_comm 2 N]
    field_simp
    ring
  · -- the expansion from the kernel
    intro x hx hx1
    have hxK : x ≤ wK := hx1.trans ((min_le_left _ _).trans (min_le_right _ _))
    have hxr : x ≤ r / 4 := hx1.trans ((min_le_right _ _).trans (min_le_left _ _))
    have hx1' : x ≤ 1 := hx1.trans ((min_le_right _ _).trans (min_le_right _ _))
    have hT := norm_sub_taylor_le_of_sphere (by positivity : (0 : ℝ) < r / 2) ha2d hBa (2 * N)
      (z := (x : ℂ)) (by rw [Complex.norm_real, Real.norm_of_nonneg hx.le]; linarith)
    have hJ := hK x hx hxK
    have e : ∑ k ∈ range (6 * N), dB k * (1 * (x : ℂ)) ^ k =
        (∑ a ∈ range (2 * N), t a * (x : ℂ) ^ a) +
          ∑ q ∈ s2, g q * (x : ℂ) ^ (q.1 + 2 * q.2 + 2) := by
      simp only [one_mul, dB, add_mul, Finset.sum_add_distrib]
      rw [n77_fiber (range (2 * N)) t (fun a ↦ a) (6 * N) (fun a ha ↦ by
        have := mem_range.1 ha; omega) (x : ℂ),
        n77_fiber s2 g (fun q ↦ q.1 + 2 * q.2 + 2) (6 * N) (fun q hq ↦ by
          have h1 := mem_range.1 (mem_product.1 hq).1
          have h2 := mem_range.1 (mem_product.1 hq).2
          omega) (x : ℂ)]
    have e2 : ∑ q ∈ s2, g q * (x : ℂ) ^ (q.1 + 2 * q.2 + 2) = (x : ℂ) ^ 2 *
        ∑ a ∈ range (2 * N), ∑ b ∈ range (2 * N),
          taylorCoeff (fun p ↦ taylorCoeff (n77_mS A U p) b) a * (betaK a b : ℂ) *
            (x : ℂ) ^ (a + 2 * b) := by
      rw [Finset.sum_product, Finset.mul_sum]
      refine Finset.sum_congr rfl fun a _ ↦ ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun b _ ↦ ?_
      simp only [g]; ring
    rw [e, e2, n77_sqrt2_Bw]
    set J := ∫ y in (0 : ℝ)..1, n77_mS A U (y * (x : ℂ)) ((1 - y ^ 2) * (x : ℂ) ^ 2 / 2)
    set P := ∑ a ∈ range (2 * N), ∑ b ∈ range (2 * N),
      taylorCoeff (fun p ↦ taylorCoeff (n77_mS A U p) b) a * (betaK a b : ℂ) * (x : ℂ) ^ (a + 2 * b)
    have e3 : n77_aS A U x + n77_aS A U (-x) + (x : ℂ) ^ 2 * J -
        ((∑ a ∈ range (2 * N), t a * (x : ℂ) ^ a) + (x : ℂ) ^ 2 * P) =
        (a2 x - ∑ a ∈ range (2 * N), iteratedDeriv a a2 0 / a.factorial * (x : ℂ) ^ a) +
          (x : ℂ) ^ 2 * (J - P) := by
      simp only [a2, t, taylorCoeff]; ring
    rw [e3]
    refine (norm_add_le _ _).trans ?_
    have hx2 : ‖(x : ℂ) ^ 2‖ ≤ 1 := by
      rw [norm_pow, Complex.norm_real, Real.norm_of_nonneg hx.le]; nlinarith
    have b1 : ‖a2 x - ∑ a ∈ range (2 * N), iteratedDeriv a a2 0 / a.factorial * (x : ℂ) ^ a‖ ≤
        2 * Ba / (r / 2) ^ (2 * N) * x ^ (2 * N) := by
      refine hT.trans (le_of_eq ?_)
      rw [Complex.norm_real, Real.norm_of_nonneg hx.le, div_pow]; ring
    have b2 : ‖(x : ℂ) ^ 2 * (J - P)‖ ≤ |CK| * x ^ (2 * N) := by
      rw [norm_mul]
      calc ‖(x : ℂ) ^ 2‖ * ‖J - P‖ ≤ 1 * (CK * x ^ (2 * N)) :=
            mul_le_mul hx2 hJ (norm_nonneg _) zero_le_one
        _ ≤ |CK| * x ^ (2 * N) := by rw [one_mul]; gcongr; exact le_abs_self _
    calc _ ≤ 2 * Ba / (r / 2) ^ (2 * N) * x ^ (2 * N) + |CK| * x ^ (2 * N) := add_le_add b1 b2
      _ = _ := by ring
  -- evaluation of the coefficients of `w^{2j}`
  have hA : dA (2 * j) = c j := by
    simp only [dA]
    rw [show (range N).filter (fun i ↦ 2 * i = 2 * j) = {j} by
      ext i; simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_singleton]; omega,
      sum_singleton]
  have hB1 : (∑ a ∈ range (2 * N) with a = 2 * j, t a) = t (2 * j) := by
    rw [show (range (2 * N)).filter (fun a ↦ a = 2 * j) = {2 * j} by
      ext i; simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_singleton]; omega,
      sum_singleton]
  have hB2 : (∑ q ∈ s2 with q.1 + 2 * q.2 + 2 = 2 * j, g q) =
      ∑ b ∈ range j, g (2 * (j - 1 - b), b) := by
    have hs : s2.filter (fun q ↦ q.1 + 2 * q.2 + 2 = 2 * j) =
        (range j).image fun b ↦ (2 * (j - 1 - b), b) := by
      ext ⟨a, b⟩
      simp only [s2, Finset.mem_filter, Finset.mem_product, Finset.mem_range, Finset.mem_image,
        Prod.mk.injEq]
      constructor
      · rintro ⟨⟨h1, h2⟩, h3⟩; exact ⟨b, by omega, by omega, rfl⟩
      · rintro ⟨b', h1, h2, rfl⟩; omega
    rw [hs, sum_image fun b1 _ b2 _ hb ↦ (Prod.mk.injEq _ _ _ _ ▸ hb).2]
  have hcoef := hAB
  rw [hA] at hcoef
  simp only [dB] at hcoef
  rw [hB1, hB2] at hcoef
  -- the terms
  have ht : t (2 * j) = 2 * tcoef (n77_aS A U) (2 * j) := by
    simp only [t, a2]; rw [n77_tc_even (n77_aS_an h hr hr0)]; rfl
  have hg : ∀ b ∈ range j, g (2 * (j - 1 - b), b) * ((2 * j - 1).doubleFactorial : ℂ) =
      2 * (tcoef (fun s ↦ n77_aS A U s * n76_mEps (U s) (b + 1)) (2 * (j - (b + 1))) *
        ((2 * (j - (b + 1)) - 1).doubleFactorial : ℂ)) := by
    intro b hb
    have hbj := mem_range.1 hb
    simp only [g]
    rw [n77_kappa h hr hr0, betaK_even, show 2 * (j - 1 - b) + 2 * b + 1 = 2 * j - 1 by omega,
      show j - 1 - b = j - (b + 1) by omega]
    have hf : (b.factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.2 (Nat.factorial_ne_zero _)
    have hd : ((2 * j - 1).doubleFactorial : ℂ) ≠ 0 :=
      Nat.cast_ne_zero.2 (Nat.doubleFactorial_pos _).ne'
    push_cast
    field_simp
  have hH : n77_H A U j = tcoef (n77_aS A U) (2 * j) * ((2 * j - 1).doubleFactorial : ℂ) +
      ∑ b ∈ range j, tcoef (fun s ↦ n77_aS A U s * n76_mEps (U s) (b + 1)) (2 * (j - (b + 1))) *
        ((2 * (j - (b + 1)) - 1).doubleFactorial : ℂ) := by
    rw [n77_H, sum_range_succ', add_comm]
    congr 1
    simp only [Nat.sub_zero, n76_mEps, mul_one]
  have hfin : c j * ((2 * j - 1).doubleFactorial : ℂ) = 2 * n77_H A U j := by
    rw [hcoef, add_mul, sum_mul, sum_congr rfl hg, ht, hH, ← mul_sum]; ring
  simp only [c] at hfin
  have h2j : (2 : ℂ) ^ j ≠ 0 := pow_ne_zero _ two_ne_zero
  have e5 : n77_bj A U j * ((2 * j - 1).doubleFactorial : ℂ) =
      2 ^ j / ((√2 : ℝ) : ℂ) * (√2 * n77_bj A U j / 2 ^ j * ((2 * j - 1).doubleFactorial : ℂ)) := by
    field_simp
  rw [e5, hfin]
  field_simp
  linear_combination (-(n77_H A U j)) * hs2sq

end Coeff

end MockTheta.N77
