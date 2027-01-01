module

public import MockTheta.R186
import Mathlib.Tactic

/-!
# v182 Lemma P176: relations in the class of d1152

`𝔊(2d, 2e) = Σ_{m,n≥0} q^{m² − mn + n² + dm + en}(−q)_m(−q)_n` (half indices `d, e`),
`Ψ(2e) = Σ_n q^{n² + en}(−q)_n`, `A_d(j) = Σ_n q^{n² + (d+j)n}(−q)_n(−q)_{n+d}`.
-/

@[expose] public section

open Filter Topology WithZero Finset
open scoped QTheory LaurentSeries

namespace MockTheta.RK

open MockTheta.Theorem31 MockTheta.PropN

variable {K : Type*} [Field K]

/-- The exponent `m² − mn + n² + dm + en`. -/
def rk_X (d e : ℤ) (m n : ℕ) : ℤ := (m : ℤ) ^ 2 - m * n + (n : ℤ) ^ 2 + d * m + e * n

/-- The terms of `𝔊(2d, 2e)`. -/
noncomputable def rk_gt (d e : ℤ) (p : ℕ × ℕ) : K⸨X⸩ :=
  (pp : K⸨X⸩) ^ rk_X d e p.1 p.2 * rk_p p.1 * rk_p p.2

/-- `𝔊(2d, 2e)`. -/
noncomputable def rk_GG (d e : ℤ) : K⸨X⸩ := ∑' p, rk_gt d e p

/-- The terms of `Ψ(2e)`. -/
noncomputable def rk_ψt (e : ℤ) (n : ℕ) : K⸨X⸩ := (pp : K⸨X⸩) ^ ((n : ℤ) ^ 2 + e * n) * rk_p n

/-- `Ψ(2e)`. -/
noncomputable def rk_Ψ (e : ℤ) : K⸨X⸩ := ∑' n, rk_ψt e n

lemma rk_v_p (n : ℕ) : Valued.v (rk_p n : K⸨X⸩) = 1 := rk_v_poch n

lemma rk_summable_gt (d e : ℤ) : Summable (rk_gt (K := K) d e) := by
  refine rk_summable_prod (fun p ↦ rk_X d e p.1 p.2) (d ^ 2 + e ^ 2 + 2) (fun p ↦ ?_) fun p ↦ ?_
  · rw [rk_gt, map_mul, map_mul, rk_v_p, rk_v_p, mul_one, mul_one, rk_v_pp_zpow]
  · simp only [rk_X]
    nlinarith [sq_nonneg ((p.1 : ℤ) - p.2), sq_nonneg ((p.1 : ℤ) + d - 1),
      sq_nonneg ((p.2 : ℤ) + e - 1), sq_nonneg (d + 1), sq_nonneg (e + 1)]

lemma rk_summable_ψt (e : ℤ) : Summable (rk_ψt (K := K) e) := by
  refine rk_summable_nat (fun n ↦ (n : ℤ) ^ 2 + e * n) (e ^ 2 + 1) (fun n ↦ ?_) fun n ↦ ?_
  · rw [rk_ψt, map_mul, rk_v_p, mul_one, rk_v_pp_zpow]
  · nlinarith [sq_nonneg ((n : ℤ) + e - 1), sq_nonneg (e - 1)]

lemma rk_GG_swap (d e : ℤ) : rk_GG (K := K) d e = rk_GG e d := by
  rw [rk_GG, rk_GG, ← (Equiv.prodComm ℕ ℕ).tsum_eq]
  refine tsum_congr fun p ↦ ?_
  simp only [rk_gt, rk_X, Equiv.prodComm_apply, Prod.fst_swap, Prod.snd_swap]
  rw [show (p.2 : ℤ) ^ 2 - p.2 * p.1 + (p.1 : ℤ) ^ 2 + d * p.2 + e * p.1 =
    (p.1 : ℤ) ^ 2 - p.1 * p.2 + (p.2 : ℤ) ^ 2 + e * p.1 + d * p.2 by ring]
  ring

/-- Splitting off the row `m = 0`. -/
lemma rk_tsum_split {f : ℕ × ℕ → K⸨X⸩} (hf : Summable f) :
    ∑' p, f p = ∑' n, f (0, n) + ∑' p : ℕ × ℕ, f (p.1 + 1, p.2) := by
  have h1 := hf.prod_factor
  have hg := hf.comp_injective (i := fun p : ℕ × ℕ ↦ (p.1 + 1, p.2))
    fun x y h ↦ by simp only [Prod.mk.injEq] at h; ext <;> omega
  rw [hf.tsum_prod' h1, hf.prod.tsum_eq_zero_add]
  · congr 1
    exact (hg.tsum_prod' fun b ↦ h1 (b + 1)).symm

/-- Splitting off the column `n = 0`. -/
lemma rk_tsum_split2 {f : ℕ × ℕ → K⸨X⸩} (hf : Summable f) :
    ∑' p, f p = ∑' m, f (m, 0) + ∑' p : ℕ × ℕ, f (p.1, p.2 + 1) := by
  have h := rk_tsum_split (f := fun p : ℕ × ℕ ↦ f (p.2, p.1))
    ((Equiv.prodComm ℕ ℕ).summable_iff.2 hf)
  have e1 : ∑' p : ℕ × ℕ, f (p.2, p.1) = ∑' p, f p := (Equiv.prodComm ℕ ℕ).tsum_eq f
  have e2 : ∑' p : ℕ × ℕ, f (p.2, p.1 + 1) = ∑' p : ℕ × ℕ, f (p.1, p.2 + 1) :=
    (Equiv.prodComm ℕ ℕ).tsum_eq (fun p : ℕ × ℕ ↦ f (p.1, p.2 + 1))
  rw [← e1, h, e2]

/-- Lemma P176 (c): `Ψ(e) = 1 + q^{1+e/2}Ψ(e + 4) + q^{2+e/2}Ψ(e + 6)` (`e = 2e'`). -/
lemma rk_P176c (e : ℤ) :
    rk_Ψ (K := K) e = 1 + pp ^ (1 + e) * rk_Ψ (e + 2) + pp ^ (2 + e) * rk_Ψ (e + 3) := by
  have H := ((rk_summable_ψt (K := K) (e + 2)).hasSum.mul_left (pp ^ (1 + e))).add
    ((rk_summable_ψt (K := K) (e + 3)).hasSum.mul_left (pp ^ (2 + e)))
  have H' : HasSum (fun n ↦ rk_ψt (K := K) e (n + 1))
      (pp ^ (1 + e) * rk_Ψ (e + 2) + pp ^ (2 + e) * rk_Ψ (e + 3)) := by
    refine H.congr_fun fun n ↦ ?_
    simp only [rk_ψt]
    rw [rk_p_succ]
    have hE : (pp : K⸨X⸩) ^ (((n + 1 : ℕ) : ℤ) ^ 2 + e * (n + 1 : ℕ)) =
        pp ^ (1 + e) * pp ^ ((n : ℤ) ^ 2 + (e + 2) * n) := by
      rw [← zpow_add₀ pp_ne_zero]; congr 1; push_cast; ring
    have hB : (pp : K⸨X⸩) ^ ((n : ℤ) ^ 2 + (e + 3) * n) =
        pp ^ ((n : ℤ) ^ 2 + (e + 2) * n) * pp ^ n := by
      rw [← zpow_natCast, ← zpow_add₀ pp_ne_zero]; congr 1; ring
    have h2 : (pp : K⸨X⸩) ^ (2 + e) = pp ^ (1 + e) * pp := by
      rw [← zpow_add_one₀ pp_ne_zero]; congr 1; ring
    rw [hE, hB, h2]
    ring
  have h0 : rk_ψt (K := K) e 0 = 1 := by simp [rk_ψt, rk_p, qPochhammer_zero]
  have H'' : HasSum (fun n ↦ rk_ψt (K := K) e (n + 1))
      ((pp ^ (1 + e) * rk_Ψ (e + 2) + pp ^ (2 + e) * rk_Ψ (e + 3) + 1) -
        ∑ i ∈ range 1, rk_ψt e i) := by
    simpa [h0] using H'
  rw [rk_Ψ, ((hasSum_nat_add_iff' 1).1 H'').tsum_eq]
  ring

/-- Lemma P176 (a): `𝔊(d, e) = Ψ(e) + q^{1+d/2}𝔊(d + 4, e − 2) + q^{2+d/2}𝔊(d + 6, e − 2)`. -/
lemma rk_P176a (d e : ℤ) : rk_GG (K := K) d e =
    rk_Ψ e + pp ^ (1 + d) * rk_GG (d + 2) (e - 1) + pp ^ (2 + d) * rk_GG (d + 3) (e - 1) := by
  have H := ((rk_summable_gt (K := K) (d + 2) (e - 1)).hasSum.mul_left (pp ^ (1 + d))).add
    ((rk_summable_gt (K := K) (d + 3) (e - 1)).hasSum.mul_left (pp ^ (2 + d)))
  have h1 : ∑' p : ℕ × ℕ, rk_gt (K := K) d e (p.1 + 1, p.2) =
      pp ^ (1 + d) * rk_GG (d + 2) (e - 1) + pp ^ (2 + d) * rk_GG (d + 3) (e - 1) := by
    refine (H.congr_fun fun p ↦ ?_).tsum_eq
    simp only [rk_gt]
    rw [rk_p_succ]
    have hE : (pp : K⸨X⸩) ^ rk_X d e (p.1 + 1) p.2 =
        pp ^ (1 + d) * pp ^ rk_X (d + 2) (e - 1) p.1 p.2 := by
      rw [← zpow_add₀ pp_ne_zero]; congr 1; simp only [rk_X]; push_cast; ring
    have hB : (pp : K⸨X⸩) ^ rk_X (d + 3) (e - 1) p.1 p.2 =
        pp ^ rk_X (d + 2) (e - 1) p.1 p.2 * pp ^ p.1 := by
      rw [← zpow_natCast, ← zpow_add₀ pp_ne_zero]; congr 1; simp only [rk_X]; ring
    have h2 : (pp : K⸨X⸩) ^ (2 + d) = pp ^ (1 + d) * pp := by
      rw [← zpow_add_one₀ pp_ne_zero]; congr 1; ring
    rw [hE, hB, h2]
    ring
  have h0 : ∑' n : ℕ, rk_gt (K := K) d e (0, n) = rk_Ψ e := by
    rw [rk_Ψ]; refine tsum_congr fun n ↦ ?_
    simp [rk_gt, rk_ψt, rk_X, rk_p, qPochhammer_zero]
  rw [rk_GG, rk_tsum_split (rk_summable_gt d e), h0, h1]
  ring

/-- Lemma P176 (b): `𝔊(d, e) = Ψ(d) + Ψ(e) − 1 + q^{1+(d+e)/2}(𝔊(d+2, e+2) + q𝔊(d+4, e+2) +
q𝔊(d+2, e+4) + q²𝔊(d+4, e+4))`. -/
lemma rk_P176b (d e : ℤ) : rk_GG (K := K) d e = rk_Ψ d + rk_Ψ e - 1 + pp ^ (1 + d + e) *
    (rk_GG (d + 1) (e + 1) + pp * rk_GG (d + 2) (e + 1) + pp * rk_GG (d + 1) (e + 2) +
      pp ^ 2 * rk_GG (d + 2) (e + 2)) := by
  have hs := rk_summable_gt (K := K) d e
  have hs1 : Summable fun p : ℕ × ℕ ↦ rk_gt (K := K) d e (p.1 + 1, p.2) :=
    hs.comp_injective fun x y h ↦ by simp only [Prod.mk.injEq] at h; ext <;> omega
  have hsw := rk_tsum_split2 hs1
  dsimp only at hsw
  have hΨd : ∑' m : ℕ, rk_gt (K := K) d e (m + 1, 0) = rk_Ψ d - 1 := by
    have h := (rk_summable_ψt (K := K) d).tsum_eq_zero_add
    have h0 : rk_ψt (K := K) d 0 = 1 := by simp [rk_ψt, rk_p, qPochhammer_zero]
    rw [rk_Ψ, h, h0, add_sub_cancel_left]
    refine tsum_congr fun m ↦ ?_
    simp [rk_gt, rk_ψt, rk_X, rk_p, qPochhammer_zero]
  have hΨe : ∑' n : ℕ, rk_gt (K := K) d e (0, n) = rk_Ψ e := by
    rw [rk_Ψ]; refine tsum_congr fun n ↦ ?_
    simp [rk_gt, rk_ψt, rk_X, rk_p, qPochhammer_zero]
  have H := (((((rk_summable_gt (K := K) (d + 1) (e + 1)).hasSum).add
    ((rk_summable_gt (K := K) (d + 2) (e + 1)).hasSum.mul_left pp)).add
    ((rk_summable_gt (K := K) (d + 1) (e + 2)).hasSum.mul_left pp)).add
    ((rk_summable_gt (K := K) (d + 2) (e + 2)).hasSum.mul_left (pp ^ 2))).mul_left
      (pp ^ (1 + d + e))
  have hfour : ∑' p : ℕ × ℕ, rk_gt (K := K) d e (p.1 + 1, p.2 + 1) = pp ^ (1 + d + e) *
      (rk_GG (d + 1) (e + 1) + pp * rk_GG (d + 2) (e + 1) + pp * rk_GG (d + 1) (e + 2) +
        pp ^ 2 * rk_GG (d + 2) (e + 2)) := by
    refine (H.congr_fun fun p ↦ ?_).tsum_eq
    simp only [rk_gt]
    rw [rk_p_succ, rk_p_succ]
    have e0 : (pp : K⸨X⸩) ^ rk_X d e (p.1 + 1) (p.2 + 1) =
        pp ^ (1 + d + e) * pp ^ rk_X (d + 1) (e + 1) p.1 p.2 := by
      rw [← zpow_add₀ pp_ne_zero]; congr 1; simp only [rk_X]; push_cast; ring
    have ea : (pp : K⸨X⸩) ^ rk_X (d + 2) (e + 1) p.1 p.2 =
        pp ^ rk_X (d + 1) (e + 1) p.1 p.2 * pp ^ p.1 := by
      rw [← zpow_natCast, ← zpow_add₀ pp_ne_zero]; congr 1; simp only [rk_X]; ring
    have eb : (pp : K⸨X⸩) ^ rk_X (d + 1) (e + 2) p.1 p.2 =
        pp ^ rk_X (d + 1) (e + 1) p.1 p.2 * pp ^ p.2 := by
      rw [← zpow_natCast, ← zpow_add₀ pp_ne_zero]; congr 1; simp only [rk_X]; ring
    have ec : (pp : K⸨X⸩) ^ rk_X (d + 2) (e + 2) p.1 p.2 =
        pp ^ rk_X (d + 1) (e + 1) p.1 p.2 * pp ^ p.1 * pp ^ p.2 := by
      rw [← zpow_natCast, ← zpow_natCast, ← zpow_add₀ pp_ne_zero, ← zpow_add₀ pp_ne_zero]
      congr 1; simp only [rk_X]; ring
    rw [e0, ea, eb, ec]
    ring
  rw [rk_GG, rk_tsum_split hs, hsw, hΨd, hΨe, hfour]
  ring

/-! ### Lemma P176 (d): the diagonals -/

/-- The terms of `A_d(j) = Σ_n q^{n² + (d+j)n}(−q)_n(−q)_{n+d}`. -/
noncomputable def rk_Adt (d j n : ℕ) : K⸨X⸩ :=
  (pp : K⸨X⸩) ^ ((n : ℤ) ^ 2 + ((d + j : ℕ) : ℤ) * n) * rk_p n * rk_p (n + d)

/-- `A_d(j)`; `S_d = A_d(0)`. -/
noncomputable def rk_Ad (d j : ℕ) : K⸨X⸩ := ∑' n, rk_Adt d j n

lemma rk_summable_At (d j : ℕ) : Summable (rk_Adt (K := K) d j) := by
  refine rk_summable_nat (fun n ↦ (n : ℤ) ^ 2 + ((d + j : ℕ) : ℤ) * n) 0 (fun n ↦ ?_) fun n ↦ ?_
  · rw [rk_Adt, map_mul, map_mul, rk_v_p, rk_v_p, mul_one, mul_one, rk_v_pp_zpow]
  · have : (0 : ℤ) ≤ ((d + j : ℕ) : ℤ) * n := by positivity
    nlinarith [sq_nonneg ((n : ℤ) - 1)]

lemma rk_gt_diag (d n : ℕ) :
    rk_gt (K := K) 0 0 (n + d, n) = (pp : K⸨X⸩) ^ (d ^ 2) * rk_Adt d 0 n := by
  rw [rk_gt, rk_Adt, ← zpow_natCast (pp : K⸨X⸩) (d ^ 2), ← mul_assoc, ← mul_assoc,
    ← zpow_add₀ pp_ne_zero]
  simp only [rk_X, add_zero]
  push_cast
  rw [show ((n : ℤ) + d) ^ 2 - (n + d) * n + (n : ℤ) ^ 2 + 0 * (n + d) + 0 * n =
    (d : ℤ) ^ 2 + ((n : ℤ) ^ 2 + d * n) by ring]
  ring

lemma rk_gt_diag' (d n : ℕ) :
    rk_gt (K := K) 0 0 (n, n + (d + 1)) = (pp : K⸨X⸩) ^ ((d + 1) ^ 2) * rk_Adt (d + 1) 0 n := by
  have h : rk_gt (K := K) 0 0 (n, n + (d + 1)) = rk_gt 0 0 (n + (d + 1), n) := by
    simp only [rk_gt, rk_X]
    rw [show (n : ℤ) ^ 2 - n * ((n + (d + 1) : ℕ) : ℤ) + ((n + (d + 1) : ℕ) : ℤ) ^ 2 + 0 * n +
      0 * ((n + (d + 1) : ℕ) : ℤ) = ((n + (d + 1) : ℕ) : ℤ) ^ 2 - (n + (d + 1) : ℕ) * n +
      (n : ℤ) ^ 2 + 0 * ((n + (d + 1) : ℕ) : ℤ) + 0 * n by ring]
    ring
  rw [h, rk_gt_diag]

/-- Lemma P176 (d), first part: `𝔊(0, 0) = S₀ + 2Σ_{d≥1} q^{d²}S_d`. -/
lemma rk_P176d_diag : rk_GG (K := K) 0 0 =
    rk_Ad 0 0 + 2 * ∑' d : ℕ, (pp : K⸨X⸩) ^ ((d + 1) ^ 2) * rk_Ad (d + 1) 0 := by
  have hs := rk_summable_gt (K := K) 0 0
  let g1 : ℕ × ℕ → ℕ × ℕ := fun p ↦ (p.2 + p.1, p.2)
  let g2 : ℕ × ℕ → ℕ × ℕ := fun p ↦ (p.2, p.2 + (p.1 + 1))
  have i1 : Function.Injective g1 := fun x y h ↦ by
    simp only [g1, Prod.mk.injEq] at h; ext <;> omega
  have i2 : Function.Injective g2 := fun x y h ↦ by
    simp only [g2, Prod.mk.injEq] at h; ext <;> omega
  have hc : IsCompl (Set.range g1) (Set.range g2) := by
    have r : Set.range g2 = (Set.range g1)ᶜ := by
      ext ⟨m, n⟩
      simp only [Set.mem_range, Set.mem_compl_iff, g1, g2, Prod.mk.injEq, Prod.exists, not_exists,
        not_and]
      constructor
      · rintro ⟨d, k, rfl, rfl⟩ a b h1 h2; omega
      · intro h
        have hmn : m < n := by
          by_contra hc; exact h (m - n) n (by omega) rfl
        exact ⟨n - m - 1, m, rfl, by omega⟩
    rw [r]; exact isCompl_compl
  have s1 := hs.comp_injective i1
  have s2 := hs.comp_injective i2
  have H := HasSum.add_isCompl hc ((i1.hasSum_range_iff).2 s1.hasSum)
    ((i2.hasSum_range_iff).2 s2.hasSum)
  rw [rk_GG, H.tsum_eq, s1.tsum_prod' fun d ↦ s1.prod_factor d,
    s2.tsum_prod' fun d ↦ s2.prod_factor d]
  have e1 : ∀ d : ℕ, ∑' n, (rk_gt (K := K) 0 0 ∘ g1) (d, n) = pp ^ (d ^ 2) * rk_Ad d 0 := fun d ↦ by
    rw [rk_Ad, ← tsum_mul_left]; exact tsum_congr fun n ↦ rk_gt_diag d n
  have e2 : ∀ d : ℕ, ∑' n, (rk_gt (K := K) 0 0 ∘ g2) (d, n) =
      pp ^ ((d + 1) ^ 2) * rk_Ad (d + 1) 0 := fun d ↦ by
    rw [rk_Ad, ← tsum_mul_left]; exact tsum_congr fun n ↦ rk_gt_diag' d n
  simp_rw [e1, e2]
  have hs3 : Summable fun d : ℕ ↦ (pp : K⸨X⸩) ^ (d ^ 2) * rk_Ad d 0 :=
    s1.prod.congr fun d ↦ e1 d
  rw [hs3.tsum_eq_zero_add]
  simp only [zero_pow two_ne_zero, pow_zero, one_mul]
  ring

/-- Lemma P176 (d): `A_{d+1}(j) = A_d(j + 1) + q^{d+1}A_d(j + 2)`. -/
lemma rk_Ad_succ (d j : ℕ) :
    rk_Ad (K := K) (d + 1) j = rk_Ad d (j + 1) + pp ^ (d + 1) * rk_Ad d (j + 2) := by
  have H := (rk_summable_At (K := K) d (j + 1)).hasSum.add
    ((rk_summable_At (K := K) d (j + 2)).hasSum.mul_left (pp ^ (d + 1)))
  refine (H.congr_fun fun n ↦ ?_).tsum_eq
  simp only [rk_Adt]
  rw [show n + (d + 1) = n + d + 1 by ring, rk_p_succ]
  have hB : (pp : K⸨X⸩) ^ ((n : ℤ) ^ 2 + ((d + (j + 2) : ℕ) : ℤ) * n) =
      pp ^ ((n : ℤ) ^ 2 + ((d + (j + 1) : ℕ) : ℤ) * n) * pp ^ n := by
    rw [← zpow_natCast _ n, ← zpow_add₀ pp_ne_zero]; congr 1; push_cast; ring
  rw [show d + 1 + j = d + (j + 1) by ring, hB, show n + d + 1 = n + (d + 1) by ring]
  ring

/-- Lemma P176 (d): `A_d(j) = (−q)_d + q^{1+d+j}(A_d(j + 2) + (q + q^{d+1})A_d(j + 3) +
q^{d+2}A_d(j + 4))`. -/
lemma rk_Ad_rec (d j : ℕ) : rk_Ad (K := K) d j = rk_p d + pp ^ (1 + d + j) *
    (rk_Ad d (j + 2) + (pp + pp ^ (d + 1)) * rk_Ad d (j + 3) + pp ^ (d + 2) * rk_Ad d (j + 4)) := by
  have H := ((((rk_summable_At (K := K) d (j + 2)).hasSum).add
    ((rk_summable_At (K := K) d (j + 3)).hasSum.mul_left (pp + pp ^ (d + 1)))).add
    ((rk_summable_At (K := K) d (j + 4)).hasSum.mul_left (pp ^ (d + 2)))).mul_left
      (pp ^ (1 + d + j))
  have H' : HasSum (fun n ↦ rk_Adt (K := K) d j (n + 1)) (pp ^ (1 + d + j) *
      (rk_Ad d (j + 2) + (pp + pp ^ (d + 1)) * rk_Ad d (j + 3) +
        pp ^ (d + 2) * rk_Ad d (j + 4))) := by
    refine H.congr_fun fun n ↦ ?_
    simp only [rk_Adt]
    rw [show n + 1 + d = n + d + 1 by ring, rk_p_succ, rk_p_succ]
    have hE : (pp : K⸨X⸩) ^ (((n + 1 : ℕ) : ℤ) ^ 2 + ((d + j : ℕ) : ℤ) * (n + 1 : ℕ)) =
        pp ^ (1 + d + j) * pp ^ ((n : ℤ) ^ 2 + ((d + (j + 2) : ℕ) : ℤ) * n) := by
      rw [← zpow_natCast _ (1 + d + j), ← zpow_add₀ pp_ne_zero]; congr 1; push_cast; ring
    have h3 : (pp : K⸨X⸩) ^ ((n : ℤ) ^ 2 + ((d + (j + 3) : ℕ) : ℤ) * n) =
        pp ^ ((n : ℤ) ^ 2 + ((d + (j + 2) : ℕ) : ℤ) * n) * pp ^ n := by
      rw [← zpow_natCast _ n, ← zpow_add₀ pp_ne_zero]; congr 1; push_cast; ring
    have h4 : (pp : K⸨X⸩) ^ ((n : ℤ) ^ 2 + ((d + (j + 4) : ℕ) : ℤ) * n) =
        pp ^ ((n : ℤ) ^ 2 + ((d + (j + 2) : ℕ) : ℤ) * n) * pp ^ n * pp ^ n := by
      rw [← zpow_natCast _ n, ← zpow_add₀ pp_ne_zero, ← zpow_add₀ pp_ne_zero]
      congr 1; push_cast; ring
    rw [hE, h3, h4]
    ring
  have h0 : rk_Adt (K := K) d j 0 = rk_p d := by simp [rk_Adt, rk_p, qPochhammer_zero]
  have H'' : HasSum (fun n ↦ rk_Adt (K := K) d j (n + 1)) ((rk_p d + pp ^ (1 + d + j) *
      (rk_Ad d (j + 2) + (pp + pp ^ (d + 1)) * rk_Ad d (j + 3) + pp ^ (d + 2) * rk_Ad d (j + 4))) -
        ∑ i ∈ range 1, rk_Adt d j i) := by
    simpa [h0] using H'
  rw [rk_Ad, ((hasSum_nat_add_iff' 1).1 H'').tsum_eq]

/-- The rational functions in `q` (the subfield generated by `q`). -/
noncomputable def rk_Qq : Subfield K⸨X⸩ := Subfield.closure {(pp : K⸨X⸩)}

lemma rk_pp_mem : (pp : K⸨X⸩) ∈ rk_Qq (K := K) := Subfield.subset_closure rfl

lemma rk_p_mem (d : ℕ) : rk_p d ∈ rk_Qq (K := K) := by
  rw [rk_p, qPochhammer]
  exact prod_mem fun i _ ↦ sub_mem (one_mem _) (mul_mem (neg_mem rk_pp_mem)
    (pow_mem rk_pp_mem _))

/-- `x` is a combination of `1, A₀(0), …, A₀(3)` with coefficients in `ℚ(q)`. -/
def rk_inA (x : K⸨X⸩) : Prop :=
  ∃ c ∈ rk_Qq (K := K), ∃ c₀ ∈ rk_Qq (K := K), ∃ c₁ ∈ rk_Qq (K := K), ∃ c₂ ∈ rk_Qq (K := K),
    ∃ c₃ ∈ rk_Qq (K := K),
      x = c + c₀ * rk_Ad 0 0 + c₁ * rk_Ad 0 1 + c₂ * rk_Ad 0 2 + c₃ * rk_Ad 0 3

lemma rk_inA_add {x y : K⸨X⸩} (hx : rk_inA x) (hy : rk_inA y) : rk_inA (x + y) := by
  obtain ⟨c, hc, c₀, h₀, c₁, h₁, c₂, h₂, c₃, h₃, rfl⟩ := hx
  obtain ⟨c', hc', c₀', h₀', c₁', h₁', c₂', h₂', c₃', h₃', rfl⟩ := hy
  exact ⟨c + c', add_mem hc hc', c₀ + c₀', add_mem h₀ h₀', c₁ + c₁', add_mem h₁ h₁',
    c₂ + c₂', add_mem h₂ h₂', c₃ + c₃', add_mem h₃ h₃', by ring⟩

lemma rk_inA_mul {a x : K⸨X⸩} (ha : a ∈ rk_Qq (K := K)) (hx : rk_inA x) : rk_inA (a * x) := by
  obtain ⟨c, hc, c₀, h₀, c₁, h₁, c₂, h₂, c₃, h₃, rfl⟩ := hx
  exact ⟨a * c, mul_mem ha hc, a * c₀, mul_mem ha h₀, a * c₁, mul_mem ha h₁, a * c₂,
    mul_mem ha h₂, a * c₃, mul_mem ha h₃, by ring⟩

lemma rk_inA_sub {x y : K⸨X⸩} (hx : rk_inA x) (hy : rk_inA y) : rk_inA (x - y) := by
  have := rk_inA_add hx (rk_inA_mul (neg_mem (one_mem _)) hy)
  rwa [neg_one_mul, ← sub_eq_add_neg] at this

lemma rk_inA_const {a : K⸨X⸩} (ha : a ∈ rk_Qq (K := K)) : rk_inA a :=
  ⟨a, ha, 0, zero_mem _, 0, zero_mem _, 0, zero_mem _, 0, zero_mem _, by ring⟩

lemma rk_inA_A0 (j : ℕ) : rk_inA (rk_Ad (K := K) 0 j) := by
  induction j using Nat.strong_induction_on with
  | _ j ih =>
    match j, ih with
    | 0, _ => exact ⟨0, zero_mem _, 1, one_mem _, 0, zero_mem _, 0, zero_mem _, 0, zero_mem _,
        by ring⟩
    | 1, _ => exact ⟨0, zero_mem _, 0, zero_mem _, 1, one_mem _, 0, zero_mem _, 0, zero_mem _,
        by ring⟩
    | 2, _ => exact ⟨0, zero_mem _, 0, zero_mem _, 0, zero_mem _, 1, one_mem _, 0, zero_mem _,
        by ring⟩
    | 3, _ => exact ⟨0, zero_mem _, 0, zero_mem _, 0, zero_mem _, 0, zero_mem _, 1, one_mem _,
        by ring⟩
    | i + 4, ih =>
      have e := rk_Ad_rec (K := K) 0 i
      have hz : (pp : K⸨X⸩) ^ (1 + 0 + i) ≠ 0 := pow_ne_zero _ pp_ne_zero
      have h2 : (pp : K⸨X⸩) ^ (0 + 2) ≠ 0 := pow_ne_zero _ pp_ne_zero
      have : rk_Ad (K := K) 0 (i + 4) = ((pp ^ (0 + 2))⁻¹ * (pp ^ (1 + 0 + i))⁻¹) *
          (rk_Ad 0 i - rk_p 0) - (pp ^ (0 + 2))⁻¹ * rk_Ad 0 (i + 2) -
          ((pp ^ (0 + 2))⁻¹ * (pp + pp ^ (0 + 1))) * rk_Ad 0 (i + 3) := by
        rw [e]; field_simp; ring
      rw [this]
      have q1 : (pp ^ (0 + 2) : K⸨X⸩)⁻¹ ∈ rk_Qq (K := K) := inv_mem (pow_mem rk_pp_mem _)
      have q2 : (pp ^ (1 + 0 + i) : K⸨X⸩)⁻¹ ∈ rk_Qq (K := K) := inv_mem (pow_mem rk_pp_mem _)
      have q3 : (pp + pp ^ (0 + 1) : K⸨X⸩) ∈ rk_Qq (K := K) :=
        add_mem rk_pp_mem (pow_mem rk_pp_mem _)
      exact rk_inA_sub (rk_inA_sub (rk_inA_mul (mul_mem q1 q2)
        (rk_inA_sub (ih i (by omega)) (rk_inA_const (rk_p_mem 0))))
        (rk_inA_mul q1 (ih (i + 2) (by omega))))
        (rk_inA_mul (mul_mem q1 q3) (ih (i + 3) (by omega)))

lemma rk_inA_Ad (d : ℕ) : ∀ j : ℕ, rk_inA (rk_Ad (K := K) d j) := by
  induction d with
  | zero => exact rk_inA_A0
  | succ d ih =>
    intro j
    rw [rk_Ad_succ]
    exact rk_inA_add (ih _) (rk_inA_mul (pow_mem rk_pp_mem _) (ih _))

lemma rk_P176_d1152 : rk_GG (K := K) 0 0 = pp * rk_GG 1 1 + 2 * pp ^ 2 * rk_GG 1 2 +
    pp ^ 3 * rk_GG 2 2 + 2 * rk_Ψ 0 - 1 := by
  rw [rk_P176b]
  norm_num
  rw [rk_GG_swap 2 1]
  ring

/-- **Lemma P176** (v182), relations in the class of d1152, `𝔊(d, e) = Σ_{m,n≥0}
q^{m²−mn+n²+(dm+en)/2}(−q)_m(−q)_n`, `Ψ(e) = Σ_n q^{n²+en/2}(−q)_n`:
(a) `𝔊(d, e) = Ψ(e) + q^{1+d/2}·𝔊(d + 4, e − 2) + q^{2+d/2}·𝔊(d + 6, e − 2)`;
(b) `𝔊(d, e) = Ψ(d) + Ψ(e) − 1 + q^{1+(d+e)/2}·(𝔊(d+2, e+2) + q𝔊(d+4, e+2) + q𝔊(d+2, e+4) +
q²𝔊(d+4, e+4))`, and `d1152 = q·d1244 + 2q²·d1269 + q³·d1329 + 2Ψ(0) − 1`;
(c) `Ψ(e) = 1 + q^{1+e/2}Ψ(e + 4) + q^{2+e/2}Ψ(e + 6)`;
(d) `𝔊(0, 0) = S₀ + 2Σ_{d≥1} q^{d²}S_d`, `A_{d+1}(j) = A_d(j + 1) + q^{d+1}A_d(j + 2)`,
`A_d(j) = (−q)_d + q^{1+d+j}(A_d(j + 2) + (q + q^{d+1})A_d(j + 3) + q^{d+2}A_d(j + 4))`, and every
`A_d(j)` (so every `S_d = A_d(0)`) is a combination of `1, A₀(0), …, A₀(3)` with coefficients in
`ℚ(q)`.

Scope: in `K((q))`, `K` any field; the even indices are written by their halves:
`rk_GG d e = 𝔊(2d, 2e)`, `rk_Ψ e = Ψ(2e)` for all integers `d, e`; `A_d(j) = rk_Ad d j` for
`d, j ≥ 0`; `ℚ(q)` is the subfield generated by `q` (`rk_Qq`, the rational functions in `q`
over the prime field).

[formalises: v182 Lemma P176] -/
theorem lemmaP176 :
    (∀ d e : ℤ, rk_GG (K := K) d e =
      rk_Ψ e + pp ^ (1 + d) * rk_GG (d + 2) (e - 1) + pp ^ (2 + d) * rk_GG (d + 3) (e - 1)) ∧
    (∀ d e : ℤ, rk_GG (K := K) d e = rk_Ψ d + rk_Ψ e - 1 + pp ^ (1 + d + e) *
      (rk_GG (d + 1) (e + 1) + pp * rk_GG (d + 2) (e + 1) + pp * rk_GG (d + 1) (e + 2) +
        pp ^ 2 * rk_GG (d + 2) (e + 2))) ∧
    rk_GG (K := K) 0 0 = pp * rk_GG 1 1 + 2 * pp ^ 2 * rk_GG 1 2 + pp ^ 3 * rk_GG 2 2 +
      2 * rk_Ψ 0 - 1 ∧
    (∀ e : ℤ, rk_Ψ (K := K) e = 1 + pp ^ (1 + e) * rk_Ψ (e + 2) + pp ^ (2 + e) * rk_Ψ (e + 3)) ∧
    rk_GG (K := K) 0 0 =
      rk_Ad 0 0 + 2 * ∑' d : ℕ, (pp : K⸨X⸩) ^ ((d + 1) ^ 2) * rk_Ad (d + 1) 0 ∧
    (∀ d j : ℕ, rk_Ad (K := K) (d + 1) j = rk_Ad d (j + 1) + pp ^ (d + 1) * rk_Ad d (j + 2)) ∧
    (∀ d j : ℕ, rk_Ad (K := K) d j = rk_p d + pp ^ (1 + d + j) *
      (rk_Ad d (j + 2) + (pp + pp ^ (d + 1)) * rk_Ad d (j + 3) +
        pp ^ (d + 2) * rk_Ad d (j + 4))) ∧
    (∀ d j : ℕ, rk_inA (rk_Ad (K := K) d j)) :=
  ⟨rk_P176a, rk_P176b, rk_P176_d1152, rk_P176c, rk_P176d_diag, rk_Ad_succ, rk_Ad_rec,
    fun d j ↦ rk_inA_Ad d j⟩

end MockTheta.RK
