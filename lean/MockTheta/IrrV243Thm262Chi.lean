module

public import MockTheta.IrrV243ChiDiv
public import MockTheta.IrrV243EisAbs
public import MockTheta.IrrV243Thm262
import Mathlib.Tactic

/-!
# v243 Theorem 262 for `χ` and `ρ`: `μ ≤ 168/53` at `q = ±1/b`

`χ(q) = (1 + ω) − ω F_{−ωq}(−ω²q; q)` and `(1 − ωq) ρ(q) = F_{ωq³}(ω²q; q²)`
(`IrrV243SeriesChi.lean`). The approximants `B_{M,k}`, `A_{M,k}` of Lemma P328 (b) over `ℤ[ω₃]`
(`k = M + 1` for `χ`, `δ = 1`; `k = M` for `ρ`, `δ = 2`) have degree `D` with `D/M² → 5δ/2` and
remainder of size `|q|^E` with `E/M² → 7δ/2`; the divisors `g^{(χ)}`, `g^{(ρ)}`
(`IrrV243ChiDiv.lean`) have `deg/M² → 5δ/48`. The assembly over `ℤ[ω₃]`, `irr_of_pade_eis`
(Lemma P328 (a1)), gives `μ ≤ 1 + (5/2 − 5/48)/(1 + 5/48) = 168/53` for both, at every integer
`b` with `|b| ≥ 2`.
-/

@[expose] public section

open Finset Polynomial Filter Topology Real

namespace MockTheta.V243

open MockTheta.V239

lemma tc243_log_le {M : ℕ} {y : ℝ} (h : y ≤ 16 * M * (1 + Real.log M)) :
    y ≤ 576 * M * (1 + Real.log M) := by
  rcases Nat.eq_zero_or_pos M with rfl | hM
  · simpa using h
  have : 0 ≤ Real.log M := Real.log_nonneg (by exact_mod_cast hM)
  have : (0 : ℝ) ≤ M := by positivity
  nlinarith

lemma tc243_ev_Bχ (x : ℂ) (M : ℕ) :
    ea243_ev x (tc243_Bχ M) = BF x (-crit243_ω) (-crit243_ω ^ 2 * x) M (M + 1) ∧
      ea243_ev x (tc243_Aχ M) = AF x (-crit243_ω) (-crit243_ω ^ 2 * x) M (M + 1) := by
  constructor
  · rw [ea243_ev, ← coe_eval₂RingHom, tc243_Bχ, map_BF]; simp [eval₂_pow]
  · rw [ea243_ev, ← coe_eval₂RingHom, tc243_Aχ, map_AF]; simp [eval₂_pow]

lemma tc243_ev_Bρ (x : ℂ) (M : ℕ) :
    ea243_ev x (tc243_Bρ M) = BF (x ^ 2) (crit243_ω * x) (crit243_ω ^ 2 * x) M M ∧
      ea243_ev x (tc243_Aρ M) = AF (x ^ 2) (crit243_ω * x) (crit243_ω ^ 2 * x) M M := by
  constructor
  · rw [ea243_ev, ← coe_eval₂RingHom, tc243_Bρ, map_BF]; simp [eval₂_pow]
  · rw [ea243_ev, ← coe_eval₂RingHom, tc243_Aρ, map_AF]; simp [eval₂_pow]

lemma tc243_ω_mem : crit243_ω ∈ crit243_Zω := tc243_ωS.2

lemma tc243_sub_ω_ne (b : ℤ) : (b : ℂ) - crit243_ω ≠ 0 := by
  intro h
  have := congrArg Complex.im h
  simp [crit243_ω] at this

/-- **v243 Theorem 262** for `χ` and `ρ`: for every integer `b` with `|b| ≥ 2`, `χ(1/b)` and
`ρ(1/b)` are irrational with irrationality exponent at most `168/53`.
[formalises: v243 Theorem 262 (χ and ρ)] -/
theorem theorem262_χ_ρ {b : ℤ} (hb : 2 ≤ |b|) :
    (Irrational (mtχ (b : ℝ)⁻¹) ∧ IrrExpLe (mtχ (b : ℝ)⁻¹) (168 / 53)) ∧
    (Irrational (mtρ (b : ℝ)⁻¹) ∧ IrrExpLe (mtρ (b : ℝ)⁻¹) (168 / 53)) := by
  have hb0 : b ≠ 0 := by rintro rfl; simp at hb
  have hbR : (2 : ℝ) ≤ |(b : ℝ)| := by rw [← Int.cast_abs]; exact_mod_cast hb
  have hbC : (b : ℂ) ≠ 0 := by exact_mod_cast hb0
  set x : ℂ := (b : ℂ)⁻¹ with hxdef
  set r : ℝ := ‖x‖ with hrdef
  have hrr : r = |(b : ℝ)|⁻¹ := by
    rw [hrdef, hxdef, norm_inv, Complex.norm_intCast]
  have hr : r ≤ 1 / 2 := by rw [hrr, one_div]; exact inv_anti₀ (by norm_num) hbR
  have hr0 : 0 < r := by rw [hrr]; exact inv_pos.2 (by linarith)
  have hxr : |(b : ℝ)⁻¹| ≤ 1 / 2 := by rw [abs_inv]; rw [hrr] at hr; exact hr
  have hxc : Complex.ofReal (b : ℝ)⁻¹ = x := by rw [hxdef]; push_cast; rfl
  have hω1 : ‖crit243_ω‖ = 1 := fc243_norm_ω
  have hK : (1 : ℝ) ≤ 576 := by norm_num
  constructor
  · -- `χ`: `δ = 1`, `Q = q`, `a = −ω`, `z₀ = −ω²q`, `k = M + 1`
    have hc : ‖-crit243_ω * x‖ ≤ 1 / 2 := by rw [norm_mul, norm_neg, hω1, one_mul]; exact hr
    have hQ : ‖x‖ ≤ 1 / 2 := hr
    have hzn : ‖-crit243_ω ^ 2 * x‖ = r := by
      rw [norm_mul, norm_neg, norm_pow, hω1, one_pow, one_mul]
    have hz : ‖-crit243_ω ^ 2 * x‖ ≤ 1 / 2 := by rw [hzn]; exact hr
    set ξ : ℂ := Fs x (-crit243_ω * x) (-crit243_ω ^ 2 * x)
    have hξ : ∀ M, ea243_ev x (tc243_Bχ M) * ξ - ea243_ev x (tc243_Aχ M) =
        WF (-crit243_ω) (M + 1) * RF x (-crit243_ω * x) M (x ^ (M + 1) * (-crit243_ω ^ 2 * x)) := by
      intro M
      rw [(tc243_ev_Bχ x M).1, (tc243_ev_Bχ x M).2]
      exact BF_Fs_sub_AF hc hQ hz M (M + 1)
    have hW : ∀ M, 1 ≤ M → r ^ EF 1 M (M + 1) / 96 ≤
        ‖WF (-crit243_ω) (M + 1) * RF x (-crit243_ω * x) M (x ^ (M + 1) * (-crit243_ω ^ 2 * x))‖ ∧
        ‖WF (-crit243_ω) (M + 1) * RF x (-crit243_ω * x) M (x ^ (M + 1) * (-crit243_ω ^ 2 * x))‖ ≤
          96 * r ^ EF 1 M (M + 1) := fun M hM ↦
      WF_RF_bounds hr0 hr le_rfl (by rw [pow_one]) (by rw [norm_neg, hω1, pow_zero]) hzn hM
        (by omega)
    have h := irr_of_pade_eis hb (ξ := ξ) tc243_Aχ tc243_Bχ gχ (fun M ↦ DegF 1 M (M + 1))
      (fun M ↦ EF 1 M (M + 1)) hK gχ_monic (fun M ↦ (gχ_dvd_BA M).2)
      (fun M ↦ (gχ_dvd_BA M).1)
      (fun M ↦ (natDegree_BF_AF_le (-tc243_ωS) (-tc243_ωS ^ 2) le_rfl M (M + 1)).2)
      (fun M ↦ (natDegree_BF_AF_le (-tc243_ωS) (-tc243_ωS ^ 2) le_rfl M (M + 1)).1)
      (fun M _ ↦ by rw [(tc243_ev_Bχ x M).1]; exact norm_BF_le hc hQ hz M (M + 1))
      (fun M hM ↦ by
        rw [hξ]
        exact (div_le_div_of_nonneg_left (by positivity) (by norm_num) (by norm_num)).trans
          (hW M hM).1)
      (fun M hM ↦ by
        rw [hξ]
        exact (hW M hM).2.trans (by gcongr; norm_num))
      (fun M ↦ ⟨(abs_log_gχ_le hxr M).1, tc243_log_le (abs_log_gχ_le hxr M).2⟩)
      ((t262_tendsto_quad (5 / 2) (15 / 2) 2).congr fun M ↦ by rw [t262_DegF_cast])
      ((t262_tendsto_quad (7 / 2) (11 / 2) 2).congr fun M ↦ by rw [t262_EF_cast])
      tendsto_gχ (by norm_num) (by norm_num)
      (a₁ := 1 + crit243_ω) (a₂ := -crit243_ω) (d₀ := 1)
      (add_mem (one_mem _) tc243_ω_mem) (neg_mem tc243_ω_mem) (one_mem _)
      (neg_ne_zero.2 (by rw [← norm_ne_zero_iff, hω1]; norm_num)) one_ne_zero
      (ξ' := mtχ (b : ℝ)⁻¹)
      (by
        rw [mtχ_eq hxr, hxc]
        simp only [ξ, div_one]
        rw [show -(x * crit243_ω) = -crit243_ω * x by ring,
          show -(x * crit243_ω ^ 2) = -crit243_ω ^ 2 * x by ring]
        ring)
    rwa [show (1 : ℝ) + (5 / 2 - 5 / 48) / (7 / 2 - 5 / 2 + 5 / 48) = 168 / 53 by norm_num] at h
  · -- `ρ`: `δ = 2`, `Q = q²`, `a = ωq`, `z₀ = ω²q`, `k = M`
    have han : ‖crit243_ω * x‖ = r := by rw [norm_mul, hω1, one_mul]
    have hQn : ‖x ^ 2‖ = r ^ 2 := by rw [norm_pow]
    have hzn : ‖crit243_ω ^ 2 * x‖ = r := by rw [norm_mul, norm_pow, hω1, one_pow, one_mul]
    have hc : ‖crit243_ω * x * x ^ 2‖ ≤ 1 / 2 := by
      rw [norm_mul, han, hQn]
      have : r ^ 2 ≤ 1 := by nlinarith
      nlinarith
    have hQ : ‖x ^ 2‖ ≤ 1 / 2 := by rw [hQn]; nlinarith
    have hz : ‖crit243_ω ^ 2 * x‖ ≤ 1 / 2 := by rw [hzn]; exact hr
    set ξ : ℂ := Fs (x ^ 2) (crit243_ω * x * x ^ 2) (crit243_ω ^ 2 * x)
    have hξ : ∀ M, ea243_ev x (tc243_Bρ M) * ξ - ea243_ev x (tc243_Aρ M) =
        WF (crit243_ω * x) M * RF (x ^ 2) (crit243_ω * x * x ^ 2) M
          ((x ^ 2) ^ M * (crit243_ω ^ 2 * x)) := by
      intro M
      rw [(tc243_ev_Bρ x M).1, (tc243_ev_Bρ x M).2]
      exact BF_Fs_sub_AF hc hQ hz M M
    have hW : ∀ M, 1 ≤ M → r ^ EF 2 M M / 96 ≤
        ‖WF (crit243_ω * x) M * RF (x ^ 2) (crit243_ω * x * x ^ 2) M
          ((x ^ 2) ^ M * (crit243_ω ^ 2 * x))‖ ∧
        ‖WF (crit243_ω * x) M * RF (x ^ 2) (crit243_ω * x * x ^ 2) M
          ((x ^ 2) ^ M * (crit243_ω ^ 2 * x))‖ ≤ 96 * r ^ EF 2 M M := fun M hM ↦
      WF_RF_bounds hr0 hr (by norm_num) hQn (by rw [han]; norm_num) hzn hM (by omega)
    have hbmem : ((b : ℂ)) ∈ crit243_Zω := intCast_mem _ b
    have h := irr_of_pade_eis hb (ξ := ξ) tc243_Aρ tc243_Bρ gρ (fun M ↦ DegF 2 M M)
      (fun M ↦ EF 2 M M) hK gρ_monic (fun M ↦ (gρ_dvd_BA M).2) (fun M ↦ (gρ_dvd_BA M).1)
      (fun M ↦ (natDegree_BF_AF_le tc243_ωS (tc243_ωS ^ 2) (by norm_num) M M).2)
      (fun M ↦ (natDegree_BF_AF_le tc243_ωS (tc243_ωS ^ 2) (by norm_num) M M).1)
      (fun M _ ↦ by rw [(tc243_ev_Bρ x M).1]; exact norm_BF_le hc hQ hz M M)
      (fun M hM ↦ by
        rw [hξ]
        exact (div_le_div_of_nonneg_left (by positivity) (by norm_num) (by norm_num)).trans
          (hW M hM).1)
      (fun M hM ↦ by
        rw [hξ]
        exact (hW M hM).2.trans (by gcongr; norm_num))
      (fun M ↦ ⟨(abs_log_gρ_le hxr M).1, tc243_log_le (abs_log_gρ_le hxr M).2⟩)
      ((tendsto_DegF 2).congr fun M ↦ by norm_num)
      ((tendsto_EF (δ := 2) (by norm_num)).congr fun M ↦ by norm_num)
      tendsto_gρ (by norm_num) (by norm_num)
      (a₁ := 0) (a₂ := b) (d₀ := b - crit243_ω)
      (zero_mem _) hbmem (sub_mem hbmem tc243_ω_mem) hbC (tc243_sub_ω_ne b)
      (ξ' := mtρ (b : ℝ)⁻¹)
      (by
        have e := mtρ_eq hxr
        rw [hxc] at e
        have hne : 1 - x * crit243_ω ≠ 0 := by
          rw [hxdef, show 1 - (b : ℂ)⁻¹ * crit243_ω = ((b : ℂ) - crit243_ω) / b by
            field_simp]
          exact div_ne_zero (tc243_sub_ω_ne b) hbC
        have hξe : ξ = Fs (x ^ 2) (x ^ 3 * crit243_ω) (x * crit243_ω ^ 2) := by
          simp only [ξ]; congr 1 <;> ring
        rw [hξe, ← e, zero_div, zero_add]
        have hd := tc243_sub_ω_ne b
        rw [hxdef]
        field_simp)
    rwa [show (1 : ℝ) + (5 * ((2 : ℕ) : ℝ) / 2 - 5 / 24) /
      (7 * ((2 : ℕ) : ℝ) / 2 - 5 * ((2 : ℕ) : ℝ) / 2 + 5 / 24) = 168 / 53 by norm_num] at h

end MockTheta.V243
