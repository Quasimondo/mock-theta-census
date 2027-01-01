module

public import MockTheta.IrrV243Real
public import MockTheta.IrrV243Deg
public import MockTheta.IrrAbstract
import Mathlib.Tactic

/-!
# v243 Theorem 262 for `f` and `ω`: `μ ≤ 3` at `q = ±1/b`

`f(q) = 2 − F_{−q}(−q; q)` and `(1 − q) ω(q) = F_{q³}(q; q²)` (`IrrV243Series.lean`). The
approximants `B_{M,k}`, `A_{M,k}` of Lemma P328 (b) (`IrrV243Deg.lean`, `IrrV243Real.lean`) have
degree `D` with `D/M² → 5δ/2` and remainder of size `|q|^E` with `E/M² → 7δ/2`; the window
divisors `g^{(f)}`, `g^{(ω)}` have `deg/M² → c₀ δ` with `c₀ = 1/6`. The assembly
`irr_of_pade_abs` gives `μ ≤ 1 + (5/2 − 1/6)/(1 + 1/6) = 3` for `f` (`δ = 1`, with `k = M + 1`)
and `μ ≤ 1 + (5 − 1/3)/(2 + 1/3) = 3` for `ω` (`δ = 2`, `k = M`), for every integer `b` with
`|b| ≥ 2`.
-/

@[expose] public section

open Finset Polynomial Filter Topology Real

namespace MockTheta.V243

open MockTheta.V239

/-- `(α M² + β M + γ)/M² → α`. -/
lemma t262_tendsto_quad (α β γ : ℝ) :
    Tendsto (fun M : ℕ ↦ (α * (M : ℝ) ^ 2 + β * M + γ) / (M : ℝ) ^ 2) atTop (𝓝 α) := by
  have hs : Tendsto (fun M : ℕ ↦ (M : ℝ)⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop
  have h := ((tendsto_const_nhds (x := α)).add (hs.const_mul β)).add ((hs.pow 2).const_mul γ)
  simp only [mul_zero, add_zero, zero_pow two_ne_zero] at h
  refine h.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with M hM
  have : (M : ℝ) ≠ 0 := by exact_mod_cast hM.ne'
  field_simp

lemma t262_DegF_cast (M : ℕ) :
    (DegF 1 M (M + 1) : ℝ) = 5 / 2 * (M : ℝ) ^ 2 + 15 / 2 * M + 2 := by
  have hc : ((M + 1).choose 2 : ℝ) = (M + 1) * M / 2 := by
    rw [Nat.cast_choose_two]; push_cast; ring
  simp only [DegF, show M + 1 - M = 1 by omega]
  push_cast
  rw [hc]; ring

lemma t262_EF_cast (M : ℕ) :
    (EF 1 M (M + 1) : ℝ) = 7 / 2 * (M : ℝ) ^ 2 + 11 / 2 * M + 2 := by
  have hc : (M.choose 2 : ℝ) = M * (M - 1) / 2 := Nat.cast_choose_two ℝ M
  simp only [EF]
  push_cast
  rw [hc]; ring

/-- `|log |g(x)|| ≤ 8M(1 + log M)` implies the bound with the constant `576`. -/
lemma t262_log_le {M : ℕ} {y : ℝ} (h : y ≤ 8 * M * (1 + Real.log M)) :
    y ≤ 576 * M * (1 + Real.log M) := by
  rcases Nat.eq_zero_or_pos M with rfl | hM
  · simpa using h
  have : 0 ≤ Real.log M := Real.log_nonneg (by exact_mod_cast hM)
  have : (0 : ℝ) ≤ M := by positivity
  nlinarith

/-- **v243 Theorem 262** for `f` and `ω`: for every integer `b` with `|b| ≥ 2`, `f(1/b)` and
`ω(1/b)` are irrational with irrationality exponent at most `3`.
[formalises: v243 Theorem 262 (f and ω)] -/
theorem theorem262_f_ω {b : ℤ} (hb : 2 ≤ |b|) :
    (Irrational (mtf (b : ℝ)⁻¹) ∧ IrrExpLe (mtf (b : ℝ)⁻¹) 3) ∧
    (Irrational (mtω (b : ℝ)⁻¹) ∧ IrrExpLe (mtω (b : ℝ)⁻¹) 3) := by
  have hb0 : b ≠ 0 := by rintro rfl; simp at hb
  have hbR : (2 : ℝ) ≤ |(b : ℝ)| := by rw [← Int.cast_abs]; exact_mod_cast hb
  set x : ℝ := (b : ℝ)⁻¹ with hxdef
  set r : ℝ := |x| with hrdef
  have hr : r ≤ 1 / 2 := by
    rw [hrdef, hxdef, abs_inv, one_div]; exact inv_anti₀ (by norm_num) hbR
  have hr0 : 0 < r := abs_pos.2 (inv_ne_zero (by exact_mod_cast hb0))
  have hxn : ‖x‖ = r := Real.norm_eq_abs x
  have hx2 : |x| ≤ 1 / 2 := hr
  have hK : (1 : ℝ) ≤ 576 := by norm_num
  constructor
  · -- `f`: `δ = 1`, `Q = q`, `a = −1`, `z₀ = −q`, `k = M + 1`
    have hξ : ∀ M, (BF (X : ℤ[X]) (-1) (-X) M (M + 1)).eval₂ (Int.castRingHom ℝ) x *
        Fs x (-x) (-x) - (AF (X : ℤ[X]) (-1) (-X) M (M + 1)).eval₂ (Int.castRingHom ℝ) x =
        WF (-1) (M + 1) * RF x (-1 * x) M (x ^ (M + 1) * -x) := by
      intro M
      obtain ⟨e1, e2⟩ := eval_BF_AF_f x M (M + 1)
      rw [e1, e2, ← BF_Fs_sub_AF (by rw [norm_mul, norm_neg, norm_one, one_mul, hxn]; exact hr)
        (by rw [hxn]; exact hr) (by rw [norm_neg, hxn]; exact hr) M (M + 1)]
      simp
    have hW : ∀ M, 1 ≤ M → r ^ EF 1 M (M + 1) / 96 ≤
        ‖WF (-1 : ℝ) (M + 1) * RF x (-1 * x) M (x ^ (M + 1) * -x)‖ ∧
        ‖WF (-1 : ℝ) (M + 1) * RF x (-1 * x) M (x ^ (M + 1) * -x)‖ ≤
          96 * r ^ EF 1 M (M + 1) := fun M hM ↦
      WF_RF_bounds hr0 hr le_rfl (by rw [pow_one, hxn])
        (by rw [norm_neg, norm_one, pow_zero]) (by rw [norm_neg, hxn]) hM (by omega)
    have h := irr_of_pade_abs hb (ξ := Fs x (-x) (-x))
      (fun M ↦ AF (X : ℤ[X]) (-1) (-X) M (M + 1)) (fun M ↦ BF (X : ℤ[X]) (-1) (-X) M (M + 1))
      gF (fun M ↦ DegF 1 M (M + 1)) (fun M ↦ EF 1 M (M + 1)) hK gF_monic
      (fun M ↦ (gF_dvd_BF_AF _ M _).2) (fun M ↦ (gF_dvd_BF_AF _ M _).1)
      (fun M ↦ (natDegree_BF_AF_f M _).2) (fun M ↦ (natDegree_BF_AF_f M _).1)
      (fun M _ ↦ by
        rw [(eval_BF_AF_f x M (M + 1)).1, ← Real.norm_eq_abs]
        exact norm_BF_le (by rw [norm_mul, norm_neg, norm_one, one_mul, hxn]; exact hr)
          (by rw [hxn]; exact hr) (by rw [norm_neg, hxn]; exact hr) M (M + 1))
      (fun M hM ↦ by
        rw [hξ, ← hxdef, ← hrdef, ← Real.norm_eq_abs]
        exact (div_le_div_of_nonneg_left (by positivity) (by norm_num) (by norm_num)).trans
          (hW M hM).1)
      (fun M hM ↦ by
        rw [hξ, ← hxdef, ← hrdef, ← Real.norm_eq_abs]
        exact (hW M hM).2.trans (by gcongr; norm_num))
      (fun M ↦ ⟨(abs_log_gF_le hx2 M).1, t262_log_le (abs_log_gF_le hx2 M).2⟩)
      ((t262_tendsto_quad (5 / 2) (15 / 2) 2).congr fun M ↦ by rw [t262_DegF_cast])
      ((t262_tendsto_quad (7 / 2) (11 / 2) 2).congr fun M ↦ by rw [t262_EF_cast])
      tendsto_gF (by norm_num) (by norm_num) (ξ' := mtf x) 1 (-1) 2 one_ne_zero (by norm_num)
      (by rw [mtf_eq hx2]; push_cast; ring)
    rwa [show (1 : ℝ) + (5 / 2 - 1 / 6) / (7 / 2 - 5 / 2 + 1 / 6) = 3 by norm_num] at h
  · -- `ω`: `δ = 2`, `Q = q²`, `a = q`, `z₀ = q`, `k = M`
    have hx3 : ‖x * x ^ 2‖ ≤ 1 / 2 := by
      rw [norm_mul, norm_pow, hxn]
      have : r ^ 2 ≤ 1 := by nlinarith
      nlinarith
    have hQ : ‖x ^ 2‖ ≤ 1 / 2 := by rw [norm_pow, hxn]; nlinarith
    have hξ : ∀ M, (BF ((X : ℤ[X]) ^ 2) X X M M).eval₂ (Int.castRingHom ℝ) x *
        Fs (x ^ 2) (x ^ 3) x - (AF ((X : ℤ[X]) ^ 2) X X M M).eval₂ (Int.castRingHom ℝ) x =
        WF x M * RF (x ^ 2) (x * x ^ 2) M ((x ^ 2) ^ M * x) := by
      intro M
      obtain ⟨e1, e2⟩ := eval_BF_AF_w x M M
      rw [e1, e2, ← BF_Fs_sub_AF hx3 hQ (by rw [hxn]; exact hr) M M, show x * x ^ 2 = x ^ 3 by ring]
    have hW : ∀ M, 1 ≤ M →
        r ^ EF 2 M M / 96 ≤ ‖WF x M * RF (x ^ 2) (x * x ^ 2) M ((x ^ 2) ^ M * x)‖ ∧
        ‖WF x M * RF (x ^ 2) (x * x ^ 2) M ((x ^ 2) ^ M * x)‖ ≤ 96 * r ^ EF 2 M M :=
      fun M hM ↦ WF_RF_bounds hr0 hr (by norm_num) (by rw [norm_pow, hxn])
        (by rw [hxn]; norm_num) hxn hM (by omega)
    have hu : b - 1 ≠ 0 := by
      intro h; rw [show b = 1 by omega] at hb; norm_num at hb
    have h := irr_of_pade_abs hb (ξ := Fs (x ^ 2) (x ^ 3) x)
      (fun M ↦ AF ((X : ℤ[X]) ^ 2) X X M M) (fun M ↦ BF ((X : ℤ[X]) ^ 2) X X M M)
      gZp (fun M ↦ DegF 2 M M) (fun M ↦ EF 2 M M) hK gZp_monic
      (fun M ↦ (gZp_dvd_BF_AF _ M _).2) (fun M ↦ (gZp_dvd_BF_AF _ M _).1)
      (fun M ↦ (natDegree_BF_AF_w M _).2) (fun M ↦ (natDegree_BF_AF_w M _).1)
      (fun M _ ↦ by
        rw [(eval_BF_AF_w x M M).1, ← Real.norm_eq_abs]
        exact norm_BF_le hx3 hQ (by rw [hxn]; exact hr) M M)
      (fun M hM ↦ by
        rw [hξ, ← hxdef, ← hrdef, ← Real.norm_eq_abs]
        exact (div_le_div_of_nonneg_left (by positivity) (by norm_num) (by norm_num)).trans
          (hW M hM).1)
      (fun M hM ↦ by
        rw [hξ, ← hxdef, ← hrdef, ← Real.norm_eq_abs]
        exact (hW M hM).2.trans (by gcongr; norm_num))
      (fun M ↦ ⟨(abs_log_gZp_le hx2 M).1, t262_log_le (abs_log_gZp_le hx2 M).2⟩)
      ((tendsto_DegF 2).congr fun M ↦ by norm_num)
      ((tendsto_EF (δ := 2) (by norm_num)).congr fun M ↦ by norm_num)
      tendsto_gZp (by norm_num) (by norm_num) (ξ' := mtω x) (b - 1) b 0 hu hb0
      (by
        have e := mtω_eq hx2
        have hb' : (b : ℝ) ≠ 0 := by exact_mod_cast hb0
        rw [← e, hxdef]; push_cast; field_simp; ring)
    rwa [show (1 : ℝ) + (5 * ((2 : ℕ) : ℝ) / 2 - 1 / 3) /
      (7 * ((2 : ℕ) : ℝ) / 2 - 5 * ((2 : ℕ) : ℝ) / 2 + 1 / 3) = 3 by norm_num] at h

end MockTheta.V243
