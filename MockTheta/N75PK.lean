module

public import MockTheta.N75MT182f
public import MockTheta.N75EP173
public import MockTheta.N74AC34
public import MockTheta.N75JP172
import Mathlib.Tactic

/-!
# v178 Theorem 182: the value at `−1` and the bound `S ≤ −π²/6` for `α = 1`

`n75_p_lam_neg_one`: at `ζ = −1`, `λ_{4m}/Λ₀ = φ^{−m}` and `λ_{4m+2}/Λ₀ = −φ^{1−m}` for every
integer `m`. `n75_p_Li2_half`: `Li₂(½) = π²/12 − (log 2)²/2`. `n75_p_A_sub_le`:
`A(V) − V²/2 ≤ π²/12`. With these the remaining clauses of Theorem 182 of v178.
-/

@[expose] public section

open Complex Finset Filter Topology
open scoped Real

noncomputable section

namespace MockTheta.N75

open QSeries.Analytic MockTheta.N55 MockTheta.N57 MockTheta.N69 MockTheta.N74 MockTheta.V189

/-! ### `λ` at `ζ = −1` -/

lemma n75_p_gold_facts :
    (Real.goldenRatio : ℂ) ≠ 0 ∧ (Real.goldenRatio : ℂ) - 1 = (Real.goldenRatio : ℂ)⁻¹ ∧
      (Real.goldenRatio : ℂ) ^ 2 = (Real.goldenRatio : ℂ) + 1 := by
  refine ⟨by exact_mod_cast Real.goldenRatio_pos.ne', ?_, by exact_mod_cast Real.goldenRatio_sq⟩
  have := n57b_inv_gold
  have h : ((Real.goldenRatio⁻¹ : ℝ) : ℂ) = (Real.goldenRatio : ℂ) - 1 := by
    rw [this]; push_cast; ring
  rw [← h]; push_cast; ring

/-- `λ_{4m} = φ^{−m}Λ₀` and `λ_{4m+2} = −φ^{1−m}Λ₀` at `ζ = −1` (`λ_{2k} = n74_a_lam 1 (−1) k`). -/
theorem n75_p_lam_neg_one (m : ℤ) :
    n74_a_lam 1 (-1) (2 * m) = (Real.goldenRatio : ℂ) ^ (-m) * n74_a_Lam 1 (-1) 0 ∧
    n74_a_lam 1 (-1) (2 * m + 1) =
      -((Real.goldenRatio : ℂ) ^ (1 - m) * n74_a_Lam 1 (-1) 0) := by
  obtain ⟨hφ0, hφi, hφ2⟩ := n75_p_gold_facts
  set φ : ℂ := (Real.goldenRatio : ℂ)
  set L := n74_a_Lam 1 (-1) 0
  have hrec := n75_j_lam_rec n74_a_neg_one_prim one_pos
  have hφφ : φ * φ⁻¹ = 1 := mul_inv_cancel₀ hφ0
  have hz : ∀ a m : ℤ, φ ^ (a + -m) = φ ^ a * φ ^ (-m) := fun a m ↦ zpow_add₀ hφ0 a (-m)
  -- the step up
  have up : ∀ m : ℤ, (n74_a_lam 1 (-1) (2 * m) = φ ^ (-m) * L ∧
      n74_a_lam 1 (-1) (2 * m + 1) = -(φ ^ (1 - m) * L)) →
      (n74_a_lam 1 (-1) (2 * (m + 1)) = φ ^ (-(m + 1)) * L ∧
      n74_a_lam 1 (-1) (2 * (m + 1) + 1) = -(φ ^ (1 - (m + 1)) * L)) := by
    intro m ⟨h0, h1⟩
    have r0 := hrec (2 * m)
    have r1 := hrec (2 * m + 1)
    rw [show 2 * m + 1 + 1 = 2 * (m + 1) by ring, show 2 * m + 1 + 2 = 2 * (m + 1) + 1 by ring]
      at r1
    rw [show 2 * m + 2 = 2 * (m + 1) by ring] at r0
    rw [Odd.neg_one_zpow ⟨m, by ring⟩] at r0
    rw [Even.neg_one_zpow ⟨m + 1, by ring⟩] at r1
    have e1 : φ ^ (1 - m) = φ * φ ^ (-m) := by rw [show 1 - m = 1 + -m by ring, hz, zpow_one]
    have e2 : φ ^ (-(m + 1)) = φ⁻¹ * φ ^ (-m) := by
      rw [show -(m + 1) = -1 + -m by ring, hz, zpow_neg_one]
    have e3 : φ ^ (1 - (m + 1)) = φ ^ (-m) := by congr 1; ring
    rw [h0, h1, e1] at r0
    rw [e2, e3]
    have hA : n74_a_lam 1 (-1) (2 * (m + 1)) = φ⁻¹ * φ ^ (-m) * L := by
      rw [← hφi]; linear_combination r0
    refine ⟨hA, ?_⟩
    rw [h1, hA, e1] at r1
    linear_combination -r1 - (φ ^ (-m) * L) * hφi
  -- the step down
  have down : ∀ m : ℤ, (n74_a_lam 1 (-1) (2 * m) = φ ^ (-m) * L ∧
      n74_a_lam 1 (-1) (2 * m + 1) = -(φ ^ (1 - m) * L)) →
      (n74_a_lam 1 (-1) (2 * (m - 1)) = φ ^ (-(m - 1)) * L ∧
      n74_a_lam 1 (-1) (2 * (m - 1) + 1) = -(φ ^ (1 - (m - 1)) * L)) := by
    intro m ⟨h0, h1⟩
    have r0 := hrec (2 * m - 1)
    have r1 := hrec (2 * m - 2)
    rw [show 2 * m - 1 + 1 = 2 * m by ring, show 2 * m - 1 + 2 = 2 * m + 1 by ring,
      show 2 * m - 1 = 2 * (m - 1) + 1 by ring] at r0
    rw [show 2 * m - 2 + 1 = 2 * (m - 1) + 1 by ring, show 2 * m - 2 + 2 = 2 * m by ring,
      show 2 * m - 2 = 2 * (m - 1) by ring] at r1
    rw [Even.neg_one_zpow ⟨m, by ring⟩] at r0
    rw [Odd.neg_one_zpow ⟨m - 1, by ring⟩] at r1
    have e1 : φ ^ (1 - m) = φ * φ ^ (-m) := by rw [show 1 - m = 1 + -m by ring, hz, zpow_one]
    have e2 : φ ^ (-(m - 1)) = φ * φ ^ (-m) := by
      rw [show -(m - 1) = 1 + -m by ring, hz, zpow_one]
    have e3 : φ ^ (1 - (m - 1)) = φ ^ 2 * φ ^ (-m) := by
      rw [show 1 - (m - 1) = 2 + -m by ring, hz]; norm_cast
    rw [h0, h1, e1] at r0
    rw [e2, e3]
    have hB : n74_a_lam 1 (-1) (2 * (m - 1) + 1) = -(φ ^ 2 * φ ^ (-m) * L) := by
      rw [hφ2]; linear_combination r0
    refine ⟨?_, hB⟩
    rw [hB, h0] at r1
    rw [hφ2] at r1
    linear_combination r1
  induction m using Int.induction_on with
  | zero =>
    obtain ⟨-, v2, v3, -, -⟩ := n74_a_lam_neg_one_values
    have hL := n74_a_Lam_neg_one_ne
    simp only [mul_zero, neg_zero, zpow_zero, one_mul, zero_add, sub_zero, zpow_one]
    rw [div_eq_iff hL] at v2 v3
    exact ⟨by rw [v2]; ring, by rw [v3]; ring⟩
  | succ i ih => exact up i ih
  | pred i ih =>
    have := down (-(i : ℤ)) ih
    rwa [show -(i : ℤ) - 1 = -(i : ℤ) - 1 from rfl] at this


/-- At `ζ = −1` every `λ_{2k}` is `±φ^j·Λ₀`. -/
lemma n75_p_lam_neg_one_form (k : ℤ) : ∃ c : ℂ, ∃ j : ℤ, (c = 1 ∨ c = -1) ∧
    n74_a_lam 1 (-1) k = c * (Real.goldenRatio : ℂ) ^ j * n74_a_Lam 1 (-1) 0 := by
  obtain ⟨m, rfl | rfl⟩ := Int.even_or_odd' k
  · exact ⟨1, -m, Or.inl rfl, by rw [(n75_p_lam_neg_one m).1]; ring⟩
  · exact ⟨-1, 1 - m, Or.inr rfl, by rw [(n75_p_lam_neg_one m).2]; ring⟩

lemma n75_p_lam_neg_one_ne (k : ℤ) : n74_a_lam 1 (-1) k ≠ 0 := by
  obtain ⟨c, j, hc, h⟩ := n75_p_lam_neg_one_form k
  rw [h]
  have hφ := n75_p_gold_facts.1
  have hL := n74_a_Lam_neg_one_ne
  have hc0 : c ≠ 0 := by rcases hc with rfl | rfl <;> norm_num
  exact mul_ne_zero (mul_ne_zero hc0 (zpow_ne_zero _ hφ)) hL

/-- `C_f(−1) = −2σ(−1)^{(α−δ)/2}λ^{σ′}_{ε−2b}(−1)`. -/
lemma n75_p_Cf_neg_one (σ' : ℂ) (e α δ b : ℤ) (σ : ℂ) :
    n75_m_Cf 1 (-1) σ' e α δ b σ =
      -2 * σ * (-1) ^ ((α - δ) / 2) * n75_m_lamS 1 (-1) σ' (e - b) := by
  unfold n75_m_Cf
  have hr : Icc 1 1 = {(1 : ℕ)} := by decide
  rw [hr, sum_singleton]
  have he : n75_E0 α δ 1 = (α - δ) / 2 := by unfold n75_E0; push_cast; ring_nf
  simp only [he, qPochhammer, Nat.sub_self, range_zero, prod_empty, pow_one, Nat.cast_one,
    mul_one]
  ring

lemma n75_p_neg_one_zpow_sign (n : ℤ) : (-1 : ℂ) ^ n = 1 ∨ (-1 : ℂ) ^ n = -1 := by
  rcases Int.even_or_odd n with h | h
  · exact Or.inl h.neg_one_zpow
  · exact Or.inr h.neg_one_zpow

/-- **At `ζ = −1`**: `C_f(−1) ≠ 0`, and `C_f(−1)/Λ₀(−1)` is `±2φ^k` for `σ′ = +1` and
`±2φ^{k+1/2}` for `σ′ = −1`. -/
theorem n75_p_Cf_neg_one_form {σ σ' : ℂ} (hσ : σ ^ 2 = 1) (hσ' : σ' = 1 ∨ σ' = -1)
    (e α δ b : ℤ) :
    n75_m_Cf 1 (-1) σ' e α δ b σ ≠ 0 ∧
    ∃ s : ℂ, ∃ k : ℤ, (s = 1 ∨ s = -1) ∧
      n75_m_Cf 1 (-1) σ' e α δ b σ / n74_a_Lam 1 (-1) 0 =
        2 * s * (if σ' = 1 then 1 else (Real.sqrt Real.goldenRatio : ℂ)) *
          (Real.goldenRatio : ℂ) ^ k := by
  have hL := n74_a_Lam_neg_one_ne
  have hσ1 : σ = 1 ∨ σ = -1 := sq_eq_one_iff.1 hσ
  rw [n75_p_Cf_neg_one]
  have hz := n75_p_neg_one_zpow_sign ((α - δ) / 2)
  have hsφ : (Real.sqrt Real.goldenRatio : ℂ) ≠ 0 := by
    exact_mod_cast (Real.sqrt_pos.2 Real.goldenRatio_pos).ne'
  -- the factor `λ^{σ′}`
  obtain ⟨c, j, hc, hlam⟩ : ∃ c : ℂ, ∃ j : ℤ, (c = 1 ∨ c = -1) ∧
      n75_m_lamS 1 (-1) σ' (e - b) = (if σ' = 1 then 1 else (Real.sqrt Real.goldenRatio : ℂ)) *
        (c * (Real.goldenRatio : ℂ) ^ j * n74_a_Lam 1 (-1) 0) := by
    unfold n75_m_lamS
    by_cases h : σ' = 1
    · obtain ⟨c, j, hc, hl⟩ := n75_p_lam_neg_one_form (e - b)
      exact ⟨c, j, hc, by rw [if_pos h, if_pos h, hl, one_mul]⟩
    · obtain ⟨c, j, hc, hl⟩ := n75_p_lam_neg_one_form (e - b + 1)
      refine ⟨c, j, hc, ?_⟩
      rw [if_neg h, if_neg h, Nat.cast_one, hl]
  have hlam0 : n75_m_lamS 1 (-1) σ' (e - b) ≠ 0 := by
    rw [hlam]
    have hc0 : c ≠ 0 := by rcases hc with rfl | rfl <;> norm_num
    refine mul_ne_zero ?_ (mul_ne_zero (mul_ne_zero hc0 (zpow_ne_zero _ n75_p_gold_facts.1)) hL)
    split_ifs
    · exact one_ne_zero
    · exact hsφ
  have hσ0 : σ ≠ 0 := by rcases hσ1 with rfl | rfl <;> norm_num
  have hz0 : (-1 : ℂ) ^ ((α - δ) / 2) ≠ 0 := zpow_ne_zero _ (by norm_num)
  refine ⟨mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) hσ0) hz0) hlam0,
    -σ * (-1 : ℂ) ^ ((α - δ) / 2) * c, j, ?_, ?_⟩
  · rcases hσ1 with rfl | rfl <;> rcases hz with h | h <;> rcases hc with rfl | rfl <;>
      simp [h]
  · rw [hlam]
    field_simp

/-! ### `S ≤ −π²/6` for `α = 1`, `|b| ≤ 1` -/

/-- `Li₂(½) = π²/12 − (log 2)²/2`. -/
theorem n75_p_Li2_half : Li2R (1 / 2) = π ^ 2 / 12 - Real.log 2 ^ 2 / 2 := by
  have h := Li2R_reflection (x := 1 / 2) (by norm_num) (by norm_num)
  rw [show (1 : ℝ) - 1 / 2 = 1 / 2 by norm_num, one_div, Real.log_inv] at h
  rw [one_div]
  nlinarith

/-- `Li₂(x) + (log x)²/2 ≥ π²/12` for `0 < x ≤ 1` (minimum at `x = ½`). -/
lemma n75_p_Li2_log_ge {x : ℝ} (hx0 : 0 < x) (hx1 : x ≤ 1) :
    π ^ 2 / 12 ≤ Li2R x + Real.log x ^ 2 / 2 := by
  set h : ℝ → ℝ := fun y ↦ Li2R y + Real.log y ^ 2 / 2 with hh
  have hhalf : h (1 / 2) = π ^ 2 / 12 := by
    simp only [hh]
    rw [n75_p_Li2_half, one_div, Real.log_inv]
    ring
  have hcont : ∀ a b : ℝ, 0 < a → b < 1 → ContinuousOn h (Set.Icc a b) := by
    intro a b ha hb
    refine (continuousOn_Li2R.mono ?_).add ?_
    · intro y hy; exact ⟨by linarith [hy.1], by linarith [hy.2]⟩
    · refine ((Real.continuousOn_log.mono ?_).pow 2).div_const _
      intro y hy; simp only [Set.mem_compl_iff, Set.mem_singleton_iff]; linarith [hy.1]
  have hder : ∀ y : ℝ, 0 < y → y < 1 →
      HasDerivAt h ((Real.log y - Real.log (1 - y)) / y) y := by
    intro y hy0 hy1
    have hab : |y| < 1 := by rw [abs_lt]; constructor <;> linarith
    have h1 := hasDerivAt_Li2R hab
    have h2 := ((Real.hasDerivAt_log hy0.ne').pow 2).div_const 2
    have := h1.add h2
    convert this using 1
    have hm := mul_Li2d hab
    field_simp
    have : Li2d y = -Real.log (1 - y) / y := by
      field_simp; linarith
    rw [this]
    field_simp
    ring
  rcases eq_or_lt_of_le hx1 with rfl | hx1'
  · rw [Li2R_one, Real.log_one]
    have := Real.pi_pos
    nlinarith [sq_nonneg π]
  rcases le_or_gt x (1 / 2) with hxh | hxh
  · -- `h` decreases on `[x, ½]`
    have hanti : AntitoneOn h (Set.Icc x (1 / 2)) := by
      refine antitoneOn_of_hasDerivWithinAt_nonpos
        (f' := fun y ↦ (Real.log y - Real.log (1 - y)) / y)
        (convex_Icc _ _) (hcont _ _ hx0 (by norm_num))
        (fun y hy ↦ ?_) (fun y hy ↦ ?_)
      · rw [interior_Icc] at hy
        exact (hder y (by linarith [hy.1]) (by linarith [hy.2])).hasDerivWithinAt
      · rw [interior_Icc] at hy
        apply div_nonpos_of_nonpos_of_nonneg _ (by linarith [hy.1])
        have : Real.log y ≤ Real.log (1 - y) :=
          Real.log_le_log (by linarith [hy.1]) (by linarith [hy.2])
        linarith
    have := hanti ⟨le_rfl, hxh⟩ ⟨hxh, le_rfl⟩ hxh
    rw [hhalf] at this
    exact this
  · -- `h` increases on `[½, x]`
    have hmono : MonotoneOn h (Set.Icc (1 / 2) x) := by
      refine monotoneOn_of_hasDerivWithinAt_nonneg
        (f' := fun y ↦ (Real.log y - Real.log (1 - y)) / y) (convex_Icc _ _)
        (hcont _ _ (by norm_num) hx1') (fun y hy ↦ ?_) (fun y hy ↦ ?_)
      · rw [interior_Icc] at hy
        exact (hder y (by linarith [hy.1]) (by linarith [hy.2])).hasDerivWithinAt
      · rw [interior_Icc] at hy
        apply div_nonneg _ (by linarith [hy.1])
        have : Real.log (1 - y) ≤ Real.log y :=
          Real.log_le_log (by linarith [hy.2]) (by linarith [hy.1])
        linarith
    have := hmono ⟨le_rfl, hxh.le⟩ ⟨hxh.le, le_rfl⟩ hxh.le
    rw [hhalf] at this
    exact this

/-- `A(V) − V²/2 ≤ π²/12` for `V ≥ 0` (the maximum, at `V = log 2`). -/
lemma n75_p_A_sub_le {V : ℝ} (hV : 0 ≤ V) : n57c_A V - V ^ 2 / 2 ≤ π ^ 2 / 12 := by
  unfold n57c_A
  have h := n75_p_Li2_log_ge (x := Real.exp (-V)) (Real.exp_pos _)
    (Real.exp_le_one_iff.2 (by linarith))
  rw [Real.log_exp, neg_sq] at h
  linarith

/-- **`S ≤ −π²/6` for `α = 1`, `|b| ≤ 1`** (stated as `b² ≤ 1`). -/
theorem n75_p_Shyp_one {b : ℤ} (hb : b ^ 2 ≤ 1) : n75_m_Shyp 1 b (-(π ^ 2 / 6)) := by
  intro U V hU hV
  have hb' : ((b : ℝ)) ^ 2 ≤ 1 := by exact_mod_cast hb
  have hR := n75_R_le_quarter hU
  rw [n75_Θ0_one]
  have hκ : n75_κ0 1 = -(π ^ 2 / 2) := by unfold n75_κ0; rw [n75_Θ0_one]; push_cast; ring
  rw [hκ]
  have hA := n75_p_A_sub_le hV
  have hq : -(((1 : ℤ) : ℝ) * U ^ 2 / 2) - b * U * V - V ^ 2 ≤ -(V ^ 2 / 2) := by
    push_cast
    nlinarith [sq_nonneg (U + b * V), mul_nonneg (sub_nonneg.2 hb') (sq_nonneg V)]
  linarith


/-! ### Theorem 182 and Corollary 43 -/

/-- **v178 Theorem 182** (limits for two factors `1/(−q)`, one quadratic coefficient odd): for
`f = Σ_{g,h≥0} σ′^g σ^h q^{g²+εg/2+bgh+(αh²+δh)/2}/((−q)_g(−q)_h)` at `q = ζe^{−t}`, `ζ` a primitive
root of unity of even order `N = 2M`: if `S < π²/15`, then `f/E → C_f(ζ) = −2·Σ_{j=1}^{M} σ^j
ζ^{((α−1)j²−(δ−1)j)/2}(−ζ; ζ)_{j−1}·λ^{σ′}_{ε−2bj}(ζ)`, and where `C_f(ζ) ≠ 0`, `t·log|f| →
π²/(15N²)`. At `ζ = −1`: `C_f = −2σ(−1)^{(α−δ)/2}λ^{σ′}_{ε−2b}(−1)`, which is not `0`, and `f/f₀`
tends to `±2φ^k` for `σ′ = +1` and to `±2φ^{k+1/2}` for `σ′ = −1`, `k` an integer. For `α = 1`
and `|b| ≤ 1` the hypothesis holds: `S ≤ −π²/6`.

Scope: as in `n75_m_thm182` (`f` is `n75_m_f182`, `E = n74_a_E`, `λ^{σ′}` is `n75_m_lamS`,
`S < π²/15` is `n75_m_Shyp α b s` with `s < π²/15`; `α ≥ 1` odd, `δ` odd, `σ, σ′ = ±1`, the
positive definite form `b² < 2α`); `f₀ = Φ(0)` is `n74_a_Phi ζ t 0` with the limit
`Λ₀ = n74_a_Lam M ζ 0`; the form `±2φ^{k+1/2}` is written `±2·√φ·φ^k`; `|b| ≤ 1` is `b² ≤ 1`.
Nothing else is left out.
[formalises: v178 Theorem 182] -/
theorem n75_p_thm182 {M : ℕ} {ζ : ℂ} (hζ : IsPrimitiveRoot ζ (2 * M)) (hM : 0 < M) {α δ b : ℤ}
    (hα1 : 1 ≤ α) (hα : Odd α) (hδ : Odd δ) {σ σ' : ℂ} (hσ : σ ^ 2 = 1)
    (hσ' : σ' = 1 ∨ σ' = -1) (hb : b ^ 2 < 2 * α) {s : ℝ} (hs : s < π ^ 2 / 15)
    (hS : n75_m_Shyp α b s) (e : ℤ) :
    (Tendsto (fun t ↦ n75_m_f182 ζ t σ' e α δ b σ / n74_a_E M ζ t) (𝓝[>] 0)
      (𝓝 (n75_m_Cf M ζ σ' e α δ b σ)) ∧
    (n75_m_Cf M ζ σ' e α δ b σ ≠ 0 →
      Tendsto (fun t ↦ t * Real.log ‖n75_m_f182 ζ t σ' e α δ b σ‖) (𝓝[>] 0)
        (𝓝 (π ^ 2 / (15 * ((2 * M : ℕ) : ℝ) ^ 2)))) ∧
    (ζ = -1 → n75_m_Cf M ζ σ' e α δ b σ =
      -2 * σ * (-1) ^ ((α - δ) / 2) * n75_m_lamS M ζ σ' (e - b))) ∧
    (ζ = -1 → n75_m_Cf M ζ σ' e α δ b σ ≠ 0 ∧
      Tendsto (fun t ↦ n75_m_f182 ζ t σ' e α δ b σ / n74_a_Phi ζ t 0) (𝓝[>] 0)
        (𝓝 (n75_m_Cf M ζ σ' e α δ b σ / n74_a_Lam M ζ 0)) ∧
      ∃ s : ℂ, ∃ k : ℤ, (s = 1 ∨ s = -1) ∧
        n75_m_Cf M ζ σ' e α δ b σ / n74_a_Lam M ζ 0 =
          2 * s * (if σ' = 1 then 1 else (Real.sqrt Real.goldenRatio : ℂ)) *
            (Real.goldenRatio : ℂ) ^ k) ∧
    (∀ b' : ℤ, b' ^ 2 ≤ 1 → n75_m_Shyp 1 b' (-(π ^ 2 / 6))) := by
  have h182 := n75_m_thm182 hζ hM hα1 hα hδ hσ hσ' hb hs hS e
  refine ⟨h182, fun h ↦ ?_, fun b' hb' ↦ n75_p_Shyp_one hb'⟩
  have hlim := h182.1
  subst h
  have h1 : 2 * M = 2 * 1 := hζ.unique (IsPrimitiveRoot.neg_one 0 (by norm_num))
  have hM1 : M = 1 := by omega
  subst hM1
  obtain ⟨hne, hform⟩ := n75_p_Cf_neg_one_form hσ hσ' e α δ b
  exact ⟨hne, n74_a_div_f0 hlim, hform⟩

/-- **v178 Corollary 43, the analytic part**: (i) for `α = 1` (and `|b| ≤ 1`) Theorem 182 applies
without further hypotheses: `f/E → C_f(ζ)`, `t·log|f| → π²/(15N²)` where `C_f(ζ) ≠ 0`, and at
`ζ = −1` `C_f(−1) ≠ 0`, so the exponent is `1/60` there; (ii) for `α = 3`, given the inequality
`S < π²/15` of Lemma P173 (b) of v179, the same holds.

Scope: as in `n75_p_thm182`; `|b| ≤ 1` is `b² ≤ 1` and for `α = 3` the positive definite form is
`b² < 6`. Not formalised: the classes and counts of the census (15 classes, 144 functions, the
186 cells), the identification with Theorems 157, 160 and Corollary 35, part (iii), and the
numerical bounds of (ii) (Lemma P173 (b) is the hypothesis).
[formalises: v178 Corollary 43 (the analytic part of i and ii)] -/
theorem n75_p_cor43 {M : ℕ} {ζ : ℂ} (hζ : IsPrimitiveRoot ζ (2 * M)) (hM : 0 < M) :
    (∀ (δ b : ℤ) (σ σ' : ℂ) (e : ℤ), Odd δ → b ^ 2 ≤ 1 → σ ^ 2 = 1 → (σ' = 1 ∨ σ' = -1) →
      Tendsto (fun t ↦ n75_m_f182 ζ t σ' e 1 δ b σ / n74_a_E M ζ t) (𝓝[>] 0)
        (𝓝 (n75_m_Cf M ζ σ' e 1 δ b σ)) ∧
      (n75_m_Cf M ζ σ' e 1 δ b σ ≠ 0 →
        Tendsto (fun t ↦ t * Real.log ‖n75_m_f182 ζ t σ' e 1 δ b σ‖) (𝓝[>] 0)
          (𝓝 (π ^ 2 / (15 * ((2 * M : ℕ) : ℝ) ^ 2)))) ∧
      (ζ = -1 → n75_m_Cf M ζ σ' e 1 δ b σ ≠ 0)) ∧
    (∀ (δ b : ℤ) (σ σ' : ℂ) (e : ℤ) (s : ℝ), Odd δ → b ^ 2 < 6 → σ ^ 2 = 1 →
      (σ' = 1 ∨ σ' = -1) → s < π ^ 2 / 15 → n75_m_Shyp 3 b s →
      Tendsto (fun t ↦ n75_m_f182 ζ t σ' e 3 δ b σ / n74_a_E M ζ t) (𝓝[>] 0)
        (𝓝 (n75_m_Cf M ζ σ' e 3 δ b σ)) ∧
      (n75_m_Cf M ζ σ' e 3 δ b σ ≠ 0 →
        Tendsto (fun t ↦ t * Real.log ‖n75_m_f182 ζ t σ' e 3 δ b σ‖) (𝓝[>] 0)
          (𝓝 (π ^ 2 / (15 * ((2 * M : ℕ) : ℝ) ^ 2)))) ∧
      (ζ = -1 → n75_m_Cf M ζ σ' e 3 δ b σ ≠ 0)) := by
  have hs : -(π ^ 2 / 6) < π ^ 2 / 15 := by have := Real.pi_pos; nlinarith [sq_nonneg π]
  refine ⟨fun δ b σ σ' e hδ hb hσ hσ' ↦ ?_, fun δ b σ σ' e s hδ hb hσ hσ' hs3 hS ↦ ?_⟩
  · have h := n75_p_thm182 hζ hM le_rfl odd_one hδ hσ hσ' (by omega) hs (n75_p_Shyp_one hb) e
    exact ⟨h.1.1, h.1.2.1, fun hz ↦ (h.2.1 hz).1⟩
  · have h := n75_p_thm182 hζ hM (by norm_num) (by decide) hδ hσ hσ' (by omega) hs3 hS e
    exact ⟨h.1.1, h.1.2.1, fun hz ↦ (h.2.1 hz).1⟩

end MockTheta.N75
