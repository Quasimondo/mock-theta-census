module

public import MockTheta.V92T95
import Mathlib.Tactic

/-!
# v92 Theorem 96 (a), (b): a second variable

`F(x) = Σ_{a,b≥1} x^{a−b}·Q^{ab}·(Q^{a+b};Q)∞` in the setting of `MockTheta/V92T94.lean`:
`Q = X⁴` in `K⸨X⸩`, and `x ∈ K⸨X⸩` with `v(x) = e^t`, `|t| ≤ 3`, which is the annulus
`|Q| < |x| < |Q|⁻¹` (`v(Q) = e^{−4}`). The indices `a, b ≥ 1` are written `a + 1`, `b + 1`.
-/

open Finset PowerSeries Filter WithZero
open scoped QTheory LaurentSeries

@[expose] public section

namespace MockTheta.V92

open MockTheta.Theorem31 MockTheta.V85

variable {K : Type*} [Field K]

/-- The summand `x^{a−b}Q^{ab}(Q^{a+b};Q)∞` at `a + 1`, `b + 1`. -/
noncomputable def ve_Ft (x : K⸨X⸩) (p : ℕ × ℕ) : K⸨X⸩ :=
  x ^ ((p.1 : ℤ) - p.2) * ve_Q ^ ((p.1 + 1) * (p.2 + 1)) *
    ((ve_Q : K⸨X⸩) ^ (p.1 + p.2 + 2); ve_Q)_∞

/-- `F(x) = Σ_{a,b≥1} x^{a−b}Q^{ab}(Q^{a+b};Q)∞`. -/
noncomputable def ve_F (x : K⸨X⸩) : K⸨X⸩ := ∑' p : ℕ × ℕ, ve_Ft x p

/-- `(Q^{m+1};Q)∞ = (Q)∞/(Q)_m`. -/
lemma ve_pinf (m : ℕ) :
    ((ve_Q : K⸨X⸩) ^ (m + 1); ve_Q)_∞ = ve_E / (ve_Q; ve_Q)_m := by
  have hq := ve_tn (K := K)
  have hne := qPoch_ne_zero (K := K) m
  change _ = ((ve_Q : K⸨X⸩); ve_Q)_∞ / _
  rw [eq_div_iff hne]
  nth_rewrite 2 [qPochhammerInf_eq_qPochhammer_mul_qPochhammerInf m hq]
  rw [← pow_succ']
  ring

lemma ve_Ft_eq (x : K⸨X⸩) (p : ℕ × ℕ) :
    ve_Ft x p = x ^ ((p.1 : ℤ) - p.2) * (ve_E * ve_g p) := by
  rw [ve_Ft, show p.1 + p.2 + 2 = (p.1 + p.2 + 1) + 1 by ring, ve_pinf, ve_g]
  ring

lemma ve_v_g' (p : ℕ × ℕ) :
    Valued.v (ve_g (K := K) p) = exp (-((4 * ((p.1 + 1) * (p.2 + 1)) : ℕ) : ℤ)) := by
  rw [ve_g, map_div₀, v_qPoch, div_one, ve_v_Qpow]

lemma ve_v_Ft {x : K⸨X⸩} {t : ℤ} (hx : Valued.v x = exp t) (ht : |t| ≤ 3) (p : ℕ × ℕ) :
    Valued.v (ve_Ft x p) ≤ exp (-((p.1 + p.2 : ℕ) : ℤ)) := by
  rw [ve_Ft_eq, map_mul, map_mul, map_zpow₀, hx, ← exp_zsmul, ve_v_g']
  calc _ ≤ exp ((((p.1 : ℤ) - p.2) • t)) * (1 *
        exp (-((4 * ((p.1 + 1) * (p.2 + 1)) : ℕ) : ℤ))) := by
        gcongr; exact ve_v_E
    _ ≤ _ := by
      rw [one_mul, ← exp_add, exp_le_exp, smul_eq_mul]
      have h1 : ((p.1 : ℤ) - p.2) * t ≤ 3 * (p.1 + p.2) := by
        have := abs_le.mp ht
        rcases le_total 0 ((p.1 : ℤ) - p.2) with h | h <;> nlinarith
      push_cast; nlinarith

lemma ve_summable_Ft {x : K⸨X⸩} {t : ℤ} (hx : Valued.v x = exp t) (ht : |t| ≤ 3) :
    Summable (ve_Ft x) := ve_summable_prod (ve_v_Ft hx ht)

/-- **Theorem 96 (a)** (v92): for `|Q| < |x| < |Q|⁻¹` the series `F(x)` converges (absolutely:
it is an `X`-adic family with terms tending to `0`), `F(1/x) = F(x)`, `F(1) = 𝔐`, and the
constant term of `F` (the terms `a = b`) is `𝔇`.

Scope: in `K⸨X⸩`, `Q = X⁴`; `x ∈ K⸨X⸩` with `v(x) = e^t`, `|t| ≤ 3`; the constant term of the
Laurent expansion in `x` is the sum of the diagonal terms `a = b`, where `x^{a−b} = 1`;
`𝔐`, `𝔇` as `ve_M`, `ve_D`.

[formalises: v92 Theorem 96 (a)] -/
theorem theorem96_a {x : K⸨X⸩} {t : ℤ} (hx : Valued.v x = exp t) (ht : |t| ≤ 3) :
    Summable (ve_Ft x) ∧ ve_F x⁻¹ = ve_F x ∧ ve_F (1 : K⸨X⸩) = ve_M ∧
      ∑' a : ℕ, ve_Ft x (a, a) = ve_D := by
  refine ⟨ve_summable_Ft hx ht, ?_, ?_, ?_⟩
  · rw [ve_F, ve_F, ← (Equiv.prodComm ℕ ℕ).tsum_eq]
    refine tsum_congr fun p ↦ ?_
    simp only [Equiv.prodComm_apply, Prod.fst_swap, Prod.snd_swap, ve_Ft, inv_zpow', neg_sub]
    rw [mul_comm (p.2 + 1), add_comm p.2 p.1]
  · rw [ve_F, ve_M, ← tsum_mul_left]
    refine tsum_congr fun p ↦ ?_
    rw [ve_Ft_eq, one_zpow, one_mul]
  · rw [ve_D, ← tsum_mul_left]
    refine tsum_congr fun a ↦ ?_
    rw [ve_Ft_eq, sub_self, zpow_zero, one_mul]

/-! ### (b) -/

/-- `Σ_n yⁿ/(Q)ₙ = 1/(y;Q)∞` for `v(y) < 1`. -/
lemma ve_qbin {y : K⸨X⸩} (hy : Valued.v y ≤ exp (-1)) :
    HasSum (fun n ↦ y ^ n / (ve_Q; ve_Q)_n) ((y; (ve_Q : K⸨X⸩))_∞)⁻¹ := by
  have hyN : IsTopologicallyNilpotent y :=
    QSeries.Identities.isTopologicallyNilpotent_of_valuation_le hy
  have h := hasSum_bInv_qPochhammerInf y (ve_Q : K⸨X⸩) hyN ve_tn
  rw [(isUnit_qPochhammerInf hyN ve_tn).bInv_eq_inv_unit] at h
  simp only [IsUnit.unit_spec, Units.val_inv_eq_inv_val] at h
  refine h.congr_fun fun n ↦ ?_
  rw [(isUnit_iff_ne_zero.mpr (qPoch_ne_zero (K := K) n)).bInv_eq_inv_unit]
  simp only [IsUnit.unit_spec, Units.val_inv_eq_inv_val]
  ring

/-- `Σ' f = Σ'_b f(0, b) + Σ' f(a + 1, b)`. -/
lemma ve_split_row (f : ℕ × ℕ → K⸨X⸩)
    (hf : ∀ p, Valued.v (f p) ≤ exp (-((p.1 + p.2 : ℕ) : ℤ))) :
    ∑' p, f p = ∑' b, f (0, b) + ∑' p : ℕ × ℕ, f (p.1 + 1, p.2) := by
  have hrow : ∀ a, Summable fun b ↦ f (a, b) := fun a ↦
    LaurentSeries.summable_of_valuation_le (a : ℤ) fun b ↦ (hf _).trans
      (exp_le_exp.mpr (by push_cast; omega))
  have h1 := (ve_summable_prod hf).hasSum.prod_fiberwise fun a ↦ (hrow a).hasSum
  have h2 := (hasSum_nat_add_iff' 1).mpr h1
  have h3 := (ve_summable_prod (f := fun p : ℕ × ℕ ↦ f (p.1 + 1, p.2)) fun p ↦
    (hf _).trans (exp_le_exp.mpr (by push_cast; omega))).hasSum.prod_fiberwise
      fun a ↦ (hrow (a + 1)).hasSum
  have := h2.unique h3
  simp only [range_one, sum_singleton] at this
  rw [← this]; ring

lemma ve_split_col (f : ℕ × ℕ → K⸨X⸩)
    (hf : ∀ p, Valued.v (f p) ≤ exp (-((p.1 + p.2 : ℕ) : ℤ))) :
    ∑' p, f p = ∑' a, f (a, 0) + ∑' p : ℕ × ℕ, f (p.1, p.2 + 1) := by
  have h := ve_split_row (fun p ↦ f (p.2, p.1)) fun p ↦ (hf _).trans (by
    rw [exp_le_exp]; push_cast; omega)
  rw [← (Equiv.prodComm ℕ ℕ).tsum_eq, ← (Equiv.prodComm ℕ ℕ).tsum_eq
    (fun p : ℕ × ℕ ↦ f (p.1, p.2 + 1))]
  simpa [Prod.swap] using h

/-- The summand `x^{a−b}Q^{ab}(Q^{a+b};Q)∞` for all `a, b ≥ 0`. -/
noncomputable def ve_G (x : K⸨X⸩) (p : ℕ × ℕ) : K⸨X⸩ :=
  x ^ ((p.1 : ℤ) - p.2) * ve_Q ^ (p.1 * p.2) * ((ve_Q : K⸨X⸩) ^ (p.1 + p.2); ve_Q)_∞

lemma ve_v_G1 {x : K⸨X⸩} {t : ℤ} (hx : Valued.v x = exp t) (ht1 : 1 ≤ t) (ht3 : t ≤ 3)
    (p : ℕ × ℕ) : Valued.v (ve_G x (p.1, p.2 + 1)) ≤ exp (-((p.1 + p.2 : ℕ) : ℤ)) := by
  rw [ve_G, show p.1 + (p.2 + 1) = (p.1 + p.2) + 1 by ring, ve_pinf, map_mul, map_mul,
    map_zpow₀, hx, ← exp_zsmul, ve_v_Qpow, map_div₀, v_qPoch, div_one]
  calc _ ≤ exp ((((p.1 : ℤ) - (p.2 + 1 : ℕ)) • t)) *
        exp (-((4 * (p.1 * (p.2 + 1)) : ℕ) : ℤ)) * 1 := by
        gcongr; exact ve_v_E
    _ ≤ _ := by
      rw [mul_one, ← exp_add, exp_le_exp, smul_eq_mul]
      push_cast
      rcases Nat.eq_zero_or_pos p.1 with h0 | h0
      · rw [h0]; push_cast; nlinarith
      · have : (1 : ℤ) ≤ p.1 := by exact_mod_cast h0
        rcases le_total 0 ((p.1 : ℤ) - (p.2 + 1)) with h | h <;> nlinarith

/-- **Theorem 96 (b)** (v92): for `1 < |x| < |Q|⁻¹`,
`F(xQ) = Q·x²·F(x) + Q·x·(Q)∞·[1/(1/x;Q)∞ − 1/(xQ;Q)∞]`.

Scope: in `K⸨X⸩`, `Q = X⁴`; `x ∈ K⸨X⸩` with `v(x) = e^t`, `1 ≤ t ≤ 3` (so `x` and `xQ` lie in
the annulus of (a)); `F` is `ve_F`.

[formalises: v92 Theorem 96 (b)] -/
theorem theorem96_b {x : K⸨X⸩} {t : ℤ} (hx : Valued.v x = exp t) (ht1 : 1 ≤ t) (ht3 : t ≤ 3) :
    ve_F (x * ve_Q) = ve_Q * x ^ 2 * ve_F x +
      ve_Q * x * ve_E * (((x⁻¹; (ve_Q : K⸨X⸩))_∞)⁻¹ - ((x * ve_Q; (ve_Q : K⸨X⸩))_∞)⁻¹) := by
  have hx0 : x ≠ 0 := by intro h; rw [h, map_zero] at hx; exact exp_ne_zero hx.symm
  have hQ := ve_pp4_ne (K := K)
  have hr := ve_split_row (fun p ↦ ve_G x (p.1, p.2 + 1)) (ve_v_G1 hx ht1 ht3)
  have hc := ve_split_col (fun p ↦ ve_G x (p.1, p.2 + 1)) (ve_v_G1 hx ht1 ht3)
  -- the shifted families
  have eF : ∑' p : ℕ × ℕ, ve_G x (p.1 + 1, p.2 + 1) = ve_F x := tsum_congr fun p ↦ by
    simp only [ve_G, ve_Ft]; push_cast
    rw [show (p.1 : ℤ) + 1 - (p.2 + 1) = p.1 - p.2 by ring,
      show p.1 + 1 + (p.2 + 1) = p.1 + p.2 + 2 by ring]
  have eFQ : ve_F (x * ve_Q) = ve_Q * x ^ 2 * ∑' p : ℕ × ℕ, ve_G x (p.1, p.2 + 1 + 1) := by
    rw [ve_F, ← tsum_mul_left]
    refine tsum_congr fun p ↦ ?_
    simp only [ve_Ft, ve_G]
    rw [show p.1 + (p.2 + 1 + 1) = p.1 + p.2 + 2 by ring, mul_zpow]
    have e1 : (ve_Q : K⸨X⸩) ^ ((p.1 : ℤ) - p.2) * ve_Q ^ ((p.1 + 1) * (p.2 + 1)) =
        ve_Q * ve_Q ^ (p.1 * (p.2 + 1 + 1)) := by
      rw [← zpow_natCast, ← zpow_natCast, ← zpow_add₀ hQ, ← zpow_one_add₀ hQ]
      congr 1; push_cast; ring
    have e2 : x ^ ((p.1 : ℤ) - p.2) = x ^ 2 * x ^ ((p.1 : ℤ) - (p.2 + 1 + 1 : ℕ)) := by
      rw [← zpow_natCast, ← zpow_add₀ hx0]; congr 1; push_cast; ring
    rw [e2]
    linear_combination x ^ 2 * x ^ ((p.1 : ℤ) - (p.2 + 1 + 1 : ℕ)) *
      ((ve_Q : K⸨X⸩) ^ (p.1 + p.2 + 2); ve_Q)_∞ * e1
  -- the two boundary series
  have hR : ∑' b, ve_G x (0, b + 1) = ve_E * x⁻¹ * ((x⁻¹; (ve_Q : K⸨X⸩))_∞)⁻¹ := by
    have hy : Valued.v x⁻¹ ≤ exp (-1) := by
      rw [map_inv₀, hx, ← exp_neg, exp_le_exp]; omega
    rw [← ((ve_qbin hy).mul_left (ve_E * x⁻¹)).tsum_eq]
    refine tsum_congr fun b ↦ ?_
    simp only [ve_G, zero_mul, pow_zero, mul_one, zero_add]
    rw [ve_pinf]
    rw [show ((0 : ℕ) : ℤ) - ((b + 1 : ℕ) : ℤ) = -((b + 1 : ℕ) : ℤ) by push_cast; ring,
      zpow_neg, zpow_natCast, pow_succ, mul_inv, inv_pow]
    ring
  have hC : ∑' a, ve_G x (a, 0 + 1) = ve_E * x⁻¹ * ((x * ve_Q; (ve_Q : K⸨X⸩))_∞)⁻¹ := by
    have hy : Valued.v (x * ve_Q) ≤ exp (-1) := by
      rw [map_mul, hx, ve_Q, v_pp_pow, ← exp_add, exp_le_exp]; push_cast; omega
    rw [← ((ve_qbin hy).mul_left (ve_E * x⁻¹)).tsum_eq]
    refine tsum_congr fun a ↦ ?_
    simp only [ve_G, zero_add, mul_one]
    rw [ve_pinf, show (a : ℤ) - ((1 : ℕ) : ℤ) = (a : ℤ) + (-1) by push_cast; ring,
      zpow_add₀ hx0, zpow_natCast, zpow_neg_one, mul_pow]
    ring
  rw [eF, hR] at hr
  rw [hC] at hc
  rw [eFQ]
  have key : ∑' p : ℕ × ℕ, ve_G x (p.1, p.2 + 1 + 1) =
      ve_E * x⁻¹ * ((x⁻¹; (ve_Q : K⸨X⸩))_∞)⁻¹ + ve_F x -
        ve_E * x⁻¹ * ((x * ve_Q; (ve_Q : K⸨X⸩))_∞)⁻¹ := by
    rw [← hr, hc]; ring
  rw [key]
  field_simp
  ring

end MockTheta.V92
