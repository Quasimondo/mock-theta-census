module

public import MockTheta.V90P64
import Mathlib.Tactic

/-!
# v90 Lemma P65: the connection formula at `μ = Q^{1/2}`

Formal setting: `s = Q^{1/4} = X` (`pp`) in `K⸨X⸩`, `Q = s⁴`, `r = Q^{1/2} = s²`; `ζ` a nonzero
constant in `K`, `z = −ζ²`. `Hi(ζ) = Σ_{n≥0} (−ζ)ⁿQ^{(n²+2n)/4}/(Q; Q)ₙ`, `j_r(t) = j(t; r)`,
`J = (Q; Q)∞`, `J_r = (r; r)∞`.
-/

open Finset Filter WithZero
open scoped QTheory LaurentSeries

@[expose] public section

namespace MockTheta.V90

open MockTheta.Theorem31 QSeries.Identities

variable {K : Type*} [Field K]

section Products

variable {q : K⸨X⸩}

/-- `(a; q)∞(−a; q)∞ = (a²; q²)∞`. -/
lemma ve_poch_neg (hq : IsTopologicallyNilpotent q) (a : K⸨X⸩) :
    (a; q)_∞ * (-a; q)_∞ = (a ^ 2; q ^ 2)_∞ := by
  have hq2 : IsTopologicallyNilpotent (q ^ 2) :=
    isTopologicallyNilpotent_pow hq (k := 2) (by norm_num)
  have hfin : ∀ n, (a; q)_n * (-a; q)_n = (a ^ 2; q ^ 2)_n := fun n ↦ by
    induction n with
    | zero => simp
    | succ n ih => rw [qPochhammer_succ', qPochhammer_succ', qPochhammer_succ', ← ih]; ring
  refine tendsto_nhds_unique ((tendsto_qPochhammer_qPochhammerInf hq).mul
    (tendsto_qPochhammer_qPochhammerInf hq)) ?_
  simp_rw [hfin]
  exact tendsto_qPochhammer_qPochhammerInf hq2

/-- `(a; q)∞ = (a; q²)∞(aq; q²)∞`. -/
lemma ve_poch_split (hq : IsTopologicallyNilpotent q) (a : K⸨X⸩) :
    (a; q)_∞ = (a; q ^ 2)_∞ * (a * q; q ^ 2)_∞ := by
  have hq2 : IsTopologicallyNilpotent (q ^ 2) :=
    isTopologicallyNilpotent_pow hq (k := 2) (by norm_num)
  have hfin : ∀ n, (a; q)_(2 * n) = (a; q ^ 2)_n * (a * q; q ^ 2)_n := fun n ↦ by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [show 2 * (n + 1) = 2 * n + 1 + 1 by ring, qPochhammer_succ', qPochhammer_succ', ih,
        qPochhammer_succ', qPochhammer_succ']
      ring
  have h := (tendsto_qPochhammer_qPochhammerInf (a := a) hq).comp
    (tendsto_id.const_mul_atTop' (by norm_num : 0 < 2))
  refine tendsto_nhds_unique h ?_
  simp only [Function.comp_def, id, hfin]
  exact (tendsto_qPochhammer_qPochhammerInf hq2).mul (tendsto_qPochhammer_qPochhammerInf hq2)

end Products

lemma ve_pp4_ne : ((pp : K⸨X⸩) ^ 4) ≠ 0 := pow_ne_zero _ pp_ne_zero

lemma ve_tn4 : IsTopologicallyNilpotent ((pp : K⸨X⸩) ^ 4) :=
  isTopologicallyNilpotent_of_valuation_le (by rw [v_pp_pow, exp_le_exp]; norm_num)

lemma ve_tn2' : IsTopologicallyNilpotent ((pp : K⸨X⸩) ^ 2) :=
  isTopologicallyNilpotent_of_valuation_le (by rw [v_pp_pow, exp_le_exp]; norm_num)

lemma ve_pz (a b : ℤ) : (pp : K⸨X⸩) ^ a * pp ^ b = pp ^ (a + b) :=
  (zpow_add₀ pp_ne_zero a b).symm

lemma ve_q4z (m : ℤ) : ((pp : K⸨X⸩) ^ 4) ^ m = pp ^ (4 * m) := by
  rw [← zpow_natCast, ← zpow_mul]; norm_num

/-- `j(t; Q)` as the triple product. -/
lemma ve_jQ {t : K⸨X⸩} (ht : t ≠ 0) : ve_j ((pp : K⸨X⸩) ^ 4) t =
    (((pp : K⸨X⸩) ^ 4); pp ^ 4)_∞ * (t; (pp : K⸨X⸩) ^ 4)_∞ * ((pp : K⸨X⸩) ^ 4 / t; pp ^ 4)_∞ :=
  (ve_hasSum_j ve_pp4_ne ve_tn4 ht).tsum_eq

/-- The product identity behind Lemma P65:
`(−1)^m(s²; s⁴)∞² = s^{2m²}(s^{4m+2}; s⁴)∞(s^{2−4m}; s⁴)∞` for `m ∈ ℤ`. -/
lemma ve_key (m : ℤ) :
    (-1 : K⸨X⸩) ^ m * (((pp : K⸨X⸩) ^ 2; (pp : K⸨X⸩) ^ 4)_∞) ^ 2 =
      (pp : K⸨X⸩) ^ (2 * m ^ 2) * ((pp : K⸨X⸩) ^ (4 * m + 2); (pp : K⸨X⸩) ^ 4)_∞ *
        ((pp : K⸨X⸩) ^ (2 - 4 * m); (pp : K⸨X⸩) ^ 4)_∞ := by
  have hp := pp_ne_zero (K := K)
  have hJ := (isUnit_qPochhammerInf (a := (pp : K⸨X⸩) ^ 4) ve_tn4 ve_tn4).ne_zero
  have h3 := ve_θ_shift ve_pp4_ne (x := -(pp : K⸨X⸩) ^ 2) (neg_ne_zero.mpr (pow_ne_zero _ hp))
    (-m)
  simp only [ve_θ, neg_neg] at h3
  have e1 : -(-(pp : K⸨X⸩) ^ 2 * ((pp : K⸨X⸩) ^ 4) ^ m) = pp ^ (4 * m + 2) := by
    rw [ve_q4z, ← zpow_natCast, neg_mul, neg_neg, ve_pz]; push_cast; congr 1; ring
  rw [e1, ve_jQ (zpow_ne_zero _ hp), ve_jQ (pow_ne_zero _ hp)] at h3
  have e2 : (pp : K⸨X⸩) ^ 4 / pp ^ (4 * m + 2) = pp ^ (2 - 4 * m) := by
    rw [← zpow_natCast, div_eq_mul_inv, ← zpow_neg, ve_pz]; push_cast; congr 1; ring
  have e3 : (pp : K⸨X⸩) ^ 4 / pp ^ 2 = pp ^ 2 := by field_simp
  rw [e2, e3] at h3
  have hf := ve_f_two (-m)
  have e4 : (-(pp : K⸨X⸩) ^ 2) ^ (-m) * ((pp : K⸨X⸩) ^ 4) ^ (-ve_f (-m)) =
      (-1) ^ m * pp ^ (-(2 * m ^ 2)) := by
    rw [neg_eq_neg_one_mul, mul_zpow, ve_q4z, ← zpow_natCast, ← zpow_mul, mul_assoc, ve_pz,
      zpow_neg (-1 : K⸨X⸩), ← inv_zpow, inv_neg, inv_one]
    congr 2
    push_cast
    linear_combination (-2) * hf
  rw [e4] at h3
  have hpm : (pp : K⸨X⸩) ^ (2 * m ^ 2) * pp ^ (-(2 * m ^ 2)) = 1 := by
    rw [ve_pz]; simp
  apply mul_left_cancel₀ hJ
  linear_combination (-(((pp : K⸨X⸩) ^ (2 * m ^ 2)))) * h3 +
    (-((-1 : K⸨X⸩) ^ m * (((pp : K⸨X⸩) ^ 4; pp ^ 4)_∞) * (((pp : K⸨X⸩) ^ 2; pp ^ 4)_∞) ^ 2)) * hpm

/-! ### The series identity (1) -/

/-- The terms of `Hi(ζ)`. -/
noncomputable def ve_hiT (ζ : K⸨X⸩) (n : ℕ) : K⸨X⸩ :=
  (-ζ) ^ n * (pp : K⸨X⸩) ^ (n ^ 2 + 2 * n) / ((pp ^ 4; pp ^ 4)_n)

/-- `Hi(ζ) = Σ_{n≥0} (−ζ)ⁿQ^{(n²+2n)/4}/(Q; Q)ₙ`. -/
noncomputable def ve_Hi (ζ : K⸨X⸩) : K⸨X⸩ := ∑' n : ℕ, ve_hiT ζ n

lemma ve_v_c4 (n : ℕ) : Valued.v (((pp : K⸨X⸩) ^ 4; pp ^ 4)_n) = 1 :=
  valuation_qPochhammer (by rw [v_pp_pow, ← exp_zero, exp_lt_exp]; norm_num)
    (by rw [v_pp_pow, ← exp_zero, exp_le_exp]; norm_num) n

lemma ve_hasSum_Hi {ζ : K⸨X⸩} (hζ : Valued.v ζ ≤ 1) : HasSum (ve_hiT ζ) (ve_Hi ζ) :=
  (LaurentSeries.summable_of_valuation_le 0 fun n ↦ by
    rw [ve_hiT, map_div₀, ve_v_c4, div_one, map_mul, map_pow, Valuation.map_neg, v_pp_pow,
      add_zero]
    calc _ ≤ 1 ^ n * exp (-((n ^ 2 + 2 * n : ℕ) : ℤ)) := by gcongr
      _ ≤ _ := by rw [one_pow, one_mul, exp_le_exp]; push_cast; nlinarith).hasSum

lemma ve_summable_NZ {f : ℕ × ℤ → K⸨X⸩}
    (h : ∀ y, Valued.v (f y) ≤ exp (-((y.1 : ℤ) + |y.2|) + 2)) : Summable f := by
  apply NonarchimedeanAddGroup.summable_of_tendsto_cofinite_zero
  refine tendsto_zero_of_valuation_le fun D ↦ ?_
  have hfin : {y : ℕ × ℤ | (y.1 : ℤ) + |y.2| < D + 2}.Finite := by
    refine ((Set.finite_Iio (D + 2).toNat).prod (Set.finite_Icc (-(D + 2)) (D + 2))).subset
      fun y hy ↦ ?_
    simp only [Set.mem_ofPred_eq] at hy
    have h1 := abs_nonneg y.2
    have h2 := neg_abs_le y.2
    have h3 := le_abs_self y.2
    simp only [Set.mem_prod, Set.mem_Iio, Set.mem_Icc]
    omega
  filter_upwards [hfin.eventually_cofinite_notMem] with y hy
  simp only [not_lt] at hy
  exact (h y).trans (exp_le_exp.mpr (by omega))

/-- The terms of `j_r(t) = j(t; r)`, `r = s²`. -/
noncomputable def ve_jrT (t : K⸨X⸩) (k : ℤ) : K⸨X⸩ :=
  (-1 : K⸨X⸩) ^ k * ((pp : K⸨X⸩) ^ 2) ^ ve_e k * t ^ k

lemma ve_v_jrT {t : K⸨X⸩} (ht : Valued.v t = exp 1) (k : ℤ) :
    Valued.v (ve_jrT t k) = exp (-(2 * ve_e k) + k) := by
  have h1 : Valued.v ((-1 : K⸨X⸩) ^ k) = 1 := by
    rw [map_zpow₀, Valuation.map_neg, map_one, one_zpow]
  rw [ve_jrT, map_mul, map_mul, h1, one_mul, map_zpow₀, map_zpow₀, v_pp_pow, ht, ← exp_zsmul,
    ← exp_zsmul, ← exp_add, smul_eq_mul, smul_eq_mul]
  congr 1; push_cast; ring

lemma ve_prod_hasSum {ζ t : K⸨X⸩} (hζ : Valued.v ζ ≤ 1) (ht0 : t ≠ 0)
    (ht : Valued.v t = exp 1) :
    HasSum (fun y : ℕ × ℤ ↦ ve_hiT ζ y.1 * ve_jrT t y.2) (ve_Hi ζ * ve_j (pp ^ 2) t) := by
  refine (ve_hasSum_Hi hζ).mul (ve_hasSum_j (pow_ne_zero _ pp_ne_zero) ve_tn2' ht0).summable.hasSum
    (ve_summable_NZ fun y ↦ ?_)
  rw [map_mul, ve_v_jrT ht, ve_hiT, map_div₀, ve_v_c4, div_one, map_mul, map_pow,
    Valuation.map_neg, v_pp_pow]
  calc _ ≤ 1 ^ y.1 * exp (-((y.1 ^ 2 + 2 * y.1 : ℕ) : ℤ)) * exp (-(2 * ve_e y.2) + y.2) := by
        gcongr
    _ ≤ _ := by
      rw [one_pow, one_mul, ← exp_add, exp_le_exp]
      have he := ve_e_two y.2
      have hn : (0 : ℤ) ≤ y.1 := by positivity
      have hk : 0 ≤ (y.2 - 1) * (y.2 - 2) := by
        rcases le_or_gt y.2 1 with h | h
        · nlinarith
        · have : 2 ≤ y.2 := by omega
          nlinarith
      push_cast
      rcases abs_cases y.2 with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> rw [h1] <;> nlinarith

/-- The exponent `2n² + 4n − 4Mn + 4M² − 4M`. -/
def ve_E (M : ℤ) (n : ℕ) : ℤ := 2 * n ^ 2 + 4 * n - 4 * M * n + 4 * M ^ 2 - 4 * M

lemma ve_term_L {ζ : K⸨X⸩} (hζ0 : ζ ≠ 0) (M : ℤ) (n : ℕ) :
    ve_hiT (-ζ) n * ve_jrT (ζ * (pp : K⸨X⸩)⁻¹) (2 * M - n) =
      ζ ^ (2 * M) * (-1) ^ n * (pp : K⸨X⸩) ^ ve_E M n / ((pp ^ 4; pp ^ 4)_n) := by
  have hp := pp_ne_zero (K := K)
  have e1 : ζ ^ n * ζ ^ (2 * M - n) = ζ ^ (2 * M) := by
    rw [← zpow_natCast, ← zpow_add₀ hζ0]; congr 1; ring
  have e2 : (-1 : K⸨X⸩) ^ (2 * M - n) = (-1) ^ n := by
    rw [zpow_sub₀ (by norm_num), (Even.neg_one_zpow ⟨M, by ring⟩ : (-1 : K⸨X⸩) ^ (2 * M) = 1),
      one_div, ← zpow_natCast, ← zpow_neg, ← inv_zpow', inv_neg, inv_one]
  have he := ve_e_two (2 * M - n)
  have e3 : (pp : K⸨X⸩) ^ (n ^ 2 + 2 * n) * ((pp : K⸨X⸩) ^ 2) ^ ve_e (2 * M - n) *
      (pp : K⸨X⸩)⁻¹ ^ (2 * M - n) = pp ^ ve_E M n := by
    rw [← zpow_natCast, ← zpow_natCast (pp : K⸨X⸩) 2, ← zpow_mul, inv_zpow', ve_pz, ve_pz]
    congr 1; unfold ve_E; push_cast; linear_combination he
  rw [ve_hiT, ve_jrT, neg_neg, mul_zpow, ← e1, ← e2, ← e3]
  ring

lemma ve_term_R {ζ : K⸨X⸩} (M : ℤ) (n : ℕ) :
    ζ ^ (2 * M) * (pp : K⸨X⸩) ^ (4 * M ^ 2 - 4 * M) *
      qPochhammerInfInner (-((pp : K⸨X⸩) ^ (6 - 4 * M))) ((pp : K⸨X⸩) ^ 4) n =
      ζ ^ (2 * M) * (-1) ^ n * (pp : K⸨X⸩) ^ ve_E M n / ((pp ^ 4; pp ^ 4)_n) := by
  have hc : (((pp : K⸨X⸩) ^ 4; pp ^ 4)_n) ≠ 0 := by
    intro h; have := ve_v_c4 (K := K) n; rw [h, map_zero] at this; exact zero_ne_one this
  rw [qPochhammerInfInner, (isUnit_iff_ne_zero.mpr hc).bInv_eq_inv_unit]
  simp only [IsUnit.unit_spec, Units.val_inv_eq_inv_val]
  have h2 := V115.ve_two_choose_add n
  have e : (-((pp : K⸨X⸩) ^ (6 - 4 * M))) ^ n * ((pp : K⸨X⸩) ^ 4) ^ n.choose 2 =
      (-1) ^ n * pp ^ (ve_E M n - (4 * M ^ 2 - 4 * M)) := by
    rw [neg_pow, ← zpow_natCast (pp ^ (6 - 4 * M)), ← zpow_mul, ← pow_mul, ← zpow_natCast
      (pp : K⸨X⸩) (4 * n.choose 2), mul_assoc, ve_pz]
    congr 2; unfold ve_E
    have h2' : ((2 * n.choose 2 + n : ℕ) : ℤ) = ((n ^ 2 : ℕ) : ℤ) := by rw [h2]
    push_cast at h2' ⊢; linear_combination 2 * h2'
  have h3 : (pp : K⸨X⸩) ^ (4 * M ^ 2 - 4 * M) * pp ^ (ve_E M n - (4 * M ^ 2 - 4 * M)) =
      pp ^ ve_E M n := by rw [ve_pz]; congr 1; ring
  rw [e, ← h3]
  ring

lemma ve_hiT_neg (ζ : K⸨X⸩) (n : ℕ) : ve_hiT ζ n = (-1) ^ n * ve_hiT (-ζ) n := by
  rw [ve_hiT, ve_hiT, neg_neg, neg_pow]; ring

lemma ve_jrT_neg (t : K⸨X⸩) (k : ℤ) : ve_jrT (-t) k = (-1) ^ k * ve_jrT t k := by
  rw [ve_jrT, ve_jrT, neg_eq_neg_one_mul t, mul_zpow]; ring

/-- The even part of `Hi(−ζ)j_r(ζ/s)`, summed over `n` first by Euler. -/
lemma ve_even_hasSum {ζ : K⸨X⸩} (hζ0 : ζ ≠ 0) (hζv : Valued.v ζ = 1) :
    HasSum (fun M : ℤ ↦ 2 * (ζ ^ (2 * M) * (pp : K⸨X⸩) ^ (4 * M ^ 2 - 4 * M) *
      ((pp : K⸨X⸩) ^ (6 - 4 * M); (pp : K⸨X⸩) ^ 4)_∞))
      (ve_Hi (-ζ) * ve_j (pp ^ 2) (ζ * (pp : K⸨X⸩)⁻¹) +
        ve_Hi ζ * ve_j (pp ^ 2) (-(ζ * (pp : K⸨X⸩)⁻¹))) := by
  have hp := pp_ne_zero (K := K)
  set x := ζ * (pp : K⸨X⸩)⁻¹ with hxd
  have hx0 : x ≠ 0 := mul_ne_zero hζ0 (inv_ne_zero hp)
  have hxv : Valued.v x = exp 1 := by
    rw [hxd, map_mul, hζv, one_mul, map_inv₀, v_pp, ← exp_neg, neg_neg]
  have h1 := ve_prod_hasSum (ζ := -ζ) (by rw [Valuation.map_neg, hζv]) hx0 hxv
  have h2 := ve_prod_hasSum (ζ := ζ) hζv.le (neg_ne_zero.mpr hx0)
    (by rw [Valuation.map_neg, hxv])
  have hS := h1.add h2
  set F : ℕ × ℤ → K⸨X⸩ := fun y ↦ ve_hiT (-ζ) y.1 * ve_jrT x y.2 + ve_hiT ζ y.1 * ve_jrT (-x) y.2
    with hF
  have hFe : ∀ y : ℕ × ℤ, F y = (1 + (-1) ^ ((y.1 : ℤ) + y.2)) * (ve_hiT (-ζ) y.1 * ve_jrT x y.2) :=
    fun y ↦ by
      simp only [hF]
      rw [ve_hiT_neg ζ, ve_jrT_neg, zpow_add₀ (by norm_num), zpow_natCast]; ring
  set ψ : ℕ × ℤ → ℕ × ℤ := fun y ↦ (y.1, 2 * y.2 - y.1) with hψd
  have hinj : Function.Injective ψ := fun a b h ↦ by
    simp only [hψd, Prod.mk.injEq] at h
    exact Prod.ext h.1 (by have := h.1; omega)
  have hzero : ∀ y ∉ Set.range ψ, F y = 0 := fun y hy ↦ by
    rw [hFe]
    rcases Int.even_or_odd ((y.1 : ℤ) + y.2) with ⟨M, hM⟩ | ho
    · exact absurd ⟨(y.1, M), by simp only [hψd]; ext <;> simp; omega⟩ hy
    · rw [ho.neg_one_zpow]; ring
  have hψS := (hinj.hasSum_iff hzero).mpr hS
  have hrow : HasSum (fun y : ℕ × ℤ ↦ 2 * (ζ ^ (2 * y.2) * (pp : K⸨X⸩) ^ (4 * y.2 ^ 2 - 4 * y.2) *
      qPochhammerInfInner (-((pp : K⸨X⸩) ^ (6 - 4 * y.2))) ((pp : K⸨X⸩) ^ 4) y.1))
      (ve_Hi (-ζ) * ve_j (pp ^ 2) x + ve_Hi ζ * ve_j (pp ^ 2) (-x)) := by
    refine hψS.congr_fun fun y ↦ ?_
    change _ = F (y.1, 2 * y.2 - y.1)
    rw [hFe]
    dsimp only
    rw [ve_term_R, ← ve_term_L hζ0, show ((y.1 : ℤ) + (2 * y.2 - y.1)) = 2 * y.2 by ring,
      (Even.neg_one_zpow ⟨y.2, by ring⟩ : (-1 : K⸨X⸩) ^ (2 * y.2) = 1)]
    ring
  set g : ℤ × ℕ → K⸨X⸩ := fun y ↦ 2 * (ζ ^ (2 * y.1) * (pp : K⸨X⸩) ^ (4 * y.1 ^ 2 - 4 * y.1) *
      qPochhammerInfInner (-((pp : K⸨X⸩) ^ (6 - 4 * y.1))) ((pp : K⸨X⸩) ^ 4) y.2) with hg
  have hsw : HasSum g (ve_Hi (-ζ) * ve_j (pp ^ 2) x + ve_Hi ζ * ve_j (pp ^ 2) (-x)) :=
    (Equiv.prodComm ℤ ℕ).hasSum_iff.mpr hrow
  have hfib : ∀ M : ℤ, HasSum (fun n : ℕ ↦ g (M, n)) (2 * (ζ ^ (2 * M) *
      (pp : K⸨X⸩) ^ (4 * M ^ 2 - 4 * M) * ((pp : K⸨X⸩) ^ (6 - 4 * M); (pp : K⸨X⸩) ^ 4)_∞)) :=
    fun M ↦ by
      have h := (hasSum_qPochhammerInf ((pp : K⸨X⸩) ^ (6 - 4 * M)) ve_tn4).mul_left
        (2 * (ζ ^ (2 * M) * (pp : K⸨X⸩) ^ (4 * M ^ 2 - 4 * M)))
      rw [show 2 * (ζ ^ (2 * M) * (pp : K⸨X⸩) ^ (4 * M ^ 2 - 4 * M) *
        ((pp : K⸨X⸩) ^ (6 - 4 * M); (pp : K⸨X⸩) ^ 4)_∞) = 2 * (ζ ^ (2 * M) *
          (pp : K⸨X⸩) ^ (4 * M ^ 2 - 4 * M)) * ((pp : K⸨X⸩) ^ (6 - 4 * M);
            (pp : K⸨X⸩) ^ 4)_∞ by ring]
      refine h.congr_fun fun n ↦ ?_
      simp only [hg]
      ring
  exact hsw.prod_fiberwise hfib

lemma ve_jr {t : K⸨X⸩} (ht : t ≠ 0) : ve_j ((pp : K⸨X⸩) ^ 2) t =
    (((pp : K⸨X⸩) ^ 2); pp ^ 2)_∞ * (t; (pp : K⸨X⸩) ^ 2)_∞ * ((pp : K⸨X⸩) ^ 2 / t; pp ^ 2)_∞ :=
  (ve_hasSum_j (pow_ne_zero _ pp_ne_zero) ve_tn2' ht).tsum_eq

lemma ve_tn_of {a : K⸨X⸩} (h : Valued.v a ≤ exp (-1)) : IsTopologicallyNilpotent a :=
  isTopologicallyNilpotent_of_valuation_le h

/-- `j_r(x)j_r(−x)·J·(1 − s²/ζ²) = J_r²·θ₁(−s²ζ²)·(1 − ζ²/s²)` at `x = ζ/s`. -/
lemma ve_jr_prod {ζ : K⸨X⸩} (hζv : Valued.v ζ = 1) :
    ve_j ((pp : K⸨X⸩) ^ 2) (ζ * (pp : K⸨X⸩)⁻¹) * ve_j ((pp : K⸨X⸩) ^ 2) (-(ζ * (pp : K⸨X⸩)⁻¹)) *
      ((pp : K⸨X⸩) ^ 4; pp ^ 4)_∞ * (1 - (pp : K⸨X⸩) ^ 2 / ζ ^ 2) =
      (((pp : K⸨X⸩) ^ 2; pp ^ 2)_∞) ^ 2 * ve_θ ((pp : K⸨X⸩) ^ 4) (-((pp : K⸨X⸩) ^ 2 * ζ ^ 2)) *
        (1 - ζ ^ 2 / (pp : K⸨X⸩) ^ 2) := by
  have hp := pp_ne_zero (K := K)
  have hζ0 : ζ ≠ 0 := by intro h; rw [h, map_zero] at hζv; exact zero_ne_one hζv
  have hx0 : ζ * (pp : K⸨X⸩)⁻¹ ≠ 0 := mul_ne_zero hζ0 (inv_ne_zero hp)
  rw [ve_jr hx0, ve_jr (neg_ne_zero.mpr hx0), ve_θ, neg_neg, ve_jQ (mul_ne_zero
    (pow_ne_zero _ hp) (pow_ne_zero _ hζ0))]
  have e1 : (pp : K⸨X⸩) ^ 2 / -(ζ * (pp : K⸨X⸩)⁻¹) = -((pp : K⸨X⸩) ^ 2 / (ζ * (pp : K⸨X⸩)⁻¹)) :=
    div_neg _
  rw [e1]
  have h1 := ve_poch_neg ve_tn2' (ζ * (pp : K⸨X⸩)⁻¹)
  have h2 := ve_poch_neg ve_tn2' ((pp : K⸨X⸩) ^ 2 / (ζ * (pp : K⸨X⸩)⁻¹))
  rw [← pow_mul, show 2 * 2 = 4 by rfl] at h1 h2
  have h3 := qPochhammerInf_eq_qPochhammer_mul_qPochhammerInf (a := ζ ^ 2 / (pp : K⸨X⸩) ^ 2) 1
    ve_tn4
  have h4 := qPochhammerInf_eq_qPochhammer_mul_qPochhammerInf
    (a := (pp : K⸨X⸩) ^ 2 / ζ ^ 2) 1 ve_tn4
  simp only [qPochhammer_one, pow_one] at h3 h4
  have e3 : ζ ^ 2 / (pp : K⸨X⸩) ^ 2 * pp ^ 4 = pp ^ 2 * ζ ^ 2 := by field_simp
  have e4 : (pp : K⸨X⸩) ^ 2 / ζ ^ 2 * pp ^ 4 = ((pp : K⸨X⸩) ^ 2 / (ζ * (pp : K⸨X⸩)⁻¹)) ^ 2 := by
    field_simp
  have e5 : (ζ * (pp : K⸨X⸩)⁻¹) ^ 2 = ζ ^ 2 / (pp : K⸨X⸩) ^ 2 := by
    rw [mul_pow, inv_pow, div_eq_mul_inv]
  have e6 : (pp : K⸨X⸩) ^ 4 / ((pp : K⸨X⸩) ^ 2 * ζ ^ 2) = pp ^ 2 / ζ ^ 2 := by field_simp
  have h5 := ve_poch_split ve_tn2' ((pp : K⸨X⸩) ^ 2)
  rw [← pow_add, ← pow_mul] at h5
  rw [e3] at h3
  rw [e4] at h4
  rw [e5] at h1
  rw [e6]
  linear_combination ((((pp : K⸨X⸩) ^ 2; pp ^ 2)_∞) ^ 2 * ((pp : K⸨X⸩) ^ 4; pp ^ 4)_∞ *
      (1 - (pp : K⸨X⸩) ^ 2 / ζ ^ 2)) * ((((pp : K⸨X⸩) ^ 2 / (ζ * (pp : K⸨X⸩)⁻¹)); pp ^ 2)_∞ *
        (-((pp : K⸨X⸩) ^ 2 / (ζ * (pp : K⸨X⸩)⁻¹)); pp ^ 2)_∞ * h1 +
      (ζ ^ 2 / (pp : K⸨X⸩) ^ 2; pp ^ 4)_∞ * h2 +
      (((pp : K⸨X⸩) ^ 2 / (ζ * (pp : K⸨X⸩)⁻¹)) ^ 2; pp ^ 4)_∞ * h3) -
    ((((pp : K⸨X⸩) ^ 2; pp ^ 2)_∞) ^ 2 * ((pp : K⸨X⸩) ^ 4; pp ^ 4)_∞ *
      ((pp : K⸨X⸩) ^ 2 * ζ ^ 2; pp ^ 4)_∞ * (1 - ζ ^ 2 / (pp : K⸨X⸩) ^ 2)) * h4

lemma ve_one_sub_ne {a : K⸨X⸩} (h : Valued.v a ≠ 1) : 1 - a ≠ 0 := fun h0 ↦
  h (by rw [← sub_eq_zero.mp h0]; exact map_one _)

lemma ve_key_ne (m : ℤ) : ((pp : K⸨X⸩) ^ (4 * m + 2); (pp : K⸨X⸩) ^ 4)_∞ ≠ 0 ∧
    ((pp : K⸨X⸩) ^ (2 - 4 * m); (pp : K⸨X⸩) ^ 4)_∞ ≠ 0 := by
  have hA := (isUnit_qPochhammerInf (a := (pp : K⸨X⸩) ^ 2) ve_tn2' ve_tn4).ne_zero
  have h : (-1 : K⸨X⸩) ^ m * (((pp : K⸨X⸩) ^ 2; (pp : K⸨X⸩) ^ 4)_∞) ^ 2 ≠ 0 :=
    mul_ne_zero (zpow_ne_zero _ (by norm_num)) (pow_ne_zero _ hA)
  rw [ve_key] at h
  exact ⟨right_ne_zero_of_mul (left_ne_zero_of_mul h), right_ne_zero_of_mul h⟩

/-- Identity (1) of the proof of Lemma P65, with `S` twice the even part. -/
lemma ve_Psi_eq {ζ : K⸨X⸩} (h2 : (2 : K⸨X⸩) ≠ 0) (hζ0 : ζ ≠ 0) (hζv : Valued.v ζ = 1) :
    ve_Ψ ((pp : K⸨X⸩) ^ 4) (pp ^ 2) ((pp : K⸨X⸩) ^ 2 * -ζ ^ 2) * ζ ^ 2 *
      (((pp : K⸨X⸩) ^ 2; (pp : K⸨X⸩) ^ 4)_∞ * 2) =
      ve_Hi (-ζ) * ve_j (pp ^ 2) (ζ * (pp : K⸨X⸩)⁻¹) +
        ve_Hi ζ * ve_j (pp ^ 2) (-(ζ * (pp : K⸨X⸩)⁻¹)) := by
  have hp := pp_ne_zero (K := K)
  have hA := (isUnit_qPochhammerInf (a := (pp : K⸨X⸩) ^ 2) ve_tn2' ve_tn4).ne_zero
  set A := ((pp : K⸨X⸩) ^ 2; (pp : K⸨X⸩) ^ 4)_∞ with hAd
  set S := ve_Hi (-ζ) * ve_j (pp ^ 2) (ζ * (pp : K⸨X⸩)⁻¹) +
    ve_Hi ζ * ve_j (pp ^ 2) (-(ζ * (pp : K⸨X⸩)⁻¹))
  have hc : A * ζ⁻¹ ^ 2 * (1 / A) ^ 2 * 2⁻¹ * (A * 2) * ζ ^ 2 = 1 := by field_simp
  have h := ((ve_even_hasSum hζ0 hζv).mul_left (A * ζ⁻¹ ^ 2 * (1 / A) ^ 2 * 2⁻¹))
  have h' := (Equiv.addRight (1 : ℤ)).hasSum_iff.mpr h
  have hΨ : ve_Ψ ((pp : K⸨X⸩) ^ 4) (pp ^ 2) ((pp : K⸨X⸩) ^ 2 * -ζ ^ 2) =
      A * ζ⁻¹ ^ 2 * (1 / A) ^ 2 * 2⁻¹ * S := by
    rw [ve_Ψ]
    refine (h'.congr_fun fun m ↦ ?_).tsum_eq
    simp only [Function.comp_apply, Equiv.coe_addRight]
    obtain ⟨n1, n2⟩ := ve_key_ne (K := K) m
    have hk := ve_key (K := K) m
    have e0 : (pp : K⸨X⸩) ^ 2 * ((pp : K⸨X⸩) ^ 4) ^ m = pp ^ (4 * m + 2) := by
      rw [ve_q4z, ← zpow_natCast (pp : K⸨X⸩) 2, ve_pz]; push_cast; ring_nf
    rw [ve_pb, e0, ve_q4z, show 6 - 4 * (m + 1) = 2 - 4 * m by ring, ← hAd]
    have hf := ve_f_two m
    have e1 : ((pp : K⸨X⸩) ^ 2 * -ζ ^ 2) ^ m =
        (-1) ^ m * pp ^ (2 * m) * ζ ^ (2 * m) := by
      rw [neg_eq_neg_one_mul, mul_left_comm, mul_zpow, mul_zpow, ← zpow_natCast ζ 2,
        ← zpow_natCast (pp : K⸨X⸩) 2, ← zpow_mul, ← zpow_mul]; push_cast; ring
    have e2 : ζ ^ (2 * (m + 1)) = ζ ^ (2 * m) * ζ ^ 2 := by
      rw [show 2 * (m + 1) = 2 * m + 2 by ring, zpow_add₀ hζ0]; rfl
    have e3 : (pp : K⸨X⸩) ^ (4 * (m + 1) ^ 2 - 4 * (m + 1)) =
        pp ^ (2 * m ^ 2) * pp ^ (4 * ve_f m) * pp ^ (2 * m) := by
      rw [ve_pz, ve_pz]; congr 1; linear_combination (-2) * hf
    rw [e1, e2, e3]
    field_simp
    linear_combination hk
  rw [hΨ]
  field_simp

lemma ve_two_ne' (h2 : (2 : K) ≠ 0) : (2 : K⸨X⸩) ≠ 0 := by
  rw [← (map_ofNat HahnSeries.C 2 : HahnSeries.C (2 : K) = (2 : K⸨X⸩))]
  exact fun h ↦ h2 (HahnSeries.C_injective (h.trans (map_zero _).symm))

/-- **v90 Lemma P65** (the connection formula at `μ = r = Q^{1/2}`):
`R_r(z) = ½J·[Hi(−ζ)/j_r(−ζQ^{−1/4}) + Hi(ζ)/j_r(ζQ^{−1/4})]`, `z = −ζ²`.

Here `R_μ` is `ve_RA` of `MockTheta.V90P64`, defined as in the addendum through `φ̂₋₁`.

Scope: formal (`X`-adic) model with `Q^{1/4} = X`, so `Q = X⁴`, `r = X²`; `ζ` any element of
`K⸨X⸩` of valuation `1` (every nonzero constant of `K` is one); `char K ≠ 2` for the `½`. The
denominators `j_r(±ζQ^{−1/4})` are shown to be nonzero. [formalises: v90 Lemma P65] -/
theorem lemmaP65 (h2 : (2 : K) ≠ 0) {ζ : K⸨X⸩} (hζv : Valued.v ζ = 1) :
    ve_RA ((pp : K⸨X⸩) ^ 4) (pp ^ 2) (-ζ ^ 2) = 2⁻¹ * ((pp : K⸨X⸩) ^ 4; pp ^ 4)_∞ *
      (ve_Hi (-ζ) / ve_j (pp ^ 2) (-(ζ * (pp : K⸨X⸩)⁻¹)) +
        ve_Hi ζ / ve_j (pp ^ 2) (ζ * (pp : K⸨X⸩)⁻¹)) := by
  have hp := pp_ne_zero (K := K)
  have h2' := ve_two_ne' h2
  have hζ0 : ζ ≠ 0 := by intro h; rw [h, map_zero] at hζv; exact zero_ne_one hζv
  have hq4 : Valued.v ((pp : K⸨X⸩) ^ 4) ≤ exp (-1) := by
    rw [v_pp_pow, exp_le_exp]; norm_num
  have hJ := (isUnit_qPochhammerInf (a := (pp : K⸨X⸩) ^ 4) ve_tn4 ve_tn4).ne_zero
  have hA := (isUnit_qPochhammerInf (a := (pp : K⸨X⸩) ^ 2) ve_tn2' ve_tn4).ne_zero
  have hv2 : Valued.v ((pp : K⸨X⸩) ^ 2 * ζ ^ 2) = exp (-2) := by
    rw [map_mul, v_pp_pow, map_pow, hζv, one_pow, mul_one]; rfl
  have hθ : ve_θ ((pp : K⸨X⸩) ^ 4) ((pp : K⸨X⸩) ^ 2 * -ζ ^ 2) ≠ 0 := by
    have hw0 : (pp : K⸨X⸩) ^ 2 * ζ ^ 2 ≠ 0 := mul_ne_zero (pow_ne_zero _ hp) (pow_ne_zero _ hζ0)
    rw [ve_θ, mul_neg, neg_neg, ve_jQ hw0]
    refine mul_ne_zero (mul_ne_zero hJ (isUnit_qPochhammerInf (ve_tn_of (by
      rw [hv2, exp_le_exp]; norm_num)) ve_tn4).ne_zero) (isUnit_qPochhammerInf (ve_tn_of ?_)
        ve_tn4).ne_zero
    rw [map_div₀, hv2, v_pp_pow, ← exp_sub, exp_le_exp]; norm_num
  have hμ : ∀ n : ℤ, ∀ j : ℕ,
      1 - (pp : K⸨X⸩) ^ 2 * ((pp : K⸨X⸩) ^ 4) ^ (-n - 1) * ((pp : K⸨X⸩) ^ 4) ^ j ≠ 0 := by
    intro n j
    refine ve_one_sub_ne ?_
    rw [map_mul, map_mul, v_pp_pow, map_zpow₀, v_pp_pow, map_pow, v_pp_pow, ← exp_zsmul,
      ← exp_nsmul, ← exp_add, ← exp_add, ← exp_zero]
    intro h
    have := exp_injective h
    simp only [smul_eq_mul, nsmul_eq_mul] at this
    push_cast at this
    omega
  rw [ve_RA_eq hq4 (pow_ne_zero _ hp) hμ, ve_R_eq (pow_ne_zero _ hp) (pow_ne_zero _ hp)
    (neg_ne_zero.mpr (pow_ne_zero _ hζ0)) hθ hA]
  have hΨ := ve_Psi_eq h2' hζ0 hζv
  have hpr := ve_jr_prod hζv
  have hsp := ve_poch_split ve_tn2' ((pp : K⸨X⸩) ^ 2)
  rw [← pow_add, ← pow_mul] at hsp
  norm_num at hsp
  rw [mul_neg] at hΨ hθ ⊢
  have hs1 : 1 - ζ ^ 2 / (pp : K⸨X⸩) ^ 2 ≠ 0 := ve_one_sub_ne (by
    rw [map_div₀, map_pow, hζv, v_pp_pow]; simp)
  have hs2 : 1 - (pp : K⸨X⸩) ^ 2 / ζ ^ 2 ≠ 0 := ve_one_sub_ne (by
    rw [map_div₀, v_pp_pow, map_pow, hζv]; simp)
  have hjj : ve_j (pp ^ 2) (ζ * (pp : K⸨X⸩)⁻¹) * ve_j (pp ^ 2) (-(ζ * (pp : K⸨X⸩)⁻¹)) ≠ 0 := by
    intro h
    rw [h, zero_mul, zero_mul, hsp] at hpr
    exact mul_ne_zero (mul_ne_zero (pow_ne_zero _ (mul_ne_zero hA hJ)) hθ) hs1 hpr.symm
  have hj1 := left_ne_zero_of_mul hjj
  have hj2 := right_ne_zero_of_mul hjj
  rw [hsp] at hpr
  generalize ζ * (pp : K⸨X⸩)⁻¹ = x at hpr hj1 hj2 hΨ ⊢
  have hz2 : ζ ^ 2 ≠ 0 := pow_ne_zero _ hζ0
  have hp2 : (pp : K⸨X⸩) ^ 2 ≠ 0 := pow_ne_zero _ hp
  have hpr' : ve_j (pp ^ 2) x * ve_j (pp ^ 2) (-x) *
      ((pp : K⸨X⸩) ^ 4; pp ^ 4)_∞ * (ζ ^ 2 - pp ^ 2) * pp ^ 2 =
      (((pp : K⸨X⸩) ^ 2; pp ^ 4)_∞ * ((pp : K⸨X⸩) ^ 4; pp ^ 4)_∞) ^ 2 *
        ve_θ (pp ^ 4) (-((pp : K⸨X⸩) ^ 2 * ζ ^ 2)) * (pp ^ 2 - ζ ^ 2) * ζ ^ 2 := by
    field_simp at hpr
    linear_combination ((pp : K⸨X⸩) ^ 4; pp ^ 4)_∞ * hpr
  have hzp : ζ ^ 2 - (pp : K⸨X⸩) ^ 2 ≠ 0 := fun h ↦ hs1 (by
    rw [sub_eq_zero.mp h, div_self hp2, sub_self])
  have hk := mul_ne_zero (mul_ne_zero hJ hzp) hp2
  field_simp
  refine sub_eq_zero.mp ((mul_eq_zero.mp (?_ : (_ - _) * (((pp : K⸨X⸩) ^ 4; pp ^ 4)_∞ *
    (ζ ^ 2 - (pp : K⸨X⸩) ^ 2) * pp ^ 2) = 0)).resolve_right hk)
  linear_combination (-2 * (pp : K⸨X⸩) ^ 2 * ve_Ψ (pp ^ 4) (pp ^ 2) (-((pp : K⸨X⸩) ^ 2 * ζ ^ 2)))
    * hpr' + (((pp : K⸨X⸩) ^ 4; pp ^ 4)_∞ * ve_θ (pp ^ 4) (-((pp : K⸨X⸩) ^ 2 * ζ ^ 2)) *
      ((pp : K⸨X⸩) ^ 2; pp ^ 4)_∞ * (((pp : K⸨X⸩) ^ 4; pp ^ 4)_∞ *
        (ζ ^ 2 - (pp : K⸨X⸩) ^ 2) * pp ^ 2)) * hΨ

end MockTheta.V90
