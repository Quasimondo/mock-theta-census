module

public import MockTheta.N77R10T322
public import QSeries.Analytic.CuspAsy
import Mathlib.Tactic

/-!
# The plus terms at `k = 1` with exact constants

At `p = e^{−t}`, `Re t > 0`: `α₊ℋ(+1)` and `β₊ℋ(+1/p)` are both `K·t^{1/2}e^{5π²/(42t)}(1 + O(|t|))`
with `K > 0` (`CuspAsy`), so their sum does not cancel anywhere in a sector; hence Theorem 322 (3)
for `G(+1)` on the whole sector `|arg t| ≤ 45°`, given Lemma P391 at `k = 1`.
-/

open Complex Finset QSeries.Analytic QSeries.Modular
open scoped QTheory Real

@[expose] public section

noncomputable section

namespace MockTheta.N77

open MockTheta.N74 MockTheta.N65

lemma n77_r10_k1_epow (t : ℂ) (n : ℕ) : cexp (-t) ^ n = cexp (-((n : ℂ) * t)) := by
  rw [← Complex.exp_nat_mul]; ring_nf

/-- The pair `(p^a; p²⁸)_∞(p^{28−a}; p²⁸)_∞` at `p = e^{−t}`. -/
lemma n77_r10_k1_pair (a : ℕ) (ha0 : 0 < a) (ha : a < 28) :
    CuspAsy (fun t ↦ (cexp (-t) ^ a; cexp (-t) ^ 28)_∞ * (cexp (-t) ^ (28 - a); cexp (-t) ^ 28)_∞)
      (2 * Real.sin (π * (a / 28))) 0 (-(π ^ 2 / 84)) := by
  have hl : (0 : ℝ) < 28 := by norm_num
  set c : ℝ := a / 28 with hc
  have hc0 : 0 < c := by positivity
  have hc1 : c < 1 := by rw [hc, div_lt_one (by norm_num)]; exact_mod_cast ha
  refine ⟨by
      have := Real.sin_pos_of_pos_of_lt_pi (x := π * c) (by positivity) (by nlinarith [Real.pi_pos])
      linarith,
    fun t ↦ cexp (((28 : ℝ) : ℂ) * ((c : ℂ) ^ 2 - c + 1 / 6) / 2 * t) * n77_r9_Rp 28 c t,
    (OnePlusO.cexp_mul _).mul (n77_r9_Rp_onePlusO hl c), fun t ht ↦ ?_⟩
  have h := pairPlus_t hl ht (c : ℂ)
  have e1 : cexp (-t) ^ a = cexp (-((c : ℂ) * ((28 : ℝ) : ℂ) * t)) := by
    rw [n77_r10_k1_epow, hc]; push_cast; ring_nf
  have e2 : cexp (-t) ^ (28 - a) = cexp (-((1 - (c : ℂ)) * ((28 : ℝ) : ℂ) * t)) := by
    rw [n77_r10_k1_epow, hc, Nat.cast_sub ha.le]; push_cast; ring_nf
  have e3 : cexp (-t) ^ 28 = cexp (-(((28 : ℝ) : ℂ) * t)) := by
    rw [n77_r10_k1_epow]; push_cast; ring_nf
  beta_reduce
  rw [e1, e2, e3, h, zpow_zero, mul_one]
  have ht0 : t ≠ 0 := CuspAsy.ne_zero_of_re ht
  rw [show -(π ^ 2 / (3 * ((28 : ℝ) : ℂ) * t)) +
      ((28 : ℝ) : ℂ) * ((c : ℂ) ^ 2 - c + 1 / 6) / 2 * t =
      ((-(π ^ 2 / 84) : ℝ) : ℂ) / t + ((28 : ℝ) : ℂ) * ((c : ℂ) ^ 2 - c + 1 / 6) / 2 * t by
    push_cast; field_simp; ring, Complex.exp_add]
  simp only [n77_r9_Rp]; push_cast; ring

/-- `(p¹⁴; p²⁸)_∞` at `p = e^{−t}`. -/
lemma n77_r10_k1_half :
    CuspAsy (fun t ↦ (cexp (-t) ^ 14; cexp (-t) ^ 28)_∞) √2 0 (-(π ^ 2 / 168)) := by
  have hl : (0 : ℝ) < 28 := by norm_num
  refine ⟨by positivity, fun t ↦ cexp (-(((28 : ℝ) : ℂ) / 48) * t) * n77_r9_N 28 t,
    (OnePlusO.cexp_mul _).mul (n77_r9_N_onePlusO hl), fun t ht ↦ ?_⟩
  have h := weberOne_t hl ht
  have e1 : cexp (-t) ^ 14 = cexp (-(1 / 2 * ((28 : ℝ) : ℂ) * t)) := by
    rw [n77_r10_k1_epow]; push_cast; ring_nf
  have e3 : cexp (-t) ^ 28 = cexp (-(((28 : ℝ) : ℂ) * t)) := by
    rw [n77_r10_k1_epow]; push_cast; ring_nf
  have ht0 : t ≠ 0 := CuspAsy.ne_zero_of_re ht
  beta_reduce
  rw [e1, e3, h, zpow_zero, mul_one]
  rw [show -(π ^ 2 / (6 * ((28 : ℝ) : ℂ) * t)) - ((28 : ℝ) : ℂ) * t / 48 =
      ((-(π ^ 2 / 168) : ℝ) : ℂ) / t + -(((28 : ℝ) : ℂ) / 48) * t by
    push_cast; field_simp; ring, Complex.exp_add]
  simp only [n77_r9_N]; ring

/-- `E_d = (p^d; p^d)_∞` at `p = e^{−t}`. -/
lemma n77_r10_k1_E (d : ℕ) (hd : 0 < d) :
    CuspAsy (fun t ↦ n77_r9_E (cexp (-t)) d) (((d : ℝ) / (2 * π)) ^ (1 / 2 : ℝ))⁻¹ (-1)
      (-(π ^ 2 / (6 * d))) := by
  have hl : (0 : ℝ) < d := by exact_mod_cast hd
  set r : ℝ := (d : ℝ) / (2 * π) with hr
  have hr0 : 0 < r := by positivity
  refine ⟨by positivity, fun t ↦ cexp ((((d : ℝ) : ℂ) / 24) * t) * n77_r9_Q d t,
    (OnePlusO.cexp_mul _).mul (n77_r9_Q_onePlusO hl), fun t ht ↦ ?_⟩
  have h := eta_t hl ht
  have ht0 : t ≠ 0 := CuspAsy.ne_zero_of_re ht
  have hs : (((d : ℝ) : ℂ) * t / (2 * π)) ^ (1 / 2 : ℂ) =
      ((r ^ (1 / 2 : ℝ) : ℝ) : ℂ) * cuspU t := by
    rw [show ((d : ℝ) : ℂ) * t / (2 * π) = (r : ℂ) * t by rw [hr]; push_cast; ring,
      Complex.mul_cpow, Complex.ofReal_cpow hr0.le, cuspU]
    · push_cast; rfl
    · rw [Complex.arg_ofReal_of_nonneg hr0.le, zero_add]
      exact ⟨Complex.neg_pi_lt_arg t, Complex.arg_le_pi t⟩
  rw [hs] at h
  have hc0 : ((r ^ (1 / 2 : ℝ) : ℝ) : ℂ) ≠ 0 := by
    exact_mod_cast (by positivity : 0 < r ^ (1 / 2 : ℝ)).ne'
  have hu := cuspU_ne ht0
  have e : n77_r9_E (cexp (-t)) d =
      (cexp (-(((d : ℝ) : ℂ) * t)); cexp (-(((d : ℝ) : ℂ) * t)))_∞ := by
    rw [n77_r9_E, n77_r10_k1_epow]; push_cast; rfl
  beta_reduce
  rw [e, eq_comm, ← mul_right_inj' (mul_ne_zero hc0 hu), h, zpow_neg, zpow_one]
  rw [show -(π ^ 2 / (6 * ((d : ℝ) : ℂ) * t)) + ((d : ℝ) : ℂ) * t / 24 =
      ((-(π ^ 2 / (6 * d)) : ℝ) : ℂ) / t + (((d : ℝ) : ℂ) / 24) * t by
    push_cast; field_simp, Complex.exp_add]
  simp only [n77_r9_Q]; push_cast at hc0 ⊢; field_simp

/-- `1 − e^{−t} = t(1 + O(|t|))`. -/
lemma n77_r10_k1_one_sub : CuspAsy (fun t ↦ 1 - cexp (-t)) 1 2 0 := by
  refine ⟨one_pos, _, CuspRate.onePlusO_one_sub_cexp_div (l := 1) one_pos, fun t ht ↦ ?_⟩
  have ht0 : t ≠ 0 := CuspAsy.ne_zero_of_re ht
  rw [show (2 : ℤ) = ((2 : ℕ) : ℤ) from rfl, zpow_natCast, cuspU_sq]
  push_cast; field_simp; simp

/-- `e^{−t} = 1 + O(|t|)`. -/
lemma n77_r10_k1_p : CuspAsy (fun t ↦ cexp (-t)) 1 0 0 :=
  (CuspAsy.of_onePlusO (OnePlusO.cexp_mul (-1))).congr fun t _ ↦ by ring_nf

lemma n77_r10_k1_cusp (h : ℤ) (t : ℂ) : cuspQ h 1 t = cexp (-t) := by
  rw [cuspQ, show ((h : ℂ) / ((1 : ℕ) : ℂ)) = (h : ℂ) by simp, qOf_int, one_mul]

lemma n77_r10_k1_ne {t : ℂ} (ht : 0 < t.re) (n : ℕ) (hn : 1 ≤ n) :
    (cexp (-t) ^ n; cexp (-t) ^ 28)_∞ ≠ 0 := by
  have hp : ‖cexp (-t)‖ < 1 := by
    rw [Complex.norm_exp, Real.exp_lt_one_iff, neg_re]; linarith
  exact n77_r9_poch_ne hp (n77_r9_np_lt hp n hn) (n77_r9_np hp 28 (by norm_num))

lemma n77_r10_k1_Ene {t : ℂ} (ht : 0 < t.re) (d : ℕ) (hd : 1 ≤ d) :
    n77_r9_E (cexp (-t)) d ≠ 0 := by
  have hp : ‖cexp (-t)‖ < 1 := by
    rw [Complex.norm_exp, Real.exp_lt_one_iff, neg_re]; linarith
  exact n77_r9_poch_ne hp (n77_r9_np_lt hp d hd) (n77_r9_np hp d hd)

/-- `α₊ℋ(+1) = K·t^{1/2}e^{5π²/(42t)}(1 + O(|t|))` at `k = 1`, `K > 0`. -/
theorem n77_r10_k1_AH (h : ℤ) : ∃ K : ℝ, CuspAsy (n77_r10_AH h 1) K 1 (5 * π ^ 2 / 42) := by
  have P := fun a ha0 ha ↦ n77_r10_k1_pair a ha0 ha
  have hD := (((((P 3 (by norm_num) (by norm_num)).mul (P 4 (by norm_num) (by norm_num))).mul
    (P 5 (by norm_num) (by norm_num))).mul (P 7 (by norm_num) (by norm_num))).mul
      (P 8 (by norm_num) (by norm_num))).mul (P 9 (by norm_num) (by norm_num)) |>.mul
        (P 11 (by norm_num) (by norm_num))
  have hα := n77_r10_k1_half.div hD
  have hH := (((n77_r10_k1_one_sub.const_mul two_pos).mul
    ((n77_r10_k1_E 4 (by norm_num)).pow 3)).div ((n77_r10_k1_E 2 (by norm_num)).pow 2))
  refine ⟨_, ((hα.mul hH).congr fun t ht ↦ ?_).of_eq rfl (by norm_num) (by push_cast; ring)⟩
  simp only [n77_r10_AH, n77_r10_k1_cusp]
  set p := cexp (-t)
  have hp : ‖p‖ < 1 := by
    simp only [p]; rw [Complex.norm_exp, Real.exp_lt_one_iff, neg_re]; linarith
  have hp0 : p ≠ 0 := Complex.exp_ne_zero _
  obtain ⟨hA, -⟩ := n77_r9_M21_analytic hp
  obtain ⟨hH1, -⟩ := n77_r9_H_eta hp0 hp
  have hE2 := n77_r10_k1_Ene ht 2 (by norm_num)
  have hprod : ∏ a ∈ ({3, 4, 5, 7, 8, 9, 11, 17, 19, 20, 21, 23, 24, 25} : Finset ℕ),
      (p ^ a; p ^ 28)_∞ = (p ^ 3; p ^ 28)_∞ * (p ^ (28 - 3); p ^ 28)_∞ *
        ((p ^ 4; p ^ 28)_∞ * (p ^ (28 - 4); p ^ 28)_∞) *
        ((p ^ 5; p ^ 28)_∞ * (p ^ (28 - 5); p ^ 28)_∞) *
        ((p ^ 7; p ^ 28)_∞ * (p ^ (28 - 7); p ^ 28)_∞) *
        ((p ^ 8; p ^ 28)_∞ * (p ^ (28 - 8); p ^ 28)_∞) *
        ((p ^ 9; p ^ 28)_∞ * (p ^ (28 - 9); p ^ 28)_∞) *
        ((p ^ 11; p ^ 28)_∞ * (p ^ (28 - 11); p ^ 28)_∞) := by
    simp (config := { decide := true }) only [Finset.prod_insert, Finset.mem_insert,
      Finset.mem_singleton, Finset.prod_singleton]
    norm_num; ring
  have hne : ∏ a ∈ ({3, 4, 5, 7, 8, 9, 11, 17, 19, 20, 21, 23, 24, 25} : Finset ℕ),
      (p ^ a; p ^ 28)_∞ ≠ 0 :=
    prod_ne_zero_iff.2 fun a ha ↦ n77_r10_k1_ne ht a (by fin_cases ha <;> norm_num)
  rw [hprod] at hA hne
  rw [(eq_div_iff hne).2 hA, (eq_div_iff (pow_ne_zero 2 hE2)).2 hH1]
  push_cast; ring

/-- `β₊ℋ(+1/p) = K·t^{1/2}e^{5π²/(42t)}(1 + O(|t|))` at `k = 1`, `K > 0`. -/
theorem n77_r10_k1_BH (h : ℤ) : ∃ K : ℝ, CuspAsy (n77_r10_BH h 1) K 1 (5 * π ^ 2 / 42) := by
  have P := fun a ha0 ha ↦ n77_r10_k1_pair a ha0 ha
  have hD := (((((P 2 (by norm_num) (by norm_num)).mul (P 4 (by norm_num) (by norm_num))).mul
    (P 6 (by norm_num) (by norm_num))).mul (P 10 (by norm_num) (by norm_num))).mul
      (P 12 (by norm_num) (by norm_num))).mul n77_r10_k1_half |>.mul
        (P 10 (by norm_num) (by norm_num))
  have hβ := n77_r10_k1_p.div hD
  have hH := ((n77_r10_k1_one_sub.mul ((n77_r10_k1_E 2 (by norm_num)).pow 7)).div
    (((n77_r10_k1_E 1 (by norm_num)).pow 3).mul ((n77_r10_k1_E 4 (by norm_num)).pow 3)))
  refine ⟨_, ((hβ.mul hH).congr fun t ht ↦ ?_).of_eq rfl (by norm_num) (by push_cast; ring)⟩
  simp only [n77_r10_BH, n77_r10_k1_cusp]
  set p := cexp (-t)
  have hp : ‖p‖ < 1 := by
    simp only [p]; rw [Complex.norm_exp, Real.exp_lt_one_iff, neg_re]; linarith
  have hp0 : p ≠ 0 := Complex.exp_ne_zero _
  obtain ⟨-, hB, -⟩ := n77_r9_M21_analytic hp
  obtain ⟨-, hH1p, -⟩ := n77_r9_H_eta hp0 hp
  have hE1 := n77_r10_k1_Ene ht 1 le_rfl
  have hE4 := n77_r10_k1_Ene ht 4 (by norm_num)
  have hf : (range 14).filter (fun m ↦ m ≠ 0 ∧ m ≠ 4 ∧ m ≠ 10) =
      {1, 2, 3, 5, 6, 7, 8, 9, 11, 12, 13} := by decide
  have hprod : (∏ m ∈ (range 14).filter (fun m ↦ m ≠ 0 ∧ m ≠ 4 ∧ m ≠ 10),
      ((p ^ 2) ^ m; (p ^ 2) ^ 14)_∞) * (((p ^ 2) ^ 5; (p ^ 2) ^ 14)_∞ *
        ((p ^ 2) ^ 9; (p ^ 2) ^ 14)_∞) =
      (p ^ 2; p ^ 28)_∞ * (p ^ (28 - 2); p ^ 28)_∞ *
        ((p ^ 4; p ^ 28)_∞ * (p ^ (28 - 4); p ^ 28)_∞) *
        ((p ^ 6; p ^ 28)_∞ * (p ^ (28 - 6); p ^ 28)_∞) *
        ((p ^ 10; p ^ 28)_∞ * (p ^ (28 - 10); p ^ 28)_∞) *
        ((p ^ 12; p ^ 28)_∞ * (p ^ (28 - 12); p ^ 28)_∞) * (p ^ 14; p ^ 28)_∞ *
        ((p ^ 10; p ^ 28)_∞ * (p ^ (28 - 10); p ^ 28)_∞) := by
    rw [hf]
    simp (config := { decide := true }) only [Finset.prod_insert, Finset.mem_insert,
      Finset.mem_singleton, Finset.prod_singleton]
    simp only [← pow_mul, Nat.reduceMul, Nat.reduceSub]; ring
  have hne : (∏ m ∈ (range 14).filter (fun m ↦ m ≠ 0 ∧ m ≠ 4 ∧ m ≠ 10),
      ((p ^ 2) ^ m; (p ^ 2) ^ 14)_∞) * (((p ^ 2) ^ 5; (p ^ 2) ^ 14)_∞ *
        ((p ^ 2) ^ 9; (p ^ 2) ^ 14)_∞) ≠ 0 := by
    rw [hprod]
    simp only [ne_eq, mul_eq_zero, not_or]
    refine ⟨⟨⟨⟨⟨⟨⟨?_, ?_⟩, ?_, ?_⟩, ?_, ?_⟩, ?_, ?_⟩, ?_, ?_⟩, ?_⟩, ?_, ?_⟩ <;>
      exact n77_r10_k1_ne ht _ (by norm_num)
  have hB' : n74_n_β 1 p = p / ((∏ m ∈ (range 14).filter (fun m ↦ m ≠ 0 ∧ m ≠ 4 ∧ m ≠ 10),
      ((p ^ 2) ^ m; (p ^ 2) ^ 14)_∞) * (((p ^ 2) ^ 5; (p ^ 2) ^ 14)_∞ *
        ((p ^ 2) ^ 9; (p ^ 2) ^ 14)_∞)) := by
    rw [eq_div_iff hne, ← mul_assoc]; exact hB
  rw [hB', hprod, (eq_div_iff (mul_ne_zero (pow_ne_zero 3 hE1) (pow_ne_zero 3 hE4))).2 hH1p]

lemma n77_r10_re_div (a : ℝ) (t : ℂ) : ((a : ℂ) / t).re = a * (1 / t).re := by
  rw [div_eq_mul_one_div, Complex.re_ofReal_mul]

/-- **v281 Theorem 322 (3) for `G(+1)` on the whole sector**, given Lemma P391 at `k = 1`: for
`p = e^{−t}`, `|arg t| ≤ 45°`, `log|G(+1)| = 5π² cos α/(42|t|) + ½ log|t| + O(1)` (the plus terms
`α₊ℋ(+1)`, `β₊ℋ(+1/p)` have positive constants, so they never cancel). -/
theorem n77_r10_T322_three_plus_sec {h : ℤ} (hP : n77_r10_P391 h 1) :
    ∃ C δ : ℝ, 0 < δ ∧ ∀ t : ℂ, n77_r10_Sec t → ‖t‖ < δ →
      n74_d_G 1 (cuspQ h 1 t) ≠ 0 ∧
      |Real.log ‖n74_d_G 1 (cuspQ h 1 t)‖ - (5 * π ^ 2 / (42 * t)).re -
        1 / 2 * Real.log ‖t‖| ≤ C := by
  have hε : (1 : ℂ) = 1 ∨ (1 : ℂ) = -1 := Or.inl rfl
  obtain ⟨KA, hA⟩ := n77_r10_k1_AH h
  obtain ⟨KB, hB⟩ := n77_r10_k1_BH h
  obtain ⟨hK, g, hg, he⟩ := hA.add hB
  set K := KA + KB
  set x : ℝ := 5 * π ^ 2 / 42
  obtain ⟨Cg, δg, hδg, Hg⟩ := hg (1 / 2) (by norm_num)
  obtain ⟨K', δ', hδ', H'⟩ := n77_r10_T322_one hP hε
  set c := ‖n77_r10_C 1 h 1‖
  set A := 2 * (c + |K'|) / K
  have hA0 : 0 ≤ A := by positivity
  refine ⟨1 + (|Real.log K| + Real.log 2),
    min (min δg δ') (min 1 (min (1 / (2 * |Cg| + 1)) (1 / (4 * A ^ 2 + 1)))), by positivity,
    fun t hS ht ↦ ?_⟩
  have htg : ‖t‖ < δg := ht.trans_le ((min_le_left _ _).trans (min_le_left _ _))
  have ht' : ‖t‖ < δ' := ht.trans_le ((min_le_left _ _).trans (min_le_right _ _))
  have ht1 : ‖t‖ < 1 := ht.trans_le ((min_le_right _ _).trans (min_le_left _ _))
  have htC : ‖t‖ < 1 / (2 * |Cg| + 1) := ht.trans_le ((min_le_right _ _).trans
    ((min_le_right _ _).trans (min_le_left _ _)))
  have htA : ‖t‖ < 1 / (4 * A ^ 2 + 1) := ht.trans_le ((min_le_right _ _).trans
    ((min_le_right _ _).trans (min_le_right _ _)))
  have hre := n77_r10_Sec_re hS
  have ht0 : 0 < ‖t‖ := norm_pos_iff.2 hS.1
  have hri := n77_r10_re_inv hS
  have hri0 : 0 < (1 / t).re := lt_of_lt_of_le (by positivity) hri
  -- `g`
  have hg1 := Hg t hS.1 (by linarith [n77_r10_Sec_norm hS]) htg
  have hgs : ‖g t - 1‖ ≤ 1 / 2 := by
    refine hg1.trans ?_
    rw [lt_div_iff₀ (by positivity)] at htC
    nlinarith [abs_nonneg Cg, le_abs_self Cg]
  have hglo : 1 / 2 ≤ ‖g t‖ := by
    have := norm_sub_norm_le (1 : ℂ) (g t); rw [norm_one, norm_sub_rev] at this; linarith
  have hghi : ‖g t‖ ≤ 2 := by
    have := norm_le_norm_add_norm_sub' (g t) 1; rw [norm_one] at this; linarith
  -- the plus terms
  set M := n77_r10_AH h 1 t + n77_r10_BH h 1 t
  have hM : M = K * cuspU t ^ (1 : ℤ) * cexp (x / t) * g t := he t hre
  have hu0 : cuspU t ≠ 0 := cuspU_ne hS.1
  have hun : ‖cuspU t‖ ^ 2 = ‖t‖ := by rw [← norm_pow, cuspU_sq]
  have hu : 0 < ‖cuspU t‖ := norm_pos_iff.2 hu0
  have hex : ‖cexp (x / t)‖ = Real.exp (x * (1 / t).re) := by
    rw [Complex.norm_exp, n77_r10_re_div]
  have hMn : ‖M‖ = K * ‖cuspU t‖ * Real.exp (x * (1 / t).re) * ‖g t‖ := by
    rw [hM, zpow_one, norm_mul, norm_mul, norm_mul, Complex.norm_real,
      Real.norm_of_nonneg hK.le, hex]
  have hg0 : 0 < ‖g t‖ := by linarith
  have hM0 : M ≠ 0 := by
    rw [← norm_pos_iff, hMn]; positivity
  -- `G′(+1)`
  have h1 := H' t hS ht'
  simp only [↓reduceIte] at h1
  have hE : ‖cexp (n77_r10_X 1 t)‖ ≤ Real.exp (x * (1 / t).re) := by
    rw [Complex.norm_exp, n77_r10_X, show (π ^ 2 / (20 * ((1 : ℕ) : ℂ) ^ 2 * t)) =
      ((π ^ 2 / 20 : ℝ) : ℂ) / t by push_cast; ring, n77_r10_re_div]
    refine Real.exp_le_exp.2 (mul_le_mul_of_nonneg_right ?_ hri0.le)
    simp only [x]; nlinarith [Real.pi_pos]
  have hGp : ‖n74_d_Gp 1 (cuspQ h 1 t)‖ ≤ A * ‖cuspU t‖ * ‖M‖ := by
    have h2 : ‖n74_d_Gp 1 (cuspQ h 1 t)‖ ≤ (c + |K'|) * ‖t‖ * ‖cexp (n77_r10_X 1 t)‖ := by
      have := norm_le_norm_add_norm_sub' (n74_d_Gp 1 (cuspQ h 1 t))
        (n77_r10_C 1 h 1 * t * cexp (n77_r10_X 1 t))
      rw [norm_mul, norm_mul] at this
      have hK2 : K' * ‖t‖ ^ 2 * ‖cexp (n77_r10_X 1 t)‖ ≤
          |K'| * ‖t‖ * ‖cexp (n77_r10_X 1 t)‖ := by
        have : K' * ‖t‖ ^ 2 ≤ |K'| * ‖t‖ := by
          calc K' * ‖t‖ ^ 2 ≤ |K'| * ‖t‖ ^ 2 := by gcongr; exact le_abs_self _
            _ ≤ |K'| * ‖t‖ := by
              rw [sq]; exact mul_le_mul_of_nonneg_left (by nlinarith) (abs_nonneg _)
        gcongr
      have e : (c + |K'|) * ‖t‖ * ‖cexp (n77_r10_X 1 t)‖ =
          c * ‖t‖ * ‖cexp (n77_r10_X 1 t)‖ + |K'| * ‖t‖ * ‖cexp (n77_r10_X 1 t)‖ := by ring
      rw [e]; linarith
    have hcK : 0 ≤ c + |K'| := by positivity
    calc _ ≤ (c + |K'|) * ‖t‖ * Real.exp (x * (1 / t).re) := h2.trans (by gcongr)
      _ = (c + |K'|) * ‖cuspU t‖ * (‖cuspU t‖ * Real.exp (x * (1 / t).re)) := by
          rw [← hun]; ring
      _ ≤ (c + |K'|) * ‖cuspU t‖ * (2 * ‖M‖ / K) := by
          gcongr
          rw [hMn, le_div_iff₀ hK]
          have := mul_le_mul_of_nonneg_left hglo
            (by positivity : 0 ≤ K * ‖cuspU t‖ * Real.exp (x * (1 / t).re))
          nlinarith
      _ = A * ‖cuspU t‖ * ‖M‖ := by simp only [A]; field_simp
  have hsm : A * ‖cuspU t‖ ≤ 1 / 2 := by
    rw [lt_div_iff₀ (by positivity), ← hun] at htA
    by_contra hc; push Not at hc
    have h1 : (1 / 2 : ℝ) ^ 2 < (A * ‖cuspU t‖) ^ 2 := pow_lt_pow_left₀ hc (by norm_num) two_ne_zero
    have e : (A * ‖cuspU t‖) ^ 2 = A ^ 2 * ‖cuspU t‖ ^ 2 := by ring
    have e2 : ‖cuspU t‖ ^ 2 * (4 * A ^ 2 + 1) = 4 * (A ^ 2 * ‖cuspU t‖ ^ 2) + ‖cuspU t‖ ^ 2 := by
      ring
    have := sq_nonneg ‖cuspU t‖
    rw [e] at h1; rw [e2] at htA; linarith
  -- `G(+1) = G′(+1) + M`
  have hp0 : cuspQ h 1 t ≠ 0 := by rw [n77_r10_k1_cusp]; exact Complex.exp_ne_zero _
  have hG := n74_n_P95_iv hε hp0 (norm_cuspQ_lt_one h 1 hre)
  have hFM : ‖n74_d_G 1 (cuspQ h 1 t) - M‖ ≤ (A * ‖cuspU t‖) * ‖M‖ := by
    rw [show n74_d_G 1 (cuspQ h 1 t) - M = n74_d_Gp 1 (cuspQ h 1 t) by
      simp only [M, n77_r10_AH, n77_r10_BH]; linear_combination hG]
    exact hGp
  obtain ⟨hne, hlog⟩ := n77_r10_log_close hM0 hFM hsm
  refine ⟨hne, ?_⟩
  have hlM : Real.log ‖M‖ = Real.log K + 1 / 2 * Real.log ‖t‖ + x * (1 / t).re +
      Real.log ‖g t‖ := by
    rw [hMn, Real.log_mul (by positivity) hg0.ne', Real.log_mul (by positivity)
      (Real.exp_pos _).ne', Real.log_mul hK.ne' hu.ne', Real.log_exp, ← hun, Real.log_pow]
    push_cast; ring
  have hlg : |Real.log ‖g t‖| ≤ Real.log 2 := by
    rw [abs_le]; constructor
    · have := Real.log_le_log (by norm_num) hglo
      rw [one_div, Real.log_inv] at this; linarith
    · exact Real.log_le_log hg0 hghi
  have hx : (5 * π ^ 2 / (42 * t)).re = x * (1 / t).re := by
    rw [← n77_r10_re_div]; congr 1; simp only [x]; push_cast; ring
  rw [hx]
  have := abs_sub_le (Real.log ‖n74_d_G 1 (cuspQ h 1 t)‖) (Real.log ‖M‖)
    (x * (1 / t).re + 1 / 2 * Real.log ‖t‖)
  have e3 : Real.log ‖M‖ - (x * (1 / t).re + 1 / 2 * Real.log ‖t‖) =
      Real.log K + Real.log ‖g t‖ := by rw [hlM]; ring
  rw [e3] at this
  have := abs_add_le (Real.log K) (Real.log ‖g t‖)
  calc _ = |Real.log ‖n74_d_G 1 (cuspQ h 1 t)‖ - (x * (1 / t).re + 1 / 2 * Real.log ‖t‖)| := by
        ring_nf
    _ ≤ _ := by linarith

/-- **v281 Theorem 322 given Lemma P391, with (3) on the whole sector.** As `n77_r10_T322`, but
the `G(+1)` law of (3) holds for complex `t` with `|arg t| ≤ 45°` (`n77_r10_T322_three_plus_sec`).

Scope: Lemma P391 is a hypothesis; (2) assumes `C_{h,k,ε} ≠ 0` (proved here at `k = 1`).
[formalises: v281 Theorem 322 (given Lemma P391 and C ≠ 0)] -/
theorem n77_r10_T322_sec :
    type_of% @n77_r10_T322_one ∧ type_of% @n77_r10_T322_two ∧ type_of% @n77_r10_C_one ∧
      type_of% @n77_r10_C_one_ne ∧ type_of% @n77_r10_T322_three_minus ∧
        type_of% @n77_r10_T322_three_plus_sec :=
  ⟨@n77_r10_T322_one, @n77_r10_T322_two, @n77_r10_C_one, @n77_r10_C_one_ne,
    @n77_r10_T322_three_minus, @n77_r10_T322_three_plus_sec⟩

end MockTheta.N77
