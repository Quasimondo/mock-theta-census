module

public import MockTheta.N77AC2T332a
public import QSeries.Analytic.QuintupleAnalytic
public import QSeries.Analytic.QPochhammerInfSplit
public import QSeries.Analytic.JacobiCubeEval
import Mathlib.Tactic

/-!
# v286 Theorem 332 (3): `J₀`, `q⁻¹J₁` are modular quotients inside the disc and vanish outside

`J₀(q) = h̃₄(q) − h̃₁(q)`, `J₁(q) = h̃₃(q) − h̃₂(q)` (`n77_ac2_J0`, `n77_ac2_J1`). For `a = 1, 2`
(`b = 5 − a`, `c = 5 − 2a`) the difference `h̃_b − h̃_a` is `q^{a−1}·Σ_{m∈ℤ} u(m)` with
`u(m) = (−1)^m(q^{5P(−m) + (3a−5)m} + q^{5P(−m) + 3am + a})`, `P(m) = m(3m − 1)/2` (the
`n ≥ 0` terms of `h̃_b` supply the `m ≤ −1` half, as in the text), and `q^a·Σ u` is the quintuple
product (`QSeries.Analytic.Quintuple.hasSum_quintuple_an`) at `Q = q⁵`, `z = −q^a`.
-/

@[expose] public section

open Finset Filter Topology QSeries.Analytic QSeries.Analytic.Quintuple QSeries.Identities
open scoped QTheory

noncomputable section

namespace MockTheta.N77

/-- `J₀(q) = h̃₄(q) − h̃₁(q)`. -/
def n77_ac2_J0 (q : ℂ) : ℂ := n77_ac2_ht 4 q - n77_ac2_ht 1 q

/-- `J₁(q) = h̃₃(q) − h̃₂(q)`. -/
def n77_ac2_J1 (q : ℂ) : ℂ := n77_ac2_ht 3 q - n77_ac2_ht 2 q

lemma n77_ac2_zc (q : ℂ) (e : ℕ) (x : ℤ) (h : (e : ℤ) = x) : q ^ e = q ^ x := by
  rw [← h, zpow_natCast]

/-- The bilateral terms `u(m)`. -/
def n77_ac2_u (q : ℂ) (a : ℕ) (m : ℤ) : ℂ :=
  (-1) ^ m * (q ^ (5 * zP (-m) + (3 * (a : ℤ) - 5) * m) + q ^ (5 * zP (-m) + 3 * a * m + a))

lemma n77_ac2_u_nat (q : ℂ) (a n : ℕ) :
    n77_ac2_u q a n = n77_ac2_psi1t (q ^ a) (q ^ 5) n := by
  have hc : ((n.choose 2 : ℕ) : ℤ) * 2 + n = (n : ℤ) ^ 2 := by
    exact_mod_cast n77_ac2_choose_two n
  have hz := zP_mul_two (-(n : ℤ))
  rw [n77_ac2_psi1t_q5, n77_ac2_u, zpow_natCast,
    n77_ac2_zc q (3 * a * n + 5 * (3 * n.choose 2 + n)) (5 * zP (-n) + (3 * (a : ℤ) - 5) * n)
      (by apply two_cancel; push_cast; linear_combination 15 * hc - 5 * hz),
    n77_ac2_zc q (3 * a * n + 5 * (3 * n.choose 2 + n) + (a + 5 * n))
      (5 * zP (-n) + 3 * a * n + a)
      (by apply two_cancel; push_cast; linear_combination 15 * hc - 5 * hz)]

lemma n77_ac2_u_neg (q : ℂ) {a b c : ℕ} (hab : a + b = 5) (hca : c + 2 * a = 5) (n : ℕ) :
    n77_ac2_u q a (-(n + 1)) = -(q ^ c * n77_ac2_psi1t (q ^ b) (q ^ 5) n) := by
  have hc : ((n.choose 2 : ℕ) : ℤ) * 2 + n = (n : ℤ) ^ 2 := by
    exact_mod_cast n77_ac2_choose_two n
  have hz := zP_mul_two ((n : ℤ) + 1)
  have hab' : (a : ℤ) + b = 5 := by exact_mod_cast hab
  have hca' : (c : ℤ) + 2 * a = 5 := by exact_mod_cast hca
  have hs : (-1 : ℂ) ^ (-((n : ℤ) + 1)) = -(-1) ^ n := by
    rw [zpow_neg, show ((n : ℤ) + 1) = ((n + 1 : ℕ) : ℤ) by push_cast; ring, zpow_natCast,
      pow_succ]
    simp only [mul_neg, mul_one, inv_neg, neg_inj]
    rw [← inv_pow, inv_neg, inv_one]
  rw [n77_ac2_psi1t_q5, n77_ac2_u, hs]
  simp only [neg_neg]
  rw [show q ^ c * ((-1) ^ n * (q ^ (3 * b * n + 5 * (3 * n.choose 2 + n)) +
      q ^ (3 * b * n + 5 * (3 * n.choose 2 + n) + (b + 5 * n)))) =
      (-1) ^ n * (q ^ (c + (3 * b * n + 5 * (3 * n.choose 2 + n))) +
      q ^ (c + (3 * b * n + 5 * (3 * n.choose 2 + n) + (b + 5 * n)))) by
      rw [pow_add q c, pow_add q c]; ring,
    n77_ac2_zc q (c + (3 * b * n + 5 * (3 * n.choose 2 + n)))
      (5 * zP ((n : ℤ) + 1) + 3 * a * (-((n : ℤ) + 1)) + a)
      (by apply two_cancel; push_cast; linear_combination 15 * hc - 5 * hz + 6 * n * hab' +
        2 * hca'),
    n77_ac2_zc q (c + (3 * b * n + 5 * (3 * n.choose 2 + n) + (b + 5 * n)))
      (5 * zP ((n : ℤ) + 1) + (3 * (a : ℤ) - 5) * (-((n : ℤ) + 1)))
      (by apply two_cancel; push_cast; linear_combination 15 * hc - 5 * hz + (6 * n + 2) * hab' +
        2 * hca')]
  ring

lemma n77_ac2_hasSum_u {q : ℂ} (hq0 : q ≠ 0) (hq : ‖q‖ < 1) {a b c : ℕ} (hab : a + b = 5)
    (hca : c + 2 * a = 5) (ha : 1 ≤ a) :
    HasSum (n77_ac2_u q a) (n77_ac2_psi1 (q ^ a) (q ^ 5) / -(q ^ a) +
      -(q ^ c * (n77_ac2_psi1 (q ^ b) (q ^ 5) / -(q ^ b)))) := by
  have sa := (n77_ac2_ht_eq hq0 hq ha).2.1
  have sb := (n77_ac2_ht_eq hq0 hq (a := b) (by omega)).2.1
  refine HasSum.of_nat_of_neg_add_one (sa.congr_fun fun n ↦ n77_ac2_u_nat q a n)
    (((sb.mul_left (q ^ c)).neg).congr_fun fun n ↦ n77_ac2_u_neg q hab hca n)

lemma n77_ac2_hasSum_u_quint {q : ℂ} (hq0 : q ≠ 0) (hq : ‖q‖ < 1) (a : ℕ) :
    HasSum (n77_ac2_u q a) (q ^ a * ((q ^ 5; q ^ 5)_∞ * (-q ^ a * q ^ 5; q ^ 5)_∞ *
      ((-q ^ a)⁻¹; q ^ 5)_∞ * ((-q ^ a) ^ 2 * q ^ 5; (q ^ 5) ^ 2)_∞ *
      (q ^ 5 / (-q ^ a) ^ 2; (q ^ 5) ^ 2)_∞)) := by
  have h5 : ‖q ^ 5‖ < 1 := by rw [norm_pow]; exact pow_lt_one₀ (norm_nonneg _) hq (by norm_num)
  have hz : (-q ^ a : ℂ) ≠ 0 := neg_ne_zero.mpr (pow_ne_zero _ hq0)
  have hQ := (hasSum_quintuple_an (pow_ne_zero 5 hq0) h5 hz).mul_left (q ^ a)
  set v : ℤ → ℂ := fun n ↦ (-1) ^ n * q ^ (5 * zP (-n) + 3 * a * n + a) with hv
  set w : ℤ → ℂ := fun n ↦ (-1) ^ n * q ^ (5 * zP (-n) - 3 * a * n) with hw
  have hterm : ∀ n : ℤ, q ^ a * ((q ^ 5) ^ zP (-n) * ((-q ^ a) ^ (3 * n) - (-q ^ a) ^ (-3 * n - 1)))
      = w n + v n := by
    intro n
    have e1 : (-q ^ a : ℂ) ^ (3 * n) = (-1) ^ n * q ^ (3 * a * n) := by
      rw [neg_eq_neg_one_mul, mul_zpow, neg_one_zpow_of_even ⟨n, by ring⟩, zpow_pow_nat]
      congr 2; ring
    have e2 : (-q ^ a : ℂ) ^ (-3 * n - 1) = -((-1) ^ n * q ^ (-(3 * a * n) - a)) := by
      rw [neg_eq_neg_one_mul, mul_zpow, neg_one_zpow_of_even (b := n + 1) ⟨-2 * n - 1, by ring⟩,
        zpow_pow_nat, zpow_add₀ (by norm_num)]
      have : ((a : ℕ) : ℤ) * (-3 * n - 1) = -(3 * a * n) - a := by ring
      rw [this]; ring
    rw [e1, e2, zpow_pow_nat, hv, hw]
    simp only
    rw [← zpow_natCast q a, zpow_add₀ hq0, zpow_add₀ hq0, zpow_sub₀ hq0, zpow_sub₀ hq0]
    push_cast
    rw [zpow_neg]
    field_simp
    ring
  have hvs : Summable v := by
    have h15 : ‖q ^ 15‖ < 1 := by
      rw [norm_pow]; exact pow_lt_one₀ (norm_nonneg _) hq (by norm_num)
    have hj := (hasSum_jacobi_triple (pow_ne_zero 15 hq0) h15 (t := q ^ (10 + 3 * a))
      (pow_ne_zero _ hq0)).mul_left (q ^ a)
    refine hj.summable.congr fun n ↦ ?_
    rw [hv]
    simp only
    rw [zpow_pow_nat, ← zpow_natCast q (10 + 3 * a), ← zpow_mul, ← zpow_natCast q a,
      show (-1 : ℂ) ^ n * q ^ (5 * zP (-n) + 3 * a * n + a) =
        (-1) ^ n * (q ^ (5 * zP (-n) + 3 * a * n) * q ^ (a : ℤ)) by rw [← zpow_add₀ hq0],
      show (q : ℂ) ^ (a : ℤ) * ((-1) ^ n * q ^ (((15 : ℕ) : ℤ) * zChoose2 n) *
        q ^ (((10 + 3 * a : ℕ) : ℤ) * n)) = (-1) ^ n * (q ^ (((15 : ℕ) : ℤ) * zChoose2 n +
        ((10 + 3 * a : ℕ) : ℤ) * n) * q ^ (a : ℤ)) by rw [zpow_add₀ hq0]; ring]
    congr 3
    apply two_cancel
    push_cast
    linear_combination 15 * zChoose2_mul_two n - 5 * zP_mul_two (-n)
  have hws : Summable w := by
    have := hQ.summable.sub hvs
    refine this.congr fun n ↦ ?_
    rw [hterm]; ring
  have hsum := (Equiv.neg ℤ).hasSum_iff.mpr hws.hasSum
  have htot := hsum.add hvs.hasSum
  have hval : ∑' n, w n + ∑' n, v n = q ^ a * ((q ^ 5; q ^ 5)_∞ * (-q ^ a * q ^ 5; q ^ 5)_∞ *
      ((-q ^ a)⁻¹; q ^ 5)_∞ * ((-q ^ a) ^ 2 * q ^ 5; (q ^ 5) ^ 2)_∞ *
      (q ^ 5 / (-q ^ a) ^ 2; (q ^ 5) ^ 2)_∞) := by
    refine ((hws.hasSum.add hvs.hasSum).congr_fun fun n ↦ ?_).unique hQ
    rw [hterm]
  rw [← hval]
  refine htot.congr_fun fun m ↦ ?_
  simp only [Function.comp_apply, Equiv.neg_apply, hv, hw, n77_ac2_u]
  have hs : (-1 : ℂ) ^ (-m) = (-1) ^ m := neg_one_zpow_of_even ⟨-m, by ring⟩
  have hz : 5 * zP (- -m) - 3 * a * -m = 5 * zP (-m) + (3 * (a : ℤ) - 5) * m := by
    rw [neg_neg]
    apply two_cancel
    linear_combination 5 * zP_mul_two m - 5 * zP_mul_two (-m)
  rw [hs, hz]
  ring

lemma n77_ac2_prod {q : ℂ} (hq0 : q ≠ 0) (hq : ‖q‖ < 1) {a b c : ℕ} (hab : a + b = 5)
    (hca : c + 2 * a = 5) :
    q ^ a * ((q ^ 5; q ^ 5)_∞ * (-q ^ a * q ^ 5; q ^ 5)_∞ *
      ((-q ^ a)⁻¹; q ^ 5)_∞ * ((-q ^ a) ^ 2 * q ^ 5; (q ^ 5) ^ 2)_∞ *
      (q ^ 5 / (-q ^ a) ^ 2; (q ^ 5) ^ 2)_∞) * ((q ^ a; q ^ 5)_∞ * (q ^ b; q ^ 5)_∞) =
    ((q ^ a) ^ 2; q ^ 5)_∞ * (q ^ c; q ^ 5)_∞ * (q ^ 5; q ^ 5)_∞ := by
  have h5 : ‖q ^ 5‖ < 1 := by rw [norm_pow]; exact pow_lt_one₀ (norm_nonneg _) hq (by norm_num)
  have ha0 : q ^ a ≠ 0 := pow_ne_zero _ hq0
  have e5 : q ^ 5 = q ^ a * q ^ b := by rw [← pow_add, hab]
  have e5c : q ^ 5 = q ^ c * (q ^ a) ^ 2 := by rw [← pow_mul, ← pow_add]; congr 1; omega
  have e2b : (q ^ b) ^ 2 = q ^ c * q ^ 5 := by rw [← pow_mul, ← pow_add]; congr 1; omega
  have f1 : ((-q ^ a)⁻¹; q ^ 5)_∞ = (1 - (-q ^ a)⁻¹) * (-q ^ b; q ^ 5)_∞ := by
    rw [qPochhammerInf_eq_one_sub_mul _ h5, e5]
    congr 2; field_simp
  have f2 : (-q ^ a; q ^ 5)_∞ = (1 - -q ^ a) * (-q ^ a * q ^ 5; q ^ 5)_∞ :=
    qPochhammerInf_eq_one_sub_mul _ h5
  have f3 := qPochhammerInf_mul_neg_an (q ^ a) h5
  have f4 := qPochhammerInf_mul_neg_an (q ^ b) h5
  have f5 := qPochhammerInf_split_an ((q ^ a) ^ 2) h5
  have f6 := qPochhammerInf_split_an (q ^ c) h5
  rw [e2b] at f4
  have e7 : q ^ 5 / (-q ^ a) ^ 2 = q ^ c := by rw [neg_sq, e5c]; field_simp
  rw [e7, neg_sq, f1, f5, f6]
  have key : q ^ a * ((q ^ 5; q ^ 5)_∞ * (-q ^ a * q ^ 5; q ^ 5)_∞ *
      ((1 - (-q ^ a)⁻¹) * (-q ^ b; q ^ 5)_∞) * ((q ^ a) ^ 2 * q ^ 5; (q ^ 5) ^ 2)_∞ *
      (q ^ c; (q ^ 5) ^ 2)_∞) * ((q ^ a; q ^ 5)_∞ * (q ^ b; q ^ 5)_∞) =
      (q ^ 5; q ^ 5)_∞ * ((q ^ a; q ^ 5)_∞ * ((1 - -q ^ a) * (-q ^ a * q ^ 5; q ^ 5)_∞)) *
      ((q ^ b; q ^ 5)_∞ * (-q ^ b; q ^ 5)_∞) * ((q ^ a) ^ 2 * q ^ 5; (q ^ 5) ^ 2)_∞ *
      (q ^ c; (q ^ 5) ^ 2)_∞ := by
    field_simp
    ring
  rw [key, ← f2, f3, f4]
  ring

/-- `h̃_b − h̃_a` times `(q^a; q⁵)_∞(q^b; q⁵)_∞` for `a + b = 5`, `c + 2a = 5`, `a ≥ 1`. -/
theorem n77_ac2_J_gen {q : ℂ} (hq0 : q ≠ 0) (hq : ‖q‖ < 1) {a b c : ℕ} (hab : a + b = 5)
    (hca : c + 2 * a = 5) (ha : 1 ≤ a) :
    (n77_ac2_ht b q - n77_ac2_ht a q) * ((q ^ a; q ^ 5)_∞ * (q ^ b; q ^ 5)_∞) =
      q⁻¹ * q ^ a * (((q ^ a) ^ 2; q ^ 5)_∞ * (q ^ c; q ^ 5)_∞ * (q ^ 5; q ^ 5)_∞) := by
  have h1 := n77_ac2_hasSum_u hq0 hq hab hca ha
  have h2 := n77_ac2_hasSum_u_quint hq0 hq a
  have hv := h1.unique h2
  rw [(n77_ac2_ht_eq hq0 hq ha).1, (n77_ac2_ht_eq hq0 hq (a := b) (by omega)).1,
    ← n77_ac2_prod hq0 hq hab hca, ← hv]
  have hb : q ^ b = q ^ a * q ^ c := by rw [← pow_add]; congr 1; omega
  have ha0 : q ^ a ≠ 0 := pow_ne_zero _ hq0
  have hb0 : q ^ b ≠ 0 := pow_ne_zero _ hq0
  field_simp
  rw [hb]
  ring

/-- **v286 Theorem 332 (3)**: for `0 < ‖q‖ < 1`,
`J₀(q) = (q², q³, q⁵; q⁵)_∞/(q, q⁴; q⁵)_∞` and `q⁻¹J₁(q) = (q, q⁴, q⁵; q⁵)_∞/(q², q³; q⁵)_∞`,
while `J₀(1/q) = h₄(q) − h₁(q) = 0` and `J₁(1/q) = h₃(q) − h₂(q) = 0`.
Scope: `q ≠ 0`; Watson's quintuple product is `QSeries.Analytic.Quintuple.hasSum_quintuple_an`.
[formalises: v286 Theorem 332 (3)] -/
theorem n77_ac2_theorem332_three {q : ℂ} (hq0 : q ≠ 0) (hq : ‖q‖ < 1) :
    n77_ac2_J0 q = (q ^ 2; q ^ 5)_∞ * (q ^ 3; q ^ 5)_∞ * (q ^ 5; q ^ 5)_∞ /
        ((q; q ^ 5)_∞ * (q ^ 4; q ^ 5)_∞) ∧
      q⁻¹ * n77_ac2_J1 q = (q; q ^ 5)_∞ * (q ^ 4; q ^ 5)_∞ * (q ^ 5; q ^ 5)_∞ /
        ((q ^ 2; q ^ 5)_∞ * (q ^ 3; q ^ 5)_∞) ∧
      n77_ac2_J0 q⁻¹ = 0 ∧ n77_ac2_J1 q⁻¹ = 0 := by
  have h5 : ‖q ^ 5‖ < 1 := by rw [norm_pow]; exact pow_lt_one₀ (norm_nonneg _) hq (by norm_num)
  have hne : ∀ a : ℕ, 1 ≤ a → (q ^ a; q ^ 5)_∞ ≠ 0 := by
    intro a ha
    have hn : ‖q ^ a‖ < 1 := by
      rw [norm_pow]; exact pow_lt_one₀ (norm_nonneg _) hq (by omega)
    exact qPochhammerInf_ne_zero_of_norm_lt hn h5
  have j0 := n77_ac2_J_gen hq0 hq (a := 1) (b := 4) (c := 3) rfl rfl le_rfl
  have j1 := n77_ac2_J_gen hq0 hq (a := 2) (b := 3) (c := 1) rfl rfl (by norm_num)
  obtain ⟨i1, i4, i2, i3⟩ := n77_ac2_theorem332_one hq0 hq
  have n1 := hne 1 le_rfl
  have n2 := hne 2 (by norm_num)
  have n3 := hne 3 (by norm_num)
  have n4 := hne 4 (by norm_num)
  rw [pow_one] at j0 j1 n1
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [n77_ac2_J0, eq_div_iff (mul_ne_zero n1 n4), j0]
    field_simp
  · rw [n77_ac2_J1, eq_div_iff (mul_ne_zero n2 n3), mul_assoc, j1, ← pow_mul]
    field_simp
  · rw [n77_ac2_J0, n77_ac2_ht, n77_ac2_ht, inv_inv, i1, i4, sub_self]
  · rw [n77_ac2_J1, n77_ac2_ht, n77_ac2_ht, inv_inv, i2, i3, sub_self]

end MockTheta.N77
