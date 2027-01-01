module

public import MockTheta.G3RadialDefs
public import QSeries.AppellLerch.RankBilateral
public import QSeries.AppellLerch.ZChange
import Mathlib.Tactic

/-!
# Identity (7) of Jang–Löbrich for `g₃` (the hypothesis `g3_JL7`)

`n77_g3_JL7 : MockTheta.G3.g3_JL7`: for `0 < ‖Q‖ < 1` and `x, z` with `j(x), j(z), j(x⁻²z) ≠ 0`,

`g₃(x, Q) = −x⁻¹ + x⁻² g̃(x, Q) + j(x)/(x³(Q)_∞ j(z)) Σ_n (−z)ⁿQ^{n(n−1)/2}/(1 − x⁻²zQ^{n−1})
  + z(Q)_∞² j(x/z) j(z/x)/(x³ j(z) j(x⁻¹) j(x⁻²z))`

(Jang–Löbrich, arXiv:1504.05365v3, Lemma 3.6 and its proof, p. 8). The proof follows theirs:

* `n77_sumA_eq`: `Σ_{n≥0} q^{n²}/((x)_{n+1}(q/x)_n) = 1 + x g₃(x, q)` (their (4), by telescoping);
* Entry 3.4.7 of the lost notebook (`QSeries.AppellLerch.rankBil_eq`) at `a = −1/x`, `b = −x`
  gives their (5) with the tail in the form (3): `n77_g3_alSum`,
  `g₃ = −x⁻¹ + x⁻²g̃ + Σ_r (−1)ʳq^{r(r−1)/2}xʳ/(1 − q^{r−1}x⁻¹) / (x³(q)_∞)`, which is the
  identity at `z = x`;
* the change of `z` of the Appell–Lerch sum (their (2), `QSeries.AppellLerch.appellLerch_sub`).
-/

@[expose] public section

open Finset Filter Topology QSeries.Analytic QSeries.AppellLerch QSeries.Identities
open scoped QTheory

noncomputable section

namespace MockTheta.N77

open MockTheta.G3

variable {x Q : ℂ}

/-- A finite Pochhammer symbol of a nonvanishing infinite one is nonzero. -/
theorem n77_poch_ne_zero {a : ℂ} (hQ : ‖Q‖ < 1) (h : qPochhammerInf a Q ≠ 0) (m : ℕ) :
    qPochhammer a Q m ≠ 0 := fun h0 ↦ h (by rw [qPochhammerInf_eq_qPochhammer_mul a hQ m, h0,
      zero_mul])

theorem n77_factor_ne_zero {a : ℂ} (hQ : ‖Q‖ < 1) (h : qPochhammerInf a Q ≠ 0) (m : ℕ) :
    1 - a * Q ^ m ≠ 0 := fun h0 ↦ n77_poch_ne_zero hQ h (m + 1) (by
      rw [qPochhammer, prod_range_succ, h0, mul_zero])

/-- The terms `q^{n²}/((x)_{n+1}(q/x)_n)` of the rank-type series. -/
def n77A (x Q : ℂ) (n : ℕ) : ℂ := Q ^ (n ^ 2) / ((x; Q)_(n + 1) * (Q / x; Q)_n)

/-- The telescoping terms `x⁻¹q^{n²}/((x)_n(q/x)_n)`. -/
def n77E (x Q : ℂ) (n : ℕ) : ℂ := x⁻¹ * Q ^ (n ^ 2) / ((x; Q)_n * (Q / x; Q)_n)

theorem n77A_eq (hQ : ‖Q‖ < 1) (hx : x ≠ 0) (h1 : (x; Q)_∞ ≠ 0) (h2 : (Q / x; Q)_∞ ≠ 0)
    (n : ℕ) : n77A x Q n = x * (Q ^ ((n + 1) * n) / ((x; Q)_(n + 1) * (Q / x; Q)_(n + 1))) +
      x * (n77E x Q n - n77E x Q (n + 1)) := by
  have hp := n77_poch_ne_zero hQ h1 n
  have hr := n77_poch_ne_zero hQ h2 n
  have hf1 := n77_factor_ne_zero hQ h1 n
  have hf2 := n77_factor_ne_zero hQ h2 n
  unfold n77A n77E
  simp only [qPochhammer, prod_range_succ] at hp hr ⊢
  have e1 : Q ^ ((n + 1) * n) = Q ^ (n ^ 2) * Q ^ n := by rw [← pow_add]; congr 1; ring
  have e2 : Q ^ ((n + 1) ^ 2) = Q ^ (n ^ 2) * Q ^ n * Q ^ n * Q := by
    rw [← pow_add, ← pow_add, ← pow_succ]; congr 1; ring
  rw [e1, e2]
  set p := ∏ i ∈ range n, (1 - x * Q ^ i)
  set r := ∏ i ∈ range n, (1 - Q / x * Q ^ i)
  have ev : 1 - Q / x * Q ^ n = (x - Q * Q ^ n) / x := by field_simp
  have hw : x - Q * Q ^ n ≠ 0 := fun h ↦ hf2 (by rw [ev, h, zero_div])
  rw [ev]
  set w := x - Q * Q ^ n with hwdef
  set u := 1 - x * Q ^ n with hudef
  field_simp
  rw [hwdef, hudef]
  ring

/-- Jang–Löbrich (4): `Σ_{n≥0} q^{n²}/((x)_{n+1}(q/x)_n) = 1 + x g₃(x, q)`, given the
convergence of the left side. -/
theorem n77_sumA_eq (hQ : ‖Q‖ < 1) (hx : x ≠ 0) (h1 : (x; Q)_∞ ≠ 0) (h2 : (Q / x; Q)_∞ ≠ 0)
    (hA : Summable (n77A x Q)) : ∑' n, n77A x Q n = 1 + x * g3_g3 x Q := by
  have hAn : Summable fun n ↦ ‖n77A x Q n‖ := hA.norm
  have hE : Summable (n77E x Q) := by
    have h3 : Summable fun n ↦ x⁻¹ * n77A x Q n - Q ^ n * n77A x Q n :=
      (hA.mul_left _).sub (Summable.of_norm_bounded hAn fun n ↦ by
        rw [norm_mul, norm_pow]
        exact mul_le_of_le_one_left (norm_nonneg _) (pow_le_one₀ (norm_nonneg _) hQ.le))
    refine h3.congr fun n ↦ ?_
    have hp := n77_poch_ne_zero hQ h1 n
    have hr := n77_poch_ne_zero hQ h2 n
    have hf1 := n77_factor_ne_zero hQ h1 n
    unfold n77A n77E
    rw [show (x; Q)_(n + 1) = (x; Q)_n * (1 - x * Q ^ n) by rw [qPochhammer, prod_range_succ]; rfl]
    field_simp
  have hEd : Summable fun n ↦ n77E x Q n - n77E x Q (n + 1) :=
    hE.sub ((summable_nat_add_iff 1).mpr hE)
  have hT := hasSum_sub_succ_of_tendsto hE.tendsto_atTop_zero hEd
  rw [sub_zero] at hT
  have hB : Summable fun i : ℕ ↦ Q ^ ((i + 1) * i) / ((x; Q)_(i + 1) * (Q / x; Q)_(i + 1)) := by
    refine ((hA.mul_left x⁻¹).sub hEd).congr fun n ↦ ?_
    rw [n77A_eq hQ hx h1 h2 n]
    field_simp
    ring
  have : ∑' n, n77A x Q n = x * g3_g3 x Q + x * n77E x Q 0 := by
    rw [g3_g3, ← tsum_mul_left, ← (hT.mul_left x).tsum_eq,
      ← (hB.mul_left x).tsum_add (hEd.mul_left x)]
    exact tsum_congr fun n ↦ n77A_eq hQ hx h1 h2 n
  rw [this, n77E]
  simp [qPochhammer]
  field_simp
  ring

theorem n77_prod_neg_inv (hx : x ≠ 0) (m : ℕ) :
    ∏ i ∈ range m, (-x⁻¹ + Q ^ i) = (-x)⁻¹ ^ m * (x; Q)_m := by
  have h : (-x)⁻¹ ^ m = ∏ _i ∈ range m, (-x)⁻¹ := by rw [prod_const, card_range]
  rw [h, qPochhammer, ← prod_mul_distrib]
  refine prod_congr rfl fun i _ ↦ ?_
  field_simp
  ring

theorem n77_T1_eq (hQ : ‖Q‖ < 1) (hx : x ≠ 0) (h1 : (x; Q)_∞ ≠ 0) (h2 : (Q / x; Q)_∞ ≠ 0)
    (n : ℕ) : rankBilT1 (-x⁻¹) Q (-x) n = x ^ 2 * (Q / x; Q)_∞ * n77A x Q n := by
  have hp := n77_poch_ne_zero hQ h1 (n + 1)
  have hr := n77_poch_ne_zero hQ h2 n
  have eP : (Q / x; Q)_∞ = (Q / x; Q)_n * qPochhammerInf (-(Q ^ (n + 1) * (-x)⁻¹)) Q := by
    rw [qPochhammerInf_eq_qPochhammer_mul _ hQ n, pow_succ]
    congr 2
    field_simp
  unfold rankBilT1 n77A rankBilCoef
  rw [n77_prod_neg_inv hx, eP, mul_inv, inv_pow, inv_inv, inv_pow, pow_succ]
  have hy : (-x) ^ n ≠ 0 := pow_ne_zero n (neg_ne_zero.mpr hx)
  set R := qPochhammerInf (-(Q ^ (n + 1) * (-x)⁻¹)) Q
  set y := (-x) ^ n
  field_simp

theorem n77_T2_eq (n : ℕ) : rankBilT2 (-x⁻¹) Q (-x) n =
    -x * (Q / x; Q)_∞ * ((Q / x; Q)_n * (x; Q)_(n + 1) * Q ^ (n + 1)) := by
  unfold rankBilT2
  rw [show -(Q * (-x)⁻¹) = Q / x by rw [inv_neg]; ring, show -(-x⁻¹ * Q) = Q / x by ring, neg_neg]
  ring

theorem n77_T3_eq (hx : x ≠ 0) (k : ℤ) : rankBilT3 (-x⁻¹) Q (-x) k = alTerm (x⁻¹ ^ 2) Q x k := by
  unfold rankBilT3 alTerm
  rw [show (-x) ^ k = (-1) ^ k * x ^ k by rw [neg_eq_neg_one_mul, mul_zpow],
    show Q ^ (k - 1) * x⁻¹ ^ 2 * x = x⁻¹ * Q ^ (k - 1) by field_simp]
  ring

/-- Jang–Löbrich (4) and (5) with (3): the identity at `z = x`,
`g₃(x, q) = −x⁻¹ + x⁻²g̃(x, q) + Σ_r (−1)ʳq^{r(r−1)/2}xʳ/(1 − q^{r−1}x⁻¹) / (x³(q)_∞)`. -/
theorem n77_g3_alSum (hQ0 : Q ≠ 0) (hQ : ‖Q‖ < 1) (hx : x ≠ 0) (hj : g3_j x Q ≠ 0) :
    g3_g3 x Q = -x⁻¹ + x⁻¹ ^ 2 * g3_gt x Q + alSum (x⁻¹ ^ 2) Q x / (x ^ 3 * (Q; Q)_∞) := by
  have hjT : jTheta Q x ≠ 0 := hj
  have hxq : ∀ k : ℤ, x ≠ Q ^ k := fun k h ↦ hjT ((jTheta_eq_zero_iff hQ0 hQ hx).mpr ⟨k, h⟩)
  have h1 : (x; Q)_∞ ≠ 0 := fun h ↦ hj (by rw [g3_j, h]; ring)
  have h2 : (Q / x; Q)_∞ ≠ 0 := fun h ↦ hj (by rw [g3_j, h]; ring)
  have hJ : (Q; Q)_∞ ≠ 0 := qPochhammerInf_self_ne_zero hQ
  have ha0 : -x⁻¹ ≠ 0 := neg_ne_zero.mpr (inv_ne_zero hx)
  have ha : ∀ k : ℤ, 1 + -x⁻¹ * Q ^ k ≠ 0 := fun k h ↦ hxq k (by
    field_simp at h; linear_combination h)
  have hb : -x ≠ 0 := neg_ne_zero.mpr hx
  have main := rankBil_eq hQ0 hQ ha0 ha hb
  have hA : Summable (n77A x Q) := by
    have hP : x ^ 2 * (Q / x; Q)_∞ ≠ 0 := mul_ne_zero (pow_ne_zero 2 hx) h2
    refine ((summable_rankBilT1 hQ0 hQ ha0 ha hb).mul_left (x ^ 2 * (Q / x; Q)_∞)⁻¹).congr
      fun n ↦ ?_
    rw [n77_T1_eq hQ hx h1 h2 n]
    field_simp
  rw [tsum_congr (n77_T1_eq hQ hx h1 h2), tsum_congr (fun n ↦ n77_T2_eq (x := x) (Q := Q) n),
    tsum_congr (n77_T3_eq hx), tsum_mul_left, tsum_mul_left, n77_sumA_eq hQ hx h1 h2 hA,
    show -(-x⁻¹ * Q) = Q / x by ring] at main
  have hgt : g3_gt x Q = ∑' n, (Q / x; Q)_n * (x; Q)_(n + 1) * Q ^ (n + 1) := rfl
  rw [← hgt, ← alSum] at main
  field_simp
  field_simp at main
  linear_combination main

/-- **Identity (7) of Jang–Löbrich** (arXiv:1504.05365v3, Lemma 3.6 and its proof, p. 8), the
hypothesis `g3_JL7` of the g₃ paper: for `0 < ‖Q‖ < 1` and `x, z ≠ 0` with
`j(x), j(z), j(x⁻²z) ≠ 0`,
`g₃(x, Q) = −x⁻¹ + x⁻²g̃(x, Q) + j(x)/(x³(Q)_∞ j(z)) Σ_n (−z)ⁿQ^{n(n−1)/2}/(1 − x⁻²zQ^{n−1})
  + z(Q)_∞² j(x/z) j(z/x)/(x³ j(z) j(x⁻¹) j(x⁻²z))`. -/
theorem n77_g3_JL7 : g3_JL7 := by
  intro x z Q hQ hx hz hQ0 hjx hjz hjw _
  have ej : ∀ u : ℂ, g3_j u Q = jTheta Q u := fun u ↦ rfl
  have key := n77_g3_alSum hQ0 hQ hx hjx
  simp only [ej] at hjx hjz hjw ⊢
  have hw0 : x⁻¹ ^ 2 * z ≠ 0 := mul_ne_zero (pow_ne_zero 2 (inv_ne_zero hx)) hz
  have nq : ∀ {u : ℂ}, u ≠ 0 → jTheta Q u ≠ 0 → ∀ k : ℤ, u ≠ Q ^ k := fun hu hj k h ↦
    hj ((jTheta_eq_zero_iff hQ0 hQ hu).mpr ⟨k, h⟩)
  have hxq := nq hx hjx
  have hx1q : ∀ k : ℤ, x⁻¹ ^ 2 * x ≠ Q ^ k := fun k h ↦ hxq (-k) (by
    rw [zpow_neg, ← h]; field_simp)
  have hjxi : jTheta Q x⁻¹ ≠ 0 := by
    rw [jTheta_inv hQ hx]; exact neg_ne_zero.mpr (div_ne_zero hjx hx)
  have hJ : (Q; Q)_∞ ≠ 0 := qPochhammerInf_self_ne_zero hQ
  have hsub := appellLerch_sub hQ0 hQ (x := x⁻¹ ^ 2) (z₀ := x) (z₁ := z)
    (pow_ne_zero 2 (inv_ne_zero hx)) hx hz hxq (nq hz hjz) hx1q (nq hw0 hjw)
  unfold appellLerch at hsub
  rw [show x⁻¹ ^ 2 * x * z = z / x by field_simp, show x⁻¹ ^ 2 * x = x⁻¹ by field_simp] at hsub
  have esum : ∑' n : ℤ, (-z) ^ n * Q ^ (n * (n - 1) / 2) / (1 - x⁻¹ ^ 2 * z * Q ^ (n - 1)) =
      alSum (x⁻¹ ^ 2) Q z := by
    unfold alSum alTerm zChoose2
    refine tsum_congr fun n ↦ ?_
    rw [show (-z) ^ n = (-1) ^ n * z ^ n by rw [neg_eq_neg_one_mul, mul_zpow]]
    ring
  have hzx : z / x ≠ 0 := div_ne_zero hz hx
  rw [esum, key, show x / z = (z / x)⁻¹ by rw [inv_div], jTheta_inv hQ hzx]
  linear_combination (norm := skip) (-(jTheta Q x) / (x ^ 3 * (Q; Q)_∞)) * hsub
  field_simp
  ring

end MockTheta.N77
