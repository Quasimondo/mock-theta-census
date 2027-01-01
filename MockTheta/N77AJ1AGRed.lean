module

public import MockTheta.N77AC2C155
public import MockTheta.N12Watson
public import QSeries.Analytic.RogersRamanujanProd
import Mathlib.Tactic

/-!
# Andrews–Garvan's reduction of the ten fifth-order identities to the two mock theta conjectures

The hypotheses `n77_ac2_AG0`, `n77_ac2_AG1`, `n77_ac2_AG8` of v286 Theorem 332 (4) and Corollary
155 inside the disc are Andrews–Garvan's identities (3.1)_R–(3.10)_R (Adv. Math. 73, 1989). As in
Andrews–Garvan, all ten follow from

* the two **mock theta conjectures** for `f₀`, `f₁` (Hickerson 1988, (0.9), (0.10)),
  `f₀(q) = −2Φ(q²) + X₀(q)`, `f₁(q) = −2qΨ(q²) + X₁(q)` (`n77_aj1_MTC`);
* **Watson's relations** `χ₀ = 2F₀ − φ₀(−q)`, `χ₁ = 2F₁ + φ₁(−q)/q` for the defining series
  (`n77_aj1_WatsonChi`; Andrews–Garvan (2.12)_R, (2.17)_R);
* eight **theta-product identities** `T₁, …, T₈` of level `20` (`n77_aj1_Theta`), each checked to
  `q^{80}` (scratch `tmp/t357/AJ1/theta_ids.py`);

together with Watson's relations already formalised in `MockTheta.N12Watson` (`n12_watson_W0`,
`n12_watson_W1`, `n12_f0_eq`, `n12_f1_eq`, `n12_psi0_even`, `n12_psi1_odd`) and the
Rogers–Ramanujan and Gauss products of `G`, `H`, `θ₄`.

* `n77_aj1_AG_of`: the ten identities at every `0 < ‖Q‖ < 1` from the three families of
  hypotheses at every `0 < ‖q‖ < 1`.

None of the three hypotheses is proved here.
-/

@[expose] public section

open Complex Finset Filter Topology
open scoped QTheory

noncomputable section

namespace MockTheta.N77

open MockTheta.N6 MockTheta.N12 QSeries.Analytic

/-! ### The theta products -/

/-- `X₀ = (q⁵, q⁵, q¹⁰; q¹⁰)_∞/(q, q⁴, q⁶, q⁹; q¹⁰)_∞ = θ₄(q⁵)G(q)`. -/
def n77_aj1_X0 (x : ℂ) : ℂ := (x ^ 5; x ^ 10)_∞ ^ 2 * (x ^ 10; x ^ 10)_∞ /
  ((x ^ 1; x ^ 10)_∞ * (x ^ 4; x ^ 10)_∞ * (x ^ 6; x ^ 10)_∞ * (x ^ 9; x ^ 10)_∞)

/-- `X₁ = θ₄(q⁵)H(q)`. -/
def n77_aj1_X1 (x : ℂ) : ℂ := (x ^ 5; x ^ 10)_∞ ^ 2 * (x ^ 10; x ^ 10)_∞ /
  ((x ^ 2; x ^ 10)_∞ * (x ^ 3; x ^ 10)_∞ * (x ^ 7; x ^ 10)_∞ * (x ^ 8; x ^ 10)_∞)

/-- `Y₁ = (q¹⁰; q¹⁰)_∞/(q⁴, q⁵, q⁶; q¹⁰)_∞`. -/
def n77_aj1_Y1 (x : ℂ) : ℂ :=
  (x ^ 10; x ^ 10)_∞ / ((x ^ 4; x ^ 10)_∞ * (x ^ 5; x ^ 10)_∞ * (x ^ 6; x ^ 10)_∞)

/-- `Y₂ = (q¹⁰; q¹⁰)_∞/(q², q⁵, q⁸; q¹⁰)_∞`. -/
def n77_aj1_Y2 (x : ℂ) : ℂ :=
  (x ^ 10; x ^ 10)_∞ / ((x ^ 2; x ^ 10)_∞ * (x ^ 5; x ^ 10)_∞ * (x ^ 8; x ^ 10)_∞)

/-- `Y₃ = (q⁴, q⁵, q⁶, q¹⁰; q¹⁰)_∞/((q²; q¹⁰)²(q³, q⁷; q¹⁰)(q⁸; q¹⁰)²)_∞`. -/
def n77_aj1_Y3 (x : ℂ) : ℂ :=
  (x ^ 4; x ^ 10)_∞ * (x ^ 5; x ^ 10)_∞ * (x ^ 6; x ^ 10)_∞ * (x ^ 10; x ^ 10)_∞ /
    ((x ^ 2; x ^ 10)_∞ ^ 2 * (x ^ 3; x ^ 10)_∞ * (x ^ 7; x ^ 10)_∞ * (x ^ 8; x ^ 10)_∞ ^ 2)

/-- `Y₄ = (q², q⁵, q⁸, q¹⁰; q¹⁰)_∞/((q; q¹⁰)(q⁴; q¹⁰)²(q⁶; q¹⁰)²(q⁹; q¹⁰))_∞`. -/
def n77_aj1_Y4 (x : ℂ) : ℂ :=
  (x ^ 2; x ^ 10)_∞ * (x ^ 5; x ^ 10)_∞ * (x ^ 8; x ^ 10)_∞ * (x ^ 10; x ^ 10)_∞ /
    ((x ^ 1; x ^ 10)_∞ * (x ^ 4; x ^ 10)_∞ ^ 2 * (x ^ 6; x ^ 10)_∞ ^ 2 * (x ^ 9; x ^ 10)_∞)

/-- `Y₅ = (q, q⁹, q¹⁰; q¹⁰)_∞/(q², q³, q⁷, q⁸; q¹⁰)_∞`. -/
def n77_aj1_Y5 (x : ℂ) : ℂ :=
  (x ^ 1; x ^ 10)_∞ * (x ^ 9; x ^ 10)_∞ * (x ^ 10; x ^ 10)_∞ /
    ((x ^ 2; x ^ 10)_∞ * (x ^ 3; x ^ 10)_∞ * (x ^ 7; x ^ 10)_∞ * (x ^ 8; x ^ 10)_∞)

/-- `Y₆ = (q³, q⁷, q¹⁰; q¹⁰)_∞/(q, q⁴, q⁶, q⁹; q¹⁰)_∞`. -/
def n77_aj1_Y6 (x : ℂ) : ℂ :=
  (x ^ 3; x ^ 10)_∞ * (x ^ 7; x ^ 10)_∞ * (x ^ 10; x ^ 10)_∞ /
    ((x ^ 1; x ^ 10)_∞ * (x ^ 4; x ^ 10)_∞ * (x ^ 6; x ^ 10)_∞ * (x ^ 9; x ^ 10)_∞)

/-- `Z₀ = (q², q³, q⁵; q⁵)_∞/(q, q⁴; q⁵)_∞²`. -/
def n77_aj1_Z0 (x : ℂ) : ℂ :=
  (x ^ 2; x ^ 5)_∞ * (x ^ 3; x ^ 5)_∞ * (x ^ 5; x ^ 5)_∞ / ((x; x ^ 5)_∞ * (x ^ 4; x ^ 5)_∞) ^ 2

/-- `Z₁ = (q, q⁴, q⁵; q⁵)_∞/(q², q³; q⁵)_∞²`. -/
def n77_aj1_Z1 (x : ℂ) : ℂ :=
  (x; x ^ 5)_∞ * (x ^ 4; x ^ 5)_∞ * (x ^ 5; x ^ 5)_∞ / ((x ^ 2; x ^ 5)_∞ * (x ^ 3; x ^ 5)_∞) ^ 2

/-- `θ₄(q)G(q) = (q; q)_∞/((−q; q)_∞(q, q⁴; q⁵)_∞)`. -/
def n77_aj1_TG (x : ℂ) : ℂ := (x; x)_∞ / (-x; x)_∞ / ((x; x ^ 5)_∞ * (x ^ 4; x ^ 5)_∞)

/-- `θ₄(q)H(q) = (q; q)_∞/((−q; q)_∞(q², q³; q⁵)_∞)`. -/
def n77_aj1_TH (x : ℂ) : ℂ := (x; x)_∞ / (-x; x)_∞ / ((x ^ 2; x ^ 5)_∞ * (x ^ 3; x ^ 5)_∞)

/-! ### The hypotheses -/

/-- The mock theta conjectures (Hickerson 1988) at `q`: `f₀(q) = −2Φ(q²) + X₀(q)` and
`f₁(q) = −2qΨ(q²) + X₁(q)` (not formalised; a hypothesis). -/
def n77_aj1_MTC (q : ℂ) : Prop :=
  n77_ac2_f0 q = -2 * n77_ac2_Phi (q ^ 2) + n77_aj1_X0 q ∧
    n77_ac2_f1 q = -2 * q * n77_ac2_Psi (q ^ 2) + n77_aj1_X1 q

/-- Watson's relations `χ₀ = 2F₀ − φ₀(−q)`, `χ₁ = 2F₁ + φ₁(−q)/q` for the defining series of
`χ₀`, `χ₁` (Andrews–Garvan (2.12)_R, (2.17)_R; not formalised; a hypothesis). -/
def n77_aj1_WatsonChi (q : ℂ) : Prop :=
  n77_ac1_chi0 q = 2 * n77_ac2_F0 q - n77_ac2_phi0 (-q) ∧
    n77_ac1_chi1 q = 2 * n77_ac2_F1 q + n77_ac2_phi1 (-q) / q

/-- The eight theta-product identities at `q` (not formalised; hypotheses):
`T₁: (X₀ + θ₄G)/2 = Y₃(q²)`, `T₂: q(θ₄H − X₁)/2 = −q²Y₄(q²)`,
`T₃: 2Y₃(q²) − X₀(−q) − X₀(q) = −2q²Y₁(q²)`, `T₄: Y₃(q²) − X₀(−q) = qY₅(q)`,
`T₅: X₁(−q) − X₁(q) + 2qY₄(q²) = 2qY₂(q²)`, `T₆: X₁(−q) + qY₄(q²) = Y₆(q)`,
`T₇: 2qY₁ + Y₃ = Z₀`, `T₈: 2Y₂ − Y₄ = Z₁`. -/
def n77_aj1_Theta (q : ℂ) : Prop :=
  (n77_aj1_X0 q + n77_aj1_TG q) / 2 = n77_aj1_Y3 (q ^ 2) ∧
  q * (n77_aj1_TH q - n77_aj1_X1 q) / 2 = -(q ^ 2 * n77_aj1_Y4 (q ^ 2)) ∧
  2 * n77_aj1_Y3 (q ^ 2) - n77_aj1_X0 (-q) - n77_aj1_X0 q = -(2 * (q ^ 2 * n77_aj1_Y1 (q ^ 2))) ∧
  n77_aj1_Y3 (q ^ 2) - n77_aj1_X0 (-q) = q * n77_aj1_Y5 q ∧
  n77_aj1_X1 (-q) - n77_aj1_X1 q + 2 * q * n77_aj1_Y4 (q ^ 2) = 2 * q * n77_aj1_Y2 (q ^ 2) ∧
  n77_aj1_X1 (-q) + q * n77_aj1_Y4 (q ^ 2) = n77_aj1_Y6 q ∧
  2 * q * n77_aj1_Y1 q + n77_aj1_Y3 q = n77_aj1_Z0 q ∧
  2 * n77_aj1_Y2 q - n77_aj1_Y4 q = n77_aj1_Z1 q

/-! ### Conversions -/

lemma n77_aj1_psi0_eq (q : ℂ) : n77_ac2_psi0 q = n6_c101_psi0 q := by
  unfold n77_ac2_psi0 n6_c101_psi0
  refine tsum_congr fun n ↦ ?_
  rw [show (n + 2).choose 2 = (n + 1) * (n + 2) / 2 by
    rw [Nat.choose_two_right, show n + 2 - 1 = n + 1 by omega, Nat.mul_comm]]

lemma n77_aj1_psi1_eq (q : ℂ) : n77_ac2_psi1f q = n6_c101_psi1 q := by
  unfold n77_ac2_psi1f n6_c101_psi1
  refine tsum_congr fun n ↦ ?_
  rw [show (n + 1).choose 2 = n * (n + 1) / 2 by
    rw [Nat.choose_two_right, show n + 1 - 1 = n by omega, Nat.mul_comm]]

lemma n77_aj1_theta4_G {q : ℂ} (hq : ‖q‖ < 1) : n6_c101_theta4 q * n6_c101_G q = n77_aj1_TG q := by
  have h := rr_first_prod hq
  have hG : n6_c101_G q = ((q; q ^ 5)_∞ * (q ^ 4; q ^ 5)_∞)⁻¹ :=
    (eq_inv_of_mul_eq_one_right h).trans rfl
  rw [n6_c101_theta4, theta4_eq_qPochhammerInf_div hq, hG, n77_aj1_TG, div_eq_mul_inv _ (_ * _)]

lemma n77_aj1_theta4_H {q : ℂ} (hq : ‖q‖ < 1) : n6_c101_theta4 q * n6_c101_H q = n77_aj1_TH q := by
  have h := rr_second_prod hq
  have hH : n6_c101_H q = ((q ^ 2; q ^ 5)_∞ * (q ^ 3; q ^ 5)_∞)⁻¹ :=
    (eq_inv_of_mul_eq_one_right h).trans rfl
  rw [n6_c101_theta4, theta4_eq_qPochhammerInf_div hq, hH, n77_aj1_TH, div_eq_mul_inv _ (_ * _)]

/-! ### The reduction -/

/-- At `q` (with the hypotheses at `q` and `−q`): the values of `φ₀(−q²)`, `φ₁(−q²)`, `F₀(q²)`,
`F₁(q²)`, `ψ₀(q)`, `ψ₁(q)` of Andrews–Garvan's identities. -/
theorem n77_aj1_step {q : ℂ} (hq0 : q ≠ 0) (hq : ‖q‖ < 1) (hM : n77_aj1_MTC q)
    (hM' : n77_aj1_MTC (-q)) (hT : n77_aj1_Theta q) :
    n6_c101_phi0 (-q ^ 2) = -n77_ac2_Phi (q ^ 2) + n77_aj1_Y3 (q ^ 2) ∧
    n6_c101_phi1 (-q ^ 2) = q ^ 2 * n77_ac2_Psi (q ^ 2) - q ^ 2 * n77_aj1_Y4 (q ^ 2) ∧
    n6_c101_F0 (q ^ 2) = 1 + n77_ac2_Phi (q ^ 2) - q ^ 2 * n77_aj1_Y1 (q ^ 2) ∧
    n6_c101_F1 (q ^ 2) = n77_ac2_Psi (q ^ 2) + n77_aj1_Y2 (q ^ 2) ∧
    n6_c101_psi0 q = n77_ac2_Phi (q ^ 2) + q * n77_aj1_Y5 q ∧
    n6_c101_psi1 q = q * n77_ac2_Psi (q ^ 2) + n77_aj1_Y6 q := by
  have hq' : ‖-q‖ < 1 := by rwa [norm_neg]
  obtain ⟨m0, m1⟩ := hM
  obtain ⟨m0', m1'⟩ := hM'
  rw [neg_sq] at m0' m1'
  change n6_c101_f0 q = _ at m0
  change n6_c101_f1 q = _ at m1
  change n6_c101_f0 (-q) = _ at m0'
  change n6_c101_f1 (-q) = _ at m1'
  obtain ⟨t1, t2, t3, t4, t5, t6, -, -⟩ := hT
  have w0 := n12_watson_W0 hq
  have w1 := n12_watson_W1 hq
  rw [n77_aj1_theta4_G hq] at w0
  rw [n77_aj1_theta4_H hq] at w1
  have e0 := n12_f0_eq hq
  have e0' := n12_f0_eq hq'
  have e1 := n12_f1_eq hq
  have e1' := n12_f1_eq hq'
  rw [neg_sq, neg_neg] at e0' e1'
  have p0 := n12_psi0_even hq
  have p1 := n12_psi1_odd hq
  have hd : q * q⁻¹ = 1 := mul_inv_cancel₀ hq0
  have hd2 : q ^ 2 * q⁻¹ = q := by rw [pow_two, mul_assoc, hd, mul_one]
  have hphi0 : n6_c101_phi0 (-q ^ 2) = -n77_ac2_Phi (q ^ 2) + n77_aj1_Y3 (q ^ 2) := by
    linear_combination w0 / 2 + m0 / 2 + t1
  have hphi1 : n6_c101_phi1 (-q ^ 2) =
      q ^ 2 * n77_ac2_Psi (q ^ 2) - q ^ 2 * n77_aj1_Y4 (q ^ 2) := by
    have h : n6_c101_phi1 (-q ^ 2) = q * (n77_aj1_TH q - n6_c101_f1 q) / 2 := by
      rw [div_eq_mul_inv] at w1
      linear_combination q / 2 * w1 - n6_c101_phi1 (-q ^ 2) * hd
    rw [h, m1]; linear_combination t2
  have hpsi0a : n6_c101_psi0 q =
      n77_ac2_Phi (q ^ 2) + n77_aj1_Y3 (q ^ 2) - n77_aj1_X0 (-q) := by
    linear_combination e0' + hphi0 - m0'
  have hpsi0' : n6_c101_psi0 (-q) =
      n77_ac2_Phi (q ^ 2) + n77_aj1_Y3 (q ^ 2) - n77_aj1_X0 q := by
    linear_combination e0 + hphi0 - m0
  have hpsi1a : n6_c101_psi1 q =
      q * n77_ac2_Psi (q ^ 2) + n77_aj1_X1 (-q) + q * n77_aj1_Y4 (q ^ 2) := by
    have h : n6_c101_psi1 q = n6_c101_f1 (-q) - n6_c101_phi1 (-q ^ 2) / q := by
      rw [e1', div_neg]; ring
    rw [h, m1', hphi1, div_eq_mul_inv]
    linear_combination (n77_aj1_Y4 (q ^ 2) - n77_ac2_Psi (q ^ 2)) * hd2
  have hpsi1' : n6_c101_psi1 (-q) =
      -(q * n77_ac2_Psi (q ^ 2)) + n77_aj1_X1 q - q * n77_aj1_Y4 (q ^ 2) := by
    have h : n6_c101_psi1 (-q) = n6_c101_f1 q + n6_c101_phi1 (-q ^ 2) / q := by
      rw [e1]; ring
    rw [h, m1, hphi1, div_eq_mul_inv]
    linear_combination (n77_ac2_Psi (q ^ 2) - n77_aj1_Y4 (q ^ 2)) * hd2
  refine ⟨hphi0, hphi1, ?_, ?_, by linear_combination hpsi0a + t4,
    by linear_combination hpsi1a + t6⟩
  · linear_combination (-p0 + hpsi0a + hpsi0' + t3) / 2
  · have h : 2 * q * n6_c101_F1 (q ^ 2) = 2 * q * (n77_ac2_Psi (q ^ 2) + n77_aj1_Y2 (q ^ 2)) := by
      linear_combination -p1 + hpsi1a - hpsi1' + t5
    exact mul_left_cancel₀ (mul_ne_zero two_ne_zero hq0) h

lemma n77_aj1_sqrt {Q : ℂ} (hQ0 : Q ≠ 0) (hQ : ‖Q‖ < 1) :
    ∃ q : ℂ, q ^ 2 = Q ∧ q ≠ 0 ∧ ‖q‖ < 1 := by
  obtain ⟨q, hq⟩ := IsAlgClosed.exists_pow_nat_eq Q (n := 2) (by norm_num)
  refine ⟨q, hq, fun h ↦ hQ0 (by rw [← hq, h]; ring), ?_⟩
  have h2 : ‖q‖ ^ 2 < 1 := by rw [← norm_pow, hq]; exact hQ
  nlinarith [norm_nonneg q]

/-- **Andrews–Garvan's reduction**: the mock theta conjectures (`n77_aj1_MTC`), Watson's
relations for `χ₀`, `χ₁` (`n77_aj1_WatsonChi`) and the theta identities (`n77_aj1_Theta`) on the
punctured disc give the ten identities `n77_ac2_AG0`, `n77_ac2_AG1`, `n77_ac2_AG8` (Andrews–Garvan
(3.1)_R–(3.10)_R) at every `0 < ‖Q‖ < 1`. -/
theorem n77_aj1_AG_of (hM : ∀ q : ℂ, q ≠ 0 → ‖q‖ < 1 → n77_aj1_MTC q)
    (hT : ∀ q : ℂ, q ≠ 0 → ‖q‖ < 1 → n77_aj1_Theta q)
    (hW : ∀ q : ℂ, q ≠ 0 → ‖q‖ < 1 → n77_aj1_WatsonChi q) {Q : ℂ} (hQ0 : Q ≠ 0)
    (hQ : ‖Q‖ < 1) : n77_ac2_AG0 Q ∧ n77_ac2_AG1 Q ∧ n77_ac2_AG8 Q := by
  obtain ⟨q, rfl, hq0, hq⟩ := n77_aj1_sqrt hQ0 hQ
  have hq' : ‖-q‖ < 1 := by rwa [norm_neg]
  have hq0' : -q ≠ 0 := neg_ne_zero.mpr hq0
  obtain ⟨a0, a1, a2, a3, -, -⟩ :=
    n77_aj1_step hq0 hq (hM q hq0 hq) (hM (-q) hq0' hq') (hT q hq0 hq)
  have hQ' : ‖-q ^ 2‖ < 1 := by rwa [norm_neg]
  have hQ0' : -q ^ 2 ≠ 0 := neg_ne_zero.mpr hQ0
  obtain ⟨-, -, -, -, b4, b5⟩ := n77_aj1_step hQ0 hQ (hM _ hQ0 hQ) (hM _ hQ0' hQ') (hT _ hQ0 hQ)
  obtain ⟨-, -, -, -, -, -, t7, t8⟩ := hT _ hQ0 hQ
  obtain ⟨c0, c1⟩ := hW _ hQ0 hQ
  obtain ⟨m0, m1⟩ := hM _ hQ0 hQ
  have hd : q ^ 2 * (q ^ 2)⁻¹ = 1 := mul_inv_cancel₀ hQ0
  refine ⟨?_, ?_, fun i ↦ ?_⟩
  · rw [n77_ac2_AG0, c0]
    change 2 * n6_c101_F0 (q ^ 2) - n6_c101_phi0 (-q ^ 2) = _
    rw [a0, a2, ← n77_aj1_Z0, ← t7]
    ring
  · rw [n77_ac2_AG1, c1]
    change 2 * n6_c101_F1 (q ^ 2) + n6_c101_phi1 (-q ^ 2) / q ^ 2 = _
    rw [a1, a3, ← n77_aj1_Z1, ← t8, div_eq_mul_inv]
    linear_combination (n77_ac2_Psi (q ^ 2) - n77_aj1_Y4 (q ^ 2)) * hd
  · fin_cases i
    · refine a2.trans ?_
      simp only [n77_aj1_Y1, n77_ac2_AGrhs, Fin.zero_eta, Matrix.cons_val_zero]; ring
    · exact a3
    · exact a0
    · exact a1
    · exact (n77_aj1_psi0_eq _).trans b4
    · exact (n77_aj1_psi1_eq _).trans b5
    · exact m0
    · exact m1

/-- v286 Theorem 332 (4) inside the disc and Corollary 155 inside the disc from the mock theta
conjectures, Watson's relations for `χ₀`, `χ₁` and the theta identities (through
`n77_aj1_AG_of`); not tagged, the hypotheses differ from those of the tagged versions
`n77_ac2_theorem332_four_in`, `n77_ac2_cor155_in`. -/
theorem n77_aj1_cor155_in_of (hM : ∀ q : ℂ, q ≠ 0 → ‖q‖ < 1 → n77_aj1_MTC q)
    (hT : ∀ q : ℂ, q ≠ 0 → ‖q‖ < 1 → n77_aj1_Theta q)
    (hW : ∀ q : ℂ, q ≠ 0 → ‖q‖ < 1 → n77_aj1_WatsonChi q) {q : ℂ} (hq0 : q ≠ 0)
    (hq : ‖q‖ < 1) :
    n77_ac2_chi0S q = n77_ac1_chi0 q ∧ n77_ac2_chi1S q = n77_ac1_chi1 q ∧
      ∀ i : Fin 8, n77_ac2_starVec q i = n77_ac2_funVec q i := by
  obtain ⟨h0, h1, h8⟩ := n77_aj1_AG_of hM hT hW hq0 hq
  exact n77_ac2_cor155_in hq0 hq h0 h1 h8

end MockTheta.N77
