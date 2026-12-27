module

public import MockTheta.N77AC2T332a
public import QSeries.AppellLerch.G3Lambert
public import QSeries.AppellLerch.InvJTheta
import Mathlib.Tactic

/-!
# `Φ(q²)` and `Ψ(q²)` as Appell–Lerch sums of nome `q³⁰`

For `q ∈ ℂ`, `0 < |q| < 1`, with `m = appellLerch`, `J_k = (q^k; q^k)_∞`:

* `n77_aj6_Phi2`: `Φ(q²) = −q⁻²m(q⁴, q³⁰, q²⁰) − m(q¹⁴, q³⁰, q¹⁰) + q²J₃₀³/(J₁₀ j(q⁶; q³⁰))`;
* `n77_aj6_Psi2`: `qΨ(q²) = −q⁻³m(q², q³⁰, q¹⁰) − q⁻⁹m(q⁻⁸, q³⁰, q²⁰) + q³J₃₀³/(J₁₀ j(q¹²; q³⁰))`.

From the Lambert series of `g₃` split into three Appell–Lerch series
(`qPochhammerInf_mul_g3Ser_eq_alSum` with nome `q¹⁰`), `Σ(−1)ʳQ^{r(r+1)/2}/(1 − xQʳ) = J_Q³/j(x; Q)`
(`hasSum_inv_jTheta`), `j(q¹⁰; q³⁰) = j(q²⁰; q³⁰) = J₁₀` and the symmetries of `m`.
-/

@[expose] public section

open Finset
open scoped QTheory

noncomputable section

namespace MockTheta.N77

open QSeries.AppellLerch QSeries.Analytic QSeries.Identities

variable {q : ℂ}

lemma n77_aj6_g31_eq (w Q : ℂ) : n77_ac1_g31 w Q = g3Ser w Q := by
  refine tsum_congr fun n ↦ ?_
  rw [n77_ac1_g31t, show n ^ 2 + n = n * (n + 1) by ring]

lemma n77_aj6_alSum_eq {x Q z : ℂ} (hj : jTheta Q z ≠ 0) :
    alSum x Q z = jTheta Q z * appellLerch x Q z := by
  rw [appellLerch]; field_simp

lemma n77_aj6_pow_ne (hq0 : q ≠ 0) (hq : ‖q‖ < 1) {a b : ℕ} (hab : ∀ k : ℤ, (a : ℤ) ≠ b * k) :
    ∀ k : ℤ, q ^ a ≠ (q ^ b) ^ k := by
  intro k h
  have h2 := congrArg norm h
  rw [norm_zpow, norm_pow, norm_pow, ← zpow_natCast, ← zpow_natCast, ← zpow_mul] at h2
  exact hab k (zpow_right_injective₀ (norm_pos_iff.mpr hq0) hq.ne h2)

/-- `Σ_r alTerm(x, Q, Q, r) = J_Q³/j(x; Q)`. -/
lemma n77_aj6_alSum_self {x Q : ℂ} (hQ0 : Q ≠ 0) (hQ : ‖Q‖ < 1) (hx : x ≠ 0)
    (hxq : ∀ k : ℤ, x ≠ Q ^ k) : alSum x Q Q = qPochhammerInf Q Q ^ 3 / jTheta Q x := by
  rw [alSum]
  refine ((hasSum_inv_jTheta hQ0 hQ hx hxq).congr_fun fun r ↦ ?_).tsum_eq
  rw [alTerm, zTri_eq_zChoose2, zChoose2_add_one, zpow_add₀ hQ0, zpow_sub_one₀ hQ0]
  field_simp

/-- `alSum(x⁻¹, Q, Q·u) = (j(u; Q)/u)·x·m(x, Q, Q/u)`, for `j(u; Q) ≠ 0`. -/
lemma n77_aj6_alSum_shift {x Q u : ℂ} (hQ0 : Q ≠ 0) (hQ : ‖Q‖ < 1) (hx : x ≠ 0) (hu : u ≠ 0)
    (hj : jTheta Q u ≠ 0) :
    alSum x⁻¹ Q (Q * u) = -(jTheta Q u / u) * (x * appellLerch x Q (Q * u⁻¹)) := by
  have hj' : jTheta Q (Q * u) ≠ 0 := by
    rw [jTheta_mul_q hQ0 hQ hu]; exact neg_ne_zero.mpr (div_ne_zero hj hu)
  rw [n77_aj6_alSum_eq hj', jTheta_mul_q hQ0 hQ hu, appellLerch_mul_q hQ0 hQ hu,
    appellLerch_mul_q hQ0 hQ (inv_ne_zero hu), ← appellLerch_inv hQ0 hQ hx (inv_ne_zero hu),
    inv_inv]

lemma n77_aj6_q10 (hq0 : q ≠ 0) (hq : ‖q‖ < 1) :
    q ^ 10 ≠ 0 ∧ ‖q ^ 10‖ < 1 ∧ (q ^ 10) ^ 3 ≠ 0 ∧ ‖(q ^ 10) ^ 3‖ < 1 := by
  have h1 : ‖q ^ 10‖ < 1 := by
    rw [norm_pow]; exact pow_lt_one₀ (norm_nonneg _) hq (by norm_num)
  refine ⟨pow_ne_zero 10 hq0, h1, pow_ne_zero 3 (pow_ne_zero 10 hq0), ?_⟩
  rw [norm_pow]; exact pow_lt_one₀ (norm_nonneg _) h1 (by norm_num)

/-- The Lambert split of `J₁₀·g₃(qᵃ, q¹⁰)` for `a ∈ {2, 4}`, with `Q = (q¹⁰)³`. -/
lemma n77_aj6_g3_split (hq0 : q ≠ 0) (hq : ‖q‖ < 1) (a : ℕ)
    (ha : ∀ k : ℤ, (3 * a + 30 : ℤ) ≠ 30 * k)
    (ha6 : ∀ k : ℤ, (3 * a : ℤ) ≠ 30 * k) :
    qPochhammerInf (q ^ 10) (q ^ 10) * g3Ser (q ^ a) (q ^ 10) =
      qPochhammerInf ((q ^ 10) ^ 3) ((q ^ 10) ^ 3) ^ 3 / jTheta ((q ^ 10) ^ 3) (q ^ (3 * a)) +
      q ^ a * alSum (q ^ (10 - 3 * (a : ℤ)))⁻¹ ((q ^ 10) ^ 3) ((q ^ 10) ^ 3 * q ^ 10) +
      (q ^ a) ^ 2 *
        alSum (q ^ (20 - 3 * (a : ℤ)))⁻¹ ((q ^ 10) ^ 3) ((q ^ 10) ^ 3 * (q ^ 10) ^ 2) := by
  obtain ⟨h10, h10', h30, h30'⟩ := n77_aj6_q10 hq0 hq
  have hx3 : ∀ k : ℤ, (q ^ a) ^ 3 * (q ^ 10) ^ 3 ≠ ((q ^ 10) ^ 3) ^ k := by
    intro k
    rw [← pow_mul, ← pow_mul, ← pow_add]
    exact n77_aj6_pow_ne hq0 hq (a := a * 3 + 10 * 3) (b := 10 * 3)
      (fun k ↦ by push_cast; intro h; exact ha k (by linarith)) k
  have e1 : alSum ((q ^ a) ^ 3) ((q ^ 10) ^ 3) ((q ^ 10) ^ 3) =
      qPochhammerInf ((q ^ 10) ^ 3) ((q ^ 10) ^ 3) ^ 3 / jTheta ((q ^ 10) ^ 3) (q ^ (3 * a)) := by
    rw [← pow_mul, show a * 3 = 3 * a by ring]
    refine n77_aj6_alSum_self h30 h30' (pow_ne_zero _ hq0) fun k ↦ ?_
    rw [← pow_mul]
    exact n77_aj6_pow_ne hq0 hq (fun k ↦ by push_cast; intro h; exact ha6 k (by linarith)) k
  have e2 : (q ^ a) ^ 3 / q ^ 10 = (q ^ (10 - 3 * (a : ℤ)))⁻¹ := by
    rw [← zpow_neg, neg_sub, zpow_sub₀ hq0,
      show (3 * (a : ℤ)) = ((3 * a : ℕ) : ℤ) by push_cast; ring,
      zpow_natCast, zpow_ofNat]
    ring
  have e4 : (q ^ a) ^ 3 / (q ^ 10) ^ 2 = (q ^ (20 - 3 * (a : ℤ)))⁻¹ := by
    rw [← zpow_neg, neg_sub, zpow_sub₀ hq0,
      show (3 * (a : ℤ)) = ((3 * a : ℕ) : ℤ) by push_cast; ring,
      zpow_natCast, zpow_ofNat]
    ring
  rw [qPochhammerInf_mul_g3Ser_eq_alSum h10 h10' (pow_ne_zero a hq0) hx3]
  rw [e2, e4, e1, show (q ^ 10) ^ 4 = (q ^ 10) ^ 3 * q ^ 10 by ring,
    show (q ^ 10) ^ 5 = (q ^ 10) ^ 3 * (q ^ 10) ^ 2 by ring]

/-- `alSum(y, Q, Q·u) = −(j(u; Q)/u)·m(y, Q, u)`, for `j(u; Q) ≠ 0`. -/
lemma n77_aj6_alSum_shift0 {y Q u : ℂ} (hQ0 : Q ≠ 0) (hQ : ‖Q‖ < 1) (hu : u ≠ 0)
    (hj : jTheta Q u ≠ 0) : alSum y Q (Q * u) = -(jTheta Q u / u) * appellLerch y Q u := by
  have hj' : jTheta Q (Q * u) ≠ 0 := by
    rw [jTheta_mul_q hQ0 hQ hu]; exact neg_ne_zero.mpr (div_ne_zero hj hu)
  rw [n77_aj6_alSum_eq hj', jTheta_mul_q hQ0 hQ hu, appellLerch_mul_q hQ0 hQ hu]

lemma n77_aj6_J10_ne (hq0 : q ≠ 0) (hq : ‖q‖ < 1) : qPochhammerInf (q ^ 10) (q ^ 10) ≠ 0 :=
  QSeries.AppellLerch.qPochhammerInf_self_ne_zero (n77_aj6_q10 hq0 hq).2.1

/-- **`Φ(q²)` as Appell–Lerch sums**: `Φ(q²) = −q⁻²m(q⁴, q³⁰, q²⁰) − m(q¹⁴, q³⁰, q¹⁰) +
q²J₃₀³/(J₁₀ j(q⁶; q³⁰))`. -/
theorem n77_aj6_Phi2 (hq0 : q ≠ 0) (hq : ‖q‖ < 1) :
    n77_ac2_Phi (q ^ 2) = -(appellLerch (q ^ 4) (q ^ 30) (q ^ 20) / q ^ 2) -
      appellLerch (q ^ 14) (q ^ 30) (q ^ 10) + q ^ 2 * qPochhammerInf (q ^ 30) (q ^ 30) ^ 3 /
        (qPochhammerInf (q ^ 10) (q ^ 10) * jTheta (q ^ 30) (q ^ 6)) := by
  obtain ⟨h10, h10', h30, h30'⟩ := n77_aj6_q10 hq0 hq
  have hJ := n77_aj6_J10_ne hq0 hq
  have hS := n77_aj6_g3_split hq0 hq 2 (fun k h ↦ by omega) (fun k h ↦ by omega)
  have j1 := jTheta_cube_self h10 h10'
  have j2 := jTheta_cube_sq h10 h10'
  rw [show (10 - 3 * ((2 : ℕ) : ℤ)) = ((4 : ℕ) : ℤ) by norm_num,
    show (20 - 3 * ((2 : ℕ) : ℤ)) = ((14 : ℕ) : ℤ) by norm_num, zpow_natCast, zpow_natCast,
    n77_aj6_alSum_shift h30 h30' (pow_ne_zero 4 hq0) h10 (by rw [j1]; exact hJ),
    n77_aj6_alSum_shift h30 h30' (pow_ne_zero 14 hq0) (pow_ne_zero 2 h10) (by rw [j2]; exact hJ),
    j1, j2, show (q ^ 10) ^ 3 * (q ^ 10)⁻¹ = q ^ 20 by field_simp,
    show (q ^ 10) ^ 3 * ((q ^ 10) ^ 2)⁻¹ = q ^ 10 by field_simp,
    show (q ^ 10) ^ 3 = q ^ 30 by ring] at hS
  rw [n77_ac2_Phi, n77_aj6_g31_eq, show (q ^ 2) ^ 5 = q ^ 10 by ring]
  apply mul_left_cancel₀ hJ
  rw [show (3 * 2 : ℕ) = 6 from rfl] at hS
  linear_combination (norm := skip) q ^ 2 * hS
  field_simp
  ring

/-- **`qΨ(q²)` as Appell–Lerch sums**: `qΨ(q²) = −q⁻³m(q², q³⁰, q¹⁰) − q⁻⁹m(q⁻⁸, q³⁰, q²⁰) +
q³J₃₀³/(J₁₀ j(q¹²; q³⁰))`. -/
theorem n77_aj6_Psi2 (hq0 : q ≠ 0) (hq : ‖q‖ < 1) :
    q * n77_ac2_Psi (q ^ 2) = -(appellLerch (q ^ 2) (q ^ 30) (q ^ 10) / q ^ 3) -
      appellLerch (q ^ 8)⁻¹ (q ^ 30) (q ^ 20) / q ^ 9 +
        q ^ 3 * qPochhammerInf (q ^ 30) (q ^ 30) ^ 3 /
          (qPochhammerInf (q ^ 10) (q ^ 10) * jTheta (q ^ 30) (q ^ 12)) := by
  obtain ⟨h10, h10', h30, h30'⟩ := n77_aj6_q10 hq0 hq
  have hJ := n77_aj6_J10_ne hq0 hq
  have hS := n77_aj6_g3_split hq0 hq 4 (fun k h ↦ by omega) (fun k h ↦ by omega)
  have j1 := jTheta_cube_self h10 h10'
  have j2 := jTheta_cube_sq h10 h10'
  rw [show (10 - 3 * ((4 : ℕ) : ℤ)) = -((2 : ℕ) : ℤ) by norm_num,
    show (20 - 3 * ((4 : ℕ) : ℤ)) = ((8 : ℕ) : ℤ) by norm_num, zpow_neg, inv_inv, zpow_natCast,
    zpow_natCast,
    n77_aj6_alSum_shift0 h30 h30' h10 (by rw [j1]; exact hJ),
    n77_aj6_alSum_shift0 h30 h30' (pow_ne_zero 2 h10) (by rw [j2]; exact hJ),
    j1, j2, show (q ^ 10) ^ 2 = q ^ 20 by ring, show (q ^ 10) ^ 3 = q ^ 30 by ring] at hS
  rw [n77_ac2_Psi, n77_aj6_g31_eq, show (q ^ 2) ^ 5 = q ^ 10 by ring,
    show (q ^ 2) ^ 2 = q ^ 4 by ring]
  apply mul_left_cancel₀ hJ
  rw [show (3 * 4 : ℕ) = 12 from rfl] at hS
  linear_combination (norm := skip) q ^ 3 * hS
  field_simp
  ring

end MockTheta.N77

end
