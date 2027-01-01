module

public import MockTheta.N77AC2T332b
import Mathlib.Tactic

/-!
# v286 Theorem 332 (4): `χ₀⋆`, `χ₁⋆` and the Euler series `𝓔_m(a; q)`, `𝓔⁻_m(a; q)`

`𝓔_m(a; q) = Σ q^{an}/(q^m; q^m)_n` (`n77_ac2_E`), `𝓔⁻_m(a; q) = Σ (−1)ⁿq^{m·n(n−1)/2 + an}/
(q^m; q^m)_n` (`n77_ac2_Em`); for `0 < a < m` both converge on both sides of the unit circle,
to `(q^a; q^m)_∞^{∓1}` inside and `(q^{m−a}; q^m)_∞^{±1}` at `1/q` (Euler's two expansions).
`χ₀⋆ = 2 + (3/2)(h₁ + h₄) − J₀𝓔₅(1)𝓔₅(4)`, `χ₁⋆ = (3/2)(h₂ + h₃) + q⁻¹J₁𝓔₅(2)𝓔₅(3)`.
Inside the disc `χ⋆ = χ` is proved given the two Andrews–Garvan identities for `χ₀`, `χ₁`
(through Hickerson's proof of the mock theta conjectures; not formalised, hypotheses).
-/

@[expose] public section

open Finset Filter Topology QSeries.Analytic
open scoped QTheory

noncomputable section

namespace MockTheta.N77

/-- `𝓔_m(a; q) = Σ_n q^{an}/(q^m; q^m)_n`. -/
def n77_ac2_E (m a : ℕ) (q : ℂ) : ℂ := ∑' n : ℕ, q ^ (a * n) / (q ^ m; q ^ m)_n

/-- `𝓔⁻_m(a; q) = Σ_n (−1)ⁿq^{m·n(n−1)/2 + an}/(q^m; q^m)_n`. -/
def n77_ac2_Em (m a : ℕ) (q : ℂ) : ℂ :=
  ∑' n : ℕ, (-1) ^ n * q ^ (m * n.choose 2 + a * n) / (q ^ m; q ^ m)_n

lemma n77_ac2_norm_pow_lt {q : ℂ} (hq : ‖q‖ < 1) {k : ℕ} (hk : 0 < k) : ‖q ^ k‖ < 1 := by
  rw [norm_pow]; exact pow_lt_one₀ (norm_nonneg _) hq (by omega)

/-- `𝓔_m(a; q) = 1/(q^a; q^m)_∞` inside the disc. -/
lemma n77_ac2_E_in {q : ℂ} (hq : ‖q‖ < 1) {m a : ℕ} (ha : 0 < a) (hm : 0 < m) :
    HasSum (fun n : ℕ ↦ q ^ (a * n) / (q ^ m; q ^ m)_n) ((q ^ a; q ^ m)_∞)⁻¹ := by
  have h := hasSum_inv_qPochhammerInf (n77_ac2_norm_pow_lt hq hm) (n77_ac2_norm_pow_lt hq ha)
  refine h.congr_fun fun n ↦ ?_
  rw [pow_mul]

/-- `𝓔⁻_m(a; q) = (q^a; q^m)_∞` inside the disc. -/
lemma n77_ac2_Em_in {q : ℂ} (hq : ‖q‖ < 1) {m a : ℕ} (hm : 0 < m) :
    HasSum (fun n : ℕ ↦ (-1) ^ n * q ^ (m * n.choose 2 + a * n) / (q ^ m; q ^ m)_n)
      (q ^ a; q ^ m)_∞ := by
  have h := hasSum_qPochhammerInf_euler' (n77_ac2_norm_pow_lt hq hm) (q ^ a)
  refine h.congr_fun fun n ↦ ?_
  rw [eulerCoeff, pow_add, pow_mul, pow_mul]
  ring

lemma n77_ac2_poch_qm_inv {q : ℂ} (hq0 : q ≠ 0) (m n : ℕ) :
    (q⁻¹ ^ m; q⁻¹ ^ m)_n = (-1) ^ n * (q ^ m; q ^ m)_n / ((q ^ m) ^ n * (q ^ m) ^ n.choose 2) := by
  rw [inv_pow]; exact n77_ac2_poch_inv_eq (pow_ne_zero _ hq0) (pow_ne_zero _ hq0) n

/-- `𝓔_m(a; 1/q) = (q^{m−a}; q^m)_∞`. -/
lemma n77_ac2_E_out {q : ℂ} (hq0 : q ≠ 0) (hq : ‖q‖ < 1) {m a : ℕ} (ham : a ≤ m) (hm : 0 < m) :
    HasSum (fun n : ℕ ↦ q⁻¹ ^ (a * n) / (q⁻¹ ^ m; q⁻¹ ^ m)_n) (q ^ (m - a); q ^ m)_∞ := by
  have h := hasSum_qPochhammerInf_euler' (n77_ac2_norm_pow_lt hq hm) (q ^ (m - a))
  refine h.congr_fun fun n ↦ ?_
  have hp := qPochhammer_self_ne_zero (n77_ac2_norm_pow_lt hq hm) n
  have hs : ((-1 : ℂ) ^ n) * (-1) ^ n = 1 := by rw [← mul_pow]; simp
  have e : (q ^ m) ^ n = (q ^ (m - a)) ^ n * q ^ (a * n) := by
    rw [← pow_mul, ← pow_mul, ← pow_add]; congr 1
    rw [Nat.sub_mul]; have : a * n ≤ m * n := Nat.mul_le_mul_right n ham; omega
  rw [eulerCoeff, n77_ac2_poch_qm_inv hq0, inv_pow, e]
  field_simp
  rw [← pow_mul, Even.neg_one_pow ⟨n, by ring⟩]

/-- `𝓔⁻_m(a; 1/q) = 1/(q^{m−a}; q^m)_∞`. -/
lemma n77_ac2_Em_out {q : ℂ} (hq0 : q ≠ 0) (hq : ‖q‖ < 1) {m a : ℕ} (ham : a < m) :
    HasSum (fun n : ℕ ↦ (-1) ^ n * q⁻¹ ^ (m * n.choose 2 + a * n) / (q⁻¹ ^ m; q⁻¹ ^ m)_n)
      ((q ^ (m - a); q ^ m)_∞)⁻¹ := by
  have hm : 0 < m := by omega
  have h := hasSum_inv_qPochhammerInf (n77_ac2_norm_pow_lt hq hm)
    (n77_ac2_norm_pow_lt hq (show 0 < m - a by omega))
  refine h.congr_fun fun n ↦ ?_
  have hp := qPochhammer_self_ne_zero (n77_ac2_norm_pow_lt hq hm) n
  have hs : ((-1 : ℂ) ^ n) * (-1) ^ n = 1 := by rw [← mul_pow]; simp
  have e : (q ^ m) ^ n = (q ^ (m - a)) ^ n * q ^ (a * n) := by
    rw [← pow_mul, ← pow_mul, ← pow_add]; congr 1
    rw [Nat.sub_mul]; have : a * n ≤ m * n := Nat.mul_le_mul_right n ham.le; omega
  rw [n77_ac2_poch_qm_inv hq0, inv_pow, pow_add, pow_mul, e]
  field_simp

/-- The series of `h_a(q)` converges inside the disc (`1 ≤ a ≤ 4`). -/
lemma n77_ac2_hasSum_h {q : ℂ} (hq0 : q ≠ 0) (hq : ‖q‖ < 1) {a : ℕ} (ha : 1 ≤ a) (ha4 : a ≤ 4) :
    HasSum (fun n : ℕ ↦ q * (q ^ 5 / q ^ a) ^ n / (q ^ a; q ^ 5)_(n + 1)) (n77_ac2_h a q) := by
  obtain ⟨h5, h5n, ha0, hk⟩ := n77_ac2_q5_hyp hq0 hq ha
  have hp := n77_ac2_poch_ne hk
  obtain ⟨C, hC⟩ := QSeries.Analytic.RogersFineZero.inv_bdd h5n hp
  have hr : ‖q ^ 5 / q ^ a‖ < 1 := by
    rw [show q ^ 5 / q ^ a = q ^ (5 - a) by rw [div_eq_iff ha0, ← pow_add]; congr 1; omega]
    exact n77_ac2_norm_pow_lt hq (by omega)
  have hs : Summable fun n : ℕ ↦ q * (q ^ 5 / q ^ a) ^ n / (q ^ a; q ^ 5)_(n + 1) := by
    refine Summable.of_norm_bounded
      ((summable_geometric_of_lt_one (norm_nonneg _) hr).mul_left (‖q‖ * C)) fun n ↦ ?_
    rw [div_eq_mul_inv, norm_mul, norm_mul, norm_pow]
    calc ‖q‖ * ‖q ^ 5 / q ^ a‖ ^ n * ‖((q ^ a; q ^ 5)_(n + 1))⁻¹‖
        ≤ ‖q‖ * ‖q ^ 5 / q ^ a‖ ^ n * C := by gcongr; exact hC _
      _ = _ := by ring
  convert hs.hasSum using 1
  rw [n77_ac2_h, n77_ac1_g33, ← tsum_mul_left]
  exact tsum_congr fun n ↦ by ring

/-- `χ₀⋆(q) = 2 + (3/2)(h₁(q) + h₄(q)) − J₀(q)𝓔₅(1; q)𝓔₅(4; q)`. -/
def n77_ac2_chi0S (q : ℂ) : ℂ :=
  2 + 3 / 2 * (n77_ac2_h 1 q + n77_ac2_h 4 q) - n77_ac2_J0 q * n77_ac2_E 5 1 q * n77_ac2_E 5 4 q

/-- `χ₁⋆(q) = (3/2)(h₂(q) + h₃(q)) + q⁻¹J₁(q)𝓔₅(2; q)𝓔₅(3; q)`. -/
def n77_ac2_chi1S (q : ℂ) : ℂ :=
  3 / 2 * (n77_ac2_h 2 q + n77_ac2_h 3 q) + q⁻¹ * n77_ac2_J1 q * n77_ac2_E 5 2 q *
    n77_ac2_E 5 3 q

/-- The Andrews–Garvan identity for `χ₀` (Hickerson): `χ₀ = 2 + 3Φ − (q², q³, q⁵; q⁵)_∞/
(q, q⁴; q⁵)_∞²` (not formalised; a hypothesis). -/
def n77_ac2_AG0 (q : ℂ) : Prop :=
  n77_ac1_chi0 q = 2 + 3 * n77_ac2_Phi q -
    (q ^ 2; q ^ 5)_∞ * (q ^ 3; q ^ 5)_∞ * (q ^ 5; q ^ 5)_∞ / ((q; q ^ 5)_∞ * (q ^ 4; q ^ 5)_∞) ^ 2

/-- The Andrews–Garvan identity for `χ₁` (Hickerson): `χ₁ = 3Ψ + (q, q⁴, q⁵; q⁵)_∞/
(q², q³; q⁵)_∞²` (not formalised; a hypothesis). -/
def n77_ac2_AG1 (q : ℂ) : Prop :=
  n77_ac1_chi1 q = 3 * n77_ac2_Psi q +
    (q; q ^ 5)_∞ * (q ^ 4; q ^ 5)_∞ * (q ^ 5; q ^ 5)_∞ / ((q ^ 2; q ^ 5)_∞ * (q ^ 3; q ^ 5)_∞) ^ 2

/-- **v286 Theorem 332 (4)** outside the disc: for `0 < ‖q‖ < 1`,
`χ₀⋆(1/q) = 2 − (3/2)A(q)` and `χ₁⋆(1/q) = −(3/2)qB(q)` (the continued-law values of v53
Theorem 35 (i)); the constituent series of `h_a` and `𝓔₅(a)` converge at `q` and at `1/q`.
Scope: `q ≠ 0`; the values of `𝓔₅(a; 1/q)` are not needed (the factor `J₀(1/q) = 0`).
[formalises: v286 Theorem 332 (4, outside the disc)] -/
theorem n77_ac2_theorem332_four_out {q : ℂ} (hq0 : q ≠ 0) (hq : ‖q‖ < 1) :
    n77_ac2_chi0S q⁻¹ = 2 - 3 / 2 * n77_ac1_FA q ∧
      n77_ac2_chi1S q⁻¹ = -(3 / 2) * (q * n77_ac1_FB q) ∧
      (∀ a : ℕ, 1 ≤ a → a ≤ 4 →
        HasSum (fun n : ℕ ↦ q * (q ^ 5 / q ^ a) ^ n / (q ^ a; q ^ 5)_(n + 1)) (n77_ac2_h a q) ∧
        HasSum (fun n : ℕ ↦ q⁻¹ * (q⁻¹ ^ 5 / q⁻¹ ^ a) ^ n / (q⁻¹ ^ a; q⁻¹ ^ 5)_(n + 1))
          (n77_ac2_h a q⁻¹) ∧
        HasSum (fun n : ℕ ↦ q ^ (a * n) / (q ^ 5; q ^ 5)_n) (n77_ac2_E 5 a q) ∧
        HasSum (fun n : ℕ ↦ q⁻¹ ^ (a * n) / (q⁻¹ ^ 5; q⁻¹ ^ 5)_n) (n77_ac2_E 5 a q⁻¹)) := by
  obtain ⟨-, -, z0, z1⟩ := n77_ac2_theorem332_three hq0 hq
  obtain ⟨t14, t23, tall⟩ := n77_ac2_theorem332_two hq0 hq
  refine ⟨?_, ?_, fun a ha ha4 ↦ ⟨n77_ac2_hasSum_h hq0 hq ha ha4, (tall a ha).2, ?_, ?_⟩⟩
  · rw [n77_ac2_chi0S, z0, ← n77_ac2_ht, ← n77_ac2_ht, t14]; ring
  · rw [n77_ac2_chi1S, z1, ← n77_ac2_ht, ← n77_ac2_ht, t23]; ring
  · have h := n77_ac2_E_in hq (m := 5) (a := a) (by omega) (by norm_num)
    rw [n77_ac2_E, h.tsum_eq]; exact h
  · have h := n77_ac2_E_out hq0 hq (m := 5) (a := a) (by omega) (by norm_num)
    rw [n77_ac2_E, h.tsum_eq]; exact h

/-- **v286 Theorem 332 (4)** inside the disc, given the Andrews–Garvan identities for `χ₀`, `χ₁`
(`hA0`, `hA1`): for `0 < ‖q‖ < 1`, `χ₀⋆(q) = χ₀(q)` and `χ₁⋆(q) = χ₁(q)`.
Scope: `q ≠ 0`; the two identities (Andrews–Garvan 1989, proved through Hickerson 1988) are
hypotheses; `χ₀`, `χ₁` are the defining series `n77_ac1_chi0`, `n77_ac1_chi1`.
[formalises: v286 Theorem 332 (4, given Andrews-Garvan identities)] -/
theorem n77_ac2_theorem332_four_in {q : ℂ} (hq0 : q ≠ 0) (hq : ‖q‖ < 1) (hA0 : n77_ac2_AG0 q)
    (hA1 : n77_ac2_AG1 q) :
    n77_ac2_chi0S q = n77_ac1_chi0 q ∧ n77_ac2_chi1S q = n77_ac1_chi1 q := by
  obtain ⟨j0, j1, -, -⟩ := n77_ac2_theorem332_three hq0 hq
  obtain ⟨i1, i4, i2, i3⟩ := n77_ac2_theorem332_one hq0 hq
  have h5 := n77_ac2_norm_pow_lt hq (show 0 < 5 by norm_num)
  have hne : ∀ a : ℕ, 0 < a → (q ^ a; q ^ 5)_∞ ≠ 0 := fun a ha ↦
    qPochhammerInf_ne_zero_of_norm_lt (n77_ac2_norm_pow_lt hq ha) h5
  have hE : ∀ a : ℕ, 0 < a → n77_ac2_E 5 a q = ((q ^ a; q ^ 5)_∞)⁻¹ := fun a ha ↦
    (n77_ac2_E_in hq ha (by norm_num)).tsum_eq
  have n1 := hne 1 one_pos
  have n2 := hne 2 (by norm_num)
  have n3 := hne 3 (by norm_num)
  have n4 := hne 4 (by norm_num)
  rw [pow_one] at n1
  constructor
  · rw [n77_ac2_chi0S, hA0, i1, i4, j0, hE 1 one_pos, hE 4 (by norm_num), pow_one]
    field_simp
    ring
  · rw [n77_ac2_chi1S, hA1, i2, i3, j1, hE 2 (by norm_num),
      hE 3 (by norm_num)]
    field_simp
    ring

/-- **v286 Theorem 332**, given the Andrews–Garvan identities for `χ₀`, `χ₁` inside the disc:
parts (1)–(4) together.
Scope: `0 < ‖q‖ < 1`; the two identities are hypotheses (used only in part (4) inside the disc).
[formalises: v286 Theorem 332 (given Andrews-Garvan identities)] -/
theorem n77_ac2_theorem332_given {q : ℂ} (hq0 : q ≠ 0) (hq : ‖q‖ < 1) (hA0 : n77_ac2_AG0 q)
    (hA1 : n77_ac2_AG1 q) :
    (n77_ac2_h 1 q = n77_ac2_Phi q ∧ n77_ac2_h 4 q = n77_ac2_Phi q ∧
      n77_ac2_h 2 q = n77_ac2_Psi q ∧ n77_ac2_h 3 q = n77_ac2_Psi q) ∧
    (n77_ac2_ht 1 q + n77_ac2_ht 4 q = -n77_ac1_FA q ∧
      n77_ac2_ht 2 q + n77_ac2_ht 3 q = -(q * n77_ac1_FB q)) ∧
    (n77_ac2_J0 q = (q ^ 2; q ^ 5)_∞ * (q ^ 3; q ^ 5)_∞ * (q ^ 5; q ^ 5)_∞ /
        ((q; q ^ 5)_∞ * (q ^ 4; q ^ 5)_∞) ∧
      q⁻¹ * n77_ac2_J1 q = (q; q ^ 5)_∞ * (q ^ 4; q ^ 5)_∞ * (q ^ 5; q ^ 5)_∞ /
        ((q ^ 2; q ^ 5)_∞ * (q ^ 3; q ^ 5)_∞) ∧
      n77_ac2_J0 q⁻¹ = 0 ∧ n77_ac2_J1 q⁻¹ = 0) ∧
    (n77_ac2_chi0S q = n77_ac1_chi0 q ∧ n77_ac2_chi1S q = n77_ac1_chi1 q ∧
      n77_ac2_chi0S q⁻¹ = 2 - 3 / 2 * n77_ac1_FA q ∧
      n77_ac2_chi1S q⁻¹ = -(3 / 2) * (q * n77_ac1_FB q)) :=
  ⟨n77_ac2_theorem332_one hq0 hq, ⟨(n77_ac2_theorem332_two hq0 hq).1,
    (n77_ac2_theorem332_two hq0 hq).2.1⟩, n77_ac2_theorem332_three hq0 hq,
    (n77_ac2_theorem332_four_in hq0 hq hA0 hA1).1, (n77_ac2_theorem332_four_in hq0 hq hA0 hA1).2,
    (n77_ac2_theorem332_four_out hq0 hq).1, (n77_ac2_theorem332_four_out hq0 hq).2.1⟩

end MockTheta.N77
