module

public import MockTheta.N27Defs
public import MockTheta.N20T80
public import MockTheta.N21Z
import Mathlib.Tactic

/-!
# The series of Proposition T of v39: `H(·; q)` as `h`, and `A₁, A₀, B₁, B₀` at `±i`

Helpers for Proposition T (v39 §4), Proposition T′ (v59 §2) and Theorem 20 (v30):

* `n27_d_H_eq_hh`: `H(y; q) = h(y·q^{−1/4})` in the base `e^{πix}` (`q = e(x)`,
  `h(z) = Σ zᵐp^{m(m+1)/2}/(p²; p²)_m`, `MockTheta.N20.n20_hh`);
* `n27_d_eps`: `ε_m = Re((1 − i)iᵐ)`, `ε′_m = Re((1 + i)iᵐ)` in the form
  `ε_m = ½[(1 + i)(−i)ᵐ + (1 − i)iᵐ]`, `ε′_m = ½[(1 − i)(−i)ᵐ + (1 + i)iᵐ]`;
* `n27_d_A1`, `n27_d_B1`, `n27_d_A0`, `n27_d_B0`: `A₁, B₁, A₀, B₀` as combinations of
  `h(±i)`, `h(±i/t)` (Steps 3 and 4 of the proof of Proposition T);
* `n27_d_lemmaW_H`: Lemma W of v30 for `H(·; q)`, `H(y)H(−yq^{1/2}) + H(−y)H(yq^{1/2}) = 2`, and
  its even/odd form `H_e(y)H_e(yq^{1/2}) − H_o(y)H_o(yq^{1/2}) = 1`.
-/

@[expose] public section

open Complex
open scoped QTheory Real

noncomputable section

namespace MockTheta.N27

open MockTheta.Z9 MockTheta.N21 MockTheta.N20 QSeries.Modular QSeries.Analytic

/-- `H(y; q) = h(y·e^{−πix/2})` in the base `e^{πix}`, `q = e(x)`, `q^{m²/4} = e(m²x/4)`. -/
lemma n27_d_H_eq_hh (x y : ℂ) :
    n21_H x y = n20_hh (cexp (π * I * x)) (y * cexp (-(π * I * x / 2))) := by
  unfold n21_H n20_hh
  refine tsum_congr fun m ↦ ?_
  have e1 : cexp (π * I * x) ^ 2 = qOf x := by
    rw [← Complex.exp_nat_mul, qOf]; congr 1; push_cast; ring
  have e2 : (y * cexp (-(π * I * x / 2))) ^ m * cexp (π * I * x) ^ (m + 1).choose 2 =
      y ^ m * qOf (m ^ 2 * x / 4) := by
    rw [mul_pow, ← Complex.exp_nat_mul, ← Complex.exp_nat_mul, mul_assoc, ← Complex.exp_add,
      qOf, Nat.cast_choose_two]
    congr 2; push_cast; ring
  rw [e1, ← e2]

/-- `ε_m = ½[(1 + i)(−i)ᵐ + (1 − i)iᵐ]` and `ε′_m = ½[(1 − i)(−i)ᵐ + (1 + i)iᵐ]` (v39 §4). -/
lemma n27_d_eps (m : ℕ) :
    n20_eps m = ((1 + I) * (-I) ^ m + (1 - I) * I ^ m) / 2 ∧
      n20_epsp m = ((1 - I) * (-I) ^ m + (1 + I) * I ^ m) / 2 := by
  obtain ⟨k, r, hr, rfl⟩ : ∃ k r, r < 4 ∧ m = 4 * k + r :=
    ⟨m / 4, m % 4, Nat.mod_lt _ (by norm_num), (Nat.div_add_mod m 4).symm⟩
  have h1 : (-I) ^ (4 * k + r) = (-I) ^ r := by
    rw [pow_add, pow_mul, show (-I) ^ 4 = (1 : ℂ) by
      rw [show (4 : ℕ) = 2 * 2 from rfl, pow_mul]; simp]
    simp
  have h2 : I ^ (4 * k + r) = I ^ r := by
    rw [pow_add, pow_mul, I_pow_four]; simp
  have h3 : (4 * k + r) % 4 = r := by omega
  rw [h1, h2]
  unfold n20_eps n20_epsp
  rw [h3]
  interval_cases r
  all_goals exact ⟨by ring_nf; norm_num [I_sq], by ring_nf; norm_num [I_sq]⟩

/-- `A₁(t) = ½[(1 + i)h(−i) + (1 − i)h(i)]`, `h = h(·)` in the base `t`. -/
lemma n27_d_A1 {t : ℂ} (ht : ‖t‖ < 1) :
    n20_A1 t = ((1 + I) * n20_hh t (-I) + (1 - I) * n20_hh t I) / 2 := by
  rw [n20_A1]
  refine HasSum.tsum_eq ?_
  convert (((n20_summable_hh ht (-I)).hasSum.mul_left (1 + I)).add
    ((n20_summable_hh ht I).hasSum.mul_left (1 - I))).div_const 2 using 1
  all_goals first
  | rfl
  | ext m
    rw [(n27_d_eps m).1]
    ring

/-- `B₁(t) = ½[(1 − i)h(−i) + (1 + i)h(i)]`. -/
lemma n27_d_B1 {t : ℂ} (ht : ‖t‖ < 1) :
    n20_B1 t = ((1 - I) * n20_hh t (-I) + (1 + I) * n20_hh t I) / 2 := by
  rw [n20_B1]
  refine HasSum.tsum_eq ?_
  convert (((n20_summable_hh ht (-I)).hasSum.mul_left (1 - I)).add
    ((n20_summable_hh ht I).hasSum.mul_left (1 + I))).div_const 2 using 1
  all_goals first
  | rfl
  | ext m
    rw [(n27_d_eps m).2]
    ring

lemma n27_d_shift_term (t : ℂ) (ht0 : t ≠ 0) (c : ℂ) (m : ℕ) :
    (c / t) ^ m * t ^ (m + 1).choose 2 = c ^ m * t ^ m.choose 2 := by
  rw [choose_two_succ', pow_add, div_pow]
  field_simp

/-- `A₀(t) = ½[(1 − i)h(−i/t) + (1 + i)h(i/t)]`. -/
lemma n27_d_A0 {t : ℂ} (ht0 : t ≠ 0) (ht : ‖t‖ < 1) :
    n20_A0 t = ((1 - I) * n20_hh t (-I / t) + (1 + I) * n20_hh t (I / t)) / 2 := by
  rw [n20_A0]
  refine HasSum.tsum_eq ?_
  convert (((n20_summable_hh ht (-I / t)).hasSum.mul_left (1 - I)).add
    ((n20_summable_hh ht (I / t)).hasSum.mul_left (1 + I))).div_const 2 using 1
  all_goals first
  | rfl
  | ext m
    rw [(n27_d_eps m).2]
    linear_combination (-(1 - I) / (2 * (t ^ 2; t ^ 2)_m)) * n27_d_shift_term t ht0 (-I) m +
      (-(1 + I) / (2 * (t ^ 2; t ^ 2)_m)) * n27_d_shift_term t ht0 I m

/-- `B₀(t) = ½[(1 + i)h(−i/t) + (1 − i)h(i/t)]`. -/
lemma n27_d_B0 {t : ℂ} (ht0 : t ≠ 0) (ht : ‖t‖ < 1) :
    n20_B0 t = ((1 + I) * n20_hh t (-I / t) + (1 - I) * n20_hh t (I / t)) / 2 := by
  rw [n20_B0]
  refine HasSum.tsum_eq ?_
  convert (((n20_summable_hh ht (-I / t)).hasSum.mul_left (1 + I)).add
    ((n20_summable_hh ht (I / t)).hasSum.mul_left (1 - I))).div_const 2 using 1
  all_goals first
  | rfl
  | ext m
    rw [(n27_d_eps m).1]
    linear_combination (-(1 + I) / (2 * (t ^ 2; t ^ 2)_m)) * n27_d_shift_term t ht0 (-I) m +
      (-(1 - I) / (2 * (t ^ 2; t ^ 2)_m)) * n27_d_shift_term t ht0 I m

/-- **Lemma W** of v30 for `H(·; q)`, `q = e(x)`, `Im x > 0`, `q^{1/2} = e^{πix}`:
`H(y)H(−yq^{1/2}) + H(−y)H(yq^{1/2}) = 2` and `H_e(y)H_e(yq^{1/2}) − H_o(y)H_o(yq^{1/2}) = 1`. -/
lemma n27_d_lemmaW_H {x : ℂ} (hx : 0 < x.im) (y : ℂ) :
    n21_H x y * n21_H x (-(y * cexp (π * I * x))) +
        n21_H x (-y) * n21_H x (y * cexp (π * I * x)) = 2 ∧
      n21_He x y * n21_He x (y * cexp (π * I * x)) -
        n21_Ho x y * n21_Ho x (y * cexp (π * I * x)) = 1 := by
  have hp : ‖cexp (π * I * x)‖ < 1 := by
    rw [show π * I * x = 2 * π * I * (x / 2) by ring]
    exact norm_qOf_lt_one (by simpa using hx)
  have h := n20_hh_wronskian hp (y * cexp (-(π * I * x / 2)))
  have e : ∀ w : ℂ, n21_H x w = n20_hh (cexp (π * I * x)) (w * cexp (-(π * I * x / 2))) :=
    fun w ↦ n27_d_H_eq_hh x w
  have h1 : -(y * cexp (π * I * x)) * cexp (-(π * I * x / 2)) =
      -(y * cexp (-(π * I * x / 2))) * cexp (π * I * x) := by ring
  have h2 : y * cexp (π * I * x) * cexp (-(π * I * x / 2)) =
      y * cexp (-(π * I * x / 2)) * cexp (π * I * x) := by ring
  have h3 : -y * cexp (-(π * I * x / 2)) = -(y * cexp (-(π * I * x / 2))) := by ring
  have hW : n21_H x y * n21_H x (-(y * cexp (π * I * x))) +
      n21_H x (-y) * n21_H x (y * cexp (π * I * x)) = 2 := by
    rw [e, e, e, e, h1, h2, h3]; exact h
  refine ⟨hW, ?_⟩
  unfold n21_He n21_Ho
  have hW' : n21_H x (-y) * n21_H x (-(-y * cexp (π * I * x))) +
      n21_H x (- -y) * n21_H x (-y * cexp (π * I * x)) = 2 := by
    rw [e, e, e, e]
    have h := n20_hh_wronskian hp (-y * cexp (-(π * I * x / 2)))
    convert h using 3 <;> ring_nf
  rw [neg_neg, show -(-y * cexp (π * I * x)) = y * cexp (π * I * x) by ring] at hW'
  rw [show -(y * cexp (π * I * x)) = -y * cexp (π * I * x) by ring] at hW ⊢
  linear_combination (1 / 4) * hW + (1 / 4) * hW'

end MockTheta.N27
