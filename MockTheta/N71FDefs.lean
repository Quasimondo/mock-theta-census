module

public import MockTheta.N60DThm201
public import MockTheta.N44C83
public import MockTheta.N71Defs
import Mathlib.Tactic

/-!
# Notation for Theorem 231 of v218 (files `N71F*`)

* `n71_f_t n = (V/(16n))^{1/2} = √V/(4√n)`, the radius `e^{−t}` of the circle of Theorem 231:
  `nt = V/(16t)` and `e^{V/(8t)} = e^{(√V/2)√n}` (`n71_f_w_eq`);
* `n71_f_J n = ⌊√n/2⌋`, the cut of Theorem 231; `J ≤ κ_J/t < J + 1` with `κ_J = √V/8`;
* `n71_f_C n = (−1)ⁿ√π·Re[(1 + i)(2/√3)^{1/2}Σ_{j<J(n)} β_j𝔅^{½}_j(A₁, n)]`, the cut series.
-/

@[expose] public section

open Complex Real Set

noncomputable section

namespace MockTheta.N71

open MockTheta.V210 MockTheta.N60

/-- `t_n = (V/(16n))^{1/2}`. -/
def n71_f_t (n : ℕ) : ℝ := √(Vcl / (16 * n))

/-- The cut `J(n) = ⌊√n/2⌋`. -/
def n71_f_J (n : ℕ) : ℕ := ⌊√(n : ℝ) / 2⌋₊

/-- The cut series `(−1)ⁿ√π·Re[(1 + i)(2/√3)^{1/2}Σ_{j<J(n)} β_j𝔅^{½}_j(A₁, n)]`. -/
def n71_f_C (n : ℕ) : ℝ :=
  (-1) ^ n * √π * ((1 + I) * (n60d_s : ℂ) *
    ∑ j ∈ Finset.range (n71_f_J n), V190.bP j * n60d_B AV n j).re

lemma n71_f_Vpos : 0 < Vcl := lt_of_lt_of_le one_pos Vcl_ge

lemma n71_f_t_pos {n : ℕ} (hn : 1 ≤ n) : 0 < n71_f_t n := by
  have : (0 : ℝ) < n := by exact_mod_cast hn
  have := n71_f_Vpos
  exact Real.sqrt_pos.2 (by positivity)

lemma n71_f_t_sq {n : ℕ} (hn : 1 ≤ n) : (n : ℝ) * n71_f_t n ^ 2 = Vcl / 16 := by
  have : (0 : ℝ) < n := by exact_mod_cast hn
  have := n71_f_Vpos
  rw [n71_f_t, Real.sq_sqrt (by positivity)]; field_simp

lemma n71_f_nt {n : ℕ} (hn : 1 ≤ n) : (n : ℝ) * n71_f_t n = Vcl / (16 * n71_f_t n) := by
  have ht := n71_f_t_pos hn
  have h := n71_f_t_sq hn
  field_simp; linarith

/-- `√n = √V/(4t)`. -/
lemma n71_f_sqrt_n {n : ℕ} (hn : 1 ≤ n) : √(n : ℝ) = √Vcl / (4 * n71_f_t n) := by
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  have ht := n71_f_t_pos hn
  have hV := n71_f_Vpos
  rw [n71_f_t, Real.sqrt_div' _ (by positivity), Real.sqrt_mul (by norm_num),
    show √(16 : ℝ) = 4 by rw [show (16 : ℝ) = 4 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]]
  have hs : 0 < √(n : ℝ) := Real.sqrt_pos.2 hn0
  have hsV : 0 < √Vcl := Real.sqrt_pos.2 hV
  field_simp

/-- `w = √(Vn)/2 = V/(8t)`. -/
lemma n71_f_w_eq {n : ℕ} (hn : 1 ≤ n) : N44.n44_wn n = Vcl / (8 * n71_f_t n) := by
  have ht := n71_f_t_pos hn
  have hV := n71_f_Vpos
  rw [N44.n44_wn, Real.sqrt_mul hV.le, n71_f_sqrt_n hn]
  have hsV : √Vcl * √Vcl = Vcl := Real.mul_self_sqrt hV.le
  field_simp
  linarith

/-- `J ≤ κ_J/t`, `κ_J = √V/8`. -/
lemma n71_f_J_le {n : ℕ} (hn : 1 ≤ n) : (n71_f_J n : ℝ) ≤ √Vcl / 8 / n71_f_t n := by
  have ht := n71_f_t_pos hn
  have h : √(n : ℝ) / 2 = √Vcl / 8 / n71_f_t n := by
    rw [n71_f_sqrt_n hn]; field_simp; ring
  rw [← h, n71_f_J]
  exact Nat.floor_le (by positivity)

/-- `κ_J/t − 1 < J`. -/
lemma n71_f_J_gt {n : ℕ} (hn : 1 ≤ n) : √Vcl / 8 / n71_f_t n - 1 < n71_f_J n := by
  have ht := n71_f_t_pos hn
  have h : √(n : ℝ) / 2 = √Vcl / 8 / n71_f_t n := by
    rw [n71_f_sqrt_n hn]; field_simp; ring
  rw [← h, n71_f_J]
  have := Nat.lt_floor_add_one (√(n : ℝ) / 2)
  linarith

/-- `J² ≤ n/4`. -/
lemma n71_f_J_sq {n : ℕ} : ((n71_f_J n : ℝ)) ^ 2 ≤ n / 4 := by
  have h0 : (0 : ℝ) ≤ √(n : ℝ) / 2 := by positivity
  have h := Nat.floor_le h0
  have h2 : (√(n : ℝ) / 2) ^ 2 = n / 4 := by
    rw [div_pow, Real.sq_sqrt (Nat.cast_nonneg _)]; norm_num
  rw [← h2]
  exact pow_le_pow_left₀ (Nat.cast_nonneg _) h 2

/-- `t ≤ ε` for `n ≥ V/(16ε²)`. -/
lemma n71_f_t_le {n : ℕ} {ε : ℝ} (hε : 0 < ε) (hn : Vcl / (16 * ε ^ 2) ≤ n) :
    n71_f_t n ≤ ε := by
  have hV := n71_f_Vpos
  have hn0 : (0 : ℝ) < n := lt_of_lt_of_le (by positivity) hn
  rw [n71_f_t, Real.sqrt_le_left hε.le, div_le_iff₀ (by positivity)]
  rw [div_le_iff₀ (by positivity)] at hn
  linarith

lemma n71_f_AV_eq : AV = V211.A1 := by
  rw [AV, V211.A1]; push_cast; ring

end MockTheta.N71
