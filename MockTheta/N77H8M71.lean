module

public import MockTheta.N77H8Vo
public import MockTheta.N77LM71
public import MockTheta.N75HT193
public import MockTheta.N75ACor51
import Mathlib.Tactic

/-!
# v186 Observation M71 with the term of rate 0, and the odd half of v187 Observation M72 (5)

At `ζ = e(−1/N)`, `N = 2M + 1 ≥ 257`, with `Ψ° = −(1/3)wN^{1/2}e^{iπN/3} + 2/3 + O(N^{−1/2})`
(`N75.n75_obsM71`, `w = e^{iπ/4}`) and `V_{∓1}° = ∓N/2 + O(N^{1/2})` (`n77_h8_Vo_size`):

* `4Ψ°V_{∓1}° = ±(2/3)wN^{3/2}e^{iπN/3} + O(N)` (`n77_h8_prod_size`), the constants `±(2/3)w` of
  Observation M69 of v185 at odd `N`;
* `|4Ψ°V_{∓1}° ± 2NΨ°| ≤ (130/N^{1/2})·|2NΨ°|` (`n77_h8_prod_rel`): v187 Observation M72,
  `4Ψ°V_e° = −(−1)^{(e+1)/2}·2N·Ψ°·(1 + O(N^{−1/2}))` at odd `N`;
* with Theorem 193 of v187 (`N75.n75_h_thm193`): `φ = Σ_{−N≤m<0} a_m V_e^{(m)} + 4Ψ°V_e°`.
-/

@[expose] public section

open Filter Topology Finset Complex

noncomputable section

namespace MockTheta.N77

open MockTheta.RK MockTheta.N75

/-- `‖av − AV‖ ≤ ‖A‖β + α‖V‖ + αβ` for `‖a − A‖ ≤ α`, `‖v − V‖ ≤ β`. -/
lemma n77_h8_prod_err {a A v V : ℂ} {α β : ℝ} (ha : ‖a - A‖ ≤ α) (hv : ‖v - V‖ ≤ β) :
    ‖a * v - A * V‖ ≤ ‖A‖ * β + α * ‖V‖ + α * β := by
  have e : a * v - A * V = A * (v - V) + (a - A) * V + (a - A) * (v - V) := by ring
  have h0 : 0 ≤ α := (norm_nonneg _).trans ha
  rw [e]
  refine (norm_add_le _ _).trans (add_le_add ((norm_add_le _ _).trans (add_le_add ?_ ?_)) ?_)
  · rw [norm_mul]; exact mul_le_mul_of_nonneg_left hv (norm_nonneg _)
  · rw [norm_mul]; exact mul_le_mul_of_nonneg_right ha (norm_nonneg _)
  · rw [norm_mul]; exact mul_le_mul ha hv (norm_nonneg _) h0

lemma n77_h8_norm_phase (x : ℝ) : ‖cexp (Real.pi * I * x)‖ = 1 := by
  rw [show (Real.pi : ℂ) * I * x = ((Real.pi * x : ℝ) : ℂ) * I by push_cast; ring,
    Complex.norm_exp_ofReal_mul_I]

lemma n77_h8_norm_w : ‖cexp (Real.pi * I / 4)‖ = 1 := by
  rw [show (Real.pi : ℂ) * I / 4 = ((Real.pi / 4 : ℝ) : ℂ) * I by push_cast; ring,
    Complex.norm_exp_ofReal_mul_I]

lemma n77_h8_zeta_eq (M : ℕ) :
    n77_ll_zeta (2 * M + 1) = cexp (-(2 * Real.pi * I / ((2 * M + 1 : ℕ) : ℂ))) := rfl

/-- The leading form `L_Ψ = −(1/3)wN^{1/2}e^{iπN/3}` of `Ψ°` has the modulus `N^{1/2}/3`. -/
lemma n77_h8_norm_LPsi (N : ℕ) :
    ‖-(1 / 3) * cexp (Real.pi * I / 4) * ((√(N : ℝ) : ℝ) : ℂ) *
      cexp (Real.pi * I * N / 3)‖ = √(N : ℝ) / 3 := by
  have h := n77_h8_norm_phase ((N : ℝ) / 3)
  push_cast at h
  rw [norm_mul, norm_mul, norm_mul, n77_h8_norm_w, show (Real.pi : ℂ) * I * N / 3 =
    Real.pi * I * (N / 3) by ring, h, Complex.norm_real, Real.norm_eq_abs,
    abs_of_nonneg (Real.sqrt_nonneg _)]
  norm_num
  ring

/-- `Ψ° = L_Ψ + O(1)`: `‖Ψ° − L_Ψ‖ ≤ 2/3 + C` for odd `N`. -/
lemma n77_h8_Psi_near : ∃ C : ℝ, 0 ≤ C ∧ ∀ N : ℕ, Odd N →
    ‖n75_Psi (cexp (-(2 * Real.pi * I / N))) - -(1 / 3) * cexp (Real.pi * I / 4) *
      ((√(N : ℝ) : ℝ) : ℂ) * cexp (Real.pi * I * N / 3)‖ ≤ 2 / 3 + C := by
  obtain ⟨C, hC⟩ := n75_obsM71
  refine ⟨|C|, abs_nonneg _, fun N hN ↦ ?_⟩
  have h := hC N hN
  have h1 : (1 : ℝ) ≤ √(N : ℝ) := Real.one_le_sqrt.2 (by exact_mod_cast hN.pos)
  have h2 : C / √(N : ℝ) ≤ |C| := by
    rw [div_le_iff₀ (by linarith)]
    nlinarith [le_abs_self C, abs_nonneg C]
  set L := -(1 / 3) * cexp (Real.pi * I / 4) * ((√(N : ℝ) : ℝ) : ℂ) * cexp (Real.pi * I * N / 3)
  have e : n75_Psi (cexp (-(2 * Real.pi * I / N))) - L =
      (n75_Psi (cexp (-(2 * Real.pi * I / N))) - (L + 2 / 3)) + 2 / 3 := by ring
  rw [e]
  refine (norm_add_le _ _).trans ?_
  rw [show ‖(2 / 3 : ℂ)‖ = 2 / 3 by norm_num]
  linarith

/-- **The term `4Ψ°V_e°` at odd `N`**: `4Ψ°V_{−1}° = (2/3)wN^{3/2}e^{iπN/3} + O(N)` and
`4Ψ°V_1° = −(2/3)wN^{3/2}e^{iπN/3} + O(N)` at `e(−1/N)`, `N = 2M + 1 ≥ 257`. -/
theorem n77_h8_prod_size : ∃ C : ℝ, ∀ M : ℕ, 128 ≤ M →
    ‖4 * n75_Psi (n77_ll_zeta (2 * M + 1)) * rk_Vo (n77_ll_zeta (2 * M + 1)) (2 * M + 1) 0 -
        2 / 3 * cexp (Real.pi * I / 4) * (((2 * M + 1 : ℕ) * √((2 * M + 1 : ℕ) : ℝ) : ℝ) : ℂ) *
          cexp (Real.pi * I * (2 * M + 1 : ℕ) / 3)‖ ≤ C * (2 * M + 1 : ℕ) ∧
    ‖4 * n75_Psi (n77_ll_zeta (2 * M + 1)) * rk_Vo (n77_ll_zeta (2 * M + 1)) (2 * M + 1) 1 +
        2 / 3 * cexp (Real.pi * I / 4) * (((2 * M + 1 : ℕ) * √((2 * M + 1 : ℕ) : ℝ) : ℝ) : ℂ) *
          cexp (Real.pi * I * (2 * M + 1 : ℕ) / 3)‖ ≤ C * (2 * M + 1 : ℕ) := by
  obtain ⟨C, hC0, hC⟩ := n77_h8_Psi_near
  refine ⟨4 * (65 / 3 + (2 / 3 + C) / 2 + (2 / 3 + C) * 65), fun M hM ↦ ?_⟩
  set N := 2 * M + 1 with hNdef
  have hNodd : Odd N := ⟨M, rfl⟩
  set Nr : ℝ := (N : ℝ) with hNr
  have hN1 : (1 : ℝ) ≤ Nr := by rw [hNr]; exact_mod_cast (by omega : 1 ≤ N)
  set s := √Nr with hs
  have hs1 : 1 ≤ s := Real.one_le_sqrt.2 hN1
  have hss : s * s = Nr := Real.mul_self_sqrt (by linarith)
  set L := -(1 / 3) * cexp (Real.pi * I / 4) * ((s : ℝ) : ℂ) * cexp (Real.pi * I * N / 3)
    with hL
  have hLn : ‖L‖ = s / 3 := n77_h8_norm_LPsi N
  have hPsi : ‖n75_Psi (n77_ll_zeta N) - L‖ ≤ 2 / 3 + C := by
    rw [hNdef, n77_h8_zeta_eq]; exact hC N hNodd
  have hV0 : ‖rk_Vo (n77_ll_zeta N) N 0 - (-((N : ℕ) : ℂ) / 2)‖ ≤ 65 * s := by
    have := n77_h8_Vo_size M hM
    rw [neg_div, sub_neg_eq_add]
    rw [← hNdef] at this
    have hs0 : 0 ≤ s := Real.sqrt_nonneg _
    linarith
  have hV1 : ‖rk_Vo (n77_ll_zeta N) N 1 - (((N : ℕ) : ℂ) / 2)‖ ≤ 65 * s := n77_h8_Vo1_size M hM
  have hVn : ‖(((N : ℕ) : ℂ) / 2)‖ = Nr / 2 := by
    rw [norm_div, Complex.norm_natCast, hNr]; norm_num
  have hVn' : ‖(-((N : ℕ) : ℂ) / 2)‖ = Nr / 2 := by rw [neg_div, norm_neg, hVn]
  have hlead0 : 4 * (L * (-((N : ℕ) : ℂ) / 2)) = 2 / 3 * cexp (Real.pi * I / 4) *
      ((Nr * s : ℝ) : ℂ) * cexp (Real.pi * I * N / 3) := by
    rw [hL, hNr]; push_cast; ring
  have hlead1 : 4 * (L * (((N : ℕ) : ℂ) / 2)) = -(2 / 3 * cexp (Real.pi * I / 4) *
      ((Nr * s : ℝ) : ℂ) * cexp (Real.pi * I * N / 3)) := by
    rw [hL, hNr]; push_cast; ring
  have key : ∀ V : ℂ, ‖V‖ = Nr / 2 → ∀ v : ℂ, ‖v - V‖ ≤ 65 * s →
      ‖4 * n75_Psi (n77_ll_zeta N) * v - 4 * (L * V)‖ ≤
        4 * (65 / 3 + (2 / 3 + C) / 2 + (2 / 3 + C) * 65) * Nr := by
    intro V hV v hv
    have h := n77_h8_prod_err hPsi hv
    rw [hLn, hV] at h
    rw [mul_assoc, ← mul_sub, norm_mul, show ‖(4 : ℂ)‖ = 4 by norm_num]
    have hsN : s ≤ Nr := by nlinarith
    have : s / 3 * (65 * s) + (2 / 3 + C) * (Nr / 2) + (2 / 3 + C) * (65 * s) ≤
        (65 / 3 + (2 / 3 + C) / 2 + (2 / 3 + C) * 65) * Nr := by
      have h65 : (2 / 3 + C) * (65 * s) ≤ (2 / 3 + C) * 65 * Nr := by
        rw [mul_assoc]; gcongr
      nlinarith
    nlinarith
  constructor
  · have := key _ hVn' _ hV0
    rwa [hlead0] at this
  · have := key _ hVn _ hV1
    rwa [hlead1, sub_neg_eq_add] at this

/-- **v187 Observation M72 at odd `N`**: `|4Ψ°V_{−1}° + 2NΨ°| ≤ (128/N^{1/2})·|2NΨ°|` and
`|4Ψ°V_1° − 2NΨ°| ≤ (130/N^{1/2})·|2NΨ°|`, i.e. `4Ψ°V_e° = −(−1)^{(e+1)/2}·2NΨ°·(1 + O(N^{−1/2}))`,
at `e(−1/N)`, `N = 2M + 1 ≥ 257`. -/
theorem n77_h8_prod_rel (M : ℕ) (hM : 128 ≤ M) :
    ‖4 * n75_Psi (n77_ll_zeta (2 * M + 1)) * rk_Vo (n77_ll_zeta (2 * M + 1)) (2 * M + 1) 0 +
        2 * ((2 * M + 1 : ℕ) : ℂ) * n75_Psi (n77_ll_zeta (2 * M + 1))‖ ≤
      128 / √((2 * M + 1 : ℕ) : ℝ) *
        ‖2 * ((2 * M + 1 : ℕ) : ℂ) * n75_Psi (n77_ll_zeta (2 * M + 1))‖ ∧
    ‖4 * n75_Psi (n77_ll_zeta (2 * M + 1)) * rk_Vo (n77_ll_zeta (2 * M + 1)) (2 * M + 1) 1 -
        2 * ((2 * M + 1 : ℕ) : ℂ) * n75_Psi (n77_ll_zeta (2 * M + 1))‖ ≤
      130 / √((2 * M + 1 : ℕ) : ℝ) *
        ‖2 * ((2 * M + 1 : ℕ) : ℂ) * n75_Psi (n77_ll_zeta (2 * M + 1))‖ := by
  set N := 2 * M + 1 with hNdef
  set P := n75_Psi (n77_ll_zeta N)
  have hN0 : (0 : ℝ) < N := by rw [hNdef]; positivity
  have hs0 : 0 < √(N : ℝ) := Real.sqrt_pos.2 hN0
  have hss : √(N : ℝ) * √(N : ℝ) = N := Real.mul_self_sqrt hN0.le
  have hnorm : ‖2 * (N : ℂ) * P‖ = 2 * N * ‖P‖ := by
    rw [norm_mul, norm_mul, Complex.norm_natCast]; norm_num
  have h0 := n77_h8_Vo_size M hM
  have h1 := n77_h8_Vo1_size M hM
  rw [← hNdef] at h0 h1
  have hP := norm_nonneg P
  constructor
  · rw [show 4 * P * rk_Vo (n77_ll_zeta N) N 0 + 2 * (N : ℂ) * P =
      4 * P * (rk_Vo (n77_ll_zeta N) N 0 + (N : ℂ) / 2) by ring, norm_mul, norm_mul, hnorm,
      show ‖(4 : ℂ)‖ = 4 by norm_num]
    have e : 128 / √(N : ℝ) * (2 * N * ‖P‖) = 4 * ‖P‖ * (64 * √(N : ℝ)) := by
      rw [div_mul_eq_mul_div, div_eq_iff hs0.ne']
      linear_combination (-256 * ‖P‖) * hss
    rw [e]
    exact mul_le_mul_of_nonneg_left h0 (by positivity)
  · rw [show 4 * P * rk_Vo (n77_ll_zeta N) N 1 - 2 * (N : ℂ) * P =
      4 * P * (rk_Vo (n77_ll_zeta N) N 1 - (N : ℂ) / 2) by ring, norm_mul, norm_mul, hnorm,
      show ‖(4 : ℂ)‖ = 4 by norm_num]
    have e : 130 / √(N : ℝ) * (2 * N * ‖P‖) = 4 * ‖P‖ * (65 * √(N : ℝ)) := by
      rw [div_mul_eq_mul_div, div_eq_iff hs0.ne']
      linear_combination (-260 * ‖P‖) * hss
    rw [e]
    exact mul_le_mul_of_nonneg_left h1 (by positivity)

/-- **v186 Observation M71**, with the term of rate 0 in the exact form that v187 gives it. At
`ζ = e(−1/N)`, `N` odd: (1) `Ψ°(ζ) = −(1/3)wN^{1/2}e^{iπN/3} + 2/3 + O(N^{−1/2})`, `w = e^{iπ/4}`;
(2) `V_{−1}°(ζ) = −N/2 + O(N^{1/2})` and `V_1°(ζ) = N/2 + O(N^{1/2})` (explicitly `64N^{1/2}`,
`65N^{1/2}` for `N ≥ 257`); (3) `4Ψ°V_{∓1}° = ±(2/3)wN^{3/2}e^{iπN/3} + O(N)`: the constant
`4·(−1/3)·(∓1/2) = ±2/3`, the power `3/2`, the phase `e^{iπN/3}` of `Ψ°` and the opposite signs of
d437 (`e = −1`) and d457 (`e = 1`) of Observation M69 of v185; (4) for every odd `e = 2k − 1`
(d437, d457, d477, d497) the radial limit is `φ = Σ_{−N≤m<0} a_m V_e^{(m)} + 4Ψ°V_e°`.

Scope: `Ψ° = n75_Psi ζ`, `V_e° = rk_Vo ζ N k`, `f_e = n75_fe k`, `a_m = n75_aZ`, `V_e^{(m)} =
n75_VZ` as in `N75.n75_h_thm193`. Corrected: the text compares the term of rate 0 (the remainder
after a fitted leading series) with `4Ψ°V_e°` "in the mean" over `N = 41, …, 113`, with quotient
means `1.006 + 0.026i`, `0.995 + 0.049i` and a heuristic factor 4; that statement depends on the
fit and is not formalised. Formalised instead is its exact form of v187 (Theorem 193 and §7): `φ`
is the sum over the negative period plus exactly `4Ψ°V_e°`, with the size (3). Also stronger than
the text: `O(N^{1/2})` for `V_{±1}°` (the text: `≈ ∓N/2`, "within `0.03N`"). Not formalised: the
numerical tables (finitely many values) and the remainder `Σ_{−N≤m<0} a_m V_e^{(m)} − G_e(N)`
(Observation M73 of v187).
[formalises: v186 Observation M71 (with the term of rate 0 in the exact form of v187)] -/
theorem n77_h8_obsM71 :
    (∃ C : ℝ, ∀ N : ℕ, Odd N →
      ‖n75_Psi (cexp (-(2 * Real.pi * I / N))) - (-(1 / 3) * cexp (Real.pi * I / 4) *
        ((√(N : ℝ) : ℝ) : ℂ) * cexp (Real.pi * I * N / 3) + 2 / 3)‖ ≤ C / √(N : ℝ)) ∧
    (∀ M : ℕ, 128 ≤ M →
      ‖rk_Vo (n77_ll_zeta (2 * M + 1)) (2 * M + 1) 0 + ((2 * M + 1 : ℕ) : ℂ) / 2‖ ≤
        64 * Real.sqrt (2 * M + 1 : ℕ) ∧
      ‖rk_Vo (n77_ll_zeta (2 * M + 1)) (2 * M + 1) 1 - ((2 * M + 1 : ℕ) : ℂ) / 2‖ ≤
        65 * Real.sqrt (2 * M + 1 : ℕ)) ∧
    (∃ C : ℝ, ∀ M : ℕ, 128 ≤ M →
      ‖4 * n75_Psi (n77_ll_zeta (2 * M + 1)) * rk_Vo (n77_ll_zeta (2 * M + 1)) (2 * M + 1) 0 -
        2 / 3 * cexp (Real.pi * I / 4) * (((2 * M + 1 : ℕ) * √((2 * M + 1 : ℕ) : ℝ) : ℝ) : ℂ) *
          cexp (Real.pi * I * (2 * M + 1 : ℕ) / 3)‖ ≤ C * (2 * M + 1 : ℕ) ∧
      ‖4 * n75_Psi (n77_ll_zeta (2 * M + 1)) * rk_Vo (n77_ll_zeta (2 * M + 1)) (2 * M + 1) 1 +
        2 / 3 * cexp (Real.pi * I / 4) * (((2 * M + 1 : ℕ) * √((2 * M + 1 : ℕ) : ℝ) : ℝ) : ℂ) *
          cexp (Real.pi * I * (2 * M + 1 : ℕ) / 3)‖ ≤ C * (2 * M + 1 : ℕ)) ∧
    ∀ (M : ℕ) (k : ℤ), Tendsto (fun t : ℝ ↦ n75_fe k (n77_ll_zeta (2 * M + 1) * cexp (-t)))
      (𝓝[>] 0) (𝓝 (∑ i ∈ range (2 * M + 1), n75_aZ (n77_ll_zeta (2 * M + 1)) (-1 - i) *
          n75_VZ (n77_ll_zeta (2 * M + 1)) k (-1 - i) +
        4 * n75_Psi (n77_ll_zeta (2 * M + 1)) *
          rk_Vo (n77_ll_zeta (2 * M + 1)) (2 * M + 1) k)) := by
  refine ⟨n75_obsM71, fun M hM ↦ ⟨n77_h8_Vo_size M hM, n77_h8_Vo1_size M hM⟩, n77_h8_prod_size,
    fun M k ↦ ?_⟩
  have hodd : Odd (2 * M + 1) := ⟨M, rfl⟩
  have hprim : IsPrimitiveRoot (n77_ll_zeta (2 * M + 1)) (2 * M + 1) := by
    rw [n77_ll_zeta, Complex.exp_neg]
    exact (Complex.isPrimitiveRoot_exp (2 * M + 1) (by omega)).inv
  obtain ⟨h1, h2, -⟩ := n75_h_thm193 hodd hprim k
  rwa [h2] at h1

/-- **v187 Observation M72**, all but the size of `Δ_e`: (1) the radial limit of `Ψ` at a
primitive root of even order `N = 2M` is `Ψ(ζ) = 2Σ_{i<M}(−1)^i(−ζ; ζ)_i`; (2) at `ζ = e(−1/N)`,
`N = 2M`, `Ψ(ζ) = −wN^{1/2}e^{iπN/3} + 2/3 + O(N^{−1/2})`; (3) at odd `N = 2M + 1 ≥ 257` and
`ζ = e(−1/N)`: `4Ψ°V_e° = −(−1)^{(e+1)/2}·2N·Ψ°·(1 + O(N^{−1/2}))` for `e = ∓1`, explicitly
`|4Ψ°V_{−1}° + 2NΨ°| ≤ (128/N^{1/2})|2NΨ°|` and `|4Ψ°V_1° − 2NΨ°| ≤ (130/N^{1/2})|2NΨ°|`.

Scope: `Ψ = n75_Psi`, `V_e° = rk_Vo ζ N k` (`e = 2k − 1`). (3) is stated for `e = ±1`, the
functions d437 and d457 of the text. Not formalised: `Δ_{−1} = −2wN^{3/2}e^{iπN/3}(1 + o(1))` and
`Δ_e = (−1)^{(e+1)/2}·2NΨ(ζ)(1 + O(N^{−1/2}))` at even `N`, which need the size of the unsigned
sum `Σ_{i<M}(−ζ; ζ)_i` (verified in the text only; v193 §4 names it as missing), and the tables.
[formalises: v187 Observation M72 (the value and size of Ψ, and 4Ψ°V° at odd N)] -/
theorem n77_h8_obsM72 :
    (∀ {M : ℕ} {ζ : ℂ}, IsPrimitiveRoot ζ (2 * M) → 0 < M →
      Tendsto (fun t : ℝ ↦ n75_Psi (ζ * cexp (-t))) (𝓝[>] 0)
        (𝓝 (2 * ∑ i ∈ range M, (-1) ^ i * qPochhammer (-ζ) ζ i))) ∧
    (∃ C : ℝ, ∀ M : ℕ, 0 < M →
      ‖2 * ∑ i ∈ range M, (-1) ^ i * qPochhammer (-cexp (-(2 * Real.pi * I / (2 * M : ℕ))))
          (cexp (-(2 * Real.pi * I / (2 * M : ℕ)))) i -
        (-cexp (Real.pi * I / 4) * ((√((2 * M : ℕ) : ℝ) : ℝ) : ℂ) *
          cexp (Real.pi * I * (2 * M : ℕ) / 3) + 2 / 3)‖ ≤ C / √((2 * M : ℕ) : ℝ)) ∧
    ∀ M : ℕ, 128 ≤ M →
      ‖4 * n75_Psi (n77_ll_zeta (2 * M + 1)) * rk_Vo (n77_ll_zeta (2 * M + 1)) (2 * M + 1) 0 +
          2 * ((2 * M + 1 : ℕ) : ℂ) * n75_Psi (n77_ll_zeta (2 * M + 1))‖ ≤
        128 / √((2 * M + 1 : ℕ) : ℝ) *
          ‖2 * ((2 * M + 1 : ℕ) : ℂ) * n75_Psi (n77_ll_zeta (2 * M + 1))‖ ∧
      ‖4 * n75_Psi (n77_ll_zeta (2 * M + 1)) * rk_Vo (n77_ll_zeta (2 * M + 1)) (2 * M + 1) 1 -
          2 * ((2 * M + 1 : ℕ) : ℂ) * n75_Psi (n77_ll_zeta (2 * M + 1))‖ ≤
        130 / √((2 * M + 1 : ℕ) : ℝ) *
          ‖2 * ((2 * M + 1 : ℕ) : ℂ) * n75_Psi (n77_ll_zeta (2 * M + 1))‖ :=
  ⟨fun hζ hM ↦ n75_obsM72_value hζ hM, n75_obsM72_size, n77_h8_prod_rel⟩

end MockTheta.N77
