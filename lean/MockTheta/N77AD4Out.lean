module

public import MockTheta.N77AD4Neg
public import QSeries.Analytic.PeriodicGaussExpansion
public import QSeries.Modular.EtaRealAsymp
public import QSeries.Analytic.QPochNegBase
import Mathlib.Tactic

/-!
# v288 Corollary 157 (1), (2) outside the disc: obstructions and all-orders expansions

With `b = e^{−t}`, `E(s) = (e^{−s}; e^{−s})_∞`, `Y = e^{−π²/(72t)}` and `0 < t ≤ 1/2`:

* `n77_ad4_E_bnd`: `√(2π/t)/8·Y^m ≤ ‖E(kt)‖ ≤ 5√(2π/t)·Y^m` for `km = 12`
  (`QSeries.Modular.qPochhammerInf_exp_neg`, Dedekind's `η`-transformation);
* the outside product prefactors of Theorem 335 (2) (`n77_ad4_prefactors`):
  `R₁ = (q²; q²)_∞/(q³; q³)_∞` at `q = e^{−t}` is `≤ 40e^{−π²/(36t)}`;
  `R₂ = (−q; q)_∞²/(−q³; q³)_∞` and `R₃ = (q²; q²)_∞/(q³; q³)_∞` at `q = −e^{−t}` are
  `O(e^{−5π²/(72t)})` (through `(b; −b)_∞`, `(−b; −b)_∞` in terms of `E`,
  `QSeries.Analytic.qPochhammerInf_neg_base`, `qPochhammerInf_neg_neg_base`);
* `F(e^{−t})` and `F(−e^{−t}) = Σ(n/3)e^{−n²t}` have the all-orders expansions
  `Σ_j (−1)ʲL(−2j, χ)tʲ/j!` with `χ = χ₆` (`(−1)ⁿ(n/3)`) resp. `χ₃`
  (`QSeries.Analytic.periodic_gauss_expansion`; `L(−k, χ)` is `periodicL`, the Bernoulli
  formula of the text);
* the expansions of `𝒞₂⋆, 𝒞₂, 𝒞₂⁽²⁾` at `e^{+t}` and of `𝒞₁⋆, 𝒞₁, 𝒞₁⁽²⁾, 𝒞₂⋆, 𝒞₂, 𝒞₂⁽²⁾` at
  `−e^{+t}` (`n77_ad4_cor157_out_one`, `n77_ad4_cor157_out_two`): the star series are the false
  theta series exactly (Theorem 336 (2)), and the others differ from them by a prefactor times
  `Ψ₃` or `Ψ₄`, which are `O(1/t)` (`n77_ad4_Psi_bnd`).
-/

@[expose] public section

open Finset Filter Topology Complex Real QSeries.Analytic QSeries.Modular
open scoped QTheory Nat

noncomputable section

namespace MockTheta.N77

/-- `b = e^{−t}` in `ℂ`. -/
def n77_ad4_b (t : ℝ) : ℂ := (rexp (-t) : ℂ)

/-- `E(s) = (e^{−s}; e^{−s})_∞`. -/
def n77_ad4_E (s : ℝ) : ℂ := ((rexp (-s) : ℂ); (rexp (-s) : ℂ))_∞

/-- `Y = e^{−π²/(72t)}`. -/
def n77_ad4_Y (t : ℝ) : ℝ := rexp (-(π ^ 2 / (72 * t)))

lemma n77_ad4_Ypow (t : ℝ) (m : ℕ) : n77_ad4_Y t ^ m = rexp (-((m : ℝ) * π ^ 2 / (72 * t))) := by
  rw [n77_ad4_Y, ← Real.exp_nat_mul]; congr 1; ring

lemma n77_ad4_Y_pos (t : ℝ) : 0 < n77_ad4_Y t := Real.exp_pos _

lemma n77_ad4_b_pow (t : ℝ) (k : ℕ) : n77_ad4_b t ^ k = (rexp (-((k : ℝ) * t)) : ℂ) := by
  rw [n77_ad4_b, ← ofReal_pow, ← Real.exp_nat_mul]; congr 2; ring

lemma n77_ad4_norm_b (t : ℝ) : ‖n77_ad4_b t‖ = rexp (-t) := by
  rw [n77_ad4_b, norm_real, Real.norm_of_nonneg (Real.exp_pos _).le]

lemma n77_ad4_norm_b_lt {t : ℝ} (ht : 0 < t) : ‖n77_ad4_b t‖ < 1 := by
  rw [n77_ad4_norm_b, Real.exp_lt_one_iff]; linarith

lemma n77_ad4_b_ne {t : ℝ} : n77_ad4_b t ≠ 0 := by
  rw [n77_ad4_b]; exact_mod_cast (Real.exp_pos _).ne'

/-! ### Bounds for `E(kt)` -/

lemma n77_ad4_E_bnd {t : ℝ} {k m : ℕ} (ht : 0 < t) (hkm : k * m = 12) (hkt : (k : ℝ) * t ≤ 8) :
    √(2 * π / t) / 8 * n77_ad4_Y t ^ m ≤ ‖(n77_ad4_b t ^ k; n77_ad4_b t ^ k)_∞‖ ∧
      ‖(n77_ad4_b t ^ k; n77_ad4_b t ^ k)_∞‖ ≤ 5 * √(2 * π / t) * n77_ad4_Y t ^ m := by
  have hk1 : 1 ≤ k := by rcases Nat.eq_zero_or_pos k with rfl | h <;> omega
  have hm1 : 1 ≤ m := by rcases Nat.eq_zero_or_pos m with rfl | h <;> omega
  have hk12 : k ≤ 12 := by nlinarith
  have hkR : (1 : ℝ) ≤ k := by exact_mod_cast hk1
  have hk16 : (k : ℝ) ≤ 16 := by exact_mod_cast (by omega : k ≤ 16)
  have hkmR : (k : ℝ) * m = 12 := by exact_mod_cast hkm
  rw [n77_ad4_b_pow]
  set c : ℝ := (k : ℝ) with hc
  have hs : 0 < c * t := by positivity
  rw [qPochhammerInf_exp_neg hs, norm_mul, norm_real, Real.norm_of_nonneg (by positivity)]
  obtain ⟨d1, d2⟩ := etaDual_bounds hs hkt
  have hm : π ^ 2 / (6 * (c * t)) = (m : ℝ) * π ^ 2 / (72 * t) := by
    have hc0 : c ≠ 0 := by positivity
    have hm0 : (m : ℝ) = 12 / c := by field_simp; linarith
    rw [hm0]; field_simp; ring
  have hexp : rexp (c * t / 24 - π ^ 2 / (6 * (c * t))) = rexp (c * t / 24) * n77_ad4_Y t ^ m := by
    rw [n77_ad4_Ypow, ← Real.exp_add, hm]; congr 1
  have e1 : 1 ≤ rexp (c * t / 24) := Real.one_le_exp (by positivity)
  have e2 : rexp (c * t / 24) ≤ 3 :=
    (Real.exp_le_exp.2 (show c * t / 24 ≤ 1 by linarith)).trans
      (by have := Real.exp_one_lt_d9; linarith)
  have sq1 : √(2 * π / (c * t)) ≤ √(2 * π / t) :=
    Real.sqrt_le_sqrt (div_le_div_of_nonneg_left (by positivity) ht (by nlinarith))
  have h16 : √(16 : ℝ) = 4 := by
    rw [show (16 : ℝ) = 4 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  have sq2 : √(2 * π / t) / 4 ≤ √(2 * π / (c * t)) := by
    rw [← h16, ← Real.sqrt_div' _ (by norm_num : (0 : ℝ) ≤ 16)]
    refine Real.sqrt_le_sqrt ?_
    rw [div_div]
    exact div_le_div_of_nonneg_left (by positivity) hs (by nlinarith)
  rw [hexp]
  have hY := pow_pos (n77_ad4_Y_pos t) m
  set A := √(2 * π / t)
  set Z := n77_ad4_Y t ^ m
  constructor
  · calc A / 8 * Z = (A / 4) * (1 * Z) * (1 / 2) := by ring
      _ ≤ _ := by gcongr
  · calc √(2 * π / (c * t)) * (rexp (c * t / 24) * Z) * ‖etaDual (c * t)‖
        ≤ A * (3 * Z) * (3 / 2) := by gcongr
      _ ≤ 5 * A * Z := by nlinarith [Real.sqrt_nonneg (2 * π / t)]

/-! ### The prefactors -/

/-- `R₁(t) = (q²; q²)_∞/(q³; q³)_∞` at `q = e^{−t}`. -/
def n77_ad4_R1 (t : ℝ) : ℂ :=
  (n77_ad4_b t ^ 2; n77_ad4_b t ^ 2)_∞ / (n77_ad4_b t ^ 3; n77_ad4_b t ^ 3)_∞

/-- `R₂(t) = (−q; q)_∞²/(−q³; q³)_∞` at `q = −e^{−t}`. -/
def n77_ad4_R2 (t : ℝ) : ℂ :=
  (-(-n77_ad4_b t); -n77_ad4_b t)_∞ ^ 2 / (-(-n77_ad4_b t) ^ 3; (-n77_ad4_b t) ^ 3)_∞

/-- `R₃(t) = (q²; q²)_∞/(q³; q³)_∞` at `q = −e^{−t}`. -/
def n77_ad4_R3 (t : ℝ) : ℂ :=
  ((-n77_ad4_b t) ^ 2; (-n77_ad4_b t) ^ 2)_∞ / ((-n77_ad4_b t) ^ 3; (-n77_ad4_b t) ^ 3)_∞

lemma n77_ad4_R1_bnd {t : ℝ} (ht : 0 < t) (ht2 : t ≤ 1 / 2) :
    ‖n77_ad4_R1 t‖ ≤ 40 * n77_ad4_Y t ^ 2 := by
  obtain ⟨-, u2⟩ := n77_ad4_E_bnd (k := 2) (m := 6) ht (by norm_num) (by push_cast; linarith)
  obtain ⟨l3, -⟩ := n77_ad4_E_bnd (k := 3) (m := 4) ht (by norm_num) (by push_cast; linarith)
  have hA : 0 < √(2 * π / t) := Real.sqrt_pos.2 (by positivity)
  have hY := n77_ad4_Y_pos t
  have hp : 0 < √(2 * π / t) / 8 * n77_ad4_Y t ^ 4 := by positivity
  rw [n77_ad4_R1, norm_div, div_le_iff₀ (hp.trans_le l3)]
  calc _ ≤ 5 * √(2 * π / t) * n77_ad4_Y t ^ 6 := u2
    _ = 40 * n77_ad4_Y t ^ 2 * (√(2 * π / t) / 8 * n77_ad4_Y t ^ 4) := by ring
    _ ≤ _ := by gcongr

lemma n77_ad4_R2_bnd {t : ℝ} (ht : 0 < t) (ht2 : t ≤ 1 / 2) :
    ‖n77_ad4_R2 t‖ ≤ 1600 ^ 3 * n77_ad4_Y t ^ 5 := by
  unfold n77_ad4_R2
  have hb := n77_ad4_norm_b_lt ht
  obtain ⟨-, u1⟩ := n77_ad4_E_bnd (k := 1) (m := 12) ht (by norm_num) (by push_cast; linarith)
  obtain ⟨l2, -⟩ := n77_ad4_E_bnd (k := 2) (m := 6) ht (by norm_num) (by push_cast; linarith)
  obtain ⟨l3, -⟩ := n77_ad4_E_bnd (k := 3) (m := 4) ht (by norm_num) (by push_cast; linarith)
  obtain ⟨-, u4⟩ := n77_ad4_E_bnd (k := 4) (m := 3) ht (by norm_num) (by push_cast; linarith)
  obtain ⟨-, u6⟩ := n77_ad4_E_bnd (k := 6) (m := 2) ht (by norm_num) (by push_cast; linarith)
  obtain ⟨l12, -⟩ := n77_ad4_E_bnd (k := 12) (m := 1) ht (by norm_num) (by push_cast; linarith)
  rw [pow_one] at u1 l12
  have hA : 0 < √(2 * π / t) := Real.sqrt_pos.2 (by positivity)
  have hY := n77_ad4_Y_pos t
  set b := n77_ad4_b t
  have hb3 : ‖b ^ 3‖ < 1 := by rw [norm_pow]; exact pow_lt_one₀ (norm_nonneg _) hb (by norm_num)
  set A := √(2 * π / t)
  set Y := n77_ad4_Y t
  have iP := qPochhammerInf_neg_base hb
  have iQ := qPochhammerInf_neg_base hb3
  rw [← pow_mul, ← pow_mul] at iQ
  norm_num at iQ
  have hE2 : 0 < ‖(b ^ 2; b ^ 2)_∞‖ := (by positivity : 0 < A / 8 * Y ^ 6).trans_le l2
  have hE6 : 0 ≤ ‖(b ^ 6; b ^ 6)_∞‖ := norm_nonneg _
  have hP : ‖(b; -b)_∞‖ ≤ 1600 * Y ^ 3 := by
    have h := congrArg norm iP
    rw [norm_mul, norm_mul, norm_pow] at h
    have hsq : 0 < ‖(b ^ 2; b ^ 2)_∞‖ ^ 2 := by positivity
    refine le_of_mul_le_mul_right ?_ hsq
    rw [h]
    calc ‖(b; b)_∞‖ * ‖(b ^ 4; b ^ 4)_∞‖ ≤ (5 * A * Y ^ 12) * (5 * A * Y ^ 3) :=
          mul_le_mul u1 u4 (norm_nonneg _) (by positivity)
      _ = 1600 * Y ^ 3 * (A / 8 * Y ^ 6) ^ 2 := by ring
      _ ≤ _ := by gcongr
  have hQ : Y / 1600 ≤ ‖(b ^ 3; -b ^ 3)_∞‖ := by
    have h := congrArg norm iQ
    rw [norm_mul, norm_mul, norm_pow] at h
    have hl : (A / 8 * Y ^ 4) * (A / 8 * Y) ≤ ‖(b ^ 3; b ^ 3)_∞‖ * ‖(b ^ 12; b ^ 12)_∞‖ :=
      mul_le_mul l3 l12 (by positivity) (norm_nonneg _)
    have hu : ‖(b ^ 6; b ^ 6)_∞‖ ^ 2 ≤ (5 * A * Y ^ 2) ^ 2 := pow_le_pow_left₀ hE6 u6 2
    by_contra hc
    push Not at hc
    have : ‖(b ^ 3; -b ^ 3)_∞‖ * ‖(b ^ 6; b ^ 6)_∞‖ ^ 2 < Y / 1600 * (5 * A * Y ^ 2) ^ 2 := by
      calc _ ≤ ‖(b ^ 3; -b ^ 3)_∞‖ * (5 * A * Y ^ 2) ^ 2 :=
            mul_le_mul_of_nonneg_left hu (norm_nonneg _)
        _ < _ := mul_lt_mul_of_pos_right hc (by positivity)
    rw [h] at this
    nlinarith
  have e1 : -(-b) = b := neg_neg b
  have e2 : (-b) ^ 3 = -b ^ 3 := by ring
  simp only [e2, neg_neg]
  rw [norm_div, norm_pow]
  have hQ0 : 0 < ‖(b ^ 3; -b ^ 3)_∞‖ := (by positivity : 0 < Y / 1600).trans_le hQ
  rw [div_le_iff₀ hQ0]
  calc ‖(b; -b)_∞‖ ^ 2 ≤ (1600 * Y ^ 3) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hP 2
    _ = 1600 ^ 3 * Y ^ 5 * (Y / 1600) := by field_simp
    _ ≤ _ := by gcongr

lemma n77_ad4_R3_bnd {t : ℝ} (ht : 0 < t) (ht2 : t ≤ 1 / 2) :
    ‖n77_ad4_R3 t‖ ≤ 64000 * n77_ad4_Y t ^ 5 := by
  unfold n77_ad4_R3
  have hb := n77_ad4_norm_b_lt ht
  obtain ⟨-, u2⟩ := n77_ad4_E_bnd (k := 2) (m := 6) ht (by norm_num) (by push_cast; linarith)
  obtain ⟨-, u3⟩ := n77_ad4_E_bnd (k := 3) (m := 4) ht (by norm_num) (by push_cast; linarith)
  obtain ⟨l6, -⟩ := n77_ad4_E_bnd (k := 6) (m := 2) ht (by norm_num) (by push_cast; linarith)
  obtain ⟨-, u12⟩ := n77_ad4_E_bnd (k := 12) (m := 1) ht (by norm_num) (by push_cast; linarith)
  rw [pow_one] at u12
  have hA : 0 < √(2 * π / t) := Real.sqrt_pos.2 (by positivity)
  have hY := n77_ad4_Y_pos t
  set b := n77_ad4_b t
  have hb3 : ‖b ^ 3‖ < 1 := by rw [norm_pow]; exact pow_lt_one₀ (norm_nonneg _) hb (by norm_num)
  set A := √(2 * π / t)
  set Y := n77_ad4_Y t
  have iN := qPochhammerInf_neg_neg_base hb3
  rw [← pow_mul, ← pow_mul] at iN
  norm_num at iN
  have hN : A * Y / 12800 ≤ ‖(-b ^ 3; -b ^ 3)_∞‖ := by
    have h := congrArg norm iN
    rw [norm_mul, norm_mul, norm_pow] at h
    have hl : (A / 8 * Y ^ 2) ^ 3 ≤ ‖(b ^ 6; b ^ 6)_∞‖ ^ 3 :=
      pow_le_pow_left₀ (by positivity) l6 3
    have hu : ‖(b ^ 3; b ^ 3)_∞‖ * ‖(b ^ 12; b ^ 12)_∞‖ ≤ (5 * A * Y ^ 4) * (5 * A * Y) :=
      mul_le_mul u3 u12 (norm_nonneg _) (by positivity)
    by_contra hc
    push Not at hc
    have : ‖(-b ^ 3; -b ^ 3)_∞‖ * ‖(b ^ 3; b ^ 3)_∞‖ * ‖(b ^ 12; b ^ 12)_∞‖ <
        A * Y / 12800 * ((5 * A * Y ^ 4) * (5 * A * Y)) := by
      rw [mul_assoc]
      calc _ ≤ ‖(-b ^ 3; -b ^ 3)_∞‖ * ((5 * A * Y ^ 4) * (5 * A * Y)) :=
            mul_le_mul_of_nonneg_left hu (norm_nonneg _)
        _ < _ := mul_lt_mul_of_pos_right hc (by positivity)
    rw [h] at this
    nlinarith
  have e2 : (-b) ^ 2 = b ^ 2 := by ring
  have e3 : (-b) ^ 3 = -b ^ 3 := by ring
  rw [e2, e3, norm_div]
  have hN0 : 0 < ‖(-b ^ 3; -b ^ 3)_∞‖ := (by positivity : 0 < A * Y / 12800).trans_le hN
  rw [div_le_iff₀ hN0]
  calc _ ≤ 5 * A * Y ^ 6 := u2
    _ = 64000 * Y ^ 5 * (A * Y / 12800) := by ring
    _ ≤ _ := by gcongr

/-- **The outside prefactors** (`0 < t ≤ 1/2`): `‖R₁‖ ≤ 40e^{−π²/(36t)}`,
`‖R₂‖ ≤ 1600³e^{−5π²/(72t)}`, `‖R₃‖ ≤ 64000e^{−5π²/(72t)}`. -/
theorem n77_ad4_prefactors {t : ℝ} (ht : 0 < t) (ht2 : t ≤ 1 / 2) :
    ‖n77_ad4_R1 t‖ ≤ 40 * rexp (-(π ^ 2 / (36 * t))) ∧
    ‖n77_ad4_R2 t‖ ≤ 1600 ^ 3 * rexp (-(5 * π ^ 2 / (72 * t))) ∧
    ‖n77_ad4_R3 t‖ ≤ 64000 * rexp (-(5 * π ^ 2 / (72 * t))) := by
  have y2 : n77_ad4_Y t ^ 2 = rexp (-(π ^ 2 / (36 * t))) := by
    rw [n77_ad4_Ypow]; congr 1; push_cast; field_simp; ring
  have y5 : n77_ad4_Y t ^ 5 = rexp (-(5 * π ^ 2 / (72 * t))) := by
    rw [n77_ad4_Ypow]; push_cast; rfl
  rw [← y2, ← y5]
  exact ⟨n77_ad4_R1_bnd ht ht2, n77_ad4_R2_bnd ht ht2, n77_ad4_R3_bnd ht ht2⟩

/-! ### `Ψ₃`, `Ψ₄` are `O(1/t)` -/

lemma n77_ad4_pent_ge (n : ℕ) : n ≤ n77_ad1_pent (n + 1) := by
  unfold n77_ad1_pent
  apply (Nat.le_div_iff_mul_le two_pos).2
  have h : n + 1 ≤ (n + 1) ^ 2 := by nlinarith
  generalize (n + 1) ^ 2 = X at h
  omega

lemma n77_ad4_Psi_bnd {q : ℂ} (hq : ‖q‖ < 1) :
    ‖n77_ad1_Psi3 q‖ ≤ 1 + 2 / (1 - ‖q‖) ∧ ‖n77_ad1_Psi4 q‖ ≤ 1 + 2 / (1 - ‖q‖) := by
  have hg : HasSum (fun n : ℕ ↦ 2 * ‖q‖ ^ n) (2 * (1 - ‖q‖)⁻¹) :=
    (hasSum_geometric_of_lt_one (norm_nonneg _) hq).mul_left 2
  have hterm : ∀ n : ℕ, ‖q ^ n77_ad1_pent (n + 1) * (1 - q ^ (n + 1))‖ ≤ 2 * ‖q‖ ^ n := by
    intro n
    rw [norm_mul, norm_pow]
    have h1 : ‖q‖ ^ n77_ad1_pent (n + 1) ≤ ‖q‖ ^ n :=
      pow_le_pow_of_le_one (norm_nonneg _) hq.le (n77_ad4_pent_ge n)
    have h2 : ‖1 - q ^ (n + 1)‖ ≤ 2 := by
      refine (norm_sub_le _ _).trans ?_
      rw [norm_one, norm_pow]
      have := pow_le_one₀ (norm_nonneg q) hq.le (n := n + 1)
      linarith
    calc _ ≤ ‖q‖ ^ n * 2 := mul_le_mul h1 h2 (norm_nonneg _) (by positivity)
      _ = _ := by ring
  have e : 2 * (1 - ‖q‖)⁻¹ = 2 / (1 - ‖q‖) := by ring
  constructor
  · rw [n77_ad1_Psi3]
    refine (norm_sub_le _ _).trans ?_
    rw [norm_one, ← e]
    linarith [tsum_of_norm_bounded hg hterm]
  · rw [n77_ad1_Psi4]
    refine (norm_sub_le _ _).trans ?_
    rw [norm_one, ← e]
    have := tsum_of_norm_bounded hg (f := fun n : ℕ ↦
      (-1) ^ (n + 1) * q ^ n77_ad1_pent (n + 1) * (1 - q ^ (n + 1))) fun n ↦ by
        rw [mul_assoc, norm_mul, norm_pow, norm_neg, norm_one, one_pow, one_mul]
        exact hterm n
    linarith

lemma n77_ad4_inv_one_sub {t : ℝ} (ht : 0 < t) (ht1 : t ≤ 1) : 2 / (1 - rexp (-t)) ≤ 4 / t := by
  have h1 : rexp (-t) ≤ 1 / (1 + t) := by
    rw [Real.exp_neg, one_div]
    exact inv_anti₀ (by linarith) (by linarith [Real.add_one_le_exp t])
  have h2 : t / 2 ≤ 1 - rexp (-t) := by
    have : 1 / (1 + t) ≤ 1 - t / 2 := by rw [div_le_iff₀ (by linarith)]; nlinarith
    linarith
  rw [div_le_div_iff₀ (by linarith) ht]
  nlinarith

lemma n77_ad4_Psi_bnd_t {q : ℂ} {t : ℝ} (ht : 0 < t) (ht2 : t ≤ 1 / 2) (hq : ‖q‖ = rexp (-t)) :
    ‖n77_ad1_Psi3 q‖ ≤ 6 / t ∧ ‖n77_ad1_Psi4 q‖ ≤ 6 / t := by
  have hq1 : ‖q‖ < 1 := by rw [hq, Real.exp_lt_one_iff]; linarith
  have h := n77_ad4_Psi_bnd hq1
  have hi := n77_ad4_inv_one_sub ht (by linarith)
  rw [← hq] at hi
  have h1 : 1 ≤ 2 / t := by rw [le_div_iff₀ ht]; linarith
  have h2 : (6 : ℝ) / t = 2 / t + 4 / t := by ring
  constructor <;> linarith [h.1, h.2]

/-! ### Expansions -/

/-- `G(t) = a + b·Σ_{j<K} c_j tʲ + O(t^K)` on `0 < t ≤ 1/2`, for every `K`. -/
def n77_ad4_Exp (G : ℝ → ℂ) (a b : ℂ) (c : ℕ → ℂ) : Prop :=
  ∀ K : ℕ, ∃ C : ℝ, ∀ t : ℝ, 0 < t → t ≤ 1 / 2 →
    ‖G t - (a + b * ∑ j ∈ range K, c j * (t : ℂ) ^ j)‖ ≤ C * t ^ K

/-- `g(t) = O(t^K)` on `0 < t ≤ 1/2`, for every `K`. -/
def n77_ad4_Flat (g : ℝ → ℂ) : Prop :=
  ∀ K : ℕ, ∃ C : ℝ, ∀ t : ℝ, 0 < t → t ≤ 1 / 2 → ‖g t‖ ≤ C * t ^ K

lemma n77_ad4_Exp_flat {G H : ℝ → ℂ} {a b : ℂ} {c : ℕ → ℂ} (hG : n77_ad4_Exp G a b c)
    (hF : n77_ad4_Flat fun t ↦ H t - G t) : n77_ad4_Exp H a b c := by
  intro K
  obtain ⟨C1, h1⟩ := hG K
  obtain ⟨C2, h2⟩ := hF K
  refine ⟨C2 + C1, fun t ht ht2 ↦ ?_⟩
  have h := norm_add_le (H t - G t) (G t - (a + b * ∑ j ∈ range K, c j * (t : ℂ) ^ j))
  rw [sub_add_sub_cancel] at h
  have := h1 t ht ht2
  have := h2 t ht ht2
  rw [add_mul]
  linarith

lemma n77_ad4_Exp_affine {G : ℝ → ℂ} {c : ℕ → ℂ} (hG : n77_ad4_Exp G 0 1 c) (a b : ℂ) :
    n77_ad4_Exp (fun t ↦ a + b * G t) a b c := by
  intro K
  obtain ⟨C, h⟩ := hG K
  refine ⟨‖b‖ * C, fun t ht ht2 ↦ ?_⟩
  have e : a + b * G t - (a + b * ∑ j ∈ range K, c j * (t : ℂ) ^ j) =
      b * (G t - (0 + 1 * ∑ j ∈ range K, c j * (t : ℂ) ^ j)) := by ring
  rw [e, norm_mul, mul_assoc]
  exact mul_le_mul_of_nonneg_left (h t ht ht2) (norm_nonneg _)

lemma n77_ad4_flat_of_eq {g : ℝ → ℂ} (h : ∀ t, 0 < t → g t = 0) : n77_ad4_Flat g :=
  fun K ↦ ⟨0, fun t ht _ ↦ by rw [h t ht]; simp⟩

lemma n77_ad4_flat_of_bound {g : ℝ → ℂ} {κ M : ℝ} (hκ : 0 < κ)
    (h : ∀ t, 0 < t → t ≤ 1 / 2 → ‖g t‖ ≤ M * (t⁻¹ * rexp (-(κ / t)))) : n77_ad4_Flat g := by
  intro K
  refine ⟨|M| * ((K + 1)! / κ ^ (K + 1)), fun t ht ht2 ↦ ?_⟩
  have hx : 0 ≤ κ / t := by positivity
  have h1 := Real.pow_div_factorial_le_exp (κ / t) hx (K + 1)
  have hpos : 0 < (κ / t) ^ (K + 1) / (K + 1)! := by positivity
  have hE : rexp (-(κ / t)) ≤ (K + 1)! / κ ^ (K + 1) * t ^ (K + 1) := by
    rw [Real.exp_neg]
    calc (rexp (κ / t))⁻¹ ≤ ((κ / t) ^ (K + 1) / (K + 1)!)⁻¹ := inv_anti₀ hpos h1
      _ = _ := by rw [div_pow]; field_simp
  calc ‖g t‖ ≤ M * (t⁻¹ * rexp (-(κ / t))) := h t ht ht2
    _ ≤ |M| * (t⁻¹ * rexp (-(κ / t))) :=
        mul_le_mul_of_nonneg_right (le_abs_self M) (by positivity)
    _ ≤ |M| * (t⁻¹ * ((K + 1)! / κ ^ (K + 1) * t ^ (K + 1))) := by gcongr
    _ = |M| * ((K + 1)! / κ ^ (K + 1)) * t ^ K := by
        rw [pow_succ]; field_simp; ring

lemma n77_ad4_exp_of_gauss {σ : ℕ → ℂ} {P : ℕ} (hP : 0 < P) (hper : ∀ k, σ (k + P) = σ k)
    (hmean : ∑ r ∈ range P, σ r = 0) {G : ℝ → ℂ}
    (hG : ∀ t, 0 < t → G t = ∑' k : ℕ, σ k * cexp (-(t : ℂ) * ((k : ℂ) + 1) ^ 2)) :
    n77_ad4_Exp G 0 1 fun j ↦ (-1) ^ j * periodicL σ P (2 * j) / (j ! : ℂ) := by
  intro K
  obtain ⟨C, h⟩ := periodic_gauss_expansion hP hper hmean K
  refine ⟨C, fun t ht ht2 ↦ ?_⟩
  rw [hG t ht, zero_add, one_mul]
  exact h t ht (by linarith)

/-- `σ_k = ((k + 1)/3)`. -/
def n77_ad4_sig3 (k : ℕ) : ℂ := n77_ad1_chi3 (k + 1)

/-- `(−1)ʲL(−2j, χ₆)/j!` with `χ₆(n) = (−1)ⁿ(n/3)`. -/
def n77_ad4_c6 (j : ℕ) : ℂ := (-1) ^ j * periodicL n77_ad2_sig 6 (2 * j) / (j ! : ℂ)

/-- `(−1)ʲL(−2j, χ₃)/j!`. -/
def n77_ad4_c3 (j : ℕ) : ℂ := (-1) ^ j * periodicL n77_ad4_sig3 3 (2 * j) / (j ! : ℂ)

lemma n77_ad4_F_neg_eq {t : ℝ} (ht : 0 < t) :
    n77_ad1_F (-(rexp (-t) : ℂ)) =
      ∑' k : ℕ, n77_ad4_sig3 k * cexp (-(t : ℂ) * ((k : ℂ) + 1) ^ 2) := by
  have hterm : ∀ n : ℕ, (-1) ^ n * n77_ad1_chi3 n * (-((rexp (-t) : ℝ) : ℂ)) ^ (n ^ 2) =
      n77_ad1_chi3 n * cexp (-(t : ℂ) * (n : ℂ) ^ 2) := by
    intro n
    have hs : ((-1 : ℂ)) ^ n * (-1) ^ (n ^ 2) = 1 := by
      rw [← pow_add, show n + n ^ 2 = n * (n + 1) by ring]
      exact (Nat.even_mul_succ_self n).neg_one_pow
    rw [neg_pow ((rexp (-t) : ℝ) : ℂ) (n ^ 2), ofReal_exp, ← Complex.exp_nat_mul]
    have e : ((n ^ 2 : ℕ) : ℂ) * ((-t : ℝ) : ℂ) = -(t : ℂ) * (n : ℂ) ^ 2 := by push_cast; ring
    rw [e]
    linear_combination (n77_ad1_chi3 n * cexp (-(t : ℂ) * (n : ℂ) ^ 2)) * hs
  have hs : Summable fun n : ℕ ↦
      (-1) ^ n * n77_ad1_chi3 n * (-((rexp (-t) : ℝ) : ℂ)) ^ (n ^ 2) := by
    refine Summable.of_norm_bounded (summable_geometric_of_lt_one (Real.exp_pos (-t)).le
      (by rw [Real.exp_lt_one_iff]; linarith)) fun n ↦ ?_
    rw [norm_mul, norm_mul, norm_pow, norm_neg, norm_one, one_pow, one_mul, norm_pow, norm_neg,
      norm_real, Real.norm_of_nonneg (Real.exp_pos _).le]
    have hchi : ‖n77_ad1_chi3 n‖ ≤ 1 := by
      unfold n77_ad1_chi3; split_ifs <;> simp
    have h1 : rexp (-t) ≤ 1 := (Real.exp_lt_one_iff.mpr (by linarith)).le
    calc ‖n77_ad1_chi3 n‖ * rexp (-t) ^ (n ^ 2) ≤ 1 * rexp (-t) ^ n :=
          mul_le_mul hchi (pow_le_pow_of_le_one (Real.exp_pos _).le h1 (by nlinarith))
            (pow_nonneg (Real.exp_pos _).le _) zero_le_one
      _ = _ := one_mul _
  rw [n77_ad1_F, hs.tsum_eq_zero_add]
  simp only [n77_ad1_chi3, Nat.zero_mod, zero_ne_one, OfNat.zero_ne_ofNat, ite_false,
    mul_zero, zero_mul, zero_add]
  refine tsum_congr fun k ↦ ?_
  have := hterm (k + 1)
  simp only [n77_ad1_chi3] at this
  rw [this, n77_ad4_sig3, n77_ad1_chi3]
  push_cast
  ring

lemma n77_ad4_F6_exp : n77_ad4_Exp (fun t ↦ n77_ad1_F (rexp (-t) : ℂ)) 0 1 n77_ad4_c6 :=
  n77_ad4_exp_of_gauss (by norm_num) n77_ad2_sig_per
    (by simp [Finset.sum_range_succ, n77_ad2_sig, n77_ad1_chi3]; norm_num)
    fun t ht ↦ n77_ad2_F_eq ht

lemma n77_ad4_F3_exp : n77_ad4_Exp (fun t ↦ n77_ad1_F (-(rexp (-t) : ℂ))) 0 1 n77_ad4_c3 :=
  n77_ad4_exp_of_gauss (by norm_num) (fun k ↦ by
      rw [n77_ad4_sig3, n77_ad4_sig3, show k + 3 + 1 = k + 1 + 3 by ring, n77_ad2_chi3_add3])
    (by simp [Finset.sum_range_succ, n77_ad4_sig3, n77_ad1_chi3])
    fun t ht ↦ n77_ad4_F_neg_eq ht

lemma n77_ad4_two_le {t : ℝ} (ht : 0 < t) (ht2 : t ≤ 1 / 2) : 2 ≤ t⁻¹ := by
  rw [le_inv_comm₀ (by norm_num) ht]; linarith

/-- **v288 Corollary 157 (1)** outside the disc, all orders: with `L(−2j, χ₆)` the Bernoulli
values (`n77_ad4_c6 j = (−1)ʲL(−2j, χ₆)/j!`), each of `𝒞₂⋆(e^{+t})`, `𝒞₂(e^{+t})`,
`𝒞₂⁽²⁾(e^{+t})` is `3/2 − (3/2)Σ_{j<K}(−1)ʲL(−2j, χ₆)tʲ/j! + O(t^K)` for every `K`.

Scope: of (1), the outside expansions and the obstruction estimates behind them
(`n77_ad4_prefactors`: the prefactor `(q²; q²)_∞/(q³; q³)_∞` is `≤ 40e^{−π²/(36t)}`; with
`Ψ₃ = O(1/t)`, the obstruction is `O(t^{−1}e^{−π²/(36t)})`); `L(−k, χ₆)` is defined by its
Bernoulli formula; `ω` is any root of `ω² + ω + 1 = 0`; not covered: the inside expansion and the
estimate of `𝒞̂₂` (they need the cusp expansion of Zwegers' `μ̂`).
[formalises: v288 Corollary 157 (part 1, outside expansions and obstructions)] -/
theorem n77_ad4_cor157_out_one {ω : ℂ} (hω : ω ^ 2 + ω + 1 = 0) :
    n77_ad4_Exp (fun t ↦ n77_ad1_C2star ω ((rexp (-t) : ℂ))⁻¹) (3 / 2) (-3 / 2) n77_ad4_c6 ∧
    n77_ad4_Exp (fun t ↦ n77_ad1_C2 ((rexp (-t) : ℂ))⁻¹) (3 / 2) (-3 / 2) n77_ad4_c6 ∧
    n77_ad4_Exp (fun t ↦ n77_ad1_C2two ((rexp (-t) : ℂ))⁻¹) (3 / 2) (-3 / 2) n77_ad4_c6 := by
  have h0 := n77_ad4_Exp_affine n77_ad4_F6_exp (3 / 2) (-3 / 2)
  have facts : ∀ t : ℝ, 0 < t →
      n77_ad1_C2star ω ((rexp (-t) : ℂ))⁻¹ = 3 / 2 - 3 / 2 * n77_ad1_F (rexp (-t) : ℂ) ∧
      n77_ad1_C2 ((rexp (-t) : ℂ))⁻¹ = 3 / 2 - 3 / 2 * n77_ad1_F (rexp (-t) : ℂ) -
        1 / 2 * n77_ad4_R1 t * (2 - n77_ad1_Psi3 (rexp (-t) : ℂ)) ∧
      n77_ad1_C2two ((rexp (-t) : ℂ))⁻¹ = n77_ad1_C2 ((rexp (-t) : ℂ))⁻¹ + n77_ad4_R1 t := by
    intro t ht
    have hq0 : (rexp (-t) : ℂ) ≠ 0 := n77_ad4_b_ne
    have hq := n77_ad4_norm_b_lt ht
    obtain ⟨-, -, -, hs⟩ := n77_ad2_thm336_two hq0 hq hω
    obtain ⟨-, ⟨-, h2⟩, -, -, -, -, -, h4⟩ := n77_ad2_thm335_two hq0 hq hω
    obtain ⟨-, hc⟩ := n77_ad1_C_inv hq0 hq hω
    refine ⟨hs, ?_, ?_⟩
    · rw [hc, h2, n77_ad4_R1, n77_ad4_b]
    · rw [h4, hc, n77_ad4_R1, n77_ad4_b]
  have hstar : n77_ad4_Exp (fun t ↦ n77_ad1_C2star ω ((rexp (-t) : ℂ))⁻¹) (3 / 2) (-3 / 2)
      n77_ad4_c6 :=
    n77_ad4_Exp_flat h0 (n77_ad4_flat_of_eq fun t ht ↦ by rw [(facts t ht).1]; ring)
  have hC2 : n77_ad4_Exp (fun t ↦ n77_ad1_C2 ((rexp (-t) : ℂ))⁻¹) (3 / 2) (-3 / 2)
      n77_ad4_c6 := by
    refine n77_ad4_Exp_flat h0 (n77_ad4_flat_of_bound (κ := π ^ 2 / 36) (M := 140)
      (by positivity) fun t ht ht2 ↦ ?_)
    rw [(facts t ht).2.1]
    have hR := (n77_ad4_prefactors ht ht2).1
    have hP := (n77_ad4_Psi_bnd_t ht ht2 (n77_ad4_norm_b t)).1
    have hi := n77_ad4_two_le ht ht2
    have e : 3 / 2 - 3 / 2 * n77_ad1_F (rexp (-t) : ℂ) - 1 / 2 * n77_ad4_R1 t *
        (2 - n77_ad1_Psi3 (rexp (-t) : ℂ)) - (3 / 2 + -3 / 2 * n77_ad1_F (rexp (-t) : ℂ)) =
        -(1 / 2) * (n77_ad4_R1 t * (2 - n77_ad1_Psi3 (rexp (-t) : ℂ))) := by ring
    rw [e, norm_mul, norm_mul]
    have h2 : ‖(2 : ℂ) - n77_ad1_Psi3 (rexp (-t) : ℂ)‖ ≤ 7 * t⁻¹ := by
      refine (norm_sub_le _ _).trans ?_
      rw [show ‖(2 : ℂ)‖ = 2 by norm_num, show (6 : ℝ) / t = 6 * t⁻¹ by ring] at *
      rw [n77_ad4_b] at hP
      linarith
    have he : 0 ≤ rexp (-(π ^ 2 / (36 * t))) := (Real.exp_pos _).le
    rw [show π ^ 2 / 36 / t = π ^ 2 / (36 * t) by field_simp]
    calc ‖-(1 / 2 : ℂ)‖ * (‖n77_ad4_R1 t‖ * ‖(2 : ℂ) - n77_ad1_Psi3 (rexp (-t) : ℂ)‖)
        ≤ 1 / 2 * ((40 * rexp (-(π ^ 2 / (36 * t)))) * (7 * t⁻¹)) := by
          rw [show ‖-(1 / 2 : ℂ)‖ = 1 / 2 by norm_num]
          gcongr
      _ = 140 * (t⁻¹ * rexp (-(π ^ 2 / (36 * t)))) := by ring
  refine ⟨hstar, hC2, n77_ad4_Exp_flat hC2 (n77_ad4_flat_of_bound (κ := π ^ 2 / 36) (M := 20)
    (by positivity) fun t ht ht2 ↦ ?_)⟩
  rw [(facts t ht).2.2, add_sub_cancel_left, show π ^ 2 / 36 / t = π ^ 2 / (36 * t) by
    field_simp]
  have hR := (n77_ad4_prefactors ht ht2).1
  have hi := n77_ad4_two_le ht ht2
  have he : 0 ≤ rexp (-(π ^ 2 / (36 * t))) := (Real.exp_pos _).le
  nlinarith

/-- **v288 Corollary 157 (2)** outside the disc, all orders: with `n77_ad4_c3 j =
(−1)ʲL(−2j, χ₃)/j!`, each of `𝒞₁⋆(−e^{+t})`, `𝒞₁(−e^{+t})`, `𝒞₁⁽²⁾(−e^{+t})` is
`1/2 + (3/2)Σ_{j<K}(−1)ʲL(−2j, χ₃)tʲ/j! + O(t^K)`, and each of `𝒞₂⋆(−e^{+t})`, `𝒞₂(−e^{+t})`,
`𝒞₂⁽²⁾(−e^{+t})` is `3/2 − (3/2)Σ_{j<K}(…) + O(t^K)`, i.e. `2 −` the former (`−e^{+t}` is
`(−e^{−t})⁻¹`).

Scope: of (2), the outside expansions and the obstruction estimates behind them
(`n77_ad4_prefactors`: both prefactors are `O(e^{−5π²/(72t)})`, the corrected exponent for
`𝒞₂`; with `Ψ₃, Ψ₄ = O(1/t)` the obstructions are `O(t^{−1}e^{−5π²/(72t)})`); `L(−k, χ₃)` is
defined by its Bernoulli formula; not covered: the inside expansions and the estimate of
`𝒞̂ⱼ(1/2 + it/(2π))` (Zwegers' transformation at the cusp `1/2`).
[formalises: v288 Corollary 157 (part 2, outside expansions and obstructions)] -/
theorem n77_ad4_cor157_out_two {ω : ℂ} (hω : ω ^ 2 + ω + 1 = 0) :
    n77_ad4_Exp (fun t ↦ n77_ad1_C1star ω (-(rexp (-t) : ℂ))⁻¹) (1 / 2) (3 / 2) n77_ad4_c3 ∧
    n77_ad4_Exp (fun t ↦ n77_ad1_C1 (-(rexp (-t) : ℂ))⁻¹) (1 / 2) (3 / 2) n77_ad4_c3 ∧
    n77_ad4_Exp (fun t ↦ n77_ad1_C1two (-(rexp (-t) : ℂ))⁻¹) (1 / 2) (3 / 2) n77_ad4_c3 ∧
    n77_ad4_Exp (fun t ↦ n77_ad1_C2star ω (-(rexp (-t) : ℂ))⁻¹) (3 / 2) (-3 / 2) n77_ad4_c3 ∧
    n77_ad4_Exp (fun t ↦ n77_ad1_C2 (-(rexp (-t) : ℂ))⁻¹) (3 / 2) (-3 / 2) n77_ad4_c3 ∧
    n77_ad4_Exp (fun t ↦ n77_ad1_C2two (-(rexp (-t) : ℂ))⁻¹) (3 / 2) (-3 / 2) n77_ad4_c3 := by
  have h1 := n77_ad4_Exp_affine n77_ad4_F3_exp (1 / 2) (3 / 2)
  have h2 := n77_ad4_Exp_affine n77_ad4_F3_exp (3 / 2) (-3 / 2)
  have facts : ∀ t : ℝ, 0 < t →
      n77_ad1_C1star ω (-(rexp (-t) : ℂ))⁻¹ = 1 / 2 + 3 / 2 * n77_ad1_F (-(rexp (-t) : ℂ)) ∧
      n77_ad1_C1 (-(rexp (-t) : ℂ))⁻¹ = 1 / 2 + 3 / 2 * n77_ad1_F (-(rexp (-t) : ℂ)) +
        1 / 2 * n77_ad4_R2 t * (3 * n77_ad1_Psi4 (-(rexp (-t) : ℂ)) - 2) ∧
      n77_ad1_C1two (-(rexp (-t) : ℂ))⁻¹ = n77_ad1_C1 (-(rexp (-t) : ℂ))⁻¹ + n77_ad4_R2 t ∧
      n77_ad1_C2star ω (-(rexp (-t) : ℂ))⁻¹ = 3 / 2 - 3 / 2 * n77_ad1_F (-(rexp (-t) : ℂ)) ∧
      n77_ad1_C2 (-(rexp (-t) : ℂ))⁻¹ = 3 / 2 - 3 / 2 * n77_ad1_F (-(rexp (-t) : ℂ)) -
        1 / 2 * n77_ad4_R3 t * (2 - n77_ad1_Psi3 (-(rexp (-t) : ℂ))) ∧
      n77_ad1_C2two (-(rexp (-t) : ℂ))⁻¹ = n77_ad1_C2 (-(rexp (-t) : ℂ))⁻¹ + n77_ad4_R3 t := by
    intro t ht
    have hq0 : -(rexp (-t) : ℂ) ≠ 0 := neg_ne_zero.2 n77_ad4_b_ne
    have hq : ‖-(rexp (-t) : ℂ)‖ < 1 := by rw [norm_neg]; exact n77_ad4_norm_b_lt ht
    obtain ⟨s1, s2, s3, s4⟩ := n77_ad2_thm336_two hq0 hq hω
    obtain ⟨⟨-, a1⟩, ⟨-, a2⟩, -, -, -, -, a3, a4⟩ := n77_ad2_thm335_two hq0 hq hω
    obtain ⟨c1, c2⟩ := n77_ad1_C_inv hq0 hq hω
    refine ⟨s3, ?_, ?_, s4, ?_, ?_⟩
    · rw [c1, a1, n77_ad4_R2, n77_ad4_b]
    · rw [a3, c1, n77_ad4_R2, n77_ad4_b]
    · rw [c2, a2, n77_ad4_R3, n77_ad4_b]
    · rw [a4, c2, n77_ad4_R3, n77_ad4_b]
  have hnorm : ∀ t : ℝ, ‖-(rexp (-t) : ℂ)‖ = rexp (-t) := fun t ↦ by
    rw [norm_neg]; exact n77_ad4_norm_b t
  have k5 : ∀ t : ℝ, 0 < t → 5 * π ^ 2 / 72 / t = 5 * π ^ 2 / (72 * t) := fun t ht ↦ by
    field_simp
  have he : ∀ t : ℝ, 0 ≤ rexp (-(5 * π ^ 2 / (72 * t))) := fun t ↦ (Real.exp_pos _).le
  have hC1 : n77_ad4_Exp (fun t ↦ n77_ad1_C1 (-(rexp (-t) : ℂ))⁻¹) (1 / 2) (3 / 2)
      n77_ad4_c3 := by
    refine n77_ad4_Exp_flat h1 (n77_ad4_flat_of_bound (κ := 5 * π ^ 2 / 72)
      (M := 10 * 1600 ^ 3) (by positivity) fun t ht ht2 ↦ ?_)
    rw [(facts t ht).2.1, k5 t ht]
    have hR := (n77_ad4_prefactors ht ht2).2.1
    have hP := (n77_ad4_Psi_bnd_t ht ht2 (hnorm t)).2
    have hi := n77_ad4_two_le ht ht2
    have e : 1 / 2 + 3 / 2 * n77_ad1_F (-(rexp (-t) : ℂ)) + 1 / 2 * n77_ad4_R2 t *
        (3 * n77_ad1_Psi4 (-(rexp (-t) : ℂ)) - 2) -
          (1 / 2 + 3 / 2 * n77_ad1_F (-(rexp (-t) : ℂ))) =
        (1 / 2) * (n77_ad4_R2 t * (3 * n77_ad1_Psi4 (-(rexp (-t) : ℂ)) - 2)) := by ring
    rw [e, norm_mul, norm_mul]
    have h3 : ‖3 * n77_ad1_Psi4 (-(rexp (-t) : ℂ)) - 2‖ ≤ 20 * t⁻¹ := by
      refine (norm_sub_le _ _).trans ?_
      rw [norm_mul, show ‖(3 : ℂ)‖ = 3 by norm_num, show ‖(2 : ℂ)‖ = 2 by norm_num]
      rw [show (6 : ℝ) / t = 6 * t⁻¹ by ring] at hP
      linarith
    calc ‖(1 / 2 : ℂ)‖ * (‖n77_ad4_R2 t‖ * ‖3 * n77_ad1_Psi4 (-(rexp (-t) : ℂ)) - 2‖)
        ≤ 1 / 2 * ((1600 ^ 3 * rexp (-(5 * π ^ 2 / (72 * t)))) * (20 * t⁻¹)) := by
          rw [show ‖(1 / 2 : ℂ)‖ = 1 / 2 by norm_num]
          gcongr
      _ = 10 * 1600 ^ 3 * (t⁻¹ * rexp (-(5 * π ^ 2 / (72 * t)))) := by ring
  have hC2 : n77_ad4_Exp (fun t ↦ n77_ad1_C2 (-(rexp (-t) : ℂ))⁻¹) (3 / 2) (-3 / 2)
      n77_ad4_c3 := by
    refine n77_ad4_Exp_flat h2 (n77_ad4_flat_of_bound (κ := 5 * π ^ 2 / 72)
      (M := 64000 * 4) (by positivity) fun t ht ht2 ↦ ?_)
    rw [(facts t ht).2.2.2.2.1, k5 t ht]
    have hR := (n77_ad4_prefactors ht ht2).2.2
    have hP := (n77_ad4_Psi_bnd_t ht ht2 (hnorm t)).1
    have hi := n77_ad4_two_le ht ht2
    have e : 3 / 2 - 3 / 2 * n77_ad1_F (-(rexp (-t) : ℂ)) - 1 / 2 * n77_ad4_R3 t *
        (2 - n77_ad1_Psi3 (-(rexp (-t) : ℂ))) -
          (3 / 2 + -3 / 2 * n77_ad1_F (-(rexp (-t) : ℂ))) =
        -(1 / 2) * (n77_ad4_R3 t * (2 - n77_ad1_Psi3 (-(rexp (-t) : ℂ)))) := by ring
    rw [e, norm_mul, norm_mul]
    have h3 : ‖(2 : ℂ) - n77_ad1_Psi3 (-(rexp (-t) : ℂ))‖ ≤ 8 * t⁻¹ := by
      refine (norm_sub_le _ _).trans ?_
      rw [show ‖(2 : ℂ)‖ = 2 by norm_num]
      rw [show (6 : ℝ) / t = 6 * t⁻¹ by ring] at hP
      linarith
    calc ‖-(1 / 2 : ℂ)‖ * (‖n77_ad4_R3 t‖ * ‖(2 : ℂ) - n77_ad1_Psi3 (-(rexp (-t) : ℂ))‖)
        ≤ 1 / 2 * ((64000 * rexp (-(5 * π ^ 2 / (72 * t)))) * (8 * t⁻¹)) := by
          rw [show ‖-(1 / 2 : ℂ)‖ = 1 / 2 by norm_num]
          gcongr
      _ = 64000 * 4 * (t⁻¹ * rexp (-(5 * π ^ 2 / (72 * t)))) := by ring
  refine ⟨n77_ad4_Exp_flat h1 (n77_ad4_flat_of_eq fun t ht ↦ by rw [(facts t ht).1]; ring),
    hC1, ?_, n77_ad4_Exp_flat h2 (n77_ad4_flat_of_eq fun t ht ↦ by
      rw [(facts t ht).2.2.2.1]; ring), hC2, ?_⟩
  · refine n77_ad4_Exp_flat hC1 (n77_ad4_flat_of_bound (κ := 5 * π ^ 2 / 72) (M := 1600 ^ 3)
      (by positivity) fun t ht ht2 ↦ ?_)
    rw [(facts t ht).2.2.1, add_sub_cancel_left, k5 t ht]
    have hR := (n77_ad4_prefactors ht ht2).2.1
    have hi := n77_ad4_two_le ht ht2
    have := he t
    nlinarith
  · refine n77_ad4_Exp_flat hC2 (n77_ad4_flat_of_bound (κ := 5 * π ^ 2 / 72) (M := 64000)
      (by positivity) fun t ht ht2 ↦ ?_)
    rw [(facts t ht).2.2.2.2.2, add_sub_cancel_left, k5 t ht]
    have hR := (n77_ad4_prefactors ht ht2).2.2
    have hi := n77_ad4_two_le ht ht2
    have := he t
    nlinarith

end MockTheta.N77
