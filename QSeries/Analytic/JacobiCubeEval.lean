module

public import QSeries.Analytic.RogersRamanujanProd
public import QSeries.Analytic.JacobiTripleProduct
public import QSeries.Analytic.QPochhammerHolo
public import RogersRamanujan.NumberTheory.QTheory.JacobiTriangular
import Mathlib.Tactic

/-!
# Jacobi's identity, the five-fold split of `(a; q)_∞` and the Rogers–Ramanujan theta products

Over a complete normed field `𝕜` with `‖q‖ < 1`:

* `hasSum_jacobi_cube`: Jacobi's identity `Σ_{n≥0} (−1)ⁿ(2n + 1)q^{n(n+1)/2} = (q; q)_∞³`, the
  formal identity of RogersRamanujan (`hasSum_qPochhammerInf_self_pow_three`) in `𝕜⸨X⸩`
  evaluated at `q` with `LEv`;
* `qPochhammerInf_split_five`: `(a; q)_∞ = ∏_{i<5} (aqⁱ; q⁵)_∞`;
* `qPochhammerInf_ne_zero_of_norm_lt`: `(a; q)_∞ ≠ 0` for `‖a‖ < 1`;
* `hasSum_rr_theta_one`, `hasSum_rr_theta_two` (`q ≠ 0`): by Jacobi's triple product,
  `Σ_{n∈ℤ} (−1)ⁿq^{n(5n+1)/2} = (q²; q⁵)_∞(q³; q⁵)_∞(q⁵; q⁵)_∞` and
  `Σ_{n∈ℤ} (−1)ⁿq^{n(5n+3)/2} = (q; q⁵)_∞(q⁴; q⁵)_∞(q⁵; q⁵)_∞`, the numerators of the
  Rogers–Ramanujan products `G(q) = (q; q)_∞⁻¹·Σ(−1)ⁿq^{n(5n+1)/2}`,
  `H(q) = (q; q)_∞⁻¹·Σ(−1)ⁿq^{n(5n+3)/2}`.
-/

@[expose] public section

open Finset Filter Topology WithZero
open scoped LaurentSeries QTheory

namespace QSeries.Analytic

open QSeries.Identities

attribute [local instance] nonarchimedeanRing_of_valued strongNonarchimedeanRing_of_valued

variable {𝕜 : Type*} [NormedField 𝕜] [CompleteSpace 𝕜]

omit [CompleteSpace 𝕜] in
lemma choose_two_succ_ge (n : ℕ) : n ≤ (n + 1).choose 2 := by
  rw [Nat.choose_two_right, Nat.add_sub_cancel]
  rcases n with _ | n
  · simp
  · exact (Nat.le_div_iff_mul_le (by norm_num)).2 (by nlinarith)

/-- **Jacobi's identity** over a complete normed field: for `‖q‖ < 1`,
`Σ_{n≥0} (−1)ⁿ(2n + 1)q^{n(n+1)/2} = (q; q)_∞³` (Jacobi 1829). -/
theorem hasSum_jacobi_cube {q : 𝕜} (hq : ‖q‖ < 1) :
    HasSum (fun n : ℕ ↦ (-1) ^ n * (2 * n + 1) * q ^ (n + 1).choose 2) ((q; q)_∞ ^ 3) := by
  set x : 𝕜⸨X⸩ := HahnSeries.single 1 1 with hxdef
  have hx : IsTopologicallyNilpotent x := isTopologicallyNilpotent_of_valuation_le v_single_one_le
  have h := hasSum_qPochhammerInf_self_pow_three hx
  obtain ⟨B1, e1⟩ := LEv.qPochhammerInf_C_pow (c := (1 : 𝕜)) (by simp) hq (a := 1) (d := 1)
    le_rfl le_rfl
  simp only [map_one, one_mul, pow_one] at e1
  set ρ := ‖q‖
  have hρ0 : 0 ≤ ρ := norm_nonneg _
  have hterm : ∀ n : ℕ, LEv ((-1 : 𝕜⸨X⸩) ^ n * (2 * (n : 𝕜⸨X⸩) + 1) * x ^ (n + 1).choose 2) q
      ((-1 : 𝕜) ^ n * (2 * (n : 𝕜) + 1) * q ^ (n + 1).choose 2)
      (‖((-1) ^ n * (2 * n + 1) : 𝕜)‖ * ρ ^ (n + 1).choose 2) := fun n ↦ by
    have := (LEv.C ((-1) ^ n * (2 * n + 1) : 𝕜) q).mul (LEv.X_pow q ((n + 1).choose 2))
    rw [show ((-1 : 𝕜⸨X⸩) ^ n * (2 * (n : 𝕜⸨X⸩) + 1)) =
      HahnSeries.C ((-1) ^ n * (2 * n + 1) : 𝕜) by
        simp only [map_mul, map_pow, map_neg, map_one, map_add, map_natCast, map_ofNat]]
    exact this
  have hB : Summable fun n : ℕ ↦ ‖((-1) ^ n * (2 * n + 1) : 𝕜)‖ * ρ ^ (n + 1).choose 2 := by
    have hg : Summable fun n : ℕ ↦ (2 * (n : ℝ) + 1) * ρ ^ n := by
      have h1 := summable_pow_mul_geometric_of_norm_lt_one 1 (show ‖ρ‖ < 1 by
        rwa [Real.norm_of_nonneg hρ0])
      have h2 := summable_geometric_of_lt_one hρ0 hq
      refine ((h1.mul_left 2).add h2).congr fun n ↦ ?_
      simp; ring
    refine Summable.of_nonneg_of_le (fun n ↦ by positivity) (fun n ↦ ?_) hg
    rw [norm_mul, norm_pow, norm_neg, norm_one, one_pow, one_mul]
    have hn : ‖(2 * (n : 𝕜) + 1)‖ ≤ 2 * (n : ℝ) + 1 := by
      calc ‖(2 * (n : 𝕜) + 1)‖ ≤ ‖(2 * (n : 𝕜))‖ + ‖(1 : 𝕜)‖ := norm_add_le _ _
        _ ≤ 2 * n + 1 := by
          rw [norm_one]
          gcongr
          calc ‖(2 * (n : 𝕜))‖ = ‖((2 * n : ℕ) : 𝕜)‖ := by push_cast; ring_nf
            _ ≤ ((2 * n : ℕ) : ℝ) := (Nat.norm_cast_le _).trans (by simp)
            _ = 2 * n := by push_cast; ring
    exact mul_le_mul hn (pow_le_pow_of_le_one hρ0 hq.le (choose_two_succ_ge n))
      (pow_nonneg hρ0 _) (by positivity)
  obtain ⟨hL, hv, -⟩ := LEv.hasSum h hterm hB
  have h3 := hL.unique (e1.pow 3)
  rw [← h3]
  exact hv

omit [CompleteSpace 𝕜] in
/-- `(a; q)_{5n} = ∏_{i<5} (aqⁱ; q⁵)_n`. -/
theorem qPochhammer_five_mul (a q : 𝕜) (n : ℕ) :
    (a; q)_(5 * n) = (a; q ^ 5)_n * (a * q; q ^ 5)_n * (a * q ^ 2; q ^ 5)_n *
      (a * q ^ 3; q ^ 5)_n * (a * q ^ 4; q ^ 5)_n := by
  induction n with
  | zero => simp [qPochhammer_zero]
  | succ n ih =>
    rw [show 5 * (n + 1) = 5 * n + 1 + 1 + 1 + 1 + 1 by ring, qPochhammer_succ',
      qPochhammer_succ', qPochhammer_succ', qPochhammer_succ', qPochhammer_succ', ih,
      qPochhammer_succ', qPochhammer_succ', qPochhammer_succ', qPochhammer_succ',
      qPochhammer_succ']
    ring

omit [CompleteSpace 𝕜] in
lemma norm_pow_five_lt_one {q : 𝕜} (hq : ‖q‖ < 1) : ‖q ^ 5‖ < 1 := by
  rw [norm_pow]; exact pow_lt_one₀ (norm_nonneg q) hq (by norm_num)

/-- `(a; q)_∞ = (a; q⁵)_∞ (aq; q⁵)_∞ (aq²; q⁵)_∞ (aq³; q⁵)_∞ (aq⁴; q⁵)_∞` for `‖q‖ < 1`. -/
theorem qPochhammerInf_split_five (a : 𝕜) {q : 𝕜} (hq : ‖q‖ < 1) :
    (a; q)_∞ = (a; q ^ 5)_∞ * (a * q; q ^ 5)_∞ * (a * q ^ 2; q ^ 5)_∞ *
      (a * q ^ 3; q ^ 5)_∞ * (a * q ^ 4; q ^ 5)_∞ := by
  have hq5 := norm_pow_five_lt_one hq
  have h1 := (tendsto_qPochhammer_qPochhammerInf a hq).comp
    (tendsto_id.const_mul_atTop' (by norm_num : 0 < 5))
  have h2 := ((((tendsto_qPochhammer_qPochhammerInf a hq5).mul
    (tendsto_qPochhammer_qPochhammerInf (a * q) hq5)).mul
    (tendsto_qPochhammer_qPochhammerInf (a * q ^ 2) hq5)).mul
    (tendsto_qPochhammer_qPochhammerInf (a * q ^ 3) hq5)).mul
    (tendsto_qPochhammer_qPochhammerInf (a * q ^ 4) hq5)
  refine tendsto_nhds_unique h1 (h2.congr fun n ↦ ?_)
  simp [qPochhammer_five_mul]

/-- `(a; q)_∞ ≠ 0` for `‖a‖ < 1`, `‖q‖ < 1`. -/
theorem qPochhammerInf_ne_zero_of_norm_lt {a q : 𝕜} (ha : ‖a‖ < 1) (hq : ‖q‖ < 1) :
    (a; q)_∞ ≠ 0 :=
  qPochhammerInf_ne_zero a hq fun i h ↦ by
    have : ‖a * q ^ i‖ < 1 := by
      rw [norm_mul, norm_pow]
      exact lt_of_le_of_lt (mul_le_of_le_one_right (norm_nonneg _)
        (pow_le_one₀ (norm_nonneg _) hq.le)) ha
    rw [h, norm_one] at this
    exact lt_irrefl _ this

omit [CompleteSpace 𝕜] in
lemma zChoose2_five (n : ℤ) (c : ℤ) :
    5 * zChoose2 n + c * n = n * (5 * n + (2 * c - 5)) / 2 := by
  have h := zChoose2_mul_two n
  rw [show n * (5 * n + (2 * c - 5)) = 2 * (5 * zChoose2 n + c * n) by linear_combination (-5) * h]
  omega

lemma hasSum_rr_theta_aux {q : 𝕜} (hq0 : q ≠ 0) (hq : ‖q‖ < 1) (c : ℕ) :
    HasSum (fun n : ℤ ↦ (-1) ^ n * q ^ (n * (5 * n + (2 * c - 5)) / 2))
      ((q ^ 5; q ^ 5)_∞ * (q ^ c; q ^ 5)_∞ * (q ^ 5 / q ^ c; q ^ 5)_∞) := by
  have h := hasSum_jacobi_triple (pow_ne_zero 5 hq0) (norm_pow_five_lt_one hq)
    (pow_ne_zero c hq0)
  refine h.congr_fun fun n ↦ ?_
  rw [mul_assoc, ← zChoose2_five n (c : ℤ), zpow_add₀ hq0, zpow_mul, zpow_mul, zpow_natCast,
    zpow_ofNat]

/-- `Σ_{n∈ℤ} (−1)ⁿq^{n(5n+1)/2} = (q²; q⁵)_∞(q³; q⁵)_∞(q⁵; q⁵)_∞` for `0 < ‖q‖ < 1`
(Jacobi's triple product). -/
theorem hasSum_rr_theta_one {q : 𝕜} (hq0 : q ≠ 0) (hq : ‖q‖ < 1) :
    HasSum (fun n : ℤ ↦ (-1) ^ n * q ^ (n * (5 * n + 1) / 2))
      ((q ^ 2; q ^ 5)_∞ * (q ^ 3; q ^ 5)_∞ * (q ^ 5; q ^ 5)_∞) := by
  have h := hasSum_rr_theta_aux hq0 hq 3
  rw [show q ^ 5 / q ^ 3 = q ^ 2 by field_simp] at h
  convert h using 1
  · funext n; norm_num
  · ring

/-- `Σ_{n∈ℤ} (−1)ⁿq^{n(5n+3)/2} = (q; q⁵)_∞(q⁴; q⁵)_∞(q⁵; q⁵)_∞` for `0 < ‖q‖ < 1`
(Jacobi's triple product). -/
theorem hasSum_rr_theta_two {q : 𝕜} (hq0 : q ≠ 0) (hq : ‖q‖ < 1) :
    HasSum (fun n : ℤ ↦ (-1) ^ n * q ^ (n * (5 * n + 3) / 2))
      ((q; q ^ 5)_∞ * (q ^ 4; q ^ 5)_∞ * (q ^ 5; q ^ 5)_∞) := by
  have h := hasSum_rr_theta_aux hq0 hq 4
  rw [show q ^ 5 / q ^ 4 = q by field_simp] at h
  convert h using 1
  · funext n; norm_num
  · ring

end QSeries.Analytic
