module

public import QSeries.Analytic.JacobiTripleProduct
public import QSeries.Analytic.ThetaOddRoot
public import QSeries.Identities.QPochhammerSplit
import Mathlib.Tactic

/-!
# Interchanging Euler's two expansions, and `θ₄ = (q; q)_∞/(−q; q)_∞`

For `‖p‖, ‖r‖, ‖x‖ < 1` and `‖t‖ ≤ 1` in a complete normed field, the double series

  `Σ_{i,k} xⁱ/(p; p)_i · (−1)ᵏ r^{k(k−1)/2} yᵏ/(r; r)_k · t^{ik}`

converges absolutely. Summing over `k` first (Euler's expansion of `(yt^i; r)_∞`) and over `i`
first (Euler's expansion of `1/(xt^k; p)_∞`) gives

  `Σ_i xⁱ (ytⁱ; r)_∞/(p; p)_i = Σ_k (−1)ᵏ r^{k(k−1)/2} yᵏ/((r; r)_k (xtᵏ; p)_∞)`

(`exists_hasSum_euler_swap`). This is the rearrangement behind Watson's proofs of the relations
between the fifth-order mock theta functions (G. N. Watson, *The mock theta functions (2)*, Proc.
London Math. Soc. 42 (1937); G. E. Andrews, B. C. Berndt, *Ramanujan's Lost Notebook, Part V*,
Chapter 3).

Also:

* `qPochhammerInf_split_sq`, `qPochhammerInf_mul_neg_sq`: `(a; q)_∞ = (a; q²)_∞(aq; q²)_∞` and
  `(a; q)_∞(−a; q)_∞ = (a²; q²)_∞` for `‖q‖ < 1` (the non-archimedean versions are in
  `QSeries/Identities/QPochhammerSplit.lean`);
* `qPochhammerInf_self_ne_zero`, `qPochhammerInf_neg_self_ne_zero`,
  `qPochhammerInf_mul_pow_ne_zero`: `(q; q)_∞ ≠ 0`, `(−q; q)_∞ ≠ 0`, and `(aqⁿ; q)_∞ ≠ 0` if
  `(a; q)_∞ ≠ 0`;
* `theta4_eq_qPochhammerInf_div` (Gauss): `1 + 2Σ_{n≥1}(−1)ⁿq^{n²} = (q; q)_∞/(−q; q)_∞` over
  `ℂ`, from Jacobi's triple product.
-/

@[expose] public section

namespace QSeries.Analytic

open Filter Topology Finset QSeries.Identities
open scoped QTheory

variable {𝕜 : Type*} [NormedField 𝕜] [CompleteSpace 𝕜]

omit [CompleteSpace 𝕜] in
lemma norm_sq_lt_one {q : 𝕜} (hq : ‖q‖ < 1) : ‖q ^ 2‖ < 1 := by
  rw [norm_pow]; exact pow_lt_one₀ (norm_nonneg q) hq two_ne_zero

/-! ### Products -/

/-- `(a; q)_∞ = (a; q²)_∞ (aq; q²)_∞` for `‖q‖ < 1`. -/
theorem qPochhammerInf_split_sq (a : 𝕜) {q : 𝕜} (hq : ‖q‖ < 1) :
    (a; q)_∞ = (a; q ^ 2)_∞ * (a * q; q ^ 2)_∞ := by
  have hq2 := norm_sq_lt_one hq
  have h1 := (tendsto_qPochhammer_qPochhammerInf a hq).comp
    (tendsto_id.const_mul_atTop' (by norm_num : 0 < 2))
  have h2 := (tendsto_qPochhammer_qPochhammerInf a hq2).mul
    (tendsto_qPochhammer_qPochhammerInf (a * q) hq2)
  refine tendsto_nhds_unique h1 (h2.congr fun n ↦ ?_)
  simp [qPochhammer_two_mul]

/-- `(a; q)_∞ (−a; q)_∞ = (a²; q²)_∞` for `‖q‖ < 1`. -/
theorem qPochhammerInf_mul_neg_sq (a : 𝕜) {q : 𝕜} (hq : ‖q‖ < 1) :
    (a; q)_∞ * (-a; q)_∞ = (a ^ 2; q ^ 2)_∞ := by
  have h1 := (tendsto_qPochhammer_qPochhammerInf a hq).mul
    (tendsto_qPochhammer_qPochhammerInf (-a) hq)
  exact tendsto_nhds_unique (h1.congr fun n ↦ qPochhammer_mul_neg a q n)
    (tendsto_qPochhammer_qPochhammerInf _ (norm_sq_lt_one hq))

/-- `(q; q)_∞ ≠ 0` for `‖q‖ < 1`. -/
theorem qPochhammerInf_self_ne_zero {q : 𝕜} (hq : ‖q‖ < 1) : (q; q)_∞ ≠ 0 :=
  qPochhammerInf_ne_zero q hq fun i h ↦ by
    have h1 : ‖q * q ^ i‖ < 1 := by
      rw [← pow_succ', norm_pow]; exact pow_lt_one₀ (norm_nonneg q) hq (by omega)
    rw [h, norm_one] at h1
    exact lt_irrefl _ h1

/-- `(−q; q)_∞ ≠ 0` for `‖q‖ < 1`. -/
theorem qPochhammerInf_neg_self_ne_zero {q : 𝕜} (hq : ‖q‖ < 1) : (-q; q)_∞ ≠ 0 :=
  qPochhammerInf_ne_zero (-q) hq fun i h ↦ by
    have h1 : ‖-q * q ^ i‖ < 1 := by
      rw [neg_mul, norm_neg, ← pow_succ', norm_pow]
      exact pow_lt_one₀ (norm_nonneg q) hq (by omega)
    rw [h, norm_one] at h1
    exact lt_irrefl _ h1

/-- `(aqⁿ; q)_∞ ≠ 0` if `(a; q)_∞ ≠ 0`. -/
theorem qPochhammerInf_mul_pow_ne_zero {a q : 𝕜} (hq : ‖q‖ < 1) (h : (a; q)_∞ ≠ 0) (n : ℕ) :
    (a * q ^ n; q)_∞ ≠ 0 := by
  rw [qPochhammerInf_eq_qPochhammer_mul a hq n] at h
  exact right_ne_zero_of_mul h

/-! ### The double series -/

/-- `Σ_k ρ^{k(k−1)/2}Rᵏ < ∞` for `0 ≤ ρ < 1`. -/
lemma summable_pow_choose_two_mul_pow_of_nonneg {ρ : ℝ} (hρ0 : 0 ≤ ρ) (hρ : ρ < 1) (R : ℝ) :
    Summable fun k : ℕ ↦ ρ ^ k.choose 2 * R ^ k := by
  rcases hρ0.eq_or_lt with rfl | h
  · refine summable_of_ne_finset_zero (s := range 2) fun k hk ↦ ?_
    rw [mem_range, not_lt] at hk
    rw [zero_pow (Nat.choose_pos hk).ne', zero_mul]
  · exact summable_pow_choose_two_mul_pow h hρ R

/-- **Interchanging Euler's two expansions**: for `‖p‖, ‖r‖, ‖x‖ < 1` and `‖t‖ ≤ 1`,
`Σ_i xⁱ (ytⁱ; r)_∞/(p; p)_i = Σ_k (−1)ᵏ r^{k(k−1)/2} yᵏ/((r; r)_k (xtᵏ; p)_∞)`; both series
converge. -/
theorem exists_hasSum_euler_swap {p r x t : 𝕜} (hp : ‖p‖ < 1) (hr : ‖r‖ < 1) (hx : ‖x‖ < 1)
    (ht : ‖t‖ ≤ 1) (y : 𝕜) :
    ∃ S : 𝕜, HasSum (fun i : ℕ ↦ x ^ i / (p; p)_i * (y * t ^ i; r)_∞) S ∧
      HasSum (fun k : ℕ ↦ eulerCoeff r k * y ^ k * ((x * t ^ k; p)_∞)⁻¹) S := by
  let T : ℕ × ℕ → 𝕜 := fun z ↦ x ^ z.1 / (p; p)_z.1 * (eulerCoeff r z.2 * (y * t ^ z.1) ^ z.2)
  have hδp := qPochhammerInf_norm_pos hp
  have hδr := qPochhammerInf_norm_pos hr
  have hs : Summable fun z : ℕ × ℕ ↦ ‖T z‖ := by
    have h1 : Summable fun i : ℕ ↦ ‖x‖ ^ i / qPochhammerInf ‖p‖ ‖p‖ :=
      (summable_geometric_of_lt_one (norm_nonneg x) hx).div_const _
    have h2 : Summable fun k : ℕ ↦ ‖r‖ ^ k.choose 2 * ‖y‖ ^ k / qPochhammerInf ‖r‖ ‖r‖ :=
      (summable_pow_choose_two_mul_pow_of_nonneg (norm_nonneg r) hr ‖y‖).div_const _
    refine (h1.mul_of_nonneg h2 (fun _ ↦ div_nonneg (by positivity) hδp.le)
      fun _ ↦ div_nonneg (by positivity) hδr.le).of_nonneg_of_le (fun _ ↦ norm_nonneg _)
      fun z ↦ ?_
    change ‖x ^ z.1 / (p; p)_z.1 * (eulerCoeff r z.2 * (y * t ^ z.1) ^ z.2)‖ ≤ _
    rw [norm_mul]
    refine mul_le_mul (norm_pow_div_qPochhammer_le hp le_rfl z.1)
      (norm_eulerCoeff_mul_le hr ?_ z.2) (norm_nonneg _) (div_nonneg (by positivity) hδp.le)
    rw [norm_mul, norm_pow]
    exact mul_le_of_le_one_right (norm_nonneg y) (pow_le_one₀ (norm_nonneg t) ht)
  have hsT : Summable T := hs.of_norm
  refine ⟨∑' z, T z, hsT.hasSum.prod_fiberwise fun i ↦ ?_, ?_⟩
  · exact (hasSum_qPochhammerInf_euler' hr (y * t ^ i)).mul_left _
  · have h := (Equiv.prodComm ℕ ℕ).hasSum_iff.mpr hsT.hasSum
    refine h.prod_fiberwise fun k ↦ ?_
    have hk : ‖x * t ^ k‖ < 1 := by
      rw [norm_mul, norm_pow]
      exact (mul_le_of_le_one_right (norm_nonneg x) (pow_le_one₀ (norm_nonneg t) ht)).trans_lt hx
    refine ((hasSum_inv_qPochhammerInf hp hk).mul_left (eulerCoeff r k * y ^ k)).congr_fun
      fun i ↦ ?_
    change x ^ i / (p; p)_i * (eulerCoeff r k * (y * t ^ i) ^ k) = _
    rw [mul_pow, mul_pow, ← pow_mul, ← pow_mul, mul_comm i k]
    ring

/-! ### `θ₄` as a product -/

/-- **Gauss**: `θ₄(q) = 1 + 2Σ_{n≥1}(−1)ⁿq^{n²} = (q; q)_∞/(−q; q)_∞` for `|q| < 1`. -/
theorem theta4_eq_qPochhammerInf_div {q : ℂ} (hq : ‖q‖ < 1) :
    1 + 2 * ∑' n : ℕ, (-1 : ℂ) ^ (n + 1) * q ^ ((n + 1) ^ 2) = (q; q)_∞ / (-q; q)_∞ := by
  have hq2 := norm_sq_lt_one hq
  have hC := qPochhammerInf_neg_self_ne_zero hq
  have hB := qPochhammerInf_self_ne_zero hq2
  have e1 := qPochhammerInf_split_sq q hq
  rw [← pow_two] at e1
  have e2 := qPochhammerInf_mul_neg_sq q hq
  rcases eq_or_ne q 0 with rfl | hq0
  · have h0 : ((0 : ℂ); 0)_∞ = 1 := by
      rw [qPochhammerInf_eq_tprod _ hq]; simp
    simp [h0]
  rw [theta4_nat_eq_tsum_int hq]
  have h := hasSum_jacobi_triple (pow_ne_zero 2 hq0) hq2 (t := q) hq0
  rw [show q ^ 2 / q = q by field_simp] at h
  have h' : HasSum (fun k : ℤ ↦ (-1 : ℂ) ^ k.natAbs * q ^ (k.natAbs ^ 2))
      ((q ^ 2; q ^ 2)_∞ * (q; q ^ 2)_∞ * (q; q ^ 2)_∞) := by
    refine h.congr_fun fun k ↦ ?_
    have e := zChoose2_mul_two k
    rw [theta4_neg_one_pow_natAbs, mul_assoc, ← zpow_natCast q (k.natAbs ^ 2), Nat.cast_pow,
      Int.natCast_natAbs, sq_abs, ← zpow_natCast q 2, ← zpow_mul, ← zpow_add₀ hq0]
    congr 2
    linear_combination -e
  rw [h'.tsum_eq, eq_div_iff hC]
  have hAC : (q; q ^ 2)_∞ * (-q; q)_∞ = 1 :=
    mul_right_cancel₀ hB (by linear_combination (-(-q; q)_∞) * e1 + e2)
  linear_combination ((q ^ 2; q ^ 2)_∞ * (q; q ^ 2)_∞) * hAC - e1

end QSeries.Analytic
