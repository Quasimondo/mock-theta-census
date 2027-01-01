module

public import QSeries.Analytic.EulerExpansion
public import QSeries.Identities.JacobiTheta
import RogersRamanujan.NumberTheory.QTheory.Basic
import Mathlib.Tactic

/-!
# Cauchy's summation and Jacobi's triple product in a complete normed field

For `0 < ‖q‖ < 1` in a complete normed field `𝕜`:

* `hasSum_cauchy`: `Σ_{n≥0} q^{n(n+N)}/((q)ₙ(q)_{n+N}) = 1/(q)∞` for every `N ∈ ℕ` (the Durfee
  rectangle identity). The proof is that of `MockTheta.V152.cauchyQ`: multiply by `(q)∞`, expand
  `(q^{n+N+1})∞` by Euler and sum by antidiagonals, which vanish by the finite `q`-binomial
  theorem; the double series converges absolutely.
* `hasSum_jacobi_triple`: `Σ_{n∈ℤ} (−1)ⁿq^{n(n−1)/2}tⁿ = (q;q)∞(t;q)∞(q/t;q)∞` for `t ≠ 0`:
  the product of Euler's two series for `(t;q)∞` and `(q/t;q)∞`, regrouped by `n = k − l`, has
  the coefficients given by Cauchy's summation.
-/

@[expose] public section

namespace QSeries.Analytic

open Filter Topology Finset QSeries.Identities

variable {𝕜 : Type*} [NormedField 𝕜] [CompleteSpace 𝕜] {q : 𝕜}

/-- The double series `Σ_{n,k} (−1)ᵏq^{n²+nN+k(k+1)/2+kn+kN}/((q)ₙ(q)ₖ)`. -/
noncomputable def cauchyT (q : 𝕜) (N : ℕ) (x : ℕ × ℕ) : 𝕜 :=
  (-1) ^ x.2 * q ^ (x.1 ^ 2 + x.1 * N + (x.2 + 1).choose 2 + x.2 * x.1 + x.2 * N) /
    (qPochhammer q q x.1 * qPochhammer q q x.2)

omit [CompleteSpace 𝕜] in
lemma summable_norm_cauchyT (hq0 : q ≠ 0) (hq : ‖q‖ < 1) (N : ℕ) :
    Summable fun x ↦ ‖cauchyT q N x‖ := by
  have hr := norm_pos_iff.mpr hq0
  have hδ := qPochhammerInf_norm_pos hq
  have hs := ((summable_pow_choose_two_mul_pow hr hq 1).div_const (qPochhammerInf ‖q‖ ‖q‖)
    ).mul_of_nonneg ((summable_pow_choose_two_mul_pow hr hq 1).div_const
      (qPochhammerInf ‖q‖ ‖q‖)) (fun _ ↦ by positivity) (fun _ ↦ by positivity)
  simp only [one_pow, mul_one] at hs
  refine hs.of_nonneg_of_le (fun _ ↦ norm_nonneg _) fun x ↦ ?_
  have h1 := qPochhammerInf_norm_le_norm_qPochhammer hq x.1
  have h2 := qPochhammerInf_norm_le_norm_qPochhammer hq x.2
  rw [cauchyT, norm_div, norm_mul, norm_mul, norm_pow, norm_neg, norm_one, one_pow, one_mul,
    norm_pow, div_mul_div_comm]
  refine div_le_div₀ (by positivity) ?_ (by positivity) (mul_le_mul h1 h2 hδ.le (by positivity))
  rw [← pow_add]
  refine pow_le_pow_of_le_one (norm_nonneg _) hq.le ?_
  have : x.1.choose 2 ≤ x.1 ^ 2 := (Nat.choose_le_pow _ _).trans (by simp)
  have : x.2.choose 2 ≤ (x.2 + 1).choose 2 := Nat.choose_le_choose 2 (by omega)
  omega

/-- The rows: `Σ_k cauchyT(n, k) = q^{n²+nN}(q)∞/((q)ₙ(q)_{n+N})`. -/
lemma hasSum_cauchyT_row (hq : ‖q‖ < 1) (N n : ℕ) :
    HasSum (fun k ↦ cauchyT q N (n, k)) (q ^ (n ^ 2 + n * N) *
      qPochhammerInf q q / (qPochhammer q q n * qPochhammer q q (n + N))) := by
  have h := (hasSum_qPochhammerInf_euler' hq (q ^ (n + N + 1))).mul_left
    (q ^ (n ^ 2 + n * N) / qPochhammer q q n)
  have hI := qPochhammerInf_eq_qPochhammer_mul q hq (n + N)
  rw [show q * q ^ (n + N) = q ^ (n + N + 1) by ring] at hI
  have hP := qPochhammer_self_ne_zero hq
  convert h using 1
  · funext k
    simp only [cauchyT, eulerCoeff]
    rw [← pow_mul, choose_two_succ',
      show n ^ 2 + n * N + (k.choose 2 + k) + k * n + k * N =
        (n ^ 2 + n * N) + ((n + N + 1) * k + k.choose 2) by ring, pow_add, pow_add]
    have := hP n
    have := hP k
    field_simp
    ring
  · rw [hI]
    have := hP n
    have := hP (n + N)
    field_simp

omit [CompleteSpace 𝕜] in
/-- The antidiagonals: `Σ_{n+k=m} cauchyT(n, k) = [m = 0]`. -/
lemma sum_cauchyT_antidiag (hq0 : q ≠ 0) (hq : ‖q‖ < 1) (N m : ℕ) :
    ∑ x ∈ antidiagonal m, cauchyT q N x = if m = 0 then 1 else 0 := by
  have hP := qPochhammer_self_ne_zero hq
  rcases m with _ | m
  · simp [cauchyT, qPochhammer]
  rw [ite_eq_right_of_eq_false _ _ (eq_false (by omega)), ← Finset.Nat.sum_antidiagonal_swap,
    Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun i j ↦ cauchyT q N (Prod.swap (i, j)))]
  set a : 𝕜 := q ^ (-(m : ℤ)) with ha
  have hb := qPochhammer_eq_sum_qChoose (q := q) (a := a) (n := m + 1)
  rw [qPochhammer_succ', show a * q ^ m = 1 by
    rw [ha, ← zpow_natCast, ← zpow_add₀ hq0]; simp, sub_self, mul_zero] at hb
  have key : ∀ k ∈ range (m + 1 + 1), cauchyT q N (Prod.swap (k, m + 1 - k)) =
      q ^ ((m + 1) ^ 2 + (m + 1) * N) / qPochhammer q q (m + 1) *
        (qChoose q (m + 1) k * (-a) ^ k * q ^ k.choose 2) := by
    intro k hk
    rw [mem_range] at hk
    have hQ := qChoose_mul_qPochhammer_mul_qPochhammer (q := q) (show k ≤ m + 1 by omega)
    simp only [Prod.swap, cauchyT]
    have hA : (-a) ^ k = (-1) ^ k * q ^ (-(m : ℤ) * k) := by
      rw [neg_pow a k, ha, ← zpow_natCast (q ^ (-(m : ℤ))) k, ← zpow_mul]
    have hZ : ∀ e : ℕ, q ^ e = q ^ (e : ℤ) := fun e ↦ (zpow_natCast _ _).symm
    rw [← hQ, hA, hZ, hZ ((m + 1) ^ 2 + (m + 1) * N), hZ (k.choose 2)]
    have hE : (((m + 1 - k) ^ 2 + (m + 1 - k) * N + (k + 1).choose 2 + k * (m + 1 - k) +
        k * N : ℕ) : ℤ) = (((m + 1) ^ 2 + (m + 1) * N : ℕ) : ℤ) + (-(m : ℤ) * k) +
          ((k.choose 2 : ℕ) : ℤ) := by
      rw [choose_two_succ']
      obtain ⟨j, hj⟩ : ∃ j, j = m + 1 - k := ⟨_, rfl⟩
      have hm : (m : ℤ) = k + j - 1 := by omega
      rw [← hj]
      push_cast
      rw [hm]; ring
    have hc : qChoose q (m + 1) k ≠ 0 := fun h ↦
      hP (m + 1) (by rw [← hQ, h]; ring)
    have := hP k
    have := hP (m + 1 - k)
    rw [hE, zpow_add₀ hq0, zpow_add₀ hq0]
    field_simp [hc]
  rw [sum_congr rfl key, ← mul_sum, ← hb, mul_zero]

/-- **Cauchy's summation**: `Σ_{n≥0} q^{n(n+N)}/((q)ₙ(q)_{n+N}) = 1/(q)∞` for `0 < ‖q‖ < 1`. -/
theorem hasSum_cauchy (hq0 : q ≠ 0) (hq : ‖q‖ < 1) (N : ℕ) :
    HasSum (fun n : ℕ ↦ q ^ (n ^ 2 + n * N) / (qPochhammer q q n * qPochhammer q q (n + N)))
      (qPochhammerInf q q)⁻¹ := by
  have hS := (summable_norm_cauchyT hq0 hq N).of_norm.hasSum
  have hsig :=
    ((Finset.HasAntidiagonal.sigmaAntidiagonalEquivProd (A := ℕ)).hasSum_iff.mpr hS).sigma
    fun m ↦ (hasSum_fintype _).congr_fun fun _ ↦ rfl
  have h1 : (∑' x, cauchyT q N x) = 1 := by
    refine hsig.unique ?_
    convert hasSum_ite_eq (0 : ℕ) (1 : 𝕜) using 1
    funext m
    rw [← sum_cauchyT_antidiag hq0 hq N m]
    exact Finset.sum_coe_sort _ _
  have hr := hS.prod_fiberwise fun n ↦ hasSum_cauchyT_row hq N n
  rw [h1] at hr
  have hne : qPochhammerInf q q ≠ 0 := qPochhammerInf_ne_zero q hq fun i h ↦
    qPochhammer_self_ne_zero hq (i + 1) (by
      rw [qPochhammer, prod_range_succ, h, sub_self, mul_zero])
  convert hr.mul_left (qPochhammerInf q q)⁻¹ using 1
  · funext n
    have := qPochhammer_self_ne_zero hq n
    have := qPochhammer_self_ne_zero hq (n + N)
    field_simp
  · rw [mul_one]

lemma add_choose_two' (a b : ℕ) : (a + b).choose 2 = a.choose 2 + b.choose 2 + a * b := by
  induction b with
  | zero => simp
  | succ b ih => rw [← add_assoc, choose_two_succ', ih, choose_two_succ']; ring

/-- `ℤ × ℕ ≃ ℕ × ℕ`, `(n, m) ↦ (n + m, m)` for `n ≥ 0` and `(m, m − n)` for `n < 0`: the pairs
`(k, l)` with `k − l = n`. -/
def diffEquiv : ℤ × ℕ ≃ ℕ × ℕ where
  toFun p := if 0 ≤ p.1 then (p.1.toNat + p.2, p.2) else (p.2, p.2 + (-p.1).toNat)
  invFun x := ((x.1 : ℤ) - x.2, min x.1 x.2)
  left_inv p := by
    rcases p with ⟨n, m⟩
    by_cases h : 0 ≤ n
    · simp only [h, ↓reduceIte, Prod.mk.injEq]; omega
    · simp only [h, ↓reduceIte, Prod.mk.injEq]; omega
  right_inv x := by
    rcases x with ⟨k, l⟩
    by_cases h : l ≤ k
    · simp only [show (0 : ℤ) ≤ (k : ℤ) - l by omega, ↓reduceIte, Prod.mk.injEq]; omega
    · simp only [show ¬((0 : ℤ) ≤ (k : ℤ) - l) by omega, ↓reduceIte, Prod.mk.injEq]; omega

/-- **Jacobi's triple product**: for `0 < ‖q‖ < 1` and `t ≠ 0`,
`Σ_{n∈ℤ} (−1)ⁿq^{n(n−1)/2}tⁿ = (q;q)∞(t;q)∞(q/t;q)∞`, and the series converges absolutely. -/
theorem hasSum_jacobi_triple (hq0 : q ≠ 0) (hq : ‖q‖ < 1) {t : 𝕜} (ht : t ≠ 0) :
    HasSum (fun n : ℤ ↦ (-1) ^ n * q ^ zChoose2 n * t ^ n)
      (qPochhammerInf q q * qPochhammerInf t q * qPochhammerInf (q / t) q) := by
  have hr := norm_pos_iff.mpr hq0
  have hP := qPochhammer_self_ne_zero hq
  have hne : qPochhammerInf q q ≠ 0 := qPochhammerInf_ne_zero q hq fun i h ↦
    hP (i + 1) (by rw [qPochhammer, prod_range_succ, h, sub_self, mul_zero])
  set a : ℕ → 𝕜 := fun k ↦ eulerCoeff q k * t ^ k
  set b : ℕ → 𝕜 := fun l ↦ eulerCoeff q l * (q / t) ^ l
  have hna : Summable fun k ↦ ‖a k‖ :=
    ((summable_pow_choose_two_mul_pow hr hq ‖t‖).div_const _).of_nonneg_of_le
      (fun _ ↦ norm_nonneg _) fun k ↦ norm_eulerCoeff_mul_le hq le_rfl k
  have hnb : Summable fun l ↦ ‖b l‖ :=
    ((summable_pow_choose_two_mul_pow hr hq ‖q / t‖).div_const _).of_nonneg_of_le
      (fun _ ↦ norm_nonneg _) fun l ↦ norm_eulerCoeff_mul_le hq le_rfl l
  have hab : Summable fun x : ℕ × ℕ ↦ ‖a x.1 * b x.2‖ :=
    (hna.mul_of_nonneg hnb (fun _ ↦ norm_nonneg _) fun _ ↦ norm_nonneg _).congr
      fun x ↦ (norm_mul _ _).symm
  have hprod := (hasSum_qPochhammerInf_euler hq0 hq t).mul
    (hasSum_qPochhammerInf_euler hq0 hq (q / t)) hab.of_norm
  rw [← diffEquiv.hasSum_iff] at hprod
  have hsum := hab.of_norm.comp_injective diffEquiv.injective
  -- the rows
  have hrow : ∀ n : ℤ, HasSum (fun m ↦ ((fun x : ℕ × ℕ ↦ a x.1 * b x.2) ∘ diffEquiv) (n, m))
      ((-1) ^ n * q ^ zChoose2 n * t ^ n * (qPochhammerInf q q)⁻¹) := by
    intro n
    obtain ⟨N, rfl⟩ | ⟨M, hM, rfl⟩ : (∃ N : ℕ, n = N) ∨ ∃ M : ℕ, 0 < M ∧ n = -M := by
      rcases le_or_gt 0 n with h | h
      · exact Or.inl ⟨n.toNat, by omega⟩
      · exact Or.inr ⟨(-n).toNat, by omega, by omega⟩
    · convert (hasSum_cauchy hq0 hq N).mul_left ((-1) ^ N * q ^ N.choose 2 * t ^ N) using 1
      · funext m
        simp only [Function.comp_apply, diffEquiv, Equiv.coe_fn_mk, Nat.cast_nonneg, ↓reduceIte,
          Int.toNat_natCast, a, b, eulerCoeff]
        have hE : q ^ (N + m).choose 2 * q ^ m.choose 2 * q ^ m =
            q ^ N.choose 2 * q ^ (m ^ 2 + m * N) := by
          rw [← pow_add, ← pow_add, ← pow_add, add_choose_two', ← add_two_mul_choose_two m]
          ring_nf
        have hs : ((-1 : 𝕜) ^ (N + m)) * (-1) ^ m = (-1) ^ N := by
          rw [pow_add, mul_assoc, ← pow_add, ← two_mul, pow_mul]; simp
        rw [add_comm m N] at *
        have := hP (N + m)
        have := hP m
        rw [div_pow]
        field_simp
        linear_combination (t ^ N * t ^ m) * (q ^ (N + m).choose 2 * q ^ m.choose 2 * q ^ m) *
          hs + (t ^ N * t ^ m * (-1) ^ N) * hE
      · rw [zpow_natCast, zpow_natCast, zChoose2_natCast, zpow_natCast]
    · convert (hasSum_cauchy hq0 hq M).mul_left ((-1) ^ M * q ^ (M + M.choose 2) * (t ^ M)⁻¹)
        using 1
      · funext m
        have hM' : ¬((0 : ℤ) ≤ -(M : ℤ)) := by omega
        simp only [Function.comp_apply, diffEquiv, Equiv.coe_fn_mk, hM', ↓reduceIte, neg_neg,
          Int.toNat_natCast, a, b, eulerCoeff]
        have hE : q ^ m.choose 2 * q ^ (m + M).choose 2 * q ^ (m + M) =
            q ^ (M + M.choose 2) * q ^ (m ^ 2 + m * M) := by
          rw [← pow_add, ← pow_add, ← pow_add, add_choose_two', ← add_two_mul_choose_two m]
          ring_nf
        have hs : ((-1 : 𝕜) ^ m) * (-1) ^ (m + M) = (-1) ^ M := by
          rw [pow_add, ← mul_assoc, ← pow_add, ← two_mul, pow_mul]; simp
        have := hP (m + M)
        have := hP m
        rw [div_pow, pow_add t m M]
        field_simp
        linear_combination (q ^ m.choose 2 * q ^ (m + M).choose 2 * q ^ (m + M)) * hs +
          ((-1) ^ M) * hE
      · rw [zpow_neg, zpow_natCast, zpow_neg, zpow_natCast, zChoose2_neg_natCast,
          show (M : ℤ) + ((M.choose 2 : ℕ) : ℤ) = ((M + M.choose 2 : ℕ) : ℤ) by push_cast; ring,
          zpow_natCast, show ((-1 : 𝕜) ^ M)⁻¹ = (-1) ^ M by rw [← inv_pow, inv_neg, inv_one]]
  have h := (hprod.prod_fiberwise hrow).mul_left (qPochhammerInf q q)
  convert h using 1
  · funext n
    field_simp
  · ring

end QSeries.Analytic
