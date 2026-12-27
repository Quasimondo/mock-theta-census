module

public import QSeries.Analytic.JacobiTripleProduct
public import QSeries.AppellLerch.ThetaCube
import Mathlib.Tactic

/-!
# The quintuple product identity over `ℂ`

For `0 < ‖q‖ < 1` and `z ≠ 0`:

  `Σ_{n∈ℤ} q^{n(3n+1)/2}(z^{3n} − z^{−3n−1}) = (q; q)∞(zq; q)∞(z⁻¹; q)∞(z²q; q²)∞(q/z²; q²)∞`

(`hasSum_quintuple_an`). The proof is that of `QSeries.Identities.hasSum_quintuple` (the formal
version), carried out with absolutely convergent series: multiply the two theta series
`Σ (−1)ᵐq^{m(m+1)/2}zᵐ = (q; q)∞(zq; q)∞(z⁻¹; q)∞` and `Σ (−1)ⁿq^{n²}z^{2n} =
(q²; q²)∞(z²q; q²)∞(q/z²; q²)∞` (both from `hasSum_jacobi_triple`), collect the coefficient of
`z^N`, and evaluate it by Euler's pentagonal number theorem for `q²` (`hasSum_pent`, from
`jTheta_cube_self`): `q^{k(3k+1)/2}(q²; q²)∞` for `N = 3k`, `−q^{k(3k−1)/2}(q²; q²)∞` for
`N = 3k − 1`, `0` for `N = 3k + 1`. All exponents are integers (`zpow`).
-/

@[expose] public section

open Filter Topology Finset Function QSeries.Identities QSeries.Analytic QSeries.AppellLerch
open scoped QTheory

noncomputable section

namespace QSeries.Analytic.Quintuple

/-- `j(3j − 1)/2` on `ℤ`. -/
def zP (j : ℤ) : ℤ := j * (3 * j - 1) / 2

lemma zP_mul_two (j : ℤ) : zP j * 2 = j * (3 * j - 1) := by
  have h : (2 : ℤ) ∣ j * (3 * j - 1) := by
    obtain ⟨r, hr⟩ := Int.even_mul_succ_self (j - 1)
    exact ⟨r + j ^ 2, by linear_combination hr⟩
  exact Int.ediv_mul_cancel h

lemma zpow_pow_nat (q : ℂ) (a : ℕ) (k : ℤ) : (q ^ a) ^ k = q ^ ((a : ℤ) * k) := by
  rw [← zpow_natCast, ← zpow_mul]

lemma neg_one_zpow_of_even {a b : ℤ} (h : Even (a - b)) : (-1 : ℂ) ^ a = (-1) ^ b := by
  rw [show a = b + (a - b) by ring, zpow_add₀ (by norm_num), h.neg_one_zpow, mul_one]

lemma two_cancel {x y : ℤ} (h : x * 2 = y * 2) : x = y := by omega

/-- Euler's pentagonal number theorem: `Σ_{j∈ℤ} (−1)ʲq^{j(3j−1)/2} = (q; q)∞`. -/
theorem hasSum_pent {q : ℂ} (hq0 : q ≠ 0) (hq : ‖q‖ < 1) :
    HasSum (fun j : ℤ ↦ (-1 : ℂ) ^ j * q ^ zP j) (q; q)_∞ := by
  have h := hasSum_jTheta (q := q ^ 3) (z := q) (pow_ne_zero 3 hq0) (norm_cube_lt_one hq) hq0
  rw [jTheta_cube_self hq0 hq] at h
  refine h.congr_fun fun n ↦ ?_
  rw [zpow_pow_nat, mul_assoc, ← zpow_add₀ hq0]
  congr 2
  apply two_cancel
  push_cast
  linear_combination zP_mul_two n - 3 * zChoose2_mul_two n

/-- The first theta series: `Σ_m (−1)ᵐq^{m(m+1)/2}zᵐ = (q; q)∞(zq; q)∞(z⁻¹; q)∞`. -/
theorem hasSum_thetaA {q : ℂ} (hq0 : q ≠ 0) (hq : ‖q‖ < 1) {z : ℂ} (hz : z ≠ 0) :
    HasSum (fun m : ℤ ↦ (-1 : ℂ) ^ m * q ^ zTri m * z ^ m)
      ((q; q)_∞ * (z * q; q)_∞ * (z⁻¹; q)_∞) := by
  have h := hasSum_jacobi_triple hq0 hq (t := z * q) (mul_ne_zero hz hq0)
  rw [show q / (z * q) = z⁻¹ by field_simp] at h
  refine h.congr_fun fun m ↦ ?_
  rw [mul_zpow, show (-1 : ℂ) ^ m * q ^ zChoose2 m * (z ^ m * q ^ m) =
    (-1) ^ m * (q ^ zChoose2 m * q ^ m) * z ^ m by ring, ← zpow_add₀ hq0]
  congr 3
  apply two_cancel
  linear_combination zTri_mul_two m - zChoose2_mul_two m

/-- The second theta series: `Σ_n (−1)ⁿq^{n²}z^{2n} = (q²; q²)∞(z²q; q²)∞(q/z²; q²)∞`. -/
theorem hasSum_thetaB {q : ℂ} (hq0 : q ≠ 0) (hq : ‖q‖ < 1) {z : ℂ} (hz : z ≠ 0) :
    HasSum (fun n : ℤ ↦ (-1 : ℂ) ^ n * q ^ (n ^ 2) * z ^ (2 * n))
      ((q ^ 2; q ^ 2)_∞ * (z ^ 2 * q; q ^ 2)_∞ * (q / z ^ 2; q ^ 2)_∞) := by
  have hq2 : ‖q ^ 2‖ < 1 := by rw [norm_pow]; exact pow_lt_one₀ (norm_nonneg _) hq (by norm_num)
  have h := hasSum_jacobi_triple (pow_ne_zero 2 hq0) hq2 (t := z ^ 2 * q)
    (mul_ne_zero (pow_ne_zero 2 hz) hq0)
  rw [show q ^ 2 / (z ^ 2 * q) = q / z ^ 2 by field_simp] at h
  refine h.congr_fun fun n ↦ ?_
  rw [mul_zpow, zpow_pow_nat, zpow_pow_nat z 2, show (-1 : ℂ) ^ n * q ^ ((2 : ℕ) * zChoose2 n) *
    (z ^ ((2 : ℕ) * n) * q ^ n) = (-1) ^ n * (q ^ ((2 : ℕ) * zChoose2 n) * q ^ n) *
      z ^ ((2 : ℕ) * n) by ring, ← zpow_add₀ hq0]
  push_cast
  congr 3
  apply two_cancel
  linear_combination -2 * zChoose2_mul_two n

/-- The coefficient series of `z^N`: `Σ_n (−1)^{N−n} q^{(N−2n)(N−2n+1)/2 + n²}`. -/
def F (q : ℂ) (N n : ℤ) : ℂ := (-1) ^ (N - n) * q ^ (zTri (N - 2 * n) + n ^ 2)

lemma term_eq {q z : ℂ} (hq0 : q ≠ 0) (hz : z ≠ 0) (N n : ℤ) :
    (-1 : ℂ) ^ (N - 2 * n) * q ^ zTri (N - 2 * n) * z ^ (N - 2 * n) *
      ((-1 : ℂ) ^ n * q ^ (n ^ 2) * z ^ (2 * n)) = z ^ N * F q N n := by
  have e1 : (-1 : ℂ) ^ (N - n) = (-1) ^ (N - 2 * n) * (-1) ^ n := by
    rw [← zpow_add₀ (by norm_num)]; congr 1; ring
  have e2 : z ^ N = z ^ (N - 2 * n) * z ^ (2 * n) := by
    rw [← zpow_add₀ hz]; congr 1; ring
  rw [F, e1, e2, zpow_add₀ hq0]
  ring

theorem hasSum_F_zero {q : ℂ} (hq0 : q ≠ 0) (hq : ‖q‖ < 1) (k : ℤ) :
    HasSum (F q (3 * k)) (q ^ zP (-k) * (q ^ 2; q ^ 2)_∞) := by
  have hq2 : ‖q ^ 2‖ < 1 := by rw [norm_pow]; exact pow_lt_one₀ (norm_nonneg _) hq (by norm_num)
  have h := ((Equiv.subRight k).hasSum_iff.2 (hasSum_pent (pow_ne_zero 2 hq0) hq2)).mul_left
    (q ^ zP (-k))
  refine h.congr_fun fun n ↦ ?_
  simp only [comp_apply, Equiv.subRight_apply]
  have hs : (-1 : ℂ) ^ (3 * k - n) = (-1) ^ (n - k) :=
    neg_one_zpow_of_even ⟨2 * k - n, by ring⟩
  have he : zTri (3 * k - 2 * n) + n ^ 2 = zP (-k) + 2 * zP (n - k) := by
    apply two_cancel
    linear_combination zTri_mul_two (3 * k - 2 * n) - zP_mul_two (-k) - 2 * zP_mul_two (n - k)
  rw [F, hs, he, zpow_add₀ hq0, zpow_pow_nat]
  push_cast
  ring

theorem hasSum_F_two {q : ℂ} (hq0 : q ≠ 0) (hq : ‖q‖ < 1) (k : ℤ) :
    HasSum (F q (3 * k - 1)) (-(q ^ zP k * (q ^ 2; q ^ 2)_∞)) := by
  have hq2 : ‖q ^ 2‖ < 1 := by rw [norm_pow]; exact pow_lt_one₀ (norm_nonneg _) hq (by norm_num)
  have h := (((Equiv.subLeft k).hasSum_iff.2 (hasSum_pent (pow_ne_zero 2 hq0) hq2)).mul_left
    (q ^ zP k)).neg
  refine h.congr_fun fun n ↦ ?_
  simp only [comp_apply, Equiv.subLeft_apply]
  have hs : (-1 : ℂ) ^ (3 * k - 1 - n) = -(-1) ^ (k - n) := by
    rw [neg_one_zpow_of_even (b := k - n + 1) ⟨k - 1, by ring⟩, zpow_add₀ (by norm_num)]
    simp
  have he : zTri (3 * k - 1 - 2 * n) + n ^ 2 = zP k + 2 * zP (k - n) := by
    apply two_cancel
    linear_combination zTri_mul_two (3 * k - 1 - 2 * n) - zP_mul_two k - 2 * zP_mul_two (k - n)
  rw [F, hs, he, zpow_add₀ hq0, zpow_pow_nat]
  push_cast
  ring

theorem hasSum_F_one {q : ℂ} (k : ℤ) (hs : Summable (F q (3 * k + 1))) :
    HasSum (F q (3 * k + 1)) 0 := by
  have hι : ∀ n, F q (3 * k + 1) (2 * k + 1 - n) = -F q (3 * k + 1) n := by
    intro n
    have hs1 : (-1 : ℂ) ^ (3 * k + 1 - (2 * k + 1 - n)) = -(-1) ^ (3 * k + 1 - n) := by
      rw [neg_one_zpow_of_even (b := 3 * k + 1 - n + 1) ⟨n - k - 1, by ring⟩,
        zpow_add₀ (by norm_num)]
      simp
    have he : zTri (3 * k + 1 - 2 * (2 * k + 1 - n)) + (2 * k + 1 - n) ^ 2 =
        zTri (3 * k + 1 - 2 * n) + n ^ 2 := by
      apply two_cancel
      linear_combination zTri_mul_two (3 * k + 1 - 2 * (2 * k + 1 - n)) -
        zTri_mul_two (3 * k + 1 - 2 * n)
    rw [F, F, hs1, he]
    ring
  set g : ℤ → ℂ := fun n ↦ F q (3 * k + 1) (n + (k + 1)) with hg
  have hgs : Summable g := hs.comp_injective (add_left_injective (k + 1))
  have h1 := (hgs.comp_injective Nat.cast_injective).hasSum
  have h2 : HasSum (fun j : ℕ ↦ g (-(j + 1))) (-∑' j : ℕ, (g ∘ Nat.cast) j) := by
    convert h1.neg using 1
    funext j
    simp only [hg, Function.comp_apply]
    rw [← hι]
    congr 1
    ring
  have h3 := h1.of_nat_of_neg_add_one h2
  rw [add_neg_cancel] at h3
  exact (Equiv.addRight (k + 1)).hasSum_iff.1 h3

/-- The coefficient of `z^N`, divided by `(q²; q²)∞`, times `z^N`. -/
def G (q z : ℂ) (N : ℤ) : ℂ :=
  if N % 3 = 0 then z ^ N * q ^ zP (-(N / 3))
  else if N % 3 = 2 then -(z ^ N * q ^ zP ((N + 1) / 3))
  else 0

theorem hasSum_G {q : ℂ} (hq0 : q ≠ 0) (hq : ‖q‖ < 1) {z : ℂ} (hz : z ≠ 0) :
    HasSum (fun N : ℤ ↦ G q z N * (q ^ 2; q ^ 2)_∞)
      (((q; q)_∞ * (z * q; q)_∞ * (z⁻¹; q)_∞) *
        ((q ^ 2; q ^ 2)_∞ * (z ^ 2 * q; q ^ 2)_∞ * (q / z ^ 2; q ^ 2)_∞)) := by
  have hA := hasSum_thetaA hq0 hq hz
  have hB := hasSum_thetaB hq0 hq hz
  have hAB := hA.mul hB (summable_mul_of_summable_norm (summable_norm_iff.mpr hA.summable)
    (summable_norm_iff.mpr hB.summable))
  let e : ℤ × ℤ ≃ ℤ × ℤ :=
    { toFun := fun p ↦ (p.1 - 2 * p.2, p.2)
      invFun := fun p ↦ (p.1 + 2 * p.2, p.2)
      left_inv := fun p ↦ by simp
      right_inv := fun p ↦ by simp }
  have hE := e.hasSum_iff.2 hAB
  refine hE.prod_fiberwise fun N ↦ ?_
  have ht : (fun n ↦ ((fun i : ℤ × ℤ ↦
      (-1 : ℂ) ^ i.1 * q ^ zTri i.1 * z ^ i.1 *
        ((-1 : ℂ) ^ i.2 * q ^ (i.2 ^ 2) * z ^ (2 * i.2))) ∘ e) (N, n)) =
      fun n ↦ z ^ N * F q N n := by
    funext n
    exact term_eq hq0 hz N n
  rw [ht]
  have hzs : Summable (F q N) := by
    have h0 := hE.summable.prod_factor N
    rw [ht] at h0
    have h1 := h0.mul_left (z ^ N)⁻¹
    convert h1 using 1
    funext n
    rw [← mul_assoc, inv_mul_cancel₀ (zpow_ne_zero _ hz), one_mul]
  obtain ⟨k, rfl | rfl | rfl⟩ : ∃ k, N = 3 * k ∨ N = 3 * k + 1 ∨ N = 3 * (k + 1) - 1 :=
    ⟨N / 3, by omega⟩
  · have hG : G q z (3 * k) = z ^ (3 * k) * q ^ zP (-k) := by
      rw [G, ite_eq_left (by omega), show 3 * k / 3 = k by omega]
    rw [hG, mul_assoc]
    exact (hasSum_F_zero hq0 hq k).mul_left _
  · have hG : G q z (3 * k + 1) = 0 := by
      rw [G, ite_eq_right (by omega), ite_eq_right (by omega)]
    rw [hG, zero_mul, ← mul_zero (z ^ (3 * k + 1))]
    exact (hasSum_F_one k hzs).mul_left _
  · have hG : G q z (3 * (k + 1) - 1) = -(z ^ (3 * (k + 1) - 1) * q ^ zP (k + 1)) := by
      rw [G, ite_eq_right (by omega), ite_eq_left (by omega),
        show (3 * (k + 1) - 1 + 1) / 3 = k + 1 by omega]
    rw [hG, neg_mul, mul_assoc, ← mul_neg]
    exact (hasSum_F_two hq0 hq (k + 1)).mul_left _

/-- **The quintuple product identity over `ℂ`**: for `0 < ‖q‖ < 1` and `z ≠ 0`,
`Σ_{n∈ℤ} q^{n(3n+1)/2}(z^{3n} − z^{−3n−1}) = (q; q)∞(zq; q)∞(z⁻¹; q)∞(z²q; q²)∞(q/z²; q²)∞`
(`zP (−n) = n(3n + 1)/2`). -/
theorem hasSum_quintuple_an {q : ℂ} (hq0 : q ≠ 0) (hq : ‖q‖ < 1) {z : ℂ} (hz : z ≠ 0) :
    HasSum (fun n : ℤ ↦ q ^ zP (-n) * (z ^ (3 * n) - z ^ (-3 * n - 1)))
      ((q; q)_∞ * (z * q; q)_∞ * (z⁻¹; q)_∞ * (z ^ 2 * q; q ^ 2)_∞ * (q / z ^ 2; q ^ 2)_∞) := by
  have h := hasSum_G hq0 hq hz
  set P : ℂ := (q ^ 2; q ^ 2)_∞ with hP
  have hq2 : ‖q ^ 2‖ < 1 := by rw [norm_pow]; exact pow_lt_one₀ (norm_nonneg _) hq (by norm_num)
  have hP0 : P ≠ 0 := qPochhammerInf_self_ne_zero hq2
  set g : ℤ → ℂ := fun N ↦ G q z N * P with hg
  let φ : ℤ ⊕ ℤ → ℤ := Sum.elim (fun n ↦ 3 * n) (fun n ↦ -3 * n - 1)
  have hφ : Injective φ := by
    rintro (a | a) (b | b) hab <;> simp only [φ, Sum.elim_inl, Sum.elim_inr] at hab
    · rw [show a = b by omega]
    · omega
    · omega
    · rw [show a = b by omega]
  have hoff : ∀ N ∉ Set.range φ, g N = 0 := by
    intro N hN
    have h1 : N % 3 = 1 := by
      by_contra hc
      rcases (show N % 3 = 0 ∨ N % 3 = 2 by omega) with h0 | h2
      · exact hN ⟨Sum.inl (N / 3), by simp only [φ, Sum.elim_inl]; omega⟩
      · exact hN ⟨Sum.inr (-((N + 1) / 3)), by simp only [φ, Sum.elim_inr]; omega⟩
    simp only [hg, G, ite_eq_right (show ¬ N % 3 = 0 by omega),
      ite_eq_right (show ¬ N % 3 = 2 by omega),
      zero_mul]
  have hφs := (hφ.hasSum_iff hoff).2 h
  have hl := hφs.summable.comp_injective Sum.inl_injective
  have hr := hφs.summable.comp_injective Sum.inr_injective
  have hsum := hφs.unique (hl.hasSum.sum hr.hasSum)
  have h2 := hl.hasSum.add hr.hasSum
  rw [← hsum] at h2
  have h3 := h2.mul_right P⁻¹
  convert h3 using 1
  · funext n
    have e1 : G q z (3 * n) = z ^ (3 * n) * q ^ zP (-n) := by
      rw [G, ite_eq_left (by omega), show 3 * n / 3 = n by omega]
    have e2 : G q z (-3 * n - 1) = -(z ^ (-3 * n - 1) * q ^ zP (-n)) := by
      rw [G, ite_eq_right (by omega), ite_eq_left (by omega),
        show (-3 * n - 1 + 1) / 3 = -n by omega]
    simp only [Function.comp_apply, φ, Sum.elim_inl, Sum.elim_inr, hg, e1, e2]
    field_simp
    ring
  · field_simp

end QSeries.Analytic.Quintuple
