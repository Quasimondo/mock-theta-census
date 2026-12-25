module

public import RogersRamanujan.NumberTheory.QTheory.StrongNonarchimedean
public import RogersRamanujan.NumberTheory.QTheory.JacobiTripleProduct.Basic
public import RogersRamanujan.NumberTheory.QTheory.Pentagonal
public import Mathlib.Combinatorics.Enumerative.Pentagonal.Basic
public import QSeries.Identities.Theta
public import QSeries.Identities.QPochhammerSplit
public import Mathlib.Topology.Algebra.InfiniteSum.Nonarchimedean
import Mathlib.Tactic

/-!
# The quintuple product identity

In a complete strong non-archimedean ring `R` (for instance `K⸨X⸩`, or `A⟦X⟧` with the
topology of coefficientwise convergence), for `q` topologically nilpotent and `z` a unit:

  `Σ_{n∈ℤ} q^{n(3n+1)/2}(z^{3n} − z^{−3n−1}) = (q; q)∞(zq; q)∞(z⁻¹; q)∞(z²q; q²)∞(qz⁻²; q²)∞`

(`hasSum_quintuple`). The proof uses only the Jacobi triple product and the pentagonal number
theorem: multiply the two theta series `Σ (−1)ᵐ q^{m(m+1)/2} zᵐ = (q; q)∞(zq; q)∞(z⁻¹; q)∞` and
`Σ (−1)ⁿ q^{n²} z^{2n} = (q²; q²)∞(z²q; q²)∞(qz⁻²; q²)∞`, collect the coefficient of `z^N`,
`(−1)^N Σₙ (−1)ⁿ q^{n² + (N−2n)(N−2n+1)/2}`, and evaluate it by a shift of `n`: it is
`q^{k(3k+1)/2}(q²; q²)∞` for `N = 3k`, `−q^{k(3k−1)/2}(q²; q²)∞` for `N = 3k − 1`, and `0` for
`N = 3k + 1` (the terms cancel in pairs under `n ↦ 2k + 1 − n`). See S. Cooper, *The quintuple
product identity*, Int. J. Number Theory 2 (2006), for the history and many proofs.
-/

@[expose] public section

open Filter Topology Function
open scoped QTheory

namespace QSeries.Identities

/-- `m(m+1)/2` as a natural number, for `m ∈ ℤ`. -/
def qpT (m : ℤ) : ℕ := (m * (m + 1) / 2).toNat

theorem two_mul_qpT (m : ℤ) : 2 * (qpT m : ℤ) = m * (m + 1) := by
  have h : 2 ∣ m * (m + 1) := even_iff_two_dvd.mp (Int.even_mul_succ_self m)
  have h0 : 0 ≤ m * (m + 1) := by nlinarith [sq_nonneg (2 * m + 1)]
  unfold qpT
  rw [Int.toNat_of_nonneg (Int.ediv_nonneg h0 (by norm_num))]
  exact Int.mul_ediv_cancel' h

variable {R : Type*} [CommRing R] [UniformSpace R] [CompleteSpace R]
  [StrongNonarchimedeanRing R] [IsUniformAddGroup R] [T2Space R]

/-- The first theta series: `Σ_m (−1)ᵐ q^{m(m+1)/2} zᵐ = (q; q)∞(zq; q)∞(z⁻¹; q)∞`. -/
theorem hasSum_qp_thetaA {q : R} (hq : IsTopologicallyNilpotent q) (z : Rˣ) :
    HasSum (fun m : ℤ ↦ (-1 : R) ^ m.natAbs * q ^ qpT m * ((z ^ m : Rˣ) : R))
      ((q; q)_∞ * ((z : R) * q; q)_∞ * (((z⁻¹ : Rˣ) : R); q)_∞) := by
  have h := jacobi_triple_product_hasSum' hq
    (show ((z : R) * q) * ((z⁻¹ : Rˣ) : R) = q by rw [mul_right_comm, Units.mul_inv, one_mul])
  convert h using 1
  funext n
  obtain ⟨k, rfl | rfl⟩ := n.eq_nat_or_neg
  · have e : qpT k = k + k.choose 2 := by
      have h1 := two_mul_qpT k
      have h2 : ((k + 2 * k.choose 2 : ℕ) : ℤ) = ((k ^ 2 : ℕ) : ℤ) := by
        rw [add_two_mul_choose_two]
      push_cast at h2
      have : (qpT k : ℤ) = k + k.choose 2 := by nlinarith
      exact_mod_cast this
    simp only [abPow_nat, Int.natAbs_natCast, zpow_natCast, Units.val_pow_eq_pow_val, e]
    ring
  · have e : qpT (-k) = k.choose 2 := by
      have h1 := two_mul_qpT (-k)
      have h2 : ((k + 2 * k.choose 2 : ℕ) : ℤ) = ((k ^ 2 : ℕ) : ℤ) := by
        rw [add_two_mul_choose_two]
      push_cast at h2
      have : (qpT (-k) : ℤ) = k.choose 2 := by nlinarith
      exact_mod_cast this
    simp only [abPow_neg_nat, Int.natAbs_neg, Int.natAbs_natCast, zpow_neg, zpow_natCast, e]
    rw [← inv_pow, Units.val_pow_eq_pow_val]
    ring

/-- The second theta series: `Σ_n (−1)ⁿ q^{n²} z^{2n} = (q²; q²)∞(z²q; q²)∞(qz⁻²; q²)∞`. -/
theorem hasSum_qp_thetaB {q : R} (hq : IsTopologicallyNilpotent q) (z : Rˣ) :
    HasSum (fun n : ℤ ↦ (-1 : R) ^ n.natAbs * q ^ (n.natAbs ^ 2) * ((z ^ (2 * n) : Rˣ) : R))
      ((q ^ 2; q ^ 2)_∞ * ((z : R) ^ 2 * q; q ^ 2)_∞ * (q * ((z⁻¹ : Rˣ) : R) ^ 2; q ^ 2)_∞) := by
  have h := jacobi_triple_product_hasSum' (isTopologicallyNilpotent_sq hq)
    (show ((z : R) ^ 2 * q) * (q * ((z⁻¹ : Rˣ) : R) ^ 2) = q ^ 2 by
      rw [← Units.val_pow_eq_pow_val, ← Units.val_pow_eq_pow_val]
      calc ((z ^ 2 : Rˣ) : R) * q * (q * ((z⁻¹ ^ 2 : Rˣ) : R))
          = ((z ^ 2 * z⁻¹ ^ 2 : Rˣ) : R) * q ^ 2 := by rw [Units.val_mul]; ring
        _ = q ^ 2 := by rw [← mul_pow, mul_inv_cancel, one_pow, Units.val_one, one_mul])
  convert h using 1
  funext n
  have hsq : ∀ k : ℕ, k ^ 2 = k + 2 * k.choose 2 := fun k ↦ (add_two_mul_choose_two k).symm
  obtain ⟨k, rfl | rfl⟩ := n.eq_nat_or_neg
  · simp only [abPow_nat, Int.natAbs_natCast]
    rw [show (2 * (k : ℤ)) = ((2 * k : ℕ) : ℤ) by push_cast; ring, zpow_natCast,
      Units.val_pow_eq_pow_val, hsq, pow_add, pow_mul, pow_mul]
    ring
  · simp only [abPow_neg_nat, Int.natAbs_neg, Int.natAbs_natCast]
    rw [show (2 * -(k : ℤ)) = -((2 * k : ℕ) : ℤ) by push_cast; ring, zpow_neg, zpow_natCast,
      ← inv_pow, Units.val_pow_eq_pow_val, hsq, pow_add, pow_mul, pow_mul]
    ring

section sign

variable {S : Type*} [CommRing S]

/-- `(−1)^{|a|}`, the sign of `a ∈ ℤ` in a ring. -/
theorem qp_negOnePow_smul (k : ℤ) (x : S) : k.negOnePow • x = (-1 : S) ^ k.natAbs * x := by
  rw [Units.smul_def, zsmul_eq_mul]
  congr 1
  rcases Int.even_or_odd k with hk | hk
  · rw [Int.negOnePow_even k hk, (Int.natAbs_even.2 hk).neg_one_pow]; simp
  · rw [Int.negOnePow_odd k hk, (Int.natAbs_odd.2 hk).neg_one_pow]; simp

theorem qp_sign_eq (k : ℤ) : (-1 : S) ^ k.natAbs = ((k.negOnePow : ℤ) : S) := by
  have := qp_negOnePow_smul k (1 : S)
  rw [Units.smul_def, zsmul_eq_mul, mul_one, mul_one] at this
  exact this.symm

theorem qp_sign_add (a b : ℤ) :
    (-1 : S) ^ (a + b).natAbs = (-1 : S) ^ a.natAbs * (-1 : S) ^ b.natAbs := by
  rw [qp_sign_eq, qp_sign_eq, qp_sign_eq, Int.negOnePow_add]; push_cast; ring

theorem qp_sign_neg (a : ℤ) : (-1 : S) ^ (-a).natAbs = (-1 : S) ^ a.natAbs := by
  rw [Int.natAbs_neg]

theorem qp_sign_two_mul (a : ℤ) : (-1 : S) ^ (2 * a).natAbs = 1 := by
  rw [qp_sign_eq, Int.negOnePow_two_mul]; simp

theorem qp_sign_one : (-1 : S) ^ (1 : ℤ).natAbs = -1 := by simp

end sign

/-- The coefficient of `z^N` in the product of the two theta series, divided by
`(q²; q²)∞`, times `z^N`: `z^{3k}q^{k(3k+1)/2}`, `−z^{3k−1}q^{k(3k−1)/2}`, or `0`. -/
noncomputable def qpG (q : R) (z : Rˣ) (N : ℤ) : R :=
  if N % 3 = 0 then ((z ^ N : Rˣ) : R) * q ^ pentagonal (-(N / 3))
  else if N % 3 = 2 then -(((z ^ N : Rˣ) : R) * q ^ pentagonal ((N + 1) / 3))
  else 0

/-- The pentagonal number theorem for `q²`, with signs `(−1)^{|k|}`. -/
theorem hasSum_qp_pent {q : R} (hq : IsTopologicallyNilpotent q) :
    HasSum (fun k : ℤ ↦ (-1 : R) ^ k.natAbs * (q ^ 2) ^ pentagonal k) (q ^ 2; q ^ 2)_∞ := by
  have h := hasSum_qPochhammerInf_self (isTopologicallyNilpotent_sq hq)
  simp only [qp_negOnePow_smul] at h
  exact h

omit [UniformSpace R] [CompleteSpace R] [StrongNonarchimedeanRing R] [IsUniformAddGroup R]
  [T2Space R] in
/-- The term `(N − 2n, n)` of the product of the two theta series. -/
theorem qp_term (q : R) (z : Rˣ) (N n : ℤ) :
    (-1 : R) ^ (N - 2 * n).natAbs * q ^ qpT (N - 2 * n) * ((z ^ (N - 2 * n) : Rˣ) : R) *
      ((-1 : R) ^ n.natAbs * q ^ (n.natAbs ^ 2) * ((z ^ (2 * n) : Rˣ) : R)) =
    ((z ^ N : Rˣ) : R) * ((-1 : R) ^ (N + n).natAbs * q ^ (qpT (N - 2 * n) + n.natAbs ^ 2)) := by
  have hz : ((z ^ (N - 2 * n) : Rˣ) : R) * ((z ^ (2 * n) : Rˣ) : R) = ((z ^ N : Rˣ) : R) := by
    rw [← Units.val_mul, ← zpow_add, sub_add_cancel]
  have hs : (-1 : R) ^ (N - 2 * n).natAbs * (-1 : R) ^ n.natAbs = (-1 : R) ^ (N + n).natAbs := by
    rw [← qp_sign_add, show N - 2 * n + n = N + n + 2 * (-n) by ring, qp_sign_add,
      qp_sign_two_mul, mul_one]
  rw [pow_add]
  linear_combination (q ^ qpT (N - 2 * n) * q ^ n.natAbs ^ 2) *
    (((z ^ (N - 2 * n) : Rˣ) : R) * ((z ^ (2 * n) : Rˣ) : R) * hs +
      (-1 : R) ^ (N + n).natAbs * hz)

theorem qp_exp0 (k n : ℤ) :
    qpT (3 * k - 2 * n) + n.natAbs ^ 2 = pentagonal (-k) + 2 * pentagonal (n - k) := by
  have h1 := two_mul_qpT (3 * k - 2 * n)
  have h2 := two_mul_natCast_pentagonal_neg k
  have h3 := two_mul_natCast_pentagonal (n - k)
  have h4 : ((n.natAbs ^ 2 : ℕ) : ℤ) = n ^ 2 := by push_cast; exact sq_abs n
  have : 2 * ((qpT (3 * k - 2 * n) + n.natAbs ^ 2 : ℕ) : ℤ) =
      2 * ((pentagonal (-k) + 2 * pentagonal (n - k) : ℕ) : ℤ) := by
    push_cast at h4 ⊢; linear_combination h1 + 2 * h4 - h2 - 2 * h3
  omega

theorem qp_exp2 (k n : ℤ) :
    qpT (3 * k - 1 - 2 * n) + n.natAbs ^ 2 = pentagonal k + 2 * pentagonal (k - n) := by
  have h1 := two_mul_qpT (3 * k - 1 - 2 * n)
  have h2 := two_mul_natCast_pentagonal k
  have h3 := two_mul_natCast_pentagonal (k - n)
  have h4 : ((n.natAbs ^ 2 : ℕ) : ℤ) = n ^ 2 := by push_cast; exact sq_abs n
  have : 2 * ((qpT (3 * k - 1 - 2 * n) + n.natAbs ^ 2 : ℕ) : ℤ) =
      2 * ((pentagonal k + 2 * pentagonal (k - n) : ℕ) : ℤ) := by
    push_cast at h4 ⊢; linear_combination h1 + 2 * h4 - h2 - 2 * h3
  omega

theorem qp_exp1 (k n : ℤ) :
    qpT (3 * k + 1 - 2 * (2 * k + 1 - n)) + (2 * k + 1 - n).natAbs ^ 2 =
      qpT (3 * k + 1 - 2 * n) + n.natAbs ^ 2 := by
  have h1 := two_mul_qpT (3 * k + 1 - 2 * (2 * k + 1 - n))
  have h2 := two_mul_qpT (3 * k + 1 - 2 * n)
  have h4 : ((n.natAbs ^ 2 : ℕ) : ℤ) = n ^ 2 := by push_cast; exact sq_abs n
  have h5 : (((2 * k + 1 - n).natAbs ^ 2 : ℕ) : ℤ) = (2 * k + 1 - n) ^ 2 := by
    push_cast; exact sq_abs _
  have : 2 * ((qpT (3 * k + 1 - 2 * (2 * k + 1 - n)) + (2 * k + 1 - n).natAbs ^ 2 : ℕ) : ℤ) =
      2 * ((qpT (3 * k + 1 - 2 * n) + n.natAbs ^ 2 : ℕ) : ℤ) := by
    push_cast at h4 h5 ⊢; linear_combination h1 + 2 * h5 - h2 - 2 * h4
  omega

/-- The coefficient series of `z^N`: `Σ_n (−1)^{N+n} q^{(N−2n)(N−2n+1)/2 + n²}`. -/
noncomputable def qpF (q : R) (N n : ℤ) : R :=
  (-1 : R) ^ (N + n).natAbs * q ^ (qpT (N - 2 * n) + n.natAbs ^ 2)

theorem hasSum_qpF_zero {q : R} (hq : IsTopologicallyNilpotent q) (k : ℤ) :
    HasSum (qpF q (3 * k)) (q ^ pentagonal (-k) * (q ^ 2; q ^ 2)_∞) := by
  have h := ((Equiv.subRight k).hasSum_iff.2 (hasSum_qp_pent hq)).mul_left (q ^ pentagonal (-k))
  convert h using 1
  funext n
  simp only [qpF, Function.comp_apply, Equiv.subRight_apply]
  rw [qp_exp0, pow_add, pow_mul, show 3 * k + n = n - k + 2 * (2 * k) by ring, qp_sign_add,
    qp_sign_two_mul]
  ring

theorem hasSum_qpF_two {q : R} (hq : IsTopologicallyNilpotent q) (k : ℤ) :
    HasSum (qpF q (3 * k - 1)) (-(q ^ pentagonal k * (q ^ 2; q ^ 2)_∞)) := by
  have h := (((Equiv.subLeft k).hasSum_iff.2 (hasSum_qp_pent hq)).mul_left
    (q ^ pentagonal k)).neg
  convert h using 1
  funext n
  simp only [qpF, Function.comp_apply, Equiv.subLeft_apply]
  rw [qp_exp2, pow_add, pow_mul, show 3 * k - 1 + n = k - n + 2 * (k + n - 1) + 1 by ring,
    qp_sign_add, qp_sign_add, qp_sign_two_mul, qp_sign_one]
  ring

omit [T2Space R] in
theorem hasSum_qpF_one {q : R} (k : ℤ) (hs : Summable (qpF q (3 * k + 1))) :
    HasSum (qpF q (3 * k + 1)) 0 := by
  have hι : ∀ n, qpF q (3 * k + 1) (2 * k + 1 - n) = -qpF q (3 * k + 1) n := by
    intro n
    simp only [qpF]
    rw [qp_exp1, show 3 * k + 1 + (2 * k + 1 - n) = 3 * k + 1 + n + 2 * (k - n) + 1 by ring,
      qp_sign_add, qp_sign_add, qp_sign_two_mul, qp_sign_one]
    ring
  set g : ℤ → R := fun n ↦ qpF q (3 * k + 1) (n + (k + 1)) with hg
  have hgs : Summable g := (Equiv.addRight (k + 1)).summable_iff.2 hs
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

/-- The product of the two theta series, collected by powers of `z`. -/
theorem hasSum_qpG {q : R} (hq : IsTopologicallyNilpotent q) (z : Rˣ) :
    HasSum (fun N : ℤ ↦ qpG q z N * (q ^ 2; q ^ 2)_∞)
      (((q; q)_∞ * ((z : R) * q; q)_∞ * (((z⁻¹ : Rˣ) : R); q)_∞) *
        ((q ^ 2; q ^ 2)_∞ * ((z : R) ^ 2 * q; q ^ 2)_∞ *
          (q * ((z⁻¹ : Rˣ) : R) ^ 2; q ^ 2)_∞)) := by
  have hAB := HasSum.mul_of_nonarchimedean (hasSum_qp_thetaA hq z) (hasSum_qp_thetaB hq z)
  let e : ℤ × ℤ ≃ ℤ × ℤ :=
    { toFun := fun p ↦ (p.1 - 2 * p.2, p.2)
      invFun := fun p ↦ (p.1 + 2 * p.2, p.2)
      left_inv := fun p ↦ by simp
      right_inv := fun p ↦ by simp }
  have hE := e.hasSum_iff.2 hAB
  refine hE.prod_fiberwise fun N ↦ ?_
  have ht : (fun n ↦ ((fun i : ℤ × ℤ ↦
      (-1 : R) ^ i.1.natAbs * q ^ qpT i.1 * ((z ^ i.1 : Rˣ) : R) *
        ((-1 : R) ^ i.2.natAbs * q ^ (i.2.natAbs ^ 2) * ((z ^ (2 * i.2) : Rˣ) : R))) ∘ e) (N, n)) =
      fun n ↦ ((z ^ N : Rˣ) : R) * qpF q N n := by
    funext n
    exact qp_term q z N n
  rw [ht]
  have hzs : Summable (qpF q N) := by
    have h0 := hE.summable.prod_factor N
    rw [ht] at h0
    have h1 := h0.mul_left (((z ^ N)⁻¹ : Rˣ) : R)
    convert h1 using 1
    funext n
    rw [← mul_assoc, ← Units.val_mul, inv_mul_cancel, Units.val_one, one_mul]
  obtain ⟨k, rfl | rfl | rfl⟩ : ∃ k, N = 3 * k ∨ N = 3 * k + 1 ∨ N = 3 * (k + 1) - 1 :=
    ⟨N / 3, by omega⟩
  · have hG : qpG q z (3 * k) = ((z ^ (3 * k) : Rˣ) : R) * q ^ pentagonal (-k) := by
      rw [qpG, ite_eq_left (by omega), show 3 * k / 3 = k by omega]
    rw [hG, mul_assoc]
    exact (hasSum_qpF_zero hq k).mul_left _
  · have hG : qpG q z (3 * k + 1) = 0 := by
      rw [qpG, ite_eq_right (by omega), ite_eq_right (by omega)]
    rw [hG, zero_mul, ← mul_zero (((z ^ (3 * k + 1) : Rˣ) : R))]
    exact (hasSum_qpF_one k hzs).mul_left _
  · have hG : qpG q z (3 * (k + 1) - 1) =
        -(((z ^ (3 * (k + 1) - 1) : Rˣ) : R) * q ^ pentagonal (k + 1)) := by
      rw [qpG, ite_eq_right (by omega), ite_eq_left (by omega),
        show (3 * (k + 1) - 1 + 1) / 3 = k + 1 by omega]
    rw [hG, neg_mul, mul_assoc, ← mul_neg]
    exact (hasSum_qpF_two hq (k + 1)).mul_left _

/-- **The quintuple product identity**: for `q` topologically nilpotent and `z` a unit,
`Σ_{n∈ℤ} q^{n(3n+1)/2}(z^{3n} − z^{−3n−1}) = (q; q)∞(zq; q)∞(z⁻¹; q)∞(z²q; q²)∞(qz⁻²; q²)∞`. -/
theorem hasSum_quintuple {q : R} (hq : IsTopologicallyNilpotent q) (z : Rˣ) :
    HasSum (fun n : ℤ ↦ q ^ pentagonal (-n) *
        (((z ^ (3 * n) : Rˣ) : R) - ((z ^ (-3 * n - 1) : Rˣ) : R)))
      ((q; q)_∞ * ((z : R) * q; q)_∞ * (((z⁻¹ : Rˣ) : R); q)_∞ * ((z : R) ^ 2 * q; q ^ 2)_∞ *
        (q * ((z⁻¹ : Rˣ) : R) ^ 2; q ^ 2)_∞) := by
  have h := hasSum_qpG hq z
  set P : R := (q ^ 2; q ^ 2)_∞ with hP
  set g : ℤ → R := fun N ↦ qpG q z N * P with hg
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
    simp only [hg, qpG, ite_eq_right (show ¬ N % 3 = 0 by omega),
      ite_eq_right (show ¬ N % 3 = 2 by omega), zero_mul]
  have hφs := (hφ.hasSum_iff hoff).2 h
  have hl := hφs.summable.comp_injective Sum.inl_injective
  have hr := hφs.summable.comp_injective Sum.inr_injective
  have hsum := hφs.unique (hl.hasSum.sum hr.hasSum)
  have h2 := hl.hasSum.add hr.hasSum
  rw [← hsum] at h2
  have hu : IsUnit P := isUnit_qPochhammerInf (isTopologicallyNilpotent_sq hq)
    (isTopologicallyNilpotent_sq hq)
  have h3 := h2.mul_right ((hu.unit⁻¹ : Rˣ) : R)
  convert h3 using 1
  · funext n
    have e1 : qpG q z (3 * n) = ((z ^ (3 * n) : Rˣ) : R) * q ^ pentagonal (-n) := by
      rw [qpG, ite_eq_left (by omega), show 3 * n / 3 = n by omega]
    have e2 : qpG q z (-3 * n - 1) =
        -(((z ^ (-3 * n - 1) : Rˣ) : R) * q ^ pentagonal (-n)) := by
      rw [qpG, ite_eq_right (by omega), ite_eq_left (by omega),
        show (-3 * n - 1 + 1) / 3 = -n by omega]
    simp only [Function.comp_apply, φ, Sum.elim_inl, Sum.elim_inr, hg, e1, e2]
    have : P * ((hu.unit⁻¹ : Rˣ) : R) = 1 := hu.mul_val_inv
    linear_combination (-(q ^ pentagonal (-n) *
      (((z ^ (3 * n) : Rˣ) : R) - ((z ^ (-3 * n - 1) : Rˣ) : R)))) * this
  · have : P * ((hu.unit⁻¹ : Rˣ) : R) = 1 := hu.mul_val_inv
    linear_combination (-((q; q)_∞ * ((z : R) * q; q)_∞ * (((z⁻¹ : Rˣ) : R); q)_∞ *
      ((z : R) ^ 2 * q; q ^ 2)_∞ * (q * ((z⁻¹ : Rˣ) : R) ^ 2; q ^ 2)_∞)) * this

end QSeries.Identities
