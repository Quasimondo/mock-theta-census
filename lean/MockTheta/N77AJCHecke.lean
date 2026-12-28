module

public import MockTheta.N77AJCBailey
public import QSeries.AppellLerch.HeckeNat
import Mathlib.Tactic

/-!
# `χ₀` and `χ₁` as sums of eight Hecke-type double sums `f_{2,3,2}(·, ·, q⁶)`

Over `ℂ`, `0 < ‖q‖ < 1`, with `F(A, B) = f_{2,3,2}(−q^A, −q^B, q⁶)` (`heckeF`):

* `n77_ajc_chi0_hecke`:
  `(q; q)_∞χ₀(q) = F(8, 11) + qF(11, 13) − qF(14, 11) − q⁴F(16, 23) − q²F(17, 13) − q⁴F(17, 17)
    − q⁶F(20, 19) + q⁵F(23, 17)`;
* `n77_ajc_chi1_hecke`:
  `(q; q)_∞χ₁(q) = F(10, 11) + qF(13, 13) − q²F(14, 17) − q³F(16, 17) − q⁴F(17, 19) − q⁴F(19, 17)
    − q⁵F(19, 19) − q⁶F(22, 19)`.

The double series of `MockTheta.N77AJCBailey` (Bailey's transform with Garvan's conjugate pair)
is split by `r = 3k + c` (`c < 3`) and `t = 2s + e` (`e < 2`); each of the sixteen resulting
families of monomials `±q^{6k²+18ks+6s²+…}`, `k, s ≥ 0`, is one of the two cones of one of the
eight `F(A, B)` (`QSeries.AppellLerch.hasSum_heckeF_nat`), whose terms carry no signs since both
arguments are negative. The identities were found and checked numerically first (scratch
`tmp/t357/AJC/chk3.py`); they replace the `f_{3,9,12}` form of Garvan's (1.1) used in the plan
(equivalent, not needed here).
-/

@[expose] public section

open Finset Filter Topology
open scoped QTheory

noncomputable section

namespace MockTheta.N77

open QSeries.AppellLerch QSeries.Identities QSeries.Analytic QSeries.Analytic.PentConj
  QSeries.Identities.PentagonalQBinomial

variable {q : ℂ}

/-! ### The terms of `f_{2,3,2}(−q^A, −q^B, q⁶)` -/

lemma n77_ajc_heckeC (hq0 : q ≠ 0) (A B : ℕ) (r s : ℤ) :
    heckeC 2 3 2 (-q ^ A) (-q ^ B) (q ^ 6) (r, s) =
      q ^ ((A : ℤ) * r + B * s + 6 * (2 * zChoose2 r + 3 * (r * s) + 2 * zChoose2 s)) := by
  have h1 : (-1 : ℂ) ≠ 0 := by norm_num
  have e : ∀ m : ℤ, (-1 : ℂ) ^ m * (-1) ^ m = 1 := fun m ↦ by rw [← mul_zpow]; norm_num
  simp only [heckeC]
  rw [neg_eq_neg_one_mul (q ^ A), neg_eq_neg_one_mul (q ^ B), mul_zpow, mul_zpow,
    ← zpow_natCast q A, ← zpow_natCast q B, ← zpow_natCast q 6, ← zpow_mul, ← zpow_mul,
    ← zpow_mul, zpow_add₀ h1, zpow_add₀ hq0, zpow_add₀ hq0]
  push_cast
  linear_combination (q ^ ((A : ℤ) * r) * q ^ ((B : ℤ) * s) *
    q ^ (6 * (2 * zChoose2 r + 3 * (r * s) + 2 * zChoose2 s)) * ((-1) ^ s * (-1) ^ s)) * e r +
    q ^ ((A : ℤ) * r) * q ^ ((B : ℤ) * s) *
    q ^ (6 * (2 * zChoose2 r + 3 * (r * s) + 2 * zChoose2 s)) * e s

lemma n77_ajc_hk_pos (hq0 : q ≠ 0) (a b k s : ℕ) :
    heckeC 2 3 2 (-q ^ (a + 6)) (-q ^ (b + 6)) (q ^ 6) ((k : ℤ), (s : ℤ)) =
      q ^ (a * k + b * s + 6 * k ^ 2 + 18 * k * s + 6 * s ^ 2) := by
  rw [n77_ajc_heckeC hq0, ← zpow_natCast]
  congr 1
  have h1 := zChoose2_mul_two (k : ℤ)
  have h2 := zChoose2_mul_two (s : ℤ)
  push_cast
  linear_combination 6 * h1 + 6 * h2

lemma n77_ajc_hk_neg (hq0 : q ≠ 0) (a b c k s : ℕ) (habc : a + b + c = 30) :
    heckeC 2 3 2 (-q ^ (a + 6)) (-q ^ (b + 6)) (q ^ 6) (-1 - (k : ℤ), -1 - (s : ℤ)) =
      q ^ (6 * k ^ 2 + 18 * k * s + 6 * s ^ 2 + (b + c) * k + (a + c) * s + c) := by
  rw [n77_ajc_heckeC hq0, ← zpow_natCast]
  congr 1
  have h1 := zChoose2_mul_two (-1 - (k : ℤ))
  have h2 := zChoose2_mul_two (-1 - (s : ℤ))
  have h3 : ((a : ℤ) + b + c) = 30 := by exact_mod_cast habc
  push_cast
  linear_combination 6 * h1 + 6 * h2 - (k + s + 1) * h3

/-- `F(a + 6, b + 6)` over `ℕ × ℕ`, for `a + b + c = 30`. -/
lemma n77_ajc_hasSum_F (hq0 : q ≠ 0) (hq : ‖q‖ < 1) (a b c : ℕ) (habc : a + b + c = 30) :
    HasSum (fun p : ℕ × ℕ ↦ q ^ (a * p.1 + b * p.2 + 6 * p.1 ^ 2 + 18 * p.1 * p.2 + 6 * p.2 ^ 2) -
      q ^ (6 * p.1 ^ 2 + 18 * p.1 * p.2 + 6 * p.2 ^ 2 + (b + c) * p.1 + (a + c) * p.2 + c))
      (heckeF 2 3 2 (-q ^ (a + 6)) (-q ^ (b + 6)) (q ^ 6)) := by
  have hp : ∀ n : ℕ, (-q ^ n : ℂ) ≠ 0 := fun n ↦ neg_ne_zero.mpr (pow_ne_zero n hq0)
  have hq6 : ‖q ^ 6‖ < 1 := by rw [norm_pow]; exact pow_lt_one₀ (norm_nonneg _) hq (by norm_num)
  refine (hasSum_heckeF_nat (by norm_num) (by norm_num) (by norm_num) (pow_ne_zero 6 hq0) hq6
    (hp _) (hp _)).congr_fun fun p ↦ ?_
  rw [n77_ajc_hk_pos hq0, n77_ajc_hk_neg hq0 a b c _ _ habc]

/-! ### Splitting `r = 3k + c`, `t = 2s + e` -/

lemma n77_ajc_reindex {f : ℕ × ℕ → ℂ} {S : ℂ} (h : HasSum f S) :
    HasSum (fun p : ℕ × ℕ ↦ ∑ c : Fin 3, ∑ e : Fin 2, f (3 * p.1 + (c : ℕ), 2 * p.2 + (e : ℕ)))
      S := by
  set ψ : (ℕ × ℕ) × (Fin 3 × Fin 2) → ℕ × ℕ :=
    fun x ↦ (3 * x.1.1 + (x.2.1 : ℕ), 2 * x.1.2 + (x.2.2 : ℕ)) with hψdef
  have hψ : Function.Bijective ψ := by
    constructor
    · rintro ⟨⟨k, s⟩, ⟨c, e⟩⟩ ⟨⟨k', s'⟩, ⟨c', e'⟩⟩ hxy
      simp only [hψdef, Prod.mk.injEq] at hxy
      have := c.isLt; have := c'.isLt; have := e.isLt; have := e'.isLt
      have hk : k = k' := by omega
      have hs : s = s' := by omega
      have hc : c = c' := Fin.ext (by omega)
      have he : e = e' := Fin.ext (by omega)
      subst hk hs hc he; rfl
    · rintro ⟨n, t⟩
      refine ⟨⟨⟨n / 3, t / 2⟩, ⟨⟨n % 3, Nat.mod_lt _ (by norm_num)⟩,
        ⟨t % 2, Nat.mod_lt _ (by norm_num)⟩⟩⟩, ?_⟩
      simp only [hψdef, Prod.mk.injEq]; constructor <;> omega
  have h1 := ((Equiv.ofBijective ψ hψ).hasSum_iff).mpr h
  refine h1.prod_fiberwise fun p ↦ ?_
  convert hasSum_fintype _ using 1
  rw [Fintype.sum_prod_type]
  rfl

/-! ### The terms of the double series -/

/-- `pcGt q n t = qⁿ·R(n, t)`. -/
def n77_ajc_R (q : ℂ) (n t : ℕ) : ℂ :=
  (-1) ^ t * q ^ (3 * n * t + 3 * t.choose 2 + 4 * t) * (1 + q ^ (n + 1 + t))

lemma n77_ajc_choose_even (s : ℕ) : (2 * s).choose 2 + s = 2 * s ^ 2 := by
  induction s with
  | zero => simp
  | succ s ih =>
    rw [show 2 * (s + 1) = 2 * s + 1 + 1 by ring, choose_two_succ', choose_two_succ']
    zify at ih ⊢
    linear_combination ih

lemma n77_ajc_choose_odd (s : ℕ) : (2 * s + 1).choose 2 = 2 * s ^ 2 + s := by
  have := n77_ajc_choose_even s
  rw [choose_two_succ']
  omega

lemma n77_ajc_R_even (n s : ℕ) :
    n77_ajc_R q n (2 * s) = q ^ (6 * n * s + 6 * s ^ 2 + 5 * s) * (1 + q ^ (n + 1 + 2 * s)) := by
  have hC := n77_ajc_choose_even s
  have he : 3 * n * (2 * s) + 3 * (2 * s).choose 2 + 4 * (2 * s) =
      6 * n * s + 6 * s ^ 2 + 5 * s := by
    zify at hC ⊢; linear_combination 3 * hC
  simp only [n77_ajc_R, he, pow_mul, neg_one_sq, one_pow, one_mul]

lemma n77_ajc_R_odd (n s : ℕ) :
    n77_ajc_R q n (2 * s + 1) =
      -(q ^ (6 * n * s + 3 * n + 6 * s ^ 2 + 11 * s + 4) * (1 + q ^ (n + 2 + 2 * s))) := by
  have hC := n77_ajc_choose_odd s
  have he : 3 * n * (2 * s + 1) + 3 * (2 * s + 1).choose 2 + 4 * (2 * s + 1) =
      6 * n * s + 3 * n + 6 * s ^ 2 + 11 * s + 4 := by
    rw [hC]; ring
  simp only [n77_ajc_R, he, pow_succ, pow_mul, show n + 1 + (2 * s + 1) = n + 2 + 2 * s by ring]
  ring

lemma n77_ajc_split0 (n t : ℕ) :
    (1 - q) * alphaA q n * pcGt q n t = ((1 - q) * alphaA q n * q ^ n) * n77_ajc_R q n t := by
  simp only [pcGt, n77_ajc_R]; ring

lemma n77_ajc_split1 (n t : ℕ) :
    alphaA2 q n * pcGt q n t = (alphaA2 q n * q ^ n) * n77_ajc_R q n t := by
  simp only [pcGt, n77_ajc_R]; ring

lemma n77_ajc_h1q (hq : ‖q‖ < 1) : (1 : ℂ) - q ≠ 0 := by
  intro h0; have : ‖q‖ = 1 := by rw [show q = 1 by linear_combination -h0, norm_one]
  linarith

lemma n77_ajc_aA0 (hq : ‖q‖ < 1) (k : ℕ) :
    (1 - q) * alphaA q (3 * k) * q ^ (3 * k) =
      q ^ (6 * k ^ 2 + 2 * k) - q ^ (6 * k ^ 2 + 8 * k + 1) := by
  have h1q := n77_ajc_h1q hq
  simp only [alphaA, Nat.mul_mod_right, ite_true, Nat.mul_div_cancel_left k (by norm_num : 0 < 3)]
  rw [show 6 * k ^ 2 + 2 * k = (6 * k ^ 2 - k) + 3 * k by have := k_le k; omega,
    show 6 * k ^ 2 + 8 * k + 1 = (6 * k ^ 2 - k) + (6 * k + 1) + 3 * k by have := k_le k; omega,
    pow_add, pow_add, pow_add]
  field_simp
  ring

lemma n77_ajc_aA1 (k : ℕ) : (1 - q) * alphaA q (3 * k + 1) * q ^ (3 * k + 1) = 0 := by
  simp [alphaA, show (3 * k + 1) % 3 = 1 by omega]

lemma n77_ajc_aA2 (hq : ‖q‖ < 1) (k : ℕ) :
    (1 - q) * alphaA q (3 * k + 2) * q ^ (3 * k + 2) =
      -q ^ (6 * k ^ 2 + 10 * k + 4) + q ^ (6 * k ^ 2 + 16 * k + 9) := by
  have h1q := n77_ajc_h1q hq
  simp only [alphaA, show (3 * k + 2) % 3 = 2 by omega, show (3 * k + 2) / 3 = k by omega,
    show (2 : ℕ) ≠ 0 by norm_num, show (2 : ℕ) ≠ 1 by norm_num, ite_false]
  field_simp
  ring

lemma n77_ajc_aB0 (k : ℕ) : alphaA2 q (3 * k) * q ^ (3 * k) = q ^ (6 * k ^ 2 + 4 * k) := by
  simp only [alphaA2, Nat.mul_mod_right, ite_true, Nat.mul_div_cancel_left k (by norm_num : 0 < 3)]
  ring

lemma n77_ajc_aB1 (k : ℕ) : alphaA2 q (3 * k + 1) * q ^ (3 * k + 1) =
    -(q ^ (6 * k ^ 2 + 8 * k + 2) + q ^ (6 * k ^ 2 + 10 * k + 3)) := by
  simp only [alphaA2, show (3 * k + 1) % 3 = 1 by omega, show (3 * k + 1) / 3 = k by omega,
    show (1 : ℕ) ≠ 0 by norm_num, ite_false, ite_true]
  ring

lemma n77_ajc_aB2 (k : ℕ) : alphaA2 q (3 * k + 2) * q ^ (3 * k + 2) =
    q ^ (6 * k ^ 2 + 14 * k + 7) := by
  simp only [alphaA2, show (3 * k + 2) % 3 = 2 by omega, show (3 * k + 2) / 3 = k by omega,
    show (2 : ℕ) ≠ 0 by norm_num, show (2 : ℕ) ≠ 1 by norm_num, ite_false]
  ring

/-! ### The two identities -/

/-- **`χ₀` as eight `f_{2,3,2}`**: with `F(A, B) = f_{2,3,2}(−q^A, −q^B, q⁶)`,
`(q; q)_∞χ₀(q) = F(8, 11) + qF(11, 13) − qF(14, 11) − q⁴F(16, 23) − q²F(17, 13) − q⁴F(17, 17)
− q⁶F(20, 19) + q⁵F(23, 17)`. -/
theorem n77_ajc_chi0_hecke (hq0 : q ≠ 0) (hq : ‖q‖ < 1) :
    qPochhammerInf q q * n77_ac1_chi0 q =
      heckeF 2 3 2 (-q ^ 8) (-q ^ 11) (q ^ 6) + q * heckeF 2 3 2 (-q ^ 11) (-q ^ 13) (q ^ 6) -
      q * heckeF 2 3 2 (-q ^ 14) (-q ^ 11) (q ^ 6) -
      q ^ 4 * heckeF 2 3 2 (-q ^ 16) (-q ^ 23) (q ^ 6) -
      q ^ 2 * heckeF 2 3 2 (-q ^ 17) (-q ^ 13) (q ^ 6) -
      q ^ 4 * heckeF 2 3 2 (-q ^ 17) (-q ^ 17) (q ^ 6) -
      q ^ 6 * heckeF 2 3 2 (-q ^ 20) (-q ^ 19) (q ^ 6) +
      q ^ 5 * heckeF 2 3 2 (-q ^ 23) (-q ^ 17) (q ^ 6) := by
  have hL := n77_ajc_reindex (n77_ajc_chi0_double hq0 hq)
  have hR := ((((((((n77_ajc_hasSum_F hq0 hq 2 5 23 rfl).add
    ((n77_ajc_hasSum_F hq0 hq 5 7 18 rfl).mul_left q)).sub
    ((n77_ajc_hasSum_F hq0 hq 8 5 17 rfl).mul_left q)).sub
    ((n77_ajc_hasSum_F hq0 hq 10 17 3 rfl).mul_left (q ^ 4))).sub
    ((n77_ajc_hasSum_F hq0 hq 11 7 12 rfl).mul_left (q ^ 2))).sub
    ((n77_ajc_hasSum_F hq0 hq 11 11 8 rfl).mul_left (q ^ 4))).sub
    ((n77_ajc_hasSum_F hq0 hq 14 13 3 rfl).mul_left (q ^ 6))).add
    ((n77_ajc_hasSum_F hq0 hq 17 11 2 rfl).mul_left (q ^ 5)))
  refine hL.unique (hR.congr_fun fun p ↦ ?_)
  obtain ⟨k, s⟩ := p
  simp only [Fin.sum_univ_three, Fin.sum_univ_two, Fin.val_zero, Fin.val_one, Fin.val_two,
    add_zero, n77_ajc_split0, n77_ajc_aA0 hq, n77_ajc_aA1, n77_ajc_aA2 hq, n77_ajc_R_even,
    n77_ajc_R_odd, zero_mul]
  ring

/-- **`χ₁` as eight `f_{2,3,2}`**: with `F(A, B) = f_{2,3,2}(−q^A, −q^B, q⁶)`,
`(q; q)_∞χ₁(q) = F(10, 11) + qF(13, 13) − q²F(14, 17) − q³F(16, 17) − q⁴F(17, 19) − q⁴F(19, 17)
− q⁵F(19, 19) − q⁶F(22, 19)`. -/
theorem n77_ajc_chi1_hecke (hq0 : q ≠ 0) (hq : ‖q‖ < 1) :
    qPochhammerInf q q * n77_ac1_chi1 q =
      heckeF 2 3 2 (-q ^ 10) (-q ^ 11) (q ^ 6) + q * heckeF 2 3 2 (-q ^ 13) (-q ^ 13) (q ^ 6) -
      q ^ 2 * heckeF 2 3 2 (-q ^ 14) (-q ^ 17) (q ^ 6) -
      q ^ 3 * heckeF 2 3 2 (-q ^ 16) (-q ^ 17) (q ^ 6) -
      q ^ 4 * heckeF 2 3 2 (-q ^ 17) (-q ^ 19) (q ^ 6) -
      q ^ 4 * heckeF 2 3 2 (-q ^ 19) (-q ^ 17) (q ^ 6) -
      q ^ 5 * heckeF 2 3 2 (-q ^ 19) (-q ^ 19) (q ^ 6) -
      q ^ 6 * heckeF 2 3 2 (-q ^ 22) (-q ^ 19) (q ^ 6) := by
  have hL := n77_ajc_reindex (n77_ajc_chi1_double hq0 hq)
  have hR := ((((((((n77_ajc_hasSum_F hq0 hq 4 5 21 rfl).add
    ((n77_ajc_hasSum_F hq0 hq 7 7 16 rfl).mul_left q)).sub
    ((n77_ajc_hasSum_F hq0 hq 8 11 11 rfl).mul_left (q ^ 2))).sub
    ((n77_ajc_hasSum_F hq0 hq 10 11 9 rfl).mul_left (q ^ 3))).sub
    ((n77_ajc_hasSum_F hq0 hq 11 13 6 rfl).mul_left (q ^ 4))).sub
    ((n77_ajc_hasSum_F hq0 hq 13 11 6 rfl).mul_left (q ^ 4))).sub
    ((n77_ajc_hasSum_F hq0 hq 13 13 4 rfl).mul_left (q ^ 5))).sub
    ((n77_ajc_hasSum_F hq0 hq 16 13 1 rfl).mul_left (q ^ 6)))
  refine hL.unique (hR.congr_fun fun p ↦ ?_)
  obtain ⟨k, s⟩ := p
  simp only [Fin.sum_univ_three, Fin.sum_univ_two, Fin.val_zero, Fin.val_one, Fin.val_two,
    add_zero, n77_ajc_split1, n77_ajc_aB0, n77_ajc_aB1, n77_ajc_aB2, n77_ajc_R_even,
    n77_ajc_R_odd]
  ring

end MockTheta.N77
