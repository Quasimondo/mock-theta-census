module

public import QSeries.AppellLerch.ThetaCube
public import Mathlib.Analysis.SumOverResidueClass
import Mathlib.Tactic

/-!
# From the cone sums over `ℤ × ℤ` to Hecke-type sums over `ℕ`

With `e(x) = e^{2πix}`, `sg(x) = 1` for `x ≥ 0`, `sg(x) = −1` for `x < 0`:

* `n19_cone_theta0`, `n19_cone_theta1`: for `q = e(τ)`, `c = 1, 3`,
  `∑_{a,b} ½(sg(a + b) + sg(a − b))·e((5a² − 2b²)τ/2 + acτ/2 − b/2)
    = ∑_{n≥0} ∑_{|j|≤n} (−1)ʲq^{n(5n+c)/2 − j²}(1 − q^{(5−c)(2n+1)/2})`;
* `n19_cone_dual0`, `n19_cone_dual1`: for `p = e(−1/(2τ))`, `c = 1, 3`, the sum
  `∑_{a,b} ½(sg(2a − 5b + 2) + sg(2a + 5b − 3))·e(−(cτ/2 − a)²/(10τ) + (1/2 − b)²/(4τ))`
  is a combination of the two Hecke-type sums
  `∑_{n≥0} (−1)ⁿp^{5n²+2n}(1 + p^{6n+3})T_n`, `∑_{n≥0} (−1)ⁿp^{5n²+4n}(1 + p^{2n+1})T_n`
  (`T_n = ∑_{m≤2n} p^{−m(m+1)/2}`) and of `(p²; p²)_∞`.

The absolute convergence of the double series is a hypothesis.
-/

@[expose] public section

open Complex Finset QSeries.Identities QSeries.AppellLerch QTheory
open scoped Real QTheory

noncomputable section

namespace MockTheta.N19

variable {sg : ℤ → ℂ} {τ p : ℂ}

/-! ### Rearrangements -/

/-- A double series over `ℤ × ℤ` as the sum over `n ≥ 0` of the rows `a = n` and `a = −n − 1`. -/
lemma n19_cone_tsum_rows {f : ℤ × ℤ → ℂ} (hs : Summable fun x ↦ ‖f x‖) :
    ∑' x, f x = ∑' n : ℕ, ((∑' b, f ((n : ℤ), b)) + ∑' b, f (-((n : ℤ) + 1), b)) := by
  have hf := hs.of_norm
  rw [hf.tsum_prod]
  exact (tsum_nat_add_neg_add_one hf.prod).symm

/-- `∑_{b=−L+1}^{L} f(b) = ∑_{m<L} (f(−m) + f(m + 1))`. -/
lemma n19_cone_sum_Icc {M : Type*} [AddCommMonoid M] (f : ℤ → M) (L : ℕ) :
    ∑ b ∈ Icc (-(L : ℤ) + 1) L, f b = ∑ m ∈ range L, (f (-(m : ℤ)) + f (m + 1)) := by
  induction L with
  | zero => simp
  | succ L ih =>
    have h : Icc (-((L + 1 : ℕ) : ℤ) + 1) ((L + 1 : ℕ) : ℤ) =
        insert (-(L : ℤ)) (insert ((L : ℤ) + 1) (Icc (-(L : ℤ) + 1) L)) := by
      ext x; simp only [mem_Icc, mem_insert]; push_cast; omega
    rw [h, sum_insert (by simp only [mem_insert, mem_Icc]; omega),
      sum_insert (by simp only [mem_Icc]; omega), ih, sum_range_succ]
    abel

/-- A series over `ℕ` split into the residue classes modulo `5`. -/
lemma n19_cone_tsum_mod5 {f : ℕ → ℂ} (hf : Summable f) :
    ∑' n, f n = ∑' m, f (5 * m) + ∑' m, f (5 * m + 1) + ∑' m, f (5 * m + 2) +
      ∑' m, f (5 * m + 3) + ∑' m, f (5 * m + 4) := by
  rw [Nat.sumByResidueClasses hf 5]
  refine (Fin.sum_univ_five fun j : Fin 5 ↦ ∑' m, f (j.val + 5 * m)).trans ?_
  have h : ∀ r : ℕ, ∑' m, f (r + 5 * m) = ∑' m, f (5 * m + r) := fun r ↦
    tsum_congr fun m ↦ by rw [add_comm]
  exact congrArg₂ (· + ·) (congrArg₂ (· + ·) (congrArg₂ (· + ·) (congrArg₂ (· + ·)
    (h 0) (h 1)) (h 2)) (h 3)) (h 4)

/-! ### The `Θ` side -/

lemma n19_cone_half (n c : ℤ) (hc : c % 2 = 1) :
    2 * (n * (5 * n + c) / 2) = 5 * n ^ 2 + c * n := by
  have h : 2 ∣ n * (5 * n + c) := by
    rcases Int.emod_two_eq_zero_or_one n with h | h
    · exact Dvd.dvd.mul_right (Int.dvd_of_emod_eq_zero h) _
    · exact Dvd.dvd.mul_left (Int.dvd_of_emod_eq_zero (by omega)) _
  rw [Int.mul_ediv_cancel' h]; ring

/-- The term of the `Θ` side as a power of `q = e(τ)`. -/
lemma n19_cone_theta_term (τ u : ℂ) (c a b e : ℤ) (hu : u = c * τ / 2)
    (he : 2 * e = 5 * a ^ 2 + c * a - 2 * b ^ 2) :
    cexp (2 * π * I * ((5 * a ^ 2 - 2 * b ^ 2) * τ / 2 + a * u - b * (1 / 2))) =
      (-1) ^ b * cexp (2 * π * I * τ) ^ e := by
  have he' : (e : ℂ) = (5 * a ^ 2 + c * a - 2 * b ^ 2) / 2 := by
    have := congrArg (Int.cast : ℤ → ℂ) he
    push_cast at this
    linear_combination this / 2
  rw [← exp_pi_mul_I, ← exp_int_mul, ← exp_int_mul, ← exp_add, exp_eq_exp_iff_exists_int]
  exact ⟨-b, by rw [he', hu]; push_cast; ring⟩

/-- The `Θ` side for `u₁ = cτ/2`: the rows `a = n` and `a = −n − 1` together. -/
theorem n19_cone_theta_aux (hsg : ∀ k, sg k = if 0 ≤ k then 1 else -1) (u : ℂ) (c : ℤ)
    (hu : u = c * τ / 2) (q : ℂ) (hq : q = cexp (2 * π * I * τ)) (E : ℕ → ℤ) (K : ℕ → ℕ)
    (hE : ∀ n : ℕ, 2 * E n = 5 * (n : ℤ) ^ 2 + c * n)
    (hK : ∀ n : ℕ, 2 * (E n + K n) = 5 * ((n : ℤ) + 1) ^ 2 - c * (n + 1))
    (hs : Summable fun x : ℤ × ℤ ↦ ‖(sg (x.1 + x.2) + sg (x.1 - x.2)) / 2 *
      cexp (2 * π * I * ((5 * x.1 ^ 2 - 2 * x.2 ^ 2) * τ / 2 + x.1 * u - x.2 * (1 / 2)))‖) :
    ∑' x : ℤ × ℤ, (sg (x.1 + x.2) + sg (x.1 - x.2)) / 2 *
      cexp (2 * π * I * ((5 * x.1 ^ 2 - 2 * x.2 ^ 2) * τ / 2 + x.1 * u - x.2 * (1 / 2))) =
    ∑' n : ℕ, ∑ j ∈ Icc (-(n : ℤ)) n, (-1) ^ j * q ^ (E n - j ^ 2) * (1 - q ^ K n) := by
  have hq0 : q ≠ 0 := hq ▸ exp_ne_zero _
  rw [n19_cone_tsum_rows hs]
  refine tsum_congr fun n ↦ ?_
  refine Eq.trans (congrArg₂ (· + ·) (tsum_eq_sum (s := Icc (-(n : ℤ)) n) fun b hb ↦ ?_)
    (tsum_eq_sum (s := Icc (-(n : ℤ)) n) fun b hb ↦ ?_)) ?_
  · rw [mem_Icc] at hb
    dsimp only
    rw [hsg, hsg]; split_ifs <;> first | omega | norm_num
  · rw [mem_Icc] at hb
    dsimp only
    rw [hsg, hsg]; split_ifs <;> first | omega | norm_num
  · rw [← sum_add_distrib]
    refine sum_congr rfl fun b hb ↦ ?_
    rw [mem_Icc] at hb
    dsimp only
    rw [hsg, hsg, ite_eq_left (by omega), ite_eq_left (by omega), hsg, hsg, ite_eq_right (by omega),
      ite_eq_right (by omega), n19_cone_theta_term τ u c n b (E n - b ^ 2) hu
        (by linear_combination hE n),
      n19_cone_theta_term τ u c (-((n : ℤ) + 1)) b (E n - b ^ 2 + K n) hu
        (by linear_combination hK n), ← hq, zpow_add₀ hq0, zpow_natCast]
    ring

/-- The `Θ` side at `u₁ = τ/2`, `u₂ = 1/2`: the Hecke-type sum of `f₀`. -/
theorem n19_cone_theta0 (hsg : ∀ k, sg k = if 0 ≤ k then 1 else -1) (q : ℂ)
    (hq : q = cexp (2 * π * I * τ))
    (hs : Summable fun x : ℤ × ℤ ↦ ‖(sg (x.1 + x.2) + sg (x.1 - x.2)) / 2 *
      cexp (2 * π * I * ((5 * x.1 ^ 2 - 2 * x.2 ^ 2) * τ / 2 + x.1 * (τ / 2) -
        x.2 * (1 / 2)))‖) :
    ∑' x : ℤ × ℤ, (sg (x.1 + x.2) + sg (x.1 - x.2)) / 2 *
      cexp (2 * π * I * ((5 * x.1 ^ 2 - 2 * x.2 ^ 2) * τ / 2 + x.1 * (τ / 2) - x.2 * (1 / 2)))
    = ∑' n : ℕ, ∑ j ∈ Finset.Icc (-(n : ℤ)) n,
        (-1) ^ j * q ^ ((n : ℤ) * (5 * n + 1) / 2 - j ^ 2) * (1 - q ^ (4 * n + 2)) :=
  n19_cone_theta_aux hsg (τ / 2) 1 (by push_cast; ring) q hq
    (fun n ↦ (n : ℤ) * (5 * n + 1) / 2) (fun n ↦ 4 * n + 2)
    (fun n ↦ n19_cone_half n 1 (by norm_num))
    (fun n ↦ by rw [mul_add, n19_cone_half n 1 (by norm_num)]; push_cast; ring) hs

/-- The `Θ` side at `u₁ = 3τ/2`, `u₂ = 1/2`: the Hecke-type sum of `f₁`. -/
theorem n19_cone_theta1 (hsg : ∀ k, sg k = if 0 ≤ k then 1 else -1) (q : ℂ)
    (hq : q = cexp (2 * π * I * τ))
    (hs : Summable fun x : ℤ × ℤ ↦ ‖(sg (x.1 + x.2) + sg (x.1 - x.2)) / 2 *
      cexp (2 * π * I * ((5 * x.1 ^ 2 - 2 * x.2 ^ 2) * τ / 2 + x.1 * (3 * τ / 2) -
        x.2 * (1 / 2)))‖) :
    ∑' x : ℤ × ℤ, (sg (x.1 + x.2) + sg (x.1 - x.2)) / 2 *
      cexp (2 * π * I * ((5 * x.1 ^ 2 - 2 * x.2 ^ 2) * τ / 2 + x.1 * (3 * τ / 2) -
        x.2 * (1 / 2)))
    = ∑' n : ℕ, ∑ j ∈ Finset.Icc (-(n : ℤ)) n,
        (-1) ^ j * q ^ ((n : ℤ) * (5 * n + 3) / 2 - j ^ 2) * (1 - q ^ (2 * n + 1)) :=
  n19_cone_theta_aux hsg (3 * τ / 2) 3 (by push_cast; ring) q hq
    (fun n ↦ (n : ℤ) * (5 * n + 3) / 2) (fun n ↦ 2 * n + 1)
    (fun n ↦ n19_cone_half n 3 (by norm_num))
    (fun n ↦ by rw [mul_add, n19_cone_half n 3 (by norm_num)]; push_cast; ring) hs

/-! ### The dual side: the rows -/

/-- `T(L) = ∑_{m<L} p^{−m(m+1)/2}`. -/
def n19_cone_T (p : ℂ) (L : ℕ) : ℂ := ∑ m ∈ range L, p ^ (-((m : ℤ) * (m + 1) / 2))

/-- The term of the dual side. -/
def n19_cone_dualTerm (sg : ℤ → ℂ) (τ u : ℂ) (x : ℤ × ℤ) : ℂ :=
  (sg (2 * x.1 - 5 * x.2 + 2) + sg (2 * x.1 + 5 * x.2 + -3)) / 2 *
    cexp (2 * π * I * (-(u - x.1) ^ 2 / (10 * τ) + (1 / 2 - x.2) ^ 2 / (4 * τ)))

/-- `e(−n²/(10τ))·T(⌊(2n + 2)/5⌋)`: the part of the row `a = ±n` depending on `n` only. -/
def n19_cone_K (τ p : ℂ) (n : ℕ) : ℂ :=
  cexp (2 * π * I * (-(n : ℂ) ^ 2 / (10 * τ))) * n19_cone_T p ((2 * n + 2) / 5)

lemma n19_cone_tri (m : ℤ) : 2 * (m * (m + 1) / 2) = m * (m + 1) :=
  Int.mul_ediv_cancel' (even_iff_two_dvd.mp (Int.even_mul_succ_self m))

lemma n19_cone_G (hτ : τ ≠ 0) (u a b : ℂ) :
    cexp (2 * π * I * (-(u - a) ^ 2 / (10 * τ) + (1 / 2 - b) ^ 2 / (4 * τ))) =
      cexp (2 * π * I * (-u ^ 2 / (10 * τ))) * cexp (2 * π * I * (a * u / (5 * τ))) *
        cexp (2 * π * I * (-a ^ 2 / (10 * τ))) *
        cexp (2 * π * I * ((2 * b - 1) ^ 2 / (16 * τ))) := by
  rw [← exp_add, ← exp_add, ← exp_add]
  congr 1
  field_simp
  ring

lemma n19_cone_G_neg (hτ : τ ≠ 0) (u a b : ℂ) :
    cexp (2 * π * I * (-(u - -a) ^ 2 / (10 * τ) + (1 / 2 - b) ^ 2 / (4 * τ))) =
      cexp (2 * π * I * (-u ^ 2 / (10 * τ))) * cexp (2 * π * I * (-(a * u / (5 * τ)))) *
        cexp (2 * π * I * (-a ^ 2 / (10 * τ))) *
        cexp (2 * π * I * ((2 * b - 1) ^ 2 / (16 * τ))) := by
  rw [← exp_add, ← exp_add, ← exp_add]
  congr 1
  field_simp
  ring

/-- `e((2b − 1)²/(16τ)) = e(1/(16τ))·p^{−m(m+1)/2}` for `b = −m` and `b = m + 1`. -/
lemma n19_cone_N2 (hτ : τ ≠ 0) (b m : ℤ) (hb : b = -m ∨ b = m + 1) :
    cexp (2 * π * I * ((2 * (b : ℂ) - 1) ^ 2 / (16 * τ))) =
      cexp (2 * π * I * (1 / (16 * τ))) *
        cexp (2 * π * I * (-1 / τ / 2)) ^ (-(m * (m + 1) / 2)) := by
  have h : ((m * (m + 1) / 2 : ℤ) : ℂ) = m * (m + 1) / 2 := by
    have := congrArg (Int.cast : ℤ → ℂ) (n19_cone_tri m)
    push_cast at this
    linear_combination this / 2
  rw [← exp_int_mul, ← exp_add]
  congr 1
  rw [Int.cast_neg, h]
  rcases hb with rfl | rfl <;> · push_cast; field_simp; ring

/-- The rows `a = n` and `a = −n` of the dual side together (`n ≥ 0`). -/
lemma n19_cone_dual_row (hsg : ∀ k, sg k = if 0 ≤ k then 1 else -1) (hτ : τ ≠ 0) (u : ℂ)
    (hp : p = cexp (2 * π * I * (-1 / τ / 2))) (n : ℕ) :
    (∑' b : ℤ, n19_cone_dualTerm sg τ u ((n : ℤ), b)) +
      ∑' b : ℤ, n19_cone_dualTerm sg τ u (-(n : ℤ), b) =
    2 * cexp (2 * π * I * (-u ^ 2 / (10 * τ))) * cexp (2 * π * I * (1 / (16 * τ))) *
      ((cexp (2 * π * I * (n * u / (5 * τ))) - cexp (2 * π * I * (-(n * u / (5 * τ))))) *
        n19_cone_K τ p n) := by
  have hT : ∑ b ∈ Icc (-(((2 * n + 2) / 5 : ℕ) : ℤ) + 1) ((2 * n + 2) / 5 : ℕ),
      cexp (2 * π * I * ((2 * (b : ℂ) - 1) ^ 2 / (16 * τ))) =
      2 * cexp (2 * π * I * (1 / (16 * τ))) * n19_cone_T p ((2 * n + 2) / 5) := by
    rw [n19_cone_sum_Icc, n19_cone_T, mul_sum]
    refine sum_congr rfl fun m _ ↦ ?_
    rw [n19_cone_N2 hτ _ m (Or.inl rfl), n19_cone_N2 hτ _ m (Or.inr rfl), hp]; ring
  have h1 : ∑' b : ℤ, n19_cone_dualTerm sg τ u ((n : ℤ), b) =
      cexp (2 * π * I * (-u ^ 2 / (10 * τ))) * cexp (2 * π * I * (n * u / (5 * τ))) *
        cexp (2 * π * I * (-(n : ℂ) ^ 2 / (10 * τ))) *
      ∑ b ∈ Icc (-(((2 * n + 2) / 5 : ℕ) : ℤ) + 1) ((2 * n + 2) / 5 : ℕ),
        cexp (2 * π * I * ((2 * (b : ℂ) - 1) ^ 2 / (16 * τ))) := by
    rw [tsum_eq_sum (s := Icc (-(((2 * n + 2) / 5 : ℕ) : ℤ) + 1) ((2 * n + 2) / 5 : ℕ))
      fun b hb ↦ ?_, mul_sum]
    · refine sum_congr rfl fun b hb ↦ ?_
      rw [mem_Icc] at hb
      simp only [n19_cone_dualTerm, Int.cast_natCast]
      rw [hsg, hsg, ite_eq_left (by omega), ite_eq_left (by omega), n19_cone_G hτ]
      ring
    · rw [mem_Icc] at hb
      simp only [n19_cone_dualTerm]
      rw [hsg, hsg]; split_ifs <;> first | omega | norm_num
  have h2 : ∑' b : ℤ, n19_cone_dualTerm sg τ u (-(n : ℤ), b) =
      -(cexp (2 * π * I * (-u ^ 2 / (10 * τ))) * cexp (2 * π * I * (-(n * u / (5 * τ)))) *
        cexp (2 * π * I * (-(n : ℂ) ^ 2 / (10 * τ)))) *
      ∑ b ∈ Icc (-(((2 * n + 2) / 5 : ℕ) : ℤ) + 1) ((2 * n + 2) / 5 : ℕ),
        cexp (2 * π * I * ((2 * (b : ℂ) - 1) ^ 2 / (16 * τ))) := by
    rw [tsum_eq_sum (s := Icc (-(((2 * n + 2) / 5 : ℕ) : ℤ) + 1) ((2 * n + 2) / 5 : ℕ))
      fun b hb ↦ ?_, mul_sum]
    · refine sum_congr rfl fun b hb ↦ ?_
      rw [mem_Icc] at hb
      simp only [n19_cone_dualTerm, Int.cast_neg, Int.cast_natCast]
      rw [hsg, hsg, ite_eq_right (by omega), ite_eq_right (by omega), n19_cone_G_neg hτ]
      ring
    · rw [mem_Icc] at hb
      simp only [n19_cone_dualTerm]
      rw [hsg, hsg]; split_ifs <;> first | omega | norm_num
  rw [h1, h2, hT, n19_cone_K]
  ring

/-- The dual side as a series over `n ≥ 0`. -/
theorem n19_cone_dual_rows (hsg : ∀ k, sg k = if 0 ≤ k then 1 else -1) (hτ : τ ≠ 0) (u : ℂ)
    (hp : p = cexp (2 * π * I * (-1 / τ / 2)))
    (hs : Summable fun x : ℤ × ℤ ↦ ‖n19_cone_dualTerm sg τ u x‖) :
    Summable (fun n : ℕ ↦ (cexp (2 * π * I * (n * u / (5 * τ))) -
      cexp (2 * π * I * (-(n * u / (5 * τ))))) * n19_cone_K τ p n) ∧
    ∑' x : ℤ × ℤ, n19_cone_dualTerm sg τ u x =
      2 * cexp (2 * π * I * (-u ^ 2 / (10 * τ))) * cexp (2 * π * I * (1 / (16 * τ))) *
        ∑' n : ℕ, (cexp (2 * π * I * (n * u / (5 * τ))) -
          cexp (2 * π * I * (-(n * u / (5 * τ))))) * n19_cone_K τ p n := by
  have hf := hs.of_norm
  have hrow := n19_cone_dual_row hsg hτ u hp
  have hC : 2 * cexp (2 * π * I * (-u ^ 2 / (10 * τ))) * cexp (2 * π * I * (1 / (16 * τ))) ≠ 0 :=
    mul_ne_zero (mul_ne_zero two_ne_zero (exp_ne_zero _)) (exp_ne_zero _)
  have hsum : Summable fun n : ℕ ↦ 2 * cexp (2 * π * I * (-u ^ 2 / (10 * τ))) *
      cexp (2 * π * I * (1 / (16 * τ))) * ((cexp (2 * π * I * (n * u / (5 * τ))) -
      cexp (2 * π * I * (-(n * u / (5 * τ))))) * n19_cone_K τ p n) :=
    hf.prod.nat_add_neg.congr fun n ↦ hrow n
  refine ⟨(summable_mul_left_iff hC).mp hsum, ?_⟩
  have h0 : ∑' b : ℤ, n19_cone_dualTerm sg τ u (0, b) = 0 := by
    have h := hrow 0
    simp only [Nat.cast_zero, neg_zero, zero_mul, zero_div, mul_zero, sub_self] at h
    linear_combination h / 2
  have h := tsum_nat_add_neg hf.prod
  rw [h0, add_zero, ← hf.tsum_prod] at h
  rw [← tsum_mul_left, ← h]
  exact tsum_congr fun n ↦ (hrow n)

/-! ### The dual side: residues modulo `5` -/

lemma n19_cone_norm_p (hτ : 0 < τ.im) : ‖cexp (2 * π * I * (-1 / τ / 2))‖ < 1 := by
  have hτ0 : τ ≠ 0 := by rintro rfl; simp at hτ
  have h1 : 2 * π * I * (-1 / τ / 2) = ((-π : ℝ) : ℂ) * (I * τ⁻¹) := by
    push_cast; field_simp
  rw [norm_exp, Real.exp_lt_one_iff, h1, re_ofReal_mul, I_mul_re, inv_im]
  have h2 : 0 < normSq τ := normSq_pos.mpr hτ0
  have h3 : 0 < τ.im / normSq τ := div_pos hτ h2
  have h4 := Real.pi_pos
  rw [neg_div, neg_neg]
  nlinarith

lemma n19_cone_N1 (hτ : τ ≠ 0) (hp : p = cexp (2 * π * I * (-1 / τ / 2))) (n k : ℕ) (ρ : ℂ)
    (h : (n : ℂ) ^ 2 = ρ + 5 * k) :
    cexp (2 * π * I * (-(n : ℂ) ^ 2 / (10 * τ))) = cexp (2 * π * I * (-ρ / (10 * τ))) * p ^ k := by
  rw [hp, ← exp_nat_mul, ← exp_add, h]
  congr 1
  field_simp
  ring

lemma n19_cone_K1 (hτ : τ ≠ 0) (hp : p = cexp (2 * π * I * (-1 / τ / 2))) (m : ℕ) :
    n19_cone_K τ p (5 * m + 1) = cexp (2 * π * I * (-1 / (10 * τ))) *
      (p ^ (5 * m ^ 2 + 2 * m) * n19_cone_T p (2 * m)) := by
  rw [n19_cone_K, n19_cone_N1 hτ hp (5 * m + 1) (5 * m ^ 2 + 2 * m) 1 (by push_cast; ring),
    show (2 * (5 * m + 1) + 2) / 5 = 2 * m by omega]
  ring

lemma n19_cone_K2 (hτ : τ ≠ 0) (hp : p = cexp (2 * π * I * (-1 / τ / 2))) (m : ℕ) :
    n19_cone_K τ p (5 * m + 2) = cexp (2 * π * I * (-4 / (10 * τ))) *
      (p ^ (5 * m ^ 2 + 4 * m) * n19_cone_T p (2 * m + 1)) := by
  rw [n19_cone_K, n19_cone_N1 hτ hp (5 * m + 2) (5 * m ^ 2 + 4 * m) 4 (by push_cast; ring),
    show (2 * (5 * m + 2) + 2) / 5 = 2 * m + 1 by omega]
  ring

lemma n19_cone_K3 (hτ : τ ≠ 0) (hp : p = cexp (2 * π * I * (-1 / τ / 2))) (m : ℕ) :
    n19_cone_K τ p (5 * m + 3) = cexp (2 * π * I * (-4 / (10 * τ))) *
      (p ^ (5 * m ^ 2 + 6 * m + 1) * n19_cone_T p (2 * m + 1)) := by
  rw [n19_cone_K, n19_cone_N1 hτ hp (5 * m + 3) (5 * m ^ 2 + 6 * m + 1) 4 (by push_cast; ring),
    show (2 * (5 * m + 3) + 2) / 5 = 2 * m + 1 by omega]
  ring

lemma n19_cone_K4 (hτ : τ ≠ 0) (hp : p = cexp (2 * π * I * (-1 / τ / 2))) (m : ℕ) :
    n19_cone_K τ p (5 * m + 4) = cexp (2 * π * I * (-1 / (10 * τ))) *
      (p ^ (5 * m ^ 2 + 8 * m + 3) * n19_cone_T p (2 * m + 2)) := by
  rw [n19_cone_K, n19_cone_N1 hτ hp (5 * m + 4) (5 * m ^ 2 + 8 * m + 3) 1 (by push_cast; ring),
    show (2 * (5 * m + 4) + 2) / 5 = 2 * m + 2 by omega]
  ring

lemma n19_cone_pow_tri (hp0 : p ≠ 0) (k e j : ℕ) (h : 2 * k = 2 * e + j * (j + 1)) :
    p ^ k * p ^ (-((j : ℤ) * (j + 1) / 2)) = p ^ e := by
  have h' : 2 * (k : ℤ) = 2 * e + j * (j + 1) := by exact_mod_cast h
  have h1 : (j : ℤ) * (j + 1) / 2 = k - e :=
    Int.ediv_eq_of_eq_mul_right two_ne_zero (by linear_combination -h')
  rw [h1, ← zpow_natCast p k, ← zpow_add₀ hp0, ← zpow_natCast p e]
  congr 1
  ring

lemma n19_cone_J (hp0 : p ≠ 0) (j e : ℤ) (h : e = 3 * j ^ 2 + j) :
    ((p ^ 2) ^ 3) ^ zChoose2 j * ((p ^ 2) ^ 2) ^ j = p ^ e := by
  rw [← pow_mul, ← pow_mul, ← zpow_natCast p (2 * 3), ← zpow_natCast p (2 * 2), ← zpow_mul,
    ← zpow_mul, ← zpow_add₀ hp0]
  congr 1
  push_cast
  linear_combination 3 * zChoose2_mul_two j - h

/-- Euler's pentagonal number theorem for `p²`, as a series over `ℕ`. -/
lemma n19_cone_pent (hp0 : p ≠ 0) (hp1 : ‖p‖ < 1) :
    HasSum (fun n : ℕ ↦ (-1) ^ n * (p ^ (3 * n ^ 2 + n) - p ^ (3 * n ^ 2 + 5 * n + 2)))
      (qPochhammerInf (p ^ 2) (p ^ 2)) := by
  have hp2 : p ^ 2 ≠ 0 := pow_ne_zero 2 hp0
  have hp2n : ‖p ^ 2‖ < 1 := by
    rw [norm_pow]; exact pow_lt_one₀ (norm_nonneg p) hp1 two_ne_zero
  have hJ := hasSum_jTheta (q := (p ^ 2) ^ 3) (z := (p ^ 2) ^ 2) (pow_ne_zero 3 hp2)
    (norm_cube_lt_one hp2n) (pow_ne_zero 2 hp2)
  rw [jTheta_cube_sq hp2 hp2n] at hJ
  have hsign : ∀ n : ℕ, (-1 : ℂ) ^ (-((n : ℤ) + 1)) = -(-1) ^ n := fun n ↦ by
    rw [zpow_neg, show ((n : ℤ) + 1) = ((n + 1 : ℕ) : ℤ) by push_cast; rfl, zpow_natCast,
      ← inv_pow, pow_succ]
    norm_num
  have h : (fun n : ℕ ↦ (-1 : ℂ) ^ n * (p ^ (3 * n ^ 2 + n) - p ^ (3 * n ^ 2 + 5 * n + 2))) =
      fun n : ℕ ↦ (-1) ^ (n : ℤ) * ((p ^ 2) ^ 3) ^ zChoose2 n * ((p ^ 2) ^ 2) ^ (n : ℤ) +
        (-1) ^ (-((n : ℤ) + 1)) * ((p ^ 2) ^ 3) ^ zChoose2 (-((n : ℤ) + 1)) *
          ((p ^ 2) ^ 2) ^ (-((n : ℤ) + 1)) := by
    funext n
    rw [mul_assoc, mul_assoc,
      n19_cone_J hp0 n ((3 * n ^ 2 + n : ℕ) : ℤ) (by push_cast; ring),
      n19_cone_J hp0 (-((n : ℤ) + 1)) ((3 * n ^ 2 + 5 * n + 2 : ℕ) : ℤ) (by push_cast; ring),
      zpow_natCast, zpow_natCast, zpow_natCast, hsign]
    ring
  rw [h]
  exact hJ.nat_add_neg_add_one

/-- The series over `n ≥ 0` in terms of the two Hecke-type sums, given the values of the
coefficient `s` on the residue classes modulo `5`. -/
theorem n19_cone_hecke (hτ : 0 < τ.im) (hp : p = cexp (2 * π * I * (-1 / τ / 2)))
    (s : ℕ → ℂ) (A B : ℂ) (hA : A ≠ 0) (hB : B ≠ 0) (h0 : ∀ m, s (5 * m) = 0)
    (h1 : ∀ m, s (5 * m + 1) = (-1) ^ m * A) (h2 : ∀ m, s (5 * m + 2) = (-1) ^ m * B)
    (h3 : ∀ m, s (5 * m + 3) = (-1) ^ m * B) (h4 : ∀ m, s (5 * m + 4) = (-1) ^ m * A)
    (hsum : Summable fun n : ℕ ↦ s n * n19_cone_K τ p n) :
    ∑' n : ℕ, s n * n19_cone_K τ p n =
      A * cexp (2 * π * I * (-1 / (10 * τ))) *
        ((∑' n : ℕ, (-1) ^ n * p ^ (5 * n ^ 2 + 2 * n) * (1 + p ^ (6 * n + 3)) *
          ∑ m ∈ Finset.range (2 * n + 1), p ^ (-((m : ℤ) * (m + 1) / 2))) -
          qPochhammerInf (p ^ 2) (p ^ 2)) +
      B * cexp (2 * π * I * (-4 / (10 * τ))) *
        ∑' n : ℕ, (-1) ^ n * p ^ (5 * n ^ 2 + 4 * n) * (1 + p ^ (2 * n + 1)) *
          ∑ m ∈ Finset.range (2 * n + 1), p ^ (-((m : ℤ) * (m + 1) / 2)) := by
  have hτ0 : τ ≠ 0 := by rintro rfl; simp at hτ
  have hp0 : p ≠ 0 := hp ▸ exp_ne_zero _
  have hp1 : ‖p‖ < 1 := hp ▸ n19_cone_norm_p hτ
  have hc1 : A * cexp (2 * π * I * (-1 / (10 * τ))) ≠ 0 := mul_ne_zero hA (exp_ne_zero _)
  have hc4 : B * cexp (2 * π * I * (-4 / (10 * τ))) ≠ 0 := mul_ne_zero hB (exp_ne_zero _)
  -- the four subseries
  have e1 : ∀ m, s (5 * m + 1) * n19_cone_K τ p (5 * m + 1) =
      A * cexp (2 * π * I * (-1 / (10 * τ))) *
        ((-1) ^ m * p ^ (5 * m ^ 2 + 2 * m) * n19_cone_T p (2 * m)) := fun m ↦ by
    rw [h1, n19_cone_K1 hτ0 hp]; ring
  have e2 : ∀ m, s (5 * m + 2) * n19_cone_K τ p (5 * m + 2) =
      B * cexp (2 * π * I * (-4 / (10 * τ))) *
        ((-1) ^ m * p ^ (5 * m ^ 2 + 4 * m) * n19_cone_T p (2 * m + 1)) := fun m ↦ by
    rw [h2, n19_cone_K2 hτ0 hp]; ring
  have e3 : ∀ m, s (5 * m + 3) * n19_cone_K τ p (5 * m + 3) =
      B * cexp (2 * π * I * (-4 / (10 * τ))) *
        ((-1) ^ m * p ^ (5 * m ^ 2 + 6 * m + 1) * n19_cone_T p (2 * m + 1)) := fun m ↦ by
    rw [h3, n19_cone_K3 hτ0 hp]; ring
  have e4 : ∀ m, s (5 * m + 4) * n19_cone_K τ p (5 * m + 4) =
      A * cexp (2 * π * I * (-1 / (10 * τ))) *
        ((-1) ^ m * p ^ (5 * m ^ 2 + 8 * m + 3) * n19_cone_T p (2 * m + 2)) := fun m ↦ by
    rw [h4, n19_cone_K4 hτ0 hp]; ring
  have e0 : ∀ m, s (5 * m) * n19_cone_K τ p (5 * m) = 0 := fun m ↦ by rw [h0, zero_mul]
  have s1 : Summable fun m : ℕ ↦ (-1) ^ m * p ^ (5 * m ^ 2 + 2 * m) * n19_cone_T p (2 * m) :=
    (summable_mul_left_iff hc1).mp ((hsum.comp_injective
      (i := fun m : ℕ ↦ 5 * m + 1) fun a b h ↦ by simpa using h).congr fun m ↦ e1 m)
  have s2 : Summable fun m : ℕ ↦
      (-1) ^ m * p ^ (5 * m ^ 2 + 4 * m) * n19_cone_T p (2 * m + 1) :=
    (summable_mul_left_iff hc4).mp ((hsum.comp_injective
      (i := fun m : ℕ ↦ 5 * m + 2) fun a b h ↦ by simpa using h).congr fun m ↦ e2 m)
  have s3 : Summable fun m : ℕ ↦
      (-1) ^ m * p ^ (5 * m ^ 2 + 6 * m + 1) * n19_cone_T p (2 * m + 1) :=
    (summable_mul_left_iff hc4).mp ((hsum.comp_injective
      (i := fun m : ℕ ↦ 5 * m + 3) fun a b h ↦ by simpa using h).congr fun m ↦ e3 m)
  have s4 : Summable fun m : ℕ ↦
      (-1) ^ m * p ^ (5 * m ^ 2 + 8 * m + 3) * n19_cone_T p (2 * m + 2) :=
    (summable_mul_left_iff hc1).mp ((hsum.comp_injective
      (i := fun m : ℕ ↦ 5 * m + 4) fun a b h ↦ by simpa using h).congr fun m ↦ e4 m)
  have hpent := n19_cone_pent hp0 hp1
  -- the two Hecke-type sums
  have hF1 : ∑' n : ℕ, (-1) ^ n * p ^ (5 * n ^ 2 + 4 * n) * (1 + p ^ (2 * n + 1)) *
      ∑ m ∈ Finset.range (2 * n + 1), p ^ (-((m : ℤ) * (m + 1) / 2)) =
      ∑' m : ℕ, (-1) ^ m * p ^ (5 * m ^ 2 + 4 * m) * n19_cone_T p (2 * m + 1) +
      ∑' m : ℕ, (-1) ^ m * p ^ (5 * m ^ 2 + 6 * m + 1) * n19_cone_T p (2 * m + 1) := by
    rw [← s2.tsum_add s3]
    refine tsum_congr fun m ↦ ?_
    rw [n19_cone_T]; ring
  have hF0 : ∑' n : ℕ, (-1) ^ n * p ^ (5 * n ^ 2 + 2 * n) * (1 + p ^ (6 * n + 3)) *
      ∑ m ∈ Finset.range (2 * n + 1), p ^ (-((m : ℤ) * (m + 1) / 2)) =
      ∑' m : ℕ, (-1) ^ m * p ^ (5 * m ^ 2 + 2 * m) * n19_cone_T p (2 * m) +
      ∑' m : ℕ, (-1) ^ m * p ^ (5 * m ^ 2 + 8 * m + 3) * n19_cone_T p (2 * m + 2) +
      qPochhammerInf (p ^ 2) (p ^ 2) := by
    rw [← hpent.tsum_eq, ← s1.tsum_add s4, ← (s1.add s4).tsum_add hpent.summable]
    refine tsum_congr fun m ↦ ?_
    have a1 : n19_cone_T p (2 * m + 1) = n19_cone_T p (2 * m) +
        p ^ (-(((2 * m : ℕ) : ℤ) * (((2 * m : ℕ) : ℤ) + 1) / 2)) := sum_range_succ _ _
    have a2 : n19_cone_T p (2 * m + 2) = n19_cone_T p (2 * m + 1) +
        p ^ (-(((2 * m + 1 : ℕ) : ℤ) * (((2 * m + 1 : ℕ) : ℤ) + 1) / 2)) := sum_range_succ _ _
    have b1 := n19_cone_pow_tri hp0 (5 * m ^ 2 + 2 * m) (3 * m ^ 2 + m) (2 * m) (by ring)
    have b2 := n19_cone_pow_tri hp0 (5 * m ^ 2 + 8 * m + 3) (3 * m ^ 2 + 5 * m + 2) (2 * m + 1)
      (by ring)
    have b3 : p ^ (5 * m ^ 2 + 8 * m + 3) = p ^ (5 * m ^ 2 + 2 * m) * p ^ (6 * m + 3) := by ring
    change _ * n19_cone_T p (2 * m + 1) = _
    rw [a2, a1]
    rw [b3] at b2 ⊢
    linear_combination (-1) ^ m * b1 - (-1) ^ m * b2
  rw [n19_cone_tsum_mod5 hsum, hF0, hF1]
  simp only [e0, e1, e2, e3, e4, tsum_zero, zero_add, tsum_mul_left]
  ring

/-! ### The dual side: the coefficients `sin(2πac/5)` -/

lemma n19_cone_exp_sub (x : ℝ) :
    cexp (2 * π * I * x) - cexp (2 * π * I * (-x)) = 2 * I * (Real.sin (2 * π * x) : ℝ) := by
  have h1 : 2 * π * I * x = ((2 * π * x : ℝ) : ℂ) * I := by push_cast; ring
  have h2 : 2 * π * I * (-x) = ((-(2 * π * x) : ℝ) : ℂ) * I := by push_cast; ring
  rw [h1, h2, exp_mul_I, exp_mul_I, ← ofReal_cos, ← ofReal_sin, ← ofReal_cos, ← ofReal_sin,
    Real.cos_neg, Real.sin_neg]
  push_cast
  ring

lemma n19_cone_sin (c m r : ℕ) (hc : Odd c) (x : ℝ) (hx : Real.sin (c * r * π / 5) = x) :
    ((Real.sin (2 * π * ((c : ℝ) / 2 * ((5 * m + r : ℕ) : ℝ) / 5)) : ℝ) : ℂ) =
      (-1) ^ m * (x : ℂ) := by
  have h : 2 * π * ((c : ℝ) / 2 * ((5 * m + r : ℕ) : ℝ) / 5) =
      c * r * π / 5 + (c * m : ℕ) * π := by push_cast; ring
  rw [h, Real.sin_add_nat_mul_pi, hx, pow_mul, hc.neg_one_pow]
  push_cast
  ring

/-- The dual side for `u₁ = cτ/2` as a series over `n ≥ 0` with coefficients `sin(πcn/5)`. -/
theorem n19_cone_dual_aux (hsg : ∀ k, sg k = if 0 ≤ k then 1 else -1) (hτ : τ ≠ 0) (c : ℕ)
    (u : ℂ) (hu : u = c * τ / 2) (hp : p = cexp (2 * π * I * (-1 / τ / 2)))
    (hs : Summable fun x : ℤ × ℤ ↦ ‖n19_cone_dualTerm sg τ u x‖) :
    Summable (fun n : ℕ ↦ ((Real.sin (2 * π * ((c : ℝ) / 2 * (n : ℝ) / 5)) : ℝ) : ℂ) *
      n19_cone_K τ p n) ∧
    ∑' x : ℤ × ℤ, n19_cone_dualTerm sg τ u x =
      4 * I * cexp (2 * π * I * (-u ^ 2 / (10 * τ))) * cexp (2 * π * I * (1 / (16 * τ))) *
        ∑' n : ℕ, ((Real.sin (2 * π * ((c : ℝ) / 2 * (n : ℝ) / 5)) : ℝ) : ℂ) *
          n19_cone_K τ p n := by
  obtain ⟨hsum, heq⟩ := n19_cone_dual_rows hsg hτ u hp hs
  have hD : ∀ n : ℕ, (cexp (2 * π * I * (n * u / (5 * τ))) -
      cexp (2 * π * I * (-(n * u / (5 * τ))))) * n19_cone_K τ p n =
      2 * I * (((Real.sin (2 * π * ((c : ℝ) / 2 * (n : ℝ) / 5)) : ℝ) : ℂ) *
        n19_cone_K τ p n) := fun n ↦ by
    have h : (n : ℂ) * u / (5 * τ) = (((c : ℝ) / 2 * (n : ℝ) / 5 : ℝ) : ℂ) := by
      rw [hu]; push_cast; field_simp
    rw [h, n19_cone_exp_sub]; ring
  simp only [hD] at hsum heq
  refine ⟨(summable_mul_left_iff (mul_ne_zero two_ne_zero I_ne_zero)).mp hsum, ?_⟩
  rw [heq, tsum_mul_left]
  ring

/-! ### The dual side: the two identities -/

/-- The dual side at `u₁ = τ/2`, `u₂ = 1/2`, `(m₁, m₂) = (2, −3)`. -/
theorem n19_cone_dual0 (hsg : ∀ k, sg k = if 0 ≤ k then 1 else -1) (hτ : 0 < τ.im)
    (hp : p = cexp (2 * π * I * (-1 / τ / 2)))
    (hs : Summable fun x : ℤ × ℤ ↦
      ‖(sg (2 * x.1 - 5 * x.2 + 2) + sg (2 * x.1 + 5 * x.2 + -3)) / 2 *
        cexp (2 * π * I * (-(τ / 2 - x.1) ^ 2 / (10 * τ) + (1 / 2 - x.2) ^ 2 / (4 * τ)))‖) :
    ∑' x : ℤ × ℤ, (sg (2 * x.1 - 5 * x.2 + 2) + sg (2 * x.1 + 5 * x.2 + -3)) / 2 *
      cexp (2 * π * I * (-(τ / 2 - x.1) ^ 2 / (10 * τ) + (1 / 2 - x.2) ^ 2 / (4 * τ)))
    = 2 * I * cexp (2 * π * I * (-τ / 40)) * cexp (2 * π * I * (1 / (16 * τ))) *
        (2 * Real.sin (π / 5) * cexp (2 * π * I * (-1 / (10 * τ))) *
          ((∑' n : ℕ, (-1) ^ n * p ^ (5 * n ^ 2 + 2 * n) * (1 + p ^ (6 * n + 3)) *
            ∑ m ∈ Finset.range (2 * n + 1), p ^ (-((m : ℤ) * (m + 1) / 2))) -
            qPochhammerInf (p ^ 2) (p ^ 2)) +
         2 * Real.sin (2 * π / 5) * cexp (2 * π * I * (-4 / (10 * τ))) *
          ∑' n : ℕ, (-1) ^ n * p ^ (5 * n ^ 2 + 4 * n) * (1 + p ^ (2 * n + 1)) *
            ∑ m ∈ Finset.range (2 * n + 1), p ^ (-((m : ℤ) * (m + 1) / 2))) := by
  have hτ0 : τ ≠ 0 := by rintro rfl; simp at hτ
  have hπ := Real.pi_pos
  have hA : ((Real.sin (π / 5) : ℝ) : ℂ) ≠ 0 := ofReal_ne_zero.mpr
    (Real.sin_pos_of_pos_of_lt_pi (by positivity) (by linarith)).ne'
  have hB : ((Real.sin (2 * π / 5) : ℝ) : ℂ) ≠ 0 := ofReal_ne_zero.mpr
    (Real.sin_pos_of_pos_of_lt_pi (by positivity) (by linarith)).ne'
  obtain ⟨hsum, heq⟩ := n19_cone_dual_aux hsg hτ0 1 (τ / 2) (by push_cast; ring) hp hs
  refine heq.trans ?_
  rw [n19_cone_hecke hτ hp _ _ _ hA hB
    (fun m ↦ by
      have h := n19_cone_sin 1 m 0 odd_one 0 (by simp)
      rwa [ofReal_zero, mul_zero] at h)
    (fun m ↦ n19_cone_sin 1 m 1 odd_one _ (by congr 1; push_cast; ring))
    (fun m ↦ n19_cone_sin 1 m 2 odd_one _ (by congr 1; push_cast; ring))
    (fun m ↦ n19_cone_sin 1 m 3 odd_one _ (by
      rw [← Real.sin_pi_sub]; congr 1; push_cast; ring))
    (fun m ↦ n19_cone_sin 1 m 4 odd_one _ (by
      rw [← Real.sin_pi_sub]; congr 1; push_cast; ring)) hsum,
    show -(τ / 2) ^ 2 / (10 * τ) = -τ / 40 by field_simp; ring]
  ring

/-- The dual side at `u₁ = 3τ/2`, `u₂ = 1/2`, `(m₁, m₂) = (2, −3)`. -/
theorem n19_cone_dual1 (hsg : ∀ k, sg k = if 0 ≤ k then 1 else -1) (hτ : 0 < τ.im)
    (hp : p = cexp (2 * π * I * (-1 / τ / 2)))
    (hs : Summable fun x : ℤ × ℤ ↦
      ‖(sg (2 * x.1 - 5 * x.2 + 2) + sg (2 * x.1 + 5 * x.2 + -3)) / 2 *
        cexp (2 * π * I * (-(3 * τ / 2 - x.1) ^ 2 / (10 * τ) +
          (1 / 2 - x.2) ^ 2 / (4 * τ)))‖) :
    ∑' x : ℤ × ℤ, (sg (2 * x.1 - 5 * x.2 + 2) + sg (2 * x.1 + 5 * x.2 + -3)) / 2 *
      cexp (2 * π * I * (-(3 * τ / 2 - x.1) ^ 2 / (10 * τ) + (1 / 2 - x.2) ^ 2 / (4 * τ)))
    = 2 * I * cexp (2 * π * I * (-9 * τ / 40)) * cexp (2 * π * I * (1 / (16 * τ))) *
        (2 * Real.sin (2 * π / 5) * cexp (2 * π * I * (-1 / (10 * τ))) *
          ((∑' n : ℕ, (-1) ^ n * p ^ (5 * n ^ 2 + 2 * n) * (1 + p ^ (6 * n + 3)) *
            ∑ m ∈ Finset.range (2 * n + 1), p ^ (-((m : ℤ) * (m + 1) / 2))) -
            qPochhammerInf (p ^ 2) (p ^ 2)) -
         2 * Real.sin (π / 5) * cexp (2 * π * I * (-4 / (10 * τ))) *
          ∑' n : ℕ, (-1) ^ n * p ^ (5 * n ^ 2 + 4 * n) * (1 + p ^ (2 * n + 1)) *
            ∑ m ∈ Finset.range (2 * n + 1), p ^ (-((m : ℤ) * (m + 1) / 2))) := by
  have hτ0 : τ ≠ 0 := by rintro rfl; simp at hτ
  have hπ := Real.pi_pos
  have hA : ((Real.sin (2 * π / 5) : ℝ) : ℂ) ≠ 0 := ofReal_ne_zero.mpr
    (Real.sin_pos_of_pos_of_lt_pi (by positivity) (by linarith)).ne'
  have hB : ((-Real.sin (π / 5) : ℝ) : ℂ) ≠ 0 := ofReal_ne_zero.mpr (neg_ne_zero.mpr
    (Real.sin_pos_of_pos_of_lt_pi (by positivity) (by linarith)).ne')
  have h3 : Odd 3 := by decide
  obtain ⟨hsum, heq⟩ := n19_cone_dual_aux hsg hτ0 3 (3 * τ / 2) (by push_cast; ring) hp hs
  refine heq.trans ?_
  rw [n19_cone_hecke hτ hp _ _ _ hA hB
    (fun m ↦ by
      have h := n19_cone_sin 3 m 0 h3 0 (by simp)
      rwa [ofReal_zero, mul_zero] at h)
    (fun m ↦ n19_cone_sin 3 m 1 h3 _ (by
      rw [← Real.sin_pi_sub]; congr 1; push_cast; ring))
    (fun m ↦ n19_cone_sin 3 m 2 h3 _ (by
      rw [← Real.sin_add_pi]; congr 1; push_cast; ring))
    (fun m ↦ n19_cone_sin 3 m 3 h3 _ (by
      rw [← Real.sin_two_pi_sub]; congr 1; push_cast; ring))
    (fun m ↦ n19_cone_sin 3 m 4 h3 _ (by
      rw [← Real.sin_sub_two_pi]; congr 1; push_cast; ring)) hsum,
    show -(3 * τ / 2) ^ 2 / (10 * τ) = -9 * τ / 40 by field_simp; ring]
  push_cast
  ring

end MockTheta.N19
