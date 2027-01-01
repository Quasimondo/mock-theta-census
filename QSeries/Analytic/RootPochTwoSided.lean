module

public import QSeries.Analytic.RootOfUnity
public import QSeries.Analytic.RadialBlocks
public import RogersRamanujan.NumberTheory.QTheory.Basic
import Mathlib.Tactic

/-!
# Two-sided block bounds for `(q; q)_N` at `q = ρξ`, `ξ` a primitive root of unity

Let `ξ` be a primitive `m`-th root of unity, `0 ≤ ρ < 1`, `q = ρξ` and `Q = ρ^{m²}`. A block of
`m` consecutive factors `1 − q^{lm+i}`, `i = 1, …, m`, is within the factor `1 ± e_l/d` of
`Π_{i=1}^m (1 − ξ^i w) = 1 − w^m = 1 − Q^{l+1}` (`w = ρ^{(l+1)m}`, `e_l = ρ^{lm}(1 − ρ^m)`,
`d = rootGap m`), and `Σ_l e_l ≤ 1`. Hence, with `P_ν = Π_{l<ν}(1 − Q^{l+1}) = (Q; Q)_ν`:

* `qPoch_root_two_sided`: there are `c, C > 0` and `ρ₀ < 1` with
  `c·P_{⌊N/m⌋} ≤ ‖(q; q)_N‖ ≤ C·P_{⌊N/m⌋}` for all `N` and `ρ₀ ≤ ρ < 1`;
* `norm_qChoose_root_le`: `‖[A + B; A]_q‖ ≤ (C/c²)·binom(⌊A/m⌋ + ⌊B/m⌋, ⌊A/m⌋)`;
* `qChoose_real_le_choose`: `0 ≤ [n; k]_Q ≤ binom(n, k)` for `0 ≤ Q ≤ 1`;
* `pow_tri_mul_prod_le`: if `mν ≤ N` and `0 ≤ ρ ≤ 1`, then
  `ρ^{N(N+1)/2}·P_ν ≤ (2ν + 1)/4^ν` (pair the factor `1 − Q^j` with `Q^{j−1/2}` and use
  `1 − x^{2j} ≤ (2j/(2j − 1))(1 − x^{2j−1})` and `(1 − y)y ≤ 1/4`).
-/

@[expose] public section

open Finset
open scoped QTheory

noncomputable section

namespace QSeries.Analytic

/-- `(q; q)_N = Π_{i<N}(1 − q^{i+1})`. -/
lemma qPoch_self_eq_prod {R : Type*} [CommRing R] (q : R) (N : ℕ) :
    (q; q)_N = ∏ i ∈ range N, (1 - q ^ (i + 1)) :=
  prod_congr rfl fun i _ ↦ by rw [pow_succ']

/-- `Π_{i<m}(1 − wξ^{i+1}) = 1 − w^m` for a primitive `m`-th root of unity `ξ`. -/
lemma prod_one_sub_mul_root {m : ℕ} {ξ : ℂ} (hξ : IsPrimitiveRoot ξ m) (hm : 0 < m) (w : ℂ) :
    ∏ i ∈ range m, (1 - w * ξ ^ (i + 1)) = 1 - w ^ m := by
  have h := hξ.pow_sub_pow_eq_prod_sub_mul (1 : ℂ) w hm
  rw [one_pow] at h
  rw [h]
  have hz : ξ ≠ 0 := hξ.ne_zero hm.ne'
  have hinj : Set.InjOn (fun j : ℕ ↦ ξ ^ (j + 1)) (range m) := by
    intro i hi j hj hij
    simp only [coe_range, Set.mem_Iio] at hi hj
    have : ξ ^ i = ξ ^ j := by
      simp only [pow_succ] at hij
      exact mul_right_cancel₀ hz hij
    exact hξ.pow_inj hi hj this
  have himg : (range m).image (fun j : ℕ ↦ ξ ^ (j + 1)) = Polynomial.nthRootsFinset m (1 : ℂ) := by
    refine eq_of_subset_of_card_le ?_ ?_
    · intro μ hμ
      obtain ⟨j, -, rfl⟩ := mem_image.1 hμ
      rw [Polynomial.mem_nthRootsFinset hm, ← pow_mul, mul_comm, pow_mul, hξ.pow_eq_one, one_pow]
    · rw [card_image_of_injOn hinj, card_range, hξ.card_nthRootsFinset]
  rw [← himg, prod_image hinj]
  refine prod_congr rfl fun j _ ↦ ?_
  ring

/-- One block: `(1 − e/d)^m (1 − w^m) ≤ ‖Π_{i<m}(1 − q^{lm+i+1})‖ ≤ (1 + e/d)^m (1 − w^m)`. -/
lemma norm_root_block {m : ℕ} {ξ : ℂ} (hξ : IsPrimitiveRoot ξ m) (hm : 0 < m) {ρ : ℝ}
    (h0 : 0 ≤ ρ) (h1 : ρ ≤ 1) (hρm : 1 - ρ ^ m ≤ rootGap m) (l : ℕ) :
    (1 - ρ ^ (l * m) * (1 - ρ ^ m) / rootGap m) ^ m * (1 - (ρ ^ (m * m)) ^ (l + 1)) ≤
      ‖∏ i ∈ range m, (1 - ((ρ : ℂ) * ξ) ^ (l * m + i + 1))‖ ∧
    ‖∏ i ∈ range m, (1 - ((ρ : ℂ) * ξ) ^ (l * m + i + 1))‖ ≤
      (1 + ρ ^ (l * m) * (1 - ρ ^ m) / rootGap m) ^ m * (1 - (ρ ^ (m * m)) ^ (l + 1)) := by
  set d := rootGap m with hd
  have hd0 : 0 < d := rootGap_pos hm
  set e := ρ ^ (l * m) * (1 - ρ ^ m) with he
  have he0 : 0 ≤ e := mul_nonneg (pow_nonneg h0 _) (by linarith [pow_le_one₀ h0 h1 (n := m)])
  set w : ℝ := ρ ^ ((l + 1) * m) with hw
  have hw0 : 0 ≤ w := pow_nonneg h0 _
  have hw1 : w ≤ 1 := pow_le_one₀ h0 h1
  have hξ1 : ‖ξ‖ = 1 := hξ.norm'_eq_one hm.ne'
  -- the comparison products
  set a : ℕ → ℂ := fun i ↦ 1 - (w : ℂ) * ξ ^ (i + 1) with ha
  set b : ℕ → ℂ := fun i ↦ 1 - ((ρ : ℂ) * ξ) ^ (l * m + i + 1) with hb
  have hprod : ‖∏ i ∈ range m, a i‖ = 1 - (ρ ^ (m * m)) ^ (l + 1) := by
    rw [ha, prod_one_sub_mul_root hξ hm, ← Complex.ofReal_pow, ← Complex.ofReal_one,
      ← Complex.ofReal_sub, Complex.norm_real, Real.norm_of_nonneg]
    · rw [hw, ← pow_mul, ← pow_mul]; ring_nf
    · rw [sub_nonneg]; exact pow_le_one₀ hw0 hw1
  have hbi : ∀ i ∈ range m, (1 - e / d) * ‖a i‖ ≤ ‖b i‖ ∧ ‖b i‖ ≤ (1 + e / d) * ‖a i‖ := by
    intro i hi
    have him := mem_range.1 hi
    have hed : 0 ≤ e / d := div_nonneg he0 hd0.le
    have hq : ((ρ : ℂ) * ξ) ^ (l * m + i + 1) = ((ρ ^ (l * m + i + 1) : ℝ) : ℂ) * ξ ^ (i + 1) := by
      have hlm : ξ ^ (l * m) = 1 := by rw [mul_comm, pow_mul, hξ.pow_eq_one, one_pow]
      rw [mul_pow, Complex.ofReal_pow, show l * m + i + 1 = l * m + (i + 1) by ring, pow_add ξ,
        hlm, one_mul]
    rcases Nat.lt_or_ge (i + 1) m with hlt | hge
    · have hnd : ¬ m ∣ i + 1 := fun h ↦ by
        have := Nat.le_of_dvd (by omega) h; omega
      have hga : d ≤ ‖a i‖ := by
        have := rootGap_le_norm_one_sub_pow_mul hm hξ hnd hw0
        simpa [ha, mul_comm] using this
      have hdiff : ‖b i - a i‖ ≤ e := by
        simp only [hb, ha, hq]
        rw [show (1 - ((ρ ^ (l * m + i + 1) : ℝ) : ℂ) * ξ ^ (i + 1)) - (1 - (w : ℂ) * ξ ^ (i + 1))
            = (((w - ρ ^ (l * m + i + 1)) : ℝ) : ℂ) * ξ ^ (i + 1) by push_cast; ring,
          norm_mul, norm_pow, hξ1, one_pow, mul_one, Complex.norm_real, Real.norm_eq_abs]
        have h2 : w ≤ ρ ^ (l * m + i + 1) := by
          rw [hw]; exact pow_le_pow_of_le_one h0 h1 (by nlinarith)
        have e1 : ρ ^ (l * m + i + 1) = ρ ^ (l * m) * ρ ^ (i + 1) := by rw [← pow_add, add_assoc]
        have e2 : ρ ^ ((l + 1) * m) = ρ ^ (l * m) * ρ ^ m := by rw [← pow_add]; ring_nf
        rw [abs_of_nonpos (by linarith), neg_sub, he, hw, e1, e2]
        have : ρ ^ m ≤ ρ ^ (i + 1) := pow_le_pow_of_le_one h0 h1 hlt.le
        have : ρ ^ (i + 1) ≤ 1 := pow_le_one₀ h0 h1
        have : 0 ≤ ρ ^ (l * m) := pow_nonneg h0 _
        nlinarith
      have hea : e ≤ e / d * ‖a i‖ := by
        rw [div_mul_eq_mul_div, le_div_iff₀ hd0]; exact mul_le_mul_of_nonneg_left hga he0
      have hexp : (1 - e / d) * ‖a i‖ = ‖a i‖ - e / d * ‖a i‖ := by ring
      have hexp2 : (1 + e / d) * ‖a i‖ = ‖a i‖ + e / d * ‖a i‖ := by ring
      constructor
      · have h3 : ‖a i‖ - ‖b i‖ ≤ ‖b i - a i‖ := by
          rw [norm_sub_rev (b i)]; exact norm_sub_norm_le _ _
        linarith
      · have h3 : ‖b i‖ ≤ ‖a i‖ + ‖b i - a i‖ := by
          have := norm_add_le (a i) (b i - a i)
          rwa [add_sub_cancel] at this
        linarith
    · have hi1 : i + 1 = m := by omega
      have hab : b i = a i := by
        simp only [hb, ha, hq, hi1, hw]
        congr 3
        rw [show l * m + i + 1 = (l + 1) * m by rw [add_mul, one_mul, ← hi1]; ring]
      rw [hab]
      constructor
      · nlinarith [norm_nonneg (a i)]
      · nlinarith [norm_nonneg (a i)]
  rw [norm_prod]
  constructor
  · calc (1 - e / d) ^ m * (1 - (ρ ^ (m * m)) ^ (l + 1))
        = ∏ i ∈ range m, ((1 - e / d) * ‖a i‖) := by
          rw [prod_mul_distrib, prod_const, card_range, ← norm_prod, hprod]
      _ ≤ ∏ i ∈ range m, ‖b i‖ := by
          have hpos : 0 ≤ 1 - e / d := by
            rw [sub_nonneg, div_le_one hd0, he]
            calc ρ ^ (l * m) * (1 - ρ ^ m) ≤ 1 * (1 - ρ ^ m) :=
                  mul_le_mul_of_nonneg_right (pow_le_one₀ h0 h1)
                    (by linarith [pow_le_one₀ h0 h1 (n := m)])
              _ ≤ d := by linarith
          exact Finset.prod_le_prod₀ (fun i _ ↦ mul_nonneg hpos (norm_nonneg _))
            fun i hi ↦ (hbi i hi).1
  · calc ∏ i ∈ range m, ‖b i‖ ≤ ∏ i ∈ range m, ((1 + e / d) * ‖a i‖) :=
          Finset.prod_le_prod₀ (fun i _ ↦ norm_nonneg _) fun i hi ↦ (hbi i hi).2
      _ = (1 + e / d) ^ m * (1 - (ρ ^ (m * m)) ^ (l + 1)) := by
          rw [prod_mul_distrib, prod_const, card_range, ← norm_prod, hprod]

lemma one_sub_ge_exp_neg_two_mul {x : ℝ} (h0 : 0 ≤ x) (h1 : x ≤ 1 / 2) :
    Real.exp (-(2 * x)) ≤ 1 - x := by
  have h2 : 0 < 1 + 2 * x := by linarith
  have h3 : Real.exp (-(2 * x)) * (1 + 2 * x) ≤ 1 := by
    have := Real.add_one_le_exp (2 * x)
    have h4 : Real.exp (-(2 * x)) * Real.exp (2 * x) = 1 := by
      rw [← Real.exp_add]; simp
    nlinarith [Real.exp_pos (-(2 * x))]
  have h5 : 1 ≤ (1 - x) * (1 + 2 * x) := by nlinarith
  nlinarith [Real.exp_pos (-(2 * x))]

/-- `Σ_{l<ν} ρ^{lm}(1 − ρ^m) = 1 − ρ^{νm} ≤ 1`. -/
lemma sum_pow_mul_one_sub_le {ρ : ℝ} (h0 : 0 ≤ ρ) (m ν : ℕ) :
    ∑ l ∈ range ν, ρ ^ (l * m) * (1 - ρ ^ m) ≤ 1 := by
  have : ∑ l ∈ range ν, ρ ^ (l * m) * (1 - ρ ^ m) = 1 - ρ ^ (ν * m) := by
    induction ν with
    | zero => simp
    | succ ν ih =>
      rw [sum_range_succ, ih, show (ν + 1) * m = ν * m + m by ring, pow_add]; ring
  rw [this]; linarith [pow_nonneg h0 (ν * m)]

/-- **Two-sided block bound**: `c·(Q; Q)_{⌊N/m⌋} ≤ ‖(q; q)_N‖ ≤ C·(Q; Q)_{⌊N/m⌋}` for
`q = ρξ`, `Q = ρ^{m²}`, uniformly in `N` and `ρ₀ ≤ ρ < 1`. -/
theorem qPoch_root_two_sided {m : ℕ} (hm : 0 < m) {ξ : ℂ} (hξ : IsPrimitiveRoot ξ m) :
    ∃ c C ρ₀ : ℝ, 0 < c ∧ 0 < C ∧ 0 ≤ ρ₀ ∧ ρ₀ < 1 ∧ ∀ ρ : ℝ, ρ₀ ≤ ρ → ρ < 1 → ∀ N : ℕ,
      c * ∏ l ∈ range (N / m), (1 - (ρ ^ (m * m)) ^ (l + 1)) ≤
        ‖(((ρ : ℂ) * ξ); ((ρ : ℂ) * ξ))_N‖ ∧
      ‖(((ρ : ℂ) * ξ); ((ρ : ℂ) * ξ))_N‖ ≤
        C * ∏ l ∈ range (N / m), (1 - (ρ ^ (m * m)) ^ (l + 1)) := by
  set d := rootGap m with hd
  have hd0 : 0 < d := rootGap_pos hm
  have hd1 : d ≤ 1 := rootGap_le_one m
  have hmR : (0 : ℝ) < m := by exact_mod_cast hm
  refine ⟨d ^ m * Real.exp (-(2 / d)) ^ m, 2 ^ m * Real.exp (1 / d) ^ m, 1 - d / (2 * m),
    by positivity, by positivity, ?_, ?_, fun ρ hρ0 hρ1 N ↦ ?_⟩
  · have : d / (2 * m) ≤ 1 := by
      rw [div_le_one (by positivity)]; have : (1 : ℝ) ≤ m := by exact_mod_cast hm
      linarith
    linarith
  · have : 0 < d / (2 * m) := by positivity
    linarith
  have h0 : 0 ≤ ρ := by
    have : d / (2 * m) ≤ 1 / 2 := by
      rw [div_le_iff₀ (by positivity)]; have : (1 : ℝ) ≤ m := by exact_mod_cast hm
      nlinarith
    linarith
  have h1 : ρ ≤ 1 := hρ1.le
  have hρm : 1 - ρ ^ m ≤ d / 2 := by
    have := one_sub_pow_le_mul h0 m
    have h2 : (m : ℝ) * (1 - ρ) ≤ d / 2 := by
      have : 1 - ρ ≤ d / (2 * m) := by linarith
      calc (m : ℝ) * (1 - ρ) ≤ m * (d / (2 * m)) := mul_le_mul_of_nonneg_left this hmR.le
        _ = d / 2 := by field_simp
    linarith
  set q : ℂ := (ρ : ℂ) * ξ with hq
  set ν := N / m with hν
  set r := N % m with hr
  have hN : N = ν * m + r := by rw [hν, hr, mul_comm]; exact (Nat.div_add_mod N m).symm
  have hrm : r < m := Nat.mod_lt _ hm
  set P := ∏ l ∈ range ν, (1 - (ρ ^ (m * m)) ^ (l + 1)) with hP
  have hP0 : 0 ≤ P := prod_nonneg fun l _ ↦ by
    rw [sub_nonneg]; exact pow_le_one₀ (pow_nonneg h0 _) (pow_le_one₀ h0 h1)
  rw [qPoch_self_eq_prod, hN, prod_range_add, prod_range_mul_blocks, norm_mul, norm_prod]
  set e : ℕ → ℝ := fun l ↦ ρ ^ (l * m) * (1 - ρ ^ m) with he
  have hblk := fun l ↦ norm_root_block hξ hm h0 h1 (by linarith) l
  have hsum := sum_pow_mul_one_sub_le h0 m ν
  have he0 : ∀ l, 0 ≤ e l := fun l ↦
    mul_nonneg (pow_nonneg h0 _) (by linarith [pow_le_one₀ h0 h1 (n := m)])
  -- the tail
  have htail : ∀ i ∈ range r, d ≤ ‖1 - q ^ (ν * m + i + 1)‖ ∧
      ‖1 - q ^ (ν * m + i + 1)‖ ≤ 2 := by
    intro i hi
    have hi' := mem_range.1 hi
    have hqj : q ^ (ν * m + i + 1) = ξ ^ (ν * m + i + 1) *
        ((ρ ^ (ν * m + i + 1) : ℝ) : ℂ) := by
      rw [hq, mul_pow, Complex.ofReal_pow]; ring
    have hnd : ¬ m ∣ ν * m + i + 1 := by
      intro h
      have : m ∣ i + 1 := by
        have := (Nat.dvd_add_right (Dvd.intro_left ν rfl)).1 (by rwa [add_assoc] at h)
        exact this
      have := Nat.le_of_dvd (by omega) this; omega
    constructor
    · rw [hqj]; exact rootGap_le_norm_one_sub_pow_mul hm hξ hnd (pow_nonneg h0 _)
    · calc ‖1 - q ^ (ν * m + i + 1)‖ ≤ ‖(1 : ℂ)‖ + ‖q ^ (ν * m + i + 1)‖ :=
            norm_sub_le _ _
        _ ≤ 1 + 1 := by
            rw [norm_one, norm_pow, hq, norm_mul, Complex.norm_real, Real.norm_of_nonneg h0,
              hξ.norm'_eq_one hm.ne', mul_one]
            gcongr; exact pow_le_one₀ h0 h1
        _ = 2 := by norm_num
  have hT0 : 0 ≤ ∏ i ∈ range r, ‖1 - q ^ (ν * m + i + 1)‖ :=
    prod_nonneg fun _ _ ↦ norm_nonneg _
  rw [← norm_prod] at hT0
  have hTlo : d ^ m ≤ ‖∏ i ∈ range r, (1 - q ^ (ν * m + i + 1))‖ := by
    rw [norm_prod]
    calc d ^ m ≤ d ^ r := pow_le_pow_of_le_one hd0.le hd1 hrm.le
      _ = ∏ i ∈ range r, d := by rw [prod_const, card_range]
      _ ≤ _ := prod_le_prod₀ (fun _ _ ↦ hd0.le) fun i hi ↦ (htail i hi).1
  have hThi : ‖∏ i ∈ range r, (1 - q ^ (ν * m + i + 1))‖ ≤ 2 ^ m := by
    rw [norm_prod]
    calc _ ≤ ∏ i ∈ range r, (2 : ℝ) :=
          prod_le_prod₀ (fun _ _ ↦ norm_nonneg _) fun i hi ↦ (htail i hi).2
      _ = 2 ^ r := by rw [prod_const, card_range]
      _ ≤ 2 ^ m := pow_le_pow_right₀ (by norm_num) hrm.le
  have hed : ∀ l, e l / d ≤ 1 / 2 := fun l ↦ by
    rw [div_le_iff₀ hd0, he]
    calc ρ ^ (l * m) * (1 - ρ ^ m) ≤ 1 * (1 - ρ ^ m) :=
          mul_le_mul_of_nonneg_right (pow_le_one₀ h0 h1) (by linarith [pow_le_one₀ h0 h1 (n := m)])
      _ ≤ 1 / 2 * d := by linarith
  have hsum' : ∑ l ∈ range ν, e l / d ≤ 1 / d := by
    rw [← sum_div]; exact div_le_div_of_nonneg_right hsum hd0.le
  have hEhi : ∏ l ∈ range ν, (1 + e l / d) ≤ Real.exp (1 / d) := by
    calc ∏ l ∈ range ν, (1 + e l / d) ≤ ∏ l ∈ range ν, Real.exp (e l / d) :=
          prod_le_prod₀ (fun l _ ↦ by have := he0 l; positivity) fun l _ ↦ by
            have := Real.add_one_le_exp (e l / d); linarith
      _ = Real.exp (∑ l ∈ range ν, e l / d) := (Real.exp_sum _ _).symm
      _ ≤ _ := Real.exp_le_exp.2 hsum'
  have hElo : Real.exp (-(2 / d)) ≤ ∏ l ∈ range ν, (1 - e l / d) := by
    calc Real.exp (-(2 / d)) ≤ Real.exp (∑ l ∈ range ν, -(2 * (e l / d))) := by
          apply Real.exp_le_exp.2
          rw [sum_neg_distrib, ← mul_sum]
          have : 2 * ∑ l ∈ range ν, e l / d ≤ 2 * (1 / d) := by linarith
          linarith [show 2 * (1 / d) = 2 / d by ring]
      _ = ∏ l ∈ range ν, Real.exp (-(2 * (e l / d))) := Real.exp_sum _ _
      _ ≤ _ := prod_le_prod₀ (fun _ _ ↦ (Real.exp_pos _).le) fun l _ ↦
          one_sub_ge_exp_neg_two_mul (div_nonneg (he0 l) hd0.le) (hed l)
  have hBlo : (∏ l ∈ range ν, (1 - e l / d)) ^ m * P ≤
      ∏ b ∈ range ν, ‖∏ j ∈ range m, (1 - q ^ (b * m + j + 1))‖ := by
    rw [← prod_pow, hP, ← prod_mul_distrib]
    exact prod_le_prod₀ (fun l _ ↦ mul_nonneg (pow_nonneg (by linarith [hed l]) _)
      (by rw [sub_nonneg]; exact pow_le_one₀ (pow_nonneg h0 _) (pow_le_one₀ h0 h1)))
      fun l _ ↦ (hblk l).1
  have hBhi : ∏ b ∈ range ν, ‖∏ j ∈ range m, (1 - q ^ (b * m + j + 1))‖ ≤
      (∏ l ∈ range ν, (1 + e l / d)) ^ m * P := by
    rw [← prod_pow, hP, ← prod_mul_distrib]
    exact prod_le_prod₀ (fun _ _ ↦ norm_nonneg _) fun l _ ↦ (hblk l).2
  have hB0 : 0 ≤ ∏ b ∈ range ν, ‖∏ j ∈ range m, (1 - q ^ (b * m + j + 1))‖ :=
    prod_nonneg fun _ _ ↦ norm_nonneg _
  have hEl0 : 0 ≤ Real.exp (-(2 / d)) := (Real.exp_pos _).le
  constructor
  · calc d ^ m * Real.exp (-(2 / d)) ^ m * P = (Real.exp (-(2 / d)) ^ m * P) * d ^ m := by ring
      _ ≤ ((∏ l ∈ range ν, (1 - e l / d)) ^ m * P) * d ^ m := by gcongr
      _ ≤ _ := mul_le_mul hBlo hTlo (by positivity) hB0
  · calc _ ≤ ((∏ l ∈ range ν, (1 + e l / d)) ^ m * P) * 2 ^ m := mul_le_mul hBhi hThi hT0
          (mul_nonneg (pow_nonneg (prod_nonneg fun l _ ↦ by have := he0 l; positivity) _) hP0)
      _ ≤ (Real.exp (1 / d) ^ m * P) * 2 ^ m := by
          gcongr
          exact prod_nonneg fun l _ ↦ by have := he0 l; positivity
      _ = _ := by ring

/-- `0 ≤ [n; k]_Q ≤ binom(n, k)` for real `0 ≤ Q ≤ 1`. -/
theorem qChoose_real_le_choose {Q : ℝ} (h0 : 0 ≤ Q) (h1 : Q ≤ 1) :
    ∀ n k : ℕ, 0 ≤ qChoose Q n k ∧ qChoose Q n k ≤ n.choose k
  | 0, k => by rcases k with _ | k <;> simp
  | n + 1, 0 => by simp
  | n + 1, k + 1 => by
    rw [qChoose_succ_succ, Nat.choose_succ_succ, Nat.cast_add]
    obtain ⟨a0, a1⟩ := qChoose_real_le_choose h0 h1 n k
    obtain ⟨b0, b1⟩ := qChoose_real_le_choose h0 h1 n (k + 1)
    have hp0 : 0 ≤ Q ^ (k + 1) := pow_nonneg h0 _
    have hp1 : Q ^ (k + 1) ≤ 1 := pow_le_one₀ h0 h1
    constructor
    · positivity
    · have : Q ^ (k + 1) * qChoose Q n (k + 1) ≤ 1 * (n.choose (k + 1) : ℝ) :=
        mul_le_mul hp1 b1 b0 zero_le_one
      linarith

/-- `Π_{l<ν}(1 − Q^{l+1})` is antitone in `ν` for `0 ≤ Q ≤ 1`. -/
lemma prod_one_sub_pow_anti {Q : ℝ} (h0 : 0 ≤ Q) (h1 : Q ≤ 1) {a b : ℕ} (hab : a ≤ b) :
    ∏ l ∈ range b, (1 - Q ^ (l + 1)) ≤ ∏ l ∈ range a, (1 - Q ^ (l + 1)) := by
  obtain ⟨c, rfl⟩ := Nat.exists_eq_add_of_le hab
  rw [prod_range_add]
  have hA : 0 ≤ ∏ l ∈ range a, (1 - Q ^ (l + 1)) :=
    prod_nonneg fun l _ ↦ by rw [sub_nonneg]; exact pow_le_one₀ h0 h1
  have hB : ∏ l ∈ range c, (1 - Q ^ (a + l + 1)) ≤ 1 :=
    prod_le_one₀ (fun l _ ↦ by rw [sub_nonneg]; exact pow_le_one₀ h0 h1)
      fun l _ ↦ by linarith [pow_nonneg h0 (a + l + 1)]
  exact mul_le_of_le_one_right hA hB

/-- **Bounds at `q = ρξ`**: one constant `K` for `‖(q; q)_N‖ ≤ K·(Q; Q)_{⌊N/m⌋}` and
`‖[A + B; A]_q‖ ≤ K·binom(⌊A/m⌋ + ⌊B/m⌋, ⌊A/m⌋)`, `Q = ρ^{m²}`, `ρ₀ ≤ ρ < 1`. -/
theorem norm_qChoose_root_le {m : ℕ} (hm : 0 < m) {ξ : ℂ} (hξ : IsPrimitiveRoot ξ m) :
    ∃ K ρ₀ : ℝ, 0 ≤ K ∧ 0 ≤ ρ₀ ∧ ρ₀ < 1 ∧ ∀ ρ : ℝ, ρ₀ ≤ ρ → ρ < 1 →
      (∀ N : ℕ, ‖(((ρ : ℂ) * ξ); ((ρ : ℂ) * ξ))_N‖ ≤
        K * ∏ l ∈ range (N / m), (1 - (ρ ^ (m * m)) ^ (l + 1))) ∧
      ∀ A B : ℕ, ‖qChoose ((ρ : ℂ) * ξ) (A + B) A‖ ≤ K * ((A / m + B / m).choose (A / m) : ℝ) := by
  obtain ⟨c, C, ρ₀, hc, hC, hρ₀0, hρ₀1, hb⟩ := qPoch_root_two_sided hm hξ
  refine ⟨max C (C / c ^ 2), ρ₀, le_max_of_le_left hC.le, hρ₀0, hρ₀1, fun ρ hρ0 hρ1 ↦ ⟨?_, ?_⟩⟩
  · intro N
    have hP0 : 0 ≤ ∏ l ∈ range (N / m), (1 - (ρ ^ (m * m)) ^ (l + 1)) :=
      prod_nonneg fun l _ ↦ by
        rw [sub_nonneg]; exact pow_le_one₀ (pow_nonneg (by linarith) _) (pow_le_one₀ (by linarith)
          hρ1.le)
    exact (hb ρ hρ0 hρ1 N).2.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) hP0)
  · intro A B
    have h0 : 0 ≤ ρ := by linarith
    set Q := ρ ^ (m * m) with hQ
    have hQ0 : 0 ≤ Q := pow_nonneg h0 _
    have hQ1 : Q < 1 := pow_lt_one₀ h0 hρ1 (by positivity)
    set P : ℕ → ℝ := fun ν ↦ ∏ l ∈ range ν, (1 - Q ^ (l + 1)) with hP
    have hPpos : ∀ ν, 0 < P ν := fun ν ↦ prod_pos fun l _ ↦ by
      rw [sub_pos]; exact pow_lt_one₀ hQ0 hQ1 (by omega)
    set q : ℂ := (ρ : ℂ) * ξ with hq
    have hid := qChoose_mul_qPochhammer_mul_qPochhammer (q := q) (Nat.le_add_right A B)
    rw [Nat.add_sub_cancel_left] at hid
    have hA := hb ρ hρ0 hρ1 A
    have hB := hb ρ hρ0 hρ1 B
    have hAB := hb ρ hρ0 hρ1 (A + B)
    have hnA : 0 < ‖(q; q)_A‖ := lt_of_lt_of_le (mul_pos hc (hPpos _)) hA.1
    have hnB : 0 < ‖(q; q)_B‖ := lt_of_lt_of_le (mul_pos hc (hPpos _)) hB.1
    have hnorm : ‖qChoose q (A + B) A‖ = ‖(q; q)_(A + B)‖ / (‖(q; q)_A‖ * ‖(q; q)_B‖) := by
      rw [← hid, norm_mul, norm_mul, mul_assoc, mul_div_assoc, div_self (by positivity), mul_one]
    -- the real identity
    have hidR := qChoose_mul_qPochhammer_mul_qPochhammer (q := Q) (Nat.le_add_right (A / m) (B / m))
    rw [Nat.add_sub_cancel_left, qPoch_self_eq_prod, qPoch_self_eq_prod, qPoch_self_eq_prod]
      at hidR
    have hs : A / m + B / m ≤ (A + B) / m := Nat.div_add_div_le_add_div
    have hPs : P ((A + B) / m) ≤ P (A / m + B / m) := prod_one_sub_pow_anti hQ0 hQ1.le hs
    obtain ⟨_, hqc⟩ := qChoose_real_le_choose hQ0 hQ1.le (A / m + B / m) (A / m)
    rw [hnorm, div_le_iff₀ (by positivity)]
    calc ‖(q; q)_(A + B)‖ ≤ C * P ((A + B) / m) := hAB.2
      _ ≤ C * P (A / m + B / m) := mul_le_mul_of_nonneg_left hPs hC.le
      _ = C * (qChoose Q (A / m + B / m) (A / m) * P (A / m) * P (B / m)) :=
          congrArg (C * ·) hidR.symm
      _ ≤ C * (((A / m + B / m).choose (A / m) : ℝ) * P (A / m) * P (B / m)) := by
          have := (hPpos (A / m)).le; have := (hPpos (B / m)).le
          gcongr
      _ = C / c ^ 2 * ((A / m + B / m).choose (A / m) : ℝ) * ((c * P (A / m)) * (c * P (B / m)))
          := by field_simp
      _ ≤ max C (C / c ^ 2) * ((A / m + B / m).choose (A / m) : ℝ) *
            (‖(q; q)_A‖ * ‖(q; q)_B‖) := by
          have hch : (0 : ℝ) ≤ ((A / m + B / m).choose (A / m) : ℝ) := Nat.cast_nonneg _
          exact mul_le_mul (mul_le_mul_of_nonneg_right (le_max_right _ _) hch)
            (mul_le_mul hA.1 hB.1 (mul_nonneg hc.le (hPpos _).le) (norm_nonneg _))
            (mul_nonneg (mul_nonneg hc.le (hPpos _).le) (mul_nonneg hc.le (hPpos _).le))
            (mul_nonneg (le_max_of_le_left hC.le) hch)

/-- `a(1 − x^{a+1}) ≤ (a + 1)(1 − x^a)` for `0 ≤ x ≤ 1`. -/
lemma mul_one_sub_pow_succ_le {x : ℝ} (h0 : 0 ≤ x) (h1 : x ≤ 1) (a : ℕ) :
    a * (1 - x ^ (a + 1)) ≤ (a + 1) * (1 - x ^ a) := by
  have hg : ∀ n : ℕ, 1 - x ^ n = (1 - x) * ∑ i ∈ range n, x ^ i := fun n ↦ by
    rw [mul_comm, ← neg_sub x 1, mul_neg, geom_sum_mul]; ring
  rw [hg, hg, sum_range_succ]
  have hsum : (a : ℝ) * x ^ a ≤ ∑ i ∈ range a, x ^ i := by
    calc (a : ℝ) * x ^ a = ∑ i ∈ range a, x ^ a := by rw [sum_const, card_range, nsmul_eq_mul]
      _ ≤ ∑ i ∈ range a, x ^ i := sum_le_sum fun i hi ↦
          pow_le_pow_of_le_one h0 h1 (mem_range.1 hi).le
  have h1x : 0 ≤ 1 - x := by linarith
  nlinarith [mul_le_mul_of_nonneg_left hsum h1x]

lemma sum_range_two_mul_add_one (n : ℕ) : ∑ l ∈ range n, (2 * l + 1) = n ^ 2 := by
  induction n with
  | zero => simp
  | succ n ih => rw [sum_range_succ, ih]; ring

lemma prod_wallis_le (n : ℕ) : ∏ l ∈ range n, ((2 * (l : ℝ) + 2) / (2 * l + 1)) ≤ 2 * n + 1 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [prod_range_succ]
    have hpos : (0 : ℝ) < 2 * n + 1 := by positivity
    have h2 : (0 : ℝ) ≤ (2 * n + 2) / (2 * n + 1) := by positivity
    calc (∏ l ∈ range n, ((2 * (l : ℝ) + 2) / (2 * l + 1))) * ((2 * n + 2) / (2 * n + 1))
        ≤ (2 * n + 1) * ((2 * n + 2) / (2 * n + 1)) := mul_le_mul_of_nonneg_right ih h2
      _ = 2 * n + 2 := by field_simp
      _ ≤ 2 * ((n + 1 : ℕ) : ℝ) + 1 := by push_cast; linarith

/-- **The main factor**: if `mν ≤ N` and `0 ≤ ρ ≤ 1`, then
`ρ^{N(N+1)/2}·Π_{l<ν}(1 − (ρ^{m²})^{l+1}) ≤ (2ν + 1)/4^ν`. -/
theorem pow_tri_mul_prod_le {ρ : ℝ} (h0 : 0 ≤ ρ) (h1 : ρ ≤ 1) {m ν N : ℕ} (hN : m * ν ≤ N) :
    ρ ^ (N * (N + 1) / 2) * ∏ l ∈ range ν, (1 - (ρ ^ (m * m)) ^ (l + 1)) ≤
      (2 * ν + 1) / 4 ^ ν := by
  set σ := Real.sqrt ρ with hσ
  have hσ0 : 0 ≤ σ := Real.sqrt_nonneg _
  have hσ1 : σ ≤ 1 := Real.sqrt_le_one.2 h1
  have hσρ : σ ^ 2 = ρ := Real.sq_sqrt h0
  set x := σ ^ (m * m) with hx
  have hx0 : 0 ≤ x := pow_nonneg hσ0 _
  have hx1 : x ≤ 1 := pow_le_one₀ hσ0 hσ1
  have hQ : ρ ^ (m * m) = x ^ 2 := by rw [hx, ← hσρ, ← pow_mul, ← pow_mul, mul_comm]
  have htri : ρ ^ (N * (N + 1) / 2) ≤ x ^ (ν ^ 2) := by
    have hd : 2 * (N * (N + 1) / 2) = N * (N + 1) :=
      Nat.mul_div_cancel' (Nat.even_mul_succ_self N).two_dvd
    rw [← hσρ, ← pow_mul, hd, hx, ← pow_mul]
    apply pow_le_pow_of_le_one hσ0 hσ1
    have : m * ν * (m * ν) ≤ N * N := Nat.mul_le_mul hN hN
    nlinarith
  have hsq : x ^ (ν ^ 2) = ∏ l ∈ range ν, x ^ (2 * l + 1) := by
    rw [prod_pow_eq_pow_sum, sum_range_two_mul_add_one]
  have hfac : ∀ l : ℕ, (1 - (x ^ 2) ^ (l + 1)) * x ^ (2 * l + 1) ≤
      ((2 * l + 2) / (2 * l + 1)) / 4 := by
    intro l
    have h := mul_one_sub_pow_succ_le hx0 hx1 (2 * l + 1)
    have hy0 : 0 ≤ x ^ (2 * l + 1) := pow_nonneg hx0 _
    have hy1 : x ^ (2 * l + 1) ≤ 1 := pow_le_one₀ hx0 hx1
    rw [← pow_mul, show 2 * (l + 1) = 2 * l + 1 + 1 by ring]
    have hpos : (0 : ℝ) < 2 * l + 1 := by positivity
    have h4 : (1 - x ^ (2 * l + 1)) * x ^ (2 * l + 1) ≤ 1 / 4 := by
      nlinarith [sq_nonneg (x ^ (2 * l + 1) - 1 / 2)]
    have h5 : (1 - x ^ (2 * l + 1 + 1)) ≤ ((2 * l + 2) / (2 * l + 1)) * (1 - x ^ (2 * l + 1)) := by
      rw [div_mul_eq_mul_div, le_div_iff₀ hpos]; push_cast at h; nlinarith
    calc (1 - x ^ (2 * l + 1 + 1)) * x ^ (2 * l + 1)
        ≤ ((2 * l + 2) / (2 * l + 1)) * (1 - x ^ (2 * l + 1)) * x ^ (2 * l + 1) :=
          mul_le_mul_of_nonneg_right h5 hy0
      _ = ((2 * l + 2) / (2 * l + 1)) * ((1 - x ^ (2 * l + 1)) * x ^ (2 * l + 1)) := by ring
      _ ≤ ((2 * l + 2) / (2 * l + 1)) * (1 / 4) := by gcongr
      _ = _ := by ring
  have hprod := prod_wallis_le ν
  have hP0 : 0 ≤ ∏ l ∈ range ν, (1 - (ρ ^ (m * m)) ^ (l + 1)) := prod_nonneg fun l _ ↦ by
    rw [sub_nonneg]; exact pow_le_one₀ (pow_nonneg h0 _) (pow_le_one₀ h0 h1)
  calc ρ ^ (N * (N + 1) / 2) * ∏ l ∈ range ν, (1 - (ρ ^ (m * m)) ^ (l + 1))
      ≤ x ^ (ν ^ 2) * ∏ l ∈ range ν, (1 - (ρ ^ (m * m)) ^ (l + 1)) :=
        mul_le_mul_of_nonneg_right htri hP0
    _ = ∏ l ∈ range ν, ((1 - (x ^ 2) ^ (l + 1)) * x ^ (2 * l + 1)) := by
        rw [hsq, hQ, ← prod_mul_distrib]; exact prod_congr rfl fun l _ ↦ by ring
    _ ≤ ∏ l ∈ range ν, (((2 * (l : ℝ) + 2) / (2 * l + 1)) / 4) :=
        prod_le_prod₀ (fun l _ ↦ mul_nonneg (by
          rw [sub_nonneg]; exact pow_le_one₀ (pow_nonneg hx0 _) (pow_le_one₀ hx0 hx1))
          (pow_nonneg hx0 _)) fun l _ ↦ hfac l
    _ = (∏ l ∈ range ν, ((2 * (l : ℝ) + 2) / (2 * l + 1))) / 4 ^ ν := by
        rw [prod_div_distrib, prod_const, card_range]
    _ ≤ (2 * ν + 1) / 4 ^ ν := by gcongr

end QSeries.Analytic
