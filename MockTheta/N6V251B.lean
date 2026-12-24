module

public import MockTheta.N6V251A
public import MockTheta.BlrRadialThm275
public import MockTheta.BlrRadialP339
import Mathlib.Tactic

/-!
# v251 Lemma P341 (2), Theorem 277 (2), Theorem 276 (3): radial limits at roots of unity

For a primitive `m`-th root of unity `ζ`, `Q = ζe^{−t}`, `0 < t ≤ 1/m`:
`‖(Q)_n‖ ≤ 2^{m−1} e^{2m/c_m} Π_{s=1}^{⌊n/m⌋} (1 − e^{−m²st})` (`n6_block_bound`), by blocks of
`m` consecutive factors, `Π_{u=1}^{m}(1 − ζ^u X) = 1 − X^m` and `‖1 − ζ^u X‖ ≥ c_m` (Lemma P339 of
v250, `bld_cm_le`). Consequences: the `O(t)` tail for bounded coefficients, the radial limits of
Cohen's `σ`, `σ*` (`n6_lemmaP341_2`), the factor-1 limits of `V_{−κ}` (`n6_theorem277_2`) and the
factor-2 limits of `u_{−κ}` from the recurrence (`n6_theorem276_3`).
-/

@[expose] public section

open Finset Filter Topology
open scoped QTheory

namespace MockTheta.N6

open MockTheta.BlrRadial MockTheta.BlrRoots MockTheta.T2

/-- `Π_{l<p} (1 − ω^l y) = 1 − y^p` for a primitive `p`-th root of unity `ω`. -/
lemma n6_prod_root {ω : ℂ} {p : ℕ} (hp : 0 < p) (hω : IsPrimitiveRoot ω p) (y : ℂ) :
    ∏ l ∈ range p, (1 - ω ^ l * y) = 1 - y ^ p := by
  have h := hω.pow_sub_pow_eq_prod_sub_mul (1 : ℂ) y hp
  rw [one_pow] at h
  rw [h]
  have himg : (range p).image (fun l ↦ ω ^ l) = Polynomial.nthRootsFinset p (1 : ℂ) := by
    refine Finset.eq_of_subset_of_card_le (fun η hη ↦ ?_) ?_
    · obtain ⟨l, -, rfl⟩ := mem_image.1 hη
      rw [Polynomial.mem_nthRootsFinset hp, ← pow_mul, mul_comm, pow_mul, hω.pow_eq_one, one_pow]
    · rw [hω.card_nthRootsFinset, card_image_of_injOn, card_range]
      intro i hi j hj hij
      exact hω.pow_inj (mem_range.1 hi) (mem_range.1 hj) hij
  rw [← himg, prod_image]
  intro i hi j hj hij
  exact hω.pow_inj (mem_range.1 hi) (mem_range.1 hj) hij

/-- `e^y − 1 ≤ 2y` for `0 ≤ y ≤ 1`. -/
lemma n6_exp_sub_one_le {y : ℝ} (h0 : 0 ≤ y) (h1 : y ≤ 1) : Real.exp y - 1 ≤ 2 * y := by
  have h := Real.exp_bound (x := y) (by rw [abs_le]; constructor <;> linarith) (n := 1) one_pos
  simp only [range_one, sum_singleton, pow_zero, Nat.factorial_zero, Nat.cast_one, div_one,
    pow_one, Nat.succ_eq_add_one, mul_one, abs_of_nonneg h0] at h
  have := (abs_le.1 h).2
  norm_num at this
  linarith

/-- One factor: `‖1 − wXE‖ ≤ ‖1 − wX‖ e^{Xδ/c}` if `‖w‖ = 1`, `0 ≤ X`, `1 ≤ E ≤ 1 + δ` and
`‖1 − wX‖ ≥ c > 0`. -/
lemma n6_factor_le {w : ℂ} (hw : ‖w‖ = 1) {X E δ c : ℝ} (hX : 0 ≤ X) (hE : 1 ≤ E)
    (hEδ : E - 1 ≤ δ) (hc : 0 < c) (hcw : c ≤ ‖1 - w * X‖) :
    ‖1 - w * X * E‖ ≤ ‖1 - w * X‖ * Real.exp (X * δ / c) := by
  have hδ : 0 ≤ δ := by linarith
  have e : (1 : ℂ) - w * X * E = (1 - w * X) - w * ((X * (E - 1) : ℝ) : ℂ) := by
    push_cast; ring
  rw [e]
  have h1 : ‖w * ((X * (E - 1) : ℝ) : ℂ)‖ ≤ X * δ := by
    rw [norm_mul, hw, one_mul, Complex.norm_real, Real.norm_of_nonneg (by nlinarith)]
    nlinarith
  have h2 : X * δ ≤ ‖1 - w * X‖ * (X * δ / c) := by
    rw [mul_div_assoc', le_div_iff₀ hc]
    nlinarith [mul_nonneg hX hδ]
  calc ‖(1 - w * X) - w * ((X * (E - 1) : ℝ) : ℂ)‖ ≤ ‖1 - w * X‖ + X * δ :=
        (norm_sub_le _ _).trans (by linarith)
    _ ≤ ‖1 - w * X‖ * (1 + X * δ / c) := by nlinarith
    _ ≤ ‖1 - w * X‖ * Real.exp (X * δ / c) := by
        gcongr; linarith [Real.add_one_le_exp (X * δ / c)]

variable {m : ℕ} {ζ : ℂ}

lemma n6_Q_pow (hζ : IsPrimitiveRoot ζ m) (t : ℝ) (s u : ℕ) :
    bld_Q ζ t ^ (s * m + u + 1) = ζ ^ (u + 1) * ((Real.exp (-((s + 1) * m * t)) : ℝ) : ℂ) *
      ((Real.exp ((m - 1 - u : ℝ) * t) : ℝ) : ℂ) := by
  rw [bld_Q, mul_pow, show s * m + u + 1 = m * s + (u + 1) by ring, pow_add ζ, pow_mul,
    hζ.pow_eq_one, one_pow, one_mul, ← Complex.ofReal_pow, ← Real.exp_nat_mul, mul_assoc,
    ← Complex.ofReal_mul, ← Real.exp_add]
  congr 3
  push_cast; ring

/-- **The block**: `‖Π_{u<m}(1 − Q^{sm+u+1})‖ ≤ (1 − X^m)·e^{2m²tX/c_m}`, `X = e^{−(s+1)mt}`. -/
lemma n6_block_le (hm : 0 < m) (hζ : IsPrimitiveRoot ζ m) {t : ℝ} (ht : 0 < t)
    (htm : m * t ≤ 1) (s : ℕ) :
    ‖∏ u ∈ range m, (1 - bld_Q ζ t ^ (s * m + u + 1))‖ ≤
      (1 - Real.exp (-(m ^ 2 * (s + 1) * t))) *
        Real.exp (2 * m ^ 2 * t * Real.exp (-((s + 1) * m * t)) / bld_cm m) := by
  set X := Real.exp (-((s + 1) * m * t))
  have hX0 : 0 ≤ X := (Real.exp_pos _).le
  have hc := bld_cm_pos hm
  have hζn : ‖ζ‖ = 1 := hζ.norm'_eq_one hm.ne'
  have hfac : ∀ u ∈ range m, ‖1 - bld_Q ζ t ^ (s * m + u + 1)‖ ≤
      ‖1 - ζ ^ (u + 1) * X‖ * Real.exp (X * (2 * m * t) / bld_cm m) := fun u hu ↦ by
    have hu' := mem_range.1 hu
    rw [n6_Q_pow hζ]
    have hE : 1 ≤ Real.exp ((m - 1 - u : ℝ) * t) := Real.one_le_exp (by
      have : (u : ℝ) + 1 ≤ m := by exact_mod_cast hu'
      nlinarith)
    by_cases hum : u + 1 = m
    · have : ((m : ℝ) - 1 - u) = 0 := by
        have : ((u : ℝ) + 1) = m := by exact_mod_cast hum
        linarith
      rw [this, zero_mul, Real.exp_zero, Complex.ofReal_one, mul_one]
      exact le_mul_of_one_le_right (norm_nonneg _) (Real.one_le_exp (by positivity))
    · refine n6_factor_le (by rw [norm_pow, hζn, one_pow]) hX0 hE ?_ hc
        (bld_cm_le hm hζ (fun h ↦ ?_) hX0)
      · have hy0 : 0 ≤ ((m : ℝ) - 1 - u) * t := by
          have : (u : ℝ) + 1 ≤ m := by exact_mod_cast hu'
          nlinarith
        have hy1 : ((m : ℝ) - 1 - u) * t ≤ m * t := by nlinarith
        linarith [n6_exp_sub_one_le hy0 (hy1.trans htm)]
      · exact hum (Nat.le_antisymm hu' (Nat.le_of_dvd (by omega) h))
  have hprod : ∏ u ∈ range m, (1 - ζ ^ (u + 1) * X) = 1 - (X : ℂ) ^ m := by
    have := n6_prod_root hm hζ (ζ * X)
    rw [mul_pow, hζ.pow_eq_one, one_mul] at this
    rw [← this]
    exact prod_congr rfl fun u _ ↦ by ring
  have hXm : (X : ℂ) ^ m = ((Real.exp (-(m ^ 2 * (s + 1) * t)) : ℝ) : ℂ) := by
    rw [← Complex.ofReal_pow, ← Real.exp_nat_mul]; congr 2; ring
  have hXm1 : Real.exp (-(m ^ 2 * (s + 1) * t)) ≤ 1 := Real.exp_le_one_iff.2 (by
    have : 0 ≤ (m : ℝ) ^ 2 * (s + 1) * t := by positivity
    linarith)
  calc ‖∏ u ∈ range m, (1 - bld_Q ζ t ^ (s * m + u + 1))‖
      ≤ ∏ u ∈ range m, ‖1 - bld_Q ζ t ^ (s * m + u + 1)‖ := Finset.norm_prod_le _ _
    _ ≤ ∏ u ∈ range m, (‖1 - ζ ^ (u + 1) * X‖ * Real.exp (X * (2 * m * t) / bld_cm m)) :=
        Finset.prod_le_prod₀ (fun _ _ ↦ norm_nonneg _) hfac
    _ = ‖∏ u ∈ range m, (1 - ζ ^ (u + 1) * X)‖ *
          Real.exp (X * (2 * m * t) / bld_cm m) ^ m := by
        rw [prod_mul_distrib, prod_const, card_range, norm_prod]
    _ = (1 - Real.exp (-(m ^ 2 * (s + 1) * t))) *
          Real.exp (2 * m ^ 2 * t * X / bld_cm m) := by
        rw [hprod, hXm, ← Complex.ofReal_one, ← Complex.ofReal_sub, Complex.norm_real,
          Real.norm_of_nonneg (by linarith), ← Real.exp_nat_mul]
        congr 2
        ring

/-- `Σ_{s<j} e^{−(s+1)a} ≤ 1/a` for `a > 0`. -/
lemma n6_sum_exp_le {a : ℝ} (ha : 0 < a) (j : ℕ) :
    ∑ s ∈ range j, Real.exp (-((s + 1) * a)) ≤ 1 / a := by
  set x := Real.exp (-a)
  have hx0 : 0 ≤ x := (Real.exp_pos _).le
  have hx1 : x < 1 := Real.exp_lt_one_iff.2 (by linarith)
  have e : ∀ s : ℕ, Real.exp (-((s + 1) * a)) = x * x ^ s := fun s ↦ by
    rw [← pow_succ', ← Real.exp_nat_mul]; congr 1; push_cast; ring
  simp_rw [e, ← mul_sum]
  have hg : ∑ s ∈ range j, x ^ s ≤ 1 / (1 - x) := by
    rw [one_div, ← tsum_geometric_of_lt_one hx0 hx1]
    exact Summable.sum_le_tsum _ (fun i _ ↦ pow_nonneg hx0 i) (summable_geometric_of_lt_one hx0 hx1)
  have h1 := bld_inv_one_sub_exp_le ha
  have h2 : x * (1 / (1 - x)) = 1 / (1 - x) - 1 := by field_simp; ring
  calc x * ∑ s ∈ range j, x ^ s ≤ x * (1 / (1 - x)) := mul_le_mul_of_nonneg_left hg hx0
    _ ≤ 1 / a := by rw [h2]; linarith

lemma n6_poch_blocks (Q : ℂ) (j : ℕ) {m : ℕ} :
    ∏ k ∈ range (j * m), (1 - Q ^ (k + 1)) =
      ∏ s ∈ range j, ∏ u ∈ range m, (1 - Q ^ (s * m + u + 1)) := by
  induction j with
  | zero => simp
  | succ j ih => rw [add_mul, one_mul, prod_range_add, ih, prod_range_succ]

/-- **The block bound** of Lemma P341 (2): for `0 < t`, `mt ≤ 1`,
`‖(Q)_n‖ ≤ 2^{m−1} e^{2m/c_m} Π_{s=1}^{⌊n/m⌋} (1 − e^{−m²st})`. -/
theorem n6_block_bound (hm : 0 < m) (hζ : IsPrimitiveRoot ζ m) {t : ℝ} (ht : 0 < t)
    (htm : m * t ≤ 1) (n : ℕ) :
    ‖(bld_Q ζ t; bld_Q ζ t)_n‖ ≤ 2 ^ (m - 1) * Real.exp (2 * m / bld_cm m) *
      ∏ s ∈ range (n / m), (1 - Real.exp (-(m ^ 2 * (s + 1) * t))) := by
  set Q := bld_Q ζ t
  have hQ1 : ‖Q‖ ≤ 1 := (bld_norm_Q_lt hm hζ ht).le
  have hc := bld_cm_pos hm
  have hmt : 0 < (m : ℝ) * t := by positivity
  set j := n / m
  set r := n % m
  have hr : r < m := Nat.mod_lt _ hm
  have hn : n = j * m + r := by rw [Nat.div_add_mod' n m]
  rw [bld_poch_eq, hn, prod_range_add, n6_poch_blocks]
  have hrem : ‖∏ u ∈ range r, (1 - Q ^ (j * m + u + 1))‖ ≤ 2 ^ (m - 1) := by
    refine (Finset.norm_prod_le _ _).trans ?_
    calc ∏ u ∈ range r, ‖1 - Q ^ (j * m + u + 1)‖ ≤ ∏ _u ∈ range r, (2 : ℝ) :=
          Finset.prod_le_prod₀ (fun _ _ ↦ norm_nonneg _) fun u _ ↦ by
            calc ‖1 - Q ^ (j * m + u + 1)‖ ≤ ‖(1 : ℂ)‖ + ‖Q ^ (j * m + u + 1)‖ := norm_sub_le _ _
              _ ≤ 1 + 1 := by
                  rw [norm_one, norm_pow]; gcongr; exact pow_le_one₀ (norm_nonneg _) hQ1
              _ = 2 := by norm_num
      _ = 2 ^ r := by rw [prod_const, card_range]
      _ ≤ 2 ^ (m - 1) := pow_le_pow_right₀ (by norm_num) (by omega)
  have hblocks : ‖∏ s ∈ range j, ∏ u ∈ range m, (1 - Q ^ (s * m + u + 1))‖ ≤
      Real.exp (2 * m / bld_cm m) *
        ∏ s ∈ range j, (1 - Real.exp (-(m ^ 2 * (s + 1) * t))) := by
    refine (Finset.norm_prod_le _ _).trans ?_
    have hP : ∀ s ∈ range j, 0 ≤ 1 - Real.exp (-(m ^ 2 * (s + 1) * t)) := fun s _ ↦ by
      have : Real.exp (-(m ^ 2 * (s + 1) * t)) ≤ 1 := Real.exp_le_one_iff.2 (by
        have : 0 ≤ (m : ℝ) ^ 2 * (s + 1) * t := by positivity
        linarith)
      linarith
    calc ∏ s ∈ range j, ‖∏ u ∈ range m, (1 - Q ^ (s * m + u + 1))‖
        ≤ ∏ s ∈ range j, ((1 - Real.exp (-(m ^ 2 * (s + 1) * t))) *
            Real.exp (2 * m ^ 2 * t * Real.exp (-((s + 1) * m * t)) / bld_cm m)) :=
          Finset.prod_le_prod₀ (fun _ _ ↦ norm_nonneg _) fun s _ ↦ n6_block_le hm hζ ht htm s
      _ = (∏ s ∈ range j, (1 - Real.exp (-(m ^ 2 * (s + 1) * t)))) *
            Real.exp (2 * m ^ 2 * t / bld_cm m *
              ∑ s ∈ range j, Real.exp (-((s + 1) * (m * t)))) := by
          rw [prod_mul_distrib, ← Real.exp_sum, mul_sum]
          congr 2
          refine sum_congr rfl fun s _ ↦ ?_
          rw [show (s + 1 : ℝ) * (m * t) = (s + 1) * m * t by ring]
          ring
      _ ≤ (∏ s ∈ range j, (1 - Real.exp (-(m ^ 2 * (s + 1) * t)))) *
            Real.exp (2 * m / bld_cm m) := by
          refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_) (prod_nonneg hP)
          calc 2 * m ^ 2 * t / bld_cm m * ∑ s ∈ range j, Real.exp (-((s + 1) * (m * t)))
              ≤ 2 * m ^ 2 * t / bld_cm m * (1 / (m * t)) :=
                mul_le_mul_of_nonneg_left (n6_sum_exp_le hmt j) (by positivity)
            _ = 2 * m / bld_cm m := by field_simp
      _ = _ := by ring
  rw [norm_mul]
  calc ‖∏ s ∈ range j, ∏ u ∈ range m, (1 - Q ^ (s * m + u + 1))‖ *
        ‖∏ u ∈ range r, (1 - Q ^ (j * m + u + 1))‖
      ≤ (Real.exp (2 * m / bld_cm m) *
          ∏ s ∈ range j, (1 - Real.exp (-(m ^ 2 * (s + 1) * t)))) * 2 ^ (m - 1) :=
        mul_le_mul hblocks hrem (norm_nonneg _) ((norm_nonneg _).trans hblocks)
    _ = _ := by ring


/-! ### The tail and the limits -/

lemma n6_one_sub_exp_le (x : ℝ) : 1 - Real.exp (-x) ≤ x := by
  linarith [Real.add_one_le_exp (-x)]

lemma n6_prod_le_one {f : ℕ → ℝ} (h0 : ∀ s, 0 ≤ f s) (h1 : ∀ s, f s ≤ 1) (J : ℕ) :
    ∏ s ∈ range J, f s ≤ 1 :=
  prod_le_one₀ (fun s _ ↦ h0 s) fun s _ ↦ h1 s

lemma n6_prod_le_first {f : ℕ → ℝ} (h0 : ∀ s, 0 ≤ f s) (h1 : ∀ s, f s ≤ 1) {J : ℕ}
    (hJ : 1 ≤ J) : ∏ s ∈ range J, f s ≤ f 0 := by
  obtain ⟨J, rfl⟩ : ∃ J', J = J' + 1 := ⟨J - 1, by omega⟩
  rw [prod_range_succ']
  exact mul_le_of_le_one_left (h0 0) (n6_prod_le_one (fun s ↦ h0 _) (fun s ↦ h1 _) J)

lemma n6_prod_le_two {f : ℕ → ℝ} (h0 : ∀ s, 0 ≤ f s) (h1 : ∀ s, f s ≤ 1) {J : ℕ}
    (hJ : 2 ≤ J) : ∏ s ∈ range J, f s ≤ f 0 * f 1 := by
  obtain ⟨J, rfl⟩ : ∃ J', J = J' + 2 := ⟨J - 2, by omega⟩
  rw [prod_range_succ', prod_range_succ']
  have := n6_prod_le_one (f := fun s ↦ f (s + 1 + 1)) (fun s ↦ h0 _) (fun s ↦ h1 _) J
  calc (∏ k ∈ range J, f (k + 1 + 1)) * f (0 + 1) * f 0 ≤ 1 * f 1 * f 0 :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right this (h0 _)) (h0 _)
    _ = f 0 * f 1 := by ring

/-- `Σ'_{n} e^{−(n+1)t} ≤ 1/t`, with summability. -/
lemma n6_summable_exp {t : ℝ} (ht : 0 < t) :
    Summable (fun n : ℕ ↦ Real.exp (-((n + 1) * t))) ∧
      ∑' n : ℕ, Real.exp (-((n + 1) * t)) ≤ 1 / t := by
  set x := Real.exp (-t)
  have hx0 : 0 ≤ x := (Real.exp_pos _).le
  have hx1 : x < 1 := Real.exp_lt_one_iff.2 (by linarith)
  have e : ∀ n : ℕ, Real.exp (-((n + 1) * t)) = x * x ^ n := fun n ↦ by
    rw [← pow_succ', ← Real.exp_nat_mul]; congr 1; push_cast; ring
  have hs : Summable (fun n : ℕ ↦ x * x ^ n) := (summable_geometric_of_lt_one hx0 hx1).mul_left x
  refine ⟨by simp_rw [e]; exact hs, ?_⟩
  refine Real.tsum_le_of_sum_range_le (fun n ↦ (Real.exp_pos _).le) fun j ↦ ?_
  have := n6_sum_exp_le ht j
  simpa only [mul_comm] using this

variable (m) in
/-- `K_m = 2^{m−1}e^{2m/c_m}`. -/
noncomputable def n6_Km : ℝ := 2 ^ (m - 1) * Real.exp (2 * m / bld_cm m)

lemma n6_Km_pos : 0 < n6_Km m := by unfold n6_Km; positivity

/-- **The tail**: for weights `‖w_n‖ ≤ A e^{−(n+1)t}` and the base `ζe^{−τ}`, `τ ≤ 2t`,
`mτ ≤ 1`, `t ≤ 1`: `Σ_{n≥m} ‖w_n (Q)_n‖ ≤ C t`. -/
lemma n6_tail (hm : 0 < m) (hζ : IsPrimitiveRoot ζ m) {A : ℝ} (hA : 0 ≤ A) :
    ∃ C, ∀ t τ : ℝ, 0 < t → 0 < τ → τ ≤ 2 * t → m * τ ≤ 1 → ∀ w : ℕ → ℂ,
      (∀ n, ‖w n‖ ≤ A * Real.exp (-((n + 1) * t))) →
      Summable (fun n ↦ ‖w n * (bld_Q ζ τ; bld_Q ζ τ)_n‖) ∧
      ∑' n, ‖w (n + m) * (bld_Q ζ τ; bld_Q ζ τ)_(n + m)‖ ≤ C * t := by
  set K := n6_Km m
  have hK := (n6_Km_pos (m := m)).le
  refine ⟨A * K * (2 * m ^ 3 + 8 * m ^ 4), fun t τ ht hτ hτt hmτ w hw ↦ ?_⟩
  set f : ℕ → ℝ := fun s ↦ 1 - Real.exp (-(m ^ 2 * (s + 1) * τ))
  have hf0 : ∀ s, 0 ≤ f s := fun s ↦ by
    have : Real.exp (-(m ^ 2 * (s + 1) * τ)) ≤ 1 := Real.exp_le_one_iff.2 (by
      have : 0 ≤ (m : ℝ) ^ 2 * (s + 1) * τ := by positivity
      linarith)
    simp only [f]; linarith
  have hf1 : ∀ s, f s ≤ 1 := fun s ↦ by
    simp only [f]; linarith [Real.exp_pos (-(m ^ 2 * (s + 1) * τ))]
  have hB : ∀ n, ‖(bld_Q ζ τ; bld_Q ζ τ)_n‖ ≤ K * ∏ s ∈ range (n / m), f s :=
    fun n ↦ n6_block_bound hm hζ hτ hmτ n
  have hterm : ∀ n, ‖w n * (bld_Q ζ τ; bld_Q ζ τ)_n‖ ≤
      A * Real.exp (-((n + 1) * t)) * (K * ∏ s ∈ range (n / m), f s) := fun n ↦ by
    rw [norm_mul]; exact mul_le_mul (hw n) (hB n) (norm_nonneg _) (by positivity)
  obtain ⟨hsE, hE⟩ := n6_summable_exp ht
  have hsum : Summable (fun n ↦ ‖w n * (bld_Q ζ τ; bld_Q ζ τ)_n‖) := by
    refine Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun n ↦ (hterm n).trans ?_)
      (hsE.mul_left (A * K))
    have := n6_prod_le_one hf0 hf1 (n / m)
    calc A * Real.exp (-((n + 1) * t)) * (K * ∏ s ∈ range (n / m), f s)
        ≤ A * Real.exp (-((n + 1) * t)) * (K * 1) := by gcongr
      _ = A * K * Real.exp (-((n + 1) * t)) := by ring
  refine ⟨hsum, ?_⟩
  have hsum' := (summable_nat_add_iff m).2 hsum
  rw [← hsum'.sum_add_tsum_nat_add m]
  have h2t := mul_le_mul_of_nonneg_left hτt (sq_nonneg (m : ℝ))
  have hf0b : f 0 ≤ 2 * m ^ 2 * t := by
    have h := n6_one_sub_exp_le (m ^ 2 * τ)
    have e : f 0 = 1 - Real.exp (-(m ^ 2 * τ)) := by
      simp only [f]; congr 3; push_cast; ring
    rw [e]; linarith
  have hf1b : f 1 ≤ 4 * m ^ 2 * t := by
    have h := n6_one_sub_exp_le (2 * (m ^ 2 * τ))
    have e : f 1 = 1 - Real.exp (-(2 * (m ^ 2 * τ))) := by
      simp only [f]; congr 3; push_cast; ring
    rw [e]; linarith
  have h1 : ∑ i ∈ range m, ‖w (i + m) * (bld_Q ζ τ; bld_Q ζ τ)_(i + m)‖ ≤
      A * K * (2 * m ^ 3) * t := by
    calc ∑ i ∈ range m, ‖w (i + m) * (bld_Q ζ τ; bld_Q ζ τ)_(i + m)‖
        ≤ ∑ _i ∈ range m, A * K * (2 * m ^ 2 * t) := sum_le_sum fun i _ ↦ by
          refine (hterm _).trans ?_
          have hJ : 1 ≤ (i + m) / m := (Nat.le_div_iff_mul_le hm).2 (by omega)
          have hp := (n6_prod_le_first hf0 hf1 hJ).trans hf0b
          have he : Real.exp (-((↑(i + m) + 1) * t)) ≤ 1 := Real.exp_le_one_iff.2 (by
            have : 0 ≤ ((↑(i + m) : ℝ) + 1) * t := by positivity
            linarith)
          calc A * Real.exp (-((↑(i + m) + 1) * t)) * (K * ∏ s ∈ range ((i + m) / m), f s)
              ≤ A * 1 * (K * (2 * m ^ 2 * t)) :=
                mul_le_mul (mul_le_mul_of_nonneg_left he hA) (mul_le_mul_of_nonneg_left hp hK)
                  (mul_nonneg hK (prod_nonneg fun s _ ↦ hf0 s)) (by positivity)
            _ = A * K * (2 * m ^ 2 * t) := by ring
      _ = A * K * (2 * m ^ 3) * t := by rw [sum_const, card_range, nsmul_eq_mul]; ring
  have h2 : ∑' i, ‖w (i + m + m) * (bld_Q ζ τ; bld_Q ζ τ)_(i + m + m)‖ ≤
      A * K * (8 * m ^ 4) * t := by
    have hb : ∀ i : ℕ, ‖w (i + m + m) * (bld_Q ζ τ; bld_Q ζ τ)_(i + m + m)‖ ≤
        A * K * (8 * m ^ 4 * t ^ 2) * Real.exp (-((i + 1) * t)) := fun i ↦ by
      refine (hterm _).trans ?_
      have hJ : 2 ≤ (i + m + m) / m := (Nat.le_div_iff_mul_le hm).2 (by omega)
      have hp := n6_prod_le_two hf0 hf1 hJ
      have hp2 : f 0 * f 1 ≤ 8 * m ^ 4 * t ^ 2 := by
        calc f 0 * f 1 ≤ (2 * m ^ 2 * t) * (4 * m ^ 2 * t) :=
              mul_le_mul hf0b hf1b (hf0 1) (by positivity)
          _ = 8 * m ^ 4 * t ^ 2 := by ring
      have he : Real.exp (-((↑(i + m + m) + 1) * t)) ≤ Real.exp (-((i + 1) * t)) :=
        Real.exp_le_exp.2 (by push_cast; nlinarith)
      calc A * Real.exp (-((↑(i + m + m) + 1) * t)) * (K * ∏ s ∈ range ((i + m + m) / m), f s)
          ≤ A * Real.exp (-((i + 1) * t)) * (K * (8 * m ^ 4 * t ^ 2)) :=
            mul_le_mul (mul_le_mul_of_nonneg_left he hA)
              (mul_le_mul_of_nonneg_left (hp.trans hp2) hK)
              (mul_nonneg hK (prod_nonneg fun s _ ↦ hf0 s)) (by positivity)
        _ = _ := by ring
    have hs2 := (summable_nat_add_iff m).2 hsum'
    calc ∑' i, ‖w (i + m + m) * (bld_Q ζ τ; bld_Q ζ τ)_(i + m + m)‖
        ≤ ∑' i : ℕ, A * K * (8 * m ^ 4 * t ^ 2) * Real.exp (-((i + 1) * t)) :=
          hs2.tsum_le_tsum hb (hsE.mul_left _)
      _ = A * K * (8 * m ^ 4 * t ^ 2) * ∑' i : ℕ, Real.exp (-((i + 1) * t)) := tsum_mul_left
      _ ≤ A * K * (8 * m ^ 4 * t ^ 2) * (1 / t) :=
          mul_le_mul_of_nonneg_left hE (by positivity)
      _ = A * K * (8 * m ^ 4) * t := by field_simp
  calc ∑ i ∈ range m, ‖w (i + m) * (bld_Q ζ τ; bld_Q ζ τ)_(i + m)‖ +
        ∑' i, ‖w (i + m + m) * (bld_Q ζ τ; bld_Q ζ τ)_(i + m + m)‖
      ≤ A * K * (2 * m ^ 3) * t + A * K * (8 * m ^ 4) * t := add_le_add h1 h2
    _ = A * K * (2 * m ^ 3 + 8 * m ^ 4) * t := by ring


/-- Polynomials are Lipschitz on the closed unit disc. -/
lemma n6_poly_lip (P : Polynomial ℂ) : ∃ L, 0 ≤ L ∧ ∀ z w : ℂ, ‖z‖ ≤ 1 → ‖w‖ ≤ 1 →
    ‖P.eval z - P.eval w‖ ≤ L * ‖z - w‖ := by
  refine ⟨∑ i ∈ range (P.natDegree + 1), ‖P.coeff i‖ * i, sum_nonneg fun _ _ ↦ by positivity,
    fun z w hz hw ↦ ?_⟩
  rw [Polynomial.eval_eq_sum_range, Polynomial.eval_eq_sum_range, ← sum_sub_distrib, sum_mul]
  refine (norm_sum_le _ _).trans (sum_le_sum fun i _ ↦ ?_)
  rw [← mul_sub, norm_mul, mul_assoc]
  refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
  rw [← geom_sum₂_mul, norm_mul]
  refine mul_le_mul_of_nonneg_right ((norm_sum_le _ _).trans ?_) (norm_nonneg _)
  calc ∑ k ∈ range i, ‖z ^ k * w ^ (i - 1 - k)‖ ≤ ∑ _k ∈ range i, (1 : ℝ) :=
        sum_le_sum fun k _ ↦ by
          rw [norm_mul, norm_pow, norm_pow]
          exact (mul_le_mul (pow_le_one₀ (norm_nonneg _) hz) (pow_le_one₀ (norm_nonneg _) hw)
            (by positivity) zero_le_one).trans_eq (one_mul 1)
    _ = i := by simp

lemma n6_eval_head (a : ℕ → ℂ) (L : ℕ) (z : ℂ) :
    (∑ n ∈ range L, Polynomial.C (a n) * Polynomial.X ^ (n + 1) *
      ((Polynomial.X : Polynomial ℂ); Polynomial.X)_n).eval z =
        ∑ n ∈ range L, a n * z ^ (n + 1) * (z; z)_n := by
  rw [← Polynomial.coe_evalRingHom, map_sum]
  refine sum_congr rfl fun n _ ↦ ?_
  rw [map_mul, map_mul, map_pow, map_qPochhammer]
  simp

lemma n6_norm_Q_sub (hm : 0 < m) (hζ : IsPrimitiveRoot ζ m) {t : ℝ} (ht : 0 ≤ t) :
    ‖bld_Q ζ t - ζ‖ ≤ t := by
  have e : bld_Q ζ t - ζ = ζ * (((Real.exp (-t) - 1 : ℝ)) : ℂ) := by
    rw [bld_Q]; push_cast; ring
  rw [e, norm_mul, hζ.norm'_eq_one hm.ne', one_mul, Complex.norm_real, Real.norm_eq_abs,
    abs_of_nonpos (by linarith [Real.exp_le_one_iff.2 (by linarith : -t ≤ 0)])]
  linarith [n6_one_sub_exp_le t]

lemma n6_norm_w (hm : 0 < m) (hζ : IsPrimitiveRoot ζ m) (t : ℝ) {A : ℝ} {a : ℕ → ℂ}
    (ha : ∀ n, ‖a n‖ ≤ A) (n : ℕ) :
    ‖a n * bld_Q ζ t ^ (n + 1)‖ ≤ A * Real.exp (-((n + 1) * t)) := by
  rw [norm_mul, norm_pow, bld_norm_Q hm hζ, ← Real.exp_nat_mul]
  refine mul_le_mul (ha n) (le_of_eq (by congr 1; push_cast; ring)) (by positivity)
    ((norm_nonneg _).trans (ha n))

/-- **Lemma P341 (2)**, first consequence: for `‖a_n‖ ≤ A`,
`Σ_n a_n Q^{n+1}(Q)_n = Σ_{n<m} a_n ζ^{n+1}(ζ)_n + O(t)`. -/
theorem n6_P341_bounded (hm : 0 < m) (hζ : IsPrimitiveRoot ζ m) {A : ℝ} (hA : 0 ≤ A)
    (a : ℕ → ℂ) (ha : ∀ n, ‖a n‖ ≤ A) :
    ∃ C, ∀ t : ℝ, 0 < t → m * t ≤ 1 →
      Summable (fun n ↦ a n * bld_Q ζ t ^ (n + 1) * (bld_Q ζ t; bld_Q ζ t)_n) ∧
      ‖∑' n, a n * bld_Q ζ t ^ (n + 1) * (bld_Q ζ t; bld_Q ζ t)_n -
        ∑ n ∈ range m, a n * ζ ^ (n + 1) * (ζ; ζ)_n‖ ≤ C * t := by
  obtain ⟨C1, hC1⟩ := n6_tail hm hζ hA
  obtain ⟨L, hL0, hL⟩ := n6_poly_lip (∑ n ∈ range m, Polynomial.C (a n) *
    Polynomial.X ^ (n + 1) * ((Polynomial.X : Polynomial ℂ); Polynomial.X)_n)
  refine ⟨C1 + L, fun t ht htm ↦ ?_⟩
  set Q := bld_Q ζ t
  obtain ⟨hs, hb⟩ := hC1 t t ht ht (by linarith) htm (fun n ↦ a n * Q ^ (n + 1))
    (n6_norm_w hm hζ t ha)
  have hs' : Summable (fun n ↦ a n * Q ^ (n + 1) * (Q; Q)_n) := hs.of_norm
  refine ⟨hs', ?_⟩
  rw [← hs'.sum_add_tsum_nat_add m]
  have hhead := hL Q ζ (bld_norm_Q_lt hm hζ ht).le (hζ.norm'_eq_one hm.ne').le
  rw [n6_eval_head, n6_eval_head] at hhead
  have hs2 : Summable (fun n ↦ ‖a (n + m) * Q ^ (n + m + 1) * (Q; Q)_(n + m)‖) :=
    (summable_nat_add_iff (f := fun n ↦ ‖a n * Q ^ (n + 1) * (Q; Q)_n‖) m).2 hs
  have htail : ‖∑' n, a (n + m) * Q ^ (n + m + 1) * (Q; Q)_(n + m)‖ ≤ C1 * t :=
    (norm_tsum_le_tsum_norm hs2).trans hb
  have hQζ := n6_norm_Q_sub hm hζ ht.le
  calc ‖∑ n ∈ range m, a n * Q ^ (n + 1) * (Q; Q)_n +
        ∑' n, a (n + m) * Q ^ (n + m + 1) * (Q; Q)_(n + m) -
          ∑ n ∈ range m, a n * ζ ^ (n + 1) * (ζ; ζ)_n‖
      = ‖(∑ n ∈ range m, a n * Q ^ (n + 1) * (Q; Q)_n -
          ∑ n ∈ range m, a n * ζ ^ (n + 1) * (ζ; ζ)_n) +
          ∑' n, a (n + m) * Q ^ (n + m + 1) * (Q; Q)_(n + m)‖ := by congr 1; abel
    _ ≤ L * t + C1 * t := (norm_add_le _ _).trans (add_le_add
        (hhead.trans (mul_le_mul_of_nonneg_left hQζ hL0)) htail)
    _ = (C1 + L) * t := by ring

/-- `σ(Q) = 1 + Σ_{n≥0} (−1)ⁿQ^{n+1}(Q)_n`. -/
noncomputable def n6_sigA (Q : ℂ) : ℂ := 1 + ∑' n : ℕ, (-1) ^ n * Q ^ (n + 1) * (Q; Q)_n

/-- `σ*(Q) = −2Σ_{n≥0} Q^{n+1}(Q²; Q²)_n`. -/
noncomputable def n6_sigsA (Q : ℂ) : ℂ := -2 * ∑' n : ℕ, Q ^ (n + 1) * (Q ^ 2; Q ^ 2)_n

lemma n6_eventually_small (hm : 0 < m) (c : ℝ) (hc : 0 < c) :
    ∀ᶠ t in 𝓝[>] (0 : ℝ), 0 < t ∧ m * t ≤ c := by
  have h : Set.Ioo (0 : ℝ) (c / m) ∈ 𝓝[>] (0 : ℝ) :=
    Ioo_mem_nhdsGT (div_pos hc (by exact_mod_cast hm))
  filter_upwards [h] with t ht
  refine ⟨ht.1, ?_⟩
  have hm' : (0 : ℝ) < m := by exact_mod_cast hm
  have := ht.2
  rw [lt_div_iff₀ hm'] at this
  linarith

lemma n6_tendsto_of_le {f : ℝ → ℂ} {L : ℂ} {C : ℝ} (hm : 0 < m)
    (h : ∀ t : ℝ, 0 < t → m * t ≤ 1 → ‖f t - L‖ ≤ C * t) : Tendsto f (𝓝[>] 0) (𝓝 L) := by
  rw [tendsto_iff_norm_sub_tendsto_zero]
  have hC : Tendsto (fun t : ℝ ↦ C * t) (𝓝[>] 0) (𝓝 0) := by
    have := ((continuous_const_mul C).tendsto 0).mono_left (nhdsWithin_le_nhds (s := Set.Ioi 0))
    rwa [mul_zero] at this
  refine squeeze_zero' (Eventually.of_forall fun _ ↦ norm_nonneg _) ?_ hC
  filter_upwards [n6_eventually_small hm 1 one_pos] with t ht
  exact h t ht.1 ht.2

/-- `σ(ζe^{−t}) → σ^{term}(ζ) = σ^{(m)}(ζ)`. -/
lemma n6_sig_tendsto (hm : 0 < m) (hζ : IsPrimitiveRoot ζ m) :
    Tendsto (fun t ↦ n6_sigA (bld_Q ζ t)) (𝓝[>] 0) (𝓝 (n6_sigM ζ m)) := by
  obtain ⟨C, hC⟩ := n6_P341_bounded hm hζ zero_le_one (fun n ↦ (-1) ^ n)
    (fun n ↦ by rw [norm_pow, norm_neg, norm_one, one_pow])
  refine n6_tendsto_of_le (C := C) hm fun t ht htm ↦ ?_
  have := (hC t ht htm).2
  rw [n6_sigA, n6_sigM, add_sub_add_left_eq_sub]
  exact this

lemma n6_continuous_poch2 (n : ℕ) : Continuous fun z : ℂ ↦ (z ^ 2; z ^ 2)_n := by
  unfold qPochhammer
  exact continuous_finsetProd _ fun k _ ↦ by fun_prop

/-- `σ*(ζe^{−t}) → σ*^{term}(ζ) = σ*^{(m)}(ζ)`. -/
lemma n6_sigs_tendsto (hm : 0 < m) (hζ : IsPrimitiveRoot ζ m) :
    Tendsto (fun t ↦ n6_sigsA (bld_Q ζ t)) (𝓝[>] 0) (𝓝 (n6_sigsM ζ m)) := by
  set ξ := ζ ^ 2
  have hξm : ξ ^ m = 1 := by rw [← pow_mul, mul_comm, pow_mul, hζ.pow_eq_one, one_pow]
  set m' := orderOf ξ
  have hm' : 0 < m' := orderOf_pos_iff.2 (isOfFinOrder_iff_pow_eq_one.2 ⟨m, hm, hξm⟩)
  have hξ : IsPrimitiveRoot ξ m' := IsPrimitiveRoot.orderOf ξ
  have hm'm : m' ≤ m := Nat.le_of_dvd hm (orderOf_dvd_of_pow_eq_one hξm)
  have hQ2 : ∀ t : ℝ, bld_Q ζ t ^ 2 = bld_Q ξ (2 * t) := fun t ↦ by
    simp only [bld_Q, ξ, mul_pow, ← Complex.ofReal_pow, ← Real.exp_nat_mul]
    congr 3; push_cast; ring
  obtain ⟨C1, hC1⟩ := n6_tail hm' hξ zero_le_one
  have key : ∀ t : ℝ, 0 < t → (m' : ℝ) * t ≤ 1 / 2 →
      Summable (fun n ↦ ‖bld_Q ζ t ^ (n + 1) * (bld_Q ζ t ^ 2; bld_Q ζ t ^ 2)_n‖) ∧
      ∑' n, ‖bld_Q ζ t ^ (n + m' + 1) * (bld_Q ζ t ^ 2; bld_Q ζ t ^ 2)_(n + m')‖ ≤ C1 * t := by
    intro t ht htm
    have hw : ∀ n : ℕ, ‖bld_Q ζ t ^ (n + 1)‖ ≤ 1 * Real.exp (-((n + 1) * t)) := fun n ↦ by
      have := n6_norm_w hm hζ t (a := fun _ ↦ (1 : ℂ)) (A := 1) (fun _ ↦ by simp) n
      simpa only [one_mul] using this
    have := hC1 t (2 * t) ht (by linarith) le_rfl (by linarith)
      (fun n ↦ bld_Q ζ t ^ (n + 1)) hw
    rw [hQ2]
    exact this
  -- the head
  set g : ℂ → ℂ := fun z ↦ ∑ n ∈ range m', z ^ (n + 1) * (z ^ 2; z ^ 2)_n with hg_def
  have hg : Continuous g := continuous_finsetSum _ fun n _ ↦
    (continuous_pow _).mul (n6_continuous_poch2 n)
  have hhead : Tendsto (fun t ↦ g (bld_Q ζ t)) (𝓝[>] 0) (𝓝 (g ζ)) :=
    (hg.tendsto ζ).comp (bld_tendsto_Q (ζ := ζ))
  -- the tail
  set T : ℝ → ℂ := fun t ↦ ∑' n : ℕ, bld_Q ζ t ^ (n + m' + 1) *
      (bld_Q ζ t ^ 2; bld_Q ζ t ^ 2)_(n + m') with hT_def
  have htail : Tendsto T (𝓝[>] 0) (𝓝 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    have hC : Tendsto (fun t : ℝ ↦ C1 * t) (𝓝[>] 0) (𝓝 0) := by
      have := ((continuous_const_mul C1).tendsto 0).mono_left
        (nhdsWithin_le_nhds (s := Set.Ioi 0))
      rwa [mul_zero] at this
    refine squeeze_zero' (Eventually.of_forall fun _ ↦ norm_nonneg _) ?_ hC
    filter_upwards [n6_eventually_small hm' (1 / 2) (by norm_num)] with t ht
    obtain ⟨hs, hb⟩ := key t ht.1 ht.2
    have hs2 : Summable (fun n ↦
        ‖bld_Q ζ t ^ (n + m' + 1) * (bld_Q ζ t ^ 2; bld_Q ζ t ^ 2)_(n + m')‖) :=
      (summable_nat_add_iff (f := fun n ↦
        ‖bld_Q ζ t ^ (n + 1) * (bld_Q ζ t ^ 2; bld_Q ζ t ^ 2)_n‖) m').2 hs
    exact (norm_tsum_le_tsum_norm hs2).trans hb
  have hsplit : ∀ᶠ t in 𝓝[>] (0 : ℝ),
      -2 * (g (bld_Q ζ t) + T t) = n6_sigsA (bld_Q ζ t) := by
    filter_upwards [n6_eventually_small hm' (1 / 2) (by norm_num)] with t ht
    obtain ⟨hs, -⟩ := key t ht.1 ht.2
    rw [n6_sigsA, ← hs.of_norm.sum_add_tsum_nat_add m']
  have hlim : n6_sigsM ζ m = -2 * (g ζ + 0) := by
    rw [add_zero, n6_sigsM]
    congr 1
    exact blc_sum_stable _ (fun n hn ↦ by
      rw [blc_poch_root hm' hξ.pow_eq_one hn,
        mul_zero]) hm'm
  rw [hlim]
  exact ((hhead.add htail).const_mul (-2)).congr' hsplit

/-- At a primitive `m`-th root: `σ^{term}(ζ) + σ*^{term}(ζ⁻¹) = 0` (Lemma P341 (1) at `M = m`). -/
lemma n6_cohen_root (hm : 0 < m) (hζ : IsPrimitiveRoot ζ m) :
    n6_sigM ζ m + n6_sigsM ζ⁻¹ m = 0 := by
  have hz : ζ ≠ 0 := hζ.ne_zero hm.ne'
  have hq : ζ⁻¹ * ζ = 1 := inv_mul_cancel₀ hz
  have h := (n6_lemmaP341_1 hq).2.2.2 m
  have hi : (ζ⁻¹) ^ m = 1 := by rw [inv_pow, hζ.pow_eq_one, inv_one]
  rw [blc_poch_root hm hi le_rfl, zero_mul] at h
  exact h

/-- **Lemma P341 (2)**, except the uniform `x`-family limit.

Scope: `ζ` is a primitive `m`-th root of unity, `0 < m` (every root of unity is one), and
`Q = ζe^{−t}` is `bld_Q ζ t`; `c_m` is `bld_cm m` of v250 Lemma P339; the product
`Π_{s=1}^{⌊n/m⌋}` is written over `s + 1`, `s < n / m`, and the bound is stated for every
`n ≥ 0`. "`O_m(t)` as `t → 0⁺`" is: there is `C` with the bound `C·t` for all `0 < t ≤ 1/m`
(the series are summable there). `σ`, `σ*` are the infinite sums `n6_sigA`, `n6_sigsA`, and
`σ^{term}(ζ)`, `σ*^{term}(ζ)` are the truncations at level `m`, `n6_sigM ζ m`, `n6_sigsM ζ m`;
`t → 0⁺` is `𝓝[>] 0`. Not covered: the last bullet (the limit of
`Σ (Q)_n Q^{n+1}(−xQ)_n`, uniformly on `|x| ≤ 1`, via v196 Theorem 206 (a)); it is
`MockTheta.N7.n7_lemmaP341_x`, and the whole of (2) is `MockTheta.N7.n7_lemmaP341_2`, which
carries the tag. -/
theorem n6_lemmaP341_2 (hm : 0 < m) (hζ : IsPrimitiveRoot ζ m) :
    (∀ t : ℝ, 0 < t → m * t ≤ 1 → ∀ n : ℕ,
      ‖(bld_Q ζ t; bld_Q ζ t)_n‖ ≤ 2 ^ (m - 1) * Real.exp (2 * m / bld_cm m) *
        ∏ s ∈ range (n / m), (1 - Real.exp (-(m ^ 2 * (s + 1) * t)))) ∧
    (∀ (a : ℕ → ℂ) (A : ℝ), (∀ n, ‖a n‖ ≤ A) → ∃ C, ∀ t : ℝ, 0 < t → m * t ≤ 1 →
      Summable (fun n ↦ a n * bld_Q ζ t ^ (n + 1) * (bld_Q ζ t; bld_Q ζ t)_n) ∧
      ‖∑' n, a n * bld_Q ζ t ^ (n + 1) * (bld_Q ζ t; bld_Q ζ t)_n -
        ∑ n ∈ range m, a n * ζ ^ (n + 1) * (ζ; ζ)_n‖ ≤ C * t) ∧
    (Tendsto (fun t ↦ n6_sigA (bld_Q ζ t)) (𝓝[>] 0) (𝓝 (n6_sigM ζ m)) ∧
      n6_sigM ζ m = -n6_sigsM ζ⁻¹ m) ∧
    (Tendsto (fun t ↦ n6_sigsA (bld_Q ζ t)) (𝓝[>] 0) (𝓝 (n6_sigsM ζ m)) ∧
      n6_sigsM ζ m = -n6_sigM ζ⁻¹ m) := by
  refine ⟨fun t ht htm n ↦ n6_block_bound hm hζ ht htm n, fun a A ha ↦ ?_,
    ⟨n6_sig_tendsto hm hζ, by linear_combination n6_cohen_root hm hζ⟩,
    ⟨n6_sigs_tendsto hm hζ, ?_⟩⟩
  · have hA : 0 ≤ A := (norm_nonneg _).trans (ha 0)
    exact n6_P341_bounded hm hζ hA a ha
  · have h := n6_cohen_root hm hζ.inv
    rw [inv_inv] at h
    linear_combination h

/-! ### Theorem 277 (2) -/

lemma n6_sigM_stable {y : ℂ} {N L : ℕ} (hN : 0 < N) (hy : y ^ N = 1) (hL : N ≤ L) :
    n6_sigM y L = n6_sigM y N := by
  rw [n6_sigM, n6_sigM, blc_sum_stable _ (fun n hn ↦ by rw [blc_poch_root hN hy hn, mul_zero]) hL]

lemma n6_sigsM_stable {y : ℂ} {N L : ℕ} (hN : 0 < N) (hy : y ^ N = 1) (hL : N ≤ L) :
    n6_sigsM y L = n6_sigsM y N := by
  have hy2 : (y ^ 2) ^ N = 1 := by rw [← pow_mul, mul_comm, pow_mul, hy, one_pow]
  rw [n6_sigsM, n6_sigsM,
    blc_sum_stable _ (fun n hn ↦ by rw [blc_poch_root hN hy2 hn, mul_zero]) hL]

lemma n6_tendsto_two_mul :
    Tendsto (fun t : ℝ ↦ 2 * t) (𝓝[>] 0) (𝓝[>] 0) := by
  refine tendsto_nhdsWithin_iff.2 ⟨?_, eventually_mem_nhdsWithin.mono fun t ht ↦ ?_⟩
  · have := ((continuous_const_mul (2 : ℝ)).tendsto 0).mono_left
      (nhdsWithin_le_nhds (s := Set.Ioi 0))
    rwa [mul_zero] at this
  · exact mul_pos two_pos ht

/-- The analytic lattice values `V_{−κ}(Q)` of the second BLR family, through the relations
recalled in §3 of v251 (from v196 §3–4): `V₀ = −½σ*(Q²)`, `V₋₁ = −½Qσ(−Q)`,
`V_{−κ−2} = (Q² + Q^{κ+2})V_{−κ} − Q^{κ+2}`. -/
noncomputable def n6_VA (Q : ℂ) : ℕ → ℂ
  | 0 => -(1 / 2) * n6_sigsA (Q ^ 2)
  | 1 => -(1 / 2) * Q * n6_sigA (-Q)
  | κ + 2 => (Q ^ 2 + Q ^ (κ + 2)) * n6_VA Q κ - Q ^ (κ + 2)

lemma n6_VA_zero_tendsto (hm : 0 < m) (hζ : IsPrimitiveRoot ζ m) :
    Tendsto (fun t ↦ n6_VA (bld_Q ζ t) 0) (𝓝[>] 0) (𝓝 (n6_V2 ζ m 0 / 2)) := by
  set ξ := ζ ^ 2
  have hξm : ξ ^ m = 1 := by rw [← pow_mul, mul_comm, pow_mul, hζ.pow_eq_one, one_pow]
  set m' := orderOf ξ
  have hm' : 0 < m' := orderOf_pos_iff.2 (isOfFinOrder_iff_pow_eq_one.2 ⟨m, hm, hξm⟩)
  have hξ : IsPrimitiveRoot ξ m' := IsPrimitiveRoot.orderOf ξ
  have hm'm : m' ≤ m := Nat.le_of_dvd hm (orderOf_dvd_of_pow_eq_one hξm)
  have hQ2 : ∀ t : ℝ, bld_Q ζ t ^ 2 = bld_Q ξ (2 * t) := fun t ↦ by
    simp only [bld_Q, ξ, mul_pow, ← Complex.ofReal_pow, ← Real.exp_nat_mul]
    congr 3; push_cast; ring
  have h := ((n6_sigs_tendsto hm' hξ).comp n6_tendsto_two_mul).const_mul (-(1 / 2) : ℂ)
  have e : n6_V2 ζ m 0 / 2 = -(1 / 2) * n6_sigsM ξ m' := by
    rw [show n6_V2 ζ m 0 = -n6_sigsM (ζ ^ 2) m from rfl,
      n6_sigsM_stable hm' hξ.pow_eq_one hm'm]
    ring
  rw [e]
  refine h.congr fun t ↦ ?_
  simp only [Function.comp, n6_VA, hQ2]

lemma n6_VA_one_tendsto (hm : 0 < m) (hζ : IsPrimitiveRoot ζ m) :
    Tendsto (fun t ↦ n6_VA (bld_Q ζ t) 1) (𝓝[>] 0) (𝓝 (n6_V2 ζ m 1 / 2)) := by
  set ξ := -ζ
  have hξm : ξ ^ (2 * m) = 1 := by
    rw [pow_mul, show ξ ^ 2 = ζ ^ 2 from neg_sq ζ, ← pow_mul, mul_comm, pow_mul,
      hζ.pow_eq_one, one_pow]
  set m' := orderOf ξ
  have hm' : 0 < m' := orderOf_pos_iff.2 (isOfFinOrder_iff_pow_eq_one.2 ⟨2 * m, by omega, hξm⟩)
  have hξ : IsPrimitiveRoot ξ m' := IsPrimitiveRoot.orderOf ξ
  have hm'm : m' ≤ 2 * m := Nat.le_of_dvd (by omega) (orderOf_dvd_of_pow_eq_one hξm)
  have hneg : ∀ t : ℝ, -bld_Q ζ t = bld_Q ξ t := fun t ↦ by simp only [bld_Q, ξ, neg_mul]
  have h := (bld_tendsto_Q (ζ := ζ)).mul (n6_sig_tendsto hm' hξ)
  have h' := h.const_mul (-(1 / 2) : ℂ)
  have e : n6_V2 ζ m 1 / 2 = -(1 / 2) * (ζ * n6_sigM ξ m') := by
    rw [show n6_V2 ζ m 1 = -ζ * n6_sigM (-ζ) (2 * m) from rfl,
      n6_sigM_stable hm' hξ.pow_eq_one hm'm]
    ring
  rw [e]
  refine h'.congr fun t ↦ ?_
  simp only [n6_VA, hneg]
  ring

/-- **Theorem 277 (2)**: for every `κ ≥ 0` and primitive `m`-th root `ζ`,
`V_{−κ}(ζe^{−t}) → 𝓕_{−κ}^{(m)}(ζ) = V_{−κ}^{term}(ζ)` as `t → 0⁺`.

Scope: `V_{−κ}(Q)` is `n6_VA`, defined by the relations recalled at the start of v251 §3
(`V₀ = −½σ*(Q²)`, `V₋₁ = −½Qσ(−Q)` and the step `κ → κ + 2`; their identification with
`½Q^κ𝓐_{−κ}(Q)` is v196 Lemma P209 / Corollary 57), with `σ, σ*` the infinite sums `n6_sigA`,
`n6_sigsA`; `𝓕_{−κ}^{(m)}(ζ)` is `n6_FM ζ ζ⁻¹ κ m` and `V_{−κ}^{term}(ζ) = V_{−κ}^{(m)}(ζ)` is
`n6_V2 ζ m κ / 2`; `t → 0⁺` is the filter `𝓝[>] 0`.
[formalises: v251 Theorem 277 (2)] -/
theorem n6_theorem277_2 (hm : 0 < m) (hζ : IsPrimitiveRoot ζ m) (κ : ℕ) :
    Tendsto (fun t ↦ n6_VA (bld_Q ζ t) κ) (𝓝[>] 0) (𝓝 (n6_FM ζ ζ⁻¹ κ m)) ∧
      n6_FM ζ ζ⁻¹ κ m = n6_V2 ζ m κ / 2 := by
  have hz : ζ ≠ 0 := hζ.ne_zero hm.ne'
  have hq : ζ * ζ⁻¹ = 1 := mul_inv_cancel₀ hz
  have hval : ∀ κ, n6_FM ζ ζ⁻¹ κ m = n6_V2 ζ m κ / 2 := fun κ ↦ by
    obtain ⟨c, hc⟩ := (n6_theorem277_1 hq).1 κ m
    have h0 : (ζ ^ 2; ζ ^ 2)_m = 0 :=
      blc_poch_root hm (by rw [← pow_mul, mul_comm, pow_mul, hζ.pow_eq_one, one_pow]) le_rfl
    rw [hc, h0]; ring
  refine ⟨?_, hval κ⟩
  rw [hval]
  have key : ∀ κ, Tendsto (fun t ↦ n6_VA (bld_Q ζ t) κ) (𝓝[>] 0) (𝓝 (n6_V2 ζ m κ / 2)) ∧
      Tendsto (fun t ↦ n6_VA (bld_Q ζ t) (κ + 1)) (𝓝[>] 0) (𝓝 (n6_V2 ζ m (κ + 1) / 2)) := by
    intro κ
    induction κ with
    | zero => exact ⟨n6_VA_zero_tendsto hm hζ, n6_VA_one_tendsto hm hζ⟩
    | succ κ ih =>
      refine ⟨ih.2, ?_⟩
      have hQ := bld_tendsto_Q (ζ := ζ)
      have h := (((hQ.pow 2).add (hQ.pow (κ + 2))).mul ih.1).sub (hQ.pow (κ + 2))
      have e : n6_V2 ζ m (κ + 1 + 1) / 2 =
          (ζ ^ 2 + ζ ^ (κ + 2)) * (n6_V2 ζ m κ / 2) - ζ ^ (κ + 2) := by
        rw [show n6_V2 ζ m (κ + 1 + 1) =
          (ζ ^ 2 + ζ ^ (κ + 2)) * n6_V2 ζ m κ - 2 * ζ ^ (κ + 2) from rfl]
        ring
      rw [e]
      exact h.congr fun t ↦ rfl
  exact (key κ).1


/-- **Theorem 277**, both parts: (1) the congruences `2V_{−κ}^{(M)} ≡ 2𝓕_{−κ}^{(M)}` modulo
`(q²; q²)_M` and `(q)_M` with the `k = 1` cases (`n6_theorem277_1`), and (2) the factor-1 radial
limits `V_{−κ}(ζe^{−t}) → 𝓕_{−κ}^{(m)}(ζ) = V_{−κ}^{term}(ζ)` (`n6_theorem277_2`).

Scope: as in the two parts: (1) in every commutative ring with `q·qi = 1`, (2) at every
primitive `m`-th root of unity `ζ ∈ ℂ`, `0 < m`, and every `κ`.
[formalises: v251 Theorem 277] -/
theorem n6_theorem277 :
    (∀ {R : Type*} [CommRing R] {q qi : R}, q * qi = 1 → ∀ κ M : ℕ,
      (∃ c : R, n6_V2 q M κ = 2 * n6_FM q qi κ M + (q ^ 2; q ^ 2)_M * c) ∧
      (∃ c : R, n6_V2 q M κ = 2 * n6_FM q qi κ M + (q; q)_M * c) ∧
      (∃ c : R, ∑ n ∈ range M, (q ^ 2) ^ (n + 1) * ((q ^ 2) ^ 2; (q ^ 2) ^ 2)_n =
        n6_FM q qi 0 M + (q ^ 2; q ^ 2)_M * c) ∧
      (∃ c : R, n6_sigM (-q) (2 * M) =
        -2 * ∑ r ∈ range M, (q ^ 2; q ^ 2)_r * qi ^ ((r + 1) ^ 2) + (q ^ 2; q ^ 2)_M * c)) ∧
    (∀ {m : ℕ} {ζ : ℂ}, 0 < m → IsPrimitiveRoot ζ m → ∀ κ : ℕ,
      Tendsto (fun t ↦ n6_VA (bld_Q ζ t) κ) (𝓝[>] 0) (𝓝 (n6_FM ζ ζ⁻¹ κ m)) ∧
        n6_FM ζ ζ⁻¹ κ m = n6_V2 ζ m κ / 2) :=
  ⟨fun hq κ M ↦ ⟨(n6_theorem277_1 hq).1 κ M, (n6_theorem277_1 hq).2.1 κ M,
    (n6_theorem277_1 hq).2.2.1 M, (n6_theorem277_1 hq).2.2.2 M⟩,
    fun hm hζ κ ↦ n6_theorem277_2 hm hζ κ⟩

/-! ### Theorem 276 (3) -/

lemma n6_GM_zero_root (hm : 0 < m) (hζ : IsPrimitiveRoot ζ m) :
    blc_F1 ζ⁻¹ m = n6_GM ζ ζ⁻¹ 0 m := by
  have hq : ζ * ζ⁻¹ = 1 := mul_inv_cancel₀ (hζ.ne_zero hm.ne')
  rw [blc_F1, n6_GM]
  refine sum_congr rfl fun n _ ↦ ?_
  rw [blc_F1_term hq]
  simp only [zero_mul, add_zero]
  ring

lemma n6_GM_one_root (hm : 0 < m) (hζ : IsPrimitiveRoot ζ m) :
    -ζ * blc_F3 ζ⁻¹ m = n6_GM ζ ζ⁻¹ 1 m := by
  have hq : ζ * ζ⁻¹ = 1 := mul_inv_cancel₀ (hζ.ne_zero hm.ne')
  rw [blc_F3, n6_GM, mul_sum]
  refine sum_congr rfl fun n _ ↦ ?_
  rw [blc_F3_term hq, show (n + 1) ^ 2 = 1 + (n * (n + 1) + 1 * n) by ring, pow_add, pow_one]
  linear_combination (ζ⁻¹ ^ (n * (n + 1) + 1 * n) * (ζ; ζ)_n) * hq

lemma n6_GM_rec_root (hm : 0 < m) (hζ : IsPrimitiveRoot ζ m) (κ : ℕ) :
    n6_GM ζ ζ⁻¹ (κ + 2) m = ζ ^ (κ + 2) * (n6_GM ζ ζ⁻¹ κ m - 1) + ζ * n6_GM ζ ζ⁻¹ (κ + 1) m := by
  have hq : ζ * ζ⁻¹ = 1 := mul_inv_cancel₀ (hζ.ne_zero hm.ne')
  obtain ⟨M, rfl⟩ : ∃ M, m = M + 1 := ⟨m - 1, by omega⟩
  have h := t2_G_rec hq κ M
  rw [blc_poch_root hm hζ.pow_eq_one le_rfl, n6_GM_eq, n6_GM_eq, n6_GM_eq] at h
  linear_combination h

/-- **Theorem 276 (3)**, given the analytic form of v154 Corollary 29 / Lemma P146 (ii): for
every `κ ≥ 0` and primitive `m`-th root `ζ`,
`u_{−κ}(ζe^{−t}) → 𝒢(−ζ^{−κ}; ζ^{−1}) = 2u_{−κ}^{term}(ζ)` as `t → 0⁺`.

Scope: `U κ Q` stands for `2u_{−κ}(Q)` on `‖Q‖ < 1`. The hypotheses are the facts the proof
takes from v154 Lemma P146 (ii) and Corollary 29 for the analytic functions (formalised in
`MockTheta.K154Thm` only as identities of formal power series): `2u₀ = −2P₁`, `2u₋₁ = −2QP₃` and
`2u_{−κ−2} = Q^{κ+2}(2u_{−κ} − 2) + Q·2u_{−κ−1}`, with `P₁`, `P₃` the `q`-series `bld_P1an`,
`bld_P3an` of v250 Theorem 275 (3). `𝒢(−ζ^{−κ}; ζ^{−1})` is the terminating sum
`n6_GM ζ ζ⁻¹ κ m`, and `2u_{−κ}^{term}(ζ) = v_κ^{(m)}(1; ζ) − π_κ(ζ)` as in Theorem 276 (1);
the limit is stated for `2u_{−κ}` (equivalently for `u_{−κ}`); `t → 0⁺` is `𝓝[>] 0`.
The hypotheses are proved for the analytic lattice values in `MockTheta/N8Lattice.lean`;
`MockTheta.N8.n8_theorem276_3` is Theorem 276 (3) without hypotheses and carries the tag. -/
theorem n6_theorem276_3 (hm : 0 < m) (hζ : IsPrimitiveRoot ζ m) (U : ℕ → ℂ → ℂ)
    (h0 : ∀ Q : ℂ, ‖Q‖ < 1 → U 0 Q = -2 * bld_P1an Q)
    (h1 : ∀ Q : ℂ, ‖Q‖ < 1 → U 1 Q = -2 * Q * bld_P3an Q)
    (hrec : ∀ (κ : ℕ) (Q : ℂ), ‖Q‖ < 1 →
      U (κ + 2) Q = Q ^ (κ + 2) * (U κ Q - 2) + Q * U (κ + 1) Q) (κ : ℕ) :
    Tendsto (fun t ↦ U κ (bld_Q ζ t)) (𝓝[>] 0) (𝓝 (2 * n6_GM ζ ζ⁻¹ κ m)) ∧
      n6_GM ζ ζ⁻¹ κ m = rk_v340 ζ κ m 1 - t2_πv ζ κ := by
  have hz : ζ ≠ 0 := hζ.ne_zero hm.ne'
  have hq : ζ * ζ⁻¹ = 1 := mul_inv_cancel₀ hz
  refine ⟨?_, ((n6_theorem276_1 hq).2 hm hζ κ).symm⟩
  have hlt : ∀ᶠ t in 𝓝[>] (0 : ℝ), ‖bld_Q ζ t‖ < 1 :=
    eventually_mem_nhdsWithin.mono fun t ht ↦ bld_norm_Q_lt hm hζ ht
  have hQ := bld_tendsto_Q (ζ := ζ)
  obtain ⟨-, -, -, -, hP1, -, hP3, -⟩ := theorem275_3 hm hζ
  have key : ∀ κ, Tendsto (fun t ↦ U κ (bld_Q ζ t)) (𝓝[>] 0) (𝓝 (2 * n6_GM ζ ζ⁻¹ κ m)) ∧
      Tendsto (fun t ↦ U (κ + 1) (bld_Q ζ t)) (𝓝[>] 0)
        (𝓝 (2 * n6_GM ζ ζ⁻¹ (κ + 1) m)) := by
    intro κ
    induction κ with
    | zero =>
      refine ⟨?_, ?_⟩
      · have h := hP1.const_mul (-2 : ℂ)
        rw [show (-2 : ℂ) * -blc_F1 ζ⁻¹ m = 2 * n6_GM ζ ζ⁻¹ 0 m by
          rw [n6_GM_zero_root hm hζ]; ring] at h
        exact h.congr' (hlt.mono fun t ht ↦ (h0 _ ht).symm)
      · have h := (hQ.const_mul (-2 : ℂ)).mul hP3
        rw [show (-2 : ℂ) * ζ * blc_F3 ζ⁻¹ m = 2 * n6_GM ζ ζ⁻¹ (0 + 1) m by
          rw [zero_add, ← n6_GM_one_root hm hζ]; ring] at h
        exact h.congr' (hlt.mono fun t ht ↦ (h1 _ ht).symm)
    | succ κ ih =>
      refine ⟨ih.2, ?_⟩
      have h := ((hQ.pow (κ + 2)).mul (ih.1.sub (tendsto_const_nhds (x := (2 : ℂ))))).add
        (hQ.mul ih.2)
      rw [show ζ ^ (κ + 2) * (2 * n6_GM ζ ζ⁻¹ κ m - 2) + ζ * (2 * n6_GM ζ ζ⁻¹ (κ + 1) m) =
        2 * n6_GM ζ ζ⁻¹ (κ + 1 + 1) m by rw [n6_GM_rec_root hm hζ]; ring] at h
      exact h.congr' (hlt.mono fun t ht ↦ (hrec _ _ ht).symm)
  exact (key κ).1


end MockTheta.N6
