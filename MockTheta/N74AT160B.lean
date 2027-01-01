module

public import MockTheta.N74AT161
import Mathlib.Tactic

/-!
# v168 Theorem 160, class B: the expansion of `𝔉_B(2r − 1, e)` at a root of even order

`ζ` a primitive root of unity of even order `N = 2M`, `q = ζe^{−t}`. With
`σ_s = G(q^s)` and `T_n(e) = q^{n²+en/2}/(−q)_n`, `𝔉_B(2r − 1, e) = Σ_n T_n(e)·σ_{r+n}`
(the double sum summed over `m` first). Since `Σ_n T_n(e)q^{−jn} = Φ(e − 2j)`, the difference
of `𝔉_B` and the first `J` terms of the expansion is `Σ_n T_n(e)·τ^{(J)}(q^{r+n})`; the terms
with `nt ≤ J + 3` are bounded by Lemma P162 (c), (d), the others are exponentially small.

* `n74_a_FB`: `𝔉_B(2r − 1, 2k)`;
* `n74_a_T160B`: the bound of Theorem 160 for class B.
-/

@[expose] public section

open Finset Complex QSeries.Analytic Filter Topology

noncomputable section

namespace MockTheta.N74

open MockTheta.N55 MockTheta.N57 MockTheta.N69 MockTheta.RK

/-- `𝔉_B(2r − 1, 2k) = Σ_n T_n(2k)·σ_{r+n}` with `σ_s = G(q^s)`, at `q = ζe^{−t}`. -/
def n74_a_FB (ζ : ℂ) (t : ℝ) (r : ℕ) (k : ℤ) : ℂ :=
  ∑' n : ℕ, n74_a_T ζ t k n * n55d_G (ζ * cexp (-t)) ((ζ * cexp (-t)) ^ (r + n))

section Aux

/-- `e^{−c/t} ≤ (m!/c^m)·t^m`. -/
lemma n74_a_exp_neg_div_le_pow {c t : ℝ} (hc : 0 < c) (ht : 0 < t) (m : ℕ) :
    Real.exp (-c / t) ≤ m.factorial / c ^ m * t ^ m := by
  have h := Real.pow_div_factorial_le_exp (x := c / t) (by positivity) m
  have hf : (0 : ℝ) < m.factorial := by exact_mod_cast m.factorial_pos
  rw [neg_div, Real.exp_neg]
  rw [div_le_iff₀ hf] at h
  have hp : 0 < (c / t) ^ m := by positivity
  rw [inv_le_iff_one_le_mul₀ (Real.exp_pos _)]
  have e : (c / t) ^ m = c ^ m / t ^ m := div_pow _ _ _
  rw [e] at h
  have : c ^ m / t ^ m * (m.factorial / c ^ m * t ^ m) = m.factorial := by field_simp
  calc (1 : ℝ) = (c ^ m / t ^ m) * (m.factorial / c ^ m * t ^ m) / m.factorial := by
        rw [this, div_self hf.ne']
    _ ≤ Real.exp (c / t) * m.factorial * (m.factorial / c ^ m * t ^ m) / m.factorial := by
        gcongr
    _ = (m.factorial / c ^ m * t ^ m) * Real.exp (c / t) := by field_simp

/-- `0 ≤ u_N ≤ 1/2`. -/
lemma n74_a_uN_le {M : ℕ} (hM : 0 < M) : 0 ≤ n57c_uN (2 * M) ∧ n57c_uN (2 * M) ≤ 1 / 2 := by
  have hl0 : 0 ≤ Real.log Real.goldenRatio := Real.log_nonneg Real.one_lt_goldenRatio.le
  have hl1 : Real.log Real.goldenRatio ≤ 1 := by
    have := Real.log_le_sub_one_of_pos Real.goldenRatio_pos
    linarith [Real.goldenRatio_lt_two]
  have hN : (2 : ℝ) ≤ ((2 * M : ℕ) : ℝ) := by push_cast; have : (1 : ℝ) ≤ M := by
                                                exact_mod_cast hM
                                              linarith
  unfold n57c_uN
  refine ⟨by positivity, ?_⟩
  rw [div_le_iff₀ (by linarith)]
  linarith

/-- The exponent of the tail: `Ju − (u − u_N)² ≤ −1 − u` for `u ≥ J + 3`, `0 ≤ u_N ≤ 1/2`. -/
lemma n74_a_tail_exponent {J u v : ℝ} (hJ : 0 ≤ J) (hu : J + 3 ≤ u) (hv0 : 0 ≤ v)
    (hv1 : v ≤ 1 / 2) : J * u - (u - v) ^ 2 ≤ -1 - u := by
  nlinarith

end Aux

section ClassB

variable {M : ℕ} {ζ : ℂ}

lemma n74_a_mem_R (hζ : IsPrimitiveRoot ζ (2 * M)) {t : ℝ} (ht : 0 ≤ t) (s : ℕ) :
    ∃ y : ℝ, 0 ≤ y ∧ y ≤ 1 ∧ ((ζ * cexp (-t)) ^ s) ^ (2 * M) = y := by
  refine ⟨Real.exp (-t) ^ (s * (2 * M)), by positivity,
    pow_le_one₀ (Real.exp_pos _).le (Real.exp_le_one_iff.2 (by linarith)), ?_⟩
  rw [n55d_q_eq, ← pow_mul, mul_pow, show ζ ^ (s * (2 * M)) = 1 by
    rw [mul_comm, pow_mul, hζ.pow_eq_one, one_pow]]
  push_cast; ring

lemma n74_a_norm_q_pow (hζ : IsPrimitiveRoot ζ (2 * M)) (hM : 0 < M) (t : ℝ) (s : ℕ) :
    ‖(ζ * cexp (-t)) ^ s‖ = Real.exp (-(s * t)) := by
  rw [norm_pow, n74_a_norm_q hζ hM, ← Real.exp_nat_mul]; ring_nf

/-- `T_n(2k)·P^{(J)}(q^{r+n}) = −2Σ_{j<J} (−q)_j q^{(j+1)(1−r)} T_n(2k − 2(j + 1))`. -/
lemma n74_a_T_mul_PJ (hζ : IsPrimitiveRoot ζ (2 * M)) (hM : 0 < M) (t : ℝ) (r J : ℕ) (k : ℤ)
    (n : ℕ) :
    n74_a_T ζ t k n * rk_PJ (ζ * cexp (-t)) J ((ζ * cexp (-t)) ^ (r + n)) =
      -2 * ∑ j ∈ range J, qPochhammer (-(ζ * cexp (-t))) (ζ * cexp (-t)) j *
        (ζ * cexp (-t)) ^ (((j + 1 : ℕ) : ℤ) * (1 - r)) * n74_a_T ζ t (k - (j + 1 : ℕ)) n := by
  set q := ζ * cexp (-t)
  have hq0 : q ≠ 0 := n74_a_q_ne hζ hM t
  rw [rk_PJ, mul_left_comm, mul_sum]
  congr 1
  refine sum_congr rfl fun j _ ↦ ?_
  unfold n74_a_T
  have h1 : (q ^ (r + n))⁻¹ ^ (j + 1) = q ^ (-(((r + n) * (j + 1) : ℕ) : ℤ)) := by
    rw [inv_pow, ← pow_mul, zpow_neg, zpow_natCast]
  have h2 : q ^ (j + 1) = q ^ (((j + 1 : ℕ) : ℤ)) := (zpow_natCast _ _).symm
  have key : q ^ ((n : ℤ) ^ 2 + k * n) * (q ^ (((j + 1 : ℕ) : ℤ)) *
      q ^ (-(((r + n) * (j + 1) : ℕ) : ℤ))) =
      q ^ (((j + 1 : ℕ) : ℤ) * (1 - r)) * q ^ ((n : ℤ) ^ 2 + (k - (j + 1 : ℕ)) * n) := by
    rw [← zpow_add₀ hq0, ← zpow_add₀ hq0, ← zpow_add₀ hq0]
    congr 1; push_cast; ring
  rw [h1, h2]
  calc q ^ ((n : ℤ) ^ 2 + k * n) / qPochhammer (-q) q n *
        (qPochhammer (-q) q j * q ^ (((j + 1 : ℕ) : ℤ)) *
          q ^ (-(((r + n) * (j + 1) : ℕ) : ℤ)))
      = qPochhammer (-q) q j * (q ^ ((n : ℤ) ^ 2 + k * n) * (q ^ (((j + 1 : ℕ) : ℤ)) *
          q ^ (-(((r + n) * (j + 1) : ℕ) : ℤ)))) / qPochhammer (-q) q n := by ring
    _ = _ := by rw [key]; ring

/-- The class B identity: `𝔉_B + 2Σ_{j<J}(−q)_j q^{(j+1)(1−r)}Φ(2k − 2(j+1)) =
Σ_n T_n(2k)·τ^{(J)}(q^{r+n})`, `0 < t ≤ 1`. -/
lemma n74_a_FB_eq (hζ : IsPrimitiveRoot ζ (2 * M)) (hM : 0 < M) {t : ℝ} (ht : 0 < t)
    (ht1 : t ≤ 1) (r J : ℕ) (k : ℤ) :
    Summable (fun n ↦ n74_a_T ζ t k n * n55d_tau (ζ * cexp (-t)) J ((ζ * cexp (-t)) ^ (r + n))) ∧
    n74_a_FB ζ t r k + 2 * ∑ j ∈ range J, qPochhammer (-(ζ * cexp (-t))) (ζ * cexp (-t)) j *
        (ζ * cexp (-t)) ^ (((j + 1 : ℕ) : ℤ) * (1 - r)) * n74_a_Phi ζ t (k - (j + 1 : ℕ)) =
      ∑' n, n74_a_T ζ t k n * n55d_tau (ζ * cexp (-t)) J ((ζ * cexp (-t)) ^ (r + n)) := by
  have hTP := n74_a_T_mul_PJ hζ hM t r J k
  set q := ζ * cexp (-t)
  obtain ⟨C, hC⟩ := n74_a_bounds hζ hM
  have hs := fun j ↦ n74_a_summable_T hC hζ hM ht ht1 j
  set B := (1 + 2 * (2 ^ (2 * M) * Real.exp (n55d_D (2 * M)))) / t
  have hG : ∀ n : ℕ, ‖n55d_G q (q ^ (r + n))‖ ≤ B := fun n ↦ by
    obtain ⟨y, hy0, hy1, hy⟩ := n74_a_mem_R hζ ht.le (r + n)
    exact n55d_P162_G hζ hM ht ht1 hy0 hy1 hy
  have hsG : Summable (fun n ↦ n74_a_T ζ t k n * n55d_G q (q ^ (r + n))) := by
    refine Summable.of_norm_bounded ((hs k).norm.mul_right B) fun n ↦ ?_
    rw [norm_mul]
    exact mul_le_mul_of_nonneg_left (hG n) (norm_nonneg _)
  have hsP : Summable (fun n ↦ n74_a_T ζ t k n * rk_PJ q J (q ^ (r + n))) := by
    simp_rw [hTP]
    refine Summable.mul_left _ (summable_sum fun j _ ↦ (hs _).mul_left _)
  have he : (fun n ↦ n74_a_T ζ t k n * n55d_tau q J (q ^ (r + n))) =
      fun n ↦ n74_a_T ζ t k n * n55d_G q (q ^ (r + n)) -
        n74_a_T ζ t k n * rk_PJ q J (q ^ (r + n)) := by
    funext n; rw [n55d_tau, mul_sub]
  refine ⟨he ▸ hsG.sub hsP, ?_⟩
  rw [he, hsG.tsum_sub hsP]
  simp_rw [hTP]
  rw [tsum_mul_left, Summable.tsum_finsetSum fun j _ ↦ (hs _).mul_left _]
  simp_rw [tsum_mul_left]
  rw [n74_a_FB]
  unfold n74_a_Phi
  ring

/-- The pointwise bound of the class B remainder, both ranges. -/
lemma n74_a_FB_term (hζ : IsPrimitiveRoot ζ (2 * M)) (hM : 0 < M) {C : ℝ}
    (hC : ∀ t : ℝ, 0 < t → t ≤ 1 → ∀ n : ℕ,
      Real.exp (-C) * t * Real.exp (n57c_h (2 * M) (n * t) / t) ≤ ‖n57c_T ζ t 0 n‖ ∧
      ‖n57c_T ζ t 0 n‖ ≤ Real.exp C / t * Real.exp (n74_a_H M / t) *
        Real.exp (-((n * t - n57c_uN (2 * M)) ^ 2 / t)))
    {t : ℝ} (ht : 0 < t) (ht1 : t ≤ 1) (r J : ℕ) (hrt : r * t ≤ 1) (k : ℕ) (n : ℕ)
    {Tau : ℝ} (hTau : ∀ z : ℂ, (∃ y : ℝ, 0 ≤ y ∧ y ≤ 1 ∧ z ^ (2 * M) = y) →
      Real.exp (-((J : ℝ) + 4)) ≤ ‖z‖ → ‖n55d_tau (ζ * cexp (-t)) J z‖ ≤ Tau) :
    ‖n74_a_T ζ t k n * n55d_tau (ζ * cexp (-t)) J ((ζ * cexp (-t)) ^ (r + n))‖ ≤
      (if (n : ℝ) * t ≤ J + 3 then Real.exp C / t * Real.exp (n74_a_H M / t) * Tau
      else Real.exp C / t * Real.exp (n74_a_H M / t) *
        ((1 + 2 * (2 ^ (2 * M) * Real.exp (n55d_D (2 * M))) + 2 * J * 2 ^ J * Real.exp J) / t) *
          Real.exp (-1 / t) * Real.exp (-(n : ℝ))) := by
  set q := ζ * cexp (-t)
  set u := (n : ℝ) * t
  have hT : ‖n74_a_T ζ t k n‖ ≤ Real.exp C / t * Real.exp (n74_a_H M / t) *
      Real.exp (-((u - n57c_uN (2 * M)) ^ 2 / t)) := by
    rw [n74_a_norm_T hζ hM]
    have h1 : Real.exp (-(((k : ℤ) : ℝ) * n * t)) ≤ 1 := by
      rw [Real.exp_le_one_iff]; push_cast
      have : (0 : ℝ) ≤ k * n * t := by positivity
      linarith
    calc ‖n57c_T ζ t 0 n‖ * Real.exp (-(((k : ℤ) : ℝ) * n * t)) ≤ ‖n57c_T ζ t 0 n‖ * 1 :=
          mul_le_mul_of_nonneg_left h1 (norm_nonneg _)
      _ ≤ _ := by rw [mul_one]; exact (hC t ht ht1 n).2
  obtain ⟨y, hy0, hy1, hy⟩ := n74_a_mem_R hζ ht.le (r + n)
  have hnz : ‖q ^ (r + n)‖ = Real.exp (-(((r + n : ℕ) : ℝ) * t)) := n74_a_norm_q_pow hζ hM t _
  have hK0 : 0 ≤ Real.exp C / t * Real.exp (n74_a_H M / t) := by positivity
  rw [norm_mul]
  split_ifs with hu
  · -- the range `nt ≤ J + 3`
    have hz : Real.exp (-((J : ℝ) + 4)) ≤ ‖q ^ (r + n)‖ := by
      rw [hnz, Real.exp_le_exp]; push_cast
      have : (r : ℝ) * t + n * t ≤ J + 4 := by linarith
      linarith
    have hτ := hTau _ ⟨y, hy0, hy1, hy⟩ hz
    have hT' : ‖n74_a_T ζ t k n‖ ≤ Real.exp C / t * Real.exp (n74_a_H M / t) := by
      refine hT.trans ?_
      have : Real.exp (-((u - n57c_uN (2 * M)) ^ 2 / t)) ≤ 1 := by
        rw [Real.exp_le_one_iff]
        have : 0 ≤ (u - n57c_uN (2 * M)) ^ 2 / t := by positivity
        linarith
      calc _ ≤ Real.exp C / t * Real.exp (n74_a_H M / t) * 1 :=
            mul_le_mul_of_nonneg_left this hK0
        _ = _ := mul_one _
    exact mul_le_mul hT' hτ (norm_nonneg _) hK0
  · -- the range `nt > J + 3`
    replace hu := not_le.1 hu
    set B0 := 1 + 2 * (2 ^ (2 * M) * Real.exp (n55d_D (2 * M))) + 2 * J * 2 ^ J * Real.exp J
    have hu0 : 0 ≤ u := by positivity
    have hit : 1 ≤ 1 / t := by rw [le_div_iff₀ ht]; linarith
    have hGb := n55d_P162_G hζ hM ht ht1 hy0 hy1 hy
    have hPb : ‖rk_PJ q J (q ^ (r + n))‖ ≤ 2 * J * 2 ^ J * Real.exp J * Real.exp (J * u) := by
      have hδ0 : 0 < ‖q ^ (r + n)‖ := by rw [hnz]; exact Real.exp_pos _
      have hδ1 : ‖q ^ (r + n)‖ ≤ 1 := by
        rw [hnz, Real.exp_le_one_iff]; have : (0 : ℝ) ≤ ((r + n : ℕ) : ℝ) * t := by positivity
        linarith
      have hq1 : ‖q‖ ≤ 1 := by
        rw [n74_a_norm_q hζ hM, Real.exp_le_one_iff]; linarith
      refine (n55d_norm_PJ_le hq1 J hδ0 hδ1 le_rfl).trans ?_
      rw [hnz, ← Real.exp_neg, neg_neg, ← Real.exp_nat_mul, mul_assoc (2 * (J : ℝ) * 2 ^ J),
        ← Real.exp_add]
      gcongr
      push_cast
      nlinarith [(J.cast_nonneg : (0 : ℝ) ≤ J)]
    have hEu : 1 ≤ Real.exp (J * u) := Real.one_le_exp (by positivity)
    have hτ : ‖n55d_tau q J (q ^ (r + n))‖ ≤ B0 / t * Real.exp (J * u / t) := by
      rw [n55d_tau]
      refine (norm_sub_le _ _).trans ?_
      have hJu : Real.exp (J * u) ≤ Real.exp (J * u / t) := by
        rw [Real.exp_le_exp, le_div_iff₀ ht]
        have : 0 ≤ (J : ℝ) * u := by positivity
        nlinarith
      have hE1 : 1 ≤ Real.exp (J * u / t) := Real.one_le_exp (by positivity)
      have hD0 : 0 ≤ 1 + 2 * (2 ^ (2 * M) * Real.exp (n55d_D (2 * M))) := by positivity
      have hP0 : 0 ≤ 2 * (J : ℝ) * 2 ^ J * Real.exp J := by positivity
      calc ‖n55d_G q (q ^ (r + n))‖ + ‖rk_PJ q J (q ^ (r + n))‖
          ≤ (1 + 2 * (2 ^ (2 * M) * Real.exp (n55d_D (2 * M)))) / t * Real.exp (J * u / t) +
            2 * J * 2 ^ J * Real.exp J / t * Real.exp (J * u / t) := by
            gcongr
            · calc _ ≤ (1 + 2 * (2 ^ (2 * M) * Real.exp (n55d_D (2 * M)))) / t := hGb
                _ ≤ _ := le_mul_of_one_le_right (by positivity) hE1
            · calc _ ≤ 2 * J * 2 ^ J * Real.exp J * Real.exp (J * u) := hPb
                _ ≤ 2 * J * 2 ^ J * Real.exp J / t * Real.exp (J * u / t) := by
                  gcongr
                  rw [le_div_iff₀ ht]; nlinarith
        _ = B0 / t * Real.exp (J * u / t) := by simp only [B0]; ring
    obtain ⟨hv0, hv1⟩ := n74_a_uN_le hM
    have hex := n74_a_tail_exponent (J.cast_nonneg) hu.le hv0 hv1
    have hcomb : Real.exp (-((u - n57c_uN (2 * M)) ^ 2 / t)) * Real.exp (J * u / t) ≤
        Real.exp (-1 / t) * Real.exp (-(n : ℝ)) := by
      rw [← Real.exp_add, ← Real.exp_add, Real.exp_le_exp]
      have e1 : -((u - n57c_uN (2 * M)) ^ 2 / t) + J * u / t =
          (J * u - (u - n57c_uN (2 * M)) ^ 2) / t := by ring
      have e2 : -1 / t + -(n : ℝ) = (-1 - u) / t := by simp only [u]; field_simp; ring
      rw [e1, e2]
      exact div_le_div_of_nonneg_right hex ht.le
    calc ‖n74_a_T ζ t k n‖ * ‖n55d_tau q J (q ^ (r + n))‖
        ≤ (Real.exp C / t * Real.exp (n74_a_H M / t) *
            Real.exp (-((u - n57c_uN (2 * M)) ^ 2 / t))) * (B0 / t * Real.exp (J * u / t)) :=
          mul_le_mul hT hτ (norm_nonneg _) (by positivity)
      _ = Real.exp C / t * Real.exp (n74_a_H M / t) * (B0 / t) *
            (Real.exp (-((u - n57c_uN (2 * M)) ^ 2 / t)) * Real.exp (J * u / t)) := by ring
      _ ≤ Real.exp C / t * Real.exp (n74_a_H M / t) * (B0 / t) *
            (Real.exp (-1 / t) * Real.exp (-(n : ℝ))) := by
          gcongr
      _ = _ := by ring

/-- Summing the pointwise bound: `Σ_n f_n ≤ n₀·a + 2b` when `f_n ≤ a` for `nt ≤ X` and
`f_n ≤ b·e^{−n}` otherwise. -/
lemma n74_a_split_sum {f : ℕ → ℝ} (hf0 : ∀ n, 0 ≤ f n) {t X a b : ℝ} (ht : 0 < t) (hX : 0 ≤ X)
    (hb : 0 ≤ b) (h1 : ∀ n : ℕ, (n : ℝ) * t ≤ X → f n ≤ a)
    (h2 : ∀ n : ℕ, ¬ (n : ℝ) * t ≤ X → f n ≤ b * Real.exp (-(n : ℝ))) :
    Summable f ∧ ∑' n, f n ≤ (X / t + 1) * a + 2 * b := by
  set n₀ := ⌊X / t⌋₊ + 1
  have hr0 : 0 ≤ Real.exp (-1) := (Real.exp_pos _).le
  have hr1 : Real.exp (-1) < 1 := Real.exp_lt_one_iff.2 (by norm_num)
  have hgeo := summable_geometric_of_lt_one hr0 hr1
  have hepow : ∀ n : ℕ, Real.exp (-(n : ℝ)) = Real.exp (-1) ^ n := fun n ↦ by
    rw [← Real.exp_nat_mul]; ring_nf
  have hlarge : ∀ n : ℕ, n₀ ≤ n → ¬ (n : ℝ) * t ≤ X := by
    intro n hn hle
    have h3 : n ≤ ⌊X / t⌋₊ := Nat.le_floor (by rw [le_div_iff₀ ht]; exact hle)
    omega
  have htail : ∀ n : ℕ, f (n + n₀) ≤ b * Real.exp (-1) ^ n := by
    intro n
    refine (h2 _ (hlarge _ (by omega))).trans ?_
    rw [← hepow]
    gcongr
    linarith [(n₀.cast_nonneg : (0 : ℝ) ≤ n₀)]
  have hst : Summable (fun n ↦ f (n + n₀)) :=
    Summable.of_nonneg_of_le (fun n ↦ hf0 _) htail (hgeo.mul_left b)
  have hs : Summable f := (summable_nat_add_iff n₀).1 hst
  refine ⟨hs, ?_⟩
  rw [← hs.sum_add_tsum_nat_add n₀]
  have hfin : ∑ i ∈ range n₀, f i ≤ n₀ * a := by
    have : ∀ i ∈ range n₀, f i ≤ a := by
      intro i hi
      refine h1 i ?_
      have hi' : i ≤ ⌊X / t⌋₊ := by have := mem_range.1 hi; omega
      have : (i : ℝ) ≤ X / t := (Nat.cast_le.2 hi').trans (Nat.floor_le (by positivity))
      rwa [le_div_iff₀ ht] at this
    calc ∑ i ∈ range n₀, f i ≤ ∑ _i ∈ range n₀, a := sum_le_sum this
      _ = n₀ * a := by rw [sum_const, card_range, nsmul_eq_mul]
  have ha : 0 ≤ a := (hf0 0).trans (h1 0 (by simp [hX]))
  have hn₀ : (n₀ : ℝ) ≤ X / t + 1 := by
    simp only [n₀]; push_cast
    linarith [Nat.floor_le (show 0 ≤ X / t by positivity)]
  have htl : ∑' n, f (n + n₀) ≤ 2 * b := by
    refine (hst.tsum_le_tsum htail (hgeo.mul_left b)).trans ?_
    rw [tsum_mul_left, tsum_geometric_of_lt_one hr0 hr1]
    have : Real.exp (-1) ≤ 1 / 2 := by
      rw [Real.exp_neg, inv_le_comm₀ (Real.exp_pos _) (by norm_num)]
      linarith [Real.add_one_le_exp (1 : ℝ)]
    have : (1 - Real.exp (-1))⁻¹ ≤ 2 := by
      rw [inv_le_comm₀ (by linarith) (by norm_num)]; linarith
    nlinarith
  nlinarith

/-- **v168 Theorem 160, class B.** For `r ≥ 1`, even `e = 2k ≥ 0` and `J ≥ 0`, at
`q = ζe^{−t}`: `|𝔉_B(2r − 1, e) + 2Σ_{j=1}^{J}(−q)_{j−1}q^{j(1−r)}Φ(e − 2j)| ≤
C·t^{ν(J)−2}·e^{π²/(15N²t)}` for `0 < t ≤ t₀`, `ν(J) = ⌊(J + M)/N⌋`. -/
theorem n74_a_T160B (hζ : IsPrimitiveRoot ζ (2 * M)) (hM : 0 < M) (r : ℕ) (hr : 1 ≤ r)
    (k J : ℕ) :
    ∃ C t₀ : ℝ, 0 < t₀ ∧ ∀ t : ℝ, 0 < t → t ≤ t₀ →
      ‖n74_a_FB ζ t r k + 2 * ∑ j ∈ range J,
          qPochhammer (-(ζ * cexp (-t))) (ζ * cexp (-t)) j *
          (ζ * cexp (-t)) ^ (((j + 1 : ℕ) : ℤ) * (1 - r)) * n74_a_Phi ζ t (k - (j + 1 : ℕ))‖ ≤
        C * t ^ ((J + M) / (2 * M)) / t ^ 2 * Real.exp (n74_a_H M / t) := by
  set ν := (J + M) / (2 * M)
  obtain ⟨C, hC⟩ := n74_a_bounds hζ hM
  obtain ⟨-, ⟨hb1, -⟩, hc, -⟩ := n69_c_lemmaP162 hζ hM
  obtain ⟨C₁, C₂, c, t₁, hC₁, hC₂, hc0, ht₁, hτ⟩ :=
    hc J (Real.exp (-((J : ℝ) + 4))) (Real.exp_pos _) (Real.exp_le_one_iff.2 (by
      have : (0 : ℝ) ≤ J := J.cast_nonneg
      linarith))
  set B0 := 1 + 2 * (2 ^ (2 * M) * Real.exp (n55d_D (2 * M))) + 2 * J * 2 ^ J * Real.exp J
  set K₁ : ℝ := (ν + 1).factorial / c ^ (ν + 1)
  set K₂ : ℝ := (ν.factorial : ℝ)
  have hr1 : (1 : ℝ) ≤ r := by exact_mod_cast hr
  refine ⟨Real.exp C * ((J + 4) * (C₁ * 2 ^ J * (J : ℝ) ^ ν + C₂ * K₁) + 2 * B0 * K₂),
    min t₁ (1 / r), lt_min ht₁ (by positivity), fun t ht htt ↦ ?_⟩
  have ht1' : t ≤ t₁ := htt.trans (min_le_left _ _)
  have htr : t ≤ 1 / r := htt.trans (min_le_right _ _)
  have hrt : r * t ≤ 1 := by rw [le_div_iff₀ (by linarith)] at htr; linarith
  have ht1 : t ≤ 1 := by
    have : 1 / (r : ℝ) ≤ 1 := by rw [div_le_one (by linarith)]; exact hr1
    linarith
  set Tau := C₁ * (2 ^ J * ((J : ℝ) * t) ^ ν) + C₂ * t⁻¹ * Real.exp (-c / t)
  have hTau : ∀ z : ℂ, (∃ y : ℝ, 0 ≤ y ∧ y ≤ 1 ∧ z ^ (2 * M) = y) →
      Real.exp (-((J : ℝ) + 4)) ≤ ‖z‖ → ‖n55d_tau (ζ * cexp (-t)) J z‖ ≤ Tau := by
    intro z hz hδ
    refine (hτ t ht ht1' z hz hδ).trans ?_
    exact add_le_add_left (mul_le_mul_of_nonneg_left (hb1 t ht J) hC₁.le) _
  obtain ⟨-, heq⟩ := n74_a_FB_eq hζ hM ht ht1 r J (k : ℤ)
  rw [heq]
  set K := Real.exp C / t * Real.exp (n74_a_H M / t)
  have hK : 0 ≤ K := by positivity
  have hX : (0 : ℝ) ≤ J + 3 := by positivity
  obtain ⟨hsum, hle⟩ := n74_a_split_sum (f := fun n ↦ ‖n74_a_T ζ t k n *
      n55d_tau (ζ * cexp (-t)) J ((ζ * cexp (-t)) ^ (r + n))‖) (fun n ↦ norm_nonneg _) ht hX
    (a := K * Tau) (b := K * (B0 / t) * Real.exp (-1 / t)) (by positivity)
    (fun n hn ↦ by
      have := n74_a_FB_term hζ hM hC ht ht1 r J hrt k n hTau
      simpa [hn] using this)
    (fun n hn ↦ by
      have := n74_a_FB_term hζ hM hC ht ht1 r J hrt k n hTau
      simpa [hn] using this)
  refine (norm_tsum_le_tsum_norm hsum).trans (hle.trans ?_)
  -- the final arithmetic
  have hc1 : t⁻¹ * Real.exp (-c / t) ≤ K₁ * t ^ ν := by
    have := n74_a_exp_neg_div_le_pow hc0 ht (ν + 1)
    calc t⁻¹ * Real.exp (-c / t) ≤ t⁻¹ * (K₁ * t ^ (ν + 1)) :=
          mul_le_mul_of_nonneg_left this (by positivity)
      _ = K₁ * t ^ ν := by rw [pow_succ]; field_simp
  have hc2 : Real.exp (-1 / t) ≤ K₂ * t ^ ν := by
    have := n74_a_exp_neg_div_le_pow one_pos ht ν
    simpa [K₂] using this
  have hTau' : Tau ≤ (C₁ * 2 ^ J * (J : ℝ) ^ ν + C₂ * K₁) * t ^ ν := by
    simp only [Tau]
    rw [mul_pow]
    have := mul_le_mul_of_nonneg_left hc1 hC₂.le
    nlinarith
  have hXt : (J + 3 : ℝ) / t + 1 ≤ (J + 4) / t := by
    rw [div_add_one ht.ne', div_le_div_iff_of_pos_right ht]; linarith
  have hB0 : 0 ≤ B0 := by positivity
  have hTau0 : 0 ≤ Tau := by positivity
  calc ((J + 3 : ℝ) / t + 1) * (K * Tau) + 2 * (K * (B0 / t) * Real.exp (-1 / t))
      ≤ (J + 4) / t * (K * ((C₁ * 2 ^ J * (J : ℝ) ^ ν + C₂ * K₁) * t ^ ν)) +
          2 * (K * (B0 / t) * (K₂ * t ^ ν)) := by
        gcongr
    _ = _ := by simp only [K]; field_simp

end ClassB

end MockTheta.N74
