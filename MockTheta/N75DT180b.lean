module

public import MockTheta.N75DT180a
import Mathlib.Tactic

/-!
# v177 Theorem 180, part 2: blocks, phases and the part `Σ β_n T_n`

`β_{Nk+j} = β_{Nk}·R_j(kτ, t)` (`n75_d_beta180_block`); the phase of `β_{Nk}` moves by at most
`C·t` from one block to the next (`n75_d_phase_step`), because
`R_N(u, t) = (positive)·Π_{i<N}(1 + Yζ^{i+1}e^{−(i+1)t})` and
`Π_{i<N}(1 + Yζ^{i+1}) = 1 + Y^N` for odd `N`; and `Σ β_n T_n` is small (`n75_d_T180_pt`).
-/

@[expose] public section

open Complex Set Filter Topology
open scoped Real

noncomputable section

namespace MockTheta.N75

open QSeries.Analytic MockTheta.N57 MockTheta.N60

/-- `E(m + j) = E(m) + cmj + E(j)` for `E(n) = (cn² + en)/2`, `c + e` even. -/
lemma n75_d_E1_add {c e : ℤ} (hce : Even (c + e)) (m j : ℕ) :
    n75_d_E1 c e (m + j) = n75_d_E1 c e m + c * m * j + n75_d_E1 c e j := by
  have h1 := n75_d_E1_two hce (m + j)
  have h2 := n75_d_E1_two hce m
  have h3 := n75_d_E1_two hce j
  push_cast at h1
  linarith

/-- `β_{Nk+j} = β_{Nk}·R_j(kN²t, t)`. -/
lemma n75_d_beta180_block {N : ℕ} (hN : Odd N) {ζ : ℂ} (hζ : IsPrimitiveRoot ζ N) {c e : ℤ}
    (hce : Even (c + e)) (t : ℝ) (k j : ℕ) :
    n75_d_beta180 ζ c e t (N * k + j) =
      n75_d_beta180 ζ c e t (N * k) * n75_d_R180 N ζ c e j (k * (N ^ 2 * t)) t := by
  have hN0 : (N : ℝ) ≠ 0 := by exact_mod_cast hN.pos.ne'
  have hζ0 : ζ ≠ 0 := hζ.ne_zero hN.pos.ne'
  set q : ℂ := ζ * (Real.exp (-t) : ℂ) with hq
  have hq0 : q ≠ 0 := mul_ne_zero hζ0 (by exact_mod_cast (Real.exp_pos _).ne')
  have hE := n75_d_E1_add hce (N * k) j
  -- `q^{cNkj} = e^{−c(kN²t)j/N}`
  have hqc : q ^ (c * ((N * k : ℕ) : ℤ) * j) =
      (Real.exp (-(c * (k * (N ^ 2 * t)) * j / N)) : ℂ) := by
    rw [hq, mul_zpow]
    have h1 : ζ ^ (c * ((N * k : ℕ) : ℤ) * j) = 1 := by
      rw [show c * ((N * k : ℕ) : ℤ) * j = (N : ℤ) * (c * k * j) by push_cast; ring, zpow_mul,
        zpow_natCast, hζ.pow_eq_one, one_zpow]
    rw [h1, one_mul, ← Complex.ofReal_zpow, ← Real.rpow_intCast, ← Real.exp_mul]
    congr 2
    push_cast
    field_simp
  have hqj : q ^ n75_d_E1 c e j = ζ ^ n75_d_E1 c e j * (Real.exp (-(t * n75_d_E1 c e j)) : ℂ) := by
    rw [hq, mul_zpow, ← Complex.ofReal_zpow, ← Real.rpow_intCast, ← Real.exp_mul]
    congr 3
    ring
  have hqN : q ^ (N * k) = (Real.exp (-(k * (N ^ 2 * t) / N)) : ℂ) := by
    rw [hq, mul_pow, pow_mul, hζ.pow_eq_one, one_pow, one_mul, ← Complex.ofReal_pow,
      ← Real.exp_nat_mul]
    congr 2
    push_cast
    field_simp
  rw [n75_d_beta180, n75_d_beta180, n75_d_R180, ← hq, hE, zpow_add₀ hq0, zpow_add₀ hq0, hqc, hqj,
    qPochhammer_add', hqN]
  ring

lemma n75_d_beta180_ne {N : ℕ} (hN : Odd N) {ζ : ℂ} (hζ : IsPrimitiveRoot ζ N) (c e : ℤ)
    {t : ℝ} (ht : 0 < t) (n : ℕ) : n75_d_beta180 ζ c e t n ≠ 0 := by
  obtain ⟨C, -, hP⟩ := n75_d_poch179 hN hζ
  have hζ0 : ζ ≠ 0 := hζ.ne_zero hN.pos.ne'
  refine mul_ne_zero (zpow_ne_zero _ (mul_ne_zero hζ0 (by exact_mod_cast (Real.exp_pos _).ne')))
    (norm_pos_iff.1 (hP t ht n).1)

/-! ### Phases -/

/-- The phase `z/|z|`. -/
def n75_d_unit (z : ℂ) : ℂ := z / (‖z‖ : ℂ)

lemma n75_d_norm_unit {z : ℂ} (hz : z ≠ 0) : ‖n75_d_unit z‖ = 1 := by
  rw [n75_d_unit, norm_div, Complex.norm_real, Real.norm_of_nonneg (norm_nonneg _),
    div_self (norm_ne_zero_iff.2 hz)]

lemma n75_d_unit_mul {z w : ℂ} (hz : z ≠ 0) (hw : w ≠ 0) :
    n75_d_unit (z * w) = n75_d_unit z * n75_d_unit w := by
  have h1 : (‖z‖ : ℂ) ≠ 0 := by exact_mod_cast norm_ne_zero_iff.2 hz
  have h2 : (‖w‖ : ℂ) ≠ 0 := by exact_mod_cast norm_ne_zero_iff.2 hw
  rw [n75_d_unit, n75_d_unit, n75_d_unit, norm_mul]
  push_cast
  field_simp

lemma n75_d_unit_pos_mul {z : ℂ} {r : ℝ} (hr : 0 < r) :
    n75_d_unit ((r : ℂ) * z) = n75_d_unit z := by
  rcases eq_or_ne z 0 with rfl | hz
  · simp [n75_d_unit]
  have h1 : (‖z‖ : ℂ) ≠ 0 := by exact_mod_cast norm_ne_zero_iff.2 hz
  have h2 : (r : ℂ) ≠ 0 := by exact_mod_cast hr.ne'
  rw [n75_d_unit, n75_d_unit, norm_mul, Complex.norm_real, Real.norm_of_nonneg hr.le]
  push_cast
  field_simp

/-- `|z/|z| − 1| ≤ 2|z − r|/r` for `r > 0`. -/
lemma n75_d_unit_sub_one {z : ℂ} (hz : z ≠ 0) {r : ℝ} (hr : 0 < r) :
    ‖n75_d_unit z - 1‖ ≤ 2 * ‖z - r‖ / r := by
  have hzn : 0 < ‖z‖ := norm_pos_iff.2 hz
  have h1 : ‖n75_d_unit z - z / r‖ ≤ ‖z - r‖ / r := by
    rw [n75_d_unit, show z / (‖z‖ : ℂ) - z / r = z * ((1 / ‖z‖ - 1 / r : ℝ) : ℂ) by
      push_cast; ring, norm_mul, Complex.norm_real, Real.norm_eq_abs,
      show (1 / ‖z‖ - 1 / r : ℝ) = (r - ‖z‖) / (‖z‖ * r) by field_simp, abs_div,
      abs_of_pos (by positivity : 0 < ‖z‖ * r)]
    have h2 : |r - ‖z‖| ≤ ‖z - r‖ := by
      have := abs_norm_sub_norm_le z (r : ℂ)
      rwa [Complex.norm_real, Real.norm_of_nonneg hr.le, abs_sub_comm] at this
    calc ‖z‖ * (|r - ‖z‖| / (‖z‖ * r)) = |r - ‖z‖| / r := by field_simp
      _ ≤ _ := by gcongr
  have h3 : ‖z / r - 1‖ = ‖z - r‖ / r := by
    rw [show z / r - 1 = (z - r) / r by
      rw [sub_div, div_self (by exact_mod_cast hr.ne' : (r : ℂ) ≠ 0)], norm_div, Complex.norm_real,
      Real.norm_of_nonneg hr.le]
  calc ‖n75_d_unit z - 1‖ ≤ ‖n75_d_unit z - z / r‖ + ‖z / r - 1‖ :=
        norm_sub_le_norm_sub_add_norm_sub _ _ _
    _ ≤ ‖z - r‖ / r + ‖z - r‖ / r := by rw [h3]; gcongr
    _ = _ := by ring

/-- Telescoping: `|Π a_i − Π b_i| ≤ 2^n Σ |a_i − b_i|` for `|a_i|, |b_i| ≤ 2`. -/
lemma n75_d_prod_sub_prod (a b : ℕ → ℂ) (ha : ∀ i, ‖a i‖ ≤ 2) (hb : ∀ i, ‖b i‖ ≤ 2) (n : ℕ) :
    ‖∏ i ∈ Finset.range n, a i - ∏ i ∈ Finset.range n, b i‖ ≤
      2 ^ n * ∑ i ∈ Finset.range n, ‖a i - b i‖ := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.prod_range_succ, Finset.prod_range_succ, Finset.sum_range_succ]
    have hpa : ‖∏ i ∈ Finset.range n, a i‖ ≤ 2 ^ n := by
      rw [norm_prod]
      calc ∏ i ∈ Finset.range n, ‖a i‖ ≤ ∏ _i ∈ Finset.range n, (2 : ℝ) :=
            Finset.prod_le_prod₀ (fun i _ ↦ norm_nonneg _) fun i _ ↦ ha i
        _ = 2 ^ n := by simp
    have e : (∏ i ∈ Finset.range n, a i) * a n - (∏ i ∈ Finset.range n, b i) * b n =
        (∏ i ∈ Finset.range n, a i) * (a n - b n) +
          (∏ i ∈ Finset.range n, a i - ∏ i ∈ Finset.range n, b i) * b n := by ring
    rw [e]
    refine (norm_add_le _ _).trans ?_
    rw [norm_mul, norm_mul]
    have hS : 0 ≤ ∑ i ∈ Finset.range n, ‖a i - b i‖ := Finset.sum_nonneg fun _ _ ↦ norm_nonneg _
    calc ‖∏ i ∈ Finset.range n, a i‖ * ‖a n - b n‖ +
          ‖∏ i ∈ Finset.range n, a i - ∏ i ∈ Finset.range n, b i‖ * ‖b n‖ ≤
        2 ^ n * ‖a n - b n‖ + 2 ^ n * (∑ i ∈ Finset.range n, ‖a i - b i‖) * 2 := by
          gcongr
          · exact hb n
      _ ≤ _ := by
          have : 0 ≤ ‖a n - b n‖ := norm_nonneg _
          rw [pow_succ]; nlinarith [pow_pos (two_pos : (0 : ℝ) < 2) n]

lemma n75_d_one_sub_exp_le {x : ℝ} (hx : 0 ≤ x) : 1 - Real.exp (-x) ≤ x := by
  linarith [Real.add_one_le_exp (-x)]

/-- The phase step: `|u(β_{N(k+1)}) − u(β_{Nk})| ≤ 2^{N+1}N²·t`. -/
lemma n75_d_phase_step {N : ℕ} (hN : Odd N) {ζ : ℂ} (hζ : IsPrimitiveRoot ζ N) {c e : ℤ}
    (hce : Even (c + e)) {t : ℝ} (ht : 0 < t) (k : ℕ) :
    ‖n75_d_unit (n75_d_beta180 ζ c e t (N * (k + 1))) -
      n75_d_unit (n75_d_beta180 ζ c e t (N * k))‖ ≤ 2 ^ (N + 1) * N ^ 2 * t := by
  have hNr : (0 : ℝ) < N := by exact_mod_cast hN.pos
  have hζ1 : ‖ζ‖ = 1 := hζ.norm'_eq_one hN.pos.ne'
  set u : ℝ := k * (N ^ 2 * t) with hu
  set Y : ℝ := Real.exp (-(u / N)) with hY
  have hY0 : 0 < Y := Real.exp_pos _
  have hY1 : Y ≤ 1 := Real.exp_le_one_iff.2 (by rw [neg_nonpos]; positivity)
  have hb := n75_d_beta180_block hN hζ hce t k N
  rw [show N * k + N = N * (k + 1) by ring] at hb
  have hβ0 := n75_d_beta180_ne hN hζ c e ht (N * k)
  -- the product
  set P := qPochhammer (-(ζ * (Real.exp (-t) : ℂ)) * (Y : ℂ)) (ζ * (Real.exp (-t) : ℂ)) N with hP
  have hEN : ζ ^ n75_d_E1 c e N = 1 := by
    obtain ⟨m, hm⟩ := n75_d_E1_block hN hce 0 1
    simp only [zero_add, mul_one] at hm
    rw [show n75_d_E1 c e N = n75_d_E1 c e 0 + N * m by linarith,
      show n75_d_E1 c e 0 = 0 by simp [n75_d_E1], zero_add, zpow_mul, zpow_natCast,
      hζ.pow_eq_one, one_zpow]
  have hR : n75_d_R180 N ζ c e N u t =
      ((Real.exp (-(c * u * N / N)) * Real.exp (-(t * n75_d_E1 c e N)) : ℝ) : ℂ) * P := by
    rw [n75_d_R180, hEN, hP, hY]; push_cast; ring
  have hP0 : P ≠ 0 := by
    intro h0
    have := n75_d_beta180_ne hN hζ c e ht (N * (k + 1))
    rw [hb, ← hu, hR, h0, mul_zero, mul_zero] at this
    exact this rfl
  have hRu : n75_d_unit (n75_d_R180 N ζ c e N u t) = n75_d_unit P := by
    rw [hR]; exact n75_d_unit_pos_mul (by positivity)
  -- `P` against `1 + Y^N`
  have hP1 : ∏ i ∈ Finset.range N, (1 + ((Y : ℂ) * ζ) * ζ ^ i) = 1 + (Y : ℂ) ^ N := by
    rw [prod_one_add_mul_pow hζ hN, mul_pow, hζ.pow_eq_one, mul_one]
  have hPd : ‖P - ((1 + Y ^ N : ℝ) : ℂ)‖ ≤ 2 ^ N * (N * (N * t)) := by
    have e1 : P = ∏ i ∈ Finset.range N, (1 + ((Y : ℂ) * ζ) * ζ ^ i *
        (Real.exp (-(t * (i + 1))) : ℂ)) := by
      rw [hP, qPochhammer]
      refine Finset.prod_congr rfl fun i _ ↦ ?_
      rw [mul_pow, ← Complex.ofReal_pow, ← Real.exp_nat_mul]
      push_cast
      rw [show 1 - -(ζ * cexp (-(t : ℂ))) * (Y : ℂ) * (ζ ^ i * cexp (i * -(t : ℂ))) =
        1 + (Y : ℂ) * ζ * ζ ^ i * (cexp (-(t : ℂ)) * cexp (i * -(t : ℂ))) by ring,
        ← Complex.exp_add, show -(t : ℂ) + i * -t = -(t * (i + 1)) by ring]
    rw [e1, show ((1 + Y ^ N : ℝ) : ℂ) = 1 + (Y : ℂ) ^ N by push_cast; ring, ← hP1]
    refine (n75_d_prod_sub_prod _ _ ?_ ?_ N).trans ?_
    · intro i
      refine (norm_add_le _ _).trans ?_
      rw [norm_one, norm_mul, norm_mul, norm_mul, norm_pow, hζ1, one_pow, mul_one, mul_one,
        Complex.norm_real, Complex.norm_real, Real.norm_of_nonneg hY0.le,
        Real.norm_of_nonneg (Real.exp_pos _).le]
      have : Real.exp (-(t * (i + 1))) ≤ 1 := Real.exp_le_one_iff.2 (by
        rw [neg_nonpos]; positivity)
      nlinarith
    · intro i
      refine (norm_add_le _ _).trans ?_
      rw [norm_one, norm_mul, norm_mul, norm_pow, hζ1, one_pow, mul_one, mul_one,
        Complex.norm_real, Real.norm_of_nonneg hY0.le]
      linarith
    · gcongr
      calc ∑ i ∈ Finset.range N, ‖1 + (Y : ℂ) * ζ * ζ ^ i * (Real.exp (-(t * (i + 1))) : ℂ) -
            (1 + (Y : ℂ) * ζ * ζ ^ i)‖ ≤ ∑ _i ∈ Finset.range N, N * t := by
            refine Finset.sum_le_sum fun i hi ↦ ?_
            rw [show 1 + (Y : ℂ) * ζ * ζ ^ i * (Real.exp (-(t * (i + 1))) : ℂ) -
              (1 + (Y : ℂ) * ζ * ζ ^ i) = (Y : ℂ) * ζ * ζ ^ i *
                ((Real.exp (-(t * (i + 1))) - 1 : ℝ) : ℂ) by push_cast; ring,
              norm_mul, norm_mul, norm_mul, norm_pow, hζ1, one_pow, mul_one, mul_one,
              Complex.norm_real, Complex.norm_real, Real.norm_of_nonneg hY0.le, Real.norm_eq_abs,
              abs_sub_comm, abs_of_nonneg (by
                have : Real.exp (-(t * (i + 1))) ≤ 1 := Real.exp_le_one_iff.2 (by
                  rw [neg_nonpos]; positivity)
                linarith)]
            have h1 := n75_d_one_sub_exp_le (x := t * (i + 1)) (by positivity)
            have hi' : (i : ℝ) + 1 ≤ N := by
              have := Finset.mem_range.1 hi
              exact_mod_cast this
            have h2 : t * (i + 1) ≤ N * t := by nlinarith
            have h3 : 0 ≤ 1 - Real.exp (-(t * (i + 1))) := by
              have : Real.exp (-(t * (i + 1))) ≤ 1 := Real.exp_le_one_iff.2 (by
                rw [neg_nonpos]; positivity)
              linarith
            calc Y * (1 - Real.exp (-(t * (i + 1)))) ≤ 1 * (1 - Real.exp (-(t * (i + 1)))) :=
                  mul_le_mul_of_nonneg_right hY1 h3
              _ ≤ N * t := by linarith
        _ = N * (N * t) := by simp
  have hu1 : ‖n75_d_unit P - 1‖ ≤ 2 * (2 ^ N * (N * (N * t))) := by
    refine (n75_d_unit_sub_one hP0 (by positivity : (0 : ℝ) < 1 + Y ^ N)).trans ?_
    have h1 : (1 : ℝ) ≤ 1 + Y ^ N := by have := pow_pos hY0 N; linarith
    calc 2 * ‖P - ((1 + Y ^ N : ℝ) : ℂ)‖ / (1 + Y ^ N) ≤ 2 * ‖P - ((1 + Y ^ N : ℝ) : ℂ)‖ :=
          div_le_self (by positivity) h1
      _ ≤ _ := by gcongr
  have hR0 : n75_d_R180 N ζ c e N u t ≠ 0 := by
    rw [hR]; exact mul_ne_zero (by exact_mod_cast (by positivity : (0 : ℝ) <
      Real.exp (-(c * u * N / N)) * Real.exp (-(t * n75_d_E1 c e N))).ne') hP0
  rw [hb, ← hu, n75_d_unit_mul hβ0 hR0, hRu,
    show n75_d_unit (n75_d_beta180 ζ c e t (N * k)) * n75_d_unit P -
      n75_d_unit (n75_d_beta180 ζ c e t (N * k)) =
      n75_d_unit (n75_d_beta180 ζ c e t (N * k)) * (n75_d_unit P - 1) by ring, norm_mul,
    n75_d_norm_unit hβ0, one_mul]
  calc ‖n75_d_unit P - 1‖ ≤ 2 * (2 ^ N * (N * (N * t))) := hu1
    _ = _ := by ring

/-- The phase drift over `m` blocks. -/
lemma n75_d_phase_drift {N : ℕ} (hN : Odd N) {ζ : ℂ} (hζ : IsPrimitiveRoot ζ N) {c e : ℤ}
    (hce : Even (c + e)) {t : ℝ} (ht : 0 < t) (k₀ m : ℕ) :
    ‖n75_d_unit (n75_d_beta180 ζ c e t (N * (k₀ + m))) -
      n75_d_unit (n75_d_beta180 ζ c e t (N * k₀))‖ ≤ m * (2 ^ (N + 1) * N ^ 2 * t) := by
  induction m with
  | zero => simp
  | succ m ih =>
    have h := n75_d_phase_step hN hζ hce ht (k₀ + m)
    rw [show k₀ + m + 1 = k₀ + (m + 1) by ring] at h
    calc _ ≤ ‖n75_d_unit (n75_d_beta180 ζ c e t (N * (k₀ + (m + 1)))) -
          n75_d_unit (n75_d_beta180 ζ c e t (N * (k₀ + m)))‖ +
          ‖n75_d_unit (n75_d_beta180 ζ c e t (N * (k₀ + m))) -
            n75_d_unit (n75_d_beta180 ζ c e t (N * k₀))‖ := norm_sub_le_norm_sub_add_norm_sub _ _ _
      _ ≤ 2 ^ (N + 1) * N ^ 2 * t + m * (2 ^ (N + 1) * N ^ 2 * t) := add_le_add h ih
      _ = _ := by push_cast; ring

end MockTheta.N75
