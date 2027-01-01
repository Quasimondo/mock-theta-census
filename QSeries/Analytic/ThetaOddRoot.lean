module

public import Mathlib.Analysis.SpecialFunctions.Gaussian.PoissonSummation
public import Mathlib.NumberTheory.ModularForms.JacobiTheta.TwoVariable
public import Mathlib.Logic.Equiv.Fin.Basic
import Mathlib.Tactic

/-!
# `θ₄` near a root of unity of odd order

`θ₄(q) = Σ_{k∈ℤ} (−1)^k q^{k²} = 1 + 2Σ_{n≥1} (−1)ⁿ q^{n²}`. For `ζ = e^{2πih/m}` with `m` odd the
coefficient `a(k) = (−1)^k ζ^{k²}` satisfies `a(k + m) = −a(k)`, so
`θ₄(ζe^{−t}) = Σ_{r<m} a(r) Σ_{j∈ℤ} (−1)^j e^{−t(r+mj)²}`, and Poisson summation
(`Complex.tsum_exp_neg_quadratic`) turns each inner sum into
`(π/(tm²))^{1/2} Σ_n e^{−π²(n−1/2)²/(tm²)} e^{2πi(n−1/2)r/m}`, which has no constant term:

* `norm_tsum_alt_gauss_le`: `|Σ_j (−1)^j e^{−t(r+Mj)²}| ≤ (tM²/π)^{−1/2} Σ_n e^{−π²(n−1/2)²/(tM²)}`;
* `norm_theta4_odd_root_le`: `|θ₄(ζe^{−t})| ≤ C t^{−1/2} e^{−π²/(4m²t)}` for `0 < t ≤ 1`;
* `theta4_nat_eq_tsum_int`: the two forms of the series agree for `|q| < 1`.
-/

@[expose] public section

namespace QSeries.Analytic

open Complex Finset
open scoped Real

/-- `Σ_{n∈ℤ} e^{−an² + bn}` converges for `a > 0`. -/
lemma summable_exp_neg_quad {a : ℝ} (ha : 0 < a) (b : ℂ) :
    Summable fun n : ℤ ↦ cexp (-a * (n : ℂ) ^ 2 + b * n) := by
  have hpi : (π : ℂ) ≠ 0 := ofReal_ne_zero.2 Real.pi_ne_zero
  have h := (summable_jacobiTheta₂_term_iff (b / (2 * π * I)) (I * (a / π))).2 (by
    rw [mul_im, I_re, I_im, zero_mul, one_mul, zero_add, ← ofReal_div, ofReal_re]
    exact div_pos ha Real.pi_pos)
  refine h.congr fun n ↦ ?_
  rw [jacobiTheta₂_term]
  congr 1
  field_simp
  ring_nf
  rw [I_sq]
  ring

/-- `Σ_{n∈ℤ} e^{−an² + bn}` converges for real `a > 0`, `b`. -/
lemma summable_exp_neg_quad_real {a : ℝ} (ha : 0 < a) (b : ℝ) :
    Summable fun n : ℤ ↦ Real.exp (-a * (n : ℝ) ^ 2 + b * n) := by
  refine (summable_exp_neg_quad ha (b : ℂ)).norm.congr fun n ↦ ?_
  rw [Complex.norm_exp]
  congr 1
  have : -(a : ℂ) * (n : ℂ) ^ 2 + (b : ℂ) * (n : ℂ) = ((-a * (n : ℝ) ^ 2 + b * n : ℝ) : ℂ) := by
    push_cast; ring
  rw [this, ofReal_re]

/-- `Σ_{n∈ℤ} e^{−s(n−1/2)² + c}` converges for `s > 0`. -/
lemma summable_exp_half_shift {s : ℝ} (hs : 0 < s) (c : ℝ) :
    Summable fun n : ℤ ↦ Real.exp (-s * ((n : ℝ) - 1 / 2) ^ 2 + c) := by
  refine ((summable_exp_neg_quad_real hs s).mul_left (Real.exp (-s / 4 + c))).congr fun n ↦ ?_
  rw [← Real.exp_add]
  congr 1
  ring

lemma int_sq_sub_self_nonneg (n : ℤ) : (0 : ℝ) ≤ (n : ℝ) ^ 2 - n := by
  have h : (0 : ℤ) ≤ n ^ 2 - n := by
    rcases le_or_gt n 0 with h | h
    · nlinarith
    · nlinarith
  exact_mod_cast h

/-- `Σ_n e^{−s(n−1/2)²} ≤ e^{−s/4}·Σ_n e^{−s₀(n²−n)}` for `s ≥ s₀ > 0`. -/
lemma tsum_exp_half_shift_le {s₀ s : ℝ} (hs₀ : 0 < s₀) (hs : s₀ ≤ s) :
    ∑' n : ℤ, Real.exp (-s * ((n : ℝ) - 1 / 2) ^ 2) ≤
      Real.exp (-s / 4) * ∑' n : ℤ, Real.exp (-s₀ * ((n : ℝ) - 1 / 2) ^ 2 + s₀ / 4) := by
  have h1 := summable_exp_half_shift (hs₀.trans_le hs) 0
  have h2 := summable_exp_half_shift hs₀ (s₀ / 4)
  simp only [add_zero] at h1
  rw [← tsum_mul_left]
  refine h1.tsum_le_tsum (fun n ↦ ?_) (h2.mul_left _)
  rw [← Real.exp_add]
  refine Real.exp_le_exp.2 ?_
  have h0 := int_sq_sub_self_nonneg n
  nlinarith [mul_nonneg (sub_nonneg.2 hs) h0]

/-- **Poisson summation for an alternating shifted Gaussian**:
`|Σ_{j∈ℤ} (−1)^j e^{−t(r+Mj)²}| ≤ (tM²/π)^{−1/2}·Σ_{n∈ℤ} e^{−π²(n−1/2)²/(tM²)}`. -/
theorem norm_tsum_alt_gauss_le {t : ℝ} (ht : 0 < t) {M : ℝ} (hM : 0 < M) (r : ℝ) :
    ‖∑' j : ℤ, cexp (π * I * j) * cexp (-t * ((r : ℂ) + M * j) ^ 2)‖ ≤
      (t * M ^ 2 / π) ^ (-(1 / 2 : ℝ)) *
        ∑' n : ℤ, Real.exp (-(π ^ 2 / (t * M ^ 2)) * ((n : ℝ) - 1 / 2) ^ 2) := by
  have hpi : (π : ℂ) ≠ 0 := ofReal_ne_zero.2 Real.pi_ne_zero
  have hpi' := Real.pi_pos
  have hA : 0 < t * M ^ 2 / π := by positivity
  have hs : 0 < π ^ 2 / (t * M ^ 2) := by positivity
  have htc : (t : ℂ) ≠ 0 := ofReal_ne_zero.2 ht.ne'
  have hMc : (M : ℂ) ≠ 0 := ofReal_ne_zero.2 hM.ne'
  set a : ℂ := ((t * M ^ 2 / π : ℝ) : ℂ) with ha
  set b : ℂ := ((-(t * r * M / π) : ℝ) : ℂ) + I / 2 with hb
  have key := Complex.tsum_exp_neg_quadratic (a := a) (by rw [ha, ofReal_re]; exact hA) b
  have hL : ∀ j : ℤ, cexp (π * I * j) * cexp (-t * ((r : ℂ) + M * j) ^ 2) =
      cexp (-t * (r : ℂ) ^ 2) * cexp (-π * a * j ^ 2 + 2 * π * b * j) := fun j ↦ by
    rw [← Complex.exp_add, ← Complex.exp_add]
    congr 1
    rw [ha, hb]
    push_cast
    field_simp
    ring
  have hR : ∀ n : ℤ, ‖cexp (-π / a * (n + I * b) ^ 2)‖ =
      Real.exp (-(π ^ 2 / (t * M ^ 2)) * ((n : ℝ) - 1 / 2) ^ 2 + t * r ^ 2) := fun n ↦ by
    rw [Complex.norm_exp]
    congr 1
    have e : -π / a * (n + I * b) ^ 2 =
        ((-(π ^ 2 / (t * M ^ 2)) * ((n : ℝ) - 1 / 2) ^ 2 + t * r ^ 2 : ℝ) : ℂ) +
          ((2 * π * ((n : ℝ) - 1 / 2) * r / M : ℝ) : ℂ) * I := by
      rw [ha, hb]
      push_cast
      field_simp
      ring_nf
      simp only [I_sq, I_pow_three, I_pow_four]
      ring
    rw [e, add_re, ofReal_re, re_ofReal_mul, I_re, mul_zero, add_zero]
  have hsum := summable_exp_half_shift hs (t * r ^ 2)
  have hnorm : ‖1 / a ^ (1 / 2 : ℂ)‖ = (t * M ^ 2 / π) ^ (-(1 / 2 : ℝ)) := by
    have e : a ^ (1 / 2 : ℂ) = (((t * M ^ 2 / π) ^ (1 / 2 : ℝ) : ℝ) : ℂ) := by
      rw [ha, Complex.ofReal_cpow hA.le]
      push_cast
      rfl
    rw [e, norm_div, norm_one, Complex.norm_real, Real.norm_of_nonneg (by positivity),
      Real.rpow_neg hA.le, one_div]
  simp_rw [hL]
  rw [tsum_mul_left, key, norm_mul, norm_mul, hnorm]
  have h2 : ‖∑' n : ℤ, cexp (-π / a * (n + I * b) ^ 2)‖ ≤
      ∑' n : ℤ, Real.exp (-(π ^ 2 / (t * M ^ 2)) * ((n : ℝ) - 1 / 2) ^ 2 + t * r ^ 2) := by
    refine (norm_tsum_le_tsum_norm ?_).trans (le_of_eq (tsum_congr hR))
    exact hsum.congr fun n ↦ (hR n).symm
  have h3 : ∑' n : ℤ, Real.exp (-(π ^ 2 / (t * M ^ 2)) * ((n : ℝ) - 1 / 2) ^ 2 + t * r ^ 2) =
      Real.exp (t * r ^ 2) *
        ∑' n : ℤ, Real.exp (-(π ^ 2 / (t * M ^ 2)) * ((n : ℝ) - 1 / 2) ^ 2) := by
    rw [← tsum_mul_left]
    exact tsum_congr fun n ↦ by rw [← Real.exp_add, add_comm]
  have h4 : ‖cexp (-t * (r : ℂ) ^ 2)‖ = Real.exp (-(t * r ^ 2)) := by
    rw [Complex.norm_exp]
    congr 1
    have : -(t : ℂ) * (r : ℂ) ^ 2 = ((-(t * r ^ 2) : ℝ) : ℂ) := by push_cast; ring
    rw [this, ofReal_re]
  rw [h4]
  have hT : 0 ≤ ∑' n : ℤ, Real.exp (-(π ^ 2 / (t * M ^ 2)) * ((n : ℝ) - 1 / 2) ^ 2) :=
    tsum_nonneg fun _ ↦ (Real.exp_pos _).le
  have hP : 0 ≤ (t * M ^ 2 / π) ^ (-(1 / 2 : ℝ)) := by positivity
  calc Real.exp (-(t * r ^ 2)) * ((t * M ^ 2 / π) ^ (-(1 / 2 : ℝ)) *
        ‖∑' n : ℤ, cexp (-π / a * (n + I * b) ^ 2)‖)
      ≤ Real.exp (-(t * r ^ 2)) * ((t * M ^ 2 / π) ^ (-(1 / 2 : ℝ)) *
        (Real.exp (t * r ^ 2) *
          ∑' n : ℤ, Real.exp (-(π ^ 2 / (t * M ^ 2)) * ((n : ℝ) - 1 / 2) ^ 2))) := by
        rw [← h3]; gcongr
    _ = (Real.exp (-(t * r ^ 2)) * Real.exp (t * r ^ 2)) * ((t * M ^ 2 / π) ^ (-(1 / 2 : ℝ)) *
          ∑' n : ℤ, Real.exp (-(π ^ 2 / (t * M ^ 2)) * ((n : ℝ) - 1 / 2) ^ 2)) := by ring
    _ = _ := by rw [← Real.exp_add, neg_add_cancel, Real.exp_zero, one_mul]

/-! ### The coefficients `(−1)^k ζ^{k²}` -/

/-- `(−1)^{|k|} = (−1)^k`. -/
lemma theta4_neg_one_pow_natAbs (k : ℤ) : (-1 : ℂ) ^ k.natAbs = (-1 : ℂ) ^ k := by
  obtain ⟨n, rfl | rfl⟩ := k.eq_nat_or_neg
  · simp
  · have h : ((-1 : ℂ) ^ n)⁻¹ = (-1) ^ n := by rw [← inv_pow]; norm_num
    simp [h]

/-- `(−1)^j = e^{πij}`. -/
lemma theta4_neg_one_zpow_eq_cexp (j : ℤ) : (-1 : ℂ) ^ j = cexp (π * I * j) := by
  rw [mul_comm, Complex.exp_int_mul, exp_pi_mul_I]

variable {m : ℕ} {ζ : ℂ}

/-- For `m` odd and `ζ^m = 1`: `(−1)^{jm+r} ζ^{(jm+r)²} = (−1)^j·(−1)^r ζ^{r²}`. -/
lemma theta4_coeff_add (hm : Odd m) (hζ : ζ ^ m = 1) (hζ0 : ζ ≠ 0) (j r : ℤ) :
    (-1 : ℂ) ^ (j * m + r) * ζ ^ ((j * m + r) ^ 2) = (-1) ^ j * ((-1) ^ r * ζ ^ (r ^ 2)) := by
  have h1 : (-1 : ℂ) ^ (j * m + r) = (-1) ^ j * (-1) ^ r := by
    rw [zpow_add₀ (by norm_num), mul_comm j, zpow_mul, zpow_natCast, hm.neg_one_pow]
  have h2 : ζ ^ ((j * m + r) ^ 2) = ζ ^ (r ^ 2) := by
    rw [show (j * m + r) ^ 2 = r ^ 2 + (m : ℤ) * (j * (j * m + 2 * r)) by ring,
      zpow_add₀ hζ0, zpow_mul, zpow_natCast, hζ, one_zpow, mul_one]
  rw [h1, h2]
  ring

/-- The terms of `θ₄(ζe^{−t})` as `(−1)^k ζ^{k²} e^{−tk²}`. -/
lemma theta4_term_eq (ζ : ℂ) (t : ℝ) (k : ℤ) :
    (-1 : ℂ) ^ k.natAbs * (ζ * (Real.exp (-t) : ℂ)) ^ (k.natAbs ^ 2) =
      (-1 : ℂ) ^ k * ζ ^ (k ^ 2) * cexp (-t * (k : ℂ) ^ 2) := by
  have hk : ((k.natAbs ^ 2 : ℕ) : ℤ) = k ^ 2 := by
    rw [Nat.cast_pow, Int.natCast_natAbs, sq_abs]
  have hk' : ((k.natAbs ^ 2 : ℕ) : ℂ) = (k : ℂ) ^ 2 := by
    rw [← Int.cast_natCast, hk, Int.cast_pow]
  rw [theta4_neg_one_pow_natAbs, mul_pow, ← zpow_natCast ζ, hk, ofReal_exp, ← Complex.exp_nat_mul,
    mul_assoc, hk']
  congr 3
  push_cast
  ring

/-- **`θ₄` at a root of unity of odd order**: for `m` odd and `ζ = e^{2πih/m}` there is `C` with
`|Σ_{k∈ℤ} (−1)^k (ζe^{−t})^{k²}| ≤ C t^{−1/2} e^{−π²/(4m²t)}` for `0 < t ≤ 1`. -/
theorem norm_theta4_odd_root_le (hm : Odd m) (h : ℕ) : ∃ C : ℝ, ∀ t : ℝ, 0 < t → t ≤ 1 →
    ‖∑' k : ℤ, (-1 : ℂ) ^ k.natAbs *
        (cexp (2 * π * I * (h / m)) * (Real.exp (-t) : ℂ)) ^ (k.natAbs ^ 2)‖ ≤
      C * t ^ (-(1 / 2 : ℝ)) * Real.exp (-(π ^ 2 / (4 * m ^ 2 * t))) := by
  have hm0 : 0 < m := hm.pos
  have : NeZero m := ⟨hm0.ne'⟩
  have hmR : (0 : ℝ) < m := by exact_mod_cast hm0
  have hmC : (m : ℂ) ≠ 0 := by exact_mod_cast hm0.ne'
  have hpi := Real.pi_pos
  set ζ := cexp (2 * π * I * (h / m)) with hζdef
  have hζ0 : ζ ≠ 0 := Complex.exp_ne_zero _
  have hζm : ζ ^ m = 1 := by
    rw [hζdef, ← Complex.exp_nat_mul,
      show (m : ℂ) * (2 * π * I * (h / m)) = h * (2 * π * I) by field_simp]
    exact Complex.exp_nat_mul_two_pi_mul_I h
  have hζn : ‖ζ‖ = 1 := by
    have h1 : ‖ζ‖ ^ m = 1 := by rw [← norm_pow, hζm, norm_one]
    exact (pow_eq_one_iff_of_nonneg (norm_nonneg _) hm0.ne').1 h1
  set s₀ : ℝ := π ^ 2 / m ^ 2 with hs₀
  have hs₀p : 0 < s₀ := by positivity
  set K : ℝ := ∑' n : ℤ, Real.exp (-s₀ * ((n : ℝ) - 1 / 2) ^ 2 + s₀ / 4) with hK
  have hK0 : 0 ≤ K := tsum_nonneg fun _ ↦ (Real.exp_pos _).le
  refine ⟨m * ((m ^ 2 / π) ^ (-(1 / 2 : ℝ)) * K), fun t ht ht1 ↦ ?_⟩
  set F : ℤ → ℂ := fun k ↦ (-1 : ℂ) ^ k * ζ ^ (k ^ 2) * cexp (-t * (k : ℂ) ^ 2) with hF
  simp_rw [theta4_term_eq ζ t]
  have hFn : ∀ k, ‖F k‖ = ‖cexp (-t * (k : ℂ) ^ 2)‖ := fun k ↦ by
    simp only [hF, norm_mul, norm_zpow, norm_neg, norm_one, one_zpow, hζn, one_mul]
  have hFs : Summable F := by
    have h0 := (summable_exp_neg_quad ht 0).norm
    refine Summable.of_norm (h0.congr fun k ↦ ?_)
    rw [hFn]
    simp
  -- the residue classes modulo `m`
  set e := Int.divModEquiv m with he
  have hsplit : ∑' k, F k = ∑ r : Fin m, ∑' j : ℤ, F (j * m + ((r : ℕ) : ℤ)) := by
    have h1 : ∑' k, F k = ∑' p : ℤ × Fin m, F (e.symm p) := (e.symm.tsum_eq F).symm
    have hs1 : Summable fun p : ℤ × Fin m ↦ F (e.symm p) := e.symm.summable_iff.2 hFs
    have hs2 : Summable fun p : Fin m × ℤ ↦ F (e.symm (p.2, p.1)) :=
      (Equiv.prodComm (Fin m) ℤ).summable_iff.2 hs1
    have h2 : ∑' p : ℤ × Fin m, F (e.symm p) = ∑' p : Fin m × ℤ, F (e.symm (p.2, p.1)) :=
      ((Equiv.prodComm (Fin m) ℤ).tsum_eq fun p : ℤ × Fin m ↦ F (e.symm p)).symm
    rw [h1, h2, hs2.tsum_prod, tsum_fintype]
    rfl
  have hin : ∀ (r : ℕ) (j : ℤ), F (j * m + (r : ℤ)) =
      ((-1 : ℂ) ^ (r : ℤ) * ζ ^ ((r : ℤ) ^ 2)) *
        (cexp (π * I * j) * cexp (-t * (((r : ℝ) : ℂ) + ((m : ℝ) : ℂ) * j) ^ 2)) := by
    intro r j
    simp only [hF]
    rw [theta4_coeff_add hm hζm hζ0, theta4_neg_one_zpow_eq_cexp j]
    push_cast
    ring_nf
  set B : ℝ := (t * (m : ℝ) ^ 2 / π) ^ (-(1 / 2 : ℝ)) *
    ∑' n : ℤ, Real.exp (-(π ^ 2 / (t * (m : ℝ) ^ 2)) * ((n : ℝ) - 1 / 2) ^ 2) with hB
  have hr : ∀ r : Fin m, ‖∑' j : ℤ, F (j * m + ((r : ℕ) : ℤ))‖ ≤ B := fun r ↦ by
    simp_rw [hin]
    rw [tsum_mul_left, norm_mul]
    have h1 : ‖(-1 : ℂ) ^ ((r : ℕ) : ℤ) * ζ ^ (((r : ℕ) : ℤ) ^ 2)‖ = 1 := by
      simp only [norm_mul, norm_zpow, norm_neg, norm_one, one_zpow, hζn, one_mul]
    rw [h1, one_mul]
    exact norm_tsum_alt_gauss_le ht hmR r
  rw [hsplit]
  have hs : s₀ ≤ π ^ 2 / (t * (m : ℝ) ^ 2) := by
    rw [hs₀]
    apply div_le_div_of_nonneg_left (by positivity) (by positivity)
    nlinarith [sq_nonneg (m : ℝ)]
  have hBle : B ≤ (t * (m : ℝ) ^ 2 / π) ^ (-(1 / 2 : ℝ)) *
      (Real.exp (-(π ^ 2 / (t * (m : ℝ) ^ 2)) / 4) * K) := by
    rw [hB]
    gcongr
    exact tsum_exp_half_shift_le hs₀p hs
  have hsum : ‖∑ r : Fin m, ∑' j : ℤ, F (j * m + ((r : ℕ) : ℤ))‖ ≤ m * B := by
    refine (norm_sum_le_of_le _ fun r _ ↦ hr r).trans (le_of_eq ?_)
    rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
  refine hsum.trans ((mul_le_mul_of_nonneg_left hBle hmR.le).trans (le_of_eq ?_))
  have e1 : (t * (m : ℝ) ^ 2 / π) ^ (-(1 / 2 : ℝ)) =
      t ^ (-(1 / 2 : ℝ)) * ((m : ℝ) ^ 2 / π) ^ (-(1 / 2 : ℝ)) := by
    rw [mul_div_assoc, Real.mul_rpow ht.le (by positivity)]
  have e2 : -(π ^ 2 / (t * (m : ℝ) ^ 2)) / 4 = -(π ^ 2 / (4 * (m : ℝ) ^ 2 * t)) := by
    field_simp
  rw [e1, e2]
  ring

/-- The one-sided and the two-sided form of `θ₄(q)` agree for `|q| < 1`. -/
theorem theta4_nat_eq_tsum_int {q : ℂ} (hq : ‖q‖ < 1) :
    1 + 2 * ∑' n : ℕ, (-1 : ℂ) ^ (n + 1) * q ^ ((n + 1) ^ 2) =
      ∑' k : ℤ, (-1 : ℂ) ^ k.natAbs * q ^ (k.natAbs ^ 2) := by
  set g : ℕ → ℂ := fun n ↦ (-1 : ℂ) ^ n * q ^ (n ^ 2) with hg
  have hgs : Summable g := by
    refine Summable.of_norm_bounded (summable_geometric_of_lt_one (norm_nonneg q) hq) fun n ↦ ?_
    simp only [hg, norm_mul, norm_pow, norm_neg, norm_one, one_pow, one_mul]
    exact pow_le_pow_of_le_one (norm_nonneg _) hq.le (Nat.le_self_pow two_ne_zero n)
  have hgs1 : Summable fun n ↦ g (n + 1) := (summable_nat_add_iff 1).2 hgs
  have h1 : HasSum (fun n : ℕ ↦ (-1 : ℂ) ^ (n : ℤ).natAbs * q ^ ((n : ℤ).natAbs ^ 2))
      (1 + ∑' n, g (n + 1)) := by
    have h0 := hgs.hasSum
    rw [hgs.tsum_eq_zero_add] at h0
    have e0 : g 0 = 1 := by simp [hg]
    rw [e0] at h0
    refine h0.congr_fun fun n ↦ ?_
    rw [Int.natAbs_natCast]
  have h2 : HasSum (fun n : ℕ ↦ (-1 : ℂ) ^ (-((n : ℤ) + 1)).natAbs *
      q ^ ((-((n : ℤ) + 1)).natAbs ^ 2)) (∑' n, g (n + 1)) := by
    have e : ∀ n : ℕ, (-((n : ℤ) + 1)).natAbs = n + 1 := fun n ↦ by omega
    refine hgs1.hasSum.congr_fun fun n ↦ ?_
    rw [e]
  rw [(HasSum.of_nat_of_neg_add_one
    (f := fun k : ℤ ↦ (-1 : ℂ) ^ k.natAbs * q ^ (k.natAbs ^ 2)) h1 h2).tsum_eq]
  simp only [hg]
  ring

end QSeries.Analytic
