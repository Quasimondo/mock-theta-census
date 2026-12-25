module

public import MockTheta.Z8U
public import MockTheta.N75FObs
public import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Tactic

/-!
# v188 Observation M77: the saddles at the golden ratio and the constants of the four terms

For d3711 (class `(a, b, c; s₁, s₂) = (3, −1, 3; +, +)`, `d = e = −1`), with the saddle equations,
the exponent `λ`, the matrix `H` and the constant `G` of Lemma P178 and Observation M63 of v184:

* (a) `x₁ = x₂ = −1/φ`, `ℓ = −log φ − iπ`, `m = n = −1`: `2ℓ − Log(1 + x) = 2πim`, `λ = 71πi/60`
  (with `Li₂(1/φ) = π²/10 − log²φ`), `H` has the eigenvalues `φ² + 1`, `φ² + 3`, and
  `G = 2iφ³/√((φ² + 1)(φ² + 3)) = 1.879163i`;
* (b) `x₁ = x₂ = φ`, `ℓ = log φ`, `m = n = 0`: the saddle equations, `λ = −iπ/60` (with
  `Li₂(−φ) = −π²/10 − log²φ`), the eigenvalues `1 + s`, `3 + s` (`s = φ^{−2}`), and
  `G = −2i/(φ³√((1 + s)(3 + s))) = −0.218391i`;
* (d) the real root `y = 1.3247179572` of `y³ = y + 1`, `θ = (3ℓ²/2 + Li₂(−y) + π²/12)/(2π) =
  −0.0154374` (`ℓ = log y`), and `D = 2y^{−1/2}√2/(√(1 + y)√(iH₁)(1 − 1/(2y))) = 1.6607·e^{−iπ/4}`
  with `H₁ = 3 − y/(1 + y)`.

`Li₂(−x)` for `x > 1` is the principal value, written by the inversion formula
`Li₂(−x) = −π²/6 − ½log²x − Li₂(−1/x)` (`n77_ll_Li2neg`). Square roots of `iμ` are principal
(`cpow`), `x^{d/2} = e^{dℓ/2}` with the chosen logarithm `ℓ`.
-/

@[expose] public section

open Complex

noncomputable section

namespace MockTheta.N77

open MockTheta.V189 MockTheta.Z8 MockTheta.N75

/-- `Li₂(−x)` for `x ≥ 1`, by the inversion formula: `−π²/6 − ½log²x − Li₂(−1/x)`. -/
def n77_ll_Li2neg (x : ℝ) : ℝ := -Real.pi ^ 2 / 6 - Real.log x ^ 2 / 2 - Li2R (-x⁻¹)

/-- The constant `G = x^{d/2}x^{e/2}·2/(√(1 + x₁)√(1 + x₂)√μ₁√μ₂)` of v184 at `x₁ = x₂ = x` real,
`d = e = −1`, with `x^{−1/2} = e^{−ℓ/2}` and `μ_k` the eigenvalues of `iH` (`iA₁`, `iA₂`). -/
def n77_ll_Gf (x A₁ A₂ : ℝ) (ℓ : ℂ) : ℂ :=
  cexp (-ℓ / 2) * cexp (-ℓ / 2) * 2 / (((√(1 + x) : ℝ) : ℂ) * ((√(1 + x) : ℝ) : ℂ) *
    (I * A₁) ^ (1 / 2 : ℂ) * (I * A₂) ^ (1 / 2 : ℂ))

/-- The principal square root of `iA`, `A > 0`: `√A·e^{iπ/4}`. -/
lemma n77_ll_sqrt_I_mul {A : ℝ} (hA : 0 < A) :
    (I * A) ^ (1 / 2 : ℂ) = (√A : ℂ) * cexp (Real.pi / 4 * I) := by
  rw [cpow_def_of_ne_zero (by simp [hA.ne']), mul_comm I, log_ofReal_mul hA I_ne_zero, log_I,
    show ((Real.log A : ℂ) + Real.pi / 2 * I) * (1 / 2) = ((Real.log A / 2 : ℝ) : ℂ) +
      Real.pi / 4 * I by push_cast; ring, Complex.exp_add, ← ofReal_exp]
  congr 2
  rw [Real.sqrt_eq_rpow, Real.rpow_def_of_pos hA]
  ring_nf

lemma n77_ll_sqrt_I_mul_two {A B : ℝ} (hA : 0 < A) (hB : 0 < B) :
    (I * A) ^ (1 / 2 : ℂ) * (I * B) ^ (1 / 2 : ℂ) = I * (√(A * B) : ℂ) := by
  rw [n77_ll_sqrt_I_mul hA, n77_ll_sqrt_I_mul hB, Real.sqrt_mul hA.le]
  have h : cexp (Real.pi / 4 * I) * cexp (Real.pi / 4 * I) = I := by
    rw [← Complex.exp_add, show (Real.pi : ℂ) / 4 * I + Real.pi / 4 * I = (Real.pi / 2 : ℂ) * I by
      ring, Complex.exp_mul_I, ← ofReal_ofNat, ← ofReal_div, ← ofReal_cos, ← ofReal_sin,
      Real.cos_pi_div_two, Real.sin_pi_div_two]
    simp
  push_cast
  linear_combination ((√A : ℂ) * √B) * h

local notation "φ" => Real.goldenRatio

lemma n77_ll_gold_pos : 0 < φ := Real.goldenRatio_pos

lemma n77_ll_one_sub_inv_gold : 1 - φ⁻¹ = φ⁻¹ ^ 2 := by
  have h := Real.goldenRatio_sq
  have h0 := n77_ll_gold_pos.ne'
  generalize φ = x at h h0 ⊢
  field_simp
  linear_combination h

/-- The logarithm `ℓ = −log φ − iπ` of `x = −1/φ`. -/
def n77_ll_la : ℂ := -(Real.log φ : ℂ) - Real.pi * I

lemma n77_ll_exp_la : cexp n77_ll_la = ((-φ⁻¹ : ℝ) : ℂ) := by
  rw [n77_ll_la, sub_eq_add_neg, Complex.exp_add, ← ofReal_neg, ← ofReal_exp, Real.exp_neg,
    Real.exp_log n77_ll_gold_pos, show -((Real.pi : ℂ) * I) = (-Real.pi : ℝ) * I by push_cast; ring,
    Complex.exp_mul_I, ← ofReal_cos, ← ofReal_sin, Real.cos_neg, Real.sin_neg, Real.cos_pi,
    Real.sin_pi]
  push_cast
  ring

/-- (a) The saddle `x₁ = x₂ = −1/φ` of d3711, on the line `arg x = −π`: `Im ℓ = −π` and
`aℓ₁ + bℓ₂ − Log(1 + x₁) = 2ℓ − Log(1 + x) = 2πi·(−1)`; `H = [[3 + φ, −1], [−1, 3 + φ]]` with the
eigenvalues `φ² + 1`, `φ² + 3`; the exponent `λ = 71πi/60`; and
`G = 2iφ³/√((φ² + 1)(φ² + 3))`. -/
theorem n77_ll_m77_a :
    n77_ll_la.im = -Real.pi ∧
    3 * n77_ll_la + (-1) * n77_ll_la - Complex.log (1 + cexp n77_ll_la) =
      2 * Real.pi * I * (-1) ∧
    (3 - (-φ⁻¹) / (1 + (-φ⁻¹)) - 1 = φ ^ 2 + 1 ∧ 3 - (-φ⁻¹) / (1 + (-φ⁻¹)) + 1 = φ ^ 2 + 3) ∧
    I / (2 * Real.pi) * (3 * n77_ll_la ^ 2 / 2 + (-1) * n77_ll_la * n77_ll_la +
      3 * n77_ll_la ^ 2 / 2 + Li2R φ⁻¹ + Li2R φ⁻¹ + Real.pi ^ 2 / 6 -
      2 * Real.pi * I * ((-1) * n77_ll_la + (-1) * n77_ll_la)) = 71 * Real.pi * I / 60 ∧
    n77_ll_Gf (-φ⁻¹) (φ ^ 2 + 1) (φ ^ 2 + 3) n77_ll_la =
      2 * I * (φ : ℂ) ^ 3 / (√((φ ^ 2 + 1) * (φ ^ 2 + 3)) : ℝ) := by
  have hφ := n77_ll_gold_pos
  have hφ0 := hφ.ne'
  have hsq := Real.goldenRatio_sq
  have h1 := n77_ll_one_sub_inv_gold
  have hpi := Real.pi_pos
  refine ⟨by simp [n77_ll_la], ?_, ?_, ?_, ?_⟩
  · rw [n77_ll_exp_la, ← ofReal_one, ← ofReal_add, show (1 : ℝ) + -φ⁻¹ = φ⁻¹ ^ 2 by linarith,
      ← ofReal_log (by positivity), Real.log_pow, Real.log_inv, n77_ll_la]
    push_cast
    ring
  · have h2 : (1 : ℝ) + -φ⁻¹ = φ⁻¹ ^ 2 := by linarith
    rw [h2]
    generalize φ = x at hφ0 hsq ⊢
    constructor <;> (field_simp; linear_combination (-1 : ℝ) * hsq)
  · rw [Li2R_inv_gold, n77_ll_la]
    have hpi0 : (Real.pi : ℂ) ≠ 0 := by exact_mod_cast hpi.ne'
    have hin : (3 * (-(Real.log φ : ℂ) - Real.pi * I) ^ 2 / 2 +
        (-1) * (-(Real.log φ : ℂ) - Real.pi * I) * (-(Real.log φ : ℂ) - Real.pi * I) +
        3 * (-(Real.log φ : ℂ) - Real.pi * I) ^ 2 / 2 +
        ((Real.pi ^ 2 / 10 - Real.log φ ^ 2 : ℝ) : ℂ) +
        ((Real.pi ^ 2 / 10 - Real.log φ ^ 2 : ℝ) : ℂ) +
        Real.pi ^ 2 / 6 - 2 * Real.pi * I * ((-1) * (-(Real.log φ : ℂ) - Real.pi * I) +
          (-1) * (-(Real.log φ : ℂ) - Real.pi * I))) = 71 * Real.pi ^ 2 / 30 := by
      push_cast
      linear_combination (-2 * (Real.pi : ℂ) ^ 2) * I_sq
    rw [hin]
    field_simp
    ring
  · have hA1 : 0 < φ ^ 2 + 1 := by positivity
    have hA2 : 0 < φ ^ 2 + 3 := by positivity
    rw [n77_ll_Gf, mul_assoc (_ * _) ((I * _) ^ _), n77_ll_sqrt_I_mul_two hA1 hA2,
      ← Complex.exp_add, show -n77_ll_la / 2 + -n77_ll_la / 2 = -n77_ll_la by ring,
      Complex.exp_neg, n77_ll_exp_la, ← ofReal_mul,
      Real.mul_self_sqrt (by linarith [sq_nonneg φ⁻¹]),
      show (1 : ℝ) + -φ⁻¹ = φ⁻¹ ^ 2 by linarith]
    have hP : (√((φ ^ 2 + 1) * (φ ^ 2 + 3)) : ℂ) ≠ 0 := by
      have := Real.sqrt_pos.2 (mul_pos hA1 hA2)
      exact_mod_cast this.ne'
    have hφc : (φ : ℂ) ≠ 0 := by exact_mod_cast hφ0
    generalize (√((φ ^ 2 + 1) * (φ ^ 2 + 3)) : ℝ) = P at hP ⊢
    generalize φ = x at hφc ⊢
    push_cast
    field_simp
    linear_combination (-1 : ℂ) * I_sq

/-- (b) The saddle `x₁ = x₂ = φ` of d3711, on the line `arg x = 0`: `2ℓ − Log(1 + x) = 0`
(`ℓ = log φ`, `m = n = 0`); `H = [[3 − 1/φ, −1], [−1, 3 − 1/φ]]` with the eigenvalues `1 + s`,
`3 + s` (`s = φ^{−2}`); `λ = −iπ/60` with `Li₂(−φ) = −π²/10 − log²φ`; and
`G = −2i/(φ³√((1 + s)(3 + s)))`. -/
theorem n77_ll_m77_b :
    3 * (Real.log φ : ℂ) + (-1) * (Real.log φ : ℂ) - Complex.log (1 + cexp (Real.log φ : ℂ)) =
      2 * Real.pi * I * 0 ∧
    (3 - φ / (1 + φ) - 1 = 1 + n75_s ∧ 3 - φ / (1 + φ) + 1 = 3 + n75_s) ∧
    n77_ll_Li2neg φ = -Real.pi ^ 2 / 10 - Real.log φ ^ 2 ∧
    I / (2 * Real.pi) * (3 * (Real.log φ : ℂ) ^ 2 / 2 + (-1) * Real.log φ * Real.log φ +
      3 * (Real.log φ : ℂ) ^ 2 / 2 + n77_ll_Li2neg φ + n77_ll_Li2neg φ + Real.pi ^ 2 / 6 -
      2 * Real.pi * I * (0 * Real.log φ + 0 * Real.log φ)) = -(Real.pi * I / 60) ∧
    n77_ll_Gf φ (1 + n75_s) (3 + n75_s) (Real.log φ) =
      -2 * I / ((φ : ℂ) ^ 3 * (√((1 + n75_s) * (3 + n75_s)) : ℝ)) := by
  have hφ := n77_ll_gold_pos
  have hφ0 := hφ.ne'
  have hsq := Real.goldenRatio_sq
  have h1 := n77_ll_one_sub_inv_gold
  have hpi := Real.pi_pos
  have hli : n77_ll_Li2neg φ = -Real.pi ^ 2 / 10 - Real.log φ ^ 2 := by
    rw [n77_ll_Li2neg, z8_Li2R_neg_inv_gold]
    ring
  have hs0 : 0 ≤ n75_s := by rw [n75_s]; positivity
  refine ⟨?_, ?_, hli, ?_, ?_⟩
  · rw [← ofReal_exp, Real.exp_log hφ, ← ofReal_one, ← ofReal_add, ← ofReal_log (by positivity),
      show (1 : ℝ) + φ = φ ^ 2 by linarith, Real.log_pow]
    push_cast
    ring
  · rw [n75_s]
    generalize φ = x at hφ0 hsq h1 ⊢
    have hx1 : 1 + x ≠ 0 := by
      intro h
      have : x ^ 2 = 0 := by linarith
      exact hφ0 (pow_eq_zero_iff (n := 2) (by norm_num) |>.1 this)
    constructor <;> (field_simp; linear_combination hsq)
  · rw [hli]
    have hpi0 : (Real.pi : ℂ) ≠ 0 := by exact_mod_cast hpi.ne'
    push_cast
    field_simp
    ring
  · have hA1 : 0 < 1 + n75_s := by linarith
    have hA2 : 0 < 3 + n75_s := by linarith
    rw [n77_ll_Gf, mul_assoc (_ * _) ((I * _) ^ _), n77_ll_sqrt_I_mul_two hA1 hA2,
      ← Complex.exp_add, show -(Real.log φ : ℂ) / 2 + -(Real.log φ : ℂ) / 2 = -(Real.log φ : ℂ) by
        ring, Complex.exp_neg, ← ofReal_exp, Real.exp_log hφ, ← ofReal_mul,
      Real.mul_self_sqrt (by linarith), show (1 : ℝ) + φ = φ ^ 2 by linarith]
    have hP : (√((1 + n75_s) * (3 + n75_s)) : ℂ) ≠ 0 := by
      have := Real.sqrt_pos.2 (mul_pos hA1 hA2)
      exact_mod_cast this.ne'
    have hφc : (φ : ℂ) ≠ 0 := by exact_mod_cast hφ0
    generalize (√((1 + n75_s) * (3 + n75_s)) : ℝ) = P at hP ⊢
    generalize φ = x at hφc ⊢
    push_cast
    field_simp
    linear_combination I_sq

lemma n77_ll_sqrt5_bounds : 2.2360679774 < √5 ∧ √5 < 2.2360679775 := by
  constructor
  · rw [Real.lt_sqrt (by norm_num)]; norm_num
  · rw [Real.sqrt_lt' (by norm_num)]; norm_num

lemma n77_ll_gold_bounds : 1.6180339887 < φ ∧ φ < 1.61803398875 := by
  obtain ⟨h1, h2⟩ := n77_ll_sqrt5_bounds
  rw [Real.goldenRatio]
  constructor <;> linarith

/-- The numerical values `G(−1/φ) = 1.879163i` and `G(φ) = −0.2183905i` (the text: `1.879163i`,
`−0.218391i`; §4: `1.879162832i`, `−0.2183905161i`). -/
theorem n77_ll_m77_G_values :
    1.879162 < 2 * φ ^ 3 / √((φ ^ 2 + 1) * (φ ^ 2 + 3)) ∧
      2 * φ ^ 3 / √((φ ^ 2 + 1) * (φ ^ 2 + 3)) < 1.879164 ∧
    0.2183905 < 2 / (φ ^ 3 * √((1 + n75_s) * (3 + n75_s))) ∧
      2 / (φ ^ 3 * √((1 + n75_s) * (3 + n75_s))) < 0.2183906 := by
  obtain ⟨hl, hu⟩ := n77_ll_gold_bounds
  have hφ := n77_ll_gold_pos
  have hsq := Real.goldenRatio_sq
  have hs : n75_s = 2 - φ := by
    rw [n75_s]
    generalize φ = x at hφ hsq ⊢
    field_simp
    nlinarith [hsq]
  have hQa : 0 < (φ ^ 2 + 1) * (φ ^ 2 + 3) := by positivity
  have hQb : 0 < (1 + n75_s) * (3 + n75_s) := by rw [hs]; nlinarith
  have hva : (2 * φ ^ 3 / √((φ ^ 2 + 1) * (φ ^ 2 + 3))) ^ 2 = 4 * (8 * φ + 5) / (7 * φ + 9) := by
    rw [div_pow, Real.sq_sqrt hQa.le]
    have h7 : 0 < 7 * φ + 9 := by linarith
    rw [div_eq_div_iff hQa.ne' h7.ne']
    have h3 : φ ^ 3 = 2 * φ + 1 := by nlinarith [hsq]
    have h4 : φ ^ 4 = 3 * φ + 2 := by nlinarith [hsq]
    have h6 : φ ^ 6 = 8 * φ + 5 := by nlinarith [hsq]
    nlinarith [hsq]
  have hvb : (2 / (φ ^ 3 * √((1 + n75_s) * (3 + n75_s)))) ^ 2 = 4 / (37 * φ + 24) := by
    rw [div_pow, mul_pow, Real.sq_sqrt hQb.le, hs]
    have h37 : 0 < 37 * φ + 24 := by linarith
    have h3 : φ ^ 3 = 2 * φ + 1 := by nlinarith [hsq]
    rw [div_eq_div_iff (by rw [← hs]; positivity) h37.ne', h3]
    nlinarith [hsq]
  have hpa : 0 < 2 * φ ^ 3 / √((φ ^ 2 + 1) * (φ ^ 2 + 3)) := by positivity
  have hpb : 0 < 2 / (φ ^ 3 * √((1 + n75_s) * (3 + n75_s))) := by positivity
  have key : ∀ v lo hi : ℝ, 0 < v → 0 < lo → 0 < hi → lo ^ 2 < v ^ 2 → v ^ 2 < hi ^ 2 →
      lo < v ∧ v < hi := fun v lo hi hv hlo hhi h1 h2 ↦
    ⟨(pow_lt_pow_iff_left₀ hlo.le hv.le two_ne_zero).1 h1,
      (pow_lt_pow_iff_left₀ hv.le hhi.le two_ne_zero).1 h2⟩
  have ha := key _ 1.879162 1.879164 hpa (by norm_num) (by norm_num)
    (by rw [hva, lt_div_iff₀ (by linarith)]; nlinarith)
    (by rw [hva, div_lt_iff₀ (by linarith)]; nlinarith)
  have hb := key _ 0.2183905 0.2183906 hpb (by norm_num) (by norm_num)
    (by rw [hvb, lt_div_iff₀ (by linarith)]; nlinarith)
    (by rw [hvb, div_lt_iff₀ (by linarith)]; nlinarith)
  exact ⟨ha.1, ha.2, hb.1, hb.2⟩

/-! ### (d) The real root of the Weeks cubic -/

/-- Partial sums `Σ_{i<n} (−1)^i a^{i+1}/(i + 1)²` in `ℚ` (for kernel evaluation). -/
def n77_ll_Sr (a : ℚ) : ℕ → ℚ
  | 0 => 0
  | n + 1 => n77_ll_Sr a n + (-1) ^ n * a ^ (n + 1) / ((n : ℚ) + 1) ^ 2

lemma n77_ll_Sr_eq (a : ℚ) (n : ℕ) : ((n77_ll_Sr a n : ℚ) : ℝ) =
    ∑ i ∈ Finset.range n, (-1) ^ i * ((a : ℝ) ^ (i + 1) / ((i : ℝ) + 1) ^ 2) := by
  induction n with
  | zero => simp [n77_ll_Sr]
  | succ n ih =>
    rw [n77_ll_Sr, Finset.sum_range_succ, ← ih]
    push_cast
    ring

/-- `Li₂(−a)` lies between `−S_{2k+1}(a)` and `−S_{2k}(a)` for `0 ≤ a ≤ 1` (alternating series). -/
lemma n77_ll_Li2R_neg_bounds {a : ℝ} (ha0 : 0 ≤ a) (ha1 : a ≤ 1) (k : ℕ) :
    -∑ i ∈ Finset.range (2 * k + 1), (-1) ^ i * (a ^ (i + 1) / ((i : ℝ) + 1) ^ 2) ≤ Li2R (-a) ∧
      Li2R (-a) ≤ -∑ i ∈ Finset.range (2 * k), (-1) ^ i * (a ^ (i + 1) / ((i : ℝ) + 1) ^ 2) := by
  set f : ℕ → ℝ := fun i ↦ a ^ (i + 1) / ((i : ℝ) + 1) ^ 2 with hf
  have hsum : Summable fun i : ℕ ↦ (-1) ^ i * f i := by
    refine Summable.of_norm_bounded summable_inv_sq' fun i ↦ ?_
    rw [norm_mul, norm_pow, norm_neg, norm_one, one_pow, one_mul, hf, Real.norm_eq_abs,
      abs_of_nonneg (by positivity)]
    change a ^ (i + 1) / ((i : ℝ) + 1) ^ 2 ≤ 1 / ((i : ℝ) + 1) ^ 2
    gcongr
    exact pow_le_one₀ ha0 ha1
  have hLi : Li2R (-a) = -∑' i, (-1) ^ i * f i := by
    rw [Li2R, ← tsum_neg]
    refine tsum_congr fun i ↦ ?_
    rw [hf, neg_pow, pow_succ (-1 : ℝ) i]
    ring
  have hanti : Antitone f := by
    refine antitone_nat_of_succ_le fun i ↦ ?_
    rw [hf]
    simp only
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    have h1 : a ^ (i + 1 + 1) ≤ a ^ (i + 1) := pow_le_pow_of_le_one ha0 ha1 (by omega)
    have h2 : ((i : ℝ) + 1) ^ 2 ≤ (((i + 1 : ℕ) : ℝ) + 1) ^ 2 := by
      push_cast; nlinarith [(Nat.cast_nonneg i : (0 : ℝ) ≤ i)]
    exact mul_le_mul h1 h2 (by positivity) (by positivity)
  have ht := hsum.hasSum.tendsto_sum_nat
  rw [hLi]
  exact ⟨neg_le_neg (hanti.tendsto_le_alternating_series ht k),
    neg_le_neg (hanti.alternating_series_le_tendsto ht k)⟩

/-- `Li₂` is monotone on `[−1/2 − 1/2 + 1/10, 0] = [−9/10, 0]`. -/
lemma n77_ll_Li2R_mono : MonotoneOn Li2R (Set.Icc (-9 / 10) 0) := by
  have hd : ∀ x ∈ Set.Icc (-9 / 10 : ℝ) 0, HasDerivAt Li2R (Li2d x) x := by
    intro x hx
    exact hasDerivAt_Li2R (by rw [abs_lt]; constructor <;> linarith [hx.1, hx.2])
  refine monotoneOn_of_deriv_nonneg (convex_Icc _ _)
    (fun x hx ↦ (hd x hx).continuousAt.continuousWithinAt)
    (fun x hx ↦ (hd x (interior_subset hx)).differentiableAt.differentiableWithinAt)
    fun x hx ↦ ?_
  rw [interior_Icc] at hx
  rw [(hd x (Set.Ioo_subset_Icc_self hx)).deriv]
  have h := mul_Li2d (x := x) (by rw [abs_lt]; constructor <;> linarith [hx.1, hx.2])
  have hl : 0 < Real.log (1 - x) := Real.log_pos (by linarith [hx.2])
  by_contra hneg
  rw [not_le] at hneg
  nlinarith [hx.2]

/-- (d) The real root `y` of the Weeks cubic `y³ = y + 1` (every real root): `y = 1.3247179572…`;
it is a saddle of the sum in one variable (`cℓ − Log(1 + y) = 0`, `c = 3`, `ℓ = log y`, `n = 0`);
the exponent `λ₁ = (i/2π)(3ℓ²/2 + Li₂(−y) + π²/12) = iθ` with
`θ = −0.01543736…` (the text: `−0.0154374`, §4: `−0.0154373673`); and
`D = 2y^{−1/2}√2/(√(1 + y)√(iH₁)(1 − 1/(2y)))`, `H₁ = 3 − y/(1 + y)`, is `r·e^{−iπ/4}` with
`r = 1.6607…`. -/
theorem n77_ll_m77_d (y : ℝ) (hy : y ^ 3 = y + 1) :
    (1.3247179572 < y ∧ y < 1.3247179573) ∧
    3 * Real.log y - Real.log (1 + y) = 0 ∧
    (-0.015437369 < (3 * Real.log y ^ 2 / 2 + n77_ll_Li2neg y + Real.pi ^ 2 / 12) / (2 * Real.pi) ∧
      (3 * Real.log y ^ 2 / 2 + n77_ll_Li2neg y + Real.pi ^ 2 / 12) / (2 * Real.pi) <
        -0.015437366) ∧
    ∃ r : ℝ, 1.66065 < r ∧ r < 1.66075 ∧
      2 * cexp (-(Real.log y : ℂ) / 2) * √2 / ((√(1 + y) : ℝ) *
        (I * (3 - y / (1 + y) : ℝ)) ^ (1 / 2 : ℂ) * (1 - 1 / (2 * y))) =
        r * cexp (-(Real.pi / 4 * I)) := by
  -- the root
  have hy1 : 1 < y := by
    by_contra h
    rw [not_lt] at h
    rcases le_or_gt y 0 with h0 | h0
    · nlinarith [sq_nonneg y, sq_nonneg (y + 1)]
    · nlinarith [mul_pos h0 h0]
  have hlo : 1.3247179572 < y := by
    by_contra h
    rw [not_lt] at h
    nlinarith [mul_pos (by linarith : (0 : ℝ) < y) (by linarith : (0 : ℝ) < y)]
  have hhi : y < 1.3247179573 := by
    by_contra h
    rw [not_lt] at h
    nlinarith [mul_pos (by linarith : (0 : ℝ) < y) (by linarith : (0 : ℝ) < y)]
  have hy0 : 0 < y := by linarith
  refine ⟨⟨hlo, hhi⟩, ?_, ?_, ?_⟩
  · rw [add_comm 1 y, ← hy, Real.log_pow]
    push_cast
    ring
  · -- `log y`
    have hexp := fun x : ℝ ↦ fun (hx : |x| ≤ 1) ↦ Real.exp_bound hx (n := 10) (by norm_num)
    have hl1 : 0.2811995742 < Real.log y := by
      rw [Real.lt_log_iff_exp_lt hy0]
      have h := hexp 0.2811995742 (by norm_num [abs_of_pos])
      rw [abs_le] at h
      norm_num [Finset.sum_range_succ, Nat.factorial, abs_of_pos] at h
      linarith [h.2]
    have hl2 : Real.log y < 0.2811995744 := by
      rw [Real.log_lt_iff_lt_exp hy0]
      have h := hexp 0.2811995744 (by norm_num [abs_of_pos])
      rw [abs_le] at h
      norm_num [Finset.sum_range_succ, Nat.factorial, abs_of_pos] at h
      linarith [h.1]
    -- `Li₂(−1/y)`
    have hinv1 : (75487766 / 10 ^ 8 : ℝ) < y⁻¹ := by
      rw [lt_inv_comm₀ (by norm_num) hy0]; norm_num; linarith
    have hinv2 : y⁻¹ < (75487767 / 10 ^ 8 : ℝ) := by
      rw [inv_lt_comm₀ hy0 (by norm_num)]; norm_num; linarith
    have hL1 : Li2R (-y⁻¹) ≤ Li2R (-(75487766 / 10 ^ 8 : ℝ)) :=
      n77_ll_Li2R_mono ⟨by linarith, by linarith⟩ ⟨by norm_num, by norm_num⟩ (by linarith)
    have hL2 : Li2R (-(75487767 / 10 ^ 8 : ℝ)) ≤ Li2R (-y⁻¹) :=
      n77_ll_Li2R_mono ⟨by norm_num, by norm_num⟩ ⟨by linarith, by linarith⟩ (by linarith)
    have hS1 := (n77_ll_Li2R_neg_bounds (a := (75487766 / 10 ^ 8 : ℝ)) (by norm_num)
      (by norm_num) 25).2
    have hS2 := (n77_ll_Li2R_neg_bounds (a := (75487767 / 10 ^ 8 : ℝ)) (by norm_num)
      (by norm_num) 25).1
    have e1 := n77_ll_Sr_eq (75487766 / 10 ^ 8) (2 * 25)
    have e2 := n77_ll_Sr_eq (75487767 / 10 ^ 8) (2 * 25 + 1)
    push_cast at e1 e2
    rw [← e1] at hS1
    rw [← e2] at hS2
    have q1 : (6463979883 / 10 ^ 10 : ℚ) < n77_ll_Sr (75487766 / 10 ^ 8) (2 * 25) := by
      decide +kernel
    have q2 : n77_ll_Sr (75487767 / 10 ^ 8) (2 * 25 + 1) < (6463979961 / 10 ^ 10 : ℚ) := by
      decide +kernel
    have r1 : ((6463979883 / 10 ^ 10 : ℚ) : ℝ) < (n77_ll_Sr (75487766 / 10 ^ 8) (2 * 25) : ℝ) :=
      by exact_mod_cast q1
    have r2 : (n77_ll_Sr (75487767 / 10 ^ 8) (2 * 25 + 1) : ℝ) < ((6463979961 / 10 ^ 10 : ℚ) : ℝ) :=
      by exact_mod_cast q2
    push_cast at r1 r2
    have hLi1 : Li2R (-y⁻¹) < -0.6463979883 := by linarith
    have hLi2 : -0.6463979961 < Li2R (-y⁻¹) := by linarith
    -- assemble
    have hp1 := Real.pi_gt_d20
    have hp2 := Real.pi_lt_d20
    have hpi : 0 < Real.pi := Real.pi_pos
    have hnum : 3 * Real.log y ^ 2 / 2 + n77_ll_Li2neg y + Real.pi ^ 2 / 12 =
        Real.log y ^ 2 - Real.pi ^ 2 / 12 - Li2R (-y⁻¹) := by
      rw [n77_ll_Li2neg]; ring
    have hpp1 : (3.14159265358979323846 : ℝ) ^ 2 < Real.pi ^ 2 := by gcongr
    have hpp2 : Real.pi ^ 2 < (3.14159265358979323847 : ℝ) ^ 2 := by gcongr
    have hll1 : (0.2811995742 : ℝ) ^ 2 < Real.log y ^ 2 := by gcongr
    have hll2 : Real.log y ^ 2 < (0.2811995744 : ℝ) ^ 2 := by gcongr
    rw [hnum]
    constructor
    · rw [lt_div_iff₀ (by positivity)]; nlinarith
    · rw [div_lt_iff₀ (by positivity)]; nlinarith
  · set H : ℝ := 3 - y / (1 + y) with hH
    have hH' : H = (3 + 2 * y) / (1 + y) := by rw [hH]; field_simp; ring
    have hH0 : 0 < H := by rw [hH']; positivity
    have hw : 0 < 1 - 1 / (2 * y) := by
      rw [sub_pos, div_lt_one (by positivity)]; linarith
    set e : ℝ := Real.exp (-Real.log y / 2) with he
    have he2 : e ^ 2 = y⁻¹ := by
      rw [he, ← Real.exp_nat_mul, show ((2 : ℕ) : ℝ) * (-Real.log y / 2) = -Real.log y by
        push_cast; ring, Real.exp_neg, Real.exp_log hy0]
    refine ⟨2 * e * √2 / (√(1 + y) * √H * (1 - 1 / (2 * y))), ?_⟩
    have hr0 : 0 < 2 * e * √2 / (√(1 + y) * √H * (1 - 1 / (2 * y))) := by positivity
    have hr2 : (2 * e * √2 / (√(1 + y) * √H * (1 - 1 / (2 * y)))) ^ 2 =
        32 * y / ((3 + 2 * y) * (2 * y - 1) ^ 2) := by
      rw [div_pow, mul_pow, mul_pow, mul_pow, mul_pow, he2, Real.sq_sqrt (by norm_num),
        Real.sq_sqrt (by linarith), Real.sq_sqrt hH0.le, hH']
      field_simp
      ring
    have hd1 : (3 + 2 * y) * (2 * y - 1) ^ 2 ≤
        (3 + 2 * 1.3247179573) * (2 * 1.3247179573 - 1) ^ 2 :=
      mul_le_mul (by linarith) (pow_le_pow_left₀ (by linarith) (by linarith) 2) (by positivity)
        (by norm_num)
    have hd2 : (3 + 2 * 1.3247179572) * (2 * 1.3247179572 - 1) ^ 2 ≤
        (3 + 2 * y) * (2 * y - 1) ^ 2 :=
      mul_le_mul (by linarith) (pow_le_pow_left₀ (by norm_num) (by linarith) 2) (by positivity)
        (by positivity)
    have hden : 0 < (3 + 2 * y) * (2 * y - 1) ^ 2 := by
      have : 0 < 2 * y - 1 := by linarith
      positivity
    have key : ∀ v lo hi : ℝ, 0 < v → 0 < lo → 0 < hi → lo ^ 2 < v ^ 2 → v ^ 2 < hi ^ 2 →
        lo < v ∧ v < hi := fun v lo hi hv hlo hhi h1 h2 ↦
      ⟨(pow_lt_pow_iff_left₀ hlo.le hv.le two_ne_zero).1 h1,
        (pow_lt_pow_iff_left₀ hv.le hhi.le two_ne_zero).1 h2⟩
    obtain ⟨k1, k2⟩ := key _ 1.66065 1.66075 hr0 (by norm_num) (by norm_num)
      (by rw [hr2, lt_div_iff₀ hden]; norm_num at hd1 ⊢; nlinarith)
      (by rw [hr2, div_lt_iff₀ hden]; norm_num at hd2 ⊢; nlinarith)
    refine ⟨k1, k2, ?_⟩
    rw [n77_ll_sqrt_I_mul hH0, show -(Real.log y : ℂ) / 2 = ((-Real.log y / 2 : ℝ) : ℂ) by
      push_cast; ring, ← ofReal_exp, ← he, Complex.exp_neg]
    have h1 : cexp (Real.pi / 4 * I) ≠ 0 := Complex.exp_ne_zero _
    have h2 : ((√(1 + y) : ℝ) : ℂ) ≠ 0 := by
      have := Real.sqrt_pos.2 (by linarith : (0 : ℝ) < 1 + y); exact_mod_cast this.ne'
    have h3 : ((√H : ℝ) : ℂ) ≠ 0 := by
      have := Real.sqrt_pos.2 hH0; exact_mod_cast this.ne'
    have h4 : (1 : ℂ) - 1 / (2 * y) ≠ 0 := by
      have : ((1 - 1 / (2 * y) : ℝ) : ℂ) ≠ 0 := by exact_mod_cast hw.ne'
      push_cast at this; exact this
    push_cast
    field_simp

/-- **v188 Observation M77**, the exact and the numerical statements about the four terms that are
not fits: (a) the saddle `x₁ = x₂ = −1/φ` (saddle equations, eigenvalues of `H`, exponent `71πi/60`,
`G(−1/φ) = 2iφ³/√((φ² + 1)(φ² + 3))`); (b) the saddle `x₁ = x₂ = φ` (the same, exponent `−iπ/60`,
`G(φ) = −2i/(φ³√((1 + s)(3 + s)))`); the values `G(−1/φ) = 1.879163i`, `G(φ) = −0.2183905i`; the
identity `2πi·G(φ) = 4C/φ⁴` (`n75_M77_G`); (d) the real root `y = 1.3247179572` of `y³ = y + 1`,
its saddle equation, `θ = −0.0154373(66…69)` and `D = 1.6607·e^{−iπ/4}`.

Scope: d3711, class `(3, −1, 3; +, +)`, `d = e = −1`; the formulas of `λ`, `H`, `G` are those of
v184 (Lemma P178, Observation M63, §3 for the edge term) evaluated at these points; `Li₂(−x)`
for `x > 1` by the inversion formula, `√(iμ)` principal, `x^{−1/2} = e^{−ℓ/2}`. Not formalised:
the expansion of `T₃` itself (a fit over `90 ≤ N ≤ 230` with an `O(1)` remainder), the fitted
coefficients, the constant `2G_σ` of the saddles of volume `0` (c), and the interpretation.
[formalises: v188 Observation M77 (the golden and Weeks saddles, their constants and G at φ)] -/
theorem n77_ll_obsM77 :
    (n77_ll_la.im = -Real.pi ∧
        3 * n77_ll_la + (-1) * n77_ll_la - Complex.log (1 + cexp n77_ll_la) =
          2 * Real.pi * I * (-1) ∧
        (3 - (-φ⁻¹) / (1 + (-φ⁻¹)) - 1 = φ ^ 2 + 1 ∧ 3 - (-φ⁻¹) / (1 + (-φ⁻¹)) + 1 = φ ^ 2 + 3) ∧
        I / (2 * Real.pi) * (3 * n77_ll_la ^ 2 / 2 + (-1) * n77_ll_la * n77_ll_la +
          3 * n77_ll_la ^ 2 / 2 + Li2R φ⁻¹ + Li2R φ⁻¹ + Real.pi ^ 2 / 6 -
          2 * Real.pi * I * ((-1) * n77_ll_la + (-1) * n77_ll_la)) = 71 * Real.pi * I / 60 ∧
        n77_ll_Gf (-φ⁻¹) (φ ^ 2 + 1) (φ ^ 2 + 3) n77_ll_la =
          2 * I * (φ : ℂ) ^ 3 / (√((φ ^ 2 + 1) * (φ ^ 2 + 3)) : ℝ)) ∧
    (3 * (Real.log φ : ℂ) + (-1) * (Real.log φ : ℂ) - Complex.log (1 + cexp (Real.log φ : ℂ)) =
          2 * Real.pi * I * 0 ∧
        (3 - φ / (1 + φ) - 1 = 1 + n75_s ∧ 3 - φ / (1 + φ) + 1 = 3 + n75_s) ∧
        n77_ll_Li2neg φ = -Real.pi ^ 2 / 10 - Real.log φ ^ 2 ∧
        I / (2 * Real.pi) * (3 * (Real.log φ : ℂ) ^ 2 / 2 + (-1) * Real.log φ * Real.log φ +
          3 * (Real.log φ : ℂ) ^ 2 / 2 + n77_ll_Li2neg φ + n77_ll_Li2neg φ + Real.pi ^ 2 / 6 -
          2 * Real.pi * I * (0 * Real.log φ + 0 * Real.log φ)) = -(Real.pi * I / 60) ∧
        n77_ll_Gf φ (1 + n75_s) (3 + n75_s) (Real.log φ) =
          -2 * I / ((φ : ℂ) ^ 3 * (√((1 + n75_s) * (3 + n75_s)) : ℝ))) ∧
    (1.879162 < 2 * φ ^ 3 / √((φ ^ 2 + 1) * (φ ^ 2 + 3)) ∧
          2 * φ ^ 3 / √((φ ^ 2 + 1) * (φ ^ 2 + 3)) < 1.879164 ∧
        0.2183905 < 2 / (φ ^ 3 * √((1 + n75_s) * (3 + n75_s))) ∧
          2 / (φ ^ 3 * √((1 + n75_s) * (3 + n75_s))) < 0.2183906) ∧
    (2 * Real.pi * Complex.I * (-2 * Complex.I /
        (φ ^ 3 * √((1 + n75_s) * (3 + n75_s)) : ℝ)) =
      4 * (n75_C : ℂ) / (φ : ℂ) ^ 4) ∧
    ∀ y : ℝ, y ^ 3 = y + 1 →
    ((1.3247179572 < y ∧ y < 1.3247179573) ∧
        3 * Real.log y - Real.log (1 + y) = 0 ∧
        (-0.015437369 <
          (3 * Real.log y ^ 2 / 2 + n77_ll_Li2neg y + Real.pi ^ 2 / 12) / (2 * Real.pi) ∧
          (3 * Real.log y ^ 2 / 2 + n77_ll_Li2neg y + Real.pi ^ 2 / 12) / (2 * Real.pi) <
            -0.015437366) ∧
        ∃ r : ℝ, 1.66065 < r ∧ r < 1.66075 ∧
          2 * cexp (-(Real.log y : ℂ) / 2) * √2 / ((√(1 + y) : ℝ) *
            (I * (3 - y / (1 + y) : ℝ)) ^ (1 / 2 : ℂ) * (1 - 1 / (2 * y))) =
            r * cexp (-(Real.pi / 4 * I))) :=
  ⟨n77_ll_m77_a, n77_ll_m77_b, n77_ll_m77_G_values, n75_M77_G, n77_ll_m77_d⟩

end MockTheta.N77
