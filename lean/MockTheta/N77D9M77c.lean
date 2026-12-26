module

public import MockTheta.N77LM77
public import MockTheta.N53L6
import Mathlib.Tactic

/-!
# v188 Observation M77 (c): the two saddles of volume 0 of d3711

For d3711 (class `(a, b, c; s₁, s₂) = (3, −1, 3; +, +)`, `d = e = −1`) the saddles of volume 0
are explicit. Let `s` be the real root of `s³ + s² + 2s + 1` (`s = −0.5698402910`) and
`x₁ = s/2 + i(1 + 3s²/4)^{1/2}`, `x₂ = x̄₁`:

* `x₁ + x₂ = s`, `x₁x₂ = s² + 1 = p`, and `p` is the plastic number (`p³ = p + 1`), so
  `|x₁|² = |1 + x₁| = p`; `x₁`, `x₂` are roots of `x⁶ + x⁵ + 2x⁴ + 2x³ + 2x² + 2x + 1` and solve
  `x₁³ = x₂(1 + x₁)`, `x₂³ = x₁(1 + x₂)`;
* with `ℓ₁ = Log x₁ − 2πi`, `ℓ₂ = Log x₂` (`−2π < Im ℓ₁ < −π < Im ℓ₂ < 0`, so `ρ = (1, 0)`):
  `3ℓ₁ − ℓ₂ − Log(1 + x₁) = 2πi·(−2)`, `−ℓ₁ + 3ℓ₂ − Log(1 + x₂) = 0` (`m = −2`, `n = 0`);
* `Re λ_σ = 0` exactly (the volume is `0`), by `Li₂(z̄) = conj Li₂(z)`;
* `H` has the positive eigenvalues `A, B = Re h ∓ (1 − (Im h)²)^{1/2}`, `h = 3 − x₁/(1 + x₁)`,
  `det H = 3 + (5 + 2s)/p² = 5.1997655…`, and `G_σ = 2i/(6s² − 2s + 9)^{1/2} = 0.5752451685…i`;
* the series of Observation M63 of v184 at `η = e(N/2)`: `Ω_σ(−1) = 2` for both saddles (odd `N`),
  `Ω♭_σ(1) = 0` (even `N`, the factor `(q; q²)_{t₁+1}` vanishes at `q = 1`); so the term of the
  two saddles is `4G_σNe^{λ_σN}` at odd `N` and `0` at even `N`.
-/

@[expose] public section

open Complex ComplexConjugate Finset
open scoped Real

noncomputable section

namespace MockTheta.N77

open MockTheta.V189 MockTheta.N53

/-! ### The saddle points -/

/-- The cubic `s³ + s² + 2s + 1`. -/
def n77_d9_cub (s : ℝ) : ℝ := s ^ 3 + s ^ 2 + 2 * s + 1

/-- `Im x₁ = (1 + 3s²/4)^{1/2}`. -/
def n77_d9_r (s : ℝ) : ℝ := √(1 + 3 * s ^ 2 / 4)

/-- `x₁ = s/2 + i(1 + 3s²/4)^{1/2}`. -/
def n77_d9_x (s : ℝ) : ℂ := ⟨s / 2, n77_d9_r s⟩

lemma n77_d9_r_sq (s : ℝ) : n77_d9_r s ^ 2 = 1 + 3 * s ^ 2 / 4 :=
  Real.sq_sqrt (by positivity)

lemma n77_d9_r_pos (s : ℝ) : 0 < n77_d9_r s := Real.sqrt_pos.2 (by positivity)

/-- The real root: `−0.569840290998054 < s < −0.569840290998053`. -/
lemma n77_d9_s_bounds {s : ℝ} (hs : n77_d9_cub s = 0) :
    -0.569840290998054 < s ∧ s < -0.569840290998053 := by
  unfold n77_d9_cub at hs
  constructor
  · by_contra h
    push_neg at h
    nlinarith [sq_nonneg (s + 0.569840290998054), sq_nonneg s]
  · by_contra h
    push_neg at h
    nlinarith [sq_nonneg (s + 0.569840290998053), sq_nonneg s]

/-- The cubic has a real root. -/
lemma n77_d9_cub_exists : ∃ s : ℝ, n77_d9_cub s = 0 := by
  have hc : Continuous n77_d9_cub := by unfold n77_d9_cub; fun_prop
  have h := intermediate_value_Icc (show (-1 : ℝ) ≤ 0 by norm_num) hc.continuousOn
  have h0 : (0 : ℝ) ∈ Set.Icc (n77_d9_cub (-1)) (n77_d9_cub 0) := by
    unfold n77_d9_cub; norm_num
  obtain ⟨s, -, hs⟩ := h h0
  exact ⟨s, hs⟩

/-- The real root is unique. -/
lemma n77_d9_cub_unique {s t : ℝ} (hs : n77_d9_cub s = 0) (ht : n77_d9_cub t = 0) : s = t := by
  unfold n77_d9_cub at hs ht
  have : (s - t) * (s ^ 2 + s * t + t ^ 2 + s + t + 2) = 0 := by linear_combination hs - ht
  rcases mul_eq_zero.1 this with h | h
  · linarith
  · nlinarith [sq_nonneg (s + t + 1), sq_nonneg (s - t), sq_nonneg (s + 1), sq_nonneg (t + 1)]

section Saddle

variable {s : ℝ} (hs : n77_d9_cub s = 0)
include hs

lemma n77_d9_quad : n77_d9_x s ^ 2 - s * n77_d9_x s + (s ^ 2 + 1) = 0 := by
  have h := n77_d9_r_sq s
  apply Complex.ext <;> simp [n77_d9_x, sq] <;> nlinarith [h]

lemma n77_d9_quad_conj :
    conj (n77_d9_x s) ^ 2 - s * conj (n77_d9_x s) + (s ^ 2 + 1) = 0 := by
  have := congrArg conj (n77_d9_quad hs)
  simpa using this

lemma n77_d9_sum : n77_d9_x s + conj (n77_d9_x s) = s := by
  apply Complex.ext <;> simp [n77_d9_x]

lemma n77_d9_hs : (s : ℂ) ^ 3 + s ^ 2 + 2 * s + 1 = 0 := by
  have : ((n77_d9_cub s : ℝ) : ℂ) = 0 := by rw [hs]; simp
  unfold n77_d9_cub at this; push_cast at this; exact this

/-- `x₁` and `x₂` are roots of the sextic. -/
lemma n77_d9_sextic (x : ℂ) (hq : x ^ 2 - s * x + (s ^ 2 + 1) = 0) :
    x ^ 6 + x ^ 5 + 2 * x ^ 4 + 2 * x ^ 3 + 2 * x ^ 2 + 2 * x + 1 = 0 := by
  have h3 := n77_d9_hs hs
  linear_combination (-(s : ℂ) ^ 4 - s ^ 3 * x - s ^ 3 - s ^ 2 + s * x ^ 3 + s * x ^ 2 + x ^ 4 +
    x ^ 3 + x ^ 2 + x + 1) * hq + ((1 - s) * x + s ^ 3) * h3

/-- The saddle equations `x₁³ = x₂(1 + x₁)`, `x₂³ = x₁(1 + x₂)`. -/
lemma n77_d9_saddle (x y : ℂ) (hq : x ^ 2 - s * x + (s ^ 2 + 1) = 0) (hxy : x + y = s) :
    x ^ 3 = y * (1 + x) := by
  have h3 := n77_d9_hs hs
  have hy : y = s - x := by linear_combination hxy
  rw [hy]
  linear_combination (s + x + 1) * hq - h3

end Saddle

/-! ### Arguments and logarithms -/

section Logs

variable {s : ℝ} (hs : n77_d9_cub s = 0)
include hs

lemma n77_d9_s_neg : s < 0 := (n77_d9_s_bounds hs).2.trans (by norm_num)

lemma n77_d9_s_gt : -1 < s := (by norm_num : (-1 : ℝ) < -0.569840290998054).trans
  (n77_d9_s_bounds hs).1

lemma n77_d9_arg_x : π / 2 < arg (n77_d9_x s) ∧ arg (n77_d9_x s) < π := by
  have hre : (n77_d9_x s).re < 0 := by simp [n77_d9_x]; linarith [n77_d9_s_neg hs]
  have him : 0 < (n77_d9_x s).im := by simp [n77_d9_x, n77_d9_r_pos]
  have h1 : ¬ |arg (n77_d9_x s)| ≤ π / 2 := fun h ↦ by
    have := abs_arg_le_pi_div_two_iff.1 h; linarith
  have h2 : 0 ≤ arg (n77_d9_x s) := arg_nonneg_iff.2 him.le
  rw [abs_of_nonneg h2] at h1
  exact ⟨lt_of_not_ge h1, arg_lt_pi_iff.2 (Or.inr him.ne')⟩

lemma n77_d9_arg_1x : 0 < arg (1 + n77_d9_x s) ∧ arg (1 + n77_d9_x s) < π / 2 := by
  have hre : 0 < (1 + n77_d9_x s).re := by simp [n77_d9_x]; linarith [n77_d9_s_gt hs]
  have him : 0 < (1 + n77_d9_x s).im := by simp [n77_d9_x, n77_d9_r_pos]
  have h0 : 0 ≤ arg (1 + n77_d9_x s) := arg_nonneg_iff.2 him.le
  have h1 : arg (1 + n77_d9_x s) ≠ 0 := fun h ↦ by
    have := (arg_eq_zero_iff.1 h).2; linarith
  have h2 := abs_arg_le_pi_div_two_iff.2 hre.le
  rw [abs_of_nonneg h0] at h2
  have h3 : arg (1 + n77_d9_x s) ≠ π / 2 := fun h ↦ by
    have := (arg_eq_pi_div_two_iff.1 h).1; linarith
  exact ⟨lt_of_le_of_ne h0 (Ne.symm h1), lt_of_le_of_ne h2 h3⟩

lemma n77_d9_arg_ne_pi : arg (n77_d9_x s) ≠ π := (n77_d9_arg_x hs).2.ne

lemma n77_d9_arg1_ne_pi : arg (1 + n77_d9_x s) ≠ π := by
  have := (n77_d9_arg_1x hs).2; linarith [Real.pi_pos]

/-- `3 Log x₁ = Log x₂ + Log(1 + x₁) + 2πi`. -/
lemma n77_d9_log_rel :
    3 * Complex.log (n77_d9_x s) =
      Complex.log (conj (n77_d9_x s)) + Complex.log (1 + n77_d9_x s) + 2 * π * I := by
  set x := n77_d9_x s with hx
  have hx0 : x ≠ 0 := fun h ↦ by
    have := congrArg Complex.im h; simp [hx, n77_d9_x] at this
    exact (n77_d9_r_pos s).ne' this
  have hcx0 : conj x ≠ 0 := by simpa using hx0
  have h1x0 : 1 + x ≠ 0 := fun h ↦ by
    have := congrArg Complex.im h; simp [hx, n77_d9_x] at this
    exact (n77_d9_r_pos s).ne' this
  have hsad := n77_d9_saddle hs x (conj x) (n77_d9_quad hs) (n77_d9_sum hs)
  have he : cexp (3 * Complex.log x) = cexp (Complex.log (conj x) + Complex.log (1 + x)) := by
    rw [Complex.exp_add, Complex.exp_log hcx0, Complex.exp_log h1x0, ← hsad,
      show (3 : ℂ) * Complex.log x = ((3 : ℕ) : ℂ) * Complex.log x by norm_num,
      Complex.exp_nat_mul, Complex.exp_log hx0]
  obtain ⟨n, hn⟩ := Complex.exp_eq_exp_iff_exists_int.1 he
  have him := congrArg Complex.im hn
  simp only [Complex.mul_im, Complex.add_im, log_im, arg_conj] at him
  rw [hx, if_neg (n77_d9_arg_ne_pi hs)] at him
  norm_num at him
  have ha := n77_d9_arg_x hs
  have hb := n77_d9_arg_1x hs
  have hp := Real.pi_pos
  have hn1 : n = 1 := by
    have h1 : (0 : ℝ) < n := by
      by_contra h; push Not at h; nlinarith
    have h2 : (n : ℝ) < 2 := by
      by_contra h; push Not at h; nlinarith
    have h1' : 0 < n := by exact_mod_cast h1
    have h2' : n < 2 := by exact_mod_cast h2
    omega
  rw [hn, hn1]; push_cast; ring

/-- The saddle equations with the logarithms: `ℓ₁ = Log x₁ − 2πi`, `ℓ₂ = Log x₂`. -/
lemma n77_d9_log_eqs :
    3 * (Complex.log (n77_d9_x s) - 2 * π * I) + (-1) * Complex.log (conj (n77_d9_x s)) -
        Complex.log (1 + n77_d9_x s) = 2 * π * I * (-2) ∧
    (-1) * (Complex.log (n77_d9_x s) - 2 * π * I) + 3 * Complex.log (conj (n77_d9_x s)) -
        Complex.log (1 + conj (n77_d9_x s)) = 2 * π * I * 0 := by
  have h := n77_d9_log_rel hs
  refine ⟨by linear_combination h, ?_⟩
  have hc := congrArg conj h
  simp only [map_add, map_mul, map_ofNat, conj_ofReal, conj_I] at hc
  rw [← Complex.log_conj _ (n77_d9_arg_ne_pi hs), ← Complex.log_conj _ (n77_d9_arg1_ne_pi hs)]
    at hc
  have hcc : conj (Complex.log (conj (n77_d9_x s))) = Complex.log (n77_d9_x s) := by
    rw [Complex.log_conj _ (n77_d9_arg_ne_pi hs), Complex.conj_conj]
  rw [hcc, map_add, map_one] at hc
  linear_combination hc

lemma n77_d9_im_logs :
    -(2 * π) < (Complex.log (n77_d9_x s) - 2 * π * I).im ∧
      (Complex.log (n77_d9_x s) - 2 * π * I).im < -π ∧
    -π < (Complex.log (conj (n77_d9_x s))).im ∧ (Complex.log (conj (n77_d9_x s))).im < 0 := by
  have ha := n77_d9_arg_x hs
  have hp := Real.pi_pos
  simp only [Complex.sub_im, log_im, Complex.mul_im, arg_conj, if_neg (n77_d9_arg_ne_pi hs)]
  norm_num
  refine ⟨by linarith, by linarith, by linarith, by linarith⟩

end Logs

/-! ### The exponent -/

/-- The exponent `λ` of Observation M63 of v184 for `(a, b, c) = (3, −1, 3)`:
`(i/2π)(3ℓ₁²/2 − ℓ₁ℓ₂ + 3ℓ₂²/2 + Li₂(−x₁) + Li₂(−x₂) + π²/6 − 2πi(mℓ₁ + nℓ₂))`. -/
def n77_d9_lam (x₁ x₂ ℓ₁ ℓ₂ m n : ℂ) : ℂ :=
  I / (2 * π) * (3 * ℓ₁ ^ 2 / 2 + (-1) * ℓ₁ * ℓ₂ + 3 * ℓ₂ ^ 2 / 2 + Li2c (-x₁) + Li2c (-x₂) +
    π ^ 2 / 6 - 2 * π * I * (m * ℓ₁ + n * ℓ₂))

/-- The exchange of the two variables. -/
lemma n77_d9_lam_swap (x₁ x₂ ℓ₁ ℓ₂ m n : ℂ) :
    n77_d9_lam x₂ x₁ ℓ₂ ℓ₁ n m = n77_d9_lam x₁ x₂ ℓ₁ ℓ₂ m n := by
  unfold n77_d9_lam; ring

/-- `Re λ_σ = 0`: the saddles have volume `0`. -/
lemma n77_d9_lam_re {s : ℝ} (hs : n77_d9_cub s = 0) :
    (n77_d9_lam (n77_d9_x s) (conj (n77_d9_x s)) (Complex.log (n77_d9_x s) - 2 * π * I)
      (Complex.log (conj (n77_d9_x s))) (-2) 0).re = 0 := by
  set x := n77_d9_x s with hx
  have him : (-x).im ≠ 0 := by simp [hx, n77_d9_x, (n77_d9_r_pos s).ne']
  have hli : Li2c (-conj x) = conj (Li2c (-x)) := by
    rw [← n53_l_Li2c_conj him, map_neg]
  unfold n77_d9_lam
  rw [Complex.log_conj _ (n77_d9_arg_ne_pi hs), hli]
  set L := Complex.log x
  set D := Li2c (-x)
  have hL : L = ⟨L.re, L.im⟩ := rfl
  have hD : D = ⟨D.re, D.im⟩ := rfl
  rw [hL, hD]
  simp [Complex.mul_re, Complex.mul_im, Complex.div_re, Complex.div_im, sq, Complex.conj_re,
    Complex.conj_im]
  ring

/-! ### The matrix `H` and the constant `G` -/

/-- `|1 + x₁|² = 2 + s + s²`. -/
def n77_d9_D (s : ℝ) : ℝ := 2 + s + s ^ 2

/-- `Re h`, `h = 3 − x₁/(1 + x₁)`. -/
def n77_d9_hr (s : ℝ) : ℝ := 2 + (1 + s / 2) / n77_d9_D s

/-- `Im h`. -/
def n77_d9_hi (s : ℝ) : ℝ := -n77_d9_r s / n77_d9_D s

/-- The smaller eigenvalue `A = Re h − (1 − (Im h)²)^{1/2}` of `H`. -/
def n77_d9_A (s : ℝ) : ℝ := n77_d9_hr s - √(1 - n77_d9_hi s ^ 2)

/-- The larger eigenvalue `B = Re h + (1 − (Im h)²)^{1/2}` of `H`. -/
def n77_d9_B (s : ℝ) : ℝ := n77_d9_hr s + √(1 - n77_d9_hi s ^ 2)

/-- The constant `G` of Observation M63 of v184 with `d = e = −1`:
`e^{−ℓ₁/2}e^{−ℓ₂/2}·2/(√(1 + x₁)·√(1 + x₂)·√μ₁·√μ₂)` (principal square roots). -/
def n77_d9_G (x₁ x₂ ℓ₁ ℓ₂ μ₁ μ₂ : ℂ) : ℂ :=
  cexp (-ℓ₁ / 2) * cexp (-ℓ₂ / 2) * 2 /
    ((1 + x₁) ^ (1 / 2 : ℂ) * (1 + x₂) ^ (1 / 2 : ℂ) * μ₁ ^ (1 / 2 : ℂ) * μ₂ ^ (1 / 2 : ℂ))

lemma n77_d9_G_swap (x₁ x₂ ℓ₁ ℓ₂ μ₁ μ₂ : ℂ) :
    n77_d9_G x₂ x₁ ℓ₂ ℓ₁ μ₁ μ₂ = n77_d9_G x₁ x₂ ℓ₁ ℓ₂ μ₁ μ₂ := by
  unfold n77_d9_G; ring

section Matrix

variable {s : ℝ} (hs : n77_d9_cub s = 0)
include hs

lemma n77_d9_D_pos : 0 < n77_d9_D s := by
  unfold n77_d9_D; nlinarith [sq_nonneg (s + 1 / 2)]

lemma n77_d9_h_eq :
    3 - n77_d9_x s / (1 + n77_d9_x s) = (⟨n77_d9_hr s, n77_d9_hi s⟩ : ℂ) := by
  have hD := n77_d9_D_pos hs
  have hr2 := n77_d9_r_sq s
  have hw : (1 + n77_d9_x s) * ⟨(1 + s / 2) / n77_d9_D s, -n77_d9_r s / n77_d9_D s⟩ = 1 := by
    apply Complex.ext <;> simp [n77_d9_x] <;> field_simp <;> unfold n77_d9_D <;>
      nlinarith [hr2]
  have h1 : (1 + n77_d9_x s) ≠ 0 := left_ne_zero_of_mul_eq_one hw
  have hinv : (1 + n77_d9_x s)⁻¹ = ⟨(1 + s / 2) / n77_d9_D s, -n77_d9_r s / n77_d9_D s⟩ :=
    inv_eq_of_mul_eq_one_right hw
  have e : 3 - n77_d9_x s / (1 + n77_d9_x s) = 2 + (1 + n77_d9_x s)⁻¹ := by
    field_simp; ring
  rw [e, hinv]
  apply Complex.ext <;> simp [n77_d9_hr, n77_d9_hi]

lemma n77_d9_h_conj :
    3 - conj (n77_d9_x s) / (1 + conj (n77_d9_x s)) = (⟨n77_d9_hr s, -n77_d9_hi s⟩ : ℂ) := by
  have := congrArg conj (n77_d9_h_eq hs)
  simp only [map_sub, map_div₀, map_add, map_one, map_ofNat] at this
  rw [this]; apply Complex.ext <;> simp

lemma n77_d9_hi_sq : n77_d9_hi s ^ 2 < 1 := by
  have hD := n77_d9_D_pos hs
  have hr2 := n77_d9_r_sq s
  have hb := n77_d9_s_bounds hs
  unfold n77_d9_hi
  rw [div_pow, neg_sq, div_lt_one (by positivity), hr2]
  unfold n77_d9_D
  nlinarith [sq_nonneg s, sq_nonneg (s + 1)]

lemma n77_d9_sq1 : √(1 - n77_d9_hi s ^ 2) ^ 2 = 1 - n77_d9_hi s ^ 2 :=
  Real.sq_sqrt (by linarith [n77_d9_hi_sq hs])

lemma n77_d9_A_pos : 0 < n77_d9_A s := by
  have hD := n77_d9_D_pos hs
  have hb := n77_d9_s_gt hs
  have h1 : √(1 - n77_d9_hi s ^ 2) ≤ 1 := by
    rw [Real.sqrt_le_one]; nlinarith [sq_nonneg (n77_d9_hi s)]
  have h2 : 2 < n77_d9_hr s := by
    unfold n77_d9_hr
    have : 0 < (1 + s / 2) / n77_d9_D s := div_pos (by linarith) hD
    linarith
  unfold n77_d9_A; linarith

lemma n77_d9_B_pos : 0 < n77_d9_B s := by
  have := n77_d9_A_pos hs
  unfold n77_d9_A at this; unfold n77_d9_B
  linarith [Real.sqrt_nonneg (1 - n77_d9_hi s ^ 2)]

/-- `A`, `B` are the eigenvalues of `H`: `det(H − μ) = (A − μ)(B − μ)`. -/
lemma n77_d9_charpoly (μ : ℂ) :
    (3 - n77_d9_x s / (1 + n77_d9_x s) - μ) *
        (3 - conj (n77_d9_x s) / (1 + conj (n77_d9_x s)) - μ) - (-1) * (-1) =
      ((n77_d9_A s : ℂ) - μ) * ((n77_d9_B s : ℂ) - μ) := by
  rw [n77_d9_h_eq hs, n77_d9_h_conj hs]
  have hsq := n77_d9_sq1 hs
  have hc : (⟨n77_d9_hr s, n77_d9_hi s⟩ : ℂ) = n77_d9_hr s + n77_d9_hi s * I := by
    apply Complex.ext <;> simp
  have hc2 : (⟨n77_d9_hr s, -n77_d9_hi s⟩ : ℂ) = n77_d9_hr s - n77_d9_hi s * I := by
    apply Complex.ext <;> simp
  rw [hc, hc2]
  unfold n77_d9_A n77_d9_B
  push_cast
  have hsqc : ((√(1 - n77_d9_hi s ^ 2) : ℝ) : ℂ) ^ 2 = 1 - (n77_d9_hi s : ℂ) ^ 2 := by
    exact_mod_cast hsq
  linear_combination hsqc - (n77_d9_hi s : ℂ) ^ 2 * I_sq

/-- `det H = AB = 3 + (5 + 2s)/(2 + s + s²)`. -/
lemma n77_d9_det : n77_d9_A s * n77_d9_B s = 3 + (5 + 2 * s) / n77_d9_D s := by
  have hD := n77_d9_D_pos hs
  have hsq := n77_d9_sq1 hs
  have hr2 := n77_d9_r_sq s
  have e : n77_d9_A s * n77_d9_B s = n77_d9_hr s ^ 2 + n77_d9_hi s ^ 2 - 1 := by
    unfold n77_d9_A n77_d9_B; linear_combination -hsq
  rw [e]
  unfold n77_d9_hr n77_d9_hi
  field_simp
  unfold n77_d9_D
  linear_combination 4 * hr2

/-- `5.199765 < det H < 5.199766`. -/
lemma n77_d9_det_bounds :
    5.199765 < n77_d9_A s * n77_d9_B s ∧ n77_d9_A s * n77_d9_B s < 5.199766 := by
  have hD := n77_d9_D_pos hs
  have hb := n77_d9_s_bounds hs
  rw [n77_d9_det hs]
  constructor
  · rw [← sub_lt_iff_lt_add', lt_div_iff₀ hD]; unfold n77_d9_D; nlinarith
  · rw [← lt_sub_iff_add_lt', div_lt_iff₀ hD]; unfold n77_d9_D; nlinarith

/-- `p·D·det H = 6s² − 2s + 9` (with `p = s² + 1`, by the cubic). -/
lemma n77_d9_pDdet :
    (s ^ 2 + 1) * n77_d9_D s * (n77_d9_A s * n77_d9_B s) = 6 * s ^ 2 - 2 * s + 9 := by
  have hD := n77_d9_D_pos hs
  rw [n77_d9_det hs]
  field_simp
  unfold n77_d9_D
  unfold n77_d9_cub at hs
  linear_combination (3 * s + 2) * hs

lemma n77_d9_norm_x : ‖n77_d9_x s‖ = √(s ^ 2 + 1) := by
  rw [← Real.sqrt_sq (norm_nonneg _), ← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
  congr 1
  simp only [n77_d9_x]
  nlinarith [n77_d9_r_sq s]

lemma n77_d9_norm_1x : ‖1 + n77_d9_x s‖ = √(n77_d9_D s) := by
  rw [← Real.sqrt_sq (norm_nonneg _), ← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
  congr 1
  simp only [n77_d9_x, Complex.add_re, Complex.add_im, Complex.one_re, Complex.one_im]
  unfold n77_d9_D
  nlinarith [n77_d9_r_sq s]

/-- `√(1 + x₁)·√(1 + x₂) = |1 + x₁|`. -/
lemma n77_d9_sqrt_pair :
    (1 + n77_d9_x s) ^ (1 / 2 : ℂ) * (1 + conj (n77_d9_x s)) ^ (1 / 2 : ℂ) =
      ((√(n77_d9_D s) : ℝ) : ℂ) := by
  set w := 1 + n77_d9_x s with hw
  have hw0 : w ≠ 0 := fun h ↦ by
    have := congrArg Complex.im h; simp [hw, n77_d9_x] at this
    exact (n77_d9_r_pos s).ne' this
  have hcw : 1 + conj (n77_d9_x s) = conj w := by simp [hw]
  have harg : arg (conj w) ≠ π := by
    rw [arg_conj, if_neg (n77_d9_arg1_ne_pi hs)]
    have := (n77_d9_arg_1x hs).1
    linarith [Real.pi_pos]
  have hc := Complex.cpow_conj (conj w) (1 / 2) harg
  simp only [Complex.conj_conj, map_div₀, map_one, map_ofNat] at hc
  rw [hcw, hc, Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.norm_cpow_of_ne_zero hw0]
  norm_num
  rw [← Real.sqrt_eq_rpow, ← Complex.ofReal_pow, Real.sq_sqrt (norm_nonneg _), hw,
    n77_d9_norm_1x hs]

/-- `G_σ = 2i/(6s² − 2s + 9)^{1/2}`. -/
lemma n77_d9_G_eq :
    n77_d9_G (n77_d9_x s) (conj (n77_d9_x s)) (Complex.log (n77_d9_x s) - 2 * π * I)
        (Complex.log (conj (n77_d9_x s))) (I * n77_d9_A s) (I * n77_d9_B s) =
      2 * I / ((√(6 * s ^ 2 - 2 * s + 9) : ℝ) : ℂ) := by
  set x := n77_d9_x s with hx
  have hx0 : x ≠ 0 := fun h ↦ by
    have := congrArg Complex.im h; simp [hx, n77_d9_x] at this
    exact (n77_d9_r_pos s).ne' this
  have hA := n77_d9_A_pos hs
  have hB := n77_d9_B_pos hs
  have hD := n77_d9_D_pos hs
  -- the exponentials
  have hexp : cexp (-(Complex.log x - 2 * π * I) / 2) * cexp (-Complex.log (conj x) / 2) =
      -((√(s ^ 2 + 1))⁻¹ : ℝ) := by
    rw [← Complex.exp_add, Complex.log_conj _ (n77_d9_arg_ne_pi hs)]
    have e : -(Complex.log x - 2 * π * I) / 2 + -conj (Complex.log x) / 2 =
        ((-Real.log ‖x‖ : ℝ) : ℂ) + π * I := by
      apply Complex.ext <;> simp [log_re, log_im] <;> ring
    rw [e, Complex.exp_add, Complex.exp_pi_mul_I, ← ofReal_exp, Real.exp_neg,
      Real.exp_log (norm_pos_iff.2 hx0), hx, n77_d9_norm_x hs]
    push_cast; ring
  have hIA := n77_ll_sqrt_I_mul hA
  have hIB := n77_ll_sqrt_I_mul hB
  have hpi : cexp (Real.pi / 4 * I) * cexp (Real.pi / 4 * I) = I := by
    rw [← Complex.exp_add, show (Real.pi : ℂ) / 4 * I + Real.pi / 4 * I = (Real.pi / 2 : ℝ) * I
      by push_cast; ring, Complex.exp_mul_I, ← ofReal_cos, ← ofReal_sin, Real.cos_pi_div_two,
      Real.sin_pi_div_two]
    simp
  have hIAB : (I * (n77_d9_A s : ℂ)) ^ (1 / 2 : ℂ) * (I * (n77_d9_B s : ℂ)) ^ (1 / 2 : ℂ) =
      ((√(n77_d9_A s) : ℝ) : ℂ) * ((√(n77_d9_B s) : ℝ) : ℂ) * I := by
    rw [hIA, hIB]
    linear_combination ((√(n77_d9_A s) : ℝ) : ℂ) * ((√(n77_d9_B s) : ℝ) : ℂ) * hpi
  unfold n77_d9_G
  have hpair := n77_d9_sqrt_pair hs
  rw [← hx] at hpair
  rw [hexp, show (1 + x) ^ (1 / 2 : ℂ) * (1 + conj x) ^ (1 / 2 : ℂ) *
    (I * (n77_d9_A s : ℂ)) ^ (1 / 2 : ℂ) * (I * (n77_d9_B s : ℂ)) ^ (1 / 2 : ℂ) =
    ((1 + x) ^ (1 / 2 : ℂ) * (1 + conj x) ^ (1 / 2 : ℂ)) *
    ((I * (n77_d9_A s : ℂ)) ^ (1 / 2 : ℂ) * (I * (n77_d9_B s : ℂ)) ^ (1 / 2 : ℂ)) by ring,
    hpair, hIAB]
  have hQ : √(s ^ 2 + 1) * √(n77_d9_D s) * (√(n77_d9_A s) * √(n77_d9_B s)) =
      √(6 * s ^ 2 - 2 * s + 9) := by
    rw [← Real.sqrt_mul (by positivity), ← Real.sqrt_mul (by positivity),
      ← Real.sqrt_mul (by positivity), n77_d9_pDdet hs]
  have hQc : ((√(s ^ 2 + 1) : ℝ) : ℂ) * ((√(n77_d9_D s) : ℝ) : ℂ) *
      (((√(n77_d9_A s) : ℝ) : ℂ) * ((√(n77_d9_B s) : ℝ) : ℂ)) =
      ((√(6 * s ^ 2 - 2 * s + 9) : ℝ) : ℂ) := by exact_mod_cast hQ
  have h1 : ((√(s ^ 2 + 1) : ℝ) : ℂ) ≠ 0 := by
    have : 0 < √(s ^ 2 + 1) := Real.sqrt_pos.2 (by positivity); exact_mod_cast this.ne'
  have h2 : ((√(n77_d9_D s) : ℝ) : ℂ) ≠ 0 := by
    have : 0 < √(n77_d9_D s) := Real.sqrt_pos.2 hD; exact_mod_cast this.ne'
  have h3 : ((√(n77_d9_A s) : ℝ) : ℂ) ≠ 0 := by
    have : 0 < √(n77_d9_A s) := Real.sqrt_pos.2 hA; exact_mod_cast this.ne'
  have h4 : ((√(n77_d9_B s) : ℝ) : ℂ) ≠ 0 := by
    have : 0 < √(n77_d9_B s) := Real.sqrt_pos.2 hB; exact_mod_cast this.ne'
  rw [← hQc]
  push_cast
  field_simp
  ring_nf
  rw [I_sq]

/-- `0.57524516851 < Im G_σ < 0.57524516852` and `2.30098 < 4 Im G_σ < 2.30099`. -/
lemma n77_d9_G_bounds :
    0.57524516851 < 2 / √(6 * s ^ 2 - 2 * s + 9) ∧ 2 / √(6 * s ^ 2 - 2 * s + 9) < 0.57524516852 ∧
    2.30098 < 4 * (2 / √(6 * s ^ 2 - 2 * s + 9)) ∧
      4 * (2 / √(6 * s ^ 2 - 2 * s + 9)) < 2.30099 := by
  have hb := n77_d9_s_bounds hs
  have hQ0 : 0 < 6 * s ^ 2 - 2 * s + 9 := by nlinarith
  have hsq := Real.sq_sqrt hQ0.le
  have hpos := Real.sqrt_pos.2 hQ0
  set R := √(6 * s ^ 2 - 2 * s + 9)
  have k1 : 0.57524516851 * R < 2 := by nlinarith
  have k2 : 2 < 0.57524516852 * R := by nlinarith
  have k3 : 2.30098 * R < 8 := by nlinarith
  have k4 : 8 < 2.30099 * R := by nlinarith
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [lt_div_iff₀ hpos]; linarith
  · rw [div_lt_iff₀ hpos]; linarith
  · rw [← mul_div_assoc, lt_div_iff₀ hpos]; linarith
  · rw [← mul_div_assoc, div_lt_iff₀ hpos]; linarith

end Matrix

/-! ### The series `Ω_σ`, `Ω♭_σ` of Observation M63 of v184 -/

/-- `Ω_σ(q) = Σ_{t₁,t₂≥0} (−1)^{t₁+t₂}q^{3t₁² − 2t₁t₂ + 3t₂² − 2mt₁ − 2nt₂}/
((q; q²)_{t₁+ρ₁}(q; q²)_{t₂+ρ₂})` for `(a, b, c) = (3, −1, 3)`, `d = e = −1`. -/
def n77_d9_Om (ρ₁ ρ₂ : ℕ) (m n : ℤ) (q : ℂ) : ℂ :=
  ∑' t : ℕ × ℕ, (-1) ^ (t.1 + t.2) *
    q ^ (3 * (t.1 : ℤ) ^ 2 - 2 * t.1 * t.2 + 3 * (t.2 : ℤ) ^ 2 - 2 * m * t.1 - 2 * n * t.2) /
    (qPochhammer q (q ^ 2) (t.1 + ρ₁) * qPochhammer q (q ^ 2) (t.2 + ρ₂))

/-- `Ω♭_σ(q) = Σ_{t₁,t₂≥0} q^{2t₁² − 2t₁t₂ + 2t₂² − 2mt₁ − 2nt₂}(q; q²)_{t₁+ρ₁}(q; q²)_{t₂+ρ₂}`. -/
def n77_d9_Omb (ρ₁ ρ₂ : ℕ) (m n : ℤ) (q : ℂ) : ℂ :=
  ∑' t : ℕ × ℕ,
    q ^ (2 * (t.1 : ℤ) ^ 2 - 2 * t.1 * t.2 + 2 * (t.2 : ℤ) ^ 2 - 2 * m * t.1 - 2 * n * t.2) *
    qPochhammer q (q ^ 2) (t.1 + ρ₁) * qPochhammer q (q ^ 2) (t.2 + ρ₂)

lemma n77_d9_poch_neg_one (k : ℕ) : qPochhammer (-1 : ℂ) ((-1) ^ 2) k = 2 ^ k := by
  unfold qPochhammer
  simp only [neg_one_sq, one_pow, mul_one]
  norm_num

lemma n77_d9_sign (m n : ℤ) (a b : ℕ) :
    (-1 : ℂ) ^ (a + b) *
      (-1 : ℂ) ^ (3 * (a : ℤ) ^ 2 - 2 * a * b + 3 * (b : ℤ) ^ 2 - 2 * m * a - 2 * n * b) = 1 := by
  obtain ⟨u, hu⟩ := Int.even_mul_succ_self (a : ℤ)
  obtain ⟨v, hv⟩ := Int.even_mul_succ_self (b : ℤ)
  have he : Even ((3 * (a : ℤ) ^ 2 - 2 * a * b + 3 * (b : ℤ) ^ 2 - 2 * m * a - 2 * n * b) +
      ((a + b : ℕ) : ℤ)) :=
    ⟨u + v + (a ^ 2 + b ^ 2 - a * b - m * a - n * b), by push_cast; linear_combination hu + hv⟩
  rw [← zpow_natCast, ← zpow_add₀ (by norm_num), add_comm]
  exact he.neg_one_zpow

lemma n77_d9_geom (ρ : ℕ) : ∑' t : ℕ, ((1 : ℂ) / 2) ^ (t + ρ) = ((1 : ℂ) / 2) ^ ρ * 2 := by
  simp_rw [pow_add]
  rw [tsum_mul_right, tsum_geometric_of_norm_lt_one (by norm_num)]
  norm_num; ring

lemma n77_d9_geom_summable (ρ : ℕ) : Summable fun t : ℕ ↦ ‖((1 : ℂ) / 2) ^ (t + ρ)‖ := by
  simp_rw [norm_pow]
  simp_rw [pow_add]
  exact (summable_geometric_of_lt_one (by norm_num) (by norm_num)).mul_right _

/-- `Ω_σ(−1) = (1/2)^{ρ₁ + ρ₂}·4`: the value `2` for `ρ = (1, 0)` and `ρ = (0, 1)`. -/
lemma n77_d9_Om_neg_one (ρ₁ ρ₂ : ℕ) (m n : ℤ) :
    n77_d9_Om ρ₁ ρ₂ m n (-1) = ((1 : ℂ) / 2) ^ ρ₁ * 2 * (((1 : ℂ) / 2) ^ ρ₂ * 2) := by
  unfold n77_d9_Om
  have e : ∀ t : ℕ × ℕ, (-1 : ℂ) ^ (t.1 + t.2) *
      (-1 : ℂ) ^ (3 * (t.1 : ℤ) ^ 2 - 2 * t.1 * t.2 + 3 * (t.2 : ℤ) ^ 2 - 2 * m * t.1 -
        2 * n * t.2) /
      (qPochhammer (-1 : ℂ) ((-1) ^ 2) (t.1 + ρ₁) * qPochhammer (-1 : ℂ) ((-1) ^ 2) (t.2 + ρ₂)) =
      ((1 : ℂ) / 2) ^ (t.1 + ρ₁) * ((1 : ℂ) / 2) ^ (t.2 + ρ₂) := fun t ↦ by
    rw [n77_d9_sign, n77_d9_poch_neg_one, n77_d9_poch_neg_one, div_pow, div_pow]
    field_simp
    simp
  simp_rw [e]
  rw [← tsum_mul_tsum_of_summable_norm (n77_d9_geom_summable ρ₁) (n77_d9_geom_summable ρ₂),
    n77_d9_geom, n77_d9_geom]

/-- `Ω♭_σ(1) = 0` when `ρ₁ = 1`: every term has the factor `(1; 1)_{t₁+1} = 0`. -/
lemma n77_d9_Omb_one (ρ₂ : ℕ) (m n : ℤ) : n77_d9_Omb 1 ρ₂ m n 1 = 0 := by
  unfold n77_d9_Omb
  simp [qPochhammer]

lemma n77_d9_Omb_one_swap (ρ₁ : ℕ) (m n : ℤ) : n77_d9_Omb ρ₁ 1 m n 1 = 0 := by
  unfold n77_d9_Omb
  simp [qPochhammer]

/-- **v188 Observation M77 (c)**: the two saddles of volume `0` of d3711. For the real root `s`
of `s³ + s² + 2s + 1` (`−0.569840290998054 < s < −0.569840290998053`, unique) and
`x₁ = s/2 + i(1 + 3s²/4)^{1/2}`, `x₂ = x̄₁` (`x₁ = −0.28492 + 1.11514i`):
(1) `x₁`, `x₂` are roots of `x⁶ + x⁵ + 2x⁴ + 2x³ + 2x² + 2x + 1` and solve `x₁³ = x₂(1 + x₁)`,
`x₂³ = x₁(1 + x₂)`; (2) with `ℓ₁ = Log x₁ − 2πi`, `ℓ₂ = Log x₂` (`−2π < Im ℓ₁ < −π < Im ℓ₂ < 0`,
`ρ = (1, 0)`), the saddle equations of Lemma P178 of v184 hold with `m = −2`, `n = 0`;
(3) `Re λ_σ = 0` (volume `0`), and the exchanged saddle `(x₂, x₁)` (`m = 0`, `n = −2`,
`ρ = (0, 1)`) has the same `λ` and `G`; (4) the eigenvalues `A`, `B > 0` of `H`
(`det(H − μ) = (A − μ)(B − μ)`), `5.199765 < det H < 5.199766`; (5) `G_σ = 2i/(6s² − 2s + 9)^{1/2}`
with `0.57524516851 < G_σ/i < 0.57524516852` and `2.30098 < 4G_σ/i < 2.30099`; (6) the formula
of Observation M63 of v184 at `h = 1`, `X = N`, `η = e(N/2)`: at odd `N` (`η = −1`) both saddles
have `Ω_σ(−1) = 2` and their terms sum to `4G_σNe^{λ_σN}`; at even `N` (`η = 1`) `Ω♭_σ(1) = 0`
for both, so the term is `0` whatever `λ♭`, `G♭`; and
`2G_σNe^{λ_σN} − 2G_σNe^{(λ_σ+iπ)N} = (1 − (−1)^N)·2G_σNe^{λ_σN}`.

Scope: d3711, class `(3, −1, 3; +, +)`, `d = e = −1`; `λ`, `G`, `Ω_σ`, `Ω♭_σ` are the formulas of
Observation M63 of v184 (`n77_d9_lam`, `n77_d9_G`, `n77_d9_Om`, `n77_d9_Omb`; `Li₂` principal,
square roots principal); the eigenvalues of `iH` are `iA`, `iB`. Not formalised: the value
`Im λ_σ = 4.9318945723` (which needs `Re Li₂(−x₁)`), and the fit of `T₃` over `90 ≤ N ≤ 230`
(numerical, with the fitted coefficient `2.3012i` at odd `N` and `0` at even `N`).
[formalises: v188 Observation M77 (c except the fit and the decimal value of Im λ_σ)] -/
theorem n77_d9_obsM77c :
    (∃ s : ℝ, n77_d9_cub s = 0) ∧ (∀ s t : ℝ, n77_d9_cub s = 0 → n77_d9_cub t = 0 → s = t) ∧
    ∀ s : ℝ, n77_d9_cub s = 0 →
    let x := n77_d9_x s
    let ℓ₁ := Complex.log x - 2 * π * I
    let ℓ₂ := Complex.log (conj x)
    let lam := n77_d9_lam x (conj x) ℓ₁ ℓ₂ (-2) 0
    let G := n77_d9_G x (conj x) ℓ₁ ℓ₂ (I * n77_d9_A s) (I * n77_d9_B s)
    ((-0.569840290998054 < s ∧ s < -0.569840290998053) ∧
      (-0.28493 < x.re ∧ x.re < -0.28491 ∧ 1.11513 < x.im ∧ x.im < 1.11515)) ∧
    (x ^ 6 + x ^ 5 + 2 * x ^ 4 + 2 * x ^ 3 + 2 * x ^ 2 + 2 * x + 1 = 0 ∧
      conj x ^ 6 + conj x ^ 5 + 2 * conj x ^ 4 + 2 * conj x ^ 3 + 2 * conj x ^ 2 +
        2 * conj x + 1 = 0 ∧
      x ^ 3 = conj x * (1 + x) ∧ conj x ^ 3 = x * (1 + conj x)) ∧
    (3 * ℓ₁ + (-1) * ℓ₂ - Complex.log (1 + x) = 2 * π * I * (-2) ∧
      (-1) * ℓ₁ + 3 * ℓ₂ - Complex.log (1 + conj x) = 2 * π * I * 0 ∧
      -(2 * π) < ℓ₁.im ∧ ℓ₁.im < -π ∧ -π < ℓ₂.im ∧ ℓ₂.im < 0) ∧
    (lam.re = 0 ∧ n77_d9_lam (conj x) x ℓ₂ ℓ₁ 0 (-2) = lam ∧
      n77_d9_G (conj x) x ℓ₂ ℓ₁ (I * n77_d9_A s) (I * n77_d9_B s) = G) ∧
    (0 < n77_d9_A s ∧ 0 < n77_d9_B s ∧
      (∀ μ : ℂ, (3 - x / (1 + x) - μ) * (3 - conj x / (1 + conj x) - μ) - (-1) * (-1) =
        ((n77_d9_A s : ℂ) - μ) * ((n77_d9_B s : ℂ) - μ)) ∧
      5.199765 < n77_d9_A s * n77_d9_B s ∧ n77_d9_A s * n77_d9_B s < 5.199766) ∧
    (G = 2 * I / ((√(6 * s ^ 2 - 2 * s + 9) : ℝ) : ℂ) ∧
      0.57524516851 < G.im ∧ G.im < 0.57524516852 ∧ G.re = 0 ∧
      2.30098 < (4 * G).im ∧ (4 * G).im < 2.30099) ∧
    (n77_d9_Om 1 0 (-2) 0 (-1) = 2 ∧ n77_d9_Om 0 1 0 (-2) (-1) = 2 ∧
      n77_d9_Omb 1 0 (-2) 0 1 = 0 ∧ n77_d9_Omb 0 1 0 (-2) 1 = 0 ∧
      (∀ N : ℕ, (N : ℂ) * cexp (lam * N) * G * n77_d9_Om 1 0 (-2) 0 (-1) +
        (N : ℂ) * cexp (n77_d9_lam (conj x) x ℓ₂ ℓ₁ 0 (-2) * N) *
          n77_d9_G (conj x) x ℓ₂ ℓ₁ (I * n77_d9_A s) (I * n77_d9_B s) *
          n77_d9_Om 0 1 0 (-2) (-1) = 4 * G * N * cexp (lam * N)) ∧
      (∀ (N : ℕ) (lb Gb lb' Gb' : ℂ), 4 * N * cexp (lb * N) * Gb * n77_d9_Omb 1 0 (-2) 0 1 +
        4 * N * cexp (lb' * N) * Gb' * n77_d9_Omb 0 1 0 (-2) 1 = 0) ∧
      ∀ N : ℕ, 2 * G * N * cexp (lam * N) - 2 * G * N * cexp ((lam + π * I) * N) =
        (1 - (-1) ^ N) * (2 * G * N * cexp (lam * N))) := by
  refine ⟨n77_d9_cub_exists, fun s t hs ht ↦ n77_d9_cub_unique hs ht, fun s hs ↦ ?_⟩
  intro x ℓ₁ ℓ₂ lam G
  have hb := n77_d9_s_bounds hs
  have hr2 := n77_d9_r_sq s
  have hrp := n77_d9_r_pos s
  have hO1 : n77_d9_Om 1 0 (-2) 0 (-1) = 2 := by rw [n77_d9_Om_neg_one]; norm_num
  have hO2 : n77_d9_Om 0 1 0 (-2) (-1) = 2 := by rw [n77_d9_Om_neg_one]; norm_num
  have hG := n77_d9_G_eq hs
  have hGb := n77_d9_G_bounds hs
  have hGim : G.im = 2 / √(6 * s ^ 2 - 2 * s + 9) := by
    change (n77_d9_G _ _ _ _ _ _).im = _
    rw [hG, ← Complex.ofReal_ofNat, mul_comm, mul_div_assoc, ← Complex.ofReal_div]
    simp
  have hGre : G.re = 0 := by
    change (n77_d9_G _ _ _ _ _ _).re = _
    rw [hG, ← Complex.ofReal_ofNat, mul_comm, mul_div_assoc, ← Complex.ofReal_div]
    simp
  have h4G : (4 * G).im = 4 * (2 / √(6 * s ^ 2 - 2 * s + 9)) := by
    rw [Complex.mul_im, hGim, hGre]; simp
  refine ⟨⟨hb, ?_⟩, ⟨n77_d9_sextic hs x (n77_d9_quad hs),
    n77_d9_sextic hs (conj x) (n77_d9_quad_conj hs),
    n77_d9_saddle hs x (conj x) (n77_d9_quad hs) (n77_d9_sum hs),
    n77_d9_saddle hs (conj x) x (n77_d9_quad_conj hs) (by rw [add_comm]; exact n77_d9_sum hs)⟩,
    ⟨(n77_d9_log_eqs hs).1, (n77_d9_log_eqs hs).2, n77_d9_im_logs hs⟩,
    ⟨n77_d9_lam_re hs, n77_d9_lam_swap _ _ _ _ _ _, n77_d9_G_swap _ _ _ _ _ _⟩,
    ⟨n77_d9_A_pos hs, n77_d9_B_pos hs, n77_d9_charpoly hs, n77_d9_det_bounds hs⟩,
    ⟨hG, by rw [hGim]; exact hGb.1, by rw [hGim]; exact hGb.2.1, hGre,
      by rw [h4G]; exact hGb.2.2.1, by rw [h4G]; exact hGb.2.2.2⟩,
    ⟨hO1, hO2, n77_d9_Omb_one _ _ _, n77_d9_Omb_one_swap _ _ _, fun N ↦ ?_,
      fun N lb Gb lb' Gb' ↦ ?_, fun N ↦ ?_⟩⟩
  · have h1 : 1.11513 < n77_d9_r s := by
      rw [show n77_d9_r s = √(1 + 3 * s ^ 2 / 4) from rfl, Real.lt_sqrt (by norm_num)]
      nlinarith
    have h2 : n77_d9_r s < 1.11515 := by
      rw [show n77_d9_r s = √(1 + 3 * s ^ 2 / 4) from rfl, Real.sqrt_lt' (by norm_num)]
      nlinarith
    simp only [x, n77_d9_x]
    refine ⟨by linarith, by linarith, h1, h2⟩
  · rw [n77_d9_lam_swap, n77_d9_G_swap, hO1, hO2]; ring
  · rw [n77_d9_Omb_one, n77_d9_Omb_one_swap]; ring
  · rw [add_mul, Complex.exp_add, show (π : ℂ) * I * N = N * (π * I) by ring, Complex.exp_nat_mul,
      Complex.exp_pi_mul_I]
    ring

end MockTheta.N77
