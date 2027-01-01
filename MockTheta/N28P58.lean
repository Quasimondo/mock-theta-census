module

public import MockTheta.N27Defs
public import MockTheta.N28Line
import Mathlib.Tactic

/-!
# v88 Lemma P58: the integrals along the lines of v55, v56 are `I` and `J₀`

Notation of v55/v56 and `MockTheta.N27Defs`: `Im x < 0`, `b = √x` (`n27_b x`), `Φ_b` by its
product at the modulus `1/x`; `n27_I x η v`, `n27_J x ω η v` are the integrals along the line
`b·(L* + iη)`. The integrals `I` and `J₀` of the text are those along the lines of v30 and v35:

* `I(v) = ∫_{e^{−iδ}ℝ} e^{−πiy²+2πvy}/Φ_b(y) dy` for `0 < δ < π/2 − |arg b|` (Proposition E of
  v30). As `Φ_b = Φ_{1/b}` and `1/b = √(1/x)`, this is `n21_I x⁻¹ δ v`, the integral of v12 at
  the modulus `1/x` (`Im(1/x) > 0`, and `|arg b| = arg √(1/x)`).
* `J₀(v; w̃) = ∫_L e^{−πiy²+2πvy}/(Φ_b(y)(1 + e^{2πy/b}/w̃)) dy` along a line
  `L = e^{−iδ}(ih₀ + ℝ)` admissible for the strip `0` (v35): `0 < δ < π/2 − |arg b|` and
  `max(h(s₋₁), h(−c_b)) < h₀ < h(s₀)`, `h(y) = Im(y·e^{iδ})`, with the kernel poles
  `s_k = b·(i(k + ½) + ic₀/x)` (`w̃ = e^{2πic₀/x}`) and `c_b = i(b + 1/b)/2` (`n28_adm`,
  `n28_Jline`).

`κ̂ = ½ + Im c₀/Im x` (v56 §1, `n28_kh`) is the height of the kernel pole `s₀`.

* `n28_lemmaP58_i`: for `η > −½`, `n27_I x η v = n21_I x⁻¹ δ v` for every admissible `δ`.
* `n28_lemmaP58_ii`: for `max(κ̂ − 1, −½) < η < κ̂` there are admissible lines for the strip `0`,
  and `n27_J x w̃ η v` is the integral along each of them.

The proof works at the modulus `X = 1/x` in the coordinates `y = i(M√X + N/√X)` of
`MockTheta.N28Line`: the line `b·(L* + iη)` is `N = η`, the kernel poles are the points
`(M₀, κ̂ + k)`, the poles of `1/Φ_b` are the points `(−m − ½, −n − ½)`, and the height
`h = AM + BN` has `A, B > 0`. The admissible line meets `N = η` in a point `p₁`, and the two
lines are rotated into each other about `p₁` (`n28_core`): the upper left sector lies above
`N = η > −½`, and neither sector meets a kernel pole, because `h(s₋₁) < h₀ < h(s₀)` and
`κ̂ − 1 < η < κ̂`. The text turns the line by a small angle about the point of height `η` on the
line of the kernel poles and appeals to Lemma L (iii) of v35 for the other admissible lines;
rotating about `p₁` covers every admissible line at once.
-/

@[expose] public section

open Complex Set Filter Topology MeasureTheory
open scoped Real

noncomputable section

namespace MockTheta.N28

open MockTheta.Z9 MockTheta.N21 MockTheta.N27

variable {x : ℂ}

/-! ### Definitions -/

/-- `κ̂ = ½ + Im c₀/Im x`, the height of the kernel pole `s₀` (v56 §1). -/
def n28_kh (x c₀ : ℂ) : ℝ := 1 / 2 + c₀.im / x.im

/-- The height `h(y) = Im(y·e^{iδ})` over the direction `δ` (v35). -/
def n28_ht (δ : ℝ) (y : ℂ) : ℝ := (y * cexp (δ * I)).im

/-- The kernel poles `s_k = b·(i(k + ½) + ic₀/x)` of `1/(1 + e^{2πy/b}/w̃)`, `w̃ = e^{2πic₀/x}`. -/
def n28_s (x c₀ : ℂ) (k : ℤ) : ℂ := n27_b x * (I * (k + 1 / 2) + I * c₀ / x)

/-- `c_b = i(b + 1/b)/2`. -/
def n28_cb (x : ℂ) : ℂ := I * (n27_b x + 1 / n27_b x) / 2

/-- The line `e^{−iδ}(ih₀ + ℝ)` is admissible for the strip `0` (v35):
`0 < δ < π/2 − |arg b|` and `max(h(s₋₁), h(−c_b)) < h₀ < h(s₀)`. -/
def n28_adm (x c₀ : ℂ) (δ h₀ : ℝ) : Prop :=
  0 < δ ∧ δ < π / 2 - |arg (n27_b x)| ∧ n28_ht δ (n28_s x c₀ (-1)) < h₀ ∧
    n28_ht δ (-n28_cb x) < h₀ ∧ h₀ < n28_ht δ (n28_s x c₀ 0)

/-- The kernel integral along the line `e^{−iδ}(ih₀ + ℝ)`:
`∫ e^{−πiy²+2πvy}/(Φ_b(y)(1 + e^{2πy/b}/ω)) dy` with `Φ_b` by its product at the modulus `1/x`
(`1/b = √(1/x)`); for an admissible line and `ω = w̃` this is `J₀(v; w̃)` of v35. -/
def n28_Jline (x ω : ℂ) (δ h₀ : ℝ) (v : ℂ) : ℂ :=
  ∫ r : ℝ, n21_g x⁻¹ v (cexp (-(δ * I)) * (r + h₀ * I)) /
    (1 + cexp (2 * π * z9_b x⁻¹ * (cexp (-(δ * I)) * (r + h₀ * I))) / ω) * cexp (-(δ * I))

/-! ### The modulus `X = 1/x` -/

lemma n28_im_inv_pos (hx : x.im < 0) : 0 < (x⁻¹).im := by
  rw [z9_im_inv]
  have : 0 < normSq x := normSq_pos.2 fun h ↦ by rw [h] at hx; simp at hx
  have := div_neg_of_neg_of_pos hx this
  linarith

lemma n28_abs_arg_b (hx : x.im < 0) : |arg (n27_b x)| = arg (z9_b x⁻¹) := by
  obtain ⟨h1, h2⟩ := z9_arg_b (n28_im_inv_pos hx)
  rw [n27_b, arg_inv, ite_eq_right (by linarith [Real.pi_pos]), abs_neg, abs_of_pos h1]

lemma n28_bX_ne (hx : x.im < 0) : z9_b x⁻¹ ≠ 0 := z9_b_ne_zero (n28_im_inv_pos hx)

lemma n28_b_mul (hx : x.im < 0) : z9_b x⁻¹ * n27_b x = 1 := by
  rw [n27_b, mul_inv_cancel₀ (n28_bX_ne hx)]

lemma n28_b_sq (hx : x.im < 0) : n27_b x ^ 2 = x := by
  rw [n27_b, inv_pow, z9_b_sq (n28_im_inv_pos hx), inv_inv]

/-- `h` is real-linear in the coordinates: `h(i(M√X + N/√X)) = M·A + N·B`. -/
lemma n28_ht_pt (X : ℂ) (δ M N : ℝ) :
    n28_ht δ (z9_pt X M N) = M * n28_ht δ (z9_pt X 1 0) + N * n28_ht δ (z9_pt X 0 1) := by
  have e : z9_pt X M N = (M : ℂ) * z9_pt X 1 0 + (N : ℂ) * z9_pt X 0 1 := by
    simp only [z9_pt]; push_cast; ring
  rw [n28_ht, e, add_mul, add_im, mul_assoc, mul_assoc, im_ofReal_mul, im_ofReal_mul, n28_ht,
    n28_ht]

lemma n28_ht_dir (δ : ℝ) : n28_ht δ (cexp (-(δ * I))) = 0 := by
  rw [n28_ht, ← Complex.exp_add, neg_add_cancel, Complex.exp_zero, one_im]

lemma n28_ht_line (δ h₀ : ℝ) : n28_ht δ (cexp (-(δ * I)) * (h₀ * I)) = h₀ := by
  rw [n28_ht, mul_comm, ← mul_assoc, ← Complex.exp_add, add_neg_cancel, Complex.exp_zero,
    one_mul]
  simp

/-- `A = h(i√X) > 0` and `B = h(i/√X) > 0` for admissible `δ`. -/
lemma n28_AB_pos {X : ℂ} (hX : 0 < X.im) {δ : ℝ} (hδ : 0 < δ)
    (hδ' : δ < π / 2 - arg (z9_b X)) :
    0 < n28_ht δ (z9_pt X 1 0) ∧ 0 < n28_ht δ (z9_pt X 0 1) := by
  obtain ⟨m, n, hd, hm, hn, -⟩ := n21_a_dir hX hδ hδ'
  obtain ⟨hb1, hb2⟩ := z9_b_re_im_pos hX
  obtain ⟨ha1, -⟩ := z9_arg_b hX
  set A := n28_ht δ (z9_pt X 1 0)
  set B := n28_ht δ (z9_pt X 0 1)
  have h0 : m * A + n * B = 0 := by rw [← n28_ht_pt, ← hd, n28_ht_dir]
  have hbn : 0 < normSq (z9_b X) := normSq_pos.2 (z9_b_ne_zero hX)
  have hp : 0 < z9_cM X I := by
    rw [z9_cM]; simp only [mul_re, I_re, I_im, mul_zero, mul_one, zero_sub, neg_neg]
    exact div_pos hb2 hX
  have hq : 0 < z9_cN X I := by
    rw [z9_cN]; simp only [div_re, I_re, I_im, zero_mul, one_mul, zero_div, zero_add]
    exact div_pos (mul_pos (div_pos hb2 hbn) (normSq_pos.2 (z9_ne_zero hX))) hX
  have hI : 0 < z9_cM X I * A + z9_cN X I * B := by
    rw [← n28_ht_pt, z9_pt_coord hX, n28_ht]
    simp only [mul_im, I_re, I_im, zero_mul, one_mul, zero_add]
    rw [Complex.exp_ofReal_mul_I_re]
    exact Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], by linarith⟩
  have hB : 0 < B := by
    by_contra hB; push Not at hB
    have h1 : A * (-m) = n * B := by linarith
    have h2 : (z9_cM X I * A + z9_cN X I * B) * (-m) =
        B * (n * z9_cM X I + z9_cN X I * (-m)) := by linear_combination z9_cM X I * h1
    have h3 : 0 < (z9_cM X I * A + z9_cN X I * B) * (-m) := mul_pos hI (by linarith)
    have h4 : 0 ≤ n * z9_cM X I + z9_cN X I * (-m) := by
      have := mul_pos hn hp; have := mul_pos hq (by linarith : 0 < -m); linarith
    nlinarith
  refine ⟨?_, hB⟩
  have h1 : A * (-m) = n * B := by linarith
  have := mul_pos hn hB
  have hm' : 0 < -m := by linarith
  by_contra hA; push Not at hA
  nlinarith

/-- The kernel pole `s₀` in the coordinates: `s₀ = i(M₀√X + κ̂/√X)`, `M₀ = μ(s₀)`. -/
lemma n28_s0_pt (hx : x.im < 0) (c₀ : ℂ) :
    n28_s x c₀ 0 = z9_pt x⁻¹ (z9_cM x⁻¹ (n28_s x c₀ 0)) (n28_kh x c₀) := by
  have hX := n28_im_inv_pos hx
  conv_lhs => rw [← z9_pt_coord hX (n28_s x c₀ 0)]
  congr 1
  have hx0 : x ≠ 0 := fun h ↦ by rw [h] at hx; simp at hx
  have hn : 0 < normSq x := normSq_pos.2 hx0
  have e1 : n28_s x c₀ 0 / z9_b x⁻¹ = I * x / 2 + I * c₀ := by
    have h2 := n28_b_sq hx
    have hbB : (z9_b x⁻¹)⁻¹ = n27_b x := rfl
    rw [div_eq_mul_inv, hbB, n28_s]
    push_cast
    rw [show n27_b x * (I * (0 + 1 / 2) + I * c₀ / x) * n27_b x =
      n27_b x ^ 2 * (I * (0 + 1 / 2) + I * c₀ / x) by ring, h2]
    field_simp
    ring
  have hxi : x.im ≠ 0 := hx.ne
  rw [z9_cN, e1, n28_kh]
  simp only [add_re, div_re, mul_re, I_re, I_im, zero_mul, one_mul, zero_sub, normSq_inv,
    z9_im_inv]
  norm_num
  field_simp
  ring

/-- `s_k = s₀ + k·i/√X`. -/
lemma n28_s_eq (hx : x.im < 0) (c₀ : ℂ) (k : ℤ) :
    n28_s x c₀ k = n28_s x c₀ 0 + (k : ℂ) * z9_pt x⁻¹ 0 1 := by
  have hb := n28_b_mul hx
  have : z9_pt x⁻¹ 0 1 = I * n27_b x := by
    rw [z9_pt]; push_cast
    rw [zero_mul, zero_add, one_div, n27_b]
  rw [this, n28_s, n28_s]; push_cast; ring

/-- `s_k = i(M₀√X + (κ̂ + k)/√X)`. -/
lemma n28_s_pt (hx : x.im < 0) (c₀ : ℂ) (k : ℤ) :
    n28_s x c₀ k = z9_pt x⁻¹ (z9_cM x⁻¹ (n28_s x c₀ 0)) (n28_kh x c₀ + k) := by
  have h0 := n28_s0_pt hx c₀
  set M₀ := z9_cM x⁻¹ (n28_s x c₀ 0)
  rw [n28_s_eq hx, h0]
  simp only [z9_pt]; push_cast; ring

/-- `−c_b = i(−½√X − ½/√X)`. -/
lemma n28_cb_pt (hx : x.im < 0) : -n28_cb x = z9_pt x⁻¹ (-(1 / 2)) (-(1 / 2)) := by
  have hb := n28_bX_ne hx
  rw [n28_cb, z9_pt, n27_b]; push_cast
  field_simp
  ring

/-- The kernel poles: `1 + e^{2πy√X}/w̃ = 0` only at the points `s_k`. -/
lemma n28_den_eq_zero (hx : x.im < 0) (c₀ : ℂ) {y : ℂ}
    (h : n28_den x⁻¹ (cexp (2 * π * I * c₀ / x)) y = 0) :
    ∃ k : ℤ, y = n28_s x c₀ k := by
  have hb := n28_b_mul hx
  have hb0 := n28_bX_ne hx
  have hω := exp_ne_zero (2 * π * I * c₀ / x)
  have e1 : cexp (2 * π * z9_b x⁻¹ * y) = cexp (2 * π * z9_b x⁻¹ * n28_s x c₀ 0) := by
    have e2 : cexp (2 * π * z9_b x⁻¹ * n28_s x c₀ 0) = -cexp (2 * π * I * c₀ / x) := by
      have : 2 * π * z9_b x⁻¹ * n28_s x c₀ 0 = π * I + 2 * π * I * c₀ / x := by
        rw [n28_s]; push_cast
        linear_combination (2 * π * (I * (0 + 1 / 2) + I * c₀ / x)) * hb
      rw [this, Complex.exp_add, Complex.exp_pi_mul_I]; ring
    rw [e2]
    rw [n28_den, add_eq_zero_iff_eq_neg', div_eq_iff hω] at h
    linear_combination h
  rw [Complex.exp_eq_exp_iff_exists_int] at e1
  obtain ⟨k, hk⟩ := e1
  refine ⟨k, ?_⟩
  rw [n28_s_eq hx]
  have : z9_pt x⁻¹ 0 1 = I / z9_b x⁻¹ := by rw [z9_pt]; push_cast; ring
  rw [this]
  have hpi : (2 * π : ℂ) ≠ 0 := by simp [Real.pi_ne_zero]
  have hbi : z9_b x⁻¹ * (z9_b x⁻¹)⁻¹ = 1 := mul_inv_cancel₀ hb0
  apply mul_left_cancel₀ (mul_ne_zero hpi hb0)
  rw [div_eq_mul_inv]
  linear_combination hk - (2 * π * k * I) * hbi

/-! ### The turn of the line for the kernel integral -/

/-- Lemma P58 (ii), the equality: `n27_J x w̃ η v` is the integral along every line admissible
for the strip `0`. -/
theorem n28_J_eq_Jline (hx : x.im < 0) (c₀ v : ℂ) {η : ℝ} (h1 : -(1 / 2) < η)
    (h2 : n28_kh x c₀ - 1 < η) (h3 : η < n28_kh x c₀) {δ h₀ : ℝ} (hadm : n28_adm x c₀ δ h₀) :
    n27_J x (cexp (2 * π * I * c₀ / x)) η v = n28_Jline x (cexp (2 * π * I * c₀ / x)) δ h₀ v := by
  obtain ⟨hδ, hδ', hs1, hcb, hs0⟩ := hadm
  have hX := n28_im_inv_pos hx
  rw [n28_abs_arg_b hx] at hδ'
  have hω : cexp (2 * π * I * c₀ / x) ≠ 0 := exp_ne_zero _
  obtain ⟨m, n, hd, hm, hn, hk⟩ := n21_a_dir hX hδ hδ'
  obtain ⟨hA, hB⟩ := n28_AB_pos hX hδ hδ'
  set A := n28_ht δ (z9_pt x⁻¹ 1 0)
  set B := n28_ht δ (z9_pt x⁻¹ 0 1)
  set M₀ := z9_cM x⁻¹ (n28_s x c₀ 0)
  set κ := n28_kh x c₀
  have hh : ∀ M N : ℝ, n28_ht δ (z9_pt x⁻¹ M N) = M * A + N * B := fun M N ↦ n28_ht_pt _ δ M N
  have hmn : m * A + n * B = 0 := by rw [← hh, ← hd, n28_ht_dir]
  rw [n28_s_pt hx c₀, hh] at hs1 hs0
  rw [n28_cb_pt hx, hh] at hcb
  push_cast at hs1 hs0
  -- the base point of the admissible line and its point `p₁` of height `N = η`
  obtain ⟨y₀, hy₀d⟩ : ∃ y₀ : ℂ, y₀ = cexp (-(δ * I)) * (h₀ * I) := ⟨_, rfl⟩
  have hy₀ : y₀ = z9_pt x⁻¹ (z9_cM x⁻¹ y₀) (z9_cN x⁻¹ y₀) := (z9_pt_coord hX y₀).symm
  have hhy : z9_cM x⁻¹ y₀ * A + z9_cN x⁻¹ y₀ * B = h₀ := by
    rw [← hh, ← hy₀, hy₀d]; exact n28_ht_line δ h₀
  obtain ⟨r₁, hr₁⟩ : ∃ r₁ : ℝ, z9_cN x⁻¹ y₀ + r₁ * n = η :=
    ⟨(η - z9_cN x⁻¹ y₀) / n, by field_simp; ring⟩
  obtain ⟨M₁, hM₁d⟩ : ∃ M₁ : ℝ, M₁ = z9_cM x⁻¹ y₀ + r₁ * m := ⟨_, rfl⟩
  have hp : z9_pt x⁻¹ M₁ η = y₀ + r₁ * z9_pt x⁻¹ m n := by
    rw [hy₀, z9_pt_aff, hM₁d, ← hr₁]; congr 1 <;> ring
  have hM₁ : M₁ * A + η * B = h₀ := by
    rw [hM₁d, ← hr₁]; linear_combination hhy + r₁ * hmn
  -- the poles of the kernel
  have hpole : ∀ M N : ℝ, n28_den x⁻¹ (cexp (2 * π * I * c₀ / x)) (z9_pt x⁻¹ M N) = 0 →
      ∃ k : ℤ, M = M₀ ∧ N = κ + k := fun M N hz ↦ by
    obtain ⟨k, hk⟩ := n28_den_eq_zero hx c₀ hz
    rw [n28_s_pt hx c₀] at hk
    have eM := congrArg (z9_cM x⁻¹) hk
    have eN := congrArg (z9_cN x⁻¹) hk
    rw [z9_cM_pt hX, z9_cM_pt hX] at eM
    rw [z9_cN_pt hX, z9_cN_pt hX] at eN
    exact ⟨k, eM, eN⟩
  have hKu : ∀ a c : ℝ, 0 ≤ a → 0 ≤ c → n28_den x⁻¹ (cexp (2 * π * I * c₀ / x))
      (z9_pt x⁻¹ (M₁ + a * m + c * (-1)) (η + a * n + c * 0)) ≠ 0 := fun a c ha hc hz ↦ by
    obtain ⟨k, eM, eN⟩ := hpole _ _ hz
    have hkB : (k : ℝ) * B < 0 := by
      have e : (M₁ + a * m + c * (-1)) * A + (η + a * n + c * 0) * B = h₀ - c * A := by
        linear_combination hM₁ + a * hmn
      rw [eM, eN] at e
      nlinarith [mul_nonneg hc hA.le]
    have hk0 : (k : ℝ) < 0 := by
      by_contra h; push Not at h; nlinarith
    have hk1 : (k : ℝ) ≤ -1 := by
      have : k < 0 := by exact_mod_cast hk0
      have : k ≤ -1 := by omega
      exact_mod_cast this
    nlinarith [mul_nonneg ha hn.le]
  have hKl : ∀ a c : ℝ, 0 ≤ a → 0 ≤ c → n28_den x⁻¹ (cexp (2 * π * I * c₀ / x))
      (z9_pt x⁻¹ (M₁ + a * (-m) + c * 1) (η + a * (-n) + c * 0)) ≠ 0 := fun a c ha hc hz ↦ by
    obtain ⟨k, eM, eN⟩ := hpole _ _ hz
    have hkB : 0 < ((k : ℝ) + 1) * B := by
      have e : (M₁ + a * (-m) + c * 1) * A + (η + a * (-n) + c * 0) * B = h₀ + c * A := by
        linear_combination hM₁ - a * hmn
      rw [eM, eN] at e
      nlinarith [mul_nonneg hc hA.le]
    have hk0 : -1 < (k : ℝ) := by
      by_contra h; push Not at h; nlinarith
    have hk1 : (0 : ℝ) ≤ k := by
      have : -1 < k := by exact_mod_cast hk0
      have : 0 ≤ k := by omega
      exact_mod_cast this
    nlinarith [mul_nonneg ha hn.le]
  have hP : ∀ a c : ℝ, 0 ≤ a → 0 ≤ c →
      -(1 / 2) < M₁ + a * (-m) + c * 1 ∨ -(1 / 2) < η + a * (-n) + c * 0 := fun a c ha hc ↦ by
    have e : (M₁ + a * (-m) + c * 1) * A + (η + a * (-n) + c * 0) * B = h₀ + c * A := by
      linear_combination hM₁ - a * hmn
    by_contra h; push Not at h
    nlinarith [mul_nonneg hc hA.le]
  have hcore := n28_core hX (cexp (2 * π * I * c₀ / x)) v hω h1 hm hn hk hKu hKl hP hp
  rw [← hd] at hcore
  calc n27_J x (cexp (2 * π * I * c₀ / x)) η v
      = -(I * z9_b x⁻¹) * ∫ M : ℝ, n21_g x⁻¹ v (z9_pt x⁻¹ M η) /
          n28_den x⁻¹ (cexp (2 * π * I * c₀ / x)) (z9_pt x⁻¹ M η) := rfl
    _ = _ := hcore
    _ = n28_Jline x (cexp (2 * π * I * c₀ / x)) δ h₀ v := by
      have e : ∀ r : ℝ, y₀ + r * cexp (-(δ * I)) = cexp (-(δ * I)) * (r + h₀ * I) := fun r ↦ by
        rw [hy₀d]; ring
      simp only [e, n28_den, n28_Jline]

/-- There are lines admissible for the strip `0` when `max(κ̂ − 1, −½) < η < κ̂`: the line of
height `η` on the line of the kernel poles, turned by a small angle (the line of the proof of
Lemma P58 (ii)). -/
theorem n28_adm_exists (hx : x.im < 0) (c₀ : ℂ) {η : ℝ} (h1 : -(1 / 2) < η)
    (h2 : n28_kh x c₀ - 1 < η) (h3 : η < n28_kh x c₀) : ∃ δ h₀ : ℝ, n28_adm x c₀ δ h₀ := by
  have hX := n28_im_inv_pos hx
  obtain ⟨hβ0, hβ1⟩ := z9_arg_b hX
  set b := z9_b x⁻¹
  set β := arg b
  have hb0 : b ≠ 0 := n28_bX_ne hx
  have hbn : (‖b‖ : ℂ) ≠ 0 := by exact_mod_cast norm_ne_zero_iff.2 hb0
  obtain ⟨M₀, hM₀⟩ : ∃ M₀ : ℝ, M₀ = z9_cM x⁻¹ (n28_s x c₀ 0) := ⟨_, rfl⟩
  set q := z9_pt x⁻¹ (M₀ + 1 / 2) (η + 1 / 2)
  set δs := π / 2 - β
  have hδs : 0 < δs := by simp only [δs]; linarith
  -- the height of `q` at the end point `δ*` of the interval of directions
  have hE : cexp (δs * I) = I * ‖b‖ / b := by
    have hb : (‖b‖ : ℂ) * cexp (β * I) = b := norm_mul_exp_arg_mul_I b
    have e1 : cexp (δs * I) * cexp (β * I) = I := by
      rw [← Complex.exp_add]
      have : (δs : ℂ) * I + β * I = ((π / 2 : ℝ) : ℂ) * I := by simp only [δs]; push_cast; ring
      rw [this, Complex.exp_mul_I]
      simp
    have key : cexp (δs * I) * (‖b‖ * cexp (β * I)) = I * ‖b‖ := by
      linear_combination (‖b‖ : ℂ) * e1
    rw [hb] at key
    rw [eq_div_iff hb0]; exact key
  have hφ : 0 < n28_ht δs q := by
    have h2b : n27_b x ^ 2 = x := n28_b_sq hx
    have hbB : b⁻¹ = n27_b x := rfl
    have hbi : b * b⁻¹ = 1 := mul_inv_cancel₀ hb0
    have hq : q = I * (((M₀ : ℂ) + 1 / 2) * b + ((η : ℂ) + 1 / 2) / b) := by
      simp only [q, z9_pt]; push_cast; ring
    have e : q * cexp (δs * I) = -(‖b‖ : ℂ) * (((M₀ : ℂ) + 1 / 2) + ((η : ℂ) + 1 / 2) * x) := by
      rw [hq, hE, div_eq_mul_inv, div_eq_mul_inv, ← h2b, ← hbB]
      linear_combination ((‖b‖ : ℂ) * (((M₀ : ℂ) + 1 / 2) * b * b⁻¹ +
        ((η : ℂ) + 1 / 2) * b⁻¹ ^ 2)) * I_sq + (-((‖b‖ : ℂ) * ((M₀ : ℂ) + 1 / 2))) * hbi
    have e2 : (-(‖b‖ : ℂ) * (((M₀ : ℂ) + 1 / 2) + ((η : ℂ) + 1 / 2) * x)).im =
        -(‖b‖ * ((η + 1 / 2) * x.im)) := by
      simp [mul_im]
    rw [n28_ht, e, e2]
    have := mul_pos (norm_pos_iff.2 hb0) (mul_pos (by linarith : 0 < η + 1 / 2)
      (by linarith : 0 < -x.im))
    nlinarith
  have hcont : Continuous fun δ : ℝ ↦ n28_ht δ q := by unfold n28_ht; fun_prop
  have hev : ∀ᶠ δ in 𝓝 δs, 0 < n28_ht δ q := hcont.continuousAt.eventually (lt_mem_nhds hφ)
  obtain ⟨δ, hδq, hδI⟩ := ((hev.filter_mono nhdsWithin_le_nhds).and
    (Ioo_mem_nhdsLT hδs)).exists
  have hδ' : δ < π / 2 - arg b := hδI.2
  obtain ⟨hA, hB⟩ := n28_AB_pos hX hδI.1 hδ'
  set A := n28_ht δ (z9_pt x⁻¹ 1 0)
  set B := n28_ht δ (z9_pt x⁻¹ 0 1)
  have hh : ∀ M N : ℝ, n28_ht δ (z9_pt x⁻¹ M N) = M * A + N * B := fun M N ↦ n28_ht_pt _ δ M N
  have hq : n28_ht δ q = (M₀ + 1 / 2) * A + (η + 1 / 2) * B := hh _ _
  refine ⟨δ, M₀ * A + η * B, hδI.1, by rw [n28_abs_arg_b hx]; exact hδ', ?_, ?_, ?_⟩
  · rw [n28_s_pt hx c₀, hh, ← hM₀]; push_cast
    nlinarith [mul_pos hB (by linarith : 0 < η - (n28_kh x c₀ - 1))]
  · rw [n28_cb_pt hx, hh]
    linarith
  · rw [n28_s_pt hx c₀, hh, ← hM₀]; push_cast
    nlinarith [mul_pos hB (by linarith : 0 < n28_kh x c₀ - η)]

/-! ### Lemma P58 -/

/-- **Lemma P58 (i)** (v88): for `Im x < 0` and `η > −½` the integral of `e^{−πiy²+2πvy}/Φ_b(y)`
along `b·(L* + iη)` is `I(v)`, the integral along `e^{−iδ}ℝ` for every `0 < δ < π/2 − |arg b|`.

Scope: the whole part. `Im x < 0`, `b = √x` (`n27_b x`), `v ∈ ℂ`, `η > −½`; the left side is
`n27_I x η v` (the line `b·(L* + iη)`, `Φ_b` by its product at the modulus `1/x`), the right side
`I(v)` is `n21_I x⁻¹ δ v` (the integral of Proposition E of v30 below the axis, which is the
integral of v12 at the modulus `1/x`, as `Φ_b = Φ_{1/b}`). That these integrals are the
holomorphic continuation from `Im x > 0` across the positive real axis (Proposition E of v30,
with Faddeev's integral for `Φ_b` at real `b`) is not formalised.
[formalises: v88 Lemma P58 (i)] -/
theorem n28_lemmaP58_i (hx : x.im < 0) (v : ℂ) {η δ : ℝ} (hη : -(1 / 2) < η) (hδ : 0 < δ)
    (hδ' : δ < π / 2 - |arg (n27_b x)|) : n27_I x η v = n21_I x⁻¹ δ v := by
  rw [n28_abs_arg_b hx] at hδ'
  exact (n21_I_eq_Il (n28_im_inv_pos hx) hδ hδ' hη v).symm

/-- **Lemma P58 (ii)** (v88): for `Im x < 0`, `w̃ = e^{2πic₀/x}`, `κ̂ = ½ + Im c₀/Im x` and
`max(κ̂ − 1, −½) < η < κ̂` there are lines admissible for the strip `0`, and the integral of
`e^{−πiy²+2πvy}/(Φ_b(y)(1 + e^{2πy/b}/w̃))` along `b·(L* + iη)` is `J₀(v; w̃)`, its integral
along each of them.

Scope: the whole part. `Im x < 0`, `c₀, v ∈ ℂ`; the hypothesis `κ̂ > −½` of the text follows
from `−½ < η < κ̂`. The left side is `n27_J x w̃ η v`; a line `e^{−iδ}(ih₀ + ℝ)` admissible for
the strip `0` in the sense of v35 is `n28_adm x c₀ δ h₀` (`0 < δ < π/2 − |arg b|`,
`max(h(s₋₁), h(−c_b)) < h₀ < h(s₀)`, `h(y) = Im(y·e^{iδ})`, `s_k = b·(i(k + ½) + ic₀/x)`), and
the integral along it is `n28_Jline x w̃ δ h₀ v`. The first conjunct (the existence of admissible
lines) is implicit in the text, which turns the line by a small angle; the equality is stated
for every admissible line, which includes Lemma L (iii) of v35 for the strip `0`. That `J₀` is
the continuation from `Im x > 0` (Proposition M of v35) is not formalised.
[formalises: v88 Lemma P58 (ii)] -/
theorem n28_lemmaP58_ii (hx : x.im < 0) (c₀ v : ℂ) {η : ℝ} (h1 : -(1 / 2) < η)
    (h2 : n28_kh x c₀ - 1 < η) (h3 : η < n28_kh x c₀) :
    (∃ δ h₀ : ℝ, n28_adm x c₀ δ h₀) ∧ ∀ δ h₀ : ℝ, n28_adm x c₀ δ h₀ →
      n27_J x (cexp (2 * π * I * c₀ / x)) η v = n28_Jline x (cexp (2 * π * I * c₀ / x)) δ h₀ v :=
  ⟨n28_adm_exists hx c₀ h1 h2 h3, fun _ _ h ↦ n28_J_eq_Jline hx c₀ v h1 h2 h3 h⟩

/-- **Lemma P58** (v88, the turn of the line), both parts: for `Im x < 0` the integrals along
the lines `b·(L* + iη)` of v55, v56 are the integrals `I` (v30) and `J₀` (v35).

Scope: the whole lemma; the conjuncts are `n28_lemmaP58_i` and `n28_lemmaP58_ii`, with their
scopes. The identification of `I`, `J₀` with the holomorphic continuations from `Im x > 0`
(Proposition E of v30, Proposition M of v35) is not formalised; below the axis they are the
integrals along the lines of v30, v35 with `Φ_b` by its product at the modulus `1/x`.
[formalises: v88 Lemma P58] -/
theorem n28_lemmaP58 :
    (∀ x v : ℂ, ∀ η δ : ℝ, x.im < 0 → -(1 / 2) < η → 0 < δ → δ < π / 2 - |arg (n27_b x)| →
      n27_I x η v = n21_I x⁻¹ δ v) ∧
    (∀ x c₀ v : ℂ, ∀ η : ℝ, x.im < 0 → -(1 / 2) < η → n28_kh x c₀ - 1 < η →
      η < n28_kh x c₀ → (∃ δ h₀ : ℝ, n28_adm x c₀ δ h₀) ∧ ∀ δ h₀ : ℝ, n28_adm x c₀ δ h₀ →
        n27_J x (cexp (2 * π * I * c₀ / x)) η v =
          n28_Jline x (cexp (2 * π * I * c₀ / x)) δ h₀ v) :=
  ⟨fun _ v _ _ hx hη hδ hδ' ↦ n28_lemmaP58_i hx v hη hδ hδ',
    fun _ c₀ v _ hx h1 h2 h3 ↦ n28_lemmaP58_ii hx c₀ v h1 h2 h3⟩

end MockTheta.N28
