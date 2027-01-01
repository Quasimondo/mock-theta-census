module

public import MockTheta.N27Defs
public import MockTheta.T5078d
public import MockTheta.N20T80
public import MockTheta.N21Z
public import MockTheta.N21M1
import Mathlib.Tactic

/-!
# Theorem 64 of v73 (Observation E of v72): the eigen-relations of `ℳ(x)` at the cusp 1

For `Im x < 0`, `b = √x`, `Q = e^{−2πix}`, `P = e^{πi/x}`, the matrix `ℳ(x)` of v72 §1
(`n27_calM`, rows `(−c_a·I((a−1)/b), c_a·P^{−1}·I(a/b))`, `a = ½, ½ + x`) satisfies
`ℳ·V₊(−P) = κ₊·U₊(Q)` and `ℳ·V₋(−P) = κ₋·U₋(Q)` (`n27_theorem64`).

The proof evaluates the four entries of `ℳ` in closed form instead of the matrix factorisation
of v73 (Theorem 20 of v30, Proposition T of v39):

* `n27_t64_I_eq`, `n27_t64_I_val`: `I(a/b) = c·e^{−πia²/(2x)}·[H_e(ζ; P²)·H_Q(−ζ̃) +
  H_o(ζ; P²)·H_Q(ζ̃)]`, `ζ = e^{πia/x}`, `ζ̃ = Q^{1/2}e^{πia}`: Theorem C of v12 at the modulus
  `1/x` (`n27_I x 0 = N21.n21_Il x⁻¹ 0`, `N21.n21_Il_eq`, `N21.n21_D_eq_H`);
* `n27_t64_H_P`, `n27_t64_H_P4`: `H(±P^{±1/2}; P²)` are the series `h(±1)`, `h(±1/P)` of v60 in
  the base `P` (`N20.n20_hh`), and `n27_t64_entries`: the four entries;
* `n27_t64_frame_t`, `n27_t64_frameQ`: the frame `U₊ = (h_e, −Q^{3/4}h′_o)`,
  `U₋ = (Q^{1/4}h_o, Q·h′_e)` (`T5.cUp`, `T5.cUm`) through `H_Q(±iQ^{1/2})`, `H_Q(±i)`;
* `n27_t64_root`, `n27_t64_C1` … `n27_t64_C5`: the constants (`(ix)^{−1/2} = e^{−πi/4}/b`);
* the series in `P` combine by Lemma W of v30 in the base `P` (`N20.n20_hh_wronskian`).
-/

@[expose] public section

open Complex
open scoped QTheory Real

noncomputable section

namespace MockTheta.N27

open MockTheta.Z9 MockTheta.N21 MockTheta.N20 QSeries.Modular

variable {x : ℂ}

lemma n27_t64_inv_im (hx : x.im < 0) : 0 < (x⁻¹).im := by
  have hx0 : x ≠ 0 := fun h ↦ by simp [h] at hx
  rw [Complex.inv_im]
  exact div_pos (by linarith) (Complex.normSq_pos.2 hx0)

/-- The state integral below the axis by Theorem C at the modulus `1/x`. -/
lemma n27_t64_I_eq (hx : x.im < 0) (v : ℂ) :
    n27_I x 0 v = n21_c x⁻¹ * cexp (-(π * I * v ^ 2 / 2)) * n21_D x⁻¹ v := by
  have hX := n27_t64_inv_im hx
  rw [n27_I, n21_a_Il_eq hX v (by norm_num), ← n21_a_LG_eq_zero hX v (ν := 1 / 4) (by norm_num),
    ← n21_a_Il_eq hX v (by norm_num), n21_Il_eq hX v (by norm_num) (by norm_num)]

lemma n27_t64_root (hx : x.im < 0) :
    (I * x) ^ (-(1 / 2) : ℂ) = cexp (-(π * I / 4)) * z9_b x⁻¹ := by
  have hx0 : x ≠ 0 := fun h ↦ by simp [h] at hx
  have hX0 : x⁻¹ ≠ 0 := inv_ne_zero hx0
  have h0 : I * x ≠ 0 := mul_ne_zero I_ne_zero hx0
  have harg : x.arg < 0 := Complex.arg_neg_iff.2 hx
  have harg' : -π < x.arg := Complex.neg_pi_lt_arg x
  have hlog : Complex.log (I * x) = Complex.log I + Complex.log x :=
    (Complex.log_mul_eq_add_log_iff I_ne_zero hx0).2 (by
      rw [Complex.arg_I]; constructor <;> linarith [Real.pi_pos])
  have hargX : x⁻¹.arg ≠ π := by
    rw [Complex.arg_inv]; split_ifs with h
    · linarith
    · intro h'; linarith
  have hlx : Complex.log x = -Complex.log x⁻¹ := by
    have h := Complex.log_inv _ hargX
    rwa [inv_inv] at h
  rw [Complex.cpow_def_of_ne_zero h0, hlog, Complex.log_I, hlx, z9_b, _root_.sqrt_eq_exp hX0,
    ← Complex.exp_add]
  congr 1
  ring


lemma n27_t64_I_val (hx : x.im < 0) (a : ℂ) :
    n27_I x 0 (a / n27_b x) = n21_c x⁻¹ * cexp (-(π * I * a ^ 2 * x⁻¹ / 2)) *
      (n21_He x⁻¹ (cexp (π * I * a * x⁻¹)) *
          n21_H (-x) (-(cexp (-(π * I * x)) * cexp (π * I * a))) +
        n21_Ho x⁻¹ (cexp (π * I * a * x⁻¹)) *
          n21_H (-x) (cexp (-(π * I * x)) * cexp (π * I * a))) := by
  have hX := n27_t64_inv_im hx
  have hb := z9_b_ne_zero hX
  have hb2 := z9_b_sq hX
  have hx0 : x ≠ 0 := fun h ↦ by simp [h] at hx
  rw [n27_t64_I_eq hx, (n21_D_eq_H hX _).2, n27_b, div_inv_eq_mul, n21_p_eq]
  have e1 : (a * z9_b x⁻¹) ^ 2 = a ^ 2 * x⁻¹ := by rw [mul_pow, hb2]
  have e2 : π * I * (a * z9_b x⁻¹) * z9_b x⁻¹ = π * I * a * x⁻¹ := by
    calc π * I * (a * z9_b x⁻¹) * z9_b x⁻¹ = π * I * a * z9_b x⁻¹ ^ 2 := by ring
      _ = _ := by rw [hb2]
  have e3 : π * I * (a * z9_b x⁻¹) / z9_b x⁻¹ = π * I * a := by
    rw [mul_div_assoc, mul_div_cancel_right₀ _ hb]
  have e4 : (-1 / x⁻¹ : ℂ) = -x := by rw [div_inv_eq_mul]; ring
  have e5 : -(π * I / x⁻¹) = -(π * I * x) := by rw [div_inv_eq_mul]
  rw [e1, e2, e3, e4, e5, mul_assoc (π * I) (a ^ 2)]

/-- `H(s·P^{±1/2}; P²) = h(s)`, `h(s/P)` in the base `P = e^{πiX}`. -/
lemma n27_t64_H_P (X s : ℂ) :
    n21_H X (s * cexp (π * I * X / 2)) = n20_hh (cexp (π * I * X)) s ∧
      n21_H X (s * cexp (-(π * I * X / 2))) = n20_hh (cexp (π * I * X)) (s / cexp (π * I * X)) := by
  have hq : qOf X = cexp (π * I * X) ^ 2 := by
    rw [qOf, ← Complex.exp_nat_mul]; congr 1; push_cast; ring
  have hE : ∀ k : ℕ, cexp (π * I * X) ^ k = cexp (k * (π * I * X)) := fun k ↦
    (Complex.exp_nat_mul _ k).symm
  constructor
  · rw [n21_H, n20_hh, hq]
    refine tsum_congr fun m ↦ ?_
    congr 1
    rw [mul_pow, hE, ← Complex.exp_nat_mul, mul_assoc, qOf, ← Complex.exp_add,
      Nat.cast_choose_two]
    congr 2
    push_cast; ring
  · rw [n21_H, n20_hh, hq]
    refine tsum_congr fun m ↦ ?_
    congr 1
    rw [mul_pow, div_pow, hE, hE, ← Complex.exp_nat_mul, mul_assoc, qOf, ← Complex.exp_add,
      Nat.cast_choose_two, div_mul_eq_mul_div, mul_div_assoc (s ^ m), ← Complex.exp_sub]
    congr 2
    push_cast; ring

lemma n27_t64_t4 (x : ℂ) : qOf (-x / 4) ^ 4 = n27_Q x := by
  rw [n21_m_qOf_four, qOf, n27_Q]; congr 1; ring

lemma n27_t64_t2 (x : ℂ) : qOf (-x / 4) ^ 2 = cexp (-(π * I * x)) := by
  rw [n21_m_qOf_half, qOf]; congr 1; ring

lemma n27_t64_t3 (x : ℂ) : qOf (-x / 4) ^ 3 = n27_Qp x (3 / 4) := by
  rw [qOf_pow, qOf, n27_Qp]; congr 1; push_cast; ring

lemma n27_t64_t1 (x : ℂ) : qOf (-x / 4) = n27_Qp x (1 / 4) := by
  rw [qOf, n27_Qp]; congr 1; ring

lemma n27_t64_I2 (m : ℕ) : I ^ (2 * m) = (-1) ^ m := by rw [pow_mul, I_sq]

lemma n27_t64_I21 (m : ℕ) : I ^ (2 * m + 1) = (-1) ^ m * I := by rw [pow_succ, pow_mul, I_sq]

/-- The frame `U₊`, `U₋` through the even and odd parts of `𝔥(t; y) = Σ yᵐt^{m²}/(t⁴;t⁴)_m`. -/
lemma n27_t64_frame_t {t : ℂ} (ht : ‖t‖ < 1) :
    (n21_m_h t (I * t ^ 2) + n21_m_h t (-(I * t ^ 2))) / 2 = (T5.cUp (t ^ 4)).1 ∧
    (T5.cUp (t ^ 4)).2 = I * t ^ 3 * ((n21_m_h t I - n21_m_h t (-I)) / 2) ∧
    (T5.cUm (t ^ 4)).1 =
      -(I * t * ((n21_m_h t (I * t ^ 2) - n21_m_h t (-(I * t ^ 2))) / 2)) ∧
    (T5.cUm (t ^ 4)).2 = t ^ 4 * ((n21_m_h t I + n21_m_h t (-I)) / 2) := by
  rw [(n21_m_h_even_odd ht _).1, (n21_m_h_even_odd ht _).2, (n21_m_h_even_odd ht _).1,
    (n21_m_h_even_odd ht _).2, T5.cUp, T5.cUm]
  refine ⟨?_, ?_, ?_, ?_⟩
  · refine tsum_congr fun m ↦ ?_
    rw [mul_pow, n27_t64_I2]; ring
  · dsimp only
    rw [← _root_.tsum_mul_left, ← _root_.tsum_mul_left, ← _root_.tsum_neg]
    refine tsum_congr fun m ↦ ?_
    rw [n27_t64_I21]; ring_nf; rw [I_sq]; ring
  · dsimp only
    rw [← _root_.tsum_mul_left, ← _root_.tsum_neg]
    refine tsum_congr fun m ↦ ?_
    rw [mul_pow, n27_t64_I21]; ring_nf; rw [I_sq]; ring
  · dsimp only
    congr 1
    refine tsum_congr fun m ↦ ?_
    rw [n27_t64_I2]; ring

lemma n27_t64_exp_half : cexp (π * I / 2) = I := by
  rw [show (π : ℂ) * I / 2 = (π / 2 : ℝ) * I by push_cast; ring, Complex.exp_mul_I,
    ← ofReal_cos, ← ofReal_sin, Real.cos_pi_div_two, Real.sin_pi_div_two]
  simp

lemma n27_t64_exp_neg_half : cexp (-(π * I / 2)) = -I := by
  rw [Complex.exp_neg, n27_t64_exp_half, inv_I]

lemma n27_t64_He_neg (X y : ℂ) : n21_He X (-y) = n21_He X y := by
  rw [n21_He, n21_He, neg_neg, add_comm]

lemma n27_t64_Ho_neg (X y : ℂ) : n21_Ho X (-y) = -n21_Ho X y := by
  rw [n21_Ho, n21_Ho, neg_neg]; ring

/-- The four values `H(±P^{±1/2}; P²)` as `h(±1)`, `h(±1/P)` in the base `P`. -/
lemma n27_t64_H_P4 (X : ℂ) :
    n21_H X (cexp (π * I * X / 2)) = n20_hh (cexp (π * I * X)) 1 ∧
    n21_H X (-cexp (π * I * X / 2)) = n20_hh (cexp (π * I * X)) (-1) ∧
    n21_H X (cexp (-(π * I * X / 2))) = n20_hh (cexp (π * I * X)) (1 / cexp (π * I * X)) ∧
    n21_H X (-cexp (-(π * I * X / 2))) =
      n20_hh (cexp (π * I * X)) (-1 / cexp (π * I * X)) := by
  have h1 := n27_t64_H_P X 1
  have h2 := n27_t64_H_P X (-1)
  rw [one_mul, one_mul] at h1
  rw [neg_one_mul, neg_one_mul] at h2
  exact ⟨h1.1, h2.1, h1.2, h2.2⟩

/-- The four entries of `ℳ` (without the factors `c_a`, `P^{−1}`) by Theorem C at `1/x`. -/
lemma n27_t64_entries (hx : x.im < 0) :
    let X := x⁻¹
    let p := cexp (π * I * X)
    let y := I * cexp (-(π * I * x))
    n27_I x 0 ((1 / 2 - 1) / n27_b x) = n21_c X * cexp (-(π * I * (1 / 2 - 1) ^ 2 * X / 2)) *
      ((n20_hh p (1 / p) + n20_hh p (-1 / p)) / 2 * n21_H (-x) y +
        (n20_hh p (1 / p) - n20_hh p (-1 / p)) / 2 * n21_H (-x) (-y)) ∧
    n27_I x 0 (1 / 2 / n27_b x) = n21_c X * cexp (-(π * I * (1 / 2) ^ 2 * X / 2)) *
      ((n20_hh p 1 + n20_hh p (-1)) / 2 * n21_H (-x) (-y) +
        (n20_hh p 1 - n20_hh p (-1)) / 2 * n21_H (-x) y) ∧
    n27_I x 0 ((1 / 2 + x - 1) / n27_b x) =
      n21_c X * cexp (-(π * I * (1 / 2 + x - 1) ^ 2 * X / 2)) *
      ((n20_hh p (1 / p) + n20_hh p (-1 / p)) / 2 * n21_H (-x) I -
        (n20_hh p (1 / p) - n20_hh p (-1 / p)) / 2 * n21_H (-x) (-I)) ∧
    n27_I x 0 ((1 / 2 + x) / n27_b x) =
      n21_c X * cexp (-(π * I * (1 / 2 + x) ^ 2 * X / 2)) *
      ((n20_hh p 1 + n20_hh p (-1)) / 2 * n21_H (-x) (-I) -
        (n20_hh p 1 - n20_hh p (-1)) / 2 * n21_H (-x) I) := by
  intro X p y
  have hx0 : x ≠ 0 := fun h ↦ by simp [h] at hx
  have hxX : x * X = 1 := mul_inv_cancel₀ hx0
  obtain ⟨H1, H2, H3, H4⟩ := n27_t64_H_P4 X
  have a1 : cexp (π * I * (1 / 2 - 1) * X) = cexp (-(π * I * X / 2)) := by congr 1; ring
  have a2 : cexp (π * I * (1 / 2) * X) = cexp (π * I * X / 2) := by congr 1; ring
  have a3 : cexp (π * I * (1 / 2 + x - 1) * X) = -cexp (-(π * I * X / 2)) := by
    rw [show π * I * (1 / 2 + x - 1) * X = -(π * I * X / 2) + π * I * (x * X) by ring, hxX,
      mul_one, Complex.exp_add, Complex.exp_pi_mul_I]; ring
  have a4 : cexp (π * I * (1 / 2 + x) * X) = -cexp (π * I * X / 2) := by
    rw [show π * I * (1 / 2 + x) * X = π * I * X / 2 + π * I * (x * X) by ring, hxX,
      mul_one, Complex.exp_add, Complex.exp_pi_mul_I]; ring
  have b1 : cexp (-(π * I * x)) * cexp (π * I * (1 / 2 - 1)) = -y := by
    rw [show π * I * (1 / 2 - 1) = -(π * I / 2) by ring, n27_t64_exp_neg_half]; ring
  have b2 : cexp (-(π * I * x)) * cexp (π * I * (1 / 2)) = y := by
    rw [show π * I * (1 / 2) = π * I / 2 by ring, n27_t64_exp_half]; ring
  have b3 : cexp (-(π * I * x)) * cexp (π * I * (1 / 2 + x - 1)) = -I := by
    rw [← Complex.exp_add, show -(π * I * x) + π * I * (1 / 2 + x - 1) = -(π * I / 2) by ring,
      n27_t64_exp_neg_half]
  have b4 : cexp (-(π * I * x)) * cexp (π * I * (1 / 2 + x)) = I := by
    rw [← Complex.exp_add, show -(π * I * x) + π * I * (1 / 2 + x) = π * I / 2 by ring,
      n27_t64_exp_half]
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [n27_t64_I_val hx, a1, b1, neg_neg, n21_He, n21_Ho, H3, H4]
  · rw [n27_t64_I_val hx, a2, b2, n21_He, n21_Ho, H1, H2]
  · rw [n27_t64_I_val hx, a3, b3, neg_neg, n27_t64_He_neg, n27_t64_Ho_neg, n21_He, n21_Ho, H3, H4]
    ring
  · rw [n27_t64_I_val hx, a4, b4, n27_t64_He_neg, n27_t64_Ho_neg, n21_He, n21_Ho, H1, H2]
    ring

/-- The frame `U₊`, `U₋` through the values `H_Q(±iQ^{1/2})`, `H_Q(±i)`. -/
lemma n27_t64_frameQ (hx : x.im < 0) :
    (T5.cUp (n27_Q x)).1 =
      (n21_H (-x) (I * cexp (-(π * I * x))) + n21_H (-x) (-(I * cexp (-(π * I * x))))) / 2 ∧
    (T5.cUp (n27_Q x)).2 = I * n27_Qp x (3 / 4) * ((n21_H (-x) I - n21_H (-x) (-I)) / 2) ∧
    (T5.cUm (n27_Q x)).1 = -(I * n27_Qp x (1 / 4) *
      ((n21_H (-x) (I * cexp (-(π * I * x))) - n21_H (-x) (-(I * cexp (-(π * I * x))))) / 2)) ∧
    (T5.cUm (n27_Q x)).2 = n27_Q x * ((n21_H (-x) I + n21_H (-x) (-I)) / 2) := by
  have hx' : 0 < (-x).im := by simpa using hx
  have h := n27_t64_frame_t (n21_m_norm_lt hx')
  simp only [← n21_m_H_eq] at h
  rw [n27_t64_t4, n27_t64_t2, n27_t64_t3, n27_t64_t1] at h
  exact ⟨h.1.symm, h.2.1, h.2.2.1, h.2.2.2⟩

lemma n27_t64_sqrt2 : 2 * ((√2 : ℝ) : ℂ)⁻¹ * ((√2 : ℝ) : ℂ)⁻¹ = 1 := by
  have h : ((√2 : ℝ) : ℂ) * ((√2 : ℝ) : ℂ) = 2 := by
    rw [← ofReal_mul, Real.mul_self_sqrt (by norm_num)]; norm_num
  rw [mul_assoc, ← mul_inv, h]; norm_num

/-- The constant of the first row: `κ₊ = −2·c_{½}·c(1/x)·e^{−πi/(8x)}`. -/
lemma n27_t64_C1 (hx : x.im < 0) :
    n27_kapP x = -2 * n27_ca x (1 / 2) * n21_c x⁻¹ * cexp (-(π * I * (1 / 2) ^ 2 * x⁻¹ / 2)) := by
  have hx0 : x ≠ 0 := fun h ↦ by simp [h] at hx
  have hI : I * cexp (-(π * I * (1 / 2))) = 1 := by
    rw [show π * I * (1 / 2) = π * I / 2 by ring, n27_t64_exp_neg_half]; ring_nf; rw [I_sq]; ring
  have hE : n27_Qp x (5 / 24) * n27_Pp x (-(1 / 6)) = n27_Qp x (1 / 6) * n27_Pp x (1 / 24) *
      qOf (-x⁻¹ / 24) * qOf (-1 / x⁻¹ / 24) * cexp (-(π * I * (1 / 2) ^ 2 * x⁻¹ / 2)) := by
    simp only [n27_Qp, n27_Pp, qOf, ← Complex.exp_add]
    congr 1
    field_simp
    ring
  rw [n27_kapP, n27_t64_root hx, n27_ca, n27_P0, n27_b, n21_c, div_inv_eq_mul]
  linear_combination (-(cexp (-(π * I / 4)) * z9_b x⁻¹)) * hE +
    (cexp (-(π * I / 4)) * z9_b x⁻¹ * (n27_Qp x (1 / 6) * n27_Pp x (1 / 24) *
      qOf (-x⁻¹ / 24) * qOf (-1 / x⁻¹ / 24) * cexp (-(π * I * (1 / 2) ^ 2 * x⁻¹ / 2)))) *
      (2 * ((√2 : ℝ) : ℂ)⁻¹ * ((√2 : ℝ) : ℂ)⁻¹) * hI +
    (cexp (-(π * I / 4)) * z9_b x⁻¹ * (n27_Qp x (1 / 6) * n27_Pp x (1 / 24) *
      qOf (-x⁻¹ / 24) * qOf (-1 / x⁻¹ / 24) * cexp (-(π * I * (1 / 2) ^ 2 * x⁻¹ / 2)))) *
      n27_t64_sqrt2

/-- The constant of the second row: `−2·c_{½+x}·c(1/x)·e^{−πi(x−½)²/(2x)} = i·Q^{3/4}·κ₊`. -/
lemma n27_t64_C2 (hx : x.im < 0) :
    -2 * n27_ca x (1 / 2 + x) * n21_c x⁻¹ * cexp (-(π * I * (1 / 2 + x - 1) ^ 2 * x⁻¹ / 2)) =
      n27_kapP x * (I * n27_Qp x (3 / 4)) := by
  have hx0 : x ≠ 0 := fun h ↦ by simp [h] at hx
  have hE : cexp (-(π * I * (1 / 2 + x))) * cexp (-(π * I * (1 / 2 + x - 1) ^ 2 * x⁻¹ / 2)) =
      cexp (-(π * I * (1 / 2))) * cexp (-(π * I * (1 / 2) ^ 2 * x⁻¹ / 2)) *
        (I * n27_Qp x (3 / 4)) := by
    have hI' : I * n27_Qp x (3 / 4) = cexp (π * I / 2 + -(2 * π * I * (3 / 4) * x)) := by
      rw [Complex.exp_add, n27_t64_exp_half, n27_Qp]
    rw [hI']
    simp only [← Complex.exp_add]
    congr 1
    field_simp
    ring
  rw [n27_t64_C1 hx, n27_ca, n27_ca]
  linear_combination (-2 * I * n27_P0 x * n21_c x⁻¹) * hE

lemma n27_t64_C3 (hx : x.im < 0) :
    cexp (-(π * I * (1 / 2 + x) ^ 2 * x⁻¹ / 2)) =
      -cexp (-(π * I * (1 / 2 + x - 1) ^ 2 * x⁻¹ / 2)) := by
  have hx0 : x ≠ 0 := fun h ↦ by simp [h] at hx
  rw [show -(π * I * (1 / 2 + x) ^ 2 * x⁻¹ / 2) = -(π * I * (1 / 2 + x - 1) ^ 2 * x⁻¹ / 2) - π * I
    by field_simp; ring, Complex.exp_sub, Complex.exp_pi_mul_I]
  ring

lemma n27_t64_C4 (x : ℂ) : n27_Qp x (-(1 / 4)) * n27_Qp x (1 / 4) = 1 := by
  rw [n27_Qp, n27_Qp, ← Complex.exp_add, ← Complex.exp_zero]; congr 1; ring

lemma n27_t64_C5 (x : ℂ) : n27_Qp x (3 / 4) = n27_Qp x (-(1 / 4)) * n27_Q x := by
  rw [n27_Qp, n27_Qp, n27_Q, ← Complex.exp_add]; congr 1; ring

/-- **Theorem 64** of v73 (Observation E of v72). For `Im x < 0`:
`ℳ(x)·V₊(−P) = κ₊·U₊(Q)` and `ℳ(x)·V₋(−P) = κ₋·U₋(Q)`, with `κ₊ = −(ix)^{−1/2}Q^{5/24}P^{−1/6}`
and `κ₋ = i·Q^{−1/4}·κ₊`.

Scope: `ℳ` is `n27_calM x` (v72 §1: `c_a = i·P₀·e^{−πia}`, `P₀ = 2^{−1/2}b^{−1}Q^{1/6}P^{1/24}`,
`b = √x`), `V_±(−P)` are `n20_Vp (−P)`, `n20_Vm (−P)`, `U_±(Q)` are the series `T5.cUp Q`,
`T5.cUm Q` (`U₊ = (h_e, −Q^{3/4}h′_o)`, `U₋ = (Q^{1/4}h_o, Q·h′_e)`), `κ_±` are `n27_kapP`,
`n27_kapM` with the principal power `(ix)^{−1/2}`. The state integrals below the axis are the
integrals along the line `b·L*` of v55, at the modulus `1/x` (`n27_I x 0 = N21.n21_Il x⁻¹ 0`),
which is Proposition Q (ii) of v30 built into the definition. The proof is not the matrix
factorisation of v73 (Theorem 20 of v30): the four entries of `ℳ` are evaluated by Theorem C of
v12 at the modulus `1/x`, the series in `P` combine by Lemma W of v30 in the base `P`, the
series in `Q` are the even and odd parts of `H_Q` at `±iQ^{1/2}`, `±i`.
[formalises: v73 Theorem 64] -/
theorem n27_theorem64 {x : ℂ} (hx : x.im < 0) :
    n27_calM x (n20_Vp (-n27_P x)) = n27_kapP x • T5.cUp (n27_Q x) ∧
    n27_calM x (n20_Vm (-n27_P x)) = n27_kapM x • T5.cUm (n27_Q x) := by
  have hX := n27_t64_inv_im hx
  have hPe : n27_P x = cexp (π * I * x⁻¹) := by rw [n27_P, div_eq_mul_inv]
  have hP0 : n27_P x ≠ 0 := Complex.exp_ne_zero _
  have hPn : ‖n27_P x‖ < 1 := by
    rw [hPe, show π * I * x⁻¹ = 2 * π * I * (x⁻¹ / 2) by ring]
    exact norm_qOf_lt_one (by rw [Complex.div_ofNat_im]; positivity)
  have W := n20_hh_wronskian hPn (1 / n27_P x)
  rw [show -(1 / n27_P x) * n27_P x = -1 by field_simp, show 1 / n27_P x * n27_P x = 1 by
    field_simp, ← neg_div] at W
  have hA1 : n20_A1 (-n27_P x) = n20_hh (n27_P x) (-1) := by rw [n20_A1_eq_hh, neg_neg]
  have hB1 : n20_B1 (-n27_P x) = n20_hh (n27_P x) 1 := by rw [n20_B1_eq_hh, neg_neg]
  have hA0 : n20_A0 (-n27_P x) = n20_hh (n27_P x) (-1 / n27_P x) := by
    rw [n20_A0_eq_hh (neg_ne_zero.2 hP0), neg_neg, one_div_neg_eq_neg_one_div, neg_div]
  have hB0 : n20_B0 (-n27_P x) = n20_hh (n27_P x) (1 / n27_P x) := by
    rw [n20_B0_eq_hh (neg_ne_zero.2 hP0), neg_neg, neg_div_neg_eq]
  have E := n27_t64_entries hx
  dsimp only at E
  rw [← hPe] at E
  obtain ⟨E1, E2, E3, E4⟩ := E
  obtain ⟨F1, F2, F3, F4⟩ := n27_t64_frameQ hx
  have C1 := n27_t64_C1 hx
  have C2 := n27_t64_C2 hx
  have C3 := n27_t64_C3 hx
  have C4 := n27_t64_C4 x
  have C5 := n27_t64_C5 x
  rw [show ((1 : ℂ) / 2 - 1) ^ 2 = (1 / 2) ^ 2 by norm_num] at E1
  rw [C3] at E4
  have hPi : (n27_P x)⁻¹ * n27_P x = 1 := inv_mul_cancel₀ hP0
  refine ⟨Prod.ext ?_ ?_, Prod.ext ?_ ?_⟩ <;>
    simp only [n27_calM, n27_lin_apply, n20_Vp, n20_Vm, Prod.smul_fst, Prod.smul_snd, smul_eq_mul,
      hA1, hB1, hA0, hB0, E1, E2, E3, E4, F1, F2, F3, F4, n27_kapM]
  all_goals
    set a1 := n20_hh (n27_P x) (-1)
    set b1 := n20_hh (n27_P x) 1
    set a0 := n20_hh (n27_P x) (-1 / n27_P x)
    set b0 := n20_hh (n27_P x) (1 / n27_P x)
    set Hy := n21_H (-x) (I * cexp (-(π * I * x)))
    set Hmy := n21_H (-x) (-(I * cexp (-(π * I * x))))
    set HI := n21_H (-x) I
    set HmI := n21_H (-x) (-I)
    set c := n21_c x⁻¹
    set e1 := cexp (-(π * I * (1 / 2) ^ 2 * x⁻¹ / 2))
    set e2 := cexp (-(π * I * (1 / 2 + x - 1) ^ 2 * x⁻¹ / 2))
    set ca := n27_ca x (1 / 2)
    set cb := n27_ca x (1 / 2 + x)
    set k := n27_kapP x
  · linear_combination (-(ca * c * e1 * (Hy + Hmy) / 2)) * W - (Hy + Hmy) / 2 * C1 -
      (ca * (c * e1 * ((b1 + a1) / 2 * Hmy + (b1 - a1) / 2 * Hy)) * a0) * hPi
  · linear_combination (-(cb * c * e2 * (HI - HmI) / 2)) * W + (HI - HmI) / 2 * C2 -
      (cb * (c * -e2 * ((b1 + a1) / 2 * HmI - (b1 - a1) / 2 * HI)) * a0) * hPi
  · linear_combination (ca * c * e1 * (Hmy - Hy) / 2) * W - (Hy - Hmy) / 2 * C1 +
      k * (n27_Qp x (-(1 / 4)) * n27_Qp x (1 / 4)) * (Hy - Hmy) / 2 * I_sq -
      k * (Hy - Hmy) / 2 * C4 +
      (ca * (c * e1 * ((b1 + a1) / 2 * Hmy + (b1 - a1) / 2 * Hy)) * b0) * hPi
  · linear_combination (-(cb * c * e2 * (HI + HmI) / 2)) * W + (HI + HmI) / 2 * C2 +
      k * I * (HI + HmI) / 2 * C5 +
      (cb * (c * -e2 * ((b1 + a1) / 2 * HmI - (b1 - a1) / 2 * HI)) * b0) * hPi

end MockTheta.N27
