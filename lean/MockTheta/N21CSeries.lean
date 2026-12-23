module

public import MockTheta.N21Defs
import Mathlib.Tactic

/-!
# v12 Theorem C, the series side: `D(u)` as a bilinear combination of `H`

Notation of `MockTheta.N21Defs`. `H(y; q) = Σ y^m q^{m²/4}/(q; q)_m` (`n21_H`) is the series
`ω(y; q)` of v118 (`MockTheta.V118C.cωq` at `r = q^{1/4}`). The double series `D(u)` (`n21_D`)
has the terms `(−1)^{kn}·a_k·c_n` with `a_k = ζ^k q^{k²/4}/(q; q)_k`, `ζ = e^{πiub}`, and
`c_n = (−ζ̃p)ⁿ q̃^{n²/4}/(q̃; q̃)_n`, `ζ̃ = e^{πiu/b}`; it converges absolutely, and splitting
`(−1)^{kn}` by the parity of `n` gives

  `D(u) = H_e(ζ; q)·H(−ζ̃p; q̃) + H_o(ζ; q)·H(ζ̃p; q̃)` (`n21_D_eq_H`),

the form of `D` in v18 Theorem Z.
-/

@[expose] public section

open Complex Filter Topology
open scoped QTheory Real

noncomputable section

namespace MockTheta.N21

open MockTheta.Z9 MockTheta.Z7 MockTheta.V118C QSeries.Modular

variable {x : ℂ}

/-- `Q̃^{1/4} = e^{−πi/(2x)}` is `Q^{1/4}` at `−1/x`. -/
lemma n21_c_crt_eq (x : ℂ) : crt x = z7_r (-1 / x) := by
  rw [crt, z7_r]; congr 1; ring

/-- The terms of `H(y; q)` are those of `ω(y; q)`, `r = q^{1/4}`. -/
lemma n21_c_H_term (x y : ℂ) (m : ℕ) :
    y ^ m * qOf (m ^ 2 * x / 4) / (qOf x; qOf x)_m =
      z7_r x ^ (m ^ 2) * y ^ m / (z7_r x ^ 4; z7_r x ^ 4)_m := by
  have e1 : z7_r x ^ 4 = qOf x := z9_r_pow_four x
  have e2 : z7_r x ^ (m ^ 2) = qOf (m ^ 2 * x / 4) := by
    rw [z7_r, qOf, ← Complex.exp_nat_mul]; congr 1; push_cast; ring
  rw [e1, e2]; ring

/-- `H(y; q) = ω(y; q)` (`cωq` at `r = q^{1/4}`). -/
lemma n21_c_H_eq (x y : ℂ) : n21_H x y = cωq (z7_r x) y := by
  unfold n21_H cωq; congr 1; ext m; exact n21_c_H_term x y m

/-- The series `H(y; q)` converges. -/
lemma n21_c_hasSum_H (hx : 0 < x.im) (y : ℂ) :
    HasSum (fun m : ℕ ↦ y ^ m * qOf (m ^ 2 * x / 4) / (qOf x; qOf x)_m) (n21_H x y) := by
  rw [n21_c_H_eq]
  simpa only [n21_c_H_term] using
    hasSum_cωq (r := z7_r x) (exp_ne_zero _) (z9_norm_r_lt_one hx) y

/-- The term `(k, n)` of `D(u)` is `(−1)^{kn}·a_k·c_n`. -/
lemma n21_c_Dterm_eq (hx : 0 < x.im) (u : ℂ) (k n : ℕ) :
    n21_Dterm x u k n = (-1) ^ (k * n) *
      (cexp (π * I * u * z9_b x) ^ k * qOf (k ^ 2 * x / 4) / (qOf x; qOf x)_k) *
      ((-(n21_p x * cexp (π * I * u / z9_b x))) ^ n * qOf (n ^ 2 * (-1 / x) / 4) /
        (qOf (-1 / x); qOf (-1 / x))_n) := by
  have hx0 := z9_ne_zero hx
  have hb := z9_b_ne_zero hx
  have e1 : cexp (π * I * u * (k * z9_b x + n / z9_b x)) =
      cexp (π * I * u * z9_b x) ^ k * cexp (π * I * u / z9_b x) ^ n := by
    rw [← Complex.exp_nat_mul, ← Complex.exp_nat_mul, ← Complex.exp_add]; congr 1; ring
  have e2 : qOf ((n ^ 2 / 2 + n) * (-1 / x) / 2) =
      n21_p x ^ n * qOf (n ^ 2 * (-1 / x) / 4) := by
    rw [n21_p, qOf, qOf, qOf, ← Complex.exp_nat_mul, ← Complex.exp_add]; congr 1; ring
  rw [n21_Dterm, e1, e2, pow_add, neg_pow (n21_p x * cexp (π * I * u / z9_b x)), mul_pow]
  ring

/-- **The series `D(u)` of v12** converges absolutely, and
`D(u) = H_e(ζ; q)·H(−ζ̃p; q̃) + H_o(ζ; q)·H(ζ̃p; q̃)`, `ζ = e^{πiub}`, `ζ̃ = e^{πiu/b}`
(the form of `D` in v18 Theorem Z).

Scope: `Im x > 0`, every `u ∈ ℂ`; `b = x^{1/2}` principal, `q = e(x)`, `q̃ = p² = e(−1/x)`,
`H(·; q̃)` is `n21_H (-1 / x)`. `Summable` over `ℕ × ℕ` in `ℂ` is absolute convergence. -/
theorem n21_D_eq_H {x : ℂ} (hx : 0 < x.im) (u : ℂ) :
    Summable (fun kn : ℕ × ℕ ↦ n21_Dterm x u kn.1 kn.2) ∧
    n21_D x u = n21_He x (cexp (π * I * u * z9_b x)) *
        n21_H (-1 / x) (-(n21_p x * cexp (π * I * u / z9_b x))) +
      n21_Ho x (cexp (π * I * u * z9_b x)) *
        n21_H (-1 / x) (n21_p x * cexp (π * I * u / z9_b x)) := by
  have hx' := z9_im_neg_inv hx
  set ζ := cexp (π * I * u * z9_b x) with hζ
  set Yt := -(n21_p x * cexp (π * I * u / z9_b x)) with hYt
  set a : ℕ → ℂ := fun k ↦ ζ ^ k * qOf (k ^ 2 * x / 4) / (qOf x; qOf x)_k with ha_def
  set c : ℕ → ℂ := fun n ↦ Yt ^ n * qOf (n ^ 2 * (-1 / x) / 4) /
    (qOf (-1 / x); qOf (-1 / x))_n with hc_def
  have ha : HasSum a (n21_H x ζ) := n21_c_hasSum_H hx ζ
  have ha' : HasSum (fun k ↦ (-1) ^ k * a k) (n21_H x (-ζ)) := by
    convert n21_c_hasSum_H hx (-ζ) using 1
    ext k; simp only [ha_def]; rw [neg_pow ζ]; ring
  have hc : HasSum c (n21_H (-1 / x) Yt) := n21_c_hasSum_H hx' Yt
  have hc' : HasSum (fun n ↦ (-1) ^ n * c n) (n21_H (-1 / x) (-Yt)) := by
    convert n21_c_hasSum_H hx' (-Yt) using 1
    ext n; simp only [hc_def]; rw [neg_pow Yt]; ring
  have hcp : HasSum (fun n ↦ (1 + (-1) ^ n) / 2 * c n)
      ((n21_H (-1 / x) Yt + n21_H (-1 / x) (-Yt)) / 2) := by
    convert (hc.add hc').div_const 2 using 1
    ext n; ring
  have hcm : HasSum (fun n ↦ (1 - (-1) ^ n) / 2 * c n)
      ((n21_H (-1 / x) Yt - n21_H (-1 / x) (-Yt)) / 2) := by
    convert (hc.sub hc').div_const 2 using 1
    ext n; ring
  have hterm : ∀ kn : ℕ × ℕ, n21_Dterm x u kn.1 kn.2 =
      a kn.1 * ((1 + (-1) ^ kn.2) / 2 * c kn.2) +
        (-1) ^ kn.1 * a kn.1 * ((1 - (-1) ^ kn.2) / 2 * c kn.2) := fun kn ↦ by
    rw [n21_c_Dterm_eq hx, z9_neg_one_pow_mul]; ring
  have hnn : Summable fun kn : ℕ × ℕ ↦ ‖a kn.1‖ * ‖c kn.2‖ :=
    ha.summable.norm.mul_of_nonneg hc.summable.norm (fun _ ↦ norm_nonneg _)
      (fun _ ↦ norm_nonneg _)
  have hs1 : Summable fun kn : ℕ × ℕ ↦ a kn.1 * ((1 + (-1) ^ kn.2) / 2 * c kn.2) := by
    refine Summable.of_norm_bounded hnn fun kn ↦ ?_
    rw [norm_mul, norm_mul]
    refine mul_le_mul_of_nonneg_left (mul_le_of_le_one_left (norm_nonneg _) ?_) (norm_nonneg _)
    rcases Nat.even_or_odd kn.2 with h | h <;> rw [h.neg_one_pow] <;> norm_num
  have hs2 : Summable fun kn : ℕ × ℕ ↦
      (-1) ^ kn.1 * a kn.1 * ((1 - (-1) ^ kn.2) / 2 * c kn.2) := by
    refine Summable.of_norm_bounded hnn fun kn ↦ ?_
    rw [norm_mul, norm_mul, norm_mul, norm_pow, norm_neg, norm_one, one_pow, one_mul]
    refine mul_le_mul_of_nonneg_left (mul_le_of_le_one_left (norm_nonneg _) ?_) (norm_nonneg _)
    rcases Nat.even_or_odd kn.2 with h | h <;> rw [h.neg_one_pow] <;> norm_num
  have hsum := (ha.mul hcp hs1).add (ha'.mul hcm hs2)
  simp only [← hterm] at hsum
  refine ⟨hsum.summable, ?_⟩
  rw [n21_D, hsum.tsum_eq, n21_He, n21_Ho, hYt, neg_neg]
  ring

end MockTheta.N21
