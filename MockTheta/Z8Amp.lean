module

public import MockTheta.Z8P300d
public import MockTheta.Z2Cor99
import Mathlib.Tactic

/-!
# v231 Theorem 241 at `z = 1`: the amplitude at the saddle

At `X* = log φ` (`Y = e^{−X*/m} = y = φ^{−1/m}`): `Σ_{r<m} 𝔞_r(X*) = 𝔤(y)·A` with
`𝔤(y) = y^{1/2}Π_ρ((1 + ζ^ρy)/(1 + ζ^ρ))^{ρ/m − ½}` (`zf_g`, principal powers) and
`A = Σ_r ζ^{r(r+1)/2}Π_{k=1}^{r} y(1 + ζ^ky)` (`zf_Wc m ζ 1 y 0`). The logarithms combine because
`1 + ζ^ρy` and `1 + ζ^ρ` have positive real part (`m` odd, `0 < y < 1`).
-/

@[expose] public section

open Complex Finset
open scoped Real

noncomputable section

namespace MockTheta.Z8

open MockTheta.Z2

/-- `log(a/b) = log a − log b` for `Re a, Re b > 0`. -/
lemma z8_log_div {a b : ℂ} (ha : 0 < a.re) (hb : 0 < b.re) :
    Complex.log (a / b) = Complex.log a - Complex.log b := by
  have ha0 : a ≠ 0 := fun h ↦ by simp [h] at ha
  have hb0 : b ≠ 0 := fun h ↦ by simp [h] at hb
  have h1 := abs_arg_lt_pi_div_two_iff.2 (Or.inl ha)
  have h2 := abs_arg_lt_pi_div_two_iff.2 (Or.inl hb)
  have hbπ : b.arg ≠ π := fun h ↦ by
    rw [h, abs_of_pos Real.pi_pos] at h2; linarith [Real.pi_pos]
  rw [div_eq_mul_inv, log_mul ha0 (inv_ne_zero hb0), log_inv b hbπ, sub_eq_add_neg]
  rw [arg_inv, ite_eq_right hbπ]
  rw [abs_lt] at h1 h2
  constructor <;> linarith [h1.1, h1.2, h2.1, h2.2]

lemma z8_tri_succ (r : ℕ) : (r + 1) * (r + 1 + 1) / 2 = r * (r + 1) / 2 + (r + 1) := by
  obtain ⟨a, ha⟩ := Nat.even_mul_succ_self r
  have : (r + 1) * (r + 1 + 1) = r * (r + 1) + 2 * (r + 1) := by ring
  rw [this, ha]; omega

/-- `c_r = Π_{k=1}^{r} y ζ^k(1 + ζ^k y) = y^r ζ^{r(r+1)/2}Π_{ρ<r}(1 + ζ^{ρ+1}y)`. -/
lemma z8_cc_eq (ζ y : ℂ) (r : ℕ) :
    zf_cc ζ 1 y r = y ^ r * ζ ^ (r * (r + 1) / 2) * ∏ ρ ∈ range r, (1 + ζ ^ (ρ + 1) * y) := by
  induction r with
  | zero => simp [zf_cc]
  | succ r ih =>
    rw [zf_cc, ih, prod_range_succ, z8_tri_succ, pow_add, pow_succ]
    ring

/-- `y = e^{−X*/m}` for the positive `y` with `y^m = 1/φ`. -/
lemma z8_y_eq {m : ℕ} (hm : 0 < m) {y : ℝ} (hy0 : 0 < y) (hy : y ^ m = zf_wφ) :
    y = Real.exp (-z8_Xs / m) := by
  have hm' : (m : ℝ) ≠ 0 := by exact_mod_cast hm.ne'
  have hw : zf_wφ = Real.goldenRatio⁻¹ := by
    rw [Real.inv_goldenRatio, zf_wφ, Real.goldenConj]; ring
  refine (pow_left_inj₀ hy0.le (Real.exp_pos _).le hm.ne').1 ?_
  rw [hy, ← Real.exp_nat_mul, show (m : ℝ) * (-z8_Xs / m) = -z8_Xs by field_simp,
    z8_exp_neg_Xs, hw]

/-- The amplitude at the saddle: `𝔞_r(X*) = 𝔤(y)·c_r`. -/
theorem z8_a_Xs {m : ℕ} (hodd : Odd m) {ζ : ℂ} (hζ : IsPrimitiveRoot ζ m) {y : ℝ}
    (hy0 : 0 < y) (hy : y ^ m = zf_wφ) {r : ℕ} (hr : r < m) :
    z8_a m ζ r z8_Xs = zf_g m ζ y * zf_cc ζ 1 y r := by
  have hm := hodd.pos
  have hm' : (m : ℝ) ≠ 0 := by exact_mod_cast hm.ne'
  have hmc : (m : ℂ) ≠ 0 := by exact_mod_cast hm.ne'
  have hζ1 : ‖ζ‖ = 1 := hζ.norm'_eq_one hm.ne'
  have hye := z8_y_eq hm hy0 hy
  have hy1 : y < 1 := by
    rw [hye, Real.exp_lt_one_iff, neg_div]
    have := z8_Xs_bounds.1
    have : 0 < z8_Xs / m := by positivity
    linarith
  have hY : cexp (-(z8_Xs : ℂ) / m) = (y : ℂ) := by
    rw [hye, Complex.ofReal_exp]; push_cast; rfl
  have hlogy : Complex.log (y : ℂ) = ((-z8_Xs / m : ℝ) : ℂ) := by
    rw [← Complex.ofReal_log hy0.le, hye, Real.log_exp]
  have hyc : (y : ℂ) ≠ 0 := by exact_mod_cast hy0.ne'
  -- real parts
  have hre1 : ∀ k : ℕ, 0 < (1 + ζ ^ k * (y : ℂ)).re := fun k ↦ by
    have h := Complex.abs_re_le_norm (ζ ^ k * (y : ℂ))
    rw [norm_mul, norm_pow, hζ1, one_pow, one_mul, Complex.norm_real,
      Real.norm_of_nonneg hy0.le, abs_le] at h
    simp only [add_re, one_re]; linarith [h.1]
  have hre2 : ∀ k : ℕ, 0 < (1 + ζ ^ k).re := fun k ↦ by
    have hne := zf_one_add_root_ne hζ hodd k
    have h := Complex.abs_re_le_norm (ζ ^ k)
    rw [norm_pow, hζ1, one_pow, abs_le] at h
    simp only [add_re, one_re]
    rcases h.1.lt_or_eq with h1 | h1
    · linarith
    · exfalso; apply hne
      have him : (ζ ^ k).im = 0 := by
        have := Complex.sq_norm (ζ ^ k)
        rw [norm_pow, hζ1, one_pow, Complex.normSq_apply, ← h1] at this
        nlinarith [sq_nonneg (ζ ^ k).im]
      apply Complex.ext <;> simp [← h1, him]
  -- the exponent
  set c : ℕ → ℝ := fun ρ ↦ ((ρ + 1 : ℕ) : ℝ) / m - 1 / 2 with hc
  have hB : z8_B m ζ r z8_Xs = (((1 / 2 : ℝ) : ℂ) * Complex.log y + r * Complex.log y) +
      ∑ ρ ∈ range m, Complex.log ((1 + ζ ^ (ρ + 1) * y) / (1 + ζ ^ (ρ + 1))) * (c ρ : ℂ) +
      ∑ ρ ∈ range r, Complex.log (1 + ζ ^ (ρ + 1) * y) := by
    have hlx : ∀ ρ : ℕ, z8_l m ζ (ρ + 1) z8_Xs = Complex.log (1 + ζ ^ (ρ + 1) * y) := fun ρ ↦ by
      rw [z8_l, hY]
    have hl0 : ∀ ρ : ℕ, z8_l m ζ (ρ + 1) 0 = Complex.log (1 + ζ ^ (ρ + 1)) := fun ρ ↦ by
      simp [z8_l]
    have hsplit : ∑ ρ ∈ range m, ((z8_th m r (ρ + 1) / m - 1 / 2 : ℝ) : ℂ) *
        z8_l m ζ (ρ + 1) z8_Xs = ∑ ρ ∈ range m, (c ρ : ℂ) * Complex.log (1 + ζ ^ (ρ + 1) * y) +
        ∑ ρ ∈ range r, Complex.log (1 + ζ ^ (ρ + 1) * y) := by
      have hmr : m = r + (m - r) := by omega
      have e1 : ∀ ρ, ((z8_th m r (ρ + 1) / m - 1 / 2 : ℝ) : ℂ) =
          (c ρ : ℂ) + (if ρ < r then 1 else 0) := fun ρ ↦ by
        simp only [hc, z8_th, z8_eps]
        split_ifs with h1 h2 h2 <;> first | omega | (push_cast; field_simp; ring)
      simp_rw [hlx, e1, add_mul, sum_add_distrib]
      congr 1
      have hs : ∀ g : ℕ → ℂ, ∑ ρ ∈ range m, g ρ =
          ∑ ρ ∈ range r, g ρ + ∑ i ∈ range (m - r), g (r + i) := fun g ↦ by
        rw [← sum_range_add, ← hmr]
      rw [hs]
      have h1 : ∑ ρ ∈ range r, ((if ρ < r then 1 else 0 : ℂ)) *
          Complex.log (1 + ζ ^ (ρ + 1) * y) = ∑ ρ ∈ range r, Complex.log (1 + ζ ^ (ρ + 1) * y) :=
        sum_congr rfl fun ρ hρ ↦ by simp [mem_range.1 hρ]
      have h2 : ∑ i ∈ range (m - r), ((if r + i < r then 1 else 0 : ℂ)) *
          Complex.log (1 + ζ ^ (r + i + 1) * y) = 0 := sum_eq_zero fun i _ ↦ by simp
      rw [h1, h2, add_zero]
    rw [z8_B, hsplit]
    simp_rw [hl0]
    have hq : ∀ ρ ∈ range m, Complex.log ((1 + ζ ^ (ρ + 1) * y) / (1 + ζ ^ (ρ + 1))) * (c ρ : ℂ) =
        (c ρ : ℂ) * Complex.log (1 + ζ ^ (ρ + 1) * y) -
          (c ρ : ℂ) * Complex.log (1 + ζ ^ (ρ + 1)) := fun ρ _ ↦ by
      rw [z8_log_div (hre1 _) (hre2 _)]; ring
    rw [sum_congr rfl hq, sum_sub_distrib, hlogy]
    have key : ((-((r : ℝ) + 1 / 2) / m : ℝ) : ℂ) * (z8_Xs : ℂ) =
        ((1 / 2 : ℝ) : ℂ) * ((-z8_Xs / m : ℝ) : ℂ) + (r : ℂ) * ((-z8_Xs / m : ℝ) : ℂ) := by
      push_cast; field_simp; ring
    rw [key]; ring
  rw [z8_a, hB, Complex.exp_add, Complex.exp_add, Complex.exp_add, Complex.exp_sum,
    Complex.exp_sum, z8_cc_eq, zf_g]
  have e1 : cexp (((1 / 2 : ℝ) : ℂ) * Complex.log y) = (y : ℂ) ^ ((1 / 2 : ℝ) : ℂ) := by
    rw [cpow_def_of_ne_zero hyc, mul_comm]
  have e2 : cexp ((r : ℂ) * Complex.log y) = (y : ℂ) ^ r := by
    rw [Complex.exp_nat_mul, Complex.exp_log hyc]
  have e3 : ∀ ρ ∈ range m, cexp (Complex.log ((1 + ζ ^ (ρ + 1) * y) / (1 + ζ ^ (ρ + 1))) *
      (c ρ : ℂ)) = ((1 + ζ ^ (ρ + 1) * y) / (1 + ζ ^ (ρ + 1))) ^ (((((ρ + 1 : ℕ) : ℝ) / m -
        1 / 2 : ℝ)) : ℂ) := fun ρ _ ↦ by
    have hne : (1 + ζ ^ (ρ + 1) * y) / (1 + ζ ^ (ρ + 1)) ≠ 0 :=
      div_ne_zero (fun h ↦ by have := hre1 (ρ + 1); rw [h] at this; simp at this)
        (fun h ↦ by have := hre2 (ρ + 1); rw [h] at this; simp at this)
    rw [cpow_def_of_ne_zero hne]
  have e4 : ∀ ρ ∈ range r, cexp (Complex.log (1 + ζ ^ (ρ + 1) * y)) = 1 + ζ ^ (ρ + 1) * y :=
    fun ρ _ ↦ Complex.exp_log (fun h ↦ by have := hre1 (ρ + 1); rw [h] at this; simp at this)
  rw [e1, e2, prod_congr rfl e3, prod_congr rfl e4]
  ring

/-- `Σ_{r<m} 𝔞_r(X*) = 𝔤(y)·A`. -/
theorem z8_sum_a_Xs {m : ℕ} (hodd : Odd m) {ζ : ℂ} (hζ : IsPrimitiveRoot ζ m) {y : ℝ}
    (hy0 : 0 < y) (hy : y ^ m = zf_wφ) :
    ∑ r ∈ range m, z8_a m ζ r z8_Xs = zf_g m ζ y * zf_Wc m ζ 1 y 0 := by
  rw [zf_Wc, mul_sum]
  refine sum_congr rfl fun r hr ↦ ?_
  rw [z8_a_Xs hodd hζ hy0 hy (mem_range.1 hr)]
  simp

end MockTheta.Z8
