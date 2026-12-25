module

public import MockTheta.Z10Saddle
import Mathlib.Tactic

/-!
# v231 Theorem 241: the amplitude at a complex saddle

`z10_a_eq`: for `Re X > 0`, `|Im X| < π` and `Y = e^{−X/m}`,
`𝔞_r(X) = 𝔤(Y)·Y^r ζ^{r(r+1)/2}Π_{ρ<r}(1 + ζ^{ρ+1}Y)` (as `z8_a_Xs` at `X = log φ`), and
`Σ_r z^r 𝔞_r(X) = 𝔤(Y)·A(h/m; z)` with `A = zf_Wc m ζ z Y 0` (`z10_sum_a`).
-/

@[expose] public section

open Complex Finset
open scoped Real

noncomputable section

namespace MockTheta.Z10

open MockTheta.Z2 MockTheta.Z8

/-- `c_r = Π_{k=1}^{r} zyζ^k(1 + ζ^k y) = (zy)^r ζ^{r(r+1)/2}Π_{ρ<r}(1 + ζ^{ρ+1}y)`. -/
lemma z10_cc_eq (ζ z y : ℂ) (r : ℕ) :
    zf_cc ζ z y r = z ^ r * (y ^ r * ζ ^ (r * (r + 1) / 2) *
      ∏ ρ ∈ range r, (1 + ζ ^ (ρ + 1) * y)) := by
  induction r with
  | zero => simp [zf_cc]
  | succ r ih =>
    rw [zf_cc, ih, prod_range_succ, z8_tri_succ, pow_add, pow_succ, pow_succ, pow_succ]
    ring

/-- The amplitude at a point `X` with `Re X > 0`, `|Im X| < π`:
`𝔞_r(X) = 𝔤(Y)·Y^r ζ^{r(r+1)/2} Π_{ρ<r}(1 + ζ^{ρ+1}Y)`, `Y = e^{−X/m}`. -/
theorem z10_a_eq {m : ℕ} (hodd : Odd m) {ζ : ℂ} (hζ : IsPrimitiveRoot ζ m) {X : ℂ}
    (hX : 0 < X.re) (hXi : |X.im| < π) {r : ℕ} (hr : r < m) :
    z8_a m ζ r X = zf_g m ζ (cexp (-X / m)) * ((cexp (-X / m)) ^ r * ζ ^ (r * (r + 1) / 2) *
      ∏ ρ ∈ range r, (1 + ζ ^ (ρ + 1) * cexp (-X / m))) := by
  have hm := hodd.pos
  have hm' : (0 : ℝ) < m := by exact_mod_cast hm
  have hmc : (m : ℂ) ≠ 0 := by exact_mod_cast hm.ne'
  have hζ1 : ‖ζ‖ = 1 := hζ.norm'_eq_one hm.ne'
  set y := cexp (-X / m) with hyd
  have hyn : ‖y‖ < 1 := by
    rw [hyd, Complex.norm_exp, Real.exp_lt_one_iff]
    have : (-X / (m : ℂ)).re = -(X.re / m) := by
      rw [show (m : ℂ) = ((m : ℝ) : ℂ) by norm_cast, div_ofReal_re]; simp [neg_div]
    rw [this, neg_lt_zero]; positivity
  have hlogy : Complex.log y = -X / m := by
    have him : (-X / (m : ℂ)).im = -(X.im / m) := by
      rw [show (m : ℂ) = ((m : ℝ) : ℂ) by norm_cast, div_ofReal_im]; simp [neg_div]
    have h1 : |X.im / m| < π := by
      rw [abs_div, abs_of_pos hm']
      rw [div_lt_iff₀ hm']
      have : (1 : ℝ) ≤ m := by exact_mod_cast hm
      nlinarith [abs_nonneg X.im, Real.pi_pos]
    rw [hyd]
    refine Complex.log_exp ?_ ?_ <;> rw [him] <;> linarith [abs_lt.1 h1]
  have hyc : y ≠ 0 := Complex.exp_ne_zero _
  -- real parts
  have hre1 : ∀ k : ℕ, 0 < (1 + ζ ^ k * y).re := fun k ↦ by
    have h := Complex.abs_re_le_norm (ζ ^ k * y)
    rw [norm_mul, norm_pow, hζ1, one_pow, one_mul, abs_le] at h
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
  have hB : z8_B m ζ r X = (((1 / 2 : ℝ) : ℂ) * Complex.log y + r * Complex.log y) +
      ∑ ρ ∈ range m, Complex.log ((1 + ζ ^ (ρ + 1) * y) / (1 + ζ ^ (ρ + 1))) * (c ρ : ℂ) +
      ∑ ρ ∈ range r, Complex.log (1 + ζ ^ (ρ + 1) * y) := by
    have hlx : ∀ ρ : ℕ, z8_l m ζ (ρ + 1) X = Complex.log (1 + ζ ^ (ρ + 1) * y) := fun ρ ↦ by
      rw [z8_l]
    have hl0 : ∀ ρ : ℕ, z8_l m ζ (ρ + 1) 0 = Complex.log (1 + ζ ^ (ρ + 1)) := fun ρ ↦ by
      simp [z8_l]
    have hsplit : ∑ ρ ∈ range m, ((z8_th m r (ρ + 1) / m - 1 / 2 : ℝ) : ℂ) *
        z8_l m ζ (ρ + 1) X = ∑ ρ ∈ range m, (c ρ : ℂ) * Complex.log (1 + ζ ^ (ρ + 1) * y) +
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
    have key : ((-((r : ℝ) + 1 / 2) / m : ℝ) : ℂ) * X =
        ((1 / 2 : ℝ) : ℂ) * (-X / m) + (r : ℂ) * (-X / m) := by
      push_cast; field_simp; ring
    rw [key]; ring
  rw [z8_a, hB, Complex.exp_add, Complex.exp_add, Complex.exp_add, Complex.exp_sum,
    Complex.exp_sum, zf_g]
  have e1 : cexp (((1 / 2 : ℝ) : ℂ) * Complex.log y) = y ^ ((1 / 2 : ℝ) : ℂ) := by
    rw [cpow_def_of_ne_zero hyc, mul_comm]
  have e2 : cexp ((r : ℂ) * Complex.log y) = y ^ r := by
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

/-- `Σ_{r<m} z^r 𝔞_r(X) = 𝔤(Y)·A(h/m; z)`, `Y = e^{−X/m}`. -/
theorem z10_sum_a {m : ℕ} (hodd : Odd m) {ζ : ℂ} (hζ : IsPrimitiveRoot ζ m) (z : ℂ) {X : ℂ}
    (hX : 0 < X.re) (hXi : |X.im| < π) :
    ∑ r ∈ range m, z ^ r * z8_a m ζ r X =
      zf_g m ζ (cexp (-X / m)) * zf_Wc m ζ z (cexp (-X / m)) 0 := by
  rw [zf_Wc, mul_sum]
  refine sum_congr rfl fun r hr ↦ ?_
  rw [z10_a_eq hodd hζ hX hXi (mem_range.1 hr), z10_cc_eq]
  simp only [zero_mul, zpow_zero, mul_one]
  ring

end MockTheta.Z10
