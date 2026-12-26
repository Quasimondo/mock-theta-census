module

public import MockTheta.N77G9Wb
import Mathlib.Tactic

/-!
# Bounds for `W(q, y; r)` at `q = e^{−t}ξ`

`|W(q, y; r)| ≤ C_W e^{t(r(r+1)/2 + Kr)}` with `K = Rm/(1 − R)` (`n77_g9_Wq_le`), and the factors
of the recursion of `W(q, y; r)/W(ξ, y; r)` are `1 + O(a t e^{ta})` (`n77_g9_ratio`).
-/

@[expose] public section

open Finset Complex
open scoped QTheory

noncomputable section

namespace MockTheta.N77

lemma n77_g9_prod_exp (t : ℝ) (r : ℕ) :
    ∏ i ∈ range r, Real.exp (t * ((i : ℝ) + 1)) = Real.exp (t * ((r : ℝ) * (r + 1) / 2)) := by
  induction r with
  | zero => simp
  | succ r ih =>
    rw [prod_range_succ, ih, ← Real.exp_add]; congr 1; push_cast; ring

lemma n77_g9_rho_pow (t : ℝ) (n : ℕ) : Real.exp (-t) ^ n = Real.exp (-(t * n)) := by
  rw [← Real.exp_nat_mul]; congr 1; ring

/-- The constant `C_W = ((1+R)/(1−R))ᵐ e^K/(1 − R)`. -/
def n77_g9_CW (R : ℝ) (m : ℕ) : ℝ :=
  ((1 + R) / (1 - R)) ^ m * Real.exp (R * m / (1 - R)) / (1 - R)

/-- **The bound for `W`**: `|W(e^{−t}ξ, y; r)| ≤ C_W e^{t(r(r+1)/2 + Kr)}`. -/
lemma n77_g9_Wq_le {m : ℕ} (hm : 0 < m) {ξ : ℂ} (hξ : ξ ^ m = 1) (hξ1 : ‖ξ‖ = 1) {y : ℂ}
    {R : ℝ} (hy : ‖y‖ ≤ R) (hR : R < 1) {t : ℝ} (ht : 0 ≤ t) (ht1 : t ≤ 1) (r : ℕ) :
    ‖n77_g9_W ((Real.exp (-t) : ℝ) * ξ) y r‖ ≤
      n77_g9_CW R m * Real.exp (t * ((r : ℝ) * (r + 1) / 2 + R * m / (1 - R) * r)) := by
  have hR0 : 0 ≤ R := (norm_nonneg _).trans hy
  have h1R : 0 < 1 - R := by linarith
  set ρ := Real.exp (-t) with hρ
  have hρ0 : 0 < ρ := Real.exp_pos _
  have hρ1 : ρ ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
  have hξ0 := n77_g9_xi_ne hξ1
  set A : ℕ → ℝ := fun n ↦ ‖1 - y / ξ ^ n * ((ρ : ℝ) : ℂ) ^ n‖ with hA
  set D : ℕ → ℝ := fun n ↦ ‖1 - y * ξ ^ n * ((ρ : ℝ) : ℂ) ^ n‖ with hD
  have hblock := n77_g9_block hm hξ hξ1 hy hR ht (r + 1)
  have hDpos : ∀ n, 0 < D n := fun n ↦ by
    refine lt_of_lt_of_le h1R (le_trans ?_ n77_g9_norm_one_sub_ge)
    rw [norm_mul, norm_mul, norm_pow, hξ1, one_pow, mul_one, norm_pow, Complex.norm_real,
      Real.norm_of_nonneg hρ0.le]
    nlinarith [pow_le_one₀ hρ0.le hρ1 (n := n), pow_nonneg hρ0.le n]
  have hA0 : 1 - R ≤ A 0 := by
    simp only [hA, pow_zero, div_one, mul_one]
    refine le_trans ?_ n77_g9_norm_one_sub_ge; linarith
  -- numerator
  have hnum : ‖∏ i ∈ range r, (1 - y / ((ρ : ℂ) * ξ) ^ (i + 1))‖ ≤
      Real.exp (t * ((r : ℝ) * (r + 1) / 2)) * ∏ i ∈ range r, A (i + 1) := by
    rw [norm_prod, ← n77_g9_prod_exp, ← prod_mul_distrib]
    refine prod_le_prod₀ (fun _ _ ↦ norm_nonneg _) fun i _ ↦ ?_
    have hs : 0 < ρ ^ (i + 1) := pow_pos hρ0 _
    have hs1 : ρ ^ (i + 1) ≤ 1 := pow_le_one₀ hρ0.le hρ1
    have ha : ‖y / ξ ^ (i + 1)‖ ≤ 1 := by
      rw [norm_div, norm_pow, hξ1, one_pow, div_one]; linarith
    have e : y / ((ρ : ℂ) * ξ) ^ (i + 1) = y / ξ ^ (i + 1) / ((ρ ^ (i + 1) : ℝ) : ℂ) := by
      push_cast; rw [mul_pow]; field_simp
    rw [e]
    refine (n77_g9_conj_ineq ha hs hs1).trans (le_of_eq ?_)
    simp only [hA]
    rw [div_eq_mul_inv, mul_comm, hρ, n77_g9_rho_pow, ← Real.exp_neg, neg_neg]
    push_cast
    congr 3
    rw [← Complex.exp_nat_mul]; congr 1; push_cast; ring
  -- denominator
  have hden : ‖((y : ℂ); (ρ : ℂ) * ξ)_(r + 1)‖ = ∏ n ∈ range (r + 1), D n := by
    rw [qPochhammer, norm_prod]
    refine prod_congr rfl fun n _ ↦ ?_
    simp only [hD]; rw [mul_pow]; ring_nf
  have hsplit : ∏ i ∈ range r, A (i + 1) = (∏ n ∈ range (r + 1), A n) / A 0 := by
    rw [prod_range_succ']; field_simp [(h1R.trans_le hA0).ne']
  have hDprod : 0 < ∏ n ∈ range (r + 1), D n := prod_pos fun n _ ↦ hDpos n
  rw [n77_g9_W, norm_div, hden, div_le_iff₀ hDprod]
  refine hnum.trans ?_
  rw [hsplit]
  have hK : 0 ≤ R * m / (1 - R) := by positivity
  have hEK : Real.exp (t * (R * m / (1 - R)) * ((r + 1 : ℕ) : ℝ)) ≤
      Real.exp (R * m / (1 - R)) * Real.exp (t * (R * m / (1 - R) * r)) := by
    rw [← Real.exp_add]; apply Real.exp_le_exp.mpr; push_cast; nlinarith
  have hb' : (∏ n ∈ range (r + 1), A n) / A 0 ≤
      ((1 + R) / (1 - R)) ^ m * (Real.exp (R * m / (1 - R)) *
        Real.exp (t * (R * m / (1 - R) * r))) * (∏ n ∈ range (r + 1), D n) / (1 - R) := by
    rw [div_le_div_iff₀ (h1R.trans_le hA0) h1R]
    have hC : 0 ≤ ((1 + R) / (1 - R)) ^ m := by positivity
    calc (∏ n ∈ range (r + 1), A n) * (1 - R) ≤
        (((1 + R) / (1 - R)) ^ m * Real.exp (t * (R * m / (1 - R)) * ((r + 1 : ℕ) : ℝ)) *
          ∏ n ∈ range (r + 1), D n) * (1 - R) := by
          exact mul_le_mul_of_nonneg_right hblock h1R.le
      _ ≤ (((1 + R) / (1 - R)) ^ m * (Real.exp (R * m / (1 - R)) *
          Real.exp (t * (R * m / (1 - R) * r))) * ∏ n ∈ range (r + 1), D n) * A 0 := by
          gcongr
  calc Real.exp (t * ((r : ℝ) * (r + 1) / 2)) * ((∏ n ∈ range (r + 1), A n) / A 0)
      ≤ Real.exp (t * ((r : ℝ) * (r + 1) / 2)) *
        (((1 + R) / (1 - R)) ^ m * (Real.exp (R * m / (1 - R)) *
          Real.exp (t * (R * m / (1 - R) * r))) * (∏ n ∈ range (r + 1), D n) / (1 - R)) := by
        gcongr
    _ = n77_g9_CW R m * Real.exp (t * ((r : ℝ) * (r + 1) / 2 + R * m / (1 - R) * r)) *
        ∏ n ∈ range (r + 1), D n := by
        rw [n77_g9_CW, mul_add t, Real.exp_add]; ring

/-- **The recursion factors**: `|[(1 − y/qᵃ)/(1 − yqᵇ)]/[(1 − y/ξᵃ)/(1 − yξᵇ)] − 1| ≤
2R/(1−R)² · a t e^{ta}` for `b ≤ a`. -/
lemma n77_g9_ratio {ξ : ℂ} (hξ1 : ‖ξ‖ = 1) {y : ℂ} {R : ℝ} (hy : ‖y‖ ≤ R) (hR : R < 1)
    {t : ℝ} (ht : 0 ≤ t) {a b : ℕ} (hab : b ≤ a) :
    ‖((1 - y / ((Real.exp (-t) : ℝ) * ξ) ^ a) / (1 - y * ((Real.exp (-t) : ℝ) * ξ) ^ b)) /
        ((1 - y / ξ ^ a) / (1 - y * ξ ^ b)) - 1‖ ≤
      2 * R / (1 - R) ^ 2 * (a * t * Real.exp (t * a)) := by
  have hR0 : 0 ≤ R := (norm_nonneg _).trans hy
  have h1R : 0 < 1 - R := by linarith
  set ρ := Real.exp (-t) with hρ
  have hρ0 : 0 < ρ := Real.exp_pos _
  have hρ1 : ρ ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
  have hξ0 := n77_g9_xi_ne hξ1
  have hρa : ρ ^ a = Real.exp (-(t * a)) := n77_g9_rho_pow t a
  -- the four factors
  set u1 := (1 : ℂ) - y / ((ρ : ℂ) * ξ) ^ a
  set u2 := (1 : ℂ) - y * ((ρ : ℂ) * ξ) ^ b
  set v1 := (1 : ℂ) - y / ξ ^ a
  set v2 := (1 : ℂ) - y * ξ ^ b
  have hnb : ‖(ρ : ℂ) ^ b‖ ≤ 1 := by
    rw [norm_pow, Complex.norm_real, Real.norm_of_nonneg hρ0.le]; exact pow_le_one₀ hρ0.le hρ1
  have hu2 : 1 - R ≤ ‖u2‖ := by
    refine le_trans ?_ n77_g9_norm_one_sub_ge
    rw [mul_pow, norm_mul, norm_mul, norm_pow ξ, hξ1, one_pow, mul_one]
    nlinarith [norm_nonneg ((ρ : ℂ) ^ b)]
  have hv1 : 1 - R ≤ ‖v1‖ := by
    refine le_trans ?_ n77_g9_norm_one_sub_ge
    rw [norm_div, norm_pow, hξ1, one_pow, div_one]; linarith
  have hv2 : 1 - R ≤ ‖v2‖ := by
    refine le_trans ?_ n77_g9_norm_one_sub_ge
    rw [norm_mul, norm_pow, hξ1, one_pow, mul_one]; linarith
  have hu2ne : u2 ≠ 0 := norm_pos_iff.mp (h1R.trans_le hu2)
  have hv1ne : v1 ≠ 0 := norm_pos_iff.mp (h1R.trans_le hv1)
  have hv2ne : v2 ≠ 0 := norm_pos_iff.mp (h1R.trans_le hv2)
  set α := u1 / v1
  set β := v2 / u2
  have e : (u1 / u2) / (v1 / v2) - 1 = (α - 1) * β + (β - 1) := by
    simp only [α, β]; field_simp; ring
  rw [e]
  have hE : 0 ≤ a * t * Real.exp (t * a) := by positivity
  -- `α − 1`
  have hα : ‖α - 1‖ ≤ R / (1 - R) * (a * t * Real.exp (t * a)) := by
    have hρ' : (ρ : ℂ) ≠ 0 := by exact_mod_cast hρ0.ne'
    have : α - 1 = y / ξ ^ a * (1 - ((ρ ^ a : ℝ) : ℂ)⁻¹) / v1 := by
      simp only [α]; rw [div_sub_one hv1ne]
      congr 1
      simp only [u1, v1]; push_cast; rw [mul_pow]; field_simp; ring
    rw [this, norm_div, norm_mul, norm_div, norm_pow, hξ1, one_pow, div_one,
      div_le_iff₀ (h1R.trans_le hv1)]
    have h1 : ‖(1 : ℂ) - ((ρ ^ a : ℝ) : ℂ)⁻¹‖ ≤ a * t * Real.exp (t * a) := by
      rw [← Complex.ofReal_inv, ← Complex.ofReal_one, ← Complex.ofReal_sub, Complex.norm_real,
        hρa, ← Real.exp_neg, neg_neg]
      have h2 := Real.add_one_le_exp (-(t * a))
      have h3 : 1 ≤ Real.exp (t * a) := Real.one_le_exp (by positivity)
      rw [Real.norm_eq_abs, abs_sub_comm, abs_of_nonneg (by linarith)]
      have : Real.exp (t * a) * Real.exp (-(t * a)) = 1 := by rw [← Real.exp_add]; simp
      nlinarith
    calc ‖y‖ * ‖(1 : ℂ) - ((ρ ^ a : ℝ) : ℂ)⁻¹‖ ≤ R * (a * t * Real.exp (t * a)) :=
          mul_le_mul hy h1 (norm_nonneg _) hR0
      _ = R / (1 - R) * (a * t * Real.exp (t * a)) * (1 - R) := by field_simp
      _ ≤ R / (1 - R) * (a * t * Real.exp (t * a)) * ‖v1‖ := by gcongr
  -- `β − 1`
  have hβ1 : ‖β - 1‖ ≤ R / (1 - R) * (a * t * Real.exp (t * a)) := by
    have : β - 1 = y * ξ ^ b * (((ρ ^ b : ℝ) : ℂ) - 1) / u2 := by
      simp only [β]; rw [div_sub_one hu2ne]
      congr 1
      simp only [u2, v2]; push_cast; rw [mul_pow]; ring
    rw [this, norm_div, norm_mul, norm_mul, norm_pow, hξ1, one_pow, mul_one,
      div_le_iff₀ (h1R.trans_le hu2)]
    have h1 : ‖((ρ ^ b : ℝ) : ℂ) - 1‖ ≤ a * t * Real.exp (t * a) := by
      rw [← Complex.ofReal_one, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs,
        abs_sub_comm, abs_of_nonneg (by linarith [pow_le_one₀ hρ0.le hρ1 (n := b)])]
      have := n77_g9_one_sub_pow_le hρ0.le hρ1 b
      have h1ρ : 1 - ρ ≤ t := by linarith [Real.add_one_le_exp (-t)]
      have hb' : (b : ℝ) ≤ a := by exact_mod_cast hab
      have h3 : 1 ≤ Real.exp (t * a) := Real.one_le_exp (by positivity)
      have h4 : (b : ℝ) * (1 - ρ) ≤ a * t := by
        have : 0 ≤ 1 - ρ := by linarith
        nlinarith [b.cast_nonneg (α := ℝ)]
      nlinarith [mul_nonneg (a.cast_nonneg (α := ℝ)) ht]
    calc ‖y‖ * ‖((ρ ^ b : ℝ) : ℂ) - 1‖ ≤ R * (a * t * Real.exp (t * a)) :=
          mul_le_mul hy h1 (norm_nonneg _) hR0
      _ = R / (1 - R) * (a * t * Real.exp (t * a)) * (1 - R) := by field_simp
      _ ≤ R / (1 - R) * (a * t * Real.exp (t * a)) * ‖u2‖ := by gcongr
  have hβ : ‖β‖ ≤ (1 + R) / (1 - R) := by
    simp only [β]
    rw [norm_div, div_le_div_iff₀ (h1R.trans_le hu2) h1R]
    have : ‖v2‖ ≤ 1 + R := by
      refine n77_g9_norm_one_sub_le.trans ?_
      rw [norm_mul, norm_pow, hξ1, one_pow, mul_one]; linarith
    nlinarith
  calc ‖(α - 1) * β + (β - 1)‖ ≤ ‖α - 1‖ * ‖β‖ + ‖β - 1‖ := by
        rw [← norm_mul]; exact norm_add_le _ _
    _ ≤ R / (1 - R) * (a * t * Real.exp (t * a)) * ((1 + R) / (1 - R)) +
        R / (1 - R) * (a * t * Real.exp (t * a)) := by
        gcongr
    _ = 2 * R / (1 - R) ^ 2 * (a * t * Real.exp (t * a)) := by field_simp; ring

end MockTheta.N77
