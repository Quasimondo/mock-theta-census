module

public import MockTheta.N25GEval
public import MockTheta.N11Lost
import Mathlib.Tactic

/-!
# v235 Lemma P311 (a): the fifth order functions `ψ₀`, `ψ₁`, `f₀`, `f₁` in `ℤ⟦X⟧`

Integer power series, in the style of `MockTheta/N25Defs.lean` (the coefficient of `q^m` is the
finite sum over `n ≤ m` of the coefficients of the terms; the terms with `n > m` begin beyond
`q^m`):

* `n25_gpsi0 = ψ₀(q) = Σ_n q^{(n+1)(n+2)/2}(−q; q)_n`,
  `n25_gpsi1 = ψ₁(q) = Σ_n q^{n(n+1)/2}(−q; q)_n`, with `(−q; q)_n = ∏_{i=1}^n (1 + q^i)`
  (`n25_gpoch n`);
* `n25_gf0 = f₀(q) = Σ_n q^{n²}/(−q; q)_n`, `n25_gf1 = f₁(q) = Σ_n q^{n²+n}/(−q; q)_n`, with
  `1/(1 + q^k) = Σ_j (−1)^j q^{kj}` (`n25_galt k`, `n25_galt_mul`) and
  `1/(−q; q)_n = ∏_{i=1}^n 1/(1 + q^i)` (`n25_ginvPoch n`, `n25_ginvPoch_mul`).

For `|q| < 1` they evaluate to the analytic functions of `MockTheta/N6C101.lean`
(`n25_gpsi0_ev`, …), so Watson's relations `f₀(q) = φ₀(−q²) − ψ₀(−q)`,
`f₁(q) = ψ₁(−q) − φ₁(−q²)/q` (`MockTheta/N12Watson.lean`) give

* `n25_gf0_odd`, `n25_gf1_even`: `c(f₀; 2m + 1) = c(ψ₀; 2m + 1)`, `c(f₁; 2m) = c(ψ₁; 2m)`.
-/

@[expose] public section

open Finset PowerSeries QSeries.Analytic
open scoped LaurentSeries QTheory

namespace MockTheta.N25

open MockTheta.N6 MockTheta.N12

/-! ## Definitions -/

/-- `1/(1 + q^k) = Σ_j (−1)^j q^{kj}`. -/
def n25_galt (k : ℕ) : ℤ⟦X⟧ := PowerSeries.mk fun j ↦ if k ∣ j then (-1) ^ (j / k) else 0

/-- `(−q; q)_n = ∏_{i=1}^{n} (1 + q^i)`. -/
noncomputable def n25_gpoch (n : ℕ) : ℤ⟦X⟧ := ∏ i ∈ range n, (1 + X ^ (i + 1))

/-- `1/(−q; q)_n = ∏_{i=1}^{n} 1/(1 + q^i)`. -/
noncomputable def n25_ginvPoch (n : ℕ) : ℤ⟦X⟧ := ∏ i ∈ range n, n25_galt (i + 1)

/-- `ψ₀(q) = Σ_{n≥0} q^{(n+1)(n+2)/2}(−q; q)_n`. -/
noncomputable def n25_gpsi0 : ℤ⟦X⟧ := PowerSeries.mk fun m ↦
  ∑ n ∈ range (m + 1), coeff m ((X : ℤ⟦X⟧) ^ (n + 2).choose 2 * n25_gpoch n)

/-- `ψ₁(q) = Σ_{n≥0} q^{n(n+1)/2}(−q; q)_n`. -/
noncomputable def n25_gpsi1 : ℤ⟦X⟧ := PowerSeries.mk fun m ↦
  ∑ n ∈ range (m + 1), coeff m ((X : ℤ⟦X⟧) ^ (n + 1).choose 2 * n25_gpoch n)

/-- `f₀(q) = Σ_{n≥0} q^{n²}/(−q; q)_n`. -/
noncomputable def n25_gf0 : ℤ⟦X⟧ := PowerSeries.mk fun m ↦
  ∑ n ∈ range (m + 1), coeff m ((X : ℤ⟦X⟧) ^ n ^ 2 * n25_ginvPoch n)

/-- `f₁(q) = Σ_{n≥0} q^{n²+n}/(−q; q)_n`. -/
noncomputable def n25_gf1 : ℤ⟦X⟧ := PowerSeries.mk fun m ↦
  ∑ n ∈ range (m + 1), coeff m ((X : ℤ⟦X⟧) ^ (n ^ 2 + n) * n25_ginvPoch n)

/-- `(Σ_j (−1)^j q^{kj})(1 + q^k) = 1` for `k ≥ 1`. -/
lemma n25_galt_mul {k : ℕ} (hk : 0 < k) : n25_galt k * (1 + X ^ k) = 1 := by
  ext j
  rw [mul_add, mul_one, map_add, coeff_mul_X_pow', coeff_one]
  simp only [n25_galt, coeff_mk]
  by_cases hd : k ∣ j
  · obtain ⟨m, rfl⟩ := hd
    rcases m with _ | m
    · simp [hk.ne']
    · have h1 : k ≤ k * (m + 1) := Nat.le_mul_of_pos_right k (Nat.succ_pos m)
      have h2 : k * (m + 1) - k = k * m := by rw [Nat.mul_succ, Nat.add_sub_cancel]
      have h3 : k * (m + 1) ≠ 0 := Nat.mul_ne_zero hk.ne' (Nat.succ_ne_zero m)
      rw [ite_eq_left (Dvd.intro _ rfl), ite_eq_left h1, h2, ite_eq_left (Dvd.intro _ rfl),
        Nat.mul_div_cancel_left _ hk, Nat.mul_div_cancel_left _ hk, ite_eq_right h3, pow_succ]
      ring
  · have h0 : j ≠ 0 := fun h ↦ hd (h ▸ dvd_zero k)
    rw [ite_eq_right hd, ite_eq_right h0, zero_add]
    split_ifs with h1 h2
    · exact absurd ((Nat.dvd_sub_iff_left h1 (dvd_refl k)).1 h2) hd
    · rfl
    · rfl

/-- `(1/(−q; q)_n)·(−q; q)_n = 1`. -/
lemma n25_ginvPoch_mul (n : ℕ) : n25_ginvPoch n * n25_gpoch n = 1 := by
  rw [n25_ginvPoch, n25_gpoch, ← prod_mul_distrib]
  exact prod_eq_one fun i _ ↦ n25_galt_mul (Nat.succ_pos i)

/-! ## Evaluation for `|q| < 1` -/

variable {Q : ℂ}

lemma n25_glev_one_add (hQ : ‖Q‖ < 1) (i : ℕ) :
    LEv (n25_gL (1 + X ^ (i + 1))) Q (1 + Q ^ (i + 1)) (1 - ‖Q‖ ^ (i + 1))⁻¹ := by
  have h := (LEv.one Q).add (LEv.X_pow Q (i + 1))
  rw [← n25_gL_X, ← map_pow, ← map_one n25_gL, ← map_add] at h
  refine h.mono ?_
  have h0 : 0 ≤ ‖Q‖ ^ (i + 1) := pow_nonneg (norm_nonneg Q) _
  have h1 : ‖Q‖ ^ (i + 1) < 1 := pow_lt_one₀ (norm_nonneg Q) hQ (Nat.succ_ne_zero i)
  rw [← one_div, le_div_iff₀ (by linarith)]
  nlinarith

lemma n25_glev_alt (hQ : ‖Q‖ < 1) (i : ℕ) :
    LEv (n25_gL (n25_galt (i + 1))) Q (1 + Q ^ (i + 1))⁻¹ (1 - ‖Q‖ ^ (i + 1))⁻¹ := by
  have h1 : ‖Q‖ ^ (i + 1) < 1 := pow_lt_one₀ (norm_nonneg Q) hQ (Nat.succ_ne_zero i)
  have hx : (-(HahnSeries.single 1 1 : ℂ⸨X⸩) ^ (i + 1)).coeff 0 = 0 := by
    rw [HahnSeries.single_pow, one_pow, nsmul_eq_mul, mul_one, HahnSeries.coeff_neg,
      HahnSeries.coeff_single_of_ne (by push_cast; omega), neg_zero]
  have h := LEv.inv_one_sub (LEv.X_pow Q (i + 1)).neg hx h1
  rw [sub_neg_eq_add, sub_neg_eq_add] at h
  have e : n25_gL (n25_galt (i + 1)) = (1 + (HahnSeries.single 1 1 : ℂ⸨X⸩) ^ (i + 1))⁻¹ := by
    refine eq_inv_of_mul_eq_one_left ?_
    rw [← n25_gL_X, ← map_pow, ← map_one n25_gL, ← map_add, ← map_mul,
      n25_galt_mul (Nat.succ_pos i)]
  rwa [e]

lemma n25_gle_choose (n : ℕ) : n ≤ (n + 1).choose 2 := by
  rw [Nat.choose_two_right, Nat.add_sub_cancel, Nat.le_div_iff_mul_le (by norm_num)]
  rcases n with _ | n
  · simp
  · nlinarith

lemma n25_gpoch_eval (Q : ℂ) (n : ℕ) : ∏ i ∈ range n, (1 + Q ^ (i + 1)) = (-Q; Q)_n := by
  rw [qPochhammer]
  exact prod_congr rfl fun i _ ↦ by ring

/-- `ψ₀` in `ℤ⟦X⟧` evaluates to the analytic `ψ₀(q)` for `|q| < 1`. -/
theorem n25_gpsi0_ev (hQ : ‖Q‖ < 1) : n25_gEv n25_gpsi0 Q (n6_c101_psi0 Q) := by
  refine (n25_gEv_series hQ (n25_glev_one_add hQ) (e := fun n ↦ (n + 2).choose 2)
    (fun n ↦ (Nat.le_succ n).trans (n25_gle_choose (n + 1))) fun m ↦ ?_).congr ?_
  · rw [n25_gpsi0, coeff_mk]
    rfl
  · rw [n6_c101_psi0]
    refine tsum_congr fun n ↦ ?_
    rw [n25_gpoch_eval, Nat.choose_two_right, show n + 2 - 1 = n + 1 from rfl, mul_comm (n + 2)]

/-- `ψ₁` in `ℤ⟦X⟧` evaluates to the analytic `ψ₁(q)` for `|q| < 1`. -/
theorem n25_gpsi1_ev (hQ : ‖Q‖ < 1) : n25_gEv n25_gpsi1 Q (n6_c101_psi1 Q) := by
  refine (n25_gEv_series hQ (n25_glev_one_add hQ) (e := fun n ↦ (n + 1).choose 2)
    n25_gle_choose fun m ↦ ?_).congr ?_
  · rw [n25_gpsi1, coeff_mk]
    rfl
  · rw [n6_c101_psi1]
    refine tsum_congr fun n ↦ ?_
    rw [n25_gpoch_eval, Nat.choose_two_right, Nat.add_sub_cancel, mul_comm (n + 1)]

/-- `f₀` in `ℤ⟦X⟧` evaluates to the analytic `f₀(q)` for `|q| < 1`. -/
theorem n25_gf0_ev (hQ : ‖Q‖ < 1) : n25_gEv n25_gf0 Q (n6_c101_f0 Q) := by
  refine (n25_gEv_series hQ (n25_glev_alt hQ) (e := fun n ↦ n ^ 2)
    (fun n ↦ Nat.le_self_pow two_ne_zero n) fun m ↦ ?_).congr ?_
  · rw [n25_gf0, coeff_mk]
    rfl
  · rw [n6_c101_f0]
    refine tsum_congr fun n ↦ ?_
    rw [prod_inv_distrib, n25_gpoch_eval, div_eq_mul_inv]

/-- `f₁` in `ℤ⟦X⟧` evaluates to the analytic `f₁(q)` for `|q| < 1`. -/
theorem n25_gf1_ev (hQ : ‖Q‖ < 1) : n25_gEv n25_gf1 Q (n6_c101_f1 Q) := by
  refine (n25_gEv_series hQ (n25_glev_alt hQ) (e := fun n ↦ n ^ 2 + n)
    (fun n ↦ Nat.le_add_left n _) fun m ↦ ?_).congr ?_
  · rw [n25_gf1, coeff_mk]
    rfl
  · rw [n6_c101_f1]
    refine tsum_congr fun n ↦ ?_
    rw [prod_inv_distrib, n25_gpoch_eval, div_eq_mul_inv]

/-! ## The circle `|z| = 1/4` -/

/-- Every `z` with `|z| = 1/4` is `q²` with `0 < |q| < 1`. -/
lemma n25_gsqrt {z : ℂ} (hz : ‖z‖ = 1 / 4) : ∃ q : ℂ, q ^ 2 = z ∧ q ≠ 0 ∧ ‖q‖ < 1 := by
  have hz0 : z ≠ 0 := fun h ↦ by
    rw [h, norm_zero] at hz
    norm_num at hz
  obtain ⟨q, rfl⟩ : ∃ q : ℂ, q ^ 2 = z :=
    ⟨Complex.exp (Complex.log z / 2), by
      rw [← Complex.exp_nat_mul, Nat.cast_ofNat, mul_div_cancel₀ _ two_ne_zero,
        Complex.exp_log hz0]⟩
  rw [norm_pow] at hz
  refine ⟨q, rfl, fun h ↦ ?_, ?_⟩
  · rw [h, norm_zero] at hz
    norm_num at hz
  · by_contra hc
    nlinarith [norm_nonneg q]

/-! ## Lemma P311 (a), the coefficient equalities -/

/-- `c(f₀; 2m + 1) = c(ψ₀; 2m + 1)` for all `m`, as an identity of power series. -/
theorem n25_gf0_odd : n25_godd n25_gf0 = n25_godd n25_gpsi0 := by
  refine n25_gEv_ext (r := 1 / 4) (by norm_num) fun z hz ↦ ?_
  obtain ⟨q, rfl, hq0, hq⟩ := n25_gsqrt hz
  have hq' : ‖-q‖ < 1 := by rwa [norm_neg]
  refine ⟨_, n25_gEv_odd hq0 (n25_gf0_ev hq) (n25_gf0_ev hq'),
    (n25_gEv_odd hq0 (n25_gpsi0_ev hq) (n25_gpsi0_ev hq')).congr ?_⟩
  have h1 := n12_f0_eq hq
  have h2 := n12_f0_eq hq'
  rw [neg_sq, neg_neg] at h2
  rw [h1, h2]
  ring

/-- `c(f₁; 2m) = c(ψ₁; 2m)` for all `m`, as an identity of power series. -/
theorem n25_gf1_even : n25_geven n25_gf1 = n25_geven n25_gpsi1 := by
  refine n25_gEv_ext (r := 1 / 4) (by norm_num) fun z hz ↦ ?_
  obtain ⟨q, rfl, hq0, hq⟩ := n25_gsqrt hz
  have hq' : ‖-q‖ < 1 := by rwa [norm_neg]
  refine ⟨_, n25_gEv_even (n25_gf1_ev hq) (n25_gf1_ev hq'),
    (n25_gEv_even (n25_gpsi1_ev hq) (n25_gpsi1_ev hq')).congr ?_⟩
  have h1 := n12_f1_eq hq
  have h2 := n12_f1_eq hq'
  rw [neg_sq, neg_neg, div_neg] at h2
  rw [h1, h2]
  ring

end MockTheta.N25
