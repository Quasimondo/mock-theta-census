module

public import QSeries.Analytic.RogersRamanujanEval
public import QSeries.Analytic.LaurentUnique
import Mathlib.Tactic

/-!
# v235 Lemma P311: evaluating integer power series at complex points (helpers)

A power series `F ∈ ℤ⟦X⟧` *evaluates* at `Q ∈ ℂ` to `v` (`n25_gEv F Q v`) if `Σ_n [Xⁿ]F·Qⁿ`
converges absolutely with sum `v`. This is `QSeries.Analytic.LEv` for the image `n25_gL F` of `F`
in `ℂ⸨X⸩`, without the bound.

* `n25_gEv.mul`: products evaluate to products;
* `n25_gEv_sum`: a coefficientwise sum `F = Σ_i t_i` of series that evaluate to `v_i` with
  summable bounds evaluates to `Σ_i v_i`;
* `n25_gEv_series`: the `q`-series `Σ_n X^{e(n)} ∏_{i<n} u_i` with `e(n) ≥ n` and factors `u_i`
  that evaluate to `w_i` with bound `1/(1 − |Q|^{i+1})`, given coefficientwise as the finite sum
  over `n ≤ m`, evaluates to `Σ_n Q^{e(n)} ∏_{i<n} w_i` for `|Q| < 1`;
* `n25_gEv_ext`: two series that evaluate to the same values on a circle `|z| = r > 0` are equal;
* `n25_godd`, `n25_geven`, `n25_gEv_odd`, `n25_gEv_even`: the series `Σ_m [X^{2m+1}]F·X^m` and
  `Σ_m [X^{2m}]F·X^m` evaluate at `q²` to `(F(q) − F(−q))/(2q)` and `(F(q) + F(−q))/2`.
-/

@[expose] public section

open Finset PowerSeries QSeries.Analytic
open scoped LaurentSeries

namespace MockTheta.N25

/-- The ring homomorphism `ℤ⟦X⟧ → ℂ⸨X⸩`. -/
noncomputable def n25_gL : ℤ⟦X⟧ →+* ℂ⸨X⸩ :=
  (HahnSeries.ofPowerSeries ℤ ℂ).comp (PowerSeries.map (Int.castRingHom ℂ))

lemma n25_gL_coeff (F : ℤ⟦X⟧) (n : ℕ) : (n25_gL F).coeff n = ((coeff n F : ℤ) : ℂ) := by
  rw [n25_gL, RingHom.comp_apply, HahnSeries.ofPowerSeries_apply_coeff, PowerSeries.coeff_map]
  rfl

lemma n25_gL_coeff_neg (F : ℤ⟦X⟧) {k : ℤ} (hk : k < 0) : (n25_gL F).coeff k = 0 := by
  rw [n25_gL, RingHom.comp_apply]
  exact (PowerSeries.coeff_coe _ k).trans (ite_eq_left hk)

lemma n25_gL_X : n25_gL X = HahnSeries.single 1 1 := by
  rw [n25_gL, RingHom.comp_apply, PowerSeries.map_X, HahnSeries.ofPowerSeries_X]

/-- `F ∈ ℤ⟦X⟧` evaluates at `Q` to `v`: `Σ_n [Xⁿ]F·Qⁿ = v`, absolutely convergent. -/
def n25_gEv (F : ℤ⟦X⟧) (Q v : ℂ) : Prop :=
  Summable (fun n : ℕ ↦ ‖((coeff n F : ℤ) : ℂ) * Q ^ n‖) ∧
    HasSum (fun n : ℕ ↦ ((coeff n F : ℤ) : ℂ) * Q ^ n) v

variable {F G : ℤ⟦X⟧} {Q v w : ℂ}

lemma n25_gEv_of_lev {B : ℝ} (h : LEv (n25_gL F) Q v B) : n25_gEv F Q v := by
  obtain ⟨-, h2, -, h4⟩ := h
  simp only [n25_gL_coeff] at h2 h4
  exact ⟨h2, h4⟩

lemma n25_gEv.lev (h : n25_gEv F Q v) :
    LEv (n25_gL F) Q v (∑' n : ℕ, ‖((coeff n F : ℤ) : ℂ) * Q ^ n‖) := by
  refine ⟨fun k hk ↦ n25_gL_coeff_neg F hk, ?_, ?_, ?_⟩ <;> simp only [n25_gL_coeff]
  exacts [h.1, le_rfl, h.2]

lemma n25_gEv.mul (hF : n25_gEv F Q v) (hG : n25_gEv G Q w) : n25_gEv (F * G) Q (v * w) := by
  have h := hF.lev.mul hG.lev
  rw [← map_mul] at h
  exact n25_gEv_of_lev h

lemma n25_gEv.congr (hF : n25_gEv F Q v) (h : v = w) : n25_gEv F Q w := h ▸ hF

/-- **Sums.** If `[X^k]F = Σ_i [X^k]t_i` for every `k`, each `t_i` evaluates to `v_i` with norm
sum `≤ B_i`, and `Σ_i B_i` converges, then `F` evaluates to `Σ_i v_i`. -/
theorem n25_gEv_sum {ι : Type*} {t : ι → ℤ⟦X⟧} {v : ι → ℂ} {B : ι → ℝ}
    (hc : ∀ k, HasSum (fun i ↦ coeff k (t i)) (coeff k F))
    (ht : ∀ i, LEv (n25_gL (t i)) Q (v i) (B i)) (hB : Summable B) :
    n25_gEv F Q (∑' i, v i) := by
  set H : ι × ℕ → ℂ := fun x ↦ ((coeff x.2 (t x.1) : ℤ) : ℂ) * Q ^ x.2 with hH
  have hrow : ∀ i, Summable fun k ↦ ‖H (i, k)‖ := fun i ↦ by
    have h := (ht i).2.1
    simpa only [n25_gL_coeff] using h
  have hrowle : ∀ i, ∑' k, ‖H (i, k)‖ ≤ B i := fun i ↦ by
    have h := (ht i).2.2.1
    simpa only [n25_gL_coeff] using h
  have hrows : ∀ i, HasSum (fun k ↦ H (i, k)) (v i) := fun i ↦ by
    have h := (ht i).2.2.2
    simpa only [n25_gL_coeff] using h
  have hHn : Summable fun x ↦ ‖H x‖ := by
    rw [summable_prod_of_nonneg (fun _ ↦ norm_nonneg _)]
    exact ⟨hrow, Summable.of_nonneg_of_le (fun _ ↦ tsum_nonneg fun _ ↦ norm_nonneg _) hrowle hB⟩
  have hHs : Summable H := hHn.of_norm
  have h1 := hHs.hasSum.prod_fiberwise hrows
  have hcol : ∀ k : ℕ, HasSum (fun i ↦ H (i, k)) (((coeff k F : ℤ) : ℂ) * Q ^ k) := fun k ↦
    (((hc k).map (Int.castAddHom ℂ) continuous_of_discreteTopology).mul_right (Q ^ k) :)
  have h2 := ((Equiv.prodComm ℕ ι).hasSum_iff.mpr hHs.hasSum).prod_fiberwise hcol
  rw [← h1.tsum_eq] at h2
  have hHn' : Summable fun x : ℕ × ι ↦ ‖H (x.2, x.1)‖ :=
    (Equiv.prodComm ℕ ι).summable_iff.mpr hHn
  refine ⟨Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun k ↦ ?_) hHn'.prod, h2⟩
  rw [← (hcol k).tsum_eq]
  exact norm_tsum_le_tsum_norm (hHn'.prod_factor k)

/-- `X^e ∏_{i<n} u_i` evaluated. -/
lemma n25_glev_term {u : ℕ → ℤ⟦X⟧} {w : ℕ → ℂ}
    (hu : ∀ i, LEv (n25_gL (u i)) Q (w i) (1 - ‖Q‖ ^ (i + 1))⁻¹) (e n : ℕ) :
    LEv (n25_gL (X ^ e * ∏ i ∈ range n, u i)) Q (Q ^ e * ∏ i ∈ range n, w i)
      (‖Q‖ ^ e * ∏ i ∈ range n, (1 - ‖Q‖ ^ (i + 1))⁻¹) := by
  rw [map_mul, map_pow, n25_gL_X]
  refine (LEv.X_pow Q e).mul ?_
  induction n with
  | zero => simpa using LEv.one Q
  | succ n ih =>
    rw [prod_range_succ, prod_range_succ, prod_range_succ, map_mul]
    exact ih.mul (hu n)

/-- **`q`-series.** For `|Q| < 1`, factors `u_i` that evaluate to `w_i` with bound
`1/(1 − |Q|^{i+1})` and exponents `e(n) ≥ n`: the series with
`[X^m]F = Σ_{n≤m} [X^m](X^{e(n)} ∏_{i<n} u_i)` evaluates to `Σ_n Q^{e(n)} ∏_{i<n} w_i`. -/
theorem n25_gEv_series (hQ : ‖Q‖ < 1) {u : ℕ → ℤ⟦X⟧} {w : ℕ → ℂ}
    (hu : ∀ i, LEv (n25_gL (u i)) Q (w i) (1 - ‖Q‖ ^ (i + 1))⁻¹) {e : ℕ → ℕ}
    (he : ∀ n, n ≤ e n)
    (hF : ∀ m, coeff m F = ∑ n ∈ range (m + 1), coeff m (X ^ e n * ∏ i ∈ range n, u i)) :
    n25_gEv F Q (∑' n, Q ^ e n * ∏ i ∈ range n, w i) := by
  have hρ0 := norm_nonneg Q
  refine n25_gEv_sum (fun k ↦ ?_) (fun n ↦ n25_glev_term hu (e n) n) ?_
  · rw [hF k]
    refine hasSum_sum_of_ne_finset_zero fun n hn ↦ ?_
    rw [coeff_X_pow_mul', ite_eq_right]
    have := he n
    simp only [mem_range, not_lt] at hn
    omega
  · refine Summable.of_nonneg_of_le (fun n ↦ mul_nonneg (pow_nonneg hρ0 _)
      (prod_inv_one_sub_pow_nonneg hρ0 hQ n)) (fun n ↦ ?_) (summable_prod_inv_mul_pow hρ0 hQ)
    rw [mul_comm]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one hρ0 hQ.le (he n))
      (prod_inv_one_sub_pow_nonneg hρ0 hQ n)

/-- **Uniqueness.** Two series that evaluate to the same value at every point of a circle
`|z| = r > 0` are equal. -/
theorem n25_gEv_ext {r : ℝ} (hr : 0 < r)
    (h : ∀ z : ℂ, ‖z‖ = r → ∃ v, n25_gEv F z v ∧ n25_gEv G z v) : F = G := by
  have hrn : ‖(r : ℂ)‖ = r := by rw [Complex.norm_real, Real.norm_of_nonneg hr.le]
  obtain ⟨v0, hF0, hG0⟩ := h (r : ℂ) hrn
  have hs : ∀ {H : ℤ⟦X⟧} {v : ℂ}, n25_gEv H (r : ℂ) v →
      Summable fun n ↦ ‖((coeff n H : ℤ) : ℂ)‖ * r ^ n := fun hH ↦
    hH.1.congr fun n ↦ by rw [norm_mul, norm_pow, hrn]
  ext n
  have hn := powerSeries_coeff_eq hr (hs hF0) (hs hG0) (fun z hz ↦ by
    obtain ⟨v, hF, hG⟩ := h z hz
    rw [hF.2.tsum_eq, hG.2.tsum_eq]) n
  exact_mod_cast hn

/-! ## Odd and even parts -/

/-- `Σ_m [X^{2m+1}]F·X^m`. -/
noncomputable def n25_godd (F : ℤ⟦X⟧) : ℤ⟦X⟧ := PowerSeries.mk fun m ↦ coeff (2 * m + 1) F

/-- `Σ_m [X^{2m}]F·X^m`. -/
noncomputable def n25_geven (F : ℤ⟦X⟧) : ℤ⟦X⟧ := PowerSeries.mk fun m ↦ coeff (2 * m) F

/-- If `F` evaluates to `v` at `q ≠ 0` and to `w` at `−q`, then `Σ_m [X^{2m+1}]F·X^m` evaluates
to `(v − w)/(2q)` at `q²`. -/
theorem n25_gEv_odd {q : ℂ} (hq : q ≠ 0) (hv : n25_gEv F q v) (hw : n25_gEv F (-q) w) :
    n25_gEv (n25_godd F) (q ^ 2) ((v - w) / (2 * q)) := by
  have hinj : Function.Injective fun m : ℕ ↦ 2 * m + 1 := fun a b h ↦ by
    simp only at h; omega
  have hq' : ‖q‖ ≠ 0 := norm_ne_zero_iff.2 hq
  constructor
  · refine ((hv.1.comp_injective hinj).mul_left ‖q‖⁻¹).congr fun m ↦ ?_
    simp only [n25_godd, coeff_mk, Function.comp, norm_mul, norm_pow]
    field_simp
    ring
  · have h1 := hv.2.sub hw.2
    have h2 := (hinj.hasSum_iff (f := fun n : ℕ ↦ ((coeff n F : ℤ) : ℂ) * q ^ n -
      ((coeff n F : ℤ) : ℂ) * (-q) ^ n) (a := v - w) fun n hn ↦ by
        have he : Even n := by
          by_contra ho
          obtain ⟨m, rfl⟩ := Nat.not_even_iff_odd.1 ho
          exact hn ⟨m, rfl⟩
        simp only [he.neg_pow, sub_self]).2 h1
    rw [div_eq_inv_mul]
    refine (h2.mul_left (2 * q)⁻¹).congr_fun fun m ↦ ?_
    simp only [n25_godd, coeff_mk, Function.comp, (odd_two_mul_add_one m).neg_pow]
    field_simp
    ring

/-- If `F` evaluates to `v` at `q` and to `w` at `−q`, then `Σ_m [X^{2m}]F·X^m` evaluates to
`(v + w)/2` at `q²`. -/
theorem n25_gEv_even {q : ℂ} (hv : n25_gEv F q v) (hw : n25_gEv F (-q) w) :
    n25_gEv (n25_geven F) (q ^ 2) ((v + w) / 2) := by
  have hinj : Function.Injective fun m : ℕ ↦ 2 * m := fun a b h ↦ by
    simp only at h; omega
  constructor
  · refine (hv.1.comp_injective hinj).congr fun m ↦ ?_
    simp only [n25_geven, coeff_mk, Function.comp, norm_mul, norm_pow, pow_mul]
  · have h1 := hv.2.add hw.2
    have h2 := (hinj.hasSum_iff (f := fun n : ℕ ↦ ((coeff n F : ℤ) : ℂ) * q ^ n +
      ((coeff n F : ℤ) : ℂ) * (-q) ^ n) (a := v + w) fun n hn ↦ by
        have ho : Odd n := by
          by_contra he
          obtain ⟨m, rfl⟩ := Nat.not_odd_iff_even.1 he
          exact hn ⟨m, by simp only; omega⟩
        simp only [ho.neg_pow, mul_neg, add_neg_cancel]).2 h1
    rw [div_eq_inv_mul]
    refine (h2.mul_left (2 : ℂ)⁻¹).congr_fun fun m ↦ ?_
    simp only [n25_geven, coeff_mk, Function.comp, (even_two_mul m).neg_pow, pow_mul]
    field_simp
    ring

end MockTheta.N25
