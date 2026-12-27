module

public import MockTheta.N77U3Bridge
public import QSeries.Analytic.JacobiCubeEval
import Mathlib.Tactic

/-!
# v282 Theorem 324: three theta-series identities for the unary-theta closed forms

For `0 < |q| < 1` let `J = Σ_{n∈ℤ} (−1)ⁿ(n + 1)q^{n(n+1)/2}` (`= (q; q)_∞³`, Jacobi),
`R₁ = Σ_{n∈ℤ} (10n + 1)q^{n(5n+1)/2}`, `R₃ = Σ_{n∈ℤ} (10n + 3)q^{n(5n+3)/2}` and
`T(A, B) = Σ_{t∈ℤ} (−1)ᵗq^{10t² + Bt + A}`, `W_r = Σ_{k∈ℤ} (−1)ᵏq^{k(5k+2r−1)/2}`. Then

* `n77_u4_E1`: `J·ϑ₄(q²) = T(0, 2)R₁ − T(1, −6)R₃`;
* `n77_u4_E2`: `2J·Σ(−1)ˢq^{2s²+s} = c₂R₃ − c₀R₁` with `c₀ = T(1, 7) − T(7, 17)`,
  `c₂ = T(0, −1) − T(2, 9)`;
* `n77_u4_E3`: `Σ_n q^{n(n+1)/2}·ϑ₄(q²) = 2T(0, 2)W₁ + 2T(1, −6)W₂`.

These are the values at `x = −1` (first derivative) and `x = 1` of the two-variable identities
`(1 + x)P(x)Θ(x) = M₀F₀(x) + M₂F₁(x)` of the modular-free route (`P` a product of four
`q`-Pochhammer symbols in `x`, `F₀`, `F₁` quintuple-type theta series in `x`), obtained here
directly: each left side is a double series over `(n, s) ∈ ℤ²`, which is regrouped along the
bijection `(r, k, t) ↦ (k + r − a − 4t, t + k)` from `Fin 5 × ℤ × ℤ` (`n77_u4_regroup`), after
which the summand splits into a function of `k` times a function of `t`.
-/

@[expose] public section

open Complex Finset Filter Topology
open scoped QTheory Real

noncomputable section

namespace MockTheta.N77

open QSeries.Analytic

variable {q : ℂ}

/-! ### Signs, summability -/

lemma n77_u4_negpow {m m' : ℤ} (h : m % 2 = m' % 2) : (-1 : ℂ) ^ m = (-1) ^ m' := by
  obtain ⟨c, hc⟩ : ∃ c, m = m' + 2 * c := ⟨(m - m') / 2, by omega⟩
  rw [hc, zpow_add₀ (by norm_num), zpow_mul]
  norm_num

lemma n77_u4_norm_negpow (m : ℤ) : ‖(-1 : ℂ) ^ m‖ = 1 := by
  rw [norm_zpow, norm_neg, norm_one, one_zpow]

lemma n77_u4_summ_abs {ρ : ℝ} (hρ0 : 0 ≤ ρ) (hρ : ρ < 1) :
    Summable fun n : ℤ ↦ ((|n| : ℝ) + 1) * ρ ^ n.natAbs := by
  have h1 := summable_pow_mul_geometric_of_norm_lt_one 1 (show ‖ρ‖ < 1 by
    rwa [Real.norm_of_nonneg hρ0])
  have h2 := summable_geometric_of_lt_one hρ0 hρ
  have h3 : Summable fun n : ℕ ↦ ((n : ℝ) + 1) * ρ ^ n :=
    (h1.add h2).congr fun n ↦ by simp; ring
  refine Summable.of_nat_of_neg ?_ ?_
  · refine h3.congr fun n ↦ ?_
    simp
  · refine h3.congr fun n ↦ ?_
    simp

/-- `Σ_n ‖w_n q^{e(n)}‖ < ∞` if `‖w_n‖ ≤ C(|n| + 1)` and `|n| ≤ e(n) + c`. -/
lemma n77_u4_summ (hq0 : q ≠ 0) (hq : ‖q‖ < 1) (w : ℤ → ℂ) (e : ℤ → ℤ) (c : ℤ) {C : ℝ}
    (hC : 0 ≤ C) (he : ∀ n, |n| ≤ e n + c) (hw : ∀ n, ‖w n‖ ≤ C * (|n| + 1)) :
    Summable fun n ↦ ‖w n * q ^ (e n)‖ := by
  set ρ := ‖q‖
  have hρ0 : 0 < ρ := norm_pos_iff.2 hq0
  refine Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun n ↦ ?_)
    ((n77_u4_summ_abs hρ0.le hq).mul_left (C * ρ ^ (-c)))
  rw [norm_mul, norm_zpow]
  have h1 : ρ ^ (e n) ≤ ρ ^ (|n| - c) :=
    zpow_le_zpow_right_of_le_one₀ hρ0 hq.le (by linarith [he n])
  have h2 : ρ ^ (|n| - c) = ρ ^ (-c) * ρ ^ n.natAbs := by
    rw [sub_eq_neg_add, zpow_add₀ hρ0.ne', ← Int.natCast_natAbs, zpow_natCast]
  have h3 : (0 : ℝ) ≤ ρ ^ (-c) := (zpow_pos hρ0 _).le
  calc ‖w n‖ * ρ ^ (e n) ≤ (C * (|n| + 1)) * ρ ^ (|n| - c) :=
        mul_le_mul (hw n) h1 (zpow_pos hρ0 _).le (by positivity)
    _ = C * ρ ^ (-c) * ((|(n : ℝ)| + 1) * ρ ^ n.natAbs) := by
        rw [h2]; simp only [Int.cast_abs]; ring

lemma n77_u4_half {x : ℤ} (h : Even x) : x / 2 * 2 = x := Int.ediv_mul_cancel h.two_dvd

lemma n77_u4_even_five (k r : ℤ) : Even (k * (5 * k + 2 * r - 1)) := by
  have h := Int.even_mul_succ_self k
  rw [show k * (5 * k + 2 * r - 1) = k * (k + 1) + 2 * (2 * k ^ 2 + r * k - k) by ring]
  exact h.add (even_two_mul _)

/-- `|n| ≤ n(n+1)/2 + 1`. -/
lemma n77_u4_tri_ge (n : ℤ) : |n| ≤ n * (n + 1) / 2 + 1 := by
  have h := n77_u4_half (Int.even_mul_succ_self n)
  set T := n * (n + 1) / 2
  rcases le_or_gt 0 n with hn | hn
  · rw [abs_of_nonneg hn]; nlinarith [sq_nonneg (n - 1)]
  · have : 0 ≤ (n + 1) * (n + 2) := by
      rcases le_or_gt n (-2) with h2 | h2
      · nlinarith
      · nlinarith
    rw [abs_of_neg hn]; nlinarith

/-- `|t| ≤ at² + Bt + A + (M + 1)²` for `a ≥ 1`, `|B| ≤ M`, `A ≥ 0`. -/
lemma n77_u4_quad_ge (t a A B M : ℤ) (ha : 1 ≤ a) (hA : 0 ≤ A) (hB : -M ≤ B ∧ B ≤ M) :
    |t| ≤ a * t ^ 2 + B * t + A + (M + 1) ^ 2 := by
  have h1 : 0 ≤ (a - 1) * t ^ 2 := mul_nonneg (by linarith) (sq_nonneg t)
  have h2 := sq_nonneg (2 * t - (M + 1))
  have h3 := sq_nonneg (2 * t + (M + 1))
  rcases le_or_gt 0 t with ht | ht
  · have : 0 ≤ (B + M) * t := mul_nonneg (by linarith) ht
    rw [abs_of_nonneg ht]; nlinarith
  · have : 0 ≤ (M - B) * (-t) := mul_nonneg (by linarith) (by linarith)
    rw [abs_of_neg ht]; nlinarith

/-- `|k| ≤ k(5k + 2r − 1)/2 + 2` for `0 ≤ r ≤ 4`. -/
lemma n77_u4_five_ge (k r : ℤ) (hr : 0 ≤ r ∧ r ≤ 4) : |k| ≤ k * (5 * k + 2 * r - 1) / 2 + 2 := by
  have h := n77_u4_half (n77_u4_even_five k r)
  set T := k * (5 * k + 2 * r - 1) / 2
  rcases le_or_gt 0 k with hk | hk
  · have : 0 ≤ r * k := mul_nonneg hr.1 hk
    rw [abs_of_nonneg hk]; nlinarith [sq_nonneg (k - 1)]
  · have : 4 * k ≤ r * k := by nlinarith
    have : 0 ≤ (k + 1) * (5 * k + 4) := by
      rcases le_or_gt k (-1) with h2 | h2
      · nlinarith
      · nlinarith
    rw [abs_of_neg hk]; nlinarith

/-! ### The regrouping `(r, k, t) ↦ (k + r − a − 4t, t + k)` -/

/-- The bijection `Fin 5 × ℤ × ℤ ≃ ℤ × ℤ`, `(r, k, t) ↦ (k + r − a − 4t, t + k)`; the inverse
puts `j = n + a + 4s = 5k + r`. -/
def n77_u4_e (a : ℤ) : Fin 5 × ℤ × ℤ ≃ ℤ × ℤ where
  toFun p := (p.2.1 + ((p.1 : ℕ) : ℤ) - a - 4 * p.2.2, p.2.2 + p.2.1)
  invFun p := (⟨((p.1 + a + 4 * p.2) % 5).toNat, by omega⟩, (p.1 + a + 4 * p.2) / 5,
    p.2 - (p.1 + a + 4 * p.2) / 5)
  left_inv p := by
    rcases p with ⟨r, k, t⟩
    have := r.isLt
    simp only [Prod.mk.injEq, Fin.ext_iff]
    refine ⟨?_, ?_, ?_⟩ <;> omega
  right_inv p := by
    rcases p with ⟨n, s⟩
    simp only [Prod.mk.injEq]
    refine ⟨?_, ?_⟩ <;> omega

lemma n77_u4_e_apply (a : ℤ) (r : Fin 5) (k t : ℤ) :
    n77_u4_e a (r, k, t) = (k + ((r : ℕ) : ℤ) - a - 4 * t, t + k) := rfl

/-- **Regrouping.** If `Σ F = S` over `ℤ²` and `F(k + r − a − 4t, t + k) = h_r(k)g_r(t)` with
absolutely summable `h_r`, `g_r`, then `S = Σ_{r<5} (Σ_k h_r(k))(Σ_t g_r(t))`. -/
lemma n77_u4_regroup (a : ℤ) {F : ℤ × ℤ → ℂ} {S : ℂ} (hF : HasSum F S) (h g : Fin 5 → ℤ → ℂ)
    (hh : ∀ r, Summable fun k ↦ ‖h r k‖) (hg : ∀ r, Summable fun t ↦ ‖g r t‖)
    (hfac : ∀ (r : Fin 5) k t, F (k + ((r : ℕ) : ℤ) - a - 4 * t, t + k) = h r k * g r t) :
    S = ∑ r, (∑' k, h r k) * (∑' t, g r t) := by
  have h1 := (n77_u4_e a).hasSum_iff.2 hF
  have hfib : ∀ r, HasSum (fun p : ℤ × ℤ ↦ (F ∘ n77_u4_e a) (r, p))
      ((∑' k, h r k) * (∑' t, g r t)) := fun r ↦ by
    have := (hh r).of_norm.hasSum.mul (hg r).of_norm.hasSum
      (summable_mul_of_summable_norm (hh r) (hg r))
    refine this.congr_fun fun p ↦ ?_
    rw [Function.comp_apply, n77_u4_e_apply, hfac]
  exact (h1.prod_fiberwise hfib).unique (hasSum_fintype _)

/-! ### The left sides -/

/-- `J = Σ_{n∈ℤ} (−1)ⁿ(n + 1)q^{n(n+1)/2}`. -/
def n77_u4_J (q : ℂ) : ℂ := ∑' n : ℤ, (-1 : ℂ) ^ n * ((n + 1 : ℤ) : ℂ) * q ^ (n * (n + 1) / 2)

lemma n77_u4_summ_J (hq0 : q ≠ 0) (hq : ‖q‖ < 1) :
    Summable fun n : ℤ ↦ ‖(-1 : ℂ) ^ n * ((n + 1 : ℤ) : ℂ) * q ^ (n * (n + 1) / 2)‖ :=
  n77_u4_summ hq0 hq (fun n ↦ (-1 : ℂ) ^ n * ((n + 1 : ℤ) : ℂ)) (fun n ↦ n * (n + 1) / 2) 1
    zero_le_one n77_u4_tri_ge fun n ↦ by
      rw [norm_mul, n77_u4_norm_negpow, one_mul, one_mul, Complex.norm_intCast]
      push_cast
      exact (abs_add_le _ _).trans (by simp)

lemma n77_u4_summ_tri (hq0 : q ≠ 0) (hq : ‖q‖ < 1) (σ : ℂ) (hσ : ‖σ‖ = 1) :
    Summable fun n : ℤ ↦ ‖σ ^ n * q ^ (n * (n + 1) / 2)‖ :=
  n77_u4_summ hq0 hq (fun n ↦ σ ^ n) (fun n ↦ n * (n + 1) / 2) 1 zero_le_one n77_u4_tri_ge
    fun n ↦ by
      rw [norm_zpow, hσ, one_zpow, one_mul]
      have := abs_nonneg (n : ℝ)
      simp only [Int.cast_abs]
      linarith

/-- `Σ_{n∈ℤ} (−1)ⁿq^{n(n+1)/2} = 0` (the terms `n` and `−1 − n` cancel). -/
lemma n77_u4_alt_tri (hq0 : q ≠ 0) (hq : ‖q‖ < 1) :
    HasSum (fun n : ℤ ↦ (-1 : ℂ) ^ n * q ^ (n * (n + 1) / 2)) 0 := by
  set f := fun n : ℤ ↦ (-1 : ℂ) ^ n * q ^ (n * (n + 1) / 2)
  have hs : Summable f := (n77_u4_summ_tri hq0 hq (-1) (by simp)).of_norm
  have he : ∑' n, f n = ∑' n, f (-1 - n) := ((Equiv.subLeft (-1 : ℤ)).tsum_eq f).symm
  have hn : ∀ n, f (-1 - n) = -f n := fun n ↦ by
    simp only [f]
    rw [n77_u4_negpow (m := -1 - n) (m' := n + 1) (by omega), zpow_add_one₀ (by norm_num),
      show (-1 - n) * (-1 - n + 1) = n * (n + 1) by ring]
    ring
  simp only [hn, tsum_neg] at he
  have : ∑' n, f n = 0 := by linear_combination he / 2
  rw [← this]; exact hs.hasSum

/-- `Σ_{n,s} (−1)ⁿ(n + 1 + c(s))q^{n(n+1)/2}u(s) = J·Σ_s u(s)`. -/
lemma n77_u4_split (hq0 : q ≠ 0) (hq : ‖q‖ < 1) (u : ℤ → ℂ) (c : ℤ → ℤ)
    (hu : Summable fun s ↦ ‖u s‖) (hcu : Summable fun s ↦ ‖(c s : ℂ) * u s‖) :
    HasSum (fun p : ℤ × ℤ ↦ (-1 : ℂ) ^ p.1 * ((p.1 + 1 + c p.2 : ℤ) : ℂ) *
      q ^ (p.1 * (p.1 + 1) / 2) * u p.2) (n77_u4_J q * ∑' s, u s) := by
  have hJ := n77_u4_summ_J hq0 hq
  have hb := n77_u4_summ_tri hq0 hq (-1) (by simp)
  have h1 := hJ.of_norm.hasSum.mul hu.of_norm.hasSum (summable_mul_of_summable_norm hJ hu)
  have h2 := (n77_u4_alt_tri hq0 hq).mul hcu.of_norm.hasSum (summable_mul_of_summable_norm hb hcu)
  rw [zero_mul] at h2
  convert h1.add h2 using 1
  · funext p
    push_cast
    ring
  · rw [n77_u4_J, add_zero]

/-! ### The series `V_r`, `W_r`, `T(A, B)`, `R₁`, `R₃` -/

/-- `V_r = Σ_{k∈ℤ} (5k + r)q^{k(5k+2r−1)/2}`. -/
def n77_u4_V (q : ℂ) (r : ℤ) : ℂ :=
  ∑' k : ℤ, ((5 * k + r : ℤ) : ℂ) * q ^ (k * (5 * k + 2 * r - 1) / 2)

/-- `W_r = Σ_{k∈ℤ} (−1)ᵏq^{k(5k+2r−1)/2}`. -/
def n77_u4_W (q : ℂ) (r : ℤ) : ℂ := ∑' k : ℤ, (-1 : ℂ) ^ k * q ^ (k * (5 * k + 2 * r - 1) / 2)

/-- `T(A, B) = Σ_{t∈ℤ} (−1)ᵗq^{10t² + Bt + A}`. -/
def n77_u4_T (q : ℂ) (A B : ℤ) : ℂ := ∑' t : ℤ, (-1 : ℂ) ^ t * q ^ (10 * t ^ 2 + B * t + A)

/-- `R₁ = Σ_{n∈ℤ} (10n + 1)q^{n(5n+1)/2}`. -/
def n77_u4_R1 (q : ℂ) : ℂ := ∑' n : ℤ, ((10 * n + 1 : ℤ) : ℂ) * q ^ (n * (5 * n + 1) / 2)

/-- `R₃ = Σ_{n∈ℤ} (10n + 3)q^{n(5n+3)/2}`. -/
def n77_u4_R3 (q : ℂ) : ℂ := ∑' n : ℤ, ((10 * n + 3 : ℤ) : ℂ) * q ^ (n * (5 * n + 3) / 2)

lemma n77_u4_summ_V (hq0 : q ≠ 0) (hq : ‖q‖ < 1) (r : ℤ) (hr : 0 ≤ r ∧ r ≤ 4) :
    Summable fun k : ℤ ↦ ‖((5 * k + r : ℤ) : ℂ) * q ^ (k * (5 * k + 2 * r - 1) / 2)‖ :=
  n77_u4_summ hq0 hq (fun k ↦ ((5 * k + r : ℤ) : ℂ)) _ 2 (C := 5) (by norm_num)
    (fun k ↦ n77_u4_five_ge k r hr) fun k ↦ by
      rw [Complex.norm_intCast]
      push_cast
      have := abs_add_le (5 * (k : ℝ)) r
      rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 5)] at this
      have h4 : |(r : ℝ)| ≤ 4 := by
        rw [abs_le]; constructor <;> exact_mod_cast (by omega)
      linarith

lemma n77_u4_summ_W (hq0 : q ≠ 0) (hq : ‖q‖ < 1) (r : ℤ) (hr : 0 ≤ r ∧ r ≤ 4) :
    Summable fun k : ℤ ↦ ‖(-1 : ℂ) ^ k * q ^ (k * (5 * k + 2 * r - 1) / 2)‖ :=
  n77_u4_summ hq0 hq (fun k ↦ (-1 : ℂ) ^ k) _ 2 (C := 1) (by norm_num)
    (fun k ↦ n77_u4_five_ge k r hr) fun k ↦ by
      rw [n77_u4_norm_negpow, one_mul]
      have := abs_nonneg (k : ℝ)
      simp only [Int.cast_abs]
      linarith

/-- Summability of `Σ_t w_t(−1)ᵗq^{at² + Bt + A}` for `‖w_t‖ ≤ C(|t| + 1)`. -/
lemma n77_u4_summ_quad (hq0 : q ≠ 0) (hq : ‖q‖ < 1) (w : ℤ → ℂ) {C : ℝ} (hC : 0 ≤ C)
    (hw : ∀ t, ‖w t‖ ≤ C * (|t| + 1)) (a A B M : ℤ) (ha : 1 ≤ a) (hA : 0 ≤ A)
    (hB : -M ≤ B ∧ B ≤ M) :
    Summable fun t : ℤ ↦ ‖w t * ((-1 : ℂ) ^ t * q ^ (a * t ^ 2 + B * t + A))‖ := by
  have := n77_u4_summ hq0 hq (fun t ↦ w t * (-1 : ℂ) ^ t) (fun t ↦ a * t ^ 2 + B * t + A)
    ((M + 1) ^ 2) hC (fun t ↦ n77_u4_quad_ge t a A B M ha hA hB) fun t ↦ by
      rw [norm_mul, n77_u4_norm_negpow, mul_one]; exact hw t
  refine this.congr fun t ↦ ?_
  rw [mul_assoc]

lemma n77_u4_summ_T (hq0 : q ≠ 0) (hq : ‖q‖ < 1) (A B : ℤ) (hA : 0 ≤ A)
    (hB : -17 ≤ B ∧ B ≤ 17) :
    Summable fun t : ℤ ↦ ‖(-1 : ℂ) ^ t * q ^ (10 * t ^ 2 + B * t + A)‖ := by
  have := n77_u4_summ_quad hq0 hq (fun _ ↦ 1) (C := 1) zero_le_one (fun t ↦ by
    rw [norm_one]; have := abs_nonneg (t : ℝ); simp only [Int.cast_abs]; linarith)
    10 A B 17 (by norm_num) hA hB
  simpa using this

/-- `T(A, B) = (−1)ᶜT(10c² + Bc + A, −20c − B)` (`t ↦ c − t`). -/
lemma n77_u4_T_refl (c A B : ℤ) :
    n77_u4_T q A B = (-1 : ℂ) ^ c * n77_u4_T q (10 * c ^ 2 + B * c + A) (-20 * c - B) := by
  rw [n77_u4_T, ← (Equiv.subLeft c).tsum_eq, n77_u4_T, ← tsum_mul_left]
  refine tsum_congr fun t ↦ ?_
  simp only [Equiv.subLeft_apply]
  rw [n77_u4_negpow (m := c - t) (m' := c + t) (by omega), zpow_add₀ (by norm_num)]
  rw [show 10 * (c - t) ^ 2 + B * (c - t) + A =
    10 * t ^ 2 + (-20 * c - B) * t + (10 * c ^ 2 + B * c + A) by ring]
  ring

/-- `T(A + d, B) = q^d T(A, B)`. -/
lemma n77_u4_T_shift (hq0 : q ≠ 0) (A B d : ℤ) :
    n77_u4_T q (A + d) B = q ^ d * n77_u4_T q A B := by
  rw [n77_u4_T, n77_u4_T, ← tsum_mul_left]
  refine tsum_congr fun t ↦ ?_
  rw [show 10 * t ^ 2 + B * t + (A + d) = (10 * t ^ 2 + B * t + A) + d by ring,
    zpow_add₀ hq0]
  ring

/-- `R₁ = V₁ − V₀`. -/
lemma n77_u4_R1_eq (hq0 : q ≠ 0) (hq : ‖q‖ < 1) : n77_u4_R1 q = n77_u4_V q 1 - n77_u4_V q 0 := by
  have h0 : n77_u4_V q 0 = ∑' k : ℤ, ((-5 * k : ℤ) : ℂ) * q ^ (k * (5 * k + 1) / 2) := by
    rw [n77_u4_V, ← (Equiv.neg ℤ).tsum_eq]
    refine tsum_congr fun k ↦ ?_
    simp only [Equiv.neg_apply]
    congr 2
    · ring
    · ring_nf
  have hs0 : Summable fun k : ℤ ↦ ((-5 * k : ℤ) : ℂ) * q ^ (k * (5 * k + 1) / 2) := by
    have := (n77_u4_summ_V hq0 hq 0 (by norm_num)).of_norm.comp_injective neg_injective
    refine this.congr fun k ↦ ?_
    simp only [Function.comp_apply]
    congr 2
    · ring
    · ring_nf
  have hs1 := (n77_u4_summ_V hq0 hq 1 (by norm_num)).of_norm
  rw [h0, n77_u4_V, ← hs1.tsum_sub hs0, n77_u4_R1]
  refine tsum_congr fun k ↦ ?_
  rw [show k * (5 * k + 2 * 1 - 1) / 2 = k * (5 * k + 1) / 2 by ring_nf, ← sub_mul]
  congr 1
  push_cast; ring

/-- `R₃ = V₂ − qV₄`. -/
lemma n77_u4_R3_eq (hq0 : q ≠ 0) (hq : ‖q‖ < 1) :
    n77_u4_R3 q = n77_u4_V q 2 - q * n77_u4_V q 4 := by
  have hterm : ∀ k : ℤ, q * (((5 * (-1 - k) + 4 : ℤ) : ℂ) *
      q ^ ((-1 - k) * (5 * (-1 - k) + 2 * 4 - 1) / 2)) =
      ((-5 * k - 1 : ℤ) : ℂ) * q ^ (k * (5 * k + 3) / 2) := fun k ↦ by
    have e : (-1 - k) * (5 * (-1 - k) + 2 * 4 - 1) / 2 = k * (5 * k + 3) / 2 - 1 := by
      have := n77_u4_half (n77_u4_even_five k 2)
      have := n77_u4_half (n77_u4_even_five (-1 - k) 4)
      ring_nf at *
      omega
    rw [e, zpow_sub_one₀ hq0]
    push_cast
    field_simp
    ring
  have h4 : q * n77_u4_V q 4 = ∑' k : ℤ, ((-5 * k - 1 : ℤ) : ℂ) * q ^ (k * (5 * k + 3) / 2) := by
    rw [n77_u4_V, ← (Equiv.subLeft (-1 : ℤ)).tsum_eq, ← tsum_mul_left]
    exact tsum_congr fun k ↦ hterm k
  have hs4 : Summable fun k : ℤ ↦ ((-5 * k - 1 : ℤ) : ℂ) * q ^ (k * (5 * k + 3) / 2) := by
    have := ((n77_u4_summ_V hq0 hq 4 (by norm_num)).of_norm.comp_injective
      (Equiv.subLeft (-1 : ℤ)).injective).mul_left q
    exact this.congr fun k ↦ hterm k
  have hs2 := (n77_u4_summ_V hq0 hq 2 (by norm_num)).of_norm
  rw [h4, n77_u4_V, ← hs2.tsum_sub hs4, n77_u4_R3]
  refine tsum_congr fun k ↦ ?_
  rw [show k * (5 * k + 2 * 2 - 1) / 2 = k * (5 * k + 3) / 2 by ring_nf, ← sub_mul]
  congr 1
  push_cast; ring

/-! ### `E1` -/

/-- `ϑ₄(0, q²) = Σ_{s∈ℤ} (−1)ˢq^{2s²}`. -/
def n77_u4_th4b (q : ℂ) : ℂ := ∑' s : ℤ, (-1 : ℂ) ^ s * q ^ (2 * s ^ 2)

lemma n77_u4_bound_one (t : ℤ) : ‖(1 : ℂ)‖ ≤ 1 * (|t| + 1) := by
  rw [norm_one]; have := abs_nonneg (t : ℝ); simp only [Int.cast_abs]; linarith

lemma n77_u4_bound_lin (a b : ℤ) (t : ℤ) :
    ‖((a * t + b : ℤ) : ℂ)‖ ≤ (|a| + |b| : ℝ) * (|t| + 1) := by
  rw [Complex.norm_intCast]
  push_cast
  have h1 := abs_add_le ((a : ℝ) * t) b
  rw [abs_mul] at h1
  have h2 := abs_nonneg (a : ℝ)
  have h3 := abs_nonneg (b : ℝ)
  have h4 := abs_nonneg (t : ℝ)
  nlinarith

/-- Summability of `Σ_t (at + b)(−1)ᵗq^{2t² + Bt + A}` (`|B| ≤ 3`, `A ≥ 0`). -/
lemma n77_u4_summ_u (hq0 : q ≠ 0) (hq : ‖q‖ < 1) (a b A B : ℤ) (hA : 0 ≤ A)
    (hB : -3 ≤ B ∧ B ≤ 3) :
    Summable fun t : ℤ ↦ ‖((a * t + b : ℤ) : ℂ) * ((-1 : ℂ) ^ t * q ^ (2 * t ^ 2 + B * t + A))‖ :=
  n77_u4_summ_quad hq0 hq _ (by positivity) (n77_u4_bound_lin a b) 2 A B 3 (by norm_num) hA hB

lemma n77_u4_fin_bd (r : Fin 5) : 0 ≤ ((r : ℕ) : ℤ) ∧ ((r : ℕ) : ℤ) ≤ 4 := by
  have := r.isLt; omega

lemma n77_u4_choose_nonneg {R : ℤ} (h : 0 ≤ R) : 0 ≤ R * (R - 1) / 2 := by
  rcases (show R = 0 ∨ 1 ≤ R by omega) with h0 | h1
  · simp [h0]
  · exact Int.ediv_nonneg (mul_nonneg h (by linarith)) (by norm_num)

lemma n77_u4_summ_g (hq0 : q ≠ 0) (hq : ‖q‖ < 1) (σ : ℂ) (A B : ℤ) (hA : 0 ≤ A)
    (hB : -17 ≤ B ∧ B ≤ 17) :
    Summable fun t : ℤ ↦ ‖σ * ((-1 : ℂ) ^ t * q ^ (10 * t ^ 2 + B * t + A))‖ :=
  ((n77_u4_summ_T hq0 hq A B hA hB).mul_left ‖σ‖).congr fun _ ↦ (norm_mul _ _).symm

/-- **`E1`**: `J·ϑ₄(q²) = T(0, 2)R₁ − T(1, −6)R₃`. -/
theorem n77_u4_E1 (hq0 : q ≠ 0) (hq : ‖q‖ < 1) :
    n77_u4_J q * n77_u4_th4b q =
      n77_u4_T q 0 2 * n77_u4_R1 q - n77_u4_T q 1 (-6) * n77_u4_R3 q := by
  have hu : Summable fun s : ℤ ↦ ‖(-1 : ℂ) ^ s * q ^ (2 * s ^ 2)‖ := by
    have := n77_u4_summ_u hq0 hq 0 1 0 0 le_rfl (by norm_num)
    refine this.congr fun s ↦ ?_
    simp
  have hcu : Summable fun s : ℤ ↦ ‖((4 * s : ℤ) : ℂ) * ((-1 : ℂ) ^ s * q ^ (2 * s ^ 2))‖ := by
    have := n77_u4_summ_u hq0 hq 4 0 0 0 le_rfl (by norm_num)
    refine this.congr fun s ↦ ?_
    simp
  have hF := n77_u4_split hq0 hq (fun s ↦ (-1 : ℂ) ^ s * q ^ (2 * s ^ 2)) (fun s ↦ 4 * s) hu hcu
  have key := n77_u4_regroup 1 hF
    (fun r k ↦ ((5 * k + ((r : ℕ) : ℤ) : ℤ) : ℂ) * q ^ (k * (5 * k + 2 * ((r : ℕ) : ℤ) - 1) / 2))
    (fun r t ↦ (-1 : ℂ) ^ (((r : ℕ) : ℤ) + 1) * ((-1 : ℂ) ^ t *
      q ^ (10 * t ^ 2 + (2 - 4 * ((r : ℕ) : ℤ)) * t + ((r : ℕ) : ℤ) * (((r : ℕ) : ℤ) - 1) / 2)))
    (fun r ↦ n77_u4_summ_V hq0 hq _ (n77_u4_fin_bd r))
    (fun r ↦ n77_u4_summ_g hq0 hq _ _ _ (n77_u4_choose_nonneg (n77_u4_fin_bd r).1)
      (by have := n77_u4_fin_bd r; constructor <;> omega))
    (fun r k t ↦ by
      simp only
      set R := ((r : ℕ) : ℤ)
      have hw : ((k + R - 1 - 4 * t + 1 + 4 * (t + k) : ℤ) : ℂ) = ((5 * k + R : ℤ) : ℂ) := by
        congr 1; ring
      have hsg : (-1 : ℂ) ^ (k + R - 1 - 4 * t) * (-1) ^ (t + k) = (-1) ^ (R + 1) * (-1) ^ t := by
        rw [← zpow_add₀ (by norm_num), ← zpow_add₀ (by norm_num)]
        exact n77_u4_negpow (by omega)
      have hqq : q ^ ((k + R - 1 - 4 * t) * (k + R - 1 - 4 * t + 1) / 2) * q ^ (2 * (t + k) ^ 2) =
          q ^ (k * (5 * k + 2 * R - 1) / 2) *
            q ^ (10 * t ^ 2 + (2 - 4 * R) * t + R * (R - 1) / 2) := by
        rw [← zpow_add₀ hq0, ← zpow_add₀ hq0]
        congr 1
        obtain ⟨m1, h1⟩ := Int.even_mul_succ_self (k + R - 1 - 4 * t)
        obtain ⟨m2, h2⟩ := n77_u4_even_five k R
        obtain ⟨m3, h3⟩ := Int.even_mul_pred_self R
        ring_nf at h1 h2 h3 ⊢
        omega
      rw [hw]
      linear_combination (((5 * k + R : ℤ) : ℂ) *
        (q ^ ((k + R - 1 - 4 * t) * (k + R - 1 - 4 * t + 1) / 2) * q ^ (2 * (t + k) ^ 2))) * hsg +
        (((5 * k + R : ℤ) : ℂ) * ((-1) ^ (R + 1) * (-1) ^ t)) * hqq)
  rw [Fin.sum_univ_five] at key
  simp only [tsum_mul_left] at key
  have eV : ∀ R : ℤ, (∑' k : ℤ, ((5 * k + R : ℤ) : ℂ) * q ^ (k * (5 * k + 2 * R - 1) / 2)) =
    n77_u4_V q R := fun _ ↦ rfl
  have eT : ∀ R : ℤ,
      (∑' t : ℤ, (-1 : ℂ) ^ t * q ^ (10 * t ^ 2 + (2 - 4 * R) * t + R * (R - 1) / 2)) =
    n77_u4_T q (R * (R - 1) / 2) (2 - 4 * R) := fun _ ↦ rfl
  simp only [eV, eT] at key
  norm_num at key
  have t1 := n77_u4_T_refl (q := q) 0 0 (-2)
  have t3 := n77_u4_T_refl (q := q) 1 3 (-10)
  have t4 := n77_u4_T_refl (q := q) 1 6 (-14)
  have t5 := n77_u4_T_shift hq0 (q := q) 1 (-6) 1
  norm_num at t1 t3 t4 t5
  rw [n77_u4_th4b, key, n77_u4_R1_eq hq0 hq, n77_u4_R3_eq hq0 hq, t1, t4, t5]
  linear_combination (n77_u4_V q 3 / 2) * t3

/-! ### `E3` -/

/-- `Σ_{n∈ℤ} q^{n(n+1)/2}`. -/
def n77_u4_T1 (q : ℂ) : ℂ := ∑' n : ℤ, q ^ (n * (n + 1) / 2)

/-- `W₀ = W₁` (`k ↦ −k`). -/
lemma n77_u4_W0 : n77_u4_W q 0 = n77_u4_W q 1 := by
  rw [n77_u4_W, ← (Equiv.neg ℤ).tsum_eq, n77_u4_W]
  refine tsum_congr fun k ↦ ?_
  simp only [Equiv.neg_apply]
  rw [n77_u4_negpow (m := -k) (m' := k) (by omega)]
  congr 2
  ring_nf

/-- `qW₄ = −W₂` (`k ↦ −1 − k`). -/
lemma n77_u4_W4 (hq0 : q ≠ 0) : q * n77_u4_W q 4 = -n77_u4_W q 2 := by
  rw [n77_u4_W, ← (Equiv.subLeft (-1 : ℤ)).tsum_eq, n77_u4_W, ← tsum_mul_left, ← tsum_neg]
  refine tsum_congr fun k ↦ ?_
  simp only [Equiv.subLeft_apply]
  have e : (-1 - k) * (5 * (-1 - k) + 2 * 4 - 1) / 2 = k * (5 * k + 2 * 2 - 1) / 2 - 1 := by
    have := n77_u4_half (n77_u4_even_five k 2)
    have := n77_u4_half (n77_u4_even_five (-1 - k) 4)
    ring_nf at *
    omega
  rw [e, zpow_sub_one₀ hq0, n77_u4_negpow (m := -1 - k) (m' := k + 1) (by omega),
    zpow_add_one₀ (by norm_num)]
  field_simp

/-- **`E3`**: `Σ_n q^{n(n+1)/2}·ϑ₄(q²) = 2T(0, 2)W₁ + 2T(1, −6)W₂`. -/
theorem n77_u4_E3 (hq0 : q ≠ 0) (hq : ‖q‖ < 1) :
    n77_u4_T1 q * n77_u4_th4b q =
      2 * n77_u4_T q 0 2 * n77_u4_W q 1 + 2 * n77_u4_T q 1 (-6) * n77_u4_W q 2 := by
  have hu : Summable fun s : ℤ ↦ ‖(-1 : ℂ) ^ s * q ^ (2 * s ^ 2)‖ := by
    have := n77_u4_summ_u hq0 hq 0 1 0 0 le_rfl (by norm_num)
    refine this.congr fun s ↦ ?_
    simp
  have ht : Summable fun n : ℤ ↦ ‖q ^ (n * (n + 1) / 2)‖ := by
    have := n77_u4_summ_tri hq0 hq 1 (by simp)
    simpa using this
  have hF := ht.of_norm.hasSum.mul hu.of_norm.hasSum (summable_mul_of_summable_norm ht hu)
  have key := n77_u4_regroup 1 hF
    (fun r k ↦ (-1 : ℂ) ^ k * q ^ (k * (5 * k + 2 * ((r : ℕ) : ℤ) - 1) / 2))
    (fun r t ↦ (1 : ℂ) * ((-1 : ℂ) ^ t *
      q ^ (10 * t ^ 2 + (2 - 4 * ((r : ℕ) : ℤ)) * t + ((r : ℕ) : ℤ) * (((r : ℕ) : ℤ) - 1) / 2)))
    (fun r ↦ n77_u4_summ_W hq0 hq _ (n77_u4_fin_bd r))
    (fun r ↦ n77_u4_summ_g hq0 hq _ _ _ (n77_u4_choose_nonneg (n77_u4_fin_bd r).1)
      (by have := n77_u4_fin_bd r; constructor <;> omega))
    (fun r k t ↦ by
      simp only
      set R := ((r : ℕ) : ℤ)
      have hsg : (-1 : ℂ) ^ (t + k) = (-1) ^ k * (-1) ^ t := by
        rw [zpow_add₀ (by norm_num), mul_comm]
      have hqq : q ^ ((k + R - 1 - 4 * t) * (k + R - 1 - 4 * t + 1) / 2) * q ^ (2 * (t + k) ^ 2) =
          q ^ (k * (5 * k + 2 * R - 1) / 2) *
            q ^ (10 * t ^ 2 + (2 - 4 * R) * t + R * (R - 1) / 2) := by
        rw [← zpow_add₀ hq0, ← zpow_add₀ hq0]
        congr 1
        obtain ⟨m1, h1⟩ := Int.even_mul_succ_self (k + R - 1 - 4 * t)
        obtain ⟨m2, h2⟩ := n77_u4_even_five k R
        obtain ⟨m3, h3⟩ := Int.even_mul_pred_self R
        ring_nf at h1 h2 h3 ⊢
        omega
      rw [hsg]
      linear_combination ((-1) ^ k * (-1) ^ t : ℂ) * hqq)
  rw [Fin.sum_univ_five] at key
  simp only [one_mul] at key
  have eW : ∀ R : ℤ, (∑' k : ℤ, (-1 : ℂ) ^ k * q ^ (k * (5 * k + 2 * R - 1) / 2)) =
    n77_u4_W q R := fun _ ↦ rfl
  have eT : ∀ R : ℤ, (∑' t : ℤ, (-1 : ℂ) ^ t *
      q ^ (10 * t ^ 2 + (2 - 4 * R) * t + R * (R - 1) / 2)) =
    n77_u4_T q (R * (R - 1) / 2) (2 - 4 * R) := fun _ ↦ rfl
  simp only [eW, eT] at key
  norm_num at key
  have t1 := n77_u4_T_refl (q := q) 0 0 (-2)
  have t3 := n77_u4_T_refl (q := q) 1 3 (-10)
  have t4 := n77_u4_T_refl (q := q) 1 6 (-14)
  have t5 := n77_u4_T_shift hq0 (q := q) 1 (-6) 1
  norm_num at t1 t3 t4 t5
  have w4 := n77_u4_W4 hq0 (q := q)
  rw [n77_u4_T1, n77_u4_th4b, key, t1, t4, t5, n77_u4_W0]
  linear_combination (n77_u4_W q 3 / 2) * t3 - n77_u4_T q 1 (-6) * w4

/-! ### `E2` -/

/-- `C = Σ_{s∈ℤ} (−1)ˢq^{2s²+s}`. -/
def n77_u4_C (q : ℂ) : ℂ := ∑' s : ℤ, (-1 : ℂ) ^ s * q ^ (2 * s ^ 2 + s)

lemma n77_u4_fin_A1 (r : Fin 5) :
    0 ≤ ((r : ℕ) : ℤ) * (((r : ℕ) : ℤ) - 3) / 2 + 1 := by
  have := n77_u4_fin_bd r
  generalize ((r : ℕ) : ℤ) = R at *
  obtain ⟨h0, h4⟩ := this
  interval_cases R <;> norm_num

lemma n77_u4_fin_A2 (r : Fin 5) :
    0 ≤ ((r : ℕ) : ℤ) * (((r : ℕ) : ℤ) - 7) / 2 + 7 := by
  have := n77_u4_fin_bd r
  generalize ((r : ℕ) : ℤ) = R at *
  obtain ⟨h0, h4⟩ := this
  interval_cases R <;> norm_num

/-- **`E2`**: `2J·C = (T(0, −1) − T(2, 9))R₃ − (T(1, 7) − T(7, 17))R₁`. -/
theorem n77_u4_E2 (hq0 : q ≠ 0) (hq : ‖q‖ < 1) :
    2 * n77_u4_J q * n77_u4_C q = (n77_u4_T q 0 (-1) - n77_u4_T q 2 9) * n77_u4_R3 q -
      (n77_u4_T q 1 7 - n77_u4_T q 7 17) * n77_u4_R1 q := by
  have huA : Summable fun s : ℤ ↦ ‖(-1 : ℂ) ^ s * q ^ (2 * s ^ 2 + s)‖ := by
    have := n77_u4_summ_u hq0 hq 0 1 0 1 le_rfl (by norm_num)
    refine this.congr fun s ↦ ?_
    simp
  have hcuA :
      Summable fun s : ℤ ↦ ‖((4 * s + 1 : ℤ) : ℂ) * ((-1 : ℂ) ^ s * q ^ (2 * s ^ 2 + s))‖ := by
    have := n77_u4_summ_u hq0 hq 4 1 0 1 le_rfl (by norm_num)
    refine this.congr fun s ↦ ?_
    simp
  have huB : Summable fun s : ℤ ↦ ‖(-1 : ℂ) ^ s * q ^ (2 * s ^ 2 + 3 * s + 1)‖ := by
    have := n77_u4_summ_u hq0 hq 0 1 1 3 zero_le_one (by norm_num)
    refine this.congr fun s ↦ ?_
    simp
  have hcuB : Summable fun s : ℤ ↦
      ‖((4 * s + 3 : ℤ) : ℂ) * ((-1 : ℂ) ^ s * q ^ (2 * s ^ 2 + 3 * s + 1))‖ := by
    have := n77_u4_summ_u hq0 hq 4 3 1 3 zero_le_one (by norm_num)
    refine this.congr fun s ↦ ?_
    simp
  have hFA := n77_u4_split hq0 hq (fun s ↦ (-1 : ℂ) ^ s * q ^ (2 * s ^ 2 + s)) (fun s ↦ 4 * s + 1)
    huA hcuA
  have hFB := n77_u4_split hq0 hq (fun s ↦ (-1 : ℂ) ^ s * q ^ (2 * s ^ 2 + 3 * s + 1))
    (fun s ↦ 4 * s + 3) huB hcuB
  have keyA := n77_u4_regroup 2 hFA
    (fun r k ↦ ((5 * k + ((r : ℕ) : ℤ) : ℤ) : ℂ) * q ^ (k * (5 * k + 2 * ((r : ℕ) : ℤ) - 1) / 2))
    (fun r t ↦ (-1 : ℂ) ^ ((r : ℕ) : ℤ) * ((-1 : ℂ) ^ t *
      q ^ (10 * t ^ 2 + (7 - 4 * ((r : ℕ) : ℤ)) * t +
        (((r : ℕ) : ℤ) * (((r : ℕ) : ℤ) - 3) / 2 + 1))))
    (fun r ↦ n77_u4_summ_V hq0 hq _ (n77_u4_fin_bd r))
    (fun r ↦ n77_u4_summ_g hq0 hq _ _ _ (n77_u4_fin_A1 r)
      (by have := n77_u4_fin_bd r; constructor <;> omega))
    (fun r k t ↦ by
      simp only
      set R := ((r : ℕ) : ℤ)
      have hw : ((k + R - 2 - 4 * t + 1 + (4 * (t + k) + 1) : ℤ) : ℂ) = ((5 * k + R : ℤ) : ℂ) := by
        congr 1; ring
      have hsg : (-1 : ℂ) ^ (k + R - 2 - 4 * t) * (-1) ^ (t + k) = (-1) ^ R * (-1) ^ t := by
        rw [← zpow_add₀ (by norm_num), ← zpow_add₀ (by norm_num)]
        exact n77_u4_negpow (by omega)
      have hqq : q ^ ((k + R - 2 - 4 * t) * (k + R - 2 - 4 * t + 1) / 2) *
          q ^ (2 * (t + k) ^ 2 + (t + k)) = q ^ (k * (5 * k + 2 * R - 1) / 2) *
            q ^ (10 * t ^ 2 + (7 - 4 * R) * t + (R * (R - 3) / 2 + 1)) := by
        rw [← zpow_add₀ hq0, ← zpow_add₀ hq0]
        congr 1
        obtain ⟨m1, h1⟩ := Int.even_mul_succ_self (k + R - 2 - 4 * t)
        obtain ⟨m2, h2⟩ := n77_u4_even_five k R
        obtain ⟨m3, h3⟩ := Int.even_mul_succ_self R
        ring_nf at h1 h2 h3 ⊢
        omega
      rw [hw]
      linear_combination (((5 * k + R : ℤ) : ℂ) *
        (q ^ ((k + R - 2 - 4 * t) * (k + R - 2 - 4 * t + 1) / 2) *
          q ^ (2 * (t + k) ^ 2 + (t + k)))) * hsg +
        (((5 * k + R : ℤ) : ℂ) * ((-1) ^ R * (-1) ^ t)) * hqq)
  have keyB := n77_u4_regroup 4 hFB
    (fun r k ↦ ((5 * k + ((r : ℕ) : ℤ) : ℤ) : ℂ) * q ^ (k * (5 * k + 2 * ((r : ℕ) : ℤ) - 1) / 2))
    (fun r t ↦ (-1 : ℂ) ^ ((r : ℕ) : ℤ) * ((-1 : ℂ) ^ t *
      q ^ (10 * t ^ 2 + (17 - 4 * ((r : ℕ) : ℤ)) * t +
        (((r : ℕ) : ℤ) * (((r : ℕ) : ℤ) - 7) / 2 + 7))))
    (fun r ↦ n77_u4_summ_V hq0 hq _ (n77_u4_fin_bd r))
    (fun r ↦ n77_u4_summ_g hq0 hq _ _ _ (n77_u4_fin_A2 r)
      (by have := n77_u4_fin_bd r; constructor <;> omega))
    (fun r k t ↦ by
      simp only
      set R := ((r : ℕ) : ℤ)
      have hw : ((k + R - 4 - 4 * t + 1 + (4 * (t + k) + 3) : ℤ) : ℂ) = ((5 * k + R : ℤ) : ℂ) := by
        congr 1; ring
      have hsg : (-1 : ℂ) ^ (k + R - 4 - 4 * t) * (-1) ^ (t + k) = (-1) ^ R * (-1) ^ t := by
        rw [← zpow_add₀ (by norm_num), ← zpow_add₀ (by norm_num)]
        exact n77_u4_negpow (by omega)
      have hqq : q ^ ((k + R - 4 - 4 * t) * (k + R - 4 - 4 * t + 1) / 2) *
          q ^ (2 * (t + k) ^ 2 + 3 * (t + k) + 1) = q ^ (k * (5 * k + 2 * R - 1) / 2) *
            q ^ (10 * t ^ 2 + (17 - 4 * R) * t + (R * (R - 7) / 2 + 7)) := by
        rw [← zpow_add₀ hq0, ← zpow_add₀ hq0]
        congr 1
        obtain ⟨m1, h1⟩ := Int.even_mul_succ_self (k + R - 4 - 4 * t)
        obtain ⟨m2, h2⟩ := n77_u4_even_five k R
        obtain ⟨m3, h3⟩ := Int.even_mul_succ_self R
        ring_nf at h1 h2 h3 ⊢
        omega
      rw [hw]
      linear_combination (((5 * k + R : ℤ) : ℂ) *
        (q ^ ((k + R - 4 - 4 * t) * (k + R - 4 - 4 * t + 1) / 2) *
          q ^ (2 * (t + k) ^ 2 + 3 * (t + k) + 1))) * hsg +
        (((5 * k + R : ℤ) : ℂ) * ((-1) ^ R * (-1) ^ t)) * hqq)
  rw [Fin.sum_univ_five] at keyA keyB
  simp only [tsum_mul_left] at keyA keyB
  have eV : ∀ R : ℤ, (∑' k : ℤ, ((5 * k + R : ℤ) : ℂ) * q ^ (k * (5 * k + 2 * R - 1) / 2)) =
    n77_u4_V q R := fun _ ↦ rfl
  have eTA : ∀ R : ℤ, (∑' t : ℤ, (-1 : ℂ) ^ t *
      q ^ (10 * t ^ 2 + (7 - 4 * R) * t + (R * (R - 3) / 2 + 1))) =
    n77_u4_T q (R * (R - 3) / 2 + 1) (7 - 4 * R) := fun _ ↦ rfl
  have eTB : ∀ R : ℤ, (∑' t : ℤ, (-1 : ℂ) ^ t *
      q ^ (10 * t ^ 2 + (17 - 4 * R) * t + (R * (R - 7) / 2 + 7))) =
    n77_u4_T q (R * (R - 7) / 2 + 7) (17 - 4 * R) := fun _ ↦ rfl
  simp only [eV, eTA, eTB] at keyA keyB
  norm_num at keyA keyB
  -- `C_B = −C`
  have hCB : ∑' s : ℤ, (-1 : ℂ) ^ s * q ^ (2 * s ^ 2 + 3 * s + 1) = -n77_u4_C q := by
    rw [← (Equiv.subLeft (-1 : ℤ)).tsum_eq, n77_u4_C, ← tsum_neg]
    refine tsum_congr fun s ↦ ?_
    simp only [Equiv.subLeft_apply]
    rw [n77_u4_negpow (m := -1 - s) (m' := s + 1) (by omega), zpow_add_one₀ (by norm_num),
      show 2 * (-1 - s) ^ 2 + 3 * (-1 - s) + 1 = 2 * s ^ 2 + s by ring]
    ring
  have r1 := n77_u4_T_refl (q := q) (-1) 0 3
  have r2 := n77_u4_T_refl (q := q) (-1) 4 13
  have r3 := n77_u4_T_refl (q := q) 0 1 (-5)
  have r4 := n77_u4_T_refl (q := q) 0 3 (-9)
  have r5 := n77_u4_T_shift hq0 (q := q) 2 9 1
  have r6 := n77_u4_T_refl (q := q) 0 1 1
  have r7 := n77_u4_T_shift hq0 (q := q) 0 (-1) 1
  norm_num at r1 r2 r3 r4 r5 r6 r7
  rw [hCB] at keyB
  rw [n77_u4_R1_eq hq0 hq, n77_u4_R3_eq hq0 hq]
  rw [show (∑' s : ℤ, (-1 : ℂ) ^ s * q ^ (2 * s ^ 2 + s)) = n77_u4_C q from rfl] at keyA
  simp only [r1, r2, r3, r4, r5, r6, r7] at keyA keyB
  linear_combination keyA - keyB

end MockTheta.N77
