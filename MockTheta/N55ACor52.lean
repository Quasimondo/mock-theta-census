module

public import MockTheta.OddEven
public import MockTheta.Clausen
import Mathlib.Tactic

/-!
# v192 Corollary 52: the growth rate and the signs of `c(n)`, given Theorem 201

`θ₄(q)·𝒪(q) = Σ c(n)qⁿ`, `c(n) = Σ_{j∈ℤ} (−1)ʲ·OE(n − j²)`. Theorem 201 of v192 with `J = 1`
says `c(n) = (−1)ⁿ·3^{−1/4}·n^{−1/2}·e^{√(Vn)}·[cos(√(Vn) + π/4) + O(n^{−1/2})]`,
`V = Cl₂(π/3)`. Theorem 201 is not formalised; it is the hypothesis here. From it, as in the text:
(a) `limsup log|c(n)|/√n = √V`; (b) `(−1)ⁿc(n)` has the sign of `cos(√(Vn) + π/4)` wherever that
cosine is bounded away from `0` (for large `n`), so it changes sign infinitely often, with the
frequency `√V/(2π)` in `√n`.

The argument is the one of the text for any real sequence and any `V > 0`
(`n55_cor52_general`): the points `x_n = √(Vn) + π/4` come within `π/3` of every `θ + 2πℤ` far
out, which is shown with the explicit `n = ⌈((θ + 2πj − π/4)/√V)²⌉`.
-/

@[expose] public section

open Real Filter

noncomputable section

namespace MockTheta.N55

/-- `c(n) = Σ_{j∈ℤ} (−1)ʲ·OE(n − j²)`, the coefficients of `θ₄(q)·𝒪(q)` (v192). -/
def n55_c (n : ℕ) : ℝ :=
  ∑ j ∈ Finset.Icc (-(n : ℤ)) n,
    if j.natAbs ^ 2 ≤ n then (-1 : ℝ) ^ j.natAbs * (V189.OE (n - j.natAbs ^ 2) : ℝ) else 0

/-- Far out, `x_n = √(Vn) + π/4` lies in `[θ + 2πj, θ + 2πj + π/3]` for some `j`. -/
lemma n55_freq {V : ℝ} (hV : 0 < V) (θ : ℝ) (M : ℕ) :
    ∃ n : ℕ, M ≤ n ∧ 1 ≤ n ∧ ∃ j : ℤ, θ + 2 * π * j ≤ √(V * n) + π / 4 ∧
      √(V * n) + π / 4 ≤ θ + 2 * π * j + π / 3 := by
  have hsV : 0 < √V := Real.sqrt_pos.2 hV
  set Y : ℝ := max (max (√M) (3 * √V / (2 * π))) 1
  have hY1 : 1 ≤ Y := le_max_right _ _
  set j : ℤ := ⌈(√V * Y + π / 4 - θ) / (2 * π)⌉
  have hj : √V * Y ≤ θ + 2 * π * j - π / 4 := by
    have h := Int.le_ceil ((√V * Y + π / 4 - θ) / (2 * π))
    rw [div_le_iff₀ (by positivity)] at h
    linarith
  set y : ℝ := (θ + 2 * π * j - π / 4) / √V
  have hyY : Y ≤ y := by rw [le_div_iff₀ hsV]; linarith
  have hy0 : 0 < y := by linarith
  set n : ℕ := ⌈y ^ 2⌉₊
  have hn1 : y ^ 2 ≤ n := Nat.le_ceil _
  have hn2 : (n : ℝ) < y ^ 2 + 1 := Nat.ceil_lt_add_one (by positivity)
  have hMY : √M ≤ Y := le_trans (le_max_left _ _) (le_max_left _ _)
  have hM : (M : ℝ) ≤ n := by
    have : (M : ℝ) = √M ^ 2 := (Real.sq_sqrt (Nat.cast_nonneg M)).symm
    rw [this]; nlinarith [Real.sqrt_nonneg (M : ℝ)]
  refine ⟨n, by exact_mod_cast hM, ?_, j, ?_, ?_⟩
  · have : (1 : ℝ) ≤ n := by nlinarith
    exact_mod_cast this
  · have h1 : y ≤ √n := Real.le_sqrt_of_sq_le hn1
    rw [Real.sqrt_mul hV.le]
    have : √V * y = θ + 2 * π * j - π / 4 := by simp only [y]; field_simp
    nlinarith
  · have h1 : √n ≤ y + 1 / (2 * y) := by
      rw [Real.sqrt_le_left (by positivity)]
      have : (y + 1 / (2 * y)) ^ 2 = y ^ 2 + 1 + 1 / (4 * y ^ 2) := by field_simp; ring
      rw [this]; have : 0 ≤ 1 / (4 * y ^ 2) := by positivity
      linarith
    have h2 : √V / (2 * y) ≤ π / 3 := by
      have h3 : 3 * √V / (2 * π) ≤ y := le_trans (le_trans (le_max_right _ _)
        (le_max_left _ _)) hyY
      rw [div_le_iff₀ (by positivity)]
      rw [div_le_iff₀ (by positivity)] at h3
      nlinarith [Real.pi_pos]
    rw [Real.sqrt_mul hV.le]
    have e : √V * y = θ + 2 * π * j - π / 4 := by simp only [y]; field_simp
    have e2 : √V * (y + 1 / (2 * y)) = √V * y + √V / (2 * y) := by field_simp
    nlinarith

lemma n55_cos_ge_half {x : ℝ} {j : ℤ} (h1 : 2 * π * j ≤ x) (h2 : x ≤ 2 * π * j + π / 3) :
    1 / 2 ≤ Real.cos x := by
  have e : Real.cos x = Real.cos (x - j * (2 * π)) := by
    rw [Real.cos_sub_int_mul_two_pi]
  rw [e, ← Real.cos_pi_div_three]
  exact Real.cos_le_cos_of_nonneg_of_le_pi (by nlinarith) (by linarith [Real.pi_pos])
    (by nlinarith)

lemma n55_cos_le_neg_half {x : ℝ} {j : ℤ} (h1 : π + 2 * π * j ≤ x)
    (h2 : x ≤ π + 2 * π * j + π / 3) : Real.cos x ≤ -(1 / 2) := by
  have e : Real.cos x = -Real.cos (x - π - j * (2 * π)) := by
    rw [Real.cos_sub_int_mul_two_pi, Real.cos_sub_pi, neg_neg]
  rw [e, neg_le_neg_iff]
  exact n55_cos_ge_half (j := 0) (by simp; linarith) (by simp; linarith)

/-- Corollary 52 for any real sequence with the asymptotics of Theorem 201 (`J = 1`). -/
theorem n55_cor52_general {V : ℝ} (hV : 0 < V) (c : ℕ → ℝ)
    (h201 : ∃ C : ℝ, ∃ N : ℕ, ∀ n : ℕ, N ≤ n → ∃ ε : ℝ, |ε| ≤ C / √n ∧
      c n = (-1) ^ n * ((3 : ℝ) ^ (-(1 / 4 : ℝ)) / √n * Real.exp (√(V * n))) *
        (Real.cos (√(V * n) + π / 4) + ε)) :
    (∀ ε > 0, (∀ᶠ n : ℕ in atTop, Real.log |c n| / √n ≤ √V + ε) ∧
      ∃ᶠ n : ℕ in atTop, √V - ε ≤ Real.log |c n| / √n) ∧
    (∀ δ > 0, ∀ᶠ n : ℕ in atTop,
      (δ ≤ Real.cos (√(V * n) + π / 4) → 0 < (-1) ^ n * c n) ∧
      (Real.cos (√(V * n) + π / 4) ≤ -δ → (-1) ^ n * c n < 0)) ∧
    (∀ M : ℕ, ∃ n ≥ M, 0 < (-1) ^ n * c n) ∧ (∀ M : ℕ, ∃ n ≥ M, (-1) ^ n * c n < 0) := by
  obtain ⟨C, N, hC⟩ := h201
  set a : ℝ := (3 : ℝ) ^ (-(1 / 4 : ℝ))
  have ha : 0 < a := by positivity
  set A : ℕ → ℝ := fun n ↦ a / √n * Real.exp (√(V * n))
  have hA : ∀ n : ℕ, 1 ≤ n → 0 < A n := fun n hn ↦ by
    have : (0 : ℝ) < n := by exact_mod_cast hn
    positivity
  have hpm : ∀ n : ℕ, ((-1 : ℝ) ^ n) ^ 2 = 1 := fun n ↦ by
    rw [← pow_mul, mul_comm, pow_mul]; norm_num
  -- the sign statement
  have hsign : ∀ δ > 0, ∀ᶠ n : ℕ in atTop,
      (δ ≤ Real.cos (√(V * n) + π / 4) → A n * (δ / 2) ≤ (-1) ^ n * c n) ∧
      (Real.cos (√(V * n) + π / 4) ≤ -δ → (-1) ^ n * c n ≤ -(A n * (δ / 2))) := by
    intro δ hδ
    obtain ⟨K, hK⟩ := exists_nat_ge ((2 * |C| / δ) ^ 2)
    filter_upwards [eventually_ge_atTop (max (max N 1) (K + 1))] with n hn
    have hnN : N ≤ n := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hn
    have hn1 : 1 ≤ n := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hn
    have hnK : (K : ℝ) + 1 ≤ n := by exact_mod_cast le_trans (le_max_right _ _) hn
    have hn0 : (0 : ℝ) < n := by exact_mod_cast hn1
    obtain ⟨ε, hε, hc⟩ := hC n hnN
    have hsn : 0 < √(n : ℝ) := Real.sqrt_pos.2 hn0
    have hεδ : |ε| ≤ δ / 2 := by
      refine hε.trans ?_
      rw [div_le_iff₀ hsn]
      have h1 : 2 * |C| / δ ≤ √(n : ℝ) := by
        rw [Real.le_sqrt (by positivity) hn0.le]; linarith
      rw [div_le_iff₀ hδ] at h1
      nlinarith [le_abs_self C]
    have hcn : (-1) ^ n * c n = A n * (Real.cos (√(V * n) + π / 4) + ε) := by
      rw [hc, ← mul_assoc, ← mul_assoc, ← pow_two, hpm, one_mul]
    have hAn := hA n hn1
    refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
    · rw [hcn]; apply mul_le_mul_of_nonneg_left _ hAn.le
      linarith [neg_abs_le ε]
    · rw [hcn, ← mul_neg]; apply mul_le_mul_of_nonneg_left _ hAn.le
      linarith [le_abs_self ε]
  -- the points `x_n`
  have hfreq1 : ∀ M : ℕ, ∃ n ≥ M, 1 ≤ n ∧ 1 / 2 ≤ Real.cos (√(V * n) + π / 4) := fun M ↦ by
    obtain ⟨n, hn, hn1, j, h1, h2⟩ := n55_freq hV 0 M
    exact ⟨n, hn, hn1, n55_cos_ge_half (j := j) (by linarith) (by linarith)⟩
  have hfreq2 : ∀ M : ℕ, ∃ n ≥ M, 1 ≤ n ∧ Real.cos (√(V * n) + π / 4) ≤ -(1 / 2) := fun M ↦ by
    obtain ⟨n, hn, hn1, j, h1, h2⟩ := n55_freq hV π M
    exact ⟨n, hn, hn1, n55_cos_le_neg_half h1 h2⟩
  have hs := hsign (1 / 2) (by norm_num)
  rw [eventually_atTop] at hs
  obtain ⟨N2, hN2⟩ := hs
  have hpos : ∀ M : ℕ, ∃ n ≥ M, 1 ≤ n ∧ A n / 4 ≤ (-1) ^ n * c n := fun M ↦ by
    obtain ⟨n, hn, hn1, hcos⟩ := hfreq1 (max M N2)
    refine ⟨n, le_trans (le_max_left _ _) hn, hn1, ?_⟩
    have := (hN2 n (le_trans (le_max_right _ _) hn)).1 hcos
    linarith
  have hneg : ∀ M : ℕ, ∃ n ≥ M, 1 ≤ n ∧ (-1) ^ n * c n ≤ -(A n / 4) := fun M ↦ by
    obtain ⟨n, hn, hn1, hcos⟩ := hfreq2 (max M N2)
    refine ⟨n, le_trans (le_max_left _ _) hn, hn1, ?_⟩
    have := (hN2 n (le_trans (le_max_right _ _) hn)).2 hcos
    linarith
  refine ⟨fun ε hε ↦ ⟨?_, ?_⟩, fun δ hδ ↦ ?_, fun M ↦ ?_, fun M ↦ ?_⟩
  · -- the upper bound
    set K : ℝ := |Real.log a| + Real.log (1 + |C|)
    have hK0 : 0 ≤ K := by
      have : 0 ≤ Real.log (1 + |C|) := Real.log_nonneg (by linarith [abs_nonneg C])
      positivity
    obtain ⟨L, hL⟩ := exists_nat_ge ((K / ε) ^ 2)
    filter_upwards [eventually_ge_atTop (max (max N 1) (L + 1))] with n hn
    have hnN : N ≤ n := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hn
    have hn1 : 1 ≤ n := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hn
    have hnL : (L : ℝ) + 1 ≤ n := by exact_mod_cast le_trans (le_max_right _ _) hn
    have hn0 : (0 : ℝ) < n := by exact_mod_cast hn1
    have hsn : 0 < √(n : ℝ) := Real.sqrt_pos.2 hn0
    have hsn1 : 1 ≤ √(n : ℝ) := Real.one_le_sqrt.2 (by exact_mod_cast hn1)
    obtain ⟨e, he, hc⟩ := hC n hnN
    have hKn : K / √(n : ℝ) ≤ ε := by
      rw [div_le_iff₀ hsn]
      have h1 : K / ε ≤ √(n : ℝ) := by
        rw [Real.le_sqrt (by positivity) hn0.le]; linarith
      rw [div_le_iff₀ hε] at h1; linarith
    have hbound : Real.log |c n| ≤ √V * √n + K := by
      rcases eq_or_ne (c n) 0 with h0 | h0
      · rw [h0, abs_zero, Real.log_zero]; positivity
      have habs : |c n| ≤ A n * (1 + |C|) := by
        rw [hc, abs_mul, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul,
          abs_of_pos (hA n hn1)]
        apply mul_le_mul_of_nonneg_left _ (hA n hn1).le
        refine (abs_add_le _ _).trans ?_
        have h1 : |e| ≤ |C| := he.trans ((div_le_div_of_nonneg_right (le_abs_self C)
          hsn.le).trans (div_le_self (abs_nonneg C) hsn1))
        linarith [Real.abs_cos_le_one (√(V * n) + π / 4)]
      have hl := Real.log_le_log (abs_pos.2 h0) habs
      rw [Real.log_mul (hA n hn1).ne' (by positivity)] at hl
      have hlA : Real.log (A n) = Real.log a - Real.log √(n : ℝ) + √(V * n) := by
        simp only [A]
        rw [Real.log_mul (by positivity) (Real.exp_pos _).ne', Real.log_exp,
          Real.log_div ha.ne' hsn.ne']
      have hlog : 0 ≤ Real.log √(n : ℝ) := Real.log_nonneg hsn1
      rw [Real.sqrt_mul hV.le] at hlA
      linarith [neg_abs_le (Real.log a), le_abs_self (Real.log a)]
    rw [div_le_iff₀ hsn, add_mul]
    linarith [(div_le_iff₀ hsn).1 hKn]
  · -- the lower bound along the `n` with `cos x_n ≥ ½`
    have hlo : ∀ᶠ x : ℝ in atTop, Real.log x ≤ ε * √x := by
      have h := (isLittleO_log_rpow_atTop (r := 1 / 2) (by norm_num)).bound
        (c := ε) hε
      filter_upwards [h, eventually_ge_atTop 1] with x hx hx1
      rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (Real.log_nonneg hx1),
        abs_of_nonneg (by positivity), ← Real.sqrt_eq_rpow] at hx
      exact hx
    have hlo' := (tendsto_natCast_atTop_atTop (R := ℝ)).eventually hlo
    rw [eventually_atTop] at hlo'
    obtain ⟨N3, hN3⟩ := hlo'
    obtain ⟨L, hL⟩ := exists_nat_ge (((2 * |Real.log a| + 2 * Real.log 4) / ε) ^ 2)
    rw [frequently_atTop]
    intro M
    obtain ⟨n, hn, hn1, hc⟩ := hpos (max (max M N3) (L + 1))
    refine ⟨n, le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hn, ?_⟩
    have hnN3 : N3 ≤ n := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hn
    have hnL : (L : ℝ) + 1 ≤ n := by exact_mod_cast le_trans (le_max_right _ _) hn
    have hn0 : (0 : ℝ) < n := by exact_mod_cast hn1
    have hsn : 0 < √(n : ℝ) := Real.sqrt_pos.2 hn0
    have hAn := hA n hn1
    have habs : A n / 4 ≤ |c n| := by
      refine hc.trans ?_
      rw [show (-1 : ℝ) ^ n * c n = ((-1) ^ n * c n) by rfl]
      calc (-1 : ℝ) ^ n * c n ≤ |(-1 : ℝ) ^ n * c n| := le_abs_self _
        _ = |c n| := by rw [abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul]
    have hl := Real.log_le_log (by positivity) habs
    rw [Real.log_div hAn.ne' (by norm_num)] at hl
    have hlA : Real.log (A n) = Real.log a - Real.log √(n : ℝ) + √V * √n := by
      simp only [A]
      rw [Real.log_mul (by positivity) (Real.exp_pos _).ne', Real.log_exp,
        Real.log_div ha.ne' hsn.ne', Real.sqrt_mul hV.le]
    have hlog : Real.log √(n : ℝ) = Real.log n / 2 := by
      rw [Real.log_sqrt hn0.le]
    have h3 := hN3 n hnN3
    have hεn : (2 * |Real.log a| + 2 * Real.log 4) / ε ≤ √(n : ℝ) := by
      rw [Real.le_sqrt (by positivity) hn0.le]; linarith
    rw [div_le_iff₀ hε] at hεn
    rw [le_div_iff₀ hsn]
    have hl4 : 0 < Real.log 4 := Real.log_pos (by norm_num)
    nlinarith [neg_abs_le (Real.log a), le_abs_self (Real.log a)]
  · filter_upwards [hsign δ hδ, eventually_ge_atTop 1] with n hn hn1
    have hAn := hA n hn1
    exact ⟨fun h ↦ lt_of_lt_of_le (by positivity) (hn.1 h),
      fun h ↦ lt_of_le_of_lt (hn.2 h) (by
        have : 0 < A n * (δ / 2) := by positivity
        linarith)⟩
  · obtain ⟨n, hn, hn1, h⟩ := hpos M
    exact ⟨n, hn, lt_of_lt_of_le (by have := hA n hn1; positivity) h⟩
  · obtain ⟨n, hn, hn1, h⟩ := hneg M
    exact ⟨n, hn, lt_of_le_of_lt h (by have := hA n hn1; linarith)⟩

/-- **Corollary 52** of v192, given Theorem 201 with `J = 1`.

[formalises: v192 Corollary 52 (a and b, given Theorem 201 for J = 1)]

Scope: `c(n) = Σ_{j∈ℤ} (−1)ʲOE(n − j²)` (`n55_c`, with `V189.OE`), `V = Cl₂(π/3)` (`V210.Vcl`).
The hypothesis is the statement of Theorem 201 for `J = 1` (not formalised):
`c(n) = (−1)ⁿ·3^{−1/4}n^{−1/2}e^{√(Vn)}·[cos(√(Vn) + π/4) + ε_n]`, `|ε_n| ≤ C/√n` for `n ≥ N`.
(a) `limsup log|c(n)|/√n = √V` is written out: for every `ε > 0` eventually `≤ √V + ε` and
frequently `≥ √V − ε` (`log 0 = 0` in Lean; irrelevant). (b) "changes its sign infinitely often"
is the last two conjuncts; "with the frequency `√V/(2π)` in `√n`" is the second conjunct:
for every `δ > 0`, for large `n`, `(−1)ⁿc(n)` has the sign of `cos(√(Vn) + π/4)` where
`|cos| ≥ δ`. -/
theorem n55_corollary52
    (h201 : ∃ C : ℝ, ∃ N : ℕ, ∀ n : ℕ, N ≤ n → ∃ ε : ℝ, |ε| ≤ C / √n ∧
      n55_c n = (-1) ^ n * ((3 : ℝ) ^ (-(1 / 4 : ℝ)) / √n * Real.exp (√(V210.Vcl * n))) *
        (Real.cos (√(V210.Vcl * n) + π / 4) + ε)) :
    (∀ ε > 0, (∀ᶠ n : ℕ in atTop, Real.log |n55_c n| / √n ≤ √V210.Vcl + ε) ∧
      ∃ᶠ n : ℕ in atTop, √V210.Vcl - ε ≤ Real.log |n55_c n| / √n) ∧
    (∀ δ > 0, ∀ᶠ n : ℕ in atTop,
      (δ ≤ Real.cos (√(V210.Vcl * n) + π / 4) → 0 < (-1) ^ n * n55_c n) ∧
      (Real.cos (√(V210.Vcl * n) + π / 4) ≤ -δ → (-1) ^ n * n55_c n < 0)) ∧
    (∀ M : ℕ, ∃ n ≥ M, 0 < (-1) ^ n * n55_c n) ∧ (∀ M : ℕ, ∃ n ≥ M, (-1) ^ n * n55_c n < 0) :=
  n55_cor52_general (lt_of_lt_of_le one_pos V210.Vcl_ge) n55_c h201

end MockTheta.N55
