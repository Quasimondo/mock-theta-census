module

public import MockTheta.N77O9C145A
public import MockTheta.N63EThm
public import MockTheta.N77M9T307
public import Mathlib.NumberTheory.Transcendental.Liouville.Basic
import Mathlib.Tactic

/-!
# v278 Corollary 145: the exception `h = 3`

`p₀ = e^{−πik/3}`, `T₀ = e^{πi(2a−1)k/3}`, `k` odd, `3 ∤ k`, `0 < a < 1`, `z = e^{2πia}`.
With `y = (2a + 1)k/6`: `|T₀ − p₀²| = |e^{2πiy} − 1| ≥ 4‖y‖` (`n77_o9_T0_sub`,
`n77_o9_four_round`), so `|𝒲̃_{[3]}(T₀; p₀)| ≥ 4‖y‖` by the factorisation of `N77O9C145A`.

* On the cancellation locus (`a = u/(2m₀)`, `m₀ ≥ 5` odd, `3 ∤ m₀`, `3 ∣ u + m₀`, `m₀ ∣ k`):
  `𝒲̃_{[3]}(T₀; p₀) = 0`, `z^k = −1`, and Theorem 310 with v263 Theorem 296 for `J` and the
  decaying saddle of Theorem 311 for `I` give `|S_{3,k}(z) − 3/(1 − 2z)| ≤ C/k`
  (`n77_o9_c145_locus`); off the locus `|𝒲̃_{[3]}| ≥ 2/(3m₀)` and Theorem 311 (2) applies.
* All other rationals: `|𝒲̃_{[3]}(T₀; p₀)| ≥ 2/(3v)` for every `k`; irrationals with
  `‖y‖ ≥ e^{−o(k)}`, in particular algebraic irrationals (Liouville) and almost every `a`
  (Borel–Cantelli, `n77_o9_ae_round`).
* All orders on the locus (`n77_o9_c145_expansion`): v276 Theorem 307 (1) (`n77_m9_thm307_one`).

`n77_o9_c145` combines everything (with (1) from `N77O9C145A`).
-/

@[expose] public section

open Complex Finset Polynomial Filter Topology Set
open scoped QTheory Real

noncomputable section

namespace MockTheta.N77

open MockTheta.N1 MockTheta.Z9 MockTheta.N29 MockTheta.N33 MockTheta.N46 MockTheta.N50
  MockTheta.N53 MockTheta.N62 MockTheta.N63

/-- `|e^{2πiy} − 1| ≥ 4‖y‖`, `‖y‖ = |y − round y|`. -/
lemma n77_o9_four_round (y : ℝ) : 4 * |y - round y| ≤ ‖cexp (2 * π * I * y) - 1‖ := by
  have hpi := Real.pi_pos
  rw [show 2 * (π : ℂ) * I * y = I * ((2 * π * y : ℝ) : ℂ) by push_cast; ring,
    norm_exp_I_mul_ofReal_sub_one, norm_mul, Real.norm_eq_abs, Real.norm_eq_abs, abs_two]
  set t := y - round y with ht
  have hs : 2 * π * y / 2 = π * t + (round y : ℤ) * π := by rw [ht]; ring
  rw [hs, Real.sin_add_int_mul_pi, abs_mul, abs_zpow, abs_neg, abs_one, one_zpow, one_mul]
  have h12 := abs_sub_round y
  rw [← ht] at h12
  have key : 2 * |t| ≤ |Real.sin (π * t)| := by
    rcases le_total 0 t with h | h
    · rw [abs_of_nonneg h] at h12 ⊢
      have := Real.mul_le_sin (by positivity : 0 ≤ π * t) (by nlinarith)
      rw [abs_of_nonneg (by linarith [show 0 ≤ 2 / π * (π * t) by positivity])]
      calc 2 * t = 2 / π * (π * t) := by field_simp
        _ ≤ _ := this
    · rw [abs_of_nonpos h] at h12 ⊢
      have := Real.mul_le_sin (by nlinarith : 0 ≤ π * -t) (by nlinarith)
      have hnn : 0 ≤ 2 / π * (π * -t) := mul_nonneg (by positivity) (by nlinarith)
      rw [show π * t = -(π * -t) by ring, Real.sin_neg, abs_neg,
        abs_of_nonneg (by linarith)]
      calc 2 * -t = 2 / π * (π * -t) := by field_simp
        _ ≤ _ := this
  linarith

/-- `|T₀ − p₀²| = |e^{2πiy} − 1|`, `y = (2a + 1)k/6` (`h = 3`). -/
lemma n77_o9_T0_sub (k : ℕ) (a : ℝ) :
    ‖n77_o9_T0 3 k a - n50_t291_p0 3 k ^ 2‖ =
      ‖cexp (2 * π * I * ((2 * a + 1) * k / 6 : ℝ)) - 1‖ := by
  have e : n77_o9_T0 3 k a - n50_t291_p0 3 k ^ 2 =
      n50_t291_p0 3 k ^ 2 * (cexp (2 * π * I * ((2 * a + 1) * k / 6 : ℝ)) - 1) := by
    rw [mul_sub, mul_one, n77_o9_T0, n50_t291_p0, ← Complex.exp_nat_mul, ← Complex.exp_add]
    congr 2
    push_cast; ring
  rw [e, norm_mul, norm_pow, n77_o9_norm_p0, one_pow, one_mul]

/-- `|𝒲̃_{[3]}(T₀; p₀)| ≥ 4‖(2a + 1)k/6‖`. -/
lemma n77_o9_W3_round {k : ℕ} (hk : Odd k) (h3 : ¬ 3 ∣ k) (a : ℝ) :
    4 * |(2 * a + 1) * k / 6 - round ((2 * a + 1) * k / 6)| ≤
      ‖n77_o9_W 3 (n50_t291_p0 3 k) (n77_o9_T0 3 k a)‖ := by
  have hc : (3 : ℕ).Coprime k := (Nat.Prime.coprime_iff_not_dvd Nat.prime_three).2 h3
  have hp := n77_o9_p0_prim (by norm_num) hk hc
  refine (n77_o9_four_round _).trans ?_
  rw [← n77_o9_T0_sub]
  exact n77_o9_W3_ge hp (n77_o9_norm_T0_real 3 k a)

/-- If `M·y ∈ ℤ` and `y ∉ ℤ` then `‖y‖ ≥ 1/M`. -/
lemma n77_o9_round_ge {y : ℝ} {M : ℕ} (hM : 0 < M) (hy : ∃ n : ℤ, (M : ℝ) * y = n)
    (hn : ¬ ∃ n : ℤ, y = n) : 1 / (M : ℝ) ≤ |y - round y| := by
  obtain ⟨n, hn'⟩ := hy
  have hMr : (0 : ℝ) < M := by exact_mod_cast hM
  have hne : n - M * round y ≠ 0 := fun h ↦ hn ⟨round y, by
    have : (n : ℝ) = M * round y := by exact_mod_cast sub_eq_zero.1 h
    exact mul_left_cancel₀ hMr.ne' (hn'.trans this)⟩
  have h1 : (1 : ℝ) ≤ |((n - M * round y : ℤ) : ℝ)| := by
    rw [← Int.cast_abs]; exact_mod_cast Int.one_le_abs hne
  rw [div_le_iff₀ hMr]
  have : ((n - M * round y : ℤ) : ℝ) = M * (y - round y) := by push_cast; rw [← hn']; ring
  rw [this, abs_mul, abs_of_pos hMr] at h1
  linarith

/-- `|Π(z; X)|·e^{−Vol·X/π} ≤ C/X^N` for `X ≥ 1`. -/
lemma n77_o9_Pi_decay_pow {a : ℝ} (h0 : 0 < a) (h1 : a < 1) (N : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ X : ℝ, 1 ≤ X →
      Real.exp (-(n53_Vol a * X / π)) * ‖n53_Pi a X‖ ≤ C / X ^ N := by
  have hpi := Real.pi_pos
  have hV := n53_vv_Vol_pos h0 h1
  set c := n53_Vol a / (2 * π) with hc
  have hc0 : 0 < c := by positivity
  set A := ‖1 + n46_W a‖ * Real.sqrt ‖n46_W a‖ with hA
  set B := 2 * ‖1 + 2 * n46_W a‖ with hB
  have hB0 : 0 < B := by
    have := norm_pos_iff.2 (n46_one_add_two_W_ne a); positivity
  refine ⟨(A + 1) / Real.sqrt B * ((N + 1).factorial / c ^ (N + 1)), by positivity,
    fun X hX ↦ ?_⟩
  have hX0 : 0 < X := by linarith
  rw [n53_norm_Pi a hX0, n53_kappa]
  have he : Real.exp (-(n53_Vol a * X / π)) * Real.exp (X * n53_Vol a / (2 * π)) =
      Real.exp (-(c * X)) := by
    rw [← Real.exp_add]; congr 1; rw [hc]; field_simp; ring
  have hsq : Real.sqrt (X / B) = Real.sqrt X / Real.sqrt B := Real.sqrt_div' X hB0.le
  have hsX : Real.sqrt X ≤ X := by
    rw [Real.sqrt_le_left hX0.le]; nlinarith
  have hexp : (c * X) ^ (N + 1) / (N + 1).factorial ≤ Real.exp (c * X) :=
    Real.pow_div_factorial_le_exp (c * X) (by positivity) (N + 1)
  have hA0 : 0 ≤ A := by positivity
  have hsB := Real.sqrt_pos.2 hB0
  have hf : (0 : ℝ) < (N + 1).factorial := by exact_mod_cast Nat.factorial_pos _
  calc Real.exp (-(n53_Vol a * X / π)) * (A * Real.sqrt (X / B) *
        Real.exp (X * n53_Vol a / (2 * π)))
      = A / Real.sqrt B * Real.sqrt X * Real.exp (-(c * X)) := by
        rw [hsq, ← he]; ring
    _ ≤ (A + 1) / Real.sqrt B * X * Real.exp (-(c * X)) := by
        gcongr; linarith
    _ = (A + 1) / Real.sqrt B * (X ^ (N + 1) / Real.exp (c * X)) / X ^ N := by
        rw [Real.exp_neg, pow_succ]; field_simp
    _ ≤ (A + 1) / Real.sqrt B * ((N + 1).factorial / c ^ (N + 1)) / X ^ N := by
        have hq : X ^ (N + 1) / Real.exp (c * X) ≤ (N + 1).factorial / c ^ (N + 1) := by
          rw [div_le_div_iff₀ (Real.exp_pos _) (by positivity)]
          rw [div_le_iff₀ hf, mul_pow] at hexp
          nlinarith
        exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hq (by positivity))
          (by positivity)

/-- `|Π(z; X)|·e^{−Vol·X/π} ≤ C/X` for `X ≥ 1`. -/
lemma n77_o9_Pi_decay {a : ℝ} (h0 : 0 < a) (h1 : a < 1) :
    ∃ C : ℝ, 0 < C ∧ ∀ X : ℝ, 1 ≤ X →
      Real.exp (-(n53_Vol a * X / π)) * ‖n53_Pi a X‖ ≤ C / X := by
  obtain ⟨C, hC, h⟩ := n77_o9_Pi_decay_pow h0 h1 1
  exact ⟨C, hC, fun X hX ↦ by simpa using h X hX⟩

/-- `𝒲̃_{[3]}(T₀; p₀) = 0` iff `(2a + 1)k ∈ 6ℤ`. -/
lemma n77_o9_W3_zero_iff {k : ℕ} (hk : Odd k) (h3 : ¬ 3 ∣ k) (a : ℝ) :
    n77_o9_W 3 (n50_t291_p0 3 k) (n77_o9_T0 3 k a) = 0 ↔ ∃ n : ℤ, (2 * a + 1) * k = 6 * n := by
  have hc : (3 : ℕ).Coprime k := (Nat.Prime.coprime_iff_not_dvd Nat.prime_three).2 h3
  have hp := n77_o9_p0_prim (by norm_num) hk hc
  rw [(n77_o9_c145_one hp _).2.2.2 (n77_o9_norm_T0_real 3 k a), n77_o9_T0_eq_iff]

/-- On the locus: `𝒲̃_{[3]}(T₀; p₀) = 0` and `z^k = −1`. -/
lemma n77_o9_locus_facts {k : ℕ} (hk : Odd k) (h3 : ¬ 3 ∣ k) {a : ℝ}
    (hy : ∃ n : ℤ, (2 * a + 1) * k = 6 * n) :
    n77_o9_W 3 (n50_t291_p0 3 k) (n77_o9_T0 3 k a) = 0 ∧ cexp (2 * π * I * a) ^ k = -1 := by
  have hc : (3 : ℕ).Coprime k := (Nat.Prime.coprime_iff_not_dvd Nat.prime_three).2 h3
  have hp := n77_o9_p0_prim (by norm_num) hk hc
  refine ⟨(n77_o9_W3_zero_iff hk h3 a).2 hy, ?_⟩
  have hT := (n77_o9_T0_eq_iff k a).2 hy
  have h6 : n50_t291_p0 3 k ^ 6 = 1 := hp.pow_eq_one
  have := n77_o9_T0_pow (h := 3) (by norm_num) hk (a : ℂ)
  rw [hT, ← pow_mul, h6] at this
  linear_combination this

/-- `|e^{−πia}| = 1` for real `a`. -/
lemma n77_o9_norm_exp_neg (a : ℝ) : ‖cexp (-(π * I * a))‖ = 1 := by
  rw [show -((π : ℂ) * I * a) = ((-(π * a)) : ℝ) * I by push_cast; ring]
  exact Complex.norm_exp_ofReal_mul_I _

/-- **Corollary 145 (2), the cancellation**: on the locus `(2a + 1)k ∈ 6ℤ` (`k` odd, `3 ∤ k`),
`|S_{3,k}(z) − 3/(1 − 2z)| ≤ C/k` for `k ≥ k₀`, uniformly in such `k`. -/
theorem n77_o9_c145_locus {a : ℝ} (h0 : 0 < a) (h1 : a < 1) :
    ∃ k₀ : ℕ, ∃ C : ℝ, ∀ k : ℕ, Odd k → ¬ 3 ∣ k → (∃ n : ℤ, (2 * a + 1) * k = 6 * n) →
      k₀ ≤ k → ‖n77_o9_S 3 k (cexp (2 * π * I * a)) - 3 / (1 - 2 * cexp (2 * π * I * a))‖ ≤
        C / k := by
  have hpi := Real.pi_pos
  obtain ⟨k₀, _C, _K, hB⟩ := n77_o9_t311_both (h := 3) (by norm_num) h0 h1 (a₂ := a)
  obtain ⟨X₀, C1, hX₀, hC1, h296⟩ := n63_e_thm296 h0
  obtain ⟨C2, hC2, hdec⟩ := n77_o9_Pi_decay h0 h1
  refine ⟨max k₀ (⌈3 * X₀⌉₊ + 3), 3 * (3 * C1 + 64 * C2), fun k hk h3 hy hkk ↦ ?_⟩
  have hc : (3 : ℕ).Coprime k := (Nat.Prime.coprime_iff_not_dvd Nat.prime_three).2 h3
  have hk1 : ⌈3 * X₀⌉₊ + 3 ≤ k := le_of_max_le_right hkk
  have hkr : (⌈3 * X₀⌉₊ : ℝ) + 3 ≤ k := by exact_mod_cast hk1
  have hceil := Nat.le_ceil (3 * X₀)
  set X : ℝ := (k : ℝ) / 3 with hXdef
  have hX : X₀ ≤ X := by rw [hXdef, le_div_iff₀ (by norm_num)]; linarith
  have hX1 : 1 ≤ X := by rw [hXdef, le_div_iff₀ (by norm_num)]; linarith
  have hX0 : 0 < X := by linarith
  have hx : n50_t291_x0 3 k = ((X⁻¹ : ℝ) : ℂ) := by
    rw [n50_t291_x0, hXdef, inv_div]; push_cast; rfl
  have e3 : ((k : ℝ) / ((3 : ℕ) : ℝ)) = X := by rw [hXdef]; norm_num
  obtain ⟨hW0, hzk⟩ := n77_o9_locus_facts hk h3 hy
  have hS := n77_o9_t310 (h := 3) (by norm_num) hk hc (a : ℂ)
  rw [n77_o9_bracket, hW0, hzk] at hS
  obtain ⟨-, -, hI⟩ := hB k hk hc (le_of_max_le_left hkk) a ⟨le_rfl, le_rfl⟩
  rw [e3] at hI
  have hJ := h296 X hX a le_rfl h1.le
  rw [← hx] at hJ
  set x0 := n50_t291_x0 3 k
  set E1 := I * n33_P x0 * cexp (-(π * I * a)) * n29_FJ (π / 18) x0 (a / z9_b x0)
  set E2 := n33_P x0 * n29_FI (π / 18) x0 (a / z9_b x0)
  set W' := n77_o9_W 3 (n50_t291_p0 3 k) (n50_t291_p0 3 k ^ 2 * n77_o9_T0 3 k a)
  set F := I * cexp (-(π * I * a)) * n50_t291_p0 3 k * n77_o9_T0 3 k a * W'
  have hdiff : n77_o9_S 3 k (cexp (2 * π * I * a)) - 3 / (1 - 2 * cexp (2 * π * I * a)) =
      3 * (E1 - 1 / (1 - 2 * cexp (2 * π * I * a))) + F * E2 := by
    rw [hS]; simp only [E1, E2, F]; ring
  have hF : ‖F‖ ≤ 8 := by
    have hW' : ‖W'‖ ≤ 2 ^ 3 := n77_o9_norm_W_le 3 (n77_o9_norm_p0 3 k)
      (by rw [norm_mul, norm_pow, n77_o9_norm_p0, n77_o9_norm_T0_real]; norm_num)
    simp only [F, norm_mul, norm_I, n77_o9_norm_exp_neg, n77_o9_norm_p0, n77_o9_norm_T0_real,
      one_mul]
    linarith
  have hE2 : ‖E2‖ ≤ 8 * (C2 / X) := by
    refine hI.trans ?_
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left (hdec X hX1) (by norm_num)
  rw [hdiff]
  calc ‖3 * (E1 - 1 / (1 - 2 * cexp (2 * π * I * a))) + F * E2‖
      ≤ 3 * (C1 / X) + 8 * (8 * (C2 / X)) := by
        refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
        · rw [norm_mul, show ‖(3 : ℂ)‖ = 3 by norm_num]
          exact mul_le_mul_of_nonneg_left hJ (by norm_num)
        · rw [norm_mul]
          exact mul_le_mul hF hE2 (norm_nonneg _) (by norm_num)
    _ = 3 * (3 * C1 + 64 * C2) / k := by
        rw [hXdef]; field_simp; ring

/-- Theorem 311 (2) at `h = 3`: `‖(2a + 1)k/6‖ ≥ e^{−o(k)}` along a sequence gives
`(1/k)log|S_{3,k}(z)| → Vol(z)/(6π)`. -/
lemma n77_o9_c145_seq {a : ℝ} (h0 : 0 < a) (h1 : a < 1) (ks : ℕ → ℕ)
    (hks : ∀ n, Odd (ks n) ∧ ¬ 3 ∣ ks n) (hkt : Tendsto ks atTop atTop)
    (hy : ∀ ε > 0, ∀ᶠ n in atTop, Real.exp (-(ε * ks n)) ≤
      |(2 * a + 1) * ks n / 6 - round ((2 * a + 1) * ks n / 6)|) :
    Tendsto (fun n ↦ Real.log ‖n77_o9_S 3 (ks n) (cexp (2 * π * I * a))‖ / ks n) atTop
      (𝓝 (n53_Vol a / (6 * π))) := by
  have hc : ∀ n, (3 : ℕ).Coprime (ks n) := fun n ↦
    (Nat.Prime.coprime_iff_not_dvd Nat.prime_three).2 (hks n).2
  have := (n77_o9_t311_seq (h := 3) (by norm_num) h0 h1).1 ks (fun n ↦ ⟨(hks n).1, hc n⟩) hkt
    fun ε hε ↦ by
      filter_upwards [hy ε hε] with n hn
      refine hn.trans ?_
      have := n77_o9_W3_round (hks n).1 (hks n).2 a
      have h0' := abs_nonneg ((2 * a + 1) * ks n / 6 - round ((2 * a + 1) * ks n / 6))
      linarith
  convert this using 2
  push_cast; ring

/-- A uniform lower bound for `‖(2a + 1)k/6‖` gives the hypothesis of `n77_o9_c145_seq`. -/
lemma n77_o9_eps_of_bound {d : ℝ} (hd : 0 < d) (ks : ℕ → ℕ) (hkt : Tendsto ks atTop atTop)
    (g : ℕ → ℝ) (hg : ∀ n, d ≤ g n) :
    ∀ ε > 0, ∀ᶠ n in atTop, Real.exp (-(ε * ks n)) ≤ g n := fun ε hε ↦ by
  have hkr : Tendsto (fun n ↦ (ks n : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop.comp hkt
  have he : Tendsto (fun n ↦ Real.exp (-(ε * ks n))) atTop (𝓝 0) :=
    Real.tendsto_exp_neg_atTop_nhds_zero.comp (hkr.const_mul_atTop hε)
  filter_upwards [he.eventually (gt_mem_nhds hd)] with n hn
  exact hn.le.trans (hg n)

lemma n77_o9_one_sub_two_z (a : ℝ) : 1 - 2 * cexp (2 * π * I * a) ≠ 0 := fun h ↦ by
  have : ‖2 * cexp (2 * π * I * a)‖ = 1 := by
    rw [show 2 * cexp (2 * π * I * a) = 1 by linear_combination -h, norm_one]
  rw [norm_mul, n77_o9_norm_z] at this
  norm_num at this

/-- Along the locus: `S_{3,k}(z) → 3/(1 − 2z)` and `(1/k)log|S_{3,k}(z)| → 0`. -/
lemma n77_o9_c145_locus_seq {a : ℝ} (h0 : 0 < a) (h1 : a < 1) (ks : ℕ → ℕ)
    (hks : ∀ n, Odd (ks n) ∧ ¬ 3 ∣ ks n ∧ ∃ m : ℤ, (2 * a + 1) * ks n = 6 * m)
    (hkt : Tendsto ks atTop atTop) :
    Tendsto (fun n ↦ n77_o9_S 3 (ks n) (cexp (2 * π * I * a))) atTop
      (𝓝 (3 / (1 - 2 * cexp (2 * π * I * a)))) ∧
    Tendsto (fun n ↦ Real.log ‖n77_o9_S 3 (ks n) (cexp (2 * π * I * a))‖ / ks n) atTop
      (𝓝 0) := by
  obtain ⟨k₀, C, hC⟩ := n77_o9_c145_locus h0 h1
  have hkr : Tendsto (fun n ↦ (ks n : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop.comp hkt
  set L := 3 / (1 - 2 * cexp (2 * π * I * a))
  have hL : L ≠ 0 := div_ne_zero (by norm_num) (n77_o9_one_sub_two_z a)
  have hS : Tendsto (fun n ↦ n77_o9_S 3 (ks n) (cexp (2 * π * I * a))) atTop (𝓝 L) := by
    rw [tendsto_iff_norm_sub_tendsto_zero]
    have hCk : Tendsto (fun n ↦ C / (ks n : ℝ)) atTop (𝓝 0) := hkr.const_div_atTop C
    refine squeeze_zero' (Eventually.of_forall fun n ↦ norm_nonneg _) ?_ hCk
    filter_upwards [hkt.eventually_ge_atTop k₀] with n hn
    exact hC _ (hks n).1 (hks n).2.1 (hks n).2.2 hn
  refine ⟨hS, ?_⟩
  have hlog : Tendsto (fun n ↦ Real.log ‖n77_o9_S 3 (ks n) (cexp (2 * π * I * a))‖) atTop
      (𝓝 (Real.log ‖L‖)) := hS.norm.log (norm_ne_zero_iff.2 hL)
  exact hlog.div_atTop hkr

/-- The infinitely many zeros: `𝒲̃_{[3]}(T₀; p₀) = 0` for infinitely many odd `k`, `3 ∤ k`, at
`a = u/v` (`gcd(u, v) = 1`, `0 < u < v`) iff `v = 2m₀`, `m₀ ≥ 5` odd, `3 ∤ m₀`, `3 ∣ u + m₀`. -/
lemma n77_o9_c145_infinite {u v : ℕ} (huv : u.Coprime v) (hu : 0 < u) (hlt : u < v) :
    {k : ℕ | Odd k ∧ ¬ 3 ∣ k ∧
      n77_o9_W 3 (n50_t291_p0 3 k) (n77_o9_T0 3 k (((u : ℝ) / v : ℝ) : ℂ)) = 0}.Infinite ↔
      ∃ m, v = 2 * m ∧ 5 ≤ m ∧ Odd m ∧ ¬ 3 ∣ m ∧ 3 ∣ u + m := by
  rw [← n77_o9_locus_infinite hu hlt]
  have hv : 0 < v := by omega
  have : {k : ℕ | Odd k ∧ ¬ 3 ∣ k ∧
      n77_o9_W 3 (n50_t291_p0 3 k) (n77_o9_T0 3 k (((u : ℝ) / v : ℝ) : ℂ)) = 0} =
      {k : ℕ | Odd k ∧ ¬ 3 ∣ k ∧ ∃ m, v = 2 * m ∧ m ∣ k ∧ 3 ∣ u + m} := by
    ext k
    refine Iff.intro ?_ ?_
    · rintro ⟨hk, h3, hW⟩
      exact ⟨hk, h3, (n77_o9_locus_iff huv hv hk h3).1 ((n77_o9_W3_zero_iff hk h3 _).1 hW)⟩
    · rintro ⟨hk, h3, hm⟩
      exact ⟨hk, h3, (n77_o9_W3_zero_iff hk h3 _).2 ((n77_o9_locus_iff huv hv hk h3).2 hm)⟩
  rw [this]

/-- Off the locus at a rational `a = u/v`: `‖(2a + 1)k/6‖ ≥ 1/(6v)`. -/
lemma n77_o9_round_rat {u v k : ℕ} (huv : u.Coprime v) (hv : 0 < v) (hk : Odd k)
    (h3 : ¬ 3 ∣ k) (hn : ¬ ∃ m, v = 2 * m ∧ m ∣ k ∧ 3 ∣ u + m) :
    1 / ((6 * v : ℕ) : ℝ) ≤
      |(2 * ((u : ℝ) / v) + 1) * k / 6 - round ((2 * ((u : ℝ) / v) + 1) * k / 6)| := by
  have hvr : (v : ℝ) ≠ 0 := by exact_mod_cast hv.ne'
  refine n77_o9_round_ge (by omega) ⟨(2 * u + v) * k, ?_⟩ fun ⟨n, hn'⟩ ↦ hn ?_
  · push_cast; field_simp
  · refine (n77_o9_locus_iff huv hv hk h3).1 ⟨n, ?_⟩
    linear_combination 6 * hn'

/-- **Corollary 145 (2), all orders**: on the locus `(2a + 1)k ∈ 6ℤ` (`k` odd, `3 ∤ k`), for
every `K`, `|S_{3,k}(z) − 3Σ_{m<K} c_m(z)tᵐ| ≤ C/k^K`, `t = −6πi/k` (v276 Theorem 307 (1)). -/
theorem n77_o9_c145_expansion {a : ℝ} (h0 : 0 < a) (h1 : a < 1) (K : ℕ) :
    ∃ k₀ : ℕ, ∃ C : ℝ, ∀ k : ℕ, Odd k → ¬ 3 ∣ k → (∃ n : ℤ, (2 * a + 1) * k = 6 * n) →
      k₀ ≤ k → ‖n77_o9_S 3 k (cexp (2 * π * I * a)) -
        3 * ∑ m ∈ Finset.range K, n77_m9_c m (cexp (2 * π * I * a)) *
          n62_s_t (n50_t291_x0 3 k) ^ m‖ ≤ C / k ^ K := by
  have hpi := Real.pi_pos
  obtain ⟨k₀, _C, _K, hB⟩ := n77_o9_t311_both (h := 3) (by norm_num) h0 h1 (a₂ := a)
  obtain ⟨A, B, X₀, hA, hB0, hX₀, h307⟩ := n77_m9_thm307_one h0
  obtain ⟨C2, hC2, hdec⟩ := n77_o9_Pi_decay_pow h0 h1 K
  refine ⟨max k₀ (⌈3 * X₀⌉₊ + 3),
    (3 * (A * K.factorial * (2 * π * B) ^ K) + 64 * C2) * 3 ^ K,
    fun k hk h3 hy hkk ↦ ?_⟩
  have hc : (3 : ℕ).Coprime k := (Nat.Prime.coprime_iff_not_dvd Nat.prime_three).2 h3
  have hk1 : ⌈3 * X₀⌉₊ + 3 ≤ k := le_of_max_le_right hkk
  have hkr : (⌈3 * X₀⌉₊ : ℝ) + 3 ≤ k := by exact_mod_cast hk1
  have hceil := Nat.le_ceil (3 * X₀)
  set X : ℝ := (k : ℝ) / 3 with hXdef
  have hX : X₀ ≤ X := by rw [hXdef, le_div_iff₀ (by norm_num)]; linarith
  have hX1 : 1 ≤ X := by rw [hXdef, le_div_iff₀ (by norm_num)]; linarith
  have hX0 : 0 < X := by linarith
  have hx : n50_t291_x0 3 k = ((X⁻¹ : ℝ) : ℂ) := by
    rw [n50_t291_x0, hXdef, inv_div]; push_cast; rfl
  have e3 : ((k : ℝ) / ((3 : ℕ) : ℝ)) = X := by rw [hXdef]; norm_num
  obtain ⟨hW0, hzk⟩ := n77_o9_locus_facts hk h3 hy
  have hS := n77_o9_t310 (h := 3) (by norm_num) hk hc (a : ℂ)
  rw [n77_o9_bracket, hW0, hzk] at hS
  obtain ⟨-, -, hI⟩ := hB k hk hc (le_of_max_le_left hkk) a ⟨le_rfl, le_rfl⟩
  rw [e3] at hI
  have hJ := h307 X hX a le_rfl h1.le K
  rw [← hx] at hJ
  set x0 := n50_t291_x0 3 k
  have ht : ‖n62_s_t x0‖ = 2 * π / X := by
    rw [hx, n62_s_t]
    simp only [norm_mul, norm_neg, Complex.norm_ofNat, Complex.norm_real, norm_I,
      Real.norm_eq_abs, abs_of_pos hpi, abs_of_pos (inv_pos.2 hX0)]
    field_simp
  set E1 := I * n33_P x0 * cexp (-(π * I * a)) * n29_FJ (π / 18) x0 (a / z9_b x0)
  set E2 := n33_P x0 * n29_FI (π / 18) x0 (a / z9_b x0)
  set W' := n77_o9_W 3 (n50_t291_p0 3 k) (n50_t291_p0 3 k ^ 2 * n77_o9_T0 3 k a)
  set F := I * cexp (-(π * I * a)) * n50_t291_p0 3 k * n77_o9_T0 3 k a * W'
  set Sk := ∑ m ∈ Finset.range K, n77_m9_c m (cexp (2 * π * I * a)) * n62_s_t x0 ^ m
  have hdiff : n77_o9_S 3 k (cexp (2 * π * I * a)) - 3 * Sk = 3 * (E1 - Sk) + F * E2 := by
    rw [hS]; simp only [E1, E2, F]; ring
  have hF : ‖F‖ ≤ 8 := by
    have hW' : ‖W'‖ ≤ 2 ^ 3 := n77_o9_norm_W_le 3 (n77_o9_norm_p0 3 k)
      (by rw [norm_mul, norm_pow, n77_o9_norm_p0, n77_o9_norm_T0_real]; norm_num)
    simp only [F, norm_mul, norm_I, n77_o9_norm_exp_neg, n77_o9_norm_p0, n77_o9_norm_T0_real,
      one_mul]
    linarith
  have hE2 : ‖E2‖ ≤ 8 * (C2 / X ^ K) := by
    refine hI.trans ?_
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left (hdec X hX1) (by norm_num)
  rw [ht] at hJ
  have hJ' : ‖E1 - Sk‖ ≤ A * K.factorial * (2 * π * B) ^ K / X ^ K := by
    refine hJ.trans (le_of_eq ?_)
    rw [show B * (2 * π / X) = 2 * π * B / X by ring, div_pow]; ring
  rw [hdiff]
  calc ‖3 * (E1 - Sk) + F * E2‖
      ≤ 3 * (A * K.factorial * (2 * π * B) ^ K / X ^ K) + 8 * (8 * (C2 / X ^ K)) := by
        refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
        · rw [norm_mul, show ‖(3 : ℂ)‖ = 3 by norm_num]
          exact mul_le_mul_of_nonneg_left hJ' (by norm_num)
        · rw [norm_mul]
          exact mul_le_mul hF hE2 (norm_nonneg _) (by norm_num)
    _ = (3 * (A * K.factorial * (2 * π * B) ^ K) + 64 * C2) * 3 ^ K / k ^ K := by
        rw [hXdef, div_pow]; field_simp; ring

/-- **Corollary 145 (2)** at `a = u/v`, `v = 2m₀`, `m₀ ≥ 5` odd, `3 ∤ m₀`, `3 ∣ u + m₀`. -/
theorem n77_o9_c145_two {u v m : ℕ} (huv : u.Coprime v) (hu : 0 < u) (hlt : u < v)
    (hv : v = 2 * m) (h5 : 5 ≤ m) (hm : Odd m) (hm3 : ¬ 3 ∣ m) (h3u : 3 ∣ u + m) (a : ℝ)
    (ha : a = u / v) :
    (∀ k : ℕ, Odd k → ¬ 3 ∣ k →
      (n77_o9_W 3 (n50_t291_p0 3 k) (n77_o9_T0 3 k a) = 0 ↔ m ∣ k)) ∧
    (∀ k : ℕ, Odd k → ¬ 3 ∣ k → m ∣ k → cexp (2 * π * I * a) ^ k = -1) ∧
    (∀ K : ℕ, ∃ k₀ : ℕ, ∃ C : ℝ, ∀ k : ℕ, Odd k → ¬ 3 ∣ k → m ∣ k → k₀ ≤ k →
      ‖n77_o9_S 3 k (cexp (2 * π * I * a)) -
        3 * ∑ j ∈ Finset.range K, n77_m9_c j (cexp (2 * π * I * a)) *
          n62_s_t (n50_t291_x0 3 k) ^ j‖ ≤ C / k ^ K) ∧
    (∃ k₀ : ℕ, ∃ C : ℝ, ∀ k : ℕ, Odd k → ¬ 3 ∣ k → m ∣ k → k₀ ≤ k →
      ‖n77_o9_S 3 k (cexp (2 * π * I * a)) - 3 / (1 - 2 * cexp (2 * π * I * a))‖ ≤ C / k) ∧
    (∀ ks : ℕ → ℕ, (∀ n, Odd (ks n) ∧ ¬ 3 ∣ ks n ∧ m ∣ ks n) → Tendsto ks atTop atTop →
      Tendsto (fun n ↦ n77_o9_S 3 (ks n) (cexp (2 * π * I * a))) atTop
        (𝓝 (3 / (1 - 2 * cexp (2 * π * I * a)))) ∧
      Tendsto (fun n ↦ Real.log ‖n77_o9_S 3 (ks n) (cexp (2 * π * I * a))‖ / ks n) atTop
        (𝓝 0)) ∧
    (∀ ks : ℕ → ℕ, (∀ n, Odd (ks n) ∧ ¬ 3 ∣ ks n ∧ ¬ m ∣ ks n) → Tendsto ks atTop atTop →
      Tendsto (fun n ↦ Real.log ‖n77_o9_S 3 (ks n) (cexp (2 * π * I * a))‖ / ks n) atTop
        (𝓝 (n53_Vol a / (6 * π)))) ∧
    ¬ ∃ L : ℝ, ∀ ks : ℕ → ℕ, (∀ n, Odd (ks n) ∧ ¬ 3 ∣ ks n) → Tendsto ks atTop atTop →
      Tendsto (fun n ↦ Real.log ‖n77_o9_S 3 (ks n) (cexp (2 * π * I * a))‖ / ks n) atTop
        (𝓝 L) := by
  have hv0 : 0 < v := by omega
  have hvr : (0 : ℝ) < v := by exact_mod_cast hv0
  have h0 : 0 < a := by rw [ha]; exact div_pos (by exact_mod_cast hu) hvr
  have h1 : a < 1 := by
    rw [ha, div_lt_one hvr]; exact_mod_cast hlt
  -- the locus condition at `k`
  have hloc : ∀ k : ℕ, Odd k → ¬ 3 ∣ k →
      ((∃ n : ℤ, (2 * a + 1) * k = 6 * n) ↔ m ∣ k) := fun k hk h3 ↦ by
    rw [ha, n77_o9_locus_iff huv hv0 hk h3]
    constructor
    · rintro ⟨m', hm', hmk, -⟩
      obtain rfl : m' = m := by omega
      exact hmk
    · intro hmk; exact ⟨m, hv, hmk, h3u⟩
  have hiff : ∀ k : ℕ, Odd k → ¬ 3 ∣ k →
      (n77_o9_W 3 (n50_t291_p0 3 k) (n77_o9_T0 3 k a) = 0 ↔ m ∣ k) := fun k hk h3 ↦ by
    rw [n77_o9_W3_zero_iff hk h3 a, hloc k hk h3]
  have hoff : ∀ ks : ℕ → ℕ, (∀ n, Odd (ks n) ∧ ¬ 3 ∣ ks n ∧ ¬ m ∣ ks n) →
      Tendsto ks atTop atTop →
      Tendsto (fun n ↦ Real.log ‖n77_o9_S 3 (ks n) (cexp (2 * π * I * a))‖ / ks n) atTop
        (𝓝 (n53_Vol a / (6 * π))) := fun ks hks hkt ↦ by
    refine n77_o9_c145_seq h0 h1 ks (fun n ↦ ⟨(hks n).1, (hks n).2.1⟩) hkt
      (n77_o9_eps_of_bound (d := 1 / ((6 * v : ℕ) : ℝ)) (by positivity) ks hkt _ fun n ↦ ?_)
    rw [ha]
    refine n77_o9_round_rat huv hv0 (hks n).1 (hks n).2.1 fun ⟨m', hm', hmk, _⟩ ↦ ?_
    obtain rfl : m' = m := by omega
    exact (hks n).2.2 hmk
  have hon : ∀ ks : ℕ → ℕ, (∀ n, Odd (ks n) ∧ ¬ 3 ∣ ks n ∧ m ∣ ks n) →
      Tendsto ks atTop atTop →
      Tendsto (fun n ↦ n77_o9_S 3 (ks n) (cexp (2 * π * I * a))) atTop
        (𝓝 (3 / (1 - 2 * cexp (2 * π * I * a)))) ∧
      Tendsto (fun n ↦ Real.log ‖n77_o9_S 3 (ks n) (cexp (2 * π * I * a))‖ / ks n) atTop
        (𝓝 0) := fun ks hks hkt ↦
    n77_o9_c145_locus_seq h0 h1 ks (fun n ↦ ⟨(hks n).1, (hks n).2.1,
      (hloc _ (hks n).1 (hks n).2.1).2 (hks n).2.2⟩) hkt
  refine ⟨hiff, fun k hk h3 hmk ↦ (n77_o9_locus_facts hk h3 ((hloc k hk h3).2 hmk)).2,
    fun K ↦ ?_, ?_, hon, hoff, ?_⟩
  · obtain ⟨k₀, C, hC⟩ := n77_o9_c145_expansion h0 h1 K
    exact ⟨k₀, C, fun k hk h3 hmk hkk ↦ hC k hk h3 ((hloc k hk h3).2 hmk) hkk⟩
  · obtain ⟨k₀, C, hC⟩ := n77_o9_c145_locus h0 h1
    exact ⟨k₀, C, fun k hk h3 hmk hkk ↦ hC k hk h3 ((hloc k hk h3).2 hmk) hkk⟩
  · rintro ⟨L, hL⟩
    have hm1 : 1 ≤ m := by omega
    set ks1 : ℕ → ℕ := fun n ↦ m * (6 * n + 1)
    set ks2 : ℕ → ℕ := fun n ↦ 6 * m * n + 1
    have ht1 : Tendsto ks1 atTop atTop :=
      tendsto_atTop_mono (fun n ↦ by simp only [ks1, id]; nlinarith) tendsto_id
    have ht2 : Tendsto ks2 atTop atTop :=
      tendsto_atTop_mono (fun n ↦ by simp only [ks2, id]; nlinarith) tendsto_id
    have hk1 : ∀ n, Odd (ks1 n) ∧ ¬ 3 ∣ ks1 n ∧ m ∣ ks1 n := fun n ↦ by
      refine ⟨hm.mul ⟨3 * n, by ring⟩, fun h ↦ ?_, Dvd.intro _ rfl⟩
      rcases (Nat.Prime.dvd_mul Nat.prime_three).1 h with h | h
      · exact hm3 h
      · omega
    have hk2 : ∀ n, Odd (ks2 n) ∧ ¬ 3 ∣ ks2 n ∧ ¬ m ∣ ks2 n := fun n ↦ by
      refine ⟨⟨3 * m * n, by simp only [ks2]; ring⟩, by
        simp only [ks2]; rw [show 6 * m * n + 1 = 3 * (2 * m * n) + 1 by ring]; omega,
        fun h ↦ ?_⟩
      have : m ∣ 1 := (Nat.dvd_add_right (Dvd.intro (6 * n) (by ring))).1 h
      have := Nat.le_of_dvd one_pos this
      omega
    have e1 := tendsto_nhds_unique (hL ks1 (fun n ↦ ⟨(hk1 n).1, (hk1 n).2.1⟩) ht1)
      (hon ks1 hk1 ht1).2
    have e2 := tendsto_nhds_unique (hL ks2 (fun n ↦ ⟨(hk2 n).1, (hk2 n).2.1⟩) ht2)
      (hoff ks2 hk2 ht2)
    have hV := n53_vv_Vol_pos h0 h1
    have : 0 < n53_Vol a / (6 * π) := by positivity
    linarith

/-- A rational `a = u/v ∈ (0, 1)` not of the form of (2) is off the locus for every odd `k`,
`3 ∤ k`. -/
lemma n77_o9_not_locus {u v k : ℕ} (hu : 0 < u) (hlt : u < v)
    (hnot : ¬ ∃ m, v = 2 * m ∧ 5 ≤ m ∧ Odd m ∧ ¬ 3 ∣ m ∧ 3 ∣ u + m) (hk : Odd k)
    (h3 : ¬ 3 ∣ k) : ¬ ∃ m, v = 2 * m ∧ m ∣ k ∧ 3 ∣ u + m := by
  rintro ⟨m, hv, hmk, h3m⟩
  have hm : Odd m := Odd.of_dvd_nat hk hmk
  have hm3 : ¬ 3 ∣ m := fun h ↦ h3 (h.trans hmk)
  refine hnot ⟨m, hv, ?_, hm, hm3, h3m⟩
  obtain ⟨j, rfl⟩ := hm
  rcases Nat.lt_or_ge j 2 with hj | hj
  · interval_cases j
    · omega
    · exact absurd ⟨1, rfl⟩ hm3
  · omega

/-- Liouville: for an algebraic irrational `a`, `‖(2a + 1)k/6‖ ≥ e^{−εk}` eventually, along
every sequence `k → ∞`. -/
lemma n77_o9_liouville {a : ℝ} (ha : Irrational a) {f : ℤ[X]} (f0 : f ≠ 0)
    (fa : eval a (map (algebraMap ℤ ℝ) f) = 0) (ks : ℕ → ℕ) (hkt : Tendsto ks atTop atTop) :
    ∀ ε > 0, ∀ᶠ n in atTop, Real.exp (-(ε * ks n)) ≤
      |(2 * a + 1) * ks n / 6 - round ((2 * a + 1) * ks n / 6)| := fun ε hε ↦ by
  obtain ⟨A, hA, hL⟩ := Liouville.exists_pos_real_of_irrational_root ha f0 fa
  set N := f.natDegree
  have hkr : Tendsto (fun n ↦ (ks n : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop.comp hkt
  have hg := ((Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero N).comp
    (hkr.const_mul_atTop hε)).const_mul (3 * A * (2 / ε) ^ N)
  rw [mul_zero] at hg
  filter_upwards [hg.eventually (gt_mem_nhds one_pos), hkt.eventually_ge_atTop 1] with n hn hk1
  simp only [Function.comp] at hn
  set k := ks n
  have hk1r : (1 : ℝ) ≤ k := by exact_mod_cast hk1
  set y := (2 * a + 1) * (k : ℝ) / 6
  set r := round y
  set P := (2 * (k : ℝ)) ^ N
  have hP : 0 < P := by positivity
  have hb : (((2 * k - 1 : ℕ) : ℝ) + 1) = 2 * k := by
    rw [Nat.cast_sub (by omega)]; push_cast; ring
  have hd := hL (6 * r - k) (2 * k - 1)
  rw [hb] at hd
  set d := a - ((6 * r - k : ℤ) : ℝ) / (2 * k)
  have hyr : y - r = k / 3 * d := by
    simp only [y, d]; push_cast; field_simp; ring
  have hPe : (2 / ε) ^ N * (ε * k) ^ N = P := by
    rw [← mul_pow]; congr 1; field_simp
  have hn' : 3 * A * P * Real.exp (-(ε * k)) < 1 := by
    rw [← hPe]; linarith [show 3 * A * (2 / ε) ^ N * ((ε * k) ^ N * Real.exp (-(ε * k))) =
      3 * A * ((2 / ε) ^ N * (ε * k) ^ N) * Real.exp (-(ε * k)) by ring]
  have hE := Real.exp_pos (-(ε * k))
  rw [hyr, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < k / 3)]
  have hAP : 0 < A * P := mul_pos hA hP
  have h1 : 3 * Real.exp (-(ε * k)) * (A * P) < |d| * (A * P) := by nlinarith
  have h2 := lt_of_mul_lt_mul_right h1 hAP.le
  nlinarith [abs_nonneg d]

/-- **Corollary 145 (3)**: (a) for a rational `a = u/v ∈ (0, 1)` not of the form of (2),
`|𝒲̃_{[3]}(T₀; p₀)| ≥ 2/(3v)` for every odd `k`, `3 ∤ k`, `S_{3,k}(z) = 𝒲̃Π(1 + O(1/k))` and
`(1/k)log|S_{3,k}(z)| → Vol(z)/(6π)`; (b) the same limit along every sequence with
`‖(2a + 1)k/6‖ ≥ e^{−o(k)}`; (c) in particular for every algebraic irrational `a`. -/
theorem n77_o9_c145_three :
    (∀ u v : ℕ, u.Coprime v → 0 < u → u < v →
      (¬ ∃ m, v = 2 * m ∧ 5 ≤ m ∧ Odd m ∧ ¬ 3 ∣ m ∧ 3 ∣ u + m) → ∀ a : ℝ, a = u / v →
      (∀ k : ℕ, Odd k → ¬ 3 ∣ k →
        2 / (3 * v) ≤ ‖n77_o9_W 3 (n50_t291_p0 3 k) (n77_o9_T0 3 k a)‖) ∧
      (∃ k₀ : ℕ, ∃ C : ℝ, ∀ k : ℕ, Odd k → ¬ 3 ∣ k → k₀ ≤ k →
        ‖n77_o9_S 3 k (cexp (2 * π * I * a)) -
            n77_o9_W 3 (n50_t291_p0 3 k) (n77_o9_T0 3 k a) * n53_Pi a (k / 3)‖ ≤
          C / k * ‖n77_o9_W 3 (n50_t291_p0 3 k) (n77_o9_T0 3 k a) * n53_Pi a (k / 3)‖) ∧
      (∀ ks : ℕ → ℕ, (∀ n, Odd (ks n) ∧ ¬ 3 ∣ ks n) → Tendsto ks atTop atTop →
        Tendsto (fun n ↦ Real.log ‖n77_o9_S 3 (ks n) (cexp (2 * π * I * a))‖ / ks n) atTop
          (𝓝 (n53_Vol a / (6 * π))))) ∧
    (∀ a : ℝ, 0 < a → a < 1 → ∀ ks : ℕ → ℕ, (∀ n, Odd (ks n) ∧ ¬ 3 ∣ ks n) →
      Tendsto ks atTop atTop →
      (∀ ε > 0, ∀ᶠ n in atTop, Real.exp (-(ε * ks n)) ≤
        |(2 * a + 1) * ks n / 6 - round ((2 * a + 1) * ks n / 6)|) →
      Tendsto (fun n ↦ Real.log ‖n77_o9_S 3 (ks n) (cexp (2 * π * I * a))‖ / ks n) atTop
        (𝓝 (n53_Vol a / (6 * π)))) ∧
    (∀ a : ℝ, 0 < a → a < 1 → Irrational a → ∀ f : ℤ[X], f ≠ 0 →
      eval a (map (algebraMap ℤ ℝ) f) = 0 →
      ∀ ks : ℕ → ℕ, (∀ n, Odd (ks n) ∧ ¬ 3 ∣ ks n) → Tendsto ks atTop atTop →
      Tendsto (fun n ↦ Real.log ‖n77_o9_S 3 (ks n) (cexp (2 * π * I * a))‖ / ks n) atTop
        (𝓝 (n53_Vol a / (6 * π)))) := by
  refine ⟨fun u v huv hu hlt hnot a ha ↦ ?_, fun a h0 h1 ks hks hkt hy ↦
    n77_o9_c145_seq h0 h1 ks hks hkt hy, fun a h0 h1 hirr f f0 fa ks hks hkt ↦
    n77_o9_c145_seq h0 h1 ks hks hkt (n77_o9_liouville hirr f0 fa ks hkt)⟩
  have hv0 : 0 < v := by omega
  have hvr : (0 : ℝ) < v := by exact_mod_cast hv0
  have h0 : 0 < a := by rw [ha]; exact div_pos (by exact_mod_cast hu) hvr
  have h1 : a < 1 := by rw [ha, div_lt_one hvr]; exact_mod_cast hlt
  have hround : ∀ k : ℕ, Odd k → ¬ 3 ∣ k → 1 / ((6 * v : ℕ) : ℝ) ≤
      |(2 * a + 1) * k / 6 - round ((2 * a + 1) * k / 6)| := fun k hk h3 ↦ by
    rw [ha]; exact n77_o9_round_rat huv hv0 hk h3 (n77_o9_not_locus hu hlt hnot hk h3)
  have hW : ∀ k : ℕ, Odd k → ¬ 3 ∣ k →
      2 / (3 * v) ≤ ‖n77_o9_W 3 (n50_t291_p0 3 k) (n77_o9_T0 3 k a)‖ := fun k hk h3 ↦ by
    refine le_trans (le_of_eq ?_) ((mul_le_mul_of_nonneg_left (hround k hk h3)
      (by norm_num : (0 : ℝ) ≤ 4)).trans (n77_o9_W3_round hk h3 a))
    push_cast; field_simp; ring
  have hd : (0 : ℝ) < 2 / (3 * v) := by positivity
  refine ⟨hW, ?_, fun ks hks hkt ↦ n77_o9_c145_seq h0 h1 ks hks hkt
    (n77_o9_eps_of_bound (by positivity) ks hkt _ fun n ↦ hround _ (hks n).1 (hks n).2)⟩
  obtain ⟨k₀, C, hC⟩ := (n77_o9_t311_seq (h := 3) (by norm_num) h0 h1).2 _ hd
  refine ⟨k₀, C * 3 / (2 / (3 * v)), fun k hk h3 hkk ↦ ?_⟩
  have hc : (3 : ℕ).Coprime k := (Nat.Prime.coprime_iff_not_dvd Nat.prime_three).2 h3
  have := hC k hk hc hkk (hW k hk h3)
  have e3 : ((3 : ℕ) : ℝ) = 3 := by norm_num
  rw [e3] at this
  refine this.trans (le_of_eq ?_)
  have hk0 : (0 : ℝ) < k := by exact_mod_cast hk.pos
  field_simp

/-- The bad set `‖(2a + 1)k/6‖ < δ` meets `(0, 1)` in measure `≤ 18δ` (`k ≥ 1`). -/
lemma n77_o9_bad_measure {δ : ℝ} (hδ : 0 < δ) {k : ℕ} (hk : 1 ≤ k) :
    MeasureTheory.volume ({a : ℝ | |(2 * a + 1) * k / 6 - round ((2 * a + 1) * k / 6)| < δ} ∩
      Ioo 0 1) ≤ ENNReal.ofReal (18 * δ) := by
  have hkr : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have hk0 : (0 : ℝ) < k := by linarith
  have hsub : {a : ℝ | |(2 * a + 1) * k / 6 - round ((2 * a + 1) * k / 6)| < δ} ∩ Ioo 0 1 ⊆
      ⋃ n ∈ Finset.range (k + 2), Metric.ball ((6 * (n : ℝ) - k) / (2 * k)) (3 * δ / k) := by
    rintro a ⟨ha, h0, h1⟩
    replace ha : |(2 * a + 1) * k / 6 - round ((2 * a + 1) * k / 6)| < δ := ha
    set y := (2 * a + 1) * (k : ℝ) / 6
    set N := round y
    have hr := abs_sub_round y
    rw [abs_le] at hr
    have hN0 : (0 : ℤ) ≤ N := by
      have : (-1 : ℝ) < N := by
        have : 0 < y := by positivity
        linarith [hr.2]
      exact_mod_cast (show (-1 : ℤ) < N by exact_mod_cast this)
    have hN1 : N < (k + 2 : ℤ) := by
      have : (N : ℝ) < k + 2 := by
        have : y < k := by simp only [y]; nlinarith
        linarith [hr.1]
      exact_mod_cast this
    refine Set.mem_iUnion₂.2 ⟨N.toNat, Finset.mem_range.2 (by omega), ?_⟩
    have hNn : ((N.toNat : ℕ) : ℝ) = N := by exact_mod_cast Int.toNat_of_nonneg hN0
    rw [Metric.mem_ball, Real.dist_eq, hNn]
    have e : a - (6 * N - k) / (2 * k) = 3 / k * (y - N) := by
      simp only [y]; field_simp; ring
    rw [e, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 3 / k)]
    calc 3 / k * |y - N| < 3 / k * δ := mul_lt_mul_of_pos_left ha (by positivity)
      _ = 3 * δ / k := by ring
  calc _ ≤ MeasureTheory.volume
        (⋃ n ∈ Finset.range (k + 2), Metric.ball ((6 * (n : ℝ) - k) / (2 * k)) (3 * δ / k)) :=
        MeasureTheory.measure_mono hsub
    _ ≤ ∑ n ∈ Finset.range (k + 2),
        MeasureTheory.volume (Metric.ball ((6 * (n : ℝ) - k) / (2 * k)) (3 * δ / k)) :=
        MeasureTheory.measure_biUnion_finset_le _ _
    _ = ∑ n ∈ Finset.range (k + 2), ENNReal.ofReal (2 * (3 * δ / k)) := by
        simp only [Real.volume_ball]
    _ = ((k + 2 : ℕ) : ENNReal) * ENNReal.ofReal (2 * (3 * δ / k)) := by
        rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    _ = ENNReal.ofReal (((k + 2 : ℕ) : ℝ) * (2 * (3 * δ / k))) := by
        rw [ENNReal.ofReal_mul (Nat.cast_nonneg _), ENNReal.ofReal_natCast]
    _ ≤ ENNReal.ofReal (18 * δ) := by
        refine ENNReal.ofReal_le_ofReal ?_
        push_cast
        rw [show (k + 2 : ℝ) * (2 * (3 * δ / k)) = 6 * δ * ((k + 2) / k) by ring]
        have : ((k : ℝ) + 2) / k ≤ 3 := by rw [div_le_iff₀ hk0]; linarith
        nlinarith

/-- Lebesgue-almost every `a ∈ (0, 1)`: `‖(2a + 1)k/6‖ ≥ e^{−εk}` for all large `k`, for every
`ε > 0` (Borel–Cantelli). -/
lemma n77_o9_ae_round :
    ∀ᵐ (a : ℝ) ∂(MeasureTheory.volume.restrict (Ioo (0 : ℝ) 1)), ∀ ε > 0, ∀ᶠ k : ℕ in atTop,
      Real.exp (-(ε * k)) ≤ |(2 * a + 1) * k / 6 - round ((2 * a + 1) * k / 6)| := by
  have hj : ∀ j : ℕ, ∀ᵐ (a : ℝ) ∂(MeasureTheory.volume.restrict (Ioo (0 : ℝ) 1)),
      ∀ᶠ k : ℕ in atTop, Real.exp (-(1 / (j + 1 : ℝ) * k)) ≤
        |(2 * a + 1) * k / 6 - round ((2 * a + 1) * k / 6)| := fun j ↦ by
    set c : ℝ := 1 / (j + 1 : ℝ)
    have hc : 0 < c := by positivity
    set r := Real.exp (-c)
    have hr0 : 0 ≤ r := (Real.exp_pos _).le
    have hr1 : r < 1 := Real.exp_lt_one_iff.2 (by linarith)
    set S : ℕ → Set ℝ := fun k ↦
      {a : ℝ | |(2 * a + 1) * k / 6 - round ((2 * a + 1) * k / 6)| < Real.exp (-(c * k))}
    have hrk : ∀ k : ℕ, Real.exp (-(c * k)) = r ^ k := fun k ↦ by
      rw [← Real.exp_nat_mul]; ring_nf
    have hbd : ∀ k : ℕ, MeasureTheory.volume.restrict (Ioo (0 : ℝ) 1) (S k) ≤
        ENNReal.ofReal (18 * r ^ k) := fun k ↦ by
      rw [MeasureTheory.Measure.restrict_apply' measurableSet_Ioo]
      rcases Nat.eq_zero_or_pos k with rfl | hk
      · refine (MeasureTheory.measure_mono Set.inter_subset_right).trans ?_
        rw [Real.volume_Ioo, pow_zero]
        exact ENNReal.ofReal_le_ofReal (by norm_num)
      · rw [← hrk]; exact n77_o9_bad_measure (Real.exp_pos _) hk
    have hsum : ∑' k, MeasureTheory.volume.restrict (Ioo (0 : ℝ) 1) (S k) ≠ ⊤ := by
      refine ne_top_of_le_ne_top ?_ (tsum_le_tsum hbd)
      rw [← ENNReal.ofReal_tsum_of_nonneg (fun k ↦ by positivity)
        ((summable_geometric_of_lt_one hr0 hr1).mul_left 18)]
      exact ENNReal.ofReal_ne_top
    filter_upwards [MeasureTheory.ae_eventually_notMem hsum] with a ha
    filter_upwards [ha] with k hk
    exact not_lt.1 hk
  filter_upwards [MeasureTheory.ae_all_iff.2 hj] with a ha ε hε
  obtain ⟨j, hj'⟩ := exists_nat_one_div_lt hε
  filter_upwards [ha j] with k hk
  refine le_trans (Real.exp_le_exp.2 ?_) hk
  have : (0 : ℝ) ≤ k := Nat.cast_nonneg k
  nlinarith

/-- Corollary 145 (3) for Lebesgue-almost every `a ∈ (0, 1)`. -/
theorem n77_o9_c145_ae :
    ∀ᵐ (a : ℝ) ∂(MeasureTheory.volume.restrict (Ioo (0 : ℝ) 1)),
      ∀ ks : ℕ → ℕ, (∀ n, Odd (ks n) ∧ ¬ 3 ∣ ks n) → Tendsto ks atTop atTop →
      Tendsto (fun n ↦ Real.log ‖n77_o9_S 3 (ks n) (cexp (2 * π * I * a))‖ / ks n) atTop
        (𝓝 (n53_Vol a / (6 * π))) := by
  filter_upwards [n77_o9_ae_round, MeasureTheory.ae_restrict_mem measurableSet_Ioo]
    with a ha hmem ks hks hkt
  exact n77_o9_c145_seq hmem.1 hmem.2 ks hks hkt fun ε hε ↦ hkt.eventually (ha ε hε)

/-- **v278 Corollary 145** (`h = 3`, `p₀ = e^{−πik/3}`, `T₀ = e^{πi(2a−1)k/3}`, `k` odd, `3 ∤ k`,
`z = e^{2πia}`).
(1) `p₀` is a primitive sixth root of unity, and for every primitive sixth root `p`:
`𝒲̃_{[3]}(T; p) = 1 − pT + 2p⁻¹T² = (1 − p⁻²T)(1 − 2pT)`, `p² = −p⁻¹`, and on `|T| = 1` the only
zero is `T = p²`.
(2) For `a = u/v ∈ (0, 1)`, `gcd(u, v) = 1`: `𝒲̃_{[3]}(T₀; p₀) = 0` for infinitely many `k` iff
`v = 2m₀`, `m₀ ≥ 5` odd, `3 ∤ m₀`, `3 ∣ u + m₀`; then it vanishes exactly for `m₀ ∣ k`, there
`z^k = −1`, `S_{3,k}(z) = 3Σ_{j<K} c_j(z)tʲ + O(k^{−K})` for every `K` (`t = −6πi/k`) and
`S_{3,k}(z) = 3/(1 − 2z) + O(1/k)`; `(1/k)log|S_{3,k}(z)|` tends to `0` along `m₀ ∣ k` and to
`Vol(z)/(6π)` along `m₀ ∤ k`, so it has no limit.
(3) For the other rationals `|𝒲̃_{[3]}(T₀; p₀)| ≥ 2/(3v)`, `S_{3,k} = 𝒲̃Π(1 + O(1/k))` and
`(1/k)log|S_{3,k}(z)| → Vol(z)/(6π)`; the same limit along every sequence with
`‖(2a + 1)k/6‖ ≥ e^{−o(k)}`, for every algebraic irrational `a`, and for almost every `a`.

Scope: `c_j(z) = n77_m9_c j z`, `t = n62_s_t (3/k)` (v276 Theorem 307 (1), `n77_m9_thm307_one`,
formalised by M9; no hypothesis is needed). The bound for `P·I(a/b)` is the decaying saddle bound
of `n77_o9_t311_both` (from v260), not v19 Theorem 7. `liminf = 0 < limsup = Vol(z)/(6π)` is
stated as the two limits along the complementary progressions `m₀ ∣ k`, `m₀ ∤ k` (which together
contain every admissible `k`) and the non-existence of a limit along all sequences. `e^{−o(k)}`
is read as `∀ε > 0`, eventually `≥ e^{−εk}`; the lower bound `2/(3v)` replaces `2 sin(π/(6v))`;
algebraic irrationals use `Liouville.exists_pos_real_of_irrational_root`, almost every `a` the
Borel–Cantelli lemma (`n77_o9_ae_round`). The value `|𝒲̃_{[3]}(1; p₀)| = 3` at `a = 1/2` (a
remark) is not included.
[formalises: v278 Corollary 145] -/
theorem n77_o9_c145 :
    ((∀ k : ℕ, Odd k → ¬ 3 ∣ k → IsPrimitiveRoot (n50_t291_p0 3 k) 6) ∧
      ∀ p : ℂ, IsPrimitiveRoot p 6 → ∀ T : ℂ,
        n77_o9_W 3 p T = 1 - p * T + 2 * p⁻¹ * T ^ 2 ∧
        n77_o9_W 3 p T = (1 - p⁻¹ ^ 2 * T) * (1 - 2 * p * T) ∧ p ^ 2 = -p⁻¹ ∧
        (‖T‖ = 1 → (n77_o9_W 3 p T = 0 ↔ T = p ^ 2))) ∧
    (∀ u v : ℕ, u.Coprime v → 0 < u → u < v →
      ({k : ℕ | Odd k ∧ ¬ 3 ∣ k ∧
        n77_o9_W 3 (n50_t291_p0 3 k) (n77_o9_T0 3 k (((u : ℝ) / v : ℝ) : ℂ)) = 0}.Infinite ↔
        ∃ m, v = 2 * m ∧ 5 ≤ m ∧ Odd m ∧ ¬ 3 ∣ m ∧ 3 ∣ u + m)) ∧
    (∀ u v m : ℕ, u.Coprime v → 0 < u → u < v → v = 2 * m → 5 ≤ m → Odd m → ¬ 3 ∣ m →
      3 ∣ u + m → ∀ a : ℝ, a = u / v →
      (∀ k : ℕ, Odd k → ¬ 3 ∣ k →
        (n77_o9_W 3 (n50_t291_p0 3 k) (n77_o9_T0 3 k a) = 0 ↔ m ∣ k)) ∧
      (∀ k : ℕ, Odd k → ¬ 3 ∣ k → m ∣ k → cexp (2 * π * I * a) ^ k = -1) ∧
      (∀ K : ℕ, ∃ k₀ : ℕ, ∃ C : ℝ, ∀ k : ℕ, Odd k → ¬ 3 ∣ k → m ∣ k → k₀ ≤ k →
        ‖n77_o9_S 3 k (cexp (2 * π * I * a)) -
          3 * ∑ j ∈ Finset.range K, n77_m9_c j (cexp (2 * π * I * a)) *
            n62_s_t (n50_t291_x0 3 k) ^ j‖ ≤ C / k ^ K) ∧
      (∃ k₀ : ℕ, ∃ C : ℝ, ∀ k : ℕ, Odd k → ¬ 3 ∣ k → m ∣ k → k₀ ≤ k →
        ‖n77_o9_S 3 k (cexp (2 * π * I * a)) - 3 / (1 - 2 * cexp (2 * π * I * a))‖ ≤ C / k) ∧
      (∀ ks : ℕ → ℕ, (∀ n, Odd (ks n) ∧ ¬ 3 ∣ ks n ∧ m ∣ ks n) → Tendsto ks atTop atTop →
        Tendsto (fun n ↦ n77_o9_S 3 (ks n) (cexp (2 * π * I * a))) atTop
          (𝓝 (3 / (1 - 2 * cexp (2 * π * I * a)))) ∧
        Tendsto (fun n ↦ Real.log ‖n77_o9_S 3 (ks n) (cexp (2 * π * I * a))‖ / ks n) atTop
          (𝓝 0)) ∧
      (∀ ks : ℕ → ℕ, (∀ n, Odd (ks n) ∧ ¬ 3 ∣ ks n ∧ ¬ m ∣ ks n) → Tendsto ks atTop atTop →
        Tendsto (fun n ↦ Real.log ‖n77_o9_S 3 (ks n) (cexp (2 * π * I * a))‖ / ks n) atTop
          (𝓝 (n53_Vol a / (6 * π)))) ∧
      ¬ ∃ L : ℝ, ∀ ks : ℕ → ℕ, (∀ n, Odd (ks n) ∧ ¬ 3 ∣ ks n) → Tendsto ks atTop atTop →
        Tendsto (fun n ↦ Real.log ‖n77_o9_S 3 (ks n) (cexp (2 * π * I * a))‖ / ks n) atTop
          (𝓝 L)) ∧
    ((∀ u v : ℕ, u.Coprime v → 0 < u → u < v →
        (¬ ∃ m, v = 2 * m ∧ 5 ≤ m ∧ Odd m ∧ ¬ 3 ∣ m ∧ 3 ∣ u + m) → ∀ a : ℝ, a = u / v →
        (∀ k : ℕ, Odd k → ¬ 3 ∣ k →
          2 / (3 * v) ≤ ‖n77_o9_W 3 (n50_t291_p0 3 k) (n77_o9_T0 3 k a)‖) ∧
        (∃ k₀ : ℕ, ∃ C : ℝ, ∀ k : ℕ, Odd k → ¬ 3 ∣ k → k₀ ≤ k →
          ‖n77_o9_S 3 k (cexp (2 * π * I * a)) -
              n77_o9_W 3 (n50_t291_p0 3 k) (n77_o9_T0 3 k a) * n53_Pi a (k / 3)‖ ≤
            C / k * ‖n77_o9_W 3 (n50_t291_p0 3 k) (n77_o9_T0 3 k a) * n53_Pi a (k / 3)‖) ∧
        (∀ ks : ℕ → ℕ, (∀ n, Odd (ks n) ∧ ¬ 3 ∣ ks n) → Tendsto ks atTop atTop →
          Tendsto (fun n ↦ Real.log ‖n77_o9_S 3 (ks n) (cexp (2 * π * I * a))‖ / ks n) atTop
            (𝓝 (n53_Vol a / (6 * π))))) ∧
      (∀ a : ℝ, 0 < a → a < 1 → ∀ ks : ℕ → ℕ, (∀ n, Odd (ks n) ∧ ¬ 3 ∣ ks n) →
        Tendsto ks atTop atTop →
        (∀ ε > 0, ∀ᶠ n in atTop, Real.exp (-(ε * ks n)) ≤
          |(2 * a + 1) * ks n / 6 - round ((2 * a + 1) * ks n / 6)|) →
        Tendsto (fun n ↦ Real.log ‖n77_o9_S 3 (ks n) (cexp (2 * π * I * a))‖ / ks n) atTop
          (𝓝 (n53_Vol a / (6 * π)))) ∧
      (∀ a : ℝ, 0 < a → a < 1 → Irrational a → ∀ f : ℤ[X], f ≠ 0 →
        eval a (map (algebraMap ℤ ℝ) f) = 0 →
        ∀ ks : ℕ → ℕ, (∀ n, Odd (ks n) ∧ ¬ 3 ∣ ks n) → Tendsto ks atTop atTop →
        Tendsto (fun n ↦ Real.log ‖n77_o9_S 3 (ks n) (cexp (2 * π * I * a))‖ / ks n) atTop
          (𝓝 (n53_Vol a / (6 * π))))) ∧
    (∀ᵐ (a : ℝ) ∂(MeasureTheory.volume.restrict (Ioo (0 : ℝ) 1)),
      ∀ ks : ℕ → ℕ, (∀ n, Odd (ks n) ∧ ¬ 3 ∣ ks n) → Tendsto ks atTop atTop →
      Tendsto (fun n ↦ Real.log ‖n77_o9_S 3 (ks n) (cexp (2 * π * I * a))‖ / ks n) atTop
        (𝓝 (n53_Vol a / (6 * π)))) :=
  ⟨⟨fun _ hk h3 ↦ by
      simpa using n77_o9_p0_prim (by norm_num) hk
        ((Nat.Prime.coprime_iff_not_dvd Nat.prime_three).2 h3),
    fun _ hp T ↦ n77_o9_c145_one hp T⟩,
    fun _ _ huv hu hlt ↦ n77_o9_c145_infinite huv hu hlt,
    fun _ _ _ huv hu hlt hv h5 hm hm3 h3u a ha ↦ n77_o9_c145_two huv hu hlt hv h5 hm hm3 h3u a ha,
    n77_o9_c145_three, n77_o9_c145_ae⟩

end MockTheta.N77
