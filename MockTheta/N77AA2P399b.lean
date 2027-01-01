module

public import MockTheta.N77AA2Win
import Mathlib.Tactic

/-!
# v284 Lemma P399 (b): the uniform full-strip asymptotic of `f_r`

* `n77_aa2_P300b_all`: `f_r(x) = e^{U(X)/T}𝔞_r(X)e^{E}`, `|E| ≤ Ct`, for every `Re X ∈ ℝ`,
  `|Im X| ≤ y₁ < π`, `T = m²t ≤ 1` (v231 Lemma P300 (b) for `Re X ≥ 0`, the window
  `n77_aa2_P300b_win`, the reversal `n77_aa2_P300b_far`);
* `n77_aa2_sum_c`: `Σ_ρ (θ_ρ/m − ½) = r + ½`;
* `n77_aa2_a_bound`: `|𝔞_r(X)| ≤ Ce^{2max(−Re X, 0)}` (the exponent is `(2r + 1)/m < 2`);
* `n77_aa2_a_diff`: `𝔞_r` is holomorphic on the strip `|Im X| < π`;
* `n77_aa2_P399b`, `n77_aa2_P399`: the statements of the text.
-/

@[expose] public section

open Complex Finset Set Filter Topology
open scoped Real QTheory

noncomputable section

namespace MockTheta.N77

open MockTheta.V231 MockTheta.V189 MockTheta.Z8 MockTheta.Z10 MockTheta.N76 MockTheta.N49
  MockTheta.N9 QSeries.Analytic

/-- Lemma P300 (b) on the whole strip: `f_r(x) = e^{U(X)/T}𝔞_r(X)e^{E}`, `|E| ≤ Ct`,
`X = m²tx`, `|Im X| ≤ y₁ < π`, `0 < t ≤ 1/m²`. -/
theorem n77_aa2_P300b_all {m : ℕ} (hodd : Odd m) {ζ : ℂ} (hζ : IsPrimitiveRoot ζ m) {y₁ : ℝ}
    (hy₀ : 0 ≤ y₁) (hy₁ : y₁ < π) :
    ∃ C, ∀ t : ℝ, 0 < t → (m : ℝ) ^ 2 * t ≤ 1 → ∀ r, r < m → ∀ x : ℂ,
      |((m : ℂ) ^ 2 * t * x).im| ≤ y₁ → ∃ E : ℂ, ‖E‖ ≤ C * t ∧
        z8_f m ζ t r x = cexp (z8_U ((m : ℂ) ^ 2 * t * x) / ((m : ℂ) ^ 2 * t)) *
          z8_a m ζ r ((m : ℂ) ^ 2 * t * x) * cexp E := by
  obtain ⟨C₁, h₁⟩ := n76_P300b_y hodd hζ hy₀ hy₁
  obtain ⟨C₂, h₂⟩ := n77_aa2_P300b_win hodd hζ hy₀ hy₁
  obtain ⟨C₃, h₃⟩ := n77_aa2_P300b_far hodd hζ hy₀ hy₁
  refine ⟨|C₁| + |C₂| + |C₃|, fun t ht hT r hr x hx ↦ ?_⟩
  have hb : ∀ C : ℝ, C ≤ |C₁| + |C₂| + |C₃| → ∀ E : ℂ, ‖E‖ ≤ C * t →
      ‖E‖ ≤ (|C₁| + |C₂| + |C₃|) * t := fun C hC E hE ↦ hE.trans (by nlinarith)
  have a1 := le_abs_self C₁
  have a2 := le_abs_self C₂
  have a3 := le_abs_self C₃
  have b1 := abs_nonneg C₁
  have b2 := abs_nonneg C₂
  have b3 := abs_nonneg C₃
  rcases le_or_gt 0 ((m : ℂ) ^ 2 * t * x).re with h0 | h0
  · obtain ⟨E, hE, hf⟩ := h₁ t ht r hr x h0 hx
    exact ⟨E, hb C₁ (by linarith) E hE, hf⟩
  rcases le_or_gt (-(2 * (m : ℝ) ^ 2 * t)) ((m : ℂ) ^ 2 * t * x).re with h1 | h1
  · obtain ⟨E, hE, hf⟩ := h₂ t ht hT r hr x h1 h0.le hx
    exact ⟨E, hb C₂ (by linarith) E hE, hf⟩
  · obtain ⟨E, hE, hf⟩ := h₃ t ht r hr x h1 hx
    exact ⟨E, hb C₃ (by linarith) E hE, hf⟩

lemma n77_aa2_sum_succ (n : ℕ) : ∑ ρ ∈ range n, ((ρ : ℝ) + 1) = n * (n + 1) / 2 := by
  induction n with
  | zero => simp
  | succ n ih => rw [sum_range_succ, ih]; push_cast; ring

/-- `Σ_{ρ<m} (θ_ρ/m − ½) = r + ½` for `θ_ρ = ρ + 1 + m·[ρ + 1 ≤ r]`, `r < m`. -/
lemma n77_aa2_sum_c {m r : ℕ} (hr : r < m) :
    ∑ ρ ∈ range m, (z8_th m r (ρ + 1) / m - 1 / 2) = r + 1 / 2 := by
  have hm : 0 < m := by omega
  have hm' : (0 : ℝ) < m := by exact_mod_cast hm
  have heps : ∑ ρ ∈ range m, z8_eps r (ρ + 1) = r := by
    have hmr : m = r + (m - r) := by omega
    rw [hmr, sum_range_add]
    have h1 : ∑ ρ ∈ range r, z8_eps r (ρ + 1) = r := by
      rw [sum_congr rfl fun ρ hρ ↦ (show z8_eps r (ρ + 1) = 1 by
        simp [z8_eps, show ρ + 1 ≤ r by have := mem_range.1 hρ; omega])]
      simp
    have h2 : ∑ ρ ∈ range (m - r), z8_eps r (r + ρ + 1) = 0 :=
      sum_eq_zero fun ρ _ ↦ by simp [z8_eps]
    rw [h1, h2, add_zero]
  have hθ : ∀ ρ : ℕ, z8_th m r (ρ + 1) / m - 1 / 2 =
      ((ρ : ℝ) + 1) / m + z8_eps r (ρ + 1) - 1 / 2 := fun ρ ↦ by
    simp only [z8_th]; push_cast; field_simp
  have e : ∑ ρ ∈ range m, (z8_th m r (ρ + 1) / m - 1 / 2) =
      (∑ ρ ∈ range m, ((ρ : ℝ) + 1)) / m + ∑ ρ ∈ range m, z8_eps r (ρ + 1) - m / 2 := by
    simp only [hθ, sum_sub_distrib, sum_add_distrib, ← sum_div, sum_const, card_range,
      nsmul_eq_mul]
    ring
  rw [e, heps, n77_aa2_sum_succ]
  field_simp
  ring

/-- `|𝔞_r(X)| ≤ Ce^{2max(−Re X, 0)}` for `|Im X| ≤ y₁ < π`. -/
theorem n77_aa2_a_bound {m : ℕ} (hodd : Odd m) {ζ : ℂ} (hζ : IsPrimitiveRoot ζ m) {y₁ : ℝ}
    (hy₀ : 0 ≤ y₁) (hy₁ : y₁ < π) :
    ∃ C, ∀ r, r < m → ∀ X : ℂ, |X.im| ≤ y₁ →
      ‖z8_a m ζ r X‖ ≤ C * Real.exp (2 * max (-X.re) 0) := by
  have hm := hodd.pos
  have hm' : (0 : ℝ) < m := by exact_mod_cast hm
  have hm0 : (m : ℂ) ≠ 0 := by exact_mod_cast hm.ne'
  obtain ⟨Ca, hCa⟩ := n76_a_bound_y hodd hζ hy₀ hy₁
  obtain ⟨δ, hδ0, hδ⟩ := n76_delta_y hodd hy₀ hy₁
  set Λ := |Real.log δ| + Real.log 2 with hΛ
  have hζ1 : ‖ζ‖ = 1 := hζ.norm'_eq_one hm.ne'
  have hpow : ∀ ρ : ℕ, (ζ ^ (ρ + 1)) ^ m = 1 := fun ρ ↦ by
    rw [← pow_mul, mul_comm, pow_mul, hζ.pow_eq_one, one_pow]
  have hlog : ∀ y : ℝ, δ ≤ y → y ≤ 2 → |Real.log y| ≤ Λ := by
    intro y h1 h2
    have hy : 0 < y := lt_of_lt_of_le hδ0 h1
    rcases le_or_gt 1 y with hy1 | hy1
    · rw [abs_of_nonneg (Real.log_nonneg hy1)]
      have := Real.log_le_log hy h2
      have : 0 ≤ |Real.log δ| := abs_nonneg _
      linarith
    · rw [abs_of_neg (Real.log_neg hy hy1)]
      have := Real.log_le_log hδ0 h1
      have := neg_abs_le (Real.log δ)
      have : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
      linarith
  have hnorm2 : ∀ w : ℂ, ‖w‖ ≤ 1 → ‖1 + w‖ ≤ 2 := fun w hw ↦
    (norm_add_le _ _).trans (by rw [norm_one]; linarith)
  refine ⟨max |Ca| (Real.exp (3 * m * Λ)), fun r hr X hX ↦ ?_⟩
  rcases le_or_gt 0 X.re with h0 | h0
  · rw [max_eq_right (show -X.re ≤ 0 by linarith), mul_zero, Real.exp_zero, mul_one]
    exact (hCa r hr X h0 hX).trans ((le_abs_self _).trans (le_max_left _ _))
  rw [max_eq_left (show (0 : ℝ) ≤ -X.re by linarith)]
  refine le_trans ?_ (mul_le_mul_of_nonneg_right (le_max_right _ _) (Real.exp_pos _).le)
  rw [← Real.exp_add, z8_a, norm_mul, norm_pow, hζ1, one_pow, one_mul, Complex.norm_exp,
    Real.exp_le_exp, z8_B]
  simp only [sub_re, add_re, re_sum, re_ofReal_mul]
  -- the real parts of the logarithms
  have hlX : ∀ ρ : ℕ, |(z8_l m ζ (ρ + 1) X).re - (-X.re / m)| ≤ Λ := by
    intro ρ
    set w := ζ ^ (ρ + 1) * cexp (-X / m) with hwd
    have hw0 : w ≠ 0 := mul_ne_zero (pow_ne_zero _ (hζ.ne_zero hm.ne')) (Complex.exp_ne_zero _)
    have hwn : ‖w‖ = Real.exp (-X.re / m) := by
      rw [hwd, norm_mul, norm_pow, hζ1, one_pow, one_mul, Complex.norm_exp]
      congr 1
      rw [show (m : ℂ) = ((m : ℝ) : ℂ) by norm_cast, div_ofReal_re]; simp [neg_div]
    have hinv : w⁻¹ = (ζ ^ (ρ + 1))⁻¹ * cexp (-(-X) / m) := by
      rw [hwd, mul_inv, ← Complex.exp_neg]; congr 2; ring
    have hpinv : ((ζ ^ (ρ + 1))⁻¹) ^ m = 1 := by rw [inv_pow, hpow, inv_one]
    have hd := hδ _ hpinv (-X) (by simp; linarith) (by simpa using hX)
    rw [← hinv] at hd
    have hn1 : ‖w⁻¹‖ ≤ 1 := by
      rw [norm_inv, hwn, inv_le_one₀ (Real.exp_pos _), Real.one_le_exp_iff]
      have : X.re / m < 0 := div_neg_of_neg_of_pos h0 hm'
      rw [neg_div]; linarith
    have e : ‖1 + w‖ = ‖w‖ * ‖1 + w⁻¹‖ := by
      rw [← norm_mul, mul_add, mul_one, mul_inv_cancel₀ hw0, add_comm]
    have hl := hlog _ hd (hnorm2 _ hn1)
    rw [z8_l, ← hwd, Complex.log_re, e, Real.log_mul (by positivity)
      (by have := lt_of_lt_of_le hδ0 hd; positivity), hwn, Real.log_exp]
    simpa using hl
  have hl0 : ∀ ρ : ℕ, |(z8_l m ζ (ρ + 1) 0).re| ≤ Λ := by
    intro ρ
    have hd := hδ _ (hpow ρ) 0 le_rfl (by simpa using hy₀)
    rw [z8_l, Complex.log_re]
    refine hlog _ hd (hnorm2 _ ?_)
    simp [hζ1]
  -- assemble
  have hsc := n77_aa2_sum_c hr
  set c : ℕ → ℝ := fun ρ ↦ z8_th m r (ρ + 1) / m - 1 / 2 with hcd
  have hc : ∀ ρ ∈ range m, |c ρ| ≤ 2 := fun ρ hρ ↦ by
    have h1 := z8_th_nonneg m r (ρ + 1)
    have h2 := z8_th_le (m := m) (r := r) (by have := mem_range.1 hρ; omega : ρ + 1 ≤ m)
    have h3 : z8_th m r (ρ + 1) / m ≤ 2 := by rw [div_le_iff₀ hm']; linarith
    have h4 : 0 ≤ z8_th m r (ρ + 1) / m := by positivity
    simp only [hcd]; rw [abs_le]; constructor <;> linarith
  have t1 : ∑ ρ ∈ range m, c ρ * (z8_l m ζ (ρ + 1) X).re ≤
      (r + 1 / 2) * (-X.re / m) + ∑ ρ ∈ range m, 2 * Λ := by
    rw [← hsc, sum_mul, ← sum_add_distrib]
    refine sum_le_sum fun ρ hρ ↦ ?_
    have := hlX ρ
    have h1 : c ρ * ((z8_l m ζ (ρ + 1) X).re - (-X.re / m)) ≤ 2 * Λ := by
      refine (le_abs_self _).trans ?_
      rw [abs_mul]
      exact mul_le_mul (hc ρ hρ) this (abs_nonneg _) (by norm_num)
    rw [mul_sub] at h1
    simp only [hcd] at h1 ⊢
    linarith
  have t2 : -∑ ρ ∈ range m, ((((ρ + 1 : ℕ) : ℝ)) / m - 1 / 2) * (z8_l m ζ (ρ + 1) 0).re ≤
      ∑ ρ ∈ range m, Λ := by
    rw [← sum_neg_distrib]
    refine sum_le_sum fun ρ hρ ↦ ?_
    have hc : |(((ρ + 1 : ℕ) : ℝ)) / m - 1 / 2| ≤ 1 := by
      have h2 : ((ρ + 1 : ℕ) : ℝ) ≤ m := by exact_mod_cast (mem_range.1 hρ)
      have h3 : ((ρ + 1 : ℕ) : ℝ) / m ≤ 1 := by rw [div_le_iff₀ hm']; linarith
      have h4 : 0 ≤ ((ρ + 1 : ℕ) : ℝ) / m := by positivity
      rw [abs_le]; constructor <;> linarith
    calc _ ≤ |(((ρ + 1 : ℕ) : ℝ) / m - 1 / 2) * (z8_l m ζ (ρ + 1) 0).re| := neg_le_abs _
      _ = |((ρ + 1 : ℕ) : ℝ) / m - 1 / 2| * |(z8_l m ζ (ρ + 1) 0).re| := abs_mul _ _
      _ ≤ 1 * Λ := by gcongr; exact hl0 ρ
      _ = Λ := one_mul _
  rw [sum_const, card_range, nsmul_eq_mul] at t1 t2
  have hr2 : ((r : ℝ) + 1 / 2) / m ≤ 1 := by
    rw [div_le_one hm']; have : (r : ℝ) + 1 ≤ m := by exact_mod_cast hr
    linarith
  have hX0 : 0 ≤ -X.re := by linarith
  have e1 : -((r : ℝ) + 1 / 2) / m * X.re = ((r + 1 / 2) / m) * (-X.re) := by ring
  have e2 : ((r : ℝ) + 1 / 2) * (-X.re / m) = ((r + 1 / 2) / m) * (-X.re) := by ring
  rw [e1]
  have : ((r : ℝ) + 1 / 2) / m * -X.re ≤ 1 * -X.re := mul_le_mul_of_nonneg_right hr2 hX0
  nlinarith

/-- `𝔞_r` is holomorphic on the strip `|Im X| < π`. -/
theorem n77_aa2_a_diff {m : ℕ} (hodd : Odd m) {ζ : ℂ} (hζ : IsPrimitiveRoot ζ m) (r : ℕ) :
    DifferentiableOn ℂ (z8_a m ζ r) z10_St := by
  have hpow : ∀ ρ : ℕ, (ζ ^ (ρ + 1)) ^ m = 1 := fun ρ ↦ by
    rw [← pow_mul, mul_comm, pow_mul, hζ.pow_eq_one, one_pow]
  intro X hX
  refine DifferentiableAt.differentiableWithinAt ?_
  unfold z8_a z8_B
  refine (differentiableAt_const _).mul (DifferentiableAt.cexp ?_)
  refine DifferentiableAt.sub (DifferentiableAt.add (by fun_prop) ?_) (differentiableAt_const _)
  refine DifferentiableAt.fun_sum fun ρ _ ↦ (differentiableAt_const _).mul ?_
  unfold z8_l
  refine DifferentiableAt.clog ?_ (n77_aa2_slit hodd (hpow ρ) hX)
  fun_prop

/-- **Lemma P399 (b)** of v284 (uniform full-strip asymptotic). Let `m` be odd, `ζ` a primitive
`m`-th root of unity, `0 ≤ y₁ < π`. With `𝔞_r(X) = z^r·ζ^{r(r+1)/2}e^{B_r(X)}`
(`= ζ^{r(r+1)/2}(zY)^rΠ_{ρ≤r}(1 + ζ^ρY)𝔤(Y)`, `Y = e^{−X/m}`, principal logarithms of
`1 + ζ^ρY`): `𝔞_r` is holomorphic on the strip `|Im X| < π` and equals the amplitude of v231 for
`Re X ≥ 0`; there are `t₀ > 0`, `C` such that for `0 < t ≤ t₀`, `|z| = 1`, real `α`, `r < m`
and `X = m²tx = s + iy` with `s ∈ ℝ`, `|y| ≤ y₁`:
`f_r(x) = e^{V_α(X)/T}𝔞_r(X)(1 + η_r)`, `|η_r| ≤ Ct`, and `|𝔞_r(X)| ≤ Ce^{2max(−s, 0)}`.

Scope: `f_r` is `n76_f`, `V_α` is `z10_V` (`U = z8_U = −X²/2 + Li₂(−e^{−X}) + π²/12` with the
continued `Li₂ = Li2c`, which is the text's `U` on the whole strip), `𝔞_r` is
`z^r·z8_a m ζ r`; `ζ` is any primitive `m`-th root of unity (the text: `e^{2πih/m}`); `α` is any
real number (the asymptotic does not use `z^m = e^{2πiα}`).
[formalises: v284 Lemma P399 (b)] -/
theorem n77_aa2_P399b {m : ℕ} (hodd : Odd m) {ζ : ℂ} (hζ : IsPrimitiveRoot ζ m) {y₁ : ℝ}
    (hy₀ : 0 ≤ y₁) (hy₁ : y₁ < π) :
    (∀ z : ℂ, ∀ r : ℕ, DifferentiableOn ℂ (fun X ↦ z ^ r * z8_a m ζ r X) z10_St) ∧
    (∀ z : ℂ, ∀ r, r < m → ∀ X : ℂ, 0 ≤ X.re → |X.im| < π →
      z ^ r * z8_a m ζ r X = n76_a m ζ z r X) ∧
    ∃ t₀ C : ℝ, 0 < t₀ ∧ ∀ t : ℝ, 0 < t → t ≤ t₀ → ∀ z : ℂ, ‖z‖ = 1 → ∀ α : ℝ, ∀ r, r < m →
      ∀ x : ℂ, |(m : ℝ) ^ 2 * t * x.im| ≤ y₁ →
      (∃ η : ℂ, ‖η‖ ≤ C * t ∧ n76_f m ζ t z α r x =
        cexp (z10_V α ((m : ℂ) ^ 2 * t * x) / ((m : ℂ) ^ 2 * t)) *
          (z ^ r * z8_a m ζ r ((m : ℂ) ^ 2 * t * x)) * (1 + η)) ∧
      ‖z ^ r * z8_a m ζ r ((m : ℂ) ^ 2 * t * x)‖ ≤
        C * Real.exp (2 * max (-((m : ℂ) ^ 2 * t * x).re) 0) := by
  have hm := hodd.pos
  have hm' : (0 : ℝ) < m := by exact_mod_cast hm
  have hm0 : (m : ℂ) ≠ 0 := by exact_mod_cast hm.ne'
  refine ⟨fun z r ↦ (n77_aa2_a_diff hodd hζ r).const_mul _,
    fun z r hr X hX hXi ↦ n76_z_a_eq hodd hζ z hX hXi hr, ?_⟩
  obtain ⟨C, hC⟩ := n77_aa2_P300b_all hodd hζ hy₀ hy₁
  obtain ⟨Ca, hCa⟩ := n77_aa2_a_bound hodd hζ hy₀ hy₁
  refine ⟨min (1 / (m : ℝ) ^ 2) (1 / (|C| + 1)), 2 * |C| + |Ca|, by positivity,
    fun t ht htt z hz α r hr x hx ↦ ?_⟩
  have ht1 : t ≤ 1 / (m : ℝ) ^ 2 := htt.trans (min_le_left _ _)
  have ht2 : t ≤ 1 / (|C| + 1) := htt.trans (min_le_right _ _)
  have hT : (m : ℝ) ^ 2 * t ≤ 1 := by
    rw [le_div_iff₀ (by positivity)] at ht1; linarith
  have ht0 : (t : ℂ) ≠ 0 := by exact_mod_cast ht.ne'
  set X := (m : ℂ) ^ 2 * t * x with hXd
  have hTc : (m : ℂ) ^ 2 * t = (((m : ℝ) ^ 2 * t : ℝ) : ℂ) := by push_cast; ring
  have hXim : |X.im| ≤ y₁ := by rw [hXd, hTc, im_ofReal_mul]; exact hx
  have hzr : ‖z ^ r‖ = 1 := by rw [norm_pow, hz, one_pow]
  have hCa' := hCa r hr X hXim
  refine ⟨?_, ?_⟩
  · obtain ⟨E, hE, hf⟩ := hC t ht hT r hr x hXim
    have hE1 : ‖E‖ ≤ 1 := by
      refine hE.trans ?_
      rw [le_div_iff₀ (by positivity)] at ht2
      nlinarith [le_abs_self C, abs_nonneg C]
    refine ⟨cexp E - 1, ?_, ?_⟩
    · refine (Complex.norm_exp_sub_one_le hE1).trans ?_
      have := abs_nonneg Ca
      nlinarith [le_abs_self C, abs_nonneg C]
    · rw [n76_f, hf, z10_V, add_sub_cancel]
      have e1 : cexp ((2 * π * I * α * X + z8_U X) / ((m : ℂ) ^ 2 * t)) =
          cexp (2 * π * I * α * x) * cexp (z8_U X / ((m : ℂ) ^ 2 * t)) := by
        rw [← Complex.exp_add]; congr 1; rw [hXd]; field_simp
      rw [e1]; ring
  · rw [norm_mul, hzr, one_mul]
    refine hCa'.trans (mul_le_mul_of_nonneg_right ?_ (Real.exp_pos _).le)
    have := abs_nonneg C
    linarith [le_abs_self Ca]

/-- **Lemma P399** of v284: (a) exact bilateral interpolation (`n77_aa1_P399a`) and (b) the
uniform full-strip asymptotic (`n77_aa2_P399b`).

Scope: as in `n77_aa1_P399a` and `n77_aa2_P399b`; `ζ` is a primitive `m`-th root of unity.
[formalises: v284 Lemma P399] -/
theorem n77_aa2_P399 {m : ℕ} (hodd : Odd m) {ζ : ℂ} (hζ : IsPrimitiveRoot ζ m) :
    (∀ t : ℝ, 0 < t → ∀ z : ℂ, ‖z‖ = 1 → ∀ α : ℝ, z ^ m = cexp (2 * π * I * α) →
      (∀ r, r < m → AnalyticOnNhd ℂ (n76_f m ζ t z α r) (n76_strip m t) ∧
        ∀ j : ℤ, n76_f m ζ t z α r j = n77_aa1_T z (ζ * cexp (-(t : ℂ))) (j * m + r)) ∧
      (∀ k : ℕ, n77_aa1_T z (ζ * cexp (-(t : ℂ))) (-((k + 1 : ℕ) : ℤ)) =
        z⁻¹ ^ (k + 1) * (ζ * cexp (-(t : ℂ))) ^ (k ^ 2 + k) /
          (2 * (-(ζ * cexp (-(t : ℂ))); ζ * cexp (-(t : ℂ)))_k)) ∧
      HasSum (fun j : ℤ ↦ ∑ r ∈ range m, n76_f m ζ t z α r j)
        (Fz z (ζ * cexp (-(t : ℂ))) + 1 / (2 * z) * n9_f1z z (ζ * cexp (-(t : ℂ))))) ∧
    (∀ y₁ : ℝ, 0 ≤ y₁ → y₁ < π →
      (∀ z : ℂ, ∀ r : ℕ, DifferentiableOn ℂ (fun X ↦ z ^ r * z8_a m ζ r X) z10_St) ∧
      (∀ z : ℂ, ∀ r, r < m → ∀ X : ℂ, 0 ≤ X.re → |X.im| < π →
        z ^ r * z8_a m ζ r X = n76_a m ζ z r X) ∧
      ∃ t₀ C : ℝ, 0 < t₀ ∧ ∀ t : ℝ, 0 < t → t ≤ t₀ → ∀ z : ℂ, ‖z‖ = 1 → ∀ α : ℝ, ∀ r, r < m →
        ∀ x : ℂ, |(m : ℝ) ^ 2 * t * x.im| ≤ y₁ →
        (∃ η : ℂ, ‖η‖ ≤ C * t ∧ n76_f m ζ t z α r x =
          cexp (z10_V α ((m : ℂ) ^ 2 * t * x) / ((m : ℂ) ^ 2 * t)) *
            (z ^ r * z8_a m ζ r ((m : ℂ) ^ 2 * t * x)) * (1 + η)) ∧
        ‖z ^ r * z8_a m ζ r ((m : ℂ) ^ 2 * t * x)‖ ≤
          C * Real.exp (2 * max (-((m : ℂ) ^ 2 * t * x).re) 0)) :=
  ⟨fun _ ht _ hz _ hzm ↦ n77_aa1_P399a hodd hζ.pow_eq_one ht hz hzm,
    fun _ hy₀ hy₁ ↦ n77_aa2_P399b hodd hζ hy₀ hy₁⟩

end MockTheta.N77
