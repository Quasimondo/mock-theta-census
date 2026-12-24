module

public import MockTheta.N48T227
public import MockTheta.N71FGamma
public import MockTheta.N71FSum
public import MockTheta.N75B3Expo
public import MockTheta.N75B2Defs
import Mathlib.Tactic

/-!
# v219, Lemma P273 (c) as a proposition, and the exponents of the sectors at `q = ±i`

* `n75_g_MJ J ϰ = 𝔐⁽⁴⁾_J(ϰ) = sup{Γ(x + ½)(ρ⁽⁴⁾ϰ)^{−x} : min(J, 0.9σ₁⁽⁴⁾ϰ) ≤ x ≤ J}` with
  `ρ⁽⁴⁾ = 0.096`, `σ₁⁽⁴⁾ = 0.05` (v219, Lemma P273 (c));
* `n75_g_H273c`: Lemma P273 (c) for `c = ±z`: `|b^±_j| ≤ K·j!·0.096^{−j}` and, for
  `0 < t ≤ t₀`, `0 ≤ σ ≤ λ = √15`, `J ≥ 1`, `τ = t(1 + iσ)`, `ϰ = 1/(t(1 + σ²))`:
  `G_{±z}(τ) = e^{iV/(8τ)}𝔠_±(Σ_{j<J} b^±_jτ^j + ε)`, `|ε| ≤ C·t^{−k}(e^{−0.0392ϰ} + J𝔐⁽⁴⁾_J(ϰ))`,
  with the coefficients `b^±_j = N48.n48_cb 2 (−1) (±z) j` of Lemma P259 (a) (`N48.n48_P259a`);
* the cut `J₄ ≤ κ₄/t`, `κ₄ = √V/32` (`n75_g_Cut`), and the bound of the remainder of Lemma P273
  (c) at the cut by `C·t^{−3}e^{x*/t}` (`n75_g_K`), `x* = V/16 + 4V/65` (`N75.n75_b3_xs`): the
  three exponents `V/16 + a₄(σ) − 0.0392/(1 + σ²)` (`≤ 0.1103`), `V/16 + a₄(σ) − 0.05/(1 + σ²)`
  (the end `x₀ = 0.045ϰ`, `≤ 0.107`) and `V/16 + a₄(σ) + κ₄(log(κ₄(1 + σ²)/0.096) − 1)` (the end
  `J`, `≤ 0.1149`; tangents of `log` on three intervals), `a₄(σ) = Vσ/(8(1 + σ²))`, are all
  `≤ 0.1258 ≤ x*`.
-/

@[expose] public section

open Complex Real Set Finset

noncomputable section

namespace MockTheta.N75

open MockTheta.V210 MockTheta.V215 MockTheta.N44 MockTheta.N71

/-- `𝔐⁽⁴⁾_J(ϰ) = sup{Γ(x + ½)(ρ⁽⁴⁾ϰ)^{−x} : min(J, 0.9σ₁⁽⁴⁾ϰ) ≤ x ≤ J}`, `ρ⁽⁴⁾ = 0.096`,
`σ₁⁽⁴⁾ = 0.05` (v219, Lemma P273 (c)). -/
def n75_g_MJ (J : ℕ) (κ : ℝ) : ℝ :=
  sSup ((fun x : ℝ ↦ Real.Gamma (x + 1 / 2) * (0.096 * κ) ^ (-x)) ''
    Icc (min (J : ℝ) (0.9 * 0.05 * κ)) J)

/-- **Lemma P273 (c)** of v219 for `c = ±z`, as a proposition: the bound `|b^±_j| ≤ K·j!·ρ^{−j}`,
`ρ = ρ⁽⁴⁾ = 0.096`, and the remainder of `G_c(τ)` after `J` terms, uniformly in `J ≥ 1`, for
`0 < t ≤ t₀`, `0 ≤ σ ≤ λ`: `G_{±z}(τ) = e^{iV/(8τ)}𝔠_±(Σ_{j<J} b^±_jτ^j + ε)` with
`|ε| ≤ C·t^{−k}(e^{−κ₀⁽⁴⁾ϰ} + J𝔐⁽⁴⁾_J(ϰ))`, `κ₀⁽⁴⁾ = 0.0392`, `ϰ = Re(1/τ) = 1/(t(1 + σ²))`. -/
def n75_g_H273c : Prop :=
  (∃ K : ℝ, ∀ j : ℕ, ‖N48.n48_cb 2 (-1) zq j‖ ≤ K * j.factorial * (1 / 0.096) ^ j ∧
    ‖N48.n48_cb 2 (-1) (-zq) j‖ ≤ K * j.factorial * (1 / 0.096) ^ j) ∧
  ∃ t₀ > 0, ∃ C : ℝ, ∃ k : ℕ, ∀ (t σ : ℝ) (J : ℕ), 0 < t → t ≤ t₀ → 0 ≤ σ → σ ≤ √15 →
    1 ≤ J →
    (∃ ε : ℂ, Gx (-1) zq (n44_tau t σ) = cexp (I * Vcl / (8 * n44_tau t σ)) * n44_cc n44_w6 *
        (∑ j ∈ range J, N48.n48_cb 2 (-1) zq j * n44_tau t σ ^ j + ε) ∧
      ‖ε‖ ≤ C / t ^ k * (Real.exp (-(0.0392 * (1 / (t * (1 + σ ^ 2))))) +
        J * n75_g_MJ J (1 / (t * (1 + σ ^ 2))))) ∧
    (∃ ε : ℂ, Gx (-1) (-zq) (n44_tau t σ) =
        cexp (I * Vcl / (8 * n44_tau t σ)) * n44_cc (-n44_w6) *
        (∑ j ∈ range J, N48.n48_cb 2 (-1) (-zq) j * n44_tau t σ ^ j + ε) ∧
      ‖ε‖ ≤ C / t ^ k * (Real.exp (-(0.0392 * (1 / (t * (1 + σ ^ 2))))) +
        J * n75_g_MJ J (1 / (t * (1 + σ ^ 2)))))

/-! ### `𝔐⁽⁴⁾_J` -/

lemma n75_g_rpow_eq {κ x : ℝ} (hκ : 0 < κ) :
    (0.096 * κ) ^ (-x) = (1 / (0.096 * κ)) ^ x := by
  rw [Real.rpow_neg (by positivity), one_div, Real.inv_rpow (by positivity)]

/-- `𝔐⁽⁴⁾_J ≤ max` of the two ends. -/
lemma n75_g_MJ_le_max {J : ℕ} {κ : ℝ} (hκ : 0 < κ) :
    n75_g_MJ J κ ≤ max (n71_f_g (1 / (0.096 * κ)) (min (J : ℝ) (0.9 * 0.05 * κ)))
      (n71_f_g (1 / (0.096 * κ)) J) := by
  have hm : 0 ≤ min (J : ℝ) (0.9 * 0.05 * κ) := le_min (Nat.cast_nonneg J) (by positivity)
  refine csSup_le ⟨_, mem_image_of_mem _ ⟨min_le_left _ _, le_rfl⟩⟩ ?_
  rintro y ⟨x, hx, rfl⟩
  have e : Real.Gamma (x + 1 / 2) * (0.096 * κ) ^ (-x) = n71_f_g (1 / (0.096 * κ)) x := by
    rw [n71_f_g, n75_g_rpow_eq hκ]
  dsimp only
  rw [e]
  exact n71_f_g_le_max (by positivity) hm hx

lemma n75_g_MJ_nonneg {J : ℕ} {κ : ℝ} (hκ : 0 < κ) : 0 ≤ n75_g_MJ J κ := by
  refine Real.sSup_nonneg fun y hy ↦ ?_
  obtain ⟨x, hx, rfl⟩ := hy
  have hm : 0 ≤ min (J : ℝ) (0.9 * 0.05 * κ) := le_min (Nat.cast_nonneg J) (by positivity)
  exact (mul_pos (Real.Gamma_pos_of_pos (by linarith [hx.1])) (Real.rpow_pos_of_pos
    (by positivity) _)).le

/-! ### Sums with factorial coefficients -/

/-- `Σ_{j<J} |a_j|r^j ≤ K(J + eJ²)` if `|a_j| ≤ K·j!·R^{−j}` and `J·r ≤ eR`. -/
lemma n75_g_sum_le {a : ℕ → ℂ} {K R : ℝ} (hR : 0 < R)
    (hK : ∀ j : ℕ, ‖a j‖ ≤ K * j.factorial * (1 / R) ^ j)
    {J : ℕ} {r : ℝ} (hr : 0 ≤ r) (hz : J * r ≤ Real.exp 1 * R) :
    ∑ j ∈ range J, ‖a j‖ * r ^ j ≤ K * (J + Real.exp 1 * J ^ 2) := by
  have hK0 : 0 ≤ K := by
    have := (norm_nonneg _).trans (hK 0); simpa using this
  have hterm : ∀ j ∈ range J, ‖a j‖ * r ^ j ≤ K * (1 + Real.exp 1 * J) := by
    intro j hj
    have hjJ : (j : ℝ) + 1 ≤ J := by exact_mod_cast Finset.mem_range.1 hj
    have h1 : ‖a j‖ * r ^ j ≤ K * ((j.factorial : ℝ) * (r / R) ^ j) := by
      calc ‖a j‖ * r ^ j ≤ K * j.factorial * (1 / R) ^ j * r ^ j := by
            gcongr; exact hK j
        _ = K * ((j.factorial : ℝ) * (r / R) ^ j) := by rw [div_pow, div_pow, one_pow]; ring
    have h0 : 0 ≤ K * (Real.exp 1 * J) := by positivity
    rcases Nat.eq_zero_or_pos j with h | hj1
    · subst h; simp only [pow_zero, Nat.factorial_zero, Nat.cast_one, mul_one] at h1; linarith
    · have hjy : (j : ℝ) * (r / R) ≤ Real.exp 1 := by
        rw [← mul_div_assoc, div_le_iff₀ hR]
        nlinarith
      have h2 := n71_f_fact_pow_le hj1 (by positivity) hjy
      have h3 : √(j : ℝ) ≤ J := by
        have : (j : ℝ) ≤ J := by linarith
        refine (Real.sqrt_le_sqrt this).trans ?_
        have hJ1 : (1 : ℝ) ≤ J := by
          have : (1 : ℝ) ≤ j := by exact_mod_cast hj1
          linarith
        rw [Real.sqrt_le_left (by linarith)]; nlinarith
      calc ‖a j‖ * r ^ j ≤ K * ((j.factorial : ℝ) * (r / R) ^ j) := h1
        _ ≤ K * (Real.exp 1 * √j) := by gcongr
        _ ≤ K * (Real.exp 1 * J) := by gcongr
        _ ≤ K * (1 + Real.exp 1 * J) := by linarith
  refine (Finset.sum_le_sum hterm).trans (le_of_eq ?_)
  rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]; ring

/-! ### The end `x = J` of `𝔐⁽⁴⁾_J` -/

/-- `Γ(J + ½)(tc)^J ≤ e³(J + ½)²·max(1, e/(κc))·e^{(κ/t)(log(κc) − 1)}` for
`κ/t − 1 ≤ J ≤ κ/t` (Stirling). -/
lemma n75_g_gamJ {J : ℕ} (hJ : 1 ≤ J) {t κ c : ℝ} (ht : 0 < t) (hκ : 0 < κ) (hc : 0 < c)
    (hJt : (J : ℝ) * t ≤ κ) (hJ' : κ / t - 1 ≤ J) :
    Real.Gamma ((J : ℝ) + 1 / 2) * (t * c) ^ (J : ℝ) ≤
      Real.exp 3 * ((J : ℝ) + 1 / 2) ^ 2 * max 1 (Real.exp 1 / (κ * c)) *
        Real.exp (κ / t * (Real.log (κ * c) - 1)) := by
  rcases le_total (κ * c) (Real.exp 1) with hκc | hκc
  · refine (n71_f_gamJ hJ ht hκ hc hJt hJ' hκc).trans ?_
    have : Real.exp 1 / (κ * c) ≤ max 1 (Real.exp 1 / (κ * c)) := le_max_right _ _
    have h0 : 0 ≤ Real.exp 3 * ((J : ℝ) + 1 / 2) ^ 2 := by positivity
    have h1 : 0 ≤ Real.exp (κ / t * (Real.log (κ * c) - 1)) := (Real.exp_pos _).le
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left this h0) h1
  · have hJ0 : (1 : ℝ) ≤ J := by exact_mod_cast hJ
    have hG := gamma_stirling (x := (J : ℝ)) (by linarith)
    set b := κ * c / Real.exp 1
    have hb1 : 1 ≤ b := by simp only [b]; rw [le_div_iff₀ (Real.exp_pos 1)]; linarith
    have hlb : Real.log b = Real.log (κ * c) - 1 := by
      simp only [b]; rw [Real.log_div (by positivity) (Real.exp_pos 1).ne', Real.log_exp]
    have hlb0 : 0 ≤ Real.log b := Real.log_nonneg hb1
    have h1 : Real.exp ((J : ℝ) * Real.log J - J) * (t * c) ^ (J : ℝ) ≤
        Real.exp ((J : ℝ) * Real.log b) := by
      rw [Real.rpow_def_of_pos (by positivity), ← Real.exp_add]
      refine Real.exp_le_exp.2 ?_
      have hJtc : (J : ℝ) * (t * c) ≤ κ * c := by nlinarith
      have hl : Real.log ((J : ℝ) * (t * c)) ≤ Real.log (κ * c) :=
        Real.log_le_log (by positivity) hJtc
      rw [Real.log_mul (by positivity) (by positivity)] at hl
      nlinarith
    have hJk : (J : ℝ) ≤ κ / t := by rw [le_div_iff₀ ht]; linarith
    have h2 : Real.exp ((J : ℝ) * Real.log b) ≤ Real.exp (κ / t * Real.log b) :=
      Real.exp_le_exp.2 (mul_le_mul_of_nonneg_right hJk hlb0)
    have hm : (1 : ℝ) ≤ max 1 (Real.exp 1 / (κ * c)) := le_max_left _ _
    calc Real.Gamma ((J : ℝ) + 1 / 2) * (t * c) ^ (J : ℝ)
        ≤ Real.exp 3 * ((J : ℝ) + 1 / 2) ^ 2 * Real.exp ((J : ℝ) * Real.log J - J) *
            (t * c) ^ (J : ℝ) := by gcongr
      _ = Real.exp 3 * ((J : ℝ) + 1 / 2) ^ 2 *
            (Real.exp ((J : ℝ) * Real.log J - J) * (t * c) ^ (J : ℝ)) := by ring
      _ ≤ Real.exp 3 * ((J : ℝ) + 1 / 2) ^ 2 * 1 * Real.exp (κ / t * Real.log b) := by
          rw [mul_one]; exact mul_le_mul_of_nonneg_left (h1.trans h2) (by positivity)
      _ ≤ _ := by rw [hlb]; gcongr

/-! ### The exponents -/

lemma n75_g_xs_lo : 0.1258 ≤ n75_b3_xs := n75_b3_xs_lo

/-- `V/16 + a₄(σ) − g/(1 + σ²) ≤ x*` for `g ≥ 0.0392` (`a₄(σ) = Vσ/(8(1 + σ²))`). -/
lemma n75_g_E1 {σ g : ℝ} (hg : 0.0392 ≤ g) :
    Vcl / 16 + Vcl * σ / (8 * (1 + σ ^ 2)) - g / (1 + σ ^ 2) ≤ n75_b3_xs := by
  have hV := n71_f_Vpos
  have hV2 := Vcl_le'
  have hV1 := n71_f_V_ge
  have hx := n75_g_xs_lo
  have hD : 0 < 1 + σ ^ 2 := by positivity
  have e : Vcl * σ / (8 * (1 + σ ^ 2)) - g / (1 + σ ^ 2) = (Vcl * σ / 8 - g) / (1 + σ ^ 2) := by
    field_simp
  have h : (Vcl * σ / 8 - g) / (1 + σ ^ 2) ≤ 0.0623 := by
    rw [div_le_iff₀ hD]
    have hV3 : Vcl ^ 2 ≤ 1.0302 := by nlinarith
    nlinarith [sq_nonneg (σ * 0.9968 - Vcl)]
  linarith

/-- `log y ≤ y·e^{−q} + q − 1`, applied at the end `J`: the general step. -/
lemma n75_g_E2_gen {σ b q α eq : ℝ} (h0 : 0 ≤ σ) (hb : σ ≤ b)
    (ha : Vcl * σ / (8 * (1 + σ ^ 2)) ≤ Vcl * α / 4) (heq : Real.exp (-q) ≤ eq) (heq0 : 0 ≤ eq)
    (hnum : ∀ s : ℝ, 1.00732 ≤ s → s ≤ 1.00746 →
      s ^ 2 / 16 + s ^ 2 * α / 4 + s / 32 * (s / 32 * (1 + b ^ 2) / 0.096 * eq + q - 2) ≤
        0.1258) :
    Vcl / 16 + Vcl * σ / (8 * (1 + σ ^ 2)) +
      √Vcl / 32 * (Real.log (√Vcl / 32 * ((1 + σ ^ 2) / 0.096)) - 1) ≤ n75_b3_xs := by
  set s := √Vcl
  have hs := n71_f_s_lo
  have hs2 := n71_f_s_hi
  have hV : Vcl = s ^ 2 := n71_f_s_sq.symm
  have hy : 0 < s / 32 * ((1 + σ ^ 2) / 0.096) := by positivity
  have hl := n71_f_log_le hy q
  have he0 := Real.exp_pos (-q)
  have h1 : s / 32 * ((1 + σ ^ 2) / 0.096) * Real.exp (-q) ≤
      s / 32 * (1 + b ^ 2) / 0.096 * eq := by
    have hσb : σ ^ 2 ≤ b ^ 2 := pow_le_pow_left₀ h0 hb 2
    have : s / 32 * ((1 + σ ^ 2) / 0.096) ≤ s / 32 * (1 + b ^ 2) / 0.096 := by
      rw [mul_div_assoc]; gcongr
    exact mul_le_mul this heq he0.le (by positivity)
  have h2 : s / 32 * (Real.log (s / 32 * ((1 + σ ^ 2) / 0.096)) - 1) ≤
      s / 32 * (s / 32 * (1 + b ^ 2) / 0.096 * eq + q - 2) :=
    mul_le_mul_of_nonneg_left (by linarith) (by positivity)
  have h3 := hnum s hs hs2
  have hx := n75_g_xs_lo
  rw [hV] at ha ⊢
  linarith

lemma n75_g_exp_q54 : Real.exp (-(5 / 4)) ≤ 0.28651 := by
  have e : Real.exp (-(5 / 4)) = Real.exp (-1) * Real.exp (-(1 / 4)) := by
    rw [← Real.exp_add]; norm_num
  rw [e]
  have h1 := n71_f_exp_neg_one_le
  have h2 := n75_b3_exp_q14
  have : Real.exp (-1) * Real.exp (-(1 / 4)) ≤ 0.36788 * 0.77881 :=
    mul_le_mul h1 h2 (Real.exp_pos _).le (by norm_num)
  linarith

lemma n75_g_exp_q74 : Real.exp (-(7 / 4)) ≤ 0.17378 := by
  have e : Real.exp (-(7 / 4)) = Real.exp (-1) * Real.exp (-(3 / 4)) := by
    rw [← Real.exp_add]; norm_num
  rw [e]
  have h1 := n71_f_exp_neg_one_le
  have h2 := n75_b3_exp_q34
  have : Real.exp (-1) * Real.exp (-(3 / 4)) ≤ 0.36788 * 0.47238 :=
    mul_le_mul h1 h2 (Real.exp_pos _).le (by norm_num)
  linarith

/-- The end `J`: `V/16 + a₄(σ) + κ₄(log(κ₄(1 + σ²)/0.096) − 1) ≤ x*` for `0 ≤ σ ≤ √15`,
`κ₄ = √V/32` (largest value `0.11485` at `σ = √15`). -/
lemma n75_g_E2 {σ : ℝ} (h0 : 0 ≤ σ) (h15 : σ ≤ √15) :
    Vcl / 16 + Vcl * σ / (8 * (1 + σ ^ 2)) +
      √Vcl / 32 * (Real.log (√Vcl / 32 * ((1 + σ ^ 2) / 0.096)) - 1) ≤ n75_b3_xs := by
  have hV := n71_f_Vpos
  have h15' : σ ≤ 3.873 := h15.trans (Real.sqrt_le_iff.2 ⟨by norm_num, by norm_num⟩)
  rcases le_total σ 2 with a1 | a1
  · refine n75_g_E2_gen (b := 2) (q := 1 / 2) (α := 0.25) (eq := 0.60654) h0 a1 ?_ ?_
      (by norm_num) ?_
    · rw [div_le_iff₀ (by positivity)]
      nlinarith [sq_nonneg (σ - 1), mul_nonneg hV.le (sq_nonneg (σ - 1))]
    · rw [show -(1 / 2 : ℝ) = -(1 / 2) by norm_num]; exact n71_f_exp_neg_half_le
    · intro s hs1 hs2
      have hsq : s ^ 2 ≤ 1.015 := by nlinarith
      norm_num
      nlinarith
  rcases le_total σ 2.9 with a2 | a2
  · refine n75_g_E2_gen (b := 2.9) (q := 5 / 4) (α := 0.2) (eq := 0.28651) h0 a2 ?_
      n75_g_exp_q54 (by norm_num) ?_
    · have h := n71_f_a_le_dec (σ₁ := 2) (σ := σ) (α := 0.2) (by norm_num) a1 (by norm_num)
      have e : Vcl * σ / (8 * (1 + σ ^ 2)) = Vcl * σ / (2 * (1 + σ ^ 2)) / 4 := by
        field_simp; ring
      rw [e]; linarith
    · intro s hs1 hs2
      have hsq : s ^ 2 ≤ 1.015 := by nlinarith
      norm_num
      nlinarith
  · refine n75_g_E2_gen (b := 3.873) (q := 7 / 4) (α := 0.15410) (eq := 0.17378) h0 h15' ?_
      n75_g_exp_q74 (by norm_num) ?_
    · have h := n71_f_a_le_dec (σ₁ := 2.9) (σ := σ) (α := 0.15410) (by norm_num) a2
        (by norm_num)
      have e : Vcl * σ / (8 * (1 + σ ^ 2)) = Vcl * σ / (2 * (1 + σ ^ 2)) / 4 := by
        field_simp; ring
      rw [e]; linarith
    · intro s hs1 hs2
      have hsq : s ^ 2 ≤ 1.015 := by nlinarith
      norm_num
      nlinarith

/-! ### The cut `J₄` and the remainder of Lemma P273 (c) -/

/-- The setting of the cut at the fourth roots: `nt = V/(16t)`, `κ₄/t − 1 < J ≤ κ₄/t`,
`κ₄ = √V/32`, `t ≤ 0.004`. -/
structure n75_g_Cut (t nr : ℝ) (J : ℕ) : Prop where
  pos : 0 < t
  small : t ≤ 0.004
  nt : nr * t = Vcl / (16 * t)
  le : (J : ℝ) ≤ √Vcl / 32 / t
  gt : √Vcl / 32 / t - 1 < J

namespace n75_g_Cut

variable {t nr : ℝ} {J : ℕ} (h : n75_g_Cut t nr J)
include h

lemma one_le_J : 1 ≤ J := by
  have ht := h.pos
  have h1 : 7.8 ≤ √Vcl / 32 / t := by
    rw [le_div_iff₀ ht]; nlinarith [n71_f_s_lo, h.small]
  have : (6 : ℝ) < J := by linarith [h.gt]
  exact_mod_cast (show (1 : ℝ) ≤ J by linarith)

lemma one_le_inv : 1 ≤ 1 / t := by
  rw [le_div_iff₀ h.pos]; linarith [h.small]

lemma J_le_inv : (J : ℝ) ≤ 1 / t :=
  h.le.trans (div_le_div_of_nonneg_right (by linarith [n71_f_s_hi]) h.pos.le)

lemma J_half_sq : ((J : ℝ) + 1 / 2) ^ 2 ≤ 4 * (1 / t) ^ 2 := by
  have h1 := h.J_le_inv
  have h2 := h.one_le_inv
  nlinarith

lemma Jt_le : (J : ℝ) * t ≤ √Vcl / 32 := by
  have := h.le; rwa [le_div_iff₀ h.pos] at this

lemma expo (x : ℝ) : Real.exp (x / t) * Real.exp (nr * t) = Real.exp ((Vcl / 16 + x) / t) := by
  rw [h.nt, ← Real.exp_add]; congr 1; field_simp; ring

end n75_g_Cut

/-- **The remainder of Lemma P273 (c) at the cut**: for `0 ≤ σ ≤ √15`, `ϰ = 1/(t(1 + σ²))`,
`e^{a₄(σ)/t}e^{nt}(e^{−0.0392ϰ} + J𝔐⁽⁴⁾_J(ϰ)) ≤ (1 + 40e³)t^{−3}e^{x*/t}`. -/
lemma n75_g_K {t nr : ℝ} {J : ℕ} (h : n75_g_Cut t nr J) {σ : ℝ} (h0 : 0 ≤ σ)
    (h15 : σ ≤ √15) :
    Real.exp (Vcl * σ / (8 * t * (1 + σ ^ 2))) * Real.exp (nr * t) *
        (Real.exp (-(0.0392 * (1 / (t * (1 + σ ^ 2))))) +
          J * n75_g_MJ J (1 / (t * (1 + σ ^ 2)))) ≤
      (1 + 40 * Real.exp 3) * (1 / t) ^ 3 * Real.exp (n75_b3_xs / t) := by
  have ht := h.pos
  set a := Vcl * σ / (8 * (1 + σ ^ 2))
  have ha : Vcl * σ / (8 * t * (1 + σ ^ 2)) = a / t := by simp only [a]; field_simp
  rw [ha, h.expo]
  set E := Real.exp ((Vcl / 16 + a) / t)
  set ϰ := 1 / (t * (1 + σ ^ 2))
  have hD : 0 < 1 + σ ^ 2 := by positivity
  have hϰ0 : 0 < ϰ := by positivity
  have h1t := h.one_le_inv
  have h13 : 1 ≤ (1 / t) ^ 3 := one_le_pow₀ h1t
  have hX0 : 0 ≤ Real.exp (n75_b3_xs / t) := (Real.exp_pos _).le
  have hJ1 := h.one_le_J
  have hJ := h.J_le_inv
  have hJ2 := h.J_half_sq
  have hσ2 : σ ^ 2 ≤ 15 := by
    have := pow_le_pow_left₀ h0 h15 2; rwa [Real.sq_sqrt (by norm_num)] at this
  -- the term `e^{−0.0392ϰ}`
  have hG : E * Real.exp (-(0.0392 * ϰ)) ≤ Real.exp (n75_b3_xs / t) := by
    rw [← Real.exp_add]; refine Real.exp_le_exp.2 ?_
    have e : (Vcl / 16 + a) / t + -(0.0392 * ϰ) = (Vcl / 16 + a - 0.0392 / (1 + σ ^ 2)) / t := by
      simp only [ϰ]; field_simp; ring
    rw [e]
    exact div_le_div_of_nonneg_right (n75_g_E1 le_rfl) ht.le
  -- the end `J`
  have hp : (1 / (0.096 * ϰ)) = t * ((1 + σ ^ 2) / 0.096) := by simp only [ϰ]; field_simp
  have hκ := n71_f_s_lo
  have hκ2 := n71_f_s_hi
  have hcJ : J * n71_f_g (1 / (0.096 * ϰ)) J * E ≤
      36 * Real.exp 3 * (1 / t) ^ 3 * Real.exp (n75_b3_xs / t) := by
    rw [hp, n71_f_g]
    have hg := n75_g_gamJ hJ1 ht (κ := √Vcl / 32) (c := (1 + σ ^ 2) / 0.096) (by positivity)
      (by positivity) h.Jt_le h.gt.le
    have hmax : max 1 (Real.exp 1 / (√Vcl / 32 * ((1 + σ ^ 2) / 0.096))) ≤ 9 := by
      refine max_le (by norm_num) ?_
      rw [div_le_iff₀ (by positivity)]
      have := Real.exp_one_lt_d9
      have : (1 : ℝ) ≤ 1 + σ ^ 2 := by nlinarith
      have : 1.00732 / 32 * (1 / 0.096) ≤ √Vcl / 32 * ((1 + σ ^ 2) / 0.096) := by
        gcongr
      nlinarith
    have hE2 : E * Real.exp (√Vcl / 32 / t *
        (Real.log (√Vcl / 32 * ((1 + σ ^ 2) / 0.096)) - 1)) ≤ Real.exp (n75_b3_xs / t) := by
      rw [← Real.exp_add]; refine Real.exp_le_exp.2 ?_
      rw [div_mul_eq_mul_div, ← add_div]
      exact div_le_div_of_nonneg_right (n75_g_E2 h0 h15) ht.le
    have hΓ0 : 0 ≤ Real.Gamma ((J : ℝ) + 1 / 2) * (t * ((1 + σ ^ 2) / 0.096)) ^ (J : ℝ) :=
      mul_nonneg (Real.Gamma_pos_of_pos (by positivity)).le (Real.rpow_nonneg (by positivity) _)
    calc (J : ℝ) * (Real.Gamma ((J : ℝ) + 1 / 2) * (t * ((1 + σ ^ 2) / 0.096)) ^ (J : ℝ)) * E
        ≤ (1 / t) * (Real.exp 3 * (4 * (1 / t) ^ 2) * 9 *
            Real.exp (√Vcl / 32 / t * (Real.log (√Vcl / 32 * ((1 + σ ^ 2) / 0.096)) - 1))) *
            E := by
          have hg2 := hg.trans (show _ ≤ Real.exp 3 * (4 * (1 / t) ^ 2) * 9 *
            Real.exp (√Vcl / 32 / t * (Real.log (√Vcl / 32 * ((1 + σ ^ 2) / 0.096)) - 1)) by
              gcongr)
          exact mul_le_mul_of_nonneg_right (mul_le_mul hJ hg2 hΓ0 (by positivity))
            (Real.exp_pos _).le
      _ = 36 * Real.exp 3 * (1 / t) ^ 3 * (E * Real.exp (√Vcl / 32 / t *
            (Real.log (√Vcl / 32 * ((1 + σ ^ 2) / 0.096)) - 1))) := by ring
      _ ≤ _ := by gcongr
  -- the end `x₀ = 0.045ϰ` (when it is below `J`)
  have hcx : J * n71_f_g (1 / (0.096 * ϰ)) (min (J : ℝ) (0.9 * 0.05 * ϰ)) * E ≤
      36 * Real.exp 3 * (1 / t) ^ 3 * Real.exp (n75_b3_xs / t) +
        4 * Real.exp 3 * (1 / t) ^ 3 * Real.exp (n75_b3_xs / t) := by
    rcases min_choice (J : ℝ) (0.9 * 0.05 * ϰ) with hm | hm <;> rw [hm]
    · have : 0 ≤ 4 * Real.exp 3 * (1 / t) ^ 3 * Real.exp (n75_b3_xs / t) := by positivity
      linarith
    have hle : 0.9 * 0.05 * ϰ ≤ J := hm ▸ min_le_left _ _
    set r : ℝ := 0.385 / (0.096 * ϰ)
    have hr : 0 < r := by positivity
    have hγ : (0.05 * 0.385 / 0.096 : ℝ) ≤ 0.36 := by norm_num
    have hx0 : 0.9 * (0.05 * 0.385 / 0.096) / r = 0.9 * 0.05 * ϰ := by
      simp only [r]; field_simp
    have hx : 1 / 2 ≤ 0.9 * (0.05 * 0.385 / 0.096) / r := by
      rw [hx0]; simp only [ϰ]
      rw [show 0.9 * 0.05 * (1 / (t * (1 + σ ^ 2))) = 0.045 / (t * (1 + σ ^ 2)) by ring,
        le_div_iff₀ (by positivity)]
      have := h.small
      nlinarith
    have hg := n71_f_gamx0 hr (by norm_num) hγ hx
    have hrr : r / 0.385 = 1 / (0.096 * ϰ) := by simp only [r]; field_simp
    rw [hrr, hx0] at hg
    have hgr : (0.05 * 0.385 / 0.096) / r = 0.05 * ϰ := by simp only [r]; field_simp
    rw [hgr] at hg
    have hE3 : E * Real.exp (-(0.05 * ϰ)) ≤ Real.exp (n75_b3_xs / t) := by
      rw [← Real.exp_add]; refine Real.exp_le_exp.2 ?_
      have e : (Vcl / 16 + a) / t + -(0.05 * ϰ) = (Vcl / 16 + a - 0.05 / (1 + σ ^ 2)) / t := by
        simp only [ϰ]; field_simp; ring
      rw [e]
      exact div_le_div_of_nonneg_right (n75_g_E1 (by norm_num)) ht.le
    have hsq : (0.9 * 0.05 * ϰ + 1 / 2) ^ 2 ≤ 4 * (1 / t) ^ 2 := by
      have : (0.9 * 0.05 * ϰ + 1 / 2) ^ 2 ≤ ((J : ℝ) + 1 / 2) ^ 2 := by gcongr
      linarith
    have hpos : 0 ≤ n71_f_g (1 / (0.096 * ϰ)) (0.9 * 0.05 * ϰ) :=
      (n71_f_g_pos (by positivity) (by positivity)).le
    calc (J : ℝ) * n71_f_g (1 / (0.096 * ϰ)) (0.9 * 0.05 * ϰ) * E
        ≤ (1 / t) * (Real.exp 3 * (4 * (1 / t) ^ 2) * Real.exp (-(0.05 * ϰ))) * E := by
          have hg2 := hg.trans (show _ ≤ Real.exp 3 * (4 * (1 / t) ^ 2) *
            Real.exp (-(0.05 * ϰ)) by gcongr)
          exact mul_le_mul_of_nonneg_right (mul_le_mul hJ hg2 hpos (by positivity))
            (Real.exp_pos _).le
      _ = 4 * Real.exp 3 * (1 / t) ^ 3 * (E * Real.exp (-(0.05 * ϰ))) := by ring
      _ ≤ 4 * Real.exp 3 * (1 / t) ^ 3 * Real.exp (n75_b3_xs / t) := by gcongr
      _ ≤ _ := by
          have : 0 ≤ 36 * Real.exp 3 * (1 / t) ^ 3 * Real.exp (n75_b3_xs / t) := by positivity
          linarith
  have hM := n75_g_MJ_le_max (J := J) hϰ0
  have hJM : J * n75_g_MJ J ϰ * E ≤
      40 * Real.exp 3 * (1 / t) ^ 3 * Real.exp (n75_b3_xs / t) := by
    have hJ0 : (0 : ℝ) ≤ J := Nat.cast_nonneg J
    have hE0 : 0 ≤ E := (Real.exp_pos _).le
    rcases le_total (n71_f_g (1 / (0.096 * ϰ)) (min (J : ℝ) (0.9 * 0.05 * ϰ)))
      (n71_f_g (1 / (0.096 * ϰ)) J) with hc | hc
    · rw [max_eq_right hc] at hM
      have : J * n75_g_MJ J ϰ * E ≤ J * n71_f_g (1 / (0.096 * ϰ)) J * E := by gcongr
      have : 0 ≤ 4 * Real.exp 3 * (1 / t) ^ 3 * Real.exp (n75_b3_xs / t) := by positivity
      nlinarith
    · rw [max_eq_left hc] at hM
      have : J * n75_g_MJ J ϰ * E ≤
          J * n71_f_g (1 / (0.096 * ϰ)) (min (J : ℝ) (0.9 * 0.05 * ϰ)) * E := by gcongr
      nlinarith
  calc E * (Real.exp (-(0.0392 * ϰ)) + J * n75_g_MJ J ϰ)
      = E * Real.exp (-(0.0392 * ϰ)) + J * n75_g_MJ J ϰ * E := by ring
    _ ≤ Real.exp (n75_b3_xs / t) + 40 * Real.exp 3 * (1 / t) ^ 3 * Real.exp (n75_b3_xs / t) := by
        gcongr
    _ ≤ (1 + 40 * Real.exp 3) * (1 / t) ^ 3 * Real.exp (n75_b3_xs / t) := by nlinarith

end MockTheta.N75
