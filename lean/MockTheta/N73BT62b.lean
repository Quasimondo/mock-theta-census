module

public import MockTheta.N73BT62a
public import MockTheta.N73BT62c
public import MockTheta.N60BLemmaP27
import Mathlib.Tactic

/-!
# v71 Theorem 62 (b): `W(e^{−ε}) = ¼ρ₊(1 + δ)`

From Lemma P35 (iii) at `u = iε/π`: `W(R) = ρ₊·(−P;P²)∞𝔪(−P) + s₀(R) + (−R;R²)∞R^{1/8}N₂(u)`,
with `(−P;P²)∞𝔪(−P) = ¼ + O(P)`, `|s₀(R)| ≤ ε^{−1}Σ_M e^{εM}T_M ≤ Cε^{−κ}e^{π²/(20ε)}` (Lemma P34,
case (i), `b = −½`), `|(−R;R²)∞| ≤ e^{1/(2ε)}`, `|R^{1/8}N₂| ≤ 1` and
`ρ₊ = −(π/ε)^{1/2}e^{−ε/6}e^{π²/(6ε)}`.
-/

@[expose] public section

open Complex Finset Filter QSeries.Analytic
open scoped Real QTheory

noncomputable section

namespace MockTheta.N73

open MockTheta.N14 MockTheta.N18 MockTheta.N27 MockTheta.N55

/-- `ε^{−r}e^{−a/ε}` is bounded on `ε > 0`. -/
lemma n73b_t62b_pow_exp {a r : ℝ} (ha : 0 < a) (hr : 0 ≤ r) :
    ∃ B > (0 : ℝ), ∀ ε : ℝ, 0 < ε → ε ^ (-r) * Real.exp (-(a / ε)) ≤ B := by
  set N := ⌈r⌉₊
  refine ⟨max 1 (N.factorial / a ^ N), by positivity, fun ε hε ↦ ?_⟩
  rcases le_or_gt ε 1 with h1 | h1
  · have hp : ε ^ (-r) ≤ ε ^ (-(N : ℝ)) :=
      Real.rpow_le_rpow_of_exponent_ge hε h1 (neg_le_neg (Nat.le_ceil r))
    have hf := Real.pow_div_factorial_le_exp (x := a / ε) (by positivity) N
    have e1 : ε ^ (-(N : ℝ)) = (a / ε) ^ N / a ^ N := by
      rw [Real.rpow_neg hε.le, Real.rpow_natCast, div_pow]; field_simp
    calc ε ^ (-r) * Real.exp (-(a / ε)) ≤ ε ^ (-(N : ℝ)) * Real.exp (-(a / ε)) :=
          mul_le_mul_of_nonneg_right hp (Real.exp_pos _).le
      _ = (a / ε) ^ N / N.factorial * Real.exp (-(a / ε)) * (N.factorial / a ^ N) := by
          rw [e1]; field_simp
      _ ≤ Real.exp (a / ε) * Real.exp (-(a / ε)) * (N.factorial / a ^ N) := by gcongr
      _ = N.factorial / a ^ N := by rw [← Real.exp_add]; simp
      _ ≤ _ := le_max_right _ _
  · have hp : ε ^ (-r) ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos h1.le (by linarith)
    have he : Real.exp (-(a / ε)) ≤ 1 := by
      rw [Real.exp_le_one_iff, neg_nonpos]; positivity
    calc ε ^ (-r) * Real.exp (-(a / ε)) ≤ 1 * 1 :=
          mul_le_mul hp he (Real.exp_pos _).le zero_le_one
      _ ≤ _ := by rw [one_mul]; exact le_max_left _ _

/-- `ρ₊ = −(π/ε)^{1/2}e^{−ε/6}e^{π²/(6ε)}` at `τ = −iε/π`. -/
lemma n73b_t62b_rho {ε : ℝ} (hε : 0 < ε) :
    n27_rhoP (-(I * ((ε / π : ℝ) : ℂ))) =
      ((-(√(π / ε) * Real.exp (-ε / 6) * Real.exp (π ^ 2 / (6 * ε)))) : ℝ) := by
  have hc : 0 < ε / π := div_pos hε Real.pi_pos
  have hπ : (π : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
  have hε0 : (ε : ℂ) ≠ 0 := by exact_mod_cast hε.ne'
  have hI2 : I ^ 2 = -1 := I_sq
  have hτ0 : -(I * ((ε / π : ℝ) : ℂ)) ≠ 0 := by
    rw [neg_ne_zero]; exact mul_ne_zero I_ne_zero (by exact_mod_cast hc.ne')
  have hpow : (-(I * ((ε / π : ℝ) : ℂ))) ^ (-(1 / 2) : ℂ) =
      ((√(π / ε) : ℝ) : ℂ) * cexp (π * I / 4) := by
    rw [cpow_def_of_ne_zero hτ0, show -(I * ((ε / π : ℝ) : ℂ)) = ((ε / π : ℝ) : ℂ) * -I by ring,
      log_ofReal_mul hc (neg_ne_zero.2 I_ne_zero), log_neg_I]
    have hs : (√(π / ε) : ℝ) = Real.exp (-(1 / 2) * Real.log (ε / π)) := by
      rw [Real.sqrt_eq_rpow, Real.rpow_def_of_pos (div_pos Real.pi_pos hε)]
      congr 1
      rw [show ε / π = (π / ε)⁻¹ by rw [inv_div], Real.log_inv]; ring
    rw [hs, ofReal_exp, ← Complex.exp_add]
    congr 1; push_cast; ring
  have he : cexp (-(π * I * (-(I * ((ε / π : ℝ) : ℂ)) + 1 / -(I * ((ε / π : ℝ) : ℂ))) / 6)) =
      ((Real.exp (-ε / 6) * Real.exp (π ^ 2 / (6 * ε)) : ℝ) : ℂ) := by
    rw [ofReal_mul, ofReal_exp, ofReal_exp, ← Complex.exp_add]; congr 1
    push_cast
    have hI : I ≠ 0 := I_ne_zero
    field_simp
    first | done | linear_combination (ε : ℂ) ^ 2 * hI2
  have hq : cexp (π * I / 4) * cexp (π * I / 4) = I := by
    rw [← Complex.exp_add, show (π : ℂ) * I / 4 + π * I / 4 = π / 2 * I by ring,
      exp_pi_div_two_mul_I]
  rw [n27_rhoP, hpow, show (-(√(π / ε) * Real.exp (-ε / 6) * Real.exp (π ^ 2 / (6 * ε))) : ℝ)
    = -(√(π / ε) * (Real.exp (-ε / 6) * Real.exp (π ^ 2 / (6 * ε)))) by ring, ofReal_neg,
    ofReal_mul (√(π / ε)), he]
  generalize ((√(π / ε) : ℝ) : ℂ) = A at *
  generalize ((Real.exp (-ε / 6) * Real.exp (π ^ 2 / (6 * ε)) : ℝ) : ℂ) = B at *
  linear_combination (I * A * B) * hq + (A * B) * hI2

lemma n73b_t62b_lapT_shift (ε : ℝ) (M : ℕ) :
    lapT n73b_t62d_g1 (1 / 2) (-1 / 2) 2 2 0 ε M = Real.exp (ε * M) * n73b_t62a_T ε M := by
  rw [n73b_t62a_T, lapT, lapT, ← Real.exp_add]; congr 1; ring

/-- `|s₀(R)| ≤ ε^{−1}·Σ_M e^{εM}T_M` at `R = e^{−ε}`. -/
lemma n73b_t62b_s0_le {ε : ℝ} (hε : 0 < ε)
    (hs : Summable (lapT n73b_t62d_g1 (1 / 2) (-1 / 2) 2 2 0 ε)) :
    ‖n18_s0 (-(Real.exp (-ε) : ℂ))‖ ≤ ε⁻¹ * ∑' M, lapT n73b_t62d_g1 (1 / 2) (-1 / 2) 2 2 0 ε M := by
  set R := Real.exp (-ε)
  have hR0 : 0 < R := Real.exp_pos _
  have hR1 : R < 1 := n73b_t62d_exp_lt hε
  have hpn : ‖-(R : ℂ)‖ = R := by rw [norm_neg, Complex.norm_real, Real.norm_of_nonneg hR0.le]
  rw [n18_s0, norm_neg]
  refine tsum_of_norm_bounded (hs.hasSum.mul_left ε⁻¹) fun M ↦ ?_
  have hD : qPochhammer ((-(R : ℂ)) ^ 2) ((-(R : ℂ)) ^ 2) M =
      ((∏ k ∈ range M, (1 - R ^ 2 * (R ^ 2) ^ k) : ℝ) : ℂ) := by
    rw [neg_sq, qPochhammer]; push_cast; rfl
  have hDpos : 0 < ∏ k ∈ range M, (1 - R ^ 2 * (R ^ 2) ^ k) := prod_pos fun k _ ↦ by
    have : R ^ 2 * (R ^ 2) ^ k < 1 := by
      have h1 : R ^ 2 < 1 := by nlinarith
      have h2 : (R ^ 2) ^ k ≤ 1 := pow_le_one₀ (by positivity) h1.le
      nlinarith [pow_nonneg (sq_nonneg R) k]
    linarith
  have hσ := MockTheta.N60.n60b_norm_sigma_le (p := -(R : ℂ)) (by simp [hR0.ne'])
    (by rw [hpn]; exact hR1) M
  rw [hpn] at hσ
  rw [hD, norm_div, norm_mul, norm_mul, norm_pow, norm_pow, norm_neg, norm_one, one_pow, one_mul,
    hpn, Complex.norm_real, Real.norm_of_nonneg hDpos.le, n73b_t62b_lapT_shift,
    n73b_t62a_T_eq hε]
  have hexp : R ^ (M ^ 2) * (M * (R ^ M.choose 2)⁻¹) =
      M * Real.exp (-(ε * (M * (M + 1) / 2))) := by
    rw [n73b_t62a_pe, n73b_t62a_pe, ← Real.exp_neg, mul_left_comm, ← Real.exp_add,
      Nat.cast_choose_two]
    congr 2; push_cast; ring
  have hM : (M : ℝ) ≤ ε⁻¹ * Real.exp (ε * M) := by
    rw [le_inv_mul_iff₀ hε]; linarith [Real.add_one_le_exp (ε * M)]
  calc R ^ M ^ 2 * ‖n14_sigma (-(R : ℂ)) M‖ / ∏ k ∈ range M, (1 - R ^ 2 * (R ^ 2) ^ k)
      ≤ R ^ M ^ 2 * (M * (R ^ M.choose 2)⁻¹) / ∏ k ∈ range M, (1 - R ^ 2 * (R ^ 2) ^ k) := by
        gcongr
    _ = M * Real.exp (-(ε * (M * (M + 1) / 2))) / ∏ k ∈ range M, (1 - R ^ 2 * (R ^ 2) ^ k) := by
        rw [hexp]
    _ ≤ ε⁻¹ * Real.exp (ε * M) * Real.exp (-(ε * (M * (M + 1) / 2))) /
          ∏ k ∈ range M, (1 - R ^ 2 * (R ^ 2) ^ k) := by gcongr
    _ = _ := by ring

/-- `(−P; P²)∞𝔪(−P) = ¼ + O(P)` for `0 < P ≤ 1/3`. -/
lemma n73b_t62b_A {P : ℝ} (hP0 : 0 < P) (hP : P ≤ 1 / 3) :
    ‖qPochhammerInf (-(P : ℂ)) ((P : ℂ) ^ 2) * n14_frakm (-(P : ℂ)) - 1 / 4‖ ≤
      (5 * Real.exp 2 + 6) * P := by
  have hn : ‖-(P : ℂ)‖ = P := by rw [norm_neg, Complex.norm_real, Real.norm_of_nonneg hP0.le]
  have hQd := norm_qPochhammerInf_sub_one_le_mul (a := -(P : ℂ)) (q := (P : ℂ) ^ 2)
    (by rw [hn]; linarith)
    (by rw [norm_pow, Complex.norm_real, Real.norm_of_nonneg hP0.le]; nlinarith)
  rw [hn] at hQd
  have hm := n73b_t62c_frakm_sub (q := -(P : ℂ)) (by simp [hP0.ne']) (by rw [hn]; exact hP)
  rw [hn] at hm
  have hmn : ‖n14_frakm (-(P : ℂ))‖ ≤ 9 / 4 := by
    have := norm_le_norm_add_norm_sub' (n14_frakm (-(P : ℂ))) (1 / 4)
    have h4 : ‖(1 / 4 : ℂ)‖ = 1 / 4 := by norm_num
    linarith
  have e : qPochhammerInf (-(P : ℂ)) ((P : ℂ) ^ 2) * n14_frakm (-(P : ℂ)) - 1 / 4 =
      (qPochhammerInf (-(P : ℂ)) ((P : ℂ) ^ 2) - 1) * n14_frakm (-(P : ℂ)) +
        (n14_frakm (-(P : ℂ)) - 1 / 4) := by ring
  rw [e]
  refine (norm_add_le _ _).trans ?_
  rw [norm_mul]
  have he2 : 0 < Real.exp 2 := Real.exp_pos 2
  calc ‖qPochhammerInf (-(P : ℂ)) ((P : ℂ) ^ 2) - 1‖ * ‖n14_frakm (-(P : ℂ))‖ +
        ‖n14_frakm (-(P : ℂ)) - 1 / 4‖ ≤ 2 * Real.exp 2 * P * (9 / 4) + 6 * P := by
        gcongr
    _ ≤ (5 * Real.exp 2 + 6) * P := by nlinarith

/-- `|(−R; R²)∞| ≤ e^{1/(2ε)}` at `R = e^{−ε}`. -/
lemma n73b_t62b_B {ε : ℝ} (hε : 0 < ε) :
    ‖qPochhammerInf (-(Real.exp (-ε) : ℂ)) ((Real.exp (-ε) : ℂ) ^ 2)‖ ≤
      Real.exp (1 / (2 * ε)) := by
  set R := Real.exp (-ε)
  have hR0 : 0 < R := Real.exp_pos _
  have hR1 : R < 1 := n73b_t62d_exp_lt hε
  have h := norm_qPochhammerInf_le_exp_of_le (a := -(R : ℂ)) (q := (R : ℂ) ^ 2) (α := R)
    (ρ := R ^ 2) (by rw [norm_neg, Complex.norm_real, Real.norm_of_nonneg hR0.le])
    (by rw [norm_pow, Complex.norm_real, Real.norm_of_nonneg hR0.le]) (by nlinarith)
  refine h.trans (Real.exp_le_exp.2 ?_)
  have hg := MockTheta.N60.n60b_geom2_le hR0 hR1
  have hl : Real.log (1 / R) = ε := by rw [one_div, Real.log_inv, Real.log_exp, neg_neg]
  rw [hl] at hg
  have h1 : 0 < 1 - R ^ 2 := by nlinarith
  rw [div_le_div_iff₀ h1 (by positivity)]
  rw [div_le_div_iff₀ h1 hε] at hg
  linarith

/-- `|s₀(R)| ≤ C·ε^{−κ}·e^{π²/(20ε)}` at `R = e^{−ε}`, `0 < ε ≤ ε₀`. -/
lemma n73b_t62b_s0_bound {ε₀ : ℝ} (hε₀ : 0 < ε₀) :
    ∃ C > (0 : ℝ), ∃ κ > (0 : ℝ), ∀ ε, 0 < ε → ε ≤ ε₀ →
      ‖n18_s0 (-(Real.exp (-ε) : ℂ))‖ ≤ C * ε ^ (-κ) * Real.exp (π ^ 2 / (20 * ε)) := by
  have hξ : (0 : ℝ) ≤ Real.log Real.goldenRatio := (Real.log_pos Real.one_lt_goldenRatio).le
  obtain ⟨c, hc, C, hC, κ, hκ, h⟩ := (MockTheta.N60.n60_lemmaP34 (b := -1 / 2) (α := 2)
    (m := 0) (fun _ hs ↦ n73b_t62d_g1_pos hs) n73b_t62d_g1_anti n73b_t62d_g1_int
    (fun _ hs hs1 ↦ n73b_t62d_g1_log hs hs1) (by norm_num) two_pos le_rfl zero_le_one).2
    _ hξ n73b_t62d_max1.1 ε₀ hε₀
  refine ⟨C, hC, κ + 1, by positivity, fun ε hε hεε ↦ ?_⟩
  obtain ⟨hs, -, -, h4⟩ := h ε hε hεε
  rw [n73b_t62d_max1.2, div_div] at h4
  refine (n73b_t62b_s0_le hε hs).trans ?_
  have e : ε ^ (-(κ + 1)) = ε⁻¹ * ε ^ (-κ) := by
    rw [neg_add, Real.rpow_add hε, Real.rpow_neg_one]; ring
  rw [e]
  calc ε⁻¹ * ∑' M, lapT n73b_t62d_g1 (1 / 2) (-1 / 2) 2 2 0 ε M
      ≤ ε⁻¹ * (C * ε ^ (-κ) * Real.exp (π ^ 2 / (20 * ε))) :=
        mul_le_mul_of_nonneg_left h4 (inv_nonneg.2 hε.le)
    _ = _ := by ring

/-- **Theorem 62 (b)** of v71: at `R = e^{−ε}`, `0 < ε ≤ ε₀`: `W(R) = ¼ρ₊·(1 + δ)` with
`|δ| ≤ C·e^{−1.1/ε}`.

Scope: for every `ε₀ ∈ (0, 4]` there is such a `C`; `W` is `n18_W`, `ρ₊` is written out as
`−(π/ε)^{1/2}e^{−ε/6}e^{π²/(6ε)}` (its value at `u = iε/π`, `n73b_t62b_rho`), `δ` is complex.
Theorem 51 of the "given" is proved (`n55b_theorem51`), so nothing is assumed. The proof is the
text's: Lemma P35 (iii) at `u = iε/π` (`n73b_lemmaP35`), `(−P; P²)∞𝔪(−P) = ¼ + O(P)`,
`|s₀(R)| ≤ C·ε^{−κ}e^{π²/(20ε)}` (Lemma P34, case (i), `b = −½`), `|(−R; R²)∞| ≤ e^{1/(2ε)}`,
`|R^{1/8}N₂| ≤ 1`, and `π²/6 − max(π²/20, ½) > 1.1`.
[formalises: v71 Theorem 62 (b)] -/
theorem n73b_theorem62_b {ε₀ : ℝ} (hε₀ : 0 < ε₀) (h4 : ε₀ ≤ 4) :
    ∃ C > (0 : ℝ), ∀ ε : ℝ, 0 < ε → ε ≤ ε₀ → ∃ δ : ℂ,
      n18_W (Real.exp (-ε) : ℂ) =
        1 / 4 * ((-(√(π / ε) * Real.exp (-ε / 6) * Real.exp (π ^ 2 / (6 * ε))) : ℝ) : ℂ) *
          (1 + δ) ∧ ‖δ‖ ≤ C * Real.exp (-(11 / 10 / ε)) := by
  obtain ⟨C₁, hC₁, κ, hκ, hs0⟩ := n73b_t62b_s0_bound hε₀
  have hπ1 : (3.14 : ℝ) < π := Real.pi_gt_d2
  have hπ2 : (9.85 : ℝ) < π ^ 2 := by nlinarith
  set a := 7 * π ^ 2 / 60 - 11 / 10
  have ha : 0 < a := by simp only [a]; linarith
  obtain ⟨B, hB, hBb⟩ := n73b_t62b_pow_exp (r := κ) ha hκ.le
  set K := 5 * Real.exp 2 + 6
  have hK : 0 < K := by positivity
  set e1 := Real.exp 1
  have he1 : 0 < e1 := Real.exp_pos 1
  refine ⟨4 * K + 8 * e1 * C₁ * B + 8 * e1, by positivity, fun ε hε hεε ↦ ?_⟩
  obtain ⟨hτ, hR, hP, hR8, -, -⟩ := n73b_t62c_args hε
  set τ : ℂ := -(I * ((ε / π : ℝ) : ℂ))
  set ρ := -(√(π / ε) * Real.exp (-ε / 6) * Real.exp (π ^ 2 / (6 * ε)))
  have hρ : n27_rhoP τ = ρ := n73b_t62b_rho hε
  set P := Real.exp (-(π ^ 2 / ε))
  have hP0 : 0 < P := Real.exp_pos _
  have hε4 : ε ≤ 4 := hεε.trans h4
  have hP3 : P ≤ 1 / 3 := by
    have h1 : P ≤ Real.exp (-2) := Real.exp_le_exp.2 (by
      rw [neg_le_neg_iff, le_div_iff₀ hε]; nlinarith)
    have h2 : Real.exp (-2) ≤ 1 / 3 := by
      have := Real.exp_one_gt_d9
      have e2 : Real.exp 2 = Real.exp 1 * Real.exp 1 := by rw [← Real.exp_add]; norm_num
      rw [Real.exp_neg, inv_le_comm₀ (Real.exp_pos 2) (by norm_num), e2]; nlinarith
    linarith
  -- |ρ| bound
  have hsq : 1 / 2 ≤ √(π / ε) := by
    rw [show (1 / 2 : ℝ) = √((1 / 2) ^ 2) by rw [Real.sqrt_sq (by norm_num)]]
    exact Real.sqrt_le_sqrt (by rw [le_div_iff₀ hε]; nlinarith)
  have he6 : e1⁻¹ ≤ Real.exp (-ε / 6) := by
    rw [← Real.exp_neg]; exact Real.exp_le_exp.2 (by linarith)
  have hρabs : Real.exp (π ^ 2 / (6 * ε)) / (2 * e1) ≤ |ρ| := by
    rw [abs_neg, abs_of_pos (by positivity)]
    calc Real.exp (π ^ 2 / (6 * ε)) / (2 * e1) = 1 / 2 * e1⁻¹ * Real.exp (π ^ 2 / (6 * ε)) := by
          field_simp
      _ ≤ √(π / ε) * Real.exp (-ε / 6) * Real.exp (π ^ 2 / (6 * ε)) := by gcongr
  have hρpos : 0 < |ρ| := lt_of_lt_of_le (by positivity) hρabs
  have hρ0 : (ρ : ℂ) ≠ 0 := by
    rw [Ne, Complex.ofReal_eq_zero]; exact abs_pos.1 hρpos
  -- the decomposition
  have h3 := n73b_P35_iii hτ
  rw [hR, hP, hρ, hR8] at h3
  set A := qPochhammerInf (-(P : ℂ)) ((P : ℂ) ^ 2) * n14_frakm (-(P : ℂ))
  set S := n18_s0 (-(Real.exp (-ε) : ℂ))
  set Bt := qPochhammerInf (-(Real.exp (-ε) : ℂ)) ((Real.exp (-ε) : ℂ) ^ 2) *
    (Real.exp (-ε / 8) : ℂ) * n55b_N2 (-τ)
  have h3' : n18_W (Real.exp (-ε) : ℂ) = ρ * A + S + Bt := by rw [h3]; simp only [A, Bt]; ring
  refine ⟨4 * (A - 1 / 4) + 4 * (S + Bt) / ρ, ?_, ?_⟩
  · rw [h3']; field_simp; ring
  have hA := n73b_t62b_A hP0 hP3
  have hS := hs0 ε hε hεε
  have hN := n73b_lemmaP35.1 (-τ) (by simpa using hτ)
  have hBt : ‖Bt‖ ≤ Real.exp (1 / (2 * ε)) := by
    simp only [Bt]
    rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le]
    have h8 : Real.exp (-ε / 8) ≤ 1 := by rw [Real.exp_le_one_iff]; linarith
    calc _ ≤ Real.exp (1 / (2 * ε)) * 1 * 1 := by
          gcongr
          · exact n73b_t62b_B hε
      _ = _ := by ring
  have hdiv : ‖4 * (S + Bt) / (ρ : ℂ)‖ ≤ 4 * (‖S‖ + ‖Bt‖) / |ρ| := by
    rw [norm_div, norm_mul, Complex.norm_real, Real.norm_eq_abs]
    norm_num
    gcongr
    exact norm_add_le _ _
  have hE : Real.exp (-(11 / 10 / ε)) > 0 := Real.exp_pos _
  -- term 1
  have t1 : ‖4 * (A - 1 / 4)‖ ≤ 4 * K * Real.exp (-(11 / 10 / ε)) := by
    rw [norm_mul]; norm_num
    calc 4 * ‖A - 1 / 4‖ ≤ 4 * (K * P) := by gcongr
      _ ≤ 4 * (K * Real.exp (-(11 / 10 / ε))) := by
          gcongr
          refine Real.exp_le_exp.2 (neg_le_neg ?_)
          exact div_le_div_of_nonneg_right (by linarith) hε.le
      _ = _ := by ring
  -- term 2
  have t2 : 4 * (‖S‖ + ‖Bt‖) / |ρ| ≤
      (8 * e1 * C₁ * B + 8 * e1) * Real.exp (-(11 / 10 / ε)) := by
    rw [div_le_iff₀ hρpos]
    have hS' : ‖S‖ ≤ C₁ * B * Real.exp (-(11 / 10 / ε)) * Real.exp (π ^ 2 / (6 * ε)) := by
      refine hS.trans ?_
      have hb := hBb ε hε
      have e : Real.exp (π ^ 2 / (20 * ε)) =
          Real.exp (-(a / ε)) * Real.exp (-(11 / 10 / ε)) * Real.exp (π ^ 2 / (6 * ε)) := by
        rw [← Real.exp_add, ← Real.exp_add]; congr 1; simp only [a]; field_simp; ring
      rw [e]
      calc C₁ * ε ^ (-κ) * (Real.exp (-(a / ε)) * Real.exp (-(11 / 10 / ε)) *
            Real.exp (π ^ 2 / (6 * ε)))
          = C₁ * (ε ^ (-κ) * Real.exp (-(a / ε))) * Real.exp (-(11 / 10 / ε)) *
            Real.exp (π ^ 2 / (6 * ε)) := by ring
        _ ≤ C₁ * B * Real.exp (-(11 / 10 / ε)) * Real.exp (π ^ 2 / (6 * ε)) := by gcongr
    have hB' : ‖Bt‖ ≤ Real.exp (-(11 / 10 / ε)) * Real.exp (π ^ 2 / (6 * ε)) := by
      refine hBt.trans ?_
      rw [← Real.exp_add]
      refine Real.exp_le_exp.2 ?_
      rw [show -(11 / 10 / ε) + π ^ 2 / (6 * ε) = 1 / (2 * ε) + (π ^ 2 / 6 - 16 / 10) / ε by
        field_simp; ring]
      have : 0 ≤ (π ^ 2 / 6 - 16 / 10) / ε := div_nonneg (by linarith) hε.le
      linarith
    have hρ2 := hρabs
    rw [div_le_iff₀ (by positivity)] at hρ2
    calc 4 * (‖S‖ + ‖Bt‖) ≤ 4 * ((C₁ * B + 1) * Real.exp (-(11 / 10 / ε)) *
          Real.exp (π ^ 2 / (6 * ε))) := by nlinarith
      _ ≤ 4 * ((C₁ * B + 1) * Real.exp (-(11 / 10 / ε)) * (|ρ| * (2 * e1))) := by gcongr
      _ = _ := by ring
  calc ‖4 * (A - 1 / 4) + 4 * (S + Bt) / ρ‖ ≤ ‖4 * (A - 1 / 4)‖ + ‖4 * (S + Bt) / (ρ : ℂ)‖ :=
        norm_add_le _ _
    _ ≤ 4 * K * Real.exp (-(11 / 10 / ε)) +
        (8 * e1 * C₁ * B + 8 * e1) * Real.exp (-(11 / 10 / ε)) := by
        gcongr; exact hdiv.trans t2
    _ = _ := by ring

end MockTheta.N73
