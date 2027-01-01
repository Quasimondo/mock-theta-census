module

public import MockTheta.N77AL1P419
public import MockTheta.N27CLine
public import QSeries.Analytic.EulerExpansion
import Mathlib.Tactic

/-!
# Lemma P419 (b) of v293: the alternating sum of Mordell integrals as one integral

For `Im x < 0`, `c ∈ ℂ`, `M(c) = Σ_{j≥0} (−1)ʲe_j·μ(c + jx)` (`N77.n77_al1_M`) and
`𝔪_c(s) = e^{−πixs²+2πcs}·(Q^{1/2}e^{2πxs}; Q)_∞/(1 + e^{2πs})`:

* `n77_al2_lemmaP419b`: `M(c) = ∫_{L*} 𝔪_c(s) ds`, the line `L* = {s = iM/x : M ∈ ℝ}` run
  through as in `N27.n27_p10_line` (`ds = −(i/x) dM`);
* `n77_al2_lemmaP419`: the whole Lemma P419 ((a), (b), (c); (a) and (c) are
  `N77.n77_al1_lemmaP419a`, `N77.n77_al1_lemmaP419c`).

Proof of (b) as in the text: Euler's series `Σ_j (−1)ʲe_jXʲ = (Q^{1/2}X; Q)_∞`
(`QSeries.Analytic.hasSum_qPochhammerInf_euler'`), `|e^{2πxs}| = 1` on `L*`, term-by-term
integration (`MeasureTheory.integral_tsum_of_summable_integral_norm`), and each term is
`μ(c + jx)` on `L*` (`N27.n27_p10_line`).
-/

@[expose] public section

open Complex MeasureTheory
open scoped Real QTheory

noncomputable section

namespace MockTheta.N77

open MockTheta.N27 QSeries.Analytic

variable {x : ℂ}

lemma n77_al2_choose_two (k : ℕ) : 2 * k.choose 2 + k = k ^ 2 := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Nat.choose_succ_succ, Nat.choose_one_right]
    nlinarith

/-- `(−1)ʲe_j = (−1)ʲQ^{j(j−1)/2}/(Q; Q)_j·(Q^{1/2})ʲ`, the Euler coefficient. -/
lemma n77_al2_c_euler (x : ℂ) (j : ℕ) :
    (-1) ^ j * n27_c x j = eulerCoeff (n27_Q x) j * n27_Qp x (1 / 2) ^ j := by
  rw [n27_c, eulerCoeff, show ((j : ℂ) ^ 2 / 2) = ((j ^ 2 : ℕ) : ℂ) / 2 by push_cast; ring,
    n77_al1_Qp_nat, ← n77_al2_choose_two j, n77_al1_Q_eq x, pow_add, ← pow_mul]
  ring

/-- `𝔪`-shift: `F_{c+jx}(s) = F_c(s)·(e^{2πxs})ʲ`. -/
lemma n77_al2_F_shift (x c s : ℂ) (j : ℕ) :
    n27_p10_F x (c + j * x) s = n27_p10_F x c s * cexp (2 * π * x * s) ^ j := by
  unfold n27_p10_F
  rw [← Complex.exp_nat_mul, div_mul_eq_mul_div, ← Complex.exp_add]
  congr 2
  ring

lemma n77_al2_norm_X (hx0 : x ≠ 0) (M : ℝ) :
    ‖cexp (2 * π * x * (I * (M / x + ((0 : ℝ) : ℂ))))‖ = 1 := by
  rw [show 2 * π * x * (I * (M / x + ((0 : ℝ) : ℂ))) = ((2 * π * M : ℝ) : ℂ) * I by
    push_cast; field_simp; ring]
  exact Complex.norm_exp_ofReal_mul_I _

/-- **Lemma P419 (b)** (v293): for `Im x < 0` and every `c`,
`M(c) = ∫_{L*} e^{−πixs²+2πcs}·(Q^{1/2}e^{2πxs}; Q)_∞/(1 + e^{2πs}) ds`.

Scope: the statement of the text, with `L*` parametrised as `s = iM/x`, `M ∈ ℝ`, `ds = −(i/x) dM`
(the line of `N27.n27_p10_line` at `h = 0`); `M(c) = N77.n77_al1_M x c`.
[formalises: v293 Lemma P419 (b)] -/
theorem n77_al2_lemmaP419b (hx : x.im < 0) (c : ℂ) :
    n77_al1_M x c = -(I / x) * ∫ M : ℝ, n27_p10_F x c (I * (M / x)) *
      (n27_Qp x (1 / 2) * cexp (2 * π * x * (I * (M / x))); n27_Q x)_∞ := by
  have hx0 : x ≠ 0 := fun h ↦ by simp [h] at hx
  have hQ := n27_red_norm_Q_lt_one hx
  set s : ℝ → ℂ := fun M ↦ I * (M / x + ((0 : ℝ) : ℂ)) with hs
  have hs' : ∀ M : ℝ, I * ((M : ℂ) / x) = s M := fun M ↦ by simp [hs]
  have hline : ∀ j : ℕ, Integrable (fun M : ℝ ↦ n27_p10_F x (c + j * x) (s M)) ∧
      -(I / x) * ∫ M : ℝ, n27_p10_F x (c + j * x) (s M) = n27_mu x (c + j * x) := fun j ↦
    n27_p10_line hx (c + j * x) (h := 0) (by norm_num) (by norm_num)
  set Fj : ℕ → ℝ → ℂ := fun j M ↦ (-1) ^ j * n27_c x j * n27_p10_F x (c + j * x) (s M)
    with hFj
  have hint : ∀ j, Integrable (Fj j) := fun j ↦ (hline j).1.const_mul _
  have hnorm : ∀ j, ∫ M : ℝ, ‖Fj j M‖ = ‖(-1) ^ j * n27_c x j‖ *
      ∫ M : ℝ, ‖n27_p10_F x c (s M)‖ := by
    intro j
    rw [← integral_const_mul]
    congr 1; funext M
    simp only [hFj]
    have hX : ‖cexp (2 * π * x * s M)‖ = 1 := n77_al2_norm_X hx0 M
    rw [n77_al2_F_shift]
    simp only [norm_mul, norm_pow, hX, one_pow, mul_one]
  have hsum_c : Summable fun j : ℕ ↦ ‖(-1) ^ j * n27_c x j‖ := by
    have hQ0 : n27_Q x ≠ 0 := Complex.exp_ne_zero _
    refine Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun j ↦ ?_)
      ((summable_pow_choose_two_mul_pow (norm_pos_iff.mpr hQ0) hQ
        ‖n27_Qp x (1 / 2)‖).div_const (qPochhammerInf ‖n27_Q x‖ ‖n27_Q x‖))
    rw [n77_al2_c_euler]
    exact norm_eulerCoeff_mul_le hQ le_rfl j
  have hsum : Summable fun j ↦ ∫ M : ℝ, ‖Fj j M‖ := by
    simp_rw [hnorm]; exact hsum_c.mul_right _
  have hpt : ∀ M : ℝ, ∑' j, Fj j M = n27_p10_F x c (s M) *
      (n27_Qp x (1 / 2) * cexp (2 * π * x * s M); n27_Q x)_∞ := by
    intro M
    rw [← (hasSum_qPochhammerInf_euler' hQ _).tsum_eq, ← tsum_mul_left]
    refine tsum_congr fun j ↦ ?_
    simp only [hFj]
    rw [n77_al2_F_shift]
    linear_combination (n27_p10_F x c (s M) * cexp (2 * π * x * s M) ^ j) *
      n77_al2_c_euler x j
  have hterm : ∀ j : ℕ, (-1) ^ j * n27_c x j * n27_mu x (c + j * x) =
      -(I / x) * ∫ M : ℝ, Fj j M := by
    intro j
    rw [← (hline j).2]
    simp only [hFj]
    rw [integral_const_mul]; ring
  rw [n77_al1_M, tsum_congr hterm, tsum_mul_left,
    integral_tsum_of_summable_integral_norm hint hsum]
  simp_rw [hpt, hs']

/-- **Lemma P419** (v293), all parts: for `Im x < 0` and every `c`, with `u = −e^{−2πic}`,
(a) `M(c) = N(u)·μ(c) + iQ^{3/8}e^{−πic}·s(u)`;
(b) `M(c) = ∫_{L*} e^{−πixs²+2πcs}·(Q^{1/2}e^{2πxs}; Q)_∞/(1 + e^{2πs}) ds`;
(c) `M(c + 2x) = Q^{1/2}·M(c + x) + Q·u·M(c)`.

Scope: as in `N77.n77_al1_lemmaP419a`, `n77_al2_lemmaP419b`, `N77.n77_al1_lemmaP419c`.
[formalises: v293 Lemma P419] -/
theorem n77_al2_lemmaP419 (hx : x.im < 0) (c : ℂ) :
    (n77_al1_M x c = n27_NQ x (-cexp (-(2 * π * I * c))) * n27_mu x c +
      I * n27_Qp x (3 / 8) * cexp (-(π * I * c)) * n77_al1_s x (-cexp (-(2 * π * I * c)))) ∧
    (n77_al1_M x c = -(I / x) * ∫ M : ℝ, n27_p10_F x c (I * (M / x)) *
      (n27_Qp x (1 / 2) * cexp (2 * π * x * (I * (M / x))); n27_Q x)_∞) ∧
    (n77_al1_M x (c + 2 * x) = n27_Qp x (1 / 2) * n77_al1_M x (c + x) +
      n27_Q x * (-cexp (-(2 * π * I * c))) * n77_al1_M x c) :=
  ⟨n77_al1_lemmaP419a hx c, n77_al2_lemmaP419b hx c, n77_al1_lemmaP419c hx c⟩

end MockTheta.N77
